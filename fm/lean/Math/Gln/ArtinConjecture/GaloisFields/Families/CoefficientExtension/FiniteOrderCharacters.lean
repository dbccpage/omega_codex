import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.LevelCharacters
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.LimitAndFiniteness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaLimitEvaluation
open ArtinSoluble ArtinSoluble.Iwasawa

section gen
variable {p : ℕ} {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] [ArtinSoluble.PComplete p A]
  {K : Type} [Field K]

def chr (e : ArtinSoluble.Iwasawa A G →+* K) : G →* Kˣ := (e.toMonoidHom.comp (ArtinSoluble.Iwasawa.of A)).toHomUnits

omit [ArtinSoluble.IsFiniteZpModule p G] [ArtinSoluble.PComplete p A] in
@[simp] theorem chr_coe (e : ArtinSoluble.Iwasawa A G →+* K) (g : G) : (chr e g : K) = e (ArtinSoluble.Iwasawa.of A g) := rfl
include p

theorem kill (U : OpenSubgroup G) (e : ArtinSoluble.Iwasawa A G →+* K) (hU : ∀ g ∈ U, e (ArtinSoluble.Iwasawa.of A g) = 1)
    (z : ArtinSoluble.Iwasawa A G) (hz : proj U z = 0) : e z = 0 := by
  have hm : z ∈ augIdeal A (U : Set G) := by rw [← ker_proj (p := p)]; exact hz
  refine (Ideal.span_le (I := RingHom.ker e)).2 ?_ hm
  rintro _ ⟨g, hg, rfl⟩
  simp [RingHom.mem_ker, hU g hg]

theorem eq_eval (U : OpenSubgroup G) (e : ArtinSoluble.Iwasawa A G →+* K) (f : A →+* K) (χ : G →* Kˣ)
    (hU : ∀ g ∈ U, χ g = 1) (hf : ∀ a, e (algebraMap A _ a) = f a) (hχ : ∀ g, e (ArtinSoluble.Iwasawa.of A g) = χ g)
    (z : ArtinSoluble.Iwasawa A G) : e z = evalLevel f χ U hU (proj U z) := by
  have hu : ∀ g ∈ U, e (ArtinSoluble.Iwasawa.of A g) = 1 := fun g hg => by rw [hχ, hU g hg, Units.val_one]
  have key : ∀ y z, proj U z = y → e z = evalLevel f χ U hU y := fun y => by
    induction y using Level.induction with
    | single g a =>
      intro z hz
      have h0 : e (z - algebraMap A _ a * ArtinSoluble.Iwasawa.of A g) = 0 := kill (p := p) U e hu _ (by
        rw [map_sub, map_mul, hz, AlgHom.commutes, proj_of]
        simp)
      rw [map_sub, sub_eq_zero, map_mul, hf, hχ] at h0
      rw [evalLevel_single]; exact h0
    | add u v hu' hv' =>
      intro z hz
      obtain ⟨zu, rfl⟩ := ArtinSoluble.Iwasawa.proj_surjective U u
      have h2 := hv' (z - zu) (by rw [map_sub, hz, add_sub_cancel_left])
      rw [map_add, ← hu' zu rfl, ← h2, map_sub, add_sub_cancel]
  exact key _ z rfl

theorem root_ppow [CharZero K] (hl : ∀ l : ℕ, ¬ p ∣ l → IsUnit (l : A)) (e : ArtinSoluble.Iwasawa A G →+* K) {g : G}
    (hg : IsOfFinOrder (e (ArtinSoluble.Iwasawa.of A g))) : ∃ a : ℕ, e (ArtinSoluble.Iwasawa.of A (g ^ p ^ a)) = 1 := by
  have hp : p.Prime := ArtinSoluble.IsFiniteZpModule.prime G
  obtain ⟨N, hN, hNe⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  obtain ⟨a, l, hl', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.ne_one
  refine ⟨a, ?_⟩
  by_contra hne
  set u := ArtinSoluble.Iwasawa.of A (g ^ p ^ a) with hu
  have h1 : e u ^ l = 1 := by rw [hu, map_pow, map_pow, ← pow_mul, hNe]
  have h2 : e (∑ i ∈ Finset.range l, u ^ i) = 0 := by
    have := geom_sum_mul (e u) l
    rw [h1, sub_self, mul_eq_zero] at this
    rw [map_sum]
    simpa only [map_pow] using this.resolve_right (sub_ne_zero.2 hne)
  have h3 : IsUnit (∑ i ∈ Finset.range l, u ^ i) := by
    rw [ArtinSoluble.Iwasawa.isUnit_iff (p := p), map_sum]
    simpa [hu] using hl l hl'
  exact (h3.map e).ne_zero h2

theorem exists_exp [CharZero K] (hl : ∀ l : ℕ, ¬ p ∣ l → IsUnit (l : A)) (e : ArtinSoluble.Iwasawa A G →+* K)
    (he : ∀ g, IsOfFinOrder (e (ArtinSoluble.Iwasawa.of A g))) : ∃ a : ℕ, ∀ g : G, e (ArtinSoluble.Iwasawa.of A (g ^ p ^ a)) = 1 := by
  obtain ⟨s, hs⟩ := ArtinSoluble.IsFiniteZpModule.fg (p := p) (G := G)
  choose a ha using fun g => root_ppow hl e (he g)
  refine ⟨∑ t ∈ s, a t, fun g => ?_⟩
  set N := p ^ ∑ t ∈ s, a t with hN
  have hcl : g ^ N ∈ ((Subgroup.closure ((fun t : G => t ^ N) '' s)).topologicalClosure : Set G) := by
    have hc : Continuous (fun t : G => t ^ N) := continuous_pow N
    have := image_closure_subset_closure_image hc ⟨g, hs g, rfl⟩
    rw [Subgroup.topologicalClosure_coe]
    refine closure_mono (le_of_eq ?_) this
    have hm : (Subgroup.closure (s : Set G)).map (powMonoidHom N) =
        Subgroup.closure ((fun t : G => t ^ N) '' s) := MonoidHom.map_closure _ _
    rw [← hm]; rfl
  have hle : augIdeal A ((fun t : G => t ^ N) '' s) ≤ RingHom.ker e := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := Nat.le.dest (Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _) ht)
    have : e (ArtinSoluble.Iwasawa.of A (t ^ N)) = 1 := by
      rw [hN, ← hk, pow_add, pow_mul, map_pow, map_pow, ha, one_pow]
    rw [map_pow, map_pow] at this
    simp [RingHom.mem_ker, this]
  have hm : ArtinSoluble.Iwasawa.of A (g ^ N) - 1 ∈ augIdeal A
      ((Subgroup.closure ((fun t : G => t ^ N) '' s)).topologicalClosure : Set G) :=
    Ideal.subset_span ⟨_, hcl, rfl⟩
  rw [augIdeal_topologicalClosure (p := p)] at hm
  simpa [RingHom.mem_ker, sub_eq_zero] using hle hm

theorem exists_level_one [Fact p.Prime] [CharZero K] (hl : ∀ l : ℕ, ¬ p ∣ l → IsUnit (l : A))
    {m : ℕ} (b : G ≃ₜ* Multiplicative (Fin m → ℤ_[p])) (e : ArtinSoluble.Iwasawa A G →+* K)
    (he : ∀ g, IsOfFinOrder (e (ArtinSoluble.Iwasawa.of A g))) : ∃ U : OpenSubgroup G, ∀ g ∈ U, chr e g = 1 := by
  obtain ⟨a, ha⟩ := exists_exp hl e he
  refine ⟨⟨(powMonoidHom (p ^ a) : G →* G).range, ArtinGaloisProofs.UnramifiedCoeffCharacters.isOpen_powRange b a⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact Units.ext (ha g)

end gen

theorem map_eval {A C G K L : Type} [CommRing A] [CommRing C] [CommGroup G] [TopologicalSpace G] [Field K] [Field L] (U : OpenSubgroup G) (h : A →+* C) (f : A →+* K)
    (j : K →+* L) (f' : C →+* L) (hf : ∀ a, f' (h a) = j (f a)) (χ : G →* Kˣ) (hU : ∀ g ∈ U, χ g = 1)
    (hU' : ∀ g ∈ U, ((Units.map j.toMonoidHom).comp χ) g = 1) (y : Level A U) :
    evalLevel f' ((Units.map j.toMonoidHom).comp χ) U hU' (MonoidAlgebra.mapRingHom _ h y) =
      j (evalLevel f χ U hU y) := by
  induction y using Level.induction with
  | single g a => simp [hf]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem comp_eval {A C G K L : Type} [CommRing A] [CommRing C] [CommGroup G] [TopologicalSpace G] [Field K] [Field L]
    (U : OpenSubgroup G) (h : A →+* C) (f : A →+* K) (j : K →+* L) (f' : C →+* L) (hf : ∀ a, f' (h a) = j (f a))
    (χ : G →* Kˣ) (hU : ∀ g ∈ U, χ g = 1) (hU' : ∀ g ∈ U, ((Units.map j.toMonoidHom).comp χ) g = 1)
    (x : ArtinSoluble.Iwasawa A G →+* K) (hx : ∀ z, x z = evalLevel f χ U hU (proj U z)) :
    ((evalLevel f' ((Units.map j.toMonoidHom).comp χ) U hU').comp (proj U).toRingHom).comp (mapCoeff G h) =
      j.comp x := RingHom.ext fun z => by
  show evalLevel _ _ U hU' (proj U (mapCoeff G h z)) = j (x z)
  rw [proj_mapCoeff, hx, map_eval U h f j f' hf χ hU]

theorem eval_algebraMap {A G K : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [Field K] (U : OpenSubgroup G)
    (f : A →+* K) (χ : G →* Kˣ) (hU : ∀ g ∈ U, χ g = 1) (o : A) :
    ((evalLevel f χ U hU).comp (proj U).toRingHom) (algebraMap A (ArtinSoluble.Iwasawa A G) o) = f o := by
  show evalLevel f χ U hU (proj U (algebraMap A (ArtinSoluble.Iwasawa A G) o)) = f o
  rw [proj_algebraMap, evalLevel_single, map_one, Units.val_one, mul_one]

theorem lim_cast {A C G F : Type} [CommRing A] [CommRing C] [CommGroup G] [TopologicalSpace G] [NormedField F]
    (R : ArtinSoluble.Iwasawa (ℕ → A) G) (r : ℕ → ArtinSoluble.Iwasawa A G) (L : (ℕ → A) →+* C) (U : OpenSubgroup G)
    (hR : ∀ n, mapCoeff G (Pi.evalRingHom (fun _ => A) n) R = r n)
    (P : Level A U →+* F) (Q : Level C U →+* ArtinSoluble.Ultra F)
    (φ : ℕ → ArtinSoluble.Iwasawa A G →+* F) (Φ : ArtinSoluble.Iwasawa C G →+* ArtinSoluble.Ultra F)
    (hφ : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ z, φ n z = P (proj U z)) (hΦ : ∀ z, Φ z = Q (proj U z))
    (h : ArtinSoluble.Ultra.HasLim (fun n => P (MonoidAlgebra.mapRingHom _ (Pi.evalRingHom (fun _ => A) n) (proj U R)))
      (Q (MonoidAlgebra.mapRingHom _ L (proj U R)))) :
    ArtinSoluble.Ultra.HasLim (fun n => φ n (r n)) (Φ (mapCoeff G L R)) := by
  rw [hΦ, proj_mapCoeff]
  refine h.congr (hφ.mono fun n hn => ?_)
  rw [hn, ← hR n, proj_mapCoeff]

theorem eval_norm_le {A G K : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [NormedField K]
    [IsUltrametricDist K] (U : OpenSubgroup G) (f : A →+* K) (χ : G →* Kˣ) (hU : ∀ g ∈ U, χ g = 1)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hχ : ∀ g, ‖(χ g : K)‖ = 1) (y : Level A U) : ‖evalLevel f χ U hU y‖ ≤ 1 := by
  induction y using Level.induction with
  | single g a => rw [evalLevel_single, norm_mul, hχ, mul_one]; exact hf a
  | add u v hu hv =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)

section seq
variable {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]

theorem transition_map {B : Type} [CommRing B] (f : A →+* B) {U V : OpenSubgroup G} (h : U ≤ V) (y : Level A U) :
    transition B h (MonoidAlgebra.mapRingHom _ f y) = MonoidAlgebra.mapRingHom _ f (transition A h y) := by
  induction y using Level.induction <;> simp_all

theorem seq_ext (U : OpenSubgroup G) {y y' : Level (ℕ → A) U}
    (h : ∀ n, MonoidAlgebra.mapRingHom _ (Pi.evalRingHom (fun _ => A) n) y =
      MonoidAlgebra.mapRingHom _ (Pi.evalRingHom (fun _ => A) n) y') : y = y' := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun d => funext fun n => ?_)
  simpa using congrArg (fun z => MonoidAlgebra.coeff z d) (h n)

theorem seq_exists (U : OpenSubgroup G) [Finite (G ⧸ U.toSubgroup)] (r : ℕ → Level A U) :
    ∃ y : Level (ℕ → A) U, ∀ n, MonoidAlgebra.mapRingHom _ (Pi.evalRingHom (fun _ => A) n) y = r n := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  refine ⟨∑ d, MonoidAlgebra.single d (fun n => MonoidAlgebra.coeff (r n) d), fun n => ?_⟩
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun d => ?_)
  simp [map_sum]

theorem exists_iwasawa_pi_mapCoeff_eq {p : ℕ} [ArtinSoluble.IsFiniteZpModule p G] (r : ℕ → ArtinSoluble.Iwasawa A G) :
    ∃ R : ArtinSoluble.Iwasawa (ℕ → A) G, ∀ n, mapCoeff G (Pi.evalRingHom (fun _ => A) n) R = r n := by
  have hfin : ∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup) := fun U =>
    Subgroup.quotient_finite_of_isOpen _ U.isOpen
  choose y hy using fun U : OpenSubgroup G => seq_exists U (fun n => proj U (r n))
  refine ⟨ArtinSoluble.Iwasawa.mk y fun U V h => seq_ext V fun n => ?_, fun n => ArtinSoluble.Iwasawa.ext fun U => ?_⟩
  · rw [← transition_map, hy, hy, transition_proj]
  · rw [proj_mapCoeff, proj_mk, hy]

end seq
end ArtinGaloisProofs.IwasawaLimitEvaluation
