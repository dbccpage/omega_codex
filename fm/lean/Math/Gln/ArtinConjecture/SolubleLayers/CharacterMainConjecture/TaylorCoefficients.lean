import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.PolynomialFunctions
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas

noncomputable section
namespace ArtinSoluble.C
open Iwasawa PowerSeries IsLocalRing Expansion

abbrev Dir (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] := G →ₜ* Multiplicative ℤ_[p]

variable {p : ℕ} [Fact p.Prime] {W G H κ : Type} [CommRing W] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] [Field κ] [Algebra W κ]

section Smooth

def Smooth (f : Iwasawa W G →ₐ[W] κ) : Prop := ∃ U : OpenSubgroup G, ∀ g ∈ U, f (of W g) = 1

variable (W) in
theorem exists_smooth (χ : G →* κˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, χ g = 1) :
    ∃ f : Iwasawa W G →ₐ[W] κ, Smooth f ∧ (∀ g, f (of W g) = χ g) ∧
      ∀ x, f x = evalLevel (algebraMap W κ) χ U h (proj U x) := by
  refine ⟨⟨(evalLevel (algebraMap W κ) χ U h).comp (proj U).toRingHom, fun a => ?_⟩,
    ⟨U, fun g hg => by simp [h g hg]⟩, by simp, fun _ => rfl⟩
  change evalLevel _ χ U h (proj U _) = _
  rw [proj_algebraMap, evalLevel_single]; simp

theorem eq_zero_of_smooth [CompactSpace G] [IsTopologicalGroup G] [IsAlgClosed κ] [CharZero κ] [FaithfulSMul W κ]
    {x : Iwasawa W G} (h : ∀ f : Iwasawa W G →ₐ[W] κ, Smooth f → f x = 0) : x = 0 := by
  refine Iwasawa.ext fun U => ?_
  let A := G ⧸ U.toSubgroup
  let e : A → (A →* κˣ) →* κ := fun a => (Units.coeHom κ).comp (MonoidHom.eval a)
  have he : Function.Injective e := fun a b h => by
    by_contra hn
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A κ (div_ne_one.2 hn)
    exact hχ (by rw [map_div, div_eq_one]; exact Units.ext (DFunLike.congr_fun h χ))
  have li := ((linearIndependent_monoidHom (A →* κˣ) κ).comp e he).restrict_scalars' W
  have : (proj U x).coeff = 0 := linearIndependent_iff.1 li _ (by
    ext χ
    obtain ⟨f, hf, -, hx⟩ := exists_smooth W (χ.comp (QuotientGroup.mk' U.toSubgroup)) U fun g hg => by
      change χ (g : A) = 1
      rw [(QuotientGroup.eq_one_iff g).2 hg, map_one]
    rw [Pi.zero_apply, ← h f hf, hx]
    induction proj U x using Level.induction with
    | single g a => simp [e, Algebra.smul_def, A]
    | add y z a b => rw [MonoidAlgebra.coeff_add, map_add, map_add, Pi.add_apply, a, b])
  simpa using this

variable [IsFiniteZpModule p G] [PComplete p W]
include p

omit [Fact p.Prime] in
theorem measure_induction (U : OpenSubgroup G) {P : Iwasawa W G → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (mono : ∀ a g, P (algebraMap W _ a * of W g)) (aug : ∀ r, ∀ u ∈ U, P (r * (of W u - 1))) (x) : P x := by
  obtain ⟨y, hy, e⟩ : ∃ y, P y ∧ proj U y = proj U x := by
    induction proj U x using Level.induction with
    | single g a => exact ⟨_, mono a g, by rw [map_mul, proj_algebraMap]; simp⟩
    | add _ _ a b =>
      obtain ⟨y, a, rfl⟩ := a
      obtain ⟨z, b, rfl⟩ := b
      exact ⟨_, add _ _ a b, map_add _ _ _⟩
  have : ∀ z ∈ augIdeal W (U : Set G), ∀ r, P (r * z) := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨u, hu, rfl⟩ := hz; exact fun r => aug r u hu
    | zero => simpa using mono 0 1
    | add _ _ _ _ a b => intro r; rw [mul_add]; exact add _ _ (a r) (b r)
    | smul c _ _ a => intro r; rw [smul_eq_mul, ← mul_assoc]; exact a _
  simpa using add _ _ (this (x - y) (by rw [← ker_proj]; simp [e]) 1) hy

omit [Fact p.Prime] in
theorem Smooth.ext {f f' : Iwasawa W G →ₐ[W] κ} (hf : Smooth f) (h : ∀ g, f' (of W g) = f (of W g)) : f' = f := by
  obtain ⟨U, hU⟩ := hf
  refine AlgHom.ext (measure_induction U (fun x y a b => by simp [a, b]) (by simp [h]) fun r u hu => ?_)
  simp [h, hU u hu]

end Smooth

theorem Smooth.push {f : Iwasawa W H →ₐ[W] κ} (hf : Smooth f) (φ : G →ₜ* H) : Smooth (f.comp (push W φ)) := by
  obtain ⟨U, hU⟩ := hf
  obtain ⟨V, hV⟩ := exists_level φ U
  exact ⟨V, fun g hg => by simp [hU _ (hV g hg)]⟩

variable [Algebra ℤ_[p] W]

variable (W) in
def bin (R : Type) [CommRing R] [Algebra W R] (a : Multiplicative ℤ_[p]) : R⟦X⟧ :=
  map (algebraMap W R) (binomialSeries W a.toAdd)

section
variable {R R' : Type} [CommRing R] [Algebra W R] [CommRing R'] [Algebra W R'] (a b : Multiplicative ℤ_[p])
@[simp] theorem bin_one : bin W R (1 : Multiplicative ℤ_[p]) = 1 := by simp [bin]
theorem bin_mul : bin W R (a * b) = bin W R a * bin W R b := by simp [bin]
theorem coeff_bin (n : ℕ) : coeff n (bin W R a) = algebraMap W R (algebraMap ℤ_[p] W (Ring.choose a.toAdd n)) := by
  simp [bin, Algebra.smul_def]
@[simp] theorem constantCoeff_bin : constantCoeff (bin W R a) = 1 := by simpa using coeff_bin (W := W) (R := R) a 0
@[simp] theorem map_bin (f : R →ₐ[W] R') : map (f : R →+* R') (bin W R a) = bin W R' a := by
  ext n; simp [coeff_bin]
theorem lead_bin : Lead 1 (bin W R a - 1) (algebraMap W R (algebraMap ℤ_[p] W a.toAdd)) := by
  convert Lead.one (a := bin W R a - 1) (by simp)
  rw [LinearMap.map_sub]; simp [coeff_bin]
end

def ArcSpec (l : Dir p G) (F : Iwasawa W G →+* (Iwasawa W G)⟦X⟧) : Prop :=
  (∀ a, F (algebraMap W _ a) = PowerSeries.C (algebraMap W _ a)) ∧ ∀ g, F (of W g) = PowerSeries.C (of W g) * bin W _ (l g)

open Classical in
variable (W) in
def arc (l : Dir p G) : Iwasawa W G →+* (Iwasawa W G)⟦X⟧ := if h : ∃ F, ArcSpec (W := W) l F then h.choose else PowerSeries.C

def ser {R : Type} [CommRing R] [Algebra W R] (f : Iwasawa W G →ₐ[W] R) (l : Dir p G) : Iwasawa W G →+* R⟦X⟧ :=
  (map (f : Iwasawa W G →+* R)).comp (arc W l)

theorem map_ser {R R' : Type} [CommRing R] [Algebra W R] [CommRing R'] [Algebra W R'] (f : Iwasawa W G →ₐ[W] R)
    (j : R →ₐ[W] R') (l : Dir p G) (x) : map (j : R →+* R') (ser f l x) = ser (j.comp f) l x := rfl

variable [CA.IsCNL W] [PComplete p W] [IsFiniteZpModule p G] [IsFiniteZpModule p H]

theorem mem_max {R : Type} [CommRing R] [IsLocalRing R] {x : R⟦X⟧} : x ∈ maximalIdeal R⟦X⟧ ↔ constantCoeff x ∈ maximalIdeal R :=
  isUnit_iff_constantCoeff.not

omit [Algebra ℤ_[p] W] [Fact p.Prime] in
theorem of_sub_one_mem (g : G) : of W g - 1 ∈ maximalIdeal (Iwasawa W G) := by simp [Iwasawa.isUnit_iff]

theorem arcSpec (l : Dir p G) : ArcSpec l (arc W l) := by
  have : IsAdicComplete (maximalIdeal (Iwasawa W G)⟦X⟧) (Iwasawa W G)⟦X⟧ := CA.isAdicComplete_mvPowerSeries Unit
  let χ : G →* (Iwasawa W G)⟦X⟧ := ⟨⟨fun g => PowerSeries.C (of W g) * bin W _ (l g), by simp⟩,
    fun a b => by simp only [map_mul, bin_mul]; ring⟩
  have hc : AdicCont (maximalIdeal _) χ.toHomUnits := AdicCont.of_sub_one_mem
    (by rw [mem_max, map_natCast]; exact PComplete.mem_maximalIdeal p _)
    fun g => mem_max.2 (by simpa [χ] using of_sub_one_mem (W := W) g)
  have h : ∃ F, ArcSpec (W := W) l F := ⟨Iwasawa.eval (PowerSeries.C.comp (algebraMap W _)) _ _ hc,
    fun a => eval_algebraMap _ _ _ _ a, fun g => eval_of _ _ _ _ g⟩
  rw [arc, dif_pos h]; exact h.choose_spec

section ser
variable {R : Type} [CommRing R] [Algebra W R] (f : Iwasawa W G →ₐ[W] R) (l : Dir p G)

@[simp] theorem ser_algebraMap (a : W) : ser f l (algebraMap W _ a) = PowerSeries.C (algebraMap W R a) := by
  simp [ser, (arcSpec l).1]

@[simp] theorem ser_of (g : G) : ser f l (of W g) = PowerSeries.C (f (of W g)) * bin W R (l g) := by
  simp [ser, (arcSpec l).2]

@[simp] theorem constantCoeff_ser (x) : constantCoeff (ser f l x) = f x := by
  have : RingHom.id _ = constantCoeff.comp (arc W l) := ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    of_sub_one_mem (by simp [(arcSpec l).1]) (by simp [(arcSpec l).2])
  exact (congrArg f (DFunLike.congr_fun this x)).symm

theorem ser_push (φ : H →ₜ* G) (x) : ser f l (push W φ x) = ser (f.comp (push W φ)) (l.comp φ) x := by
  have : ser (push W φ) (l.comp φ) = (arc W l).comp (push W φ).toRingHom := ringHom_ext' (maximalIdeal _)
    (by rw [mem_max, map_natCast]; exact PComplete.mem_maximalIdeal p _)
    (fun g => mem_max.2 (by simpa using of_sub_one_mem (W := W) (φ g))) (by simp [(arcSpec l).1]) (by simp [(arcSpec l).2])
  rw [← map_ser, this]; rfl

end ser

variable (W κ p) in
def coord (g : G) : PolyFn.additive κ (Dir p G) :=
  ⟨fun l => algebraMap W κ (algebraMap ℤ_[p] W (l g).toAdd), fun a b => by
    change algebraMap W κ (algebraMap ℤ_[p] W ((a g).toAdd + (b g).toAdd)) = _
    rw [map_add, map_add]⟩

variable [CharZero κ] {f : Iwasawa W G →ₐ[W] κ}

theorem Smooth.poly (hf : Smooth f) (n : ℕ) (x) : (fun l : Dir p G => coeff n (ser f l x)) ∈ PolyFn.sub κ (Dir p G) := by
  have hb : ∀ g n, (fun l : Dir p G => coeff n (bin W κ (l g))) ∈ PolyFn.sub κ (Dir p G) := by
    intro g n
    convert PolyFn.mem ((n.factorial : κ)⁻¹ • Polynomial.aeval (PolyFn.lin (coord p W κ g)) (descPochhammer ℤ n)) using 2 with l
    have := congrArg ((algebraMap W κ).comp (algebraMap ℤ_[p] W)).toIntAlgHom
      (Ring.descPochhammer_eq_factorial_smul_choose (l g).toAdd n)
    rw [← Polynomial.aeval_eq_smeval, ← Polynomial.aeval_algHom_apply, map_nsmul] at this
    rw [map_smul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), ← nsmul_eq_mul, coeff_bin]
    exact this.symm.trans (Polynomial.aeval_algHom_apply (PolyFn.ev (κ := κ) l).toRingHom.toIntAlgHom (PolyFn.lin (coord p W κ g)) _)
  obtain ⟨U, hU⟩ := hf
  induction n using Nat.strong_induction_on generalizing x with | _ n ih => ?_
  revert x
  refine measure_induction U (fun x y a b => ?_) (fun a g => ?_) fun r u hu => ?_
  · simp only [map_add]; exact add_mem a b
  · simp only [map_mul, ser_algebraMap, ser_of, coeff_C_mul]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (hb g n) _) _
  · simp only [map_mul, map_sub, ser_of, hU u hu, map_one, one_mul, coeff_mul]
    rw [← Finset.sum_fn]
    refine sum_mem fun i hi => ?_
    replace hi : i.1 + i.2 = n := by simpa using hi
    by_cases h : i.2 = 0
    · convert zero_mem (PolyFn.sub κ (Dir p G)); simp [h]
    · exact mul_mem (ih i.1 (by omega) r) (sub_mem (hb u _) (Subalgebra.algebraMap_mem _ _))

theorem series_ext {V : Type} [Group V] {a b : (PolyFn κ V)⟦X⟧}
    (h : ∀ l : V, map (PolyFn.ev (κ := κ) l).toRingHom a = map (PolyFn.ev l).toRingHom b) : a = b :=
  PowerSeries.ext fun n => PolyFn.ext fun l => congrArg (coeff n) (h l)

open Classical in
variable (p f) in
def tay : Iwasawa W G →+* (PolyFn κ (Dir p G))⟦X⟧ :=
  if h : ∃ F : Iwasawa W G →+* (PolyFn κ (Dir p G))⟦X⟧, ∀ l x, map (PolyFn.ev l).toRingHom (F x) = ser f l x then h.choose
  else (algebraMap κ _).comp f.toRingHom

theorem Smooth.ev_tay (hf : Smooth f) (l : Dir p G) (x) : map (PolyFn.ev l).toRingHom (tay p f x) = ser f l x := by
  obtain ⟨F, hF⟩ : ∃ F : Iwasawa W G → (PolyFn κ (Dir p G))⟦X⟧, ∀ l x, map (PolyFn.ev l).toRingHom (F x) = ser f l x :=
    ⟨fun x => PowerSeries.mk fun n => PolyFn.mk _ (hf.poly n x), fun l x => by ext n; simp⟩
  have h : ∃ F : Iwasawa W G →+* (PolyFn κ (Dir p G))⟦X⟧, ∀ l x, map (PolyFn.ev l).toRingHom (F x) = ser f l x :=
    ⟨RingHom.mk' ⟨⟨F, series_ext fun l => by simp only [hF, map_one]⟩, fun _ _ => series_ext fun l => by simp only [hF, map_mul]⟩
      fun x y => series_ext (a := F (x + y)) (b := F x + F y) fun l => by simp only [hF, map_add], hF⟩
  rw [tay, dif_pos h]; exact h.choose_spec l x

theorem Smooth.ev_coeff (hf : Smooth f) (l : Dir p G) (n : ℕ) (x) :
    PolyFn.ev l (coeff n (tay p f x)) = coeff n (ser f l x) := congrArg (coeff n) (hf.ev_tay l x)

theorem Smooth.constantCoeff_tay (hf : Smooth f) (x) : constantCoeff (tay p f x) = algebraMap κ _ (f x) :=
  PolyFn.ext fun l => by simpa using hf.ev_coeff l 0 x

theorem Smooth.lead_of (hf : Smooth f) {g : G} (h : f (of W g) = 1) :
    Lead 1 (tay p f (of W g - 1)) (PolyFn.lin (coord p W κ g)) := by
  convert Lead.one (a := tay p f (of W g - 1)) (by rw [hf.constantCoeff_tay]; simp [h])
  ext l
  rw [hf.ev_coeff]; simp [h, coeff_bin, coord]

variable (p κ) in
def restr (φ : H →ₜ* G) : PolyFn κ (Dir p H) →ₐ[κ] PolyFn κ (Dir p G) :=
  PolyFn.pull κ (MonoidHom.mk' (fun l : Dir p G => l.comp φ) fun _ _ => rfl)

theorem Smooth.tay_push (hf : Smooth f) (φ : H →ₜ* G) (x) :
    tay p f (Iwasawa.push W φ x) = map (restr p κ φ).toRingHom (tay p (f.comp (Iwasawa.push W φ)) x) :=
  series_ext fun l => by rw [hf.ev_tay, ser_push, ← (hf.push φ).ev_tay]; rfl

end ArtinSoluble.C
