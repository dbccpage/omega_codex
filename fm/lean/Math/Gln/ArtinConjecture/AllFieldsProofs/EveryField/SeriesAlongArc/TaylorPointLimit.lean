import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SeriesAlongArc.VariableSwap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open scoped An

section
variable {p : ℕ} [Fact p.Prime] {C : CompleteFieldOverPadicComplex p}

theorem continuous_algHom_of_finite (A : FiniteBanachAlgebra C) {B : Type} [NormedCommRing B] [NormedAlgebra C B] (σ : A →ₐ[C] B) : Continuous σ := by
  let : NontriviallyNormedField C := NontriviallyNormedField.ofNormNeOne
    ⟨algebraMap ℂ_[p] C (algebraMap ℚ_[p] ℂ_[p] p), (map_ne_zero _).2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), by
      rw [norm_algebraMap', norm_algebraMap']
      exact Padic.norm_p_lt_one.ne⟩
  exact σ.toLinearMap.continuous_of_finiteDimensional

theorem exists_dvd_ker (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A) : ∃ k : ℕ, ∀ a, PowerSeries.X ^ (k + 1) ∣ a → q a = 0 := by
  have hne : RingHom.ker q.toRingHom ≠ ⊥ := fun h => by
    have hinj : Function.Injective q.toLinearMap := (RingHom.injective_iff_ker_eq_bot q.toRingHom).2 h
    have : Module.Finite C (PowerSeries C) := Module.Finite.of_injective q.toLinearMap hinj
    have hli : LinearIndependent C fun n : ℕ => (PowerSeries.X : PowerSeries C) ^ n := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have h2 := congrArg (PowerSeries.coeff i) hg
      simp [map_sum, PowerSeries.coeff_X_pow, hi] at h2
      exact h2
    have hc := (hli.comp (Fin.val : Fin (Module.finrank C (PowerSeries C) + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
    simp at hc
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, hn⟩ : ∃ n, (PowerSeries.X : PowerSeries C) ^ n ∈ RingHom.ker q.toRingHom := by
    obtain ⟨n, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 PowerSeries.X_prime.irreducible
    exact ⟨n, (Ideal.mem_iff_of_associated e).1 ha⟩
  refine ⟨n, fun b hb => ?_⟩
  obtain ⟨d, rfl⟩ := hb
  have h0 : q ((PowerSeries.X : PowerSeries C) ^ n) = 0 := hn
  rw [map_mul, pow_succ, map_mul, h0, zero_mul, zero_mul]

theorem eq_of_trunc {a b : C⟦X⟧} (h : ∀ k : ℕ, PowerSeries.X ^ (k + 1) ∣ a - b) : a = b := by
  refine PowerSeries.ext fun n => sub_eq_zero.1 ?_
  rw [← map_sub]
  exact PowerSeries.X_pow_dvd_iff.1 (h n) n (Nat.lt_succ_self n)

theorem exists_factor {A₀ B : Type} [CommRing A₀] [Algebra C A₀] [CommRing B] [Algebra C B] (q₀ : C⟦X⟧ →ₐ[C] A₀) (q : C⟦X⟧ →ₐ[C] B)
    (hs : Function.Surjective q₀) (hk : ∀ a, q₀ a = 0 → q a = 0) : ∃ σ : A₀ →ₐ[C] B, ∀ a, σ (q₀ a) = q a := by
  have hl : RingHom.ker q₀.toRingHom ≤ RingHom.ker q.toRingHom := fun a ha => hk a ha
  let g : A₀ →+* B := RingHom.liftOfSurjective q₀.toRingHom hs ⟨q.toRingHom, hl⟩
  have hg : ∀ a, g (q₀ a) = q a := fun a => RingHom.liftOfRightInverse_comp_apply _ _ _ _ a
  exact ⟨⟨g, fun c => (congrArg g (q₀.commutes c)).symm.trans ((hg _).trans (q.commutes c))⟩, hg⟩
end

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
variable {A A' : Type} [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A]
  [NormedCommRing A'] [NormedAlgebra C A'] [CompleteSpace A'] [IsUltrametricDist A']

theorem tay_map (γ : Path 𝒯 t C m) {ι : Λ →+* A} {ι' : Λ →+* A'} (h : IsPoint ι) (h' : IsPoint ι') (σ : A →ₐ[C] A') (hσ : Continuous σ)
    (e : ∀ a, σ (ι a) = ι' a) (x : Iwasawa Λ 𝒯.G) (n : ℕ) : (γ.tay h' x).coeff n = σ ((γ.tay h x).coeff n) := by
  let := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have e' : σ.toRingHom.comp ι = ι' := RingHom.ext e
  change (γ.jet fun χ => ev ι' x χ).coeff n = σ ((γ.jet fun χ => ev ι x χ).coeff n)
  have hev : (fun χ : Chars 𝒯.G C => ev ι' x χ) = fun χ => σ (ev ι x χ) :=
    funext fun χ => by rw [h.map_ev σ hσ x χ, e']
  have hj : γ.jet (fun χ => σ (ev ι x χ)) = (γ.jet fun χ => ev ι x χ).map σ.toRingHom := by
    refine γ.jet_eq ((γ.hasSum_jet (Torus.holOn_ev h x)).mono fun z hz => ?_)
    simpa [Function.comp_def] using hz.map σ hσ
  rw [hev, hj, PowerSeries.coeff_map]
  rfl

theorem tay_algebraMap (γ : Path 𝒯 t C m) {ι : Λ →+* A} (h : IsPoint ι) (a : Λ) : γ.tay h (algebraMap Λ _ a) = PowerSeries.C (ι a) := by
  let := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  change γ.jet (fun χ => ev ι (algebraMap Λ _ a) χ) = _
  rw [show (fun χ : Chars 𝒯.G C => ev ι (algebraMap Λ _ a) χ) = fun _ => ι a from funext fun χ => ev_algebraMap (p := p) ι a χ]
  exact γ.jet_const (ι a)

variable [Algebra (Z2 p) Λ]

theorem exists_point {j : CompletedUnramifiedIntegers p K →+* Λ} {ι : Λ →+* C⟦X⟧} (arc : IsArc j ι) (pt : IsPoint (ctr ι)) (γ : Path 𝒯 t C m) :
    ∃ f : Iwasawa Λ 𝒯.G →+* PowerSeries (PowerSeries C), ctr f = γ.tay pt ∧ (∀ a, f (algebraMap _ _ a) = (ι a).map PowerSeries.C) ∧
      ∀ (A : FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A) (hq : IsPoint (q.toRingHom.comp ι)) (Φ : PowerSeries (PowerSeries C) →+* PowerSeries A),
        (∀ s n, (Φ s).coeff n = q (PowerSeries.mk fun k => (s.coeff k).coeff n)) → Φ.comp f = γ.tay hq := by
  choose A q qs qk using fun k : ℕ => exists_trunc C k
  have hp : ∀ k, IsPoint ((q k).toRingHom.comp ι) := fun k => (arc.isCoefficientCompatiblePoint_comp (q k)).point
  choose Φ hΦ using fun k => swap (q k)
  have inj : ∀ s s', (∀ k, Φ k s = Φ k s') → s = s' := fun s s' h => by
    refine PowerSeries.ext fun i => PowerSeries.ext fun n => ?_
    have : (PowerSeries.mk fun k => (s.coeff k).coeff n) = PowerSeries.mk fun k => (s'.coeff k).coeff n :=
      eq_of_trunc fun k => (qk k _).1 (by rw [map_sub, ← hΦ, ← hΦ, h, sub_self])
    simpa using congrArg (PowerSeries.coeff i) this
  have lim : ∀ e : Iwasawa Λ 𝒯.G, ∃ s, ∀ k, Φ k s = γ.tay (hp k) e := fun e => by
    choose L hL using fun (k n : ℕ) => qs k ((γ.tay (hp k) e).coeff n)
    have hD : ∀ k n, q k (PowerSeries.mk fun i => (L i n).coeff i) = (γ.tay (hp k) e).coeff n := fun k n => by
      rw [← hL k n, ← sub_eq_zero, ← map_sub, qk, PowerSeries.X_pow_dvd_iff]
      intro i hi
      rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
      obtain ⟨σ, hσ⟩ := exists_factor (q k) (q i) (qs k) fun a ha =>
        (qk i a).2 ((pow_dvd_pow _ hi).trans ((qk k a).1 ha))
      have h1 := tay_map γ (hp k) (hp i) σ (continuous_algHom_of_finite (A k) σ) (fun a => hσ (ι a)) e n
      rw [← hL i n, ← hL k n, hσ, ← sub_eq_zero, ← map_sub, qk, PowerSeries.X_pow_dvd_iff] at h1
      have h2 := h1 i (Nat.lt_succ_self i)
      rwa [map_sub, sub_eq_zero] at h2
    refine ⟨PowerSeries.mk fun i => PowerSeries.mk fun n => (L i n).coeff i, fun k => PowerSeries.ext fun n => ?_⟩
    rw [hΦ, ← hD k n]
    simp
  choose f hf using lim
  let f' : Iwasawa Λ 𝒯.G →+* PowerSeries (PowerSeries C) :=
    { toFun := f
      map_one' := inj _ _ fun k => by rw [hf, map_one, map_one]
      map_zero' := inj _ _ fun k => by rw [hf, map_zero, map_zero]
      map_mul' := fun a b => inj _ _ fun k => by rw [hf, map_mul, map_mul, hf, hf]
      map_add' := fun a b => inj _ _ fun k => by rw [hf, map_add, map_add, hf, hf] }
  refine ⟨f', RingHom.ext fun e => PowerSeries.ext fun n => ?_, fun a => inj _ _ fun k => PowerSeries.ext fun n => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_factor (q 0) ({ (PowerSeries.constantCoeff : C⟦X⟧ →+* C) with commutes' := fun c => by simp } : C⟦X⟧ →ₐ[C] C) (qs 0) fun a ha => by
      have := (qk 0 a).1 ha
      show PowerSeries.constantCoeff a = 0
      simpa [PowerSeries.X_dvd_iff] using this
    rw [tay_map γ (hp 0) pt σ (continuous_algHom_of_finite (A 0) σ) (fun a => hσ (ι a)) e n, ← hf e 0, hΦ, hσ]
    change (PowerSeries.coeff n) (PowerSeries.constantCoeff (f e)) = PowerSeries.constantCoeff _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  · change (Φ k (f _)).coeff n = _
    rw [hf, tay_algebraMap, hΦ]
    by_cases hn : n = 0
    · subst hn
      simp only [PowerSeries.coeff_C, if_true, PowerSeries.coeff_map]
      exact congrArg (q k) (PowerSeries.ext fun i => by simp)
    · simp only [PowerSeries.coeff_C, if_neg hn, PowerSeries.coeff_map]
      exact ((congrArg (q k) (PowerSeries.ext fun i => by simp)).trans (map_zero (q k))).symm
  · intro B r hr Ψ hΨ
    obtain ⟨k, hk⟩ := exists_dvd_ker B r
    obtain ⟨σ, hσ⟩ := exists_factor (q k) r (qs k) fun a ha => hk a ((qk k a).1 ha)
    refine RingHom.ext fun e => PowerSeries.ext fun n => ?_
    rw [tay_map γ (hp k) hr σ (continuous_algHom_of_finite (A k) σ) (fun a => hσ (ι a)) e n, ← hf e k, hΦ, hσ]
    exact hΨ _ n

end ArtinAllFieldsProofs.PowerSeriesAlongArc
