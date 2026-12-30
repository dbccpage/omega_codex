import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.FrobeniusDense
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.PrimeSums
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.JordanHolder

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField Filter Topology Matrix Polynomial

namespace Chebotarev
open PrimeSums

section characters
variable {G k : Type} [Group G] [Field k] {d : ℕ}

theorem exists_eq_smul_one [IsAlgClosed k] {u : G →* GL (Fin d) k} (hu : AbelianCuspForms.Irreducible u)
    {A : Matrix (Fin d) (Fin d) k} (hA : ∀ g, (u g).val * A = A * (u g).val) :
    ∃ c : k, A = c • 1 := by
  have : NeZero d := ⟨hu.1.ne'⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A.mulVecLin
  have h := (hu.2 (Module.End.eigenspace A.mulVecLin c) fun g x hx => by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
    rw [mulVec_mulVec, ← hA, ← mulVec_mulVec, hx, mulVec_smul]).resolve_left hc
  refine ⟨c, ext_iff_mulVec.2 fun x => ?_⟩
  simpa [smul_mulVec] using Module.End.mem_eigenspace_iff.1 (Submodule.eq_top_iff'.1 h x)

variable [Fintype G]

variable (G k) in
theorem exists_regular :
    ∃ t : G →* GL (Fin (Fintype.card G)) k, ∀ g ≠ 1, (t g).val.trace = 0 := by
  refine ⟨(permMatrixHom.comp ((Fintype.equivFin G).permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom G G))).toHomUnits, fun g hg => Finset.sum_eq_zero fun i _ => ?_⟩
  obtain ⟨x, rfl⟩ := (Fintype.equivFin G).surjective i
  simp [Equiv.symm_apply_eq, hg]

variable [IsAlgClosed k] {u : G →* GL (Fin d) k}

theorem eq_one_of_sum_trace_ne_zero (hu : AbelianCuspForms.Irreducible u) (h : ∑ x, (u x).val.trace ≠ 0)
    (g : G) : u g = 1 := by
  have hl (g) : (u g).val * ∑ x, (u x).val = ∑ x, (u x).val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (.mulLeft g) _ _ (by simp)
  obtain ⟨c, hc⟩ := exists_eq_smul_one hu (A := ∑ x, (u x).val) fun g => by
    rw [hl, Finset.sum_mul, eq_comm]
    exact Fintype.sum_equiv (.mulRight g) _ _ (by simp)
  rw [← trace_sum, hc, trace_smul] at h
  exact Units.ext (smul_right_injective _ (left_ne_zero_of_smul h) (by simpa [hc] using hl g))

theorem exists_central_character (hu : AbelianCuspForms.Irreducible u) (g : G) :
    ∃ c : k, ∀ x, c * (u x).val.trace = ∑ y, (u (x * (y * g * y⁻¹))).val.trace := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one hu (A := ∑ y, (u (y * g * y⁻¹)).val) fun x => by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Units.val_mul, ← map_mul]
    refine Fintype.sum_equiv (.mulLeft x) _ _ fun y => ?_
    congr 2
    simp [mul_assoc]
  refine ⟨c, fun x => ?_⟩
  simp only [map_mul u x, Units.val_mul, ← trace_sum, ← Finset.mul_sum, hc]
  simp

end characters

variable {K : Type} [Field K] [NumberField K] {ℓ n d : ℕ} [Fact ℓ.Prime]

theorem isFrobenius_iff {v : Place K} {σ : GaloisGroup K} :
    IntegralRep.IsFrobenius v σ ↔ IsFrobenius v σ := exists_congr fun _ => and_assoc

theorem isOfFinOrder_of_mem_roots {s : AbelianCuspForms.Rep K ℓ d} {t : AbelianCuspForms.Rep K ℓ n}
    (hs : IsSubquotient s t) {σ : GaloisGroup K} (hσ : IsOfFinOrder (t σ)) {z : PadicAlgCl ℓ}
    (hz : z ∈ (s σ).val.charpoly.roots) : IsOfFinOrder z := by
  obtain ⟨m, hm, h⟩ := hσ.exists_pow_eq_one
  have hz := spectrum.pow_mem_pow _ m (mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz))
  rw [← Units.val_pow_eq_pow_val, ← map_pow, Series.eq_one_of_isSubquotient hs (by rwa [map_pow]),
    mem_spectrum_iff_isRoot_charpoly, Units.val_one, charpoly_one, IsRoot, eval_pow] at hz
  exact isOfFinOrder_iff_pow_eq_one.2
    ⟨m, hm, by simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero hz⟩

theorem isWeilInteger_zero (q : ℕ) {z : PadicAlgCl ℓ} (hz : IsOfFinOrder z) :
    IntegralRep.IsWeilInteger q 0 z := by
  obtain ⟨m, hm, h⟩ := hz.exists_pow_eq_one
  refine ⟨.of_pow hm (h ▸ isIntegral_one), fun w hw => ?_⟩
  have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z (p := X ^ m - 1) (by simp [h]))
    (mem_aroots.1 hw).2
  simpa using Complex.norm_eq_one_of_pow_eq_one (ζ := w) (by simpa [sub_eq_zero] using this) hm.ne'

def singleSeries {U : IntegralRep.Rep K ℓ d} (hU : U.IsIrreducible) : U.Series where
  r := 1
  V := ![⊥, ⊤]
  first := rfl
  last := rfl
  dim _ := d
  factor _ := U
  irreducible _ := hU
  quotient := Fin.forall_fin_one.2
    ⟨.id, ⟨fun _ _ _ => Submodule.mem_top, Submodule.map_id _, fun _ _ _ => rfl⟩, by simp⟩

open Classical in
theorem hasMean_trace (h : IntegralRep.Theorems K ℓ) {ρ : IntegralRep.Rep K ℓ n} (hρ : ρ.IsIntegral)
    (hfin : ∀ σ, IsOfFinOrder (ρ.toHom σ)) {s : AbelianCuspForms.Rep K ℓ d} (hs : AbelianCuspForms.Irreducible s)
    (hsρ : IsSubquotient s ρ.toHom) (ι : PadicAlgCl ℓ →+* ℂ) {φ : Place K → GaloisGroup K}
    (hφ : ∀ v, IntegralRep.IsFrobenius v (φ v)) :
    HasMean (fun v => ι (s (φ v)).val.trace) (if ∀ σ, s σ = 1 then 1 else 0) := by
  let U : IntegralRep.Rep K ℓ d := ⟨s, ρ.unramified.mono fun v hv 𝔓 h𝔓 σ hσ =>
    Series.eq_one_of_isSubquotient hsρ (hv 𝔓 h𝔓 σ hσ)⟩
  have hU : U.IsPiece ρ 0 := by
    rintro e T ⟨hT, V, π, h⟩
    have hTρ : IsSubquotient T.toHom ρ.toHom :=
      Series.isSubquotient_trans ⟨V, π, h.1, h.2, h.3⟩ hsρ
    have ⟨V, π, h⟩ := hTρ
    exact ⟨⟨hT, V, π, h.1, h.2.1, h.2.2⟩, fun v σ _ _ z hz =>
      isWeilInteger_zero _ (isOfFinOrder_of_mem_roots hTρ (hfin σ) hz)⟩
  obtain ⟨S, hS⟩ : ∃ S, ρ.IsOmitted U S := ⟨_, (h.basics.good ρ).union U.unramified,
    fun v hv => not_not.1 (not_or.1 hv).1, fun v hv => not_not.1 (not_or.1 hv).2⟩
  obtain ⟨F, hF⟩ := (h.riemannForPieces n d ρ U 0 hρ hU (singleSeries hs) ι).2.1 S hS
  have hcount : ((singleSeries (U := U) hs).count 0 : ℂ) = if ∀ σ, s σ = 1 then 1 else 0 := by
    change (Nat.card {_i : Fin 1 // ∀ σ, (s σ).val = IntegralRep.cyclotomic ℓ σ ^ 0 • 1} : ℂ) = _
    simp only [pow_zero, one_smul, Units.val_eq_one]
    split_ifs with h <;> simp only [h] <;> simp
  simp only [← hcount, trace_eq_sum_roots_charpoly, map_multiset_sum]
  refine hasMean_of_hasProd (d := d) (F := fun x => F x) (fun v => ?_) (fun v => ?_) hS.finite ?_
    (by simpa using hF.pole .zero) fun x hx => ?_
  · simpa using (s (φ v)).val.charpoly.card_roots'
  · exact Multiset.forall_mem_map_iff.2 fun z hz =>
      (ι.toMonoidHom.isOfFinOrder (isOfFinOrder_of_mem_roots hsρ (hfin _) hz)).norm_eq_one
  · exact (hF.holomorphic.continuousOn.continuousAt ((isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds (by simp))).comp Complex.continuous_ofReal.continuousAt
  · have hp := hF.hasProd x (by simpa using hx)
    simp only [Nat.zero_div, Nat.cast_zero, sub_zero] at hp
    refine HasProd.congr_fun hp fun v => ?_
    rw [IntegralRep.Rep.eulerFactor, h.basics.unramified U v _ (hS.unramified v v.2) (hφ v),
      (IsAlgClosed.splits _).roots_map, weight, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_neg]
    rfl

theorem densityOne_of_forall {S : Set (Place K)} (h : ∀ v, v ∈ S) : IntegralRep.DensityOne S := by
  obtain ⟨I, hI, hI'⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField K)
  refine tendsto_atTop_of_eventually_const (i₀ := I.absNorm) fun x hx => ?_
  simp only [h, true_and]
  exact div_self (Nat.cast_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := ⟨I, hI', hI⟩) hx
    ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) x).preimage (f := fun v : Place K => v.asIdeal)
      fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext)))

theorem exists_isConj (h : IntegralRep.Theorems K ℓ) {S : Set (Place K)}
    (hS : S.HasDirichletDensity 1) (G : Type) [Group G] [Fintype G] (p : GaloisGroup K →* G)
    (hp : Function.Surjective p) (hcont : IsLocallyConstant p)
    (hunr : ∀ᶠ v in cofinite, ∀ σ, IsInertia v σ → p σ = 1) (g : G) :
    ∃ v ∈ S, ∃ φ, IsFrobenius v φ ∧ IsConj g (p φ) := by
  classical
  obtain ⟨ι⟩ := h.basics.embedding
  choose φ hφ using h.basics.frobenius
  obtain ⟨t, ht⟩ := exists_regular G (PadicAlgCl ℓ)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : IntegralRep.Rep K ℓ (Fintype.card G), ∀ σ, ρ.toHom σ = t (p σ) :=
    ⟨⟨⟨t.comp p, (hcont.comp t).continuous⟩, hunr.mono fun v hv 𝔓 h𝔓 σ hσ =>
      (congrArg t (hv σ ⟨𝔓, h𝔓.1, h𝔓.2, hσ⟩)).trans t.map_one⟩, fun _ => rfl⟩
  have hint : ρ.IsIntegral := by
    refine ⟨0, Fintype.card G, densityOne_of_forall fun v σ _ => ?_⟩
    rw [IntegralRep.Rep.mat, hρ]
    by_cases hσ : p σ = 1
    · exact ⟨Fintype.card G, by simp [hσ]⟩
    · exact ⟨0, by simp [ht _ hσ]⟩
  obtain ⟨r, m, s, hs, hchar⟩ := jordanHolder K ℓ _ ρ.toHom
  have hmean (i) := hasMean_trace h hint
    (fun σ => hρ σ ▸ t.isOfFinOrder (isOfFinOrder_of_finite _)) (hs i).1 (hs i).2 ι hφ
  have hlift (i) : ∃ u : G →* GL (Fin (m i)) (PadicAlgCl ℓ), ∀ σ, u (p σ) = s i σ :=
    ⟨p.liftOfSurjective hp ⟨(s i).toMonoidHom, fun σ hσ => Series.eq_one_of_isSubquotient (hs i).2
      (by rw [hρ, p.mem_ker.1 hσ, map_one])⟩, p.liftOfRightInverse_comp_apply _ _ _⟩
  choose u hu using hlift
  have hirr (i) : AbelianCuspForms.Irreducible (u i) :=
    ⟨(hs i).1.1, fun V hV => (hs i).1.2 V fun σ => hu i σ ▸ hV (p σ)⟩
  have htr : ∀ x, ∑ i, (u i x).val.trace = (t x).val.trace := hp.forall.2 fun σ => by
    simp only [hu, ← hρ, trace_eq_neg_charpoly_nextCoeff, hchar, Finset.sum_neg_distrib]
    rw [Monic.nextCoeff_prod _ _ fun _ _ => charpoly_monic _]
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, ∑ x, (u j x).val.trace ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [Finset.sum_comm, funext htr, Fintype.sum_eq_single 1 ht]
    simp
  replace hj (σ) : s j σ = 1 := hu j σ ▸ eq_one_of_sum_trace_ne_zero (hirr j) hj _
  have hone : HasMean (fun _ : Place K => 1) (m j : ℂ)⁻¹ := by
    simpa [hj, (hirr j).1.ne'] using (hmean j).const_mul (m j : ℂ)⁻¹
  choose c hc using fun i => exists_central_character (hirr i) g⁻¹
  by_contra! hg
  have hzero := (HasMean.sum fun i => (hmean i).const_mul (ι (c i))).eq_zero hone hS <|
    .of_forall fun v hv => by
      simp only [← map_mul, ← map_sum, ← hu, hc, _root_.map_eq_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => (htr _).trans (ht _ fun hy => ?_)
      exact hg v hv _ (isFrobenius_iff.1 (hφ v))
        (isConj_iff.2 ⟨y, by rw [eq_inv_of_mul_eq_one_left hy]; group⟩)
  have htriv (i) (hi : ∀ σ, s i σ = 1) : c i = Fintype.card G := by
    have : ∀ x, u i x = 1 := hp.forall.2 fun σ => (hu i σ).trans (hi σ)
    simpa [this, (hirr i).1.ne'] using hc i 1
  simp +contextual only [mul_ite, mul_one, mul_zero, htriv, implies_true, map_natCast] at hzero
  rw [← Finset.sum_filter, Finset.sum_const] at hzero
  exact smul_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hzero

end Chebotarev

theorem chebotarev (h : IntegralRep.Main) : Step.Chebotarev :=
  fun K _ _ _ hS => FrobeniusDense.dense_of_isConj (Chebotarev.exists_isConj (h K 2) hS)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
