import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Defs
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Genus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open SectionsAndComplements.FunctionField₂ Forms Module AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped IntermediateField TensorProduct

namespace ResidueBound

section Closed
variable {κ L : Type} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L] [Algebra (RatFunc κ) L]
  [FiniteDimensional (RatFunc κ) L] [IsScalarTower κ (RatFunc κ) L] {g : ℕ}

theorem dim_le_of_deg_le (hg : IsRiemannGenus κ L g) {E : Dv κ L} {m : ℤ} (hE : deg E ≤ m) (hm : 2 * g ≤ m) :
    (dm κ (LL E) : ℤ) ≤ m + 1 - g := by
  obtain ⟨P⟩ := exists_place (k := κ) (F := L)
  have hdeg : deg (E + Finsupp.single P (m - deg E)) = m := by rw [deg_add, deg_single]; ring
  have h₁ := riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := E + Finsupp.single P (m - deg E)) (by omega)
  have h₂ := riemannRochDim_mono (le_add_of_nonneg_right (a := E)
    ((Finsupp.single_nonneg (i := P)).2 (sub_nonneg.2 hE)))
  omega

theorem le_ord_of_polesLE {f t : L} {N : ℕ} (h : PolesLE κ f t N) (hf : f ≠ 0)
    (P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ L) : -(N * poleDivisor₇ κ t P) ≤ ord P f := by
  obtain ⟨π, hπ⟩ := exists_isUnif_thm P
  refine ((val_le_zpow_iff P hπ f _).1 ((h P.1 ⟨P.2.2, P.2.1⟩).trans ?_)).resolve_left hf
  rw [← mul_neg, zpow_mul', zpow_natCast]
  exact pow_le_pow_left₀ zero_le (max_le
    ((or_le P hπ 0 _).2 (neg_nonpos.2 (poleDivisor_apply_nonneg₂ t P)) |>.trans' (zpow_zero _).ge)
    ((val_le_zpow_iff P hπ t _).2 (.inr (pr_pd_le t P)))) N

theorem card_add_genus_le (hg : IsRiemannGenus κ L g) {t u : L} (ht : Transcendental κ t) (hu : u ≠ 0)
    {N e n : ℕ} (hN : 2 * g ≤ N) (he : 0 < e) {f : Fin n → L} (hf : LinearIndependent κ f)
    (h : ∀ i, PolesLE κ (u * f i ^ e) t (e * N)) : n + g ≤ N * finrank κ⟮t⟯ L + 1 := by
  obtain ⟨_, hd⟩ := finrank_eq_deg_poleDivisor₂ ht
  have he' : (0 : ℤ) < e := Int.natCast_pos.2 he
  let A : Dv κ L := (e * N : ℤ) • poleDivisor₇ κ t + dv κ u
  let E : Dv κ L := A.mapRange (· / (e : ℤ)) (Int.zero_ediv _)
  have hE : deg E ≤ N * finrank κ⟮t⟯ L := by
    have := deg_mono (show (e : ℤ) • E ≤ A from fun P => Int.mul_ediv_self_le he'.ne')
    rw [deg_add, deg_smul, deg_smul, deg_principal_divisor_eq_zero₃, add_zero, mul_assoc, ← hd] at this
    exact le_of_mul_le_mul_left this he'
  have hmem (i) : f i ∈ RiemannRochSubmodule₅ E := (mem_riemannRochSpace _ _).2 <| .inr fun P => by
    have h0 := pow_ne_zero e (hf.ne_zero i)
    have := le_ord_of_polesLE (h i) (mul_ne_zero hu h0) P
    rw [ord_mul P hu h0, ord_pow, Nat.cast_mul] at this
    refine neg_le.1 (Int.le_ediv_of_mul_le he' ?_)
    change _ ≤ e * N * poleDivisor₇ κ t P + ord P u
    linarith
  have := finiteDimensional_riemannRochSpace₂ E
  have hind : LinearIndependent κ fun i => (⟨f i, hmem i⟩ : RiemannRochSubmodule₅ E) := .of_comp (RiemannRochSubmodule₅ E).subtype hf
  have h₁ := hind.fintype_card_le_finrank
  have h₂ := dim_le_of_deg_le hg hE
    (by exact_mod_cast hN.trans (Nat.le_mul_of_pos_right N finrank_pos))
  rw [Fintype.card_fin, ← riemannRochDim_eq_finrank] at h₁
  zify
  omega

end Closed

theorem exists_compositum (K κ R : Type) [Field K] [Field κ] [Field R] [Algebra K κ] [Algebra K R] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra κ L) (_ : Algebra R L),
      IsScalarTower K κ L ∧ IsScalarTower K R L ∧
        ∀ a, a ∈ Submodule.span κ (Set.range (algebraMap R L)) := by
  obtain ⟨L, _, _, φ, hφ⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : κ ⊗[K] R →ₐ[K] L),
      Function.Surjective φ := by
    obtain ⟨I, _⟩ := Ideal.exists_maximal (κ ⊗[K] R)
    exact ⟨_, Ideal.Quotient.field I, _, _, Ideal.Quotient.mkₐ_surjective K I⟩
  let := (φ.comp Algebra.TensorProduct.includeLeft).toRingHom.toAlgebra
  let := (φ.comp Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
  refine ⟨L, _, _, ‹_›, ‹_›, .of_algHom _, .of_algHom _, hφ.forall.2 fun a => ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul c r =>
    rw [← mul_one c, ← one_mul r, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨r, rfl⟩)

section Compositum
variable {K κ R L : Type} [Field K] [Field κ] [Field R] [Field L] [Algebra K κ] [Algebra K R]
  [Algebra K L] [Algebra κ L] [Algebra R L] [IsScalarTower K κ L] [IsScalarTower K R L]

theorem finrank_le (hL : ∀ a, a ∈ Submodule.span κ (Set.range (algebraMap R L))) (t : R)
    [FiniteDimensional K⟮t⟯ R] : FiniteDimensional κ⟮algebraMap R L t⟯ L ∧
      finrank κ⟮algebraMap R L t⟯ L ≤ finrank K⟮t⟯ R := by
  let b := finBasis K⟮t⟯ R
  have hle : K⟮t⟯ ≤ (κ⟮algebraMap R L t⟯.restrictScalars K).comap (IsScalarTower.toAlgHom K R L) :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self κ _)
  let S := Submodule.span κ⟮algebraMap R L t⟯ (Set.range fun i => algebraMap R L (b i))
  have hR (r : R) : algebraMap R L r ∈ S := by
    rw [← b.sum_repr r, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact S.smul_mem ⟨_, hle (b.repr r i).2⟩ (Submodule.subset_span ⟨i, rfl⟩)
  have hS : S = ⊤ := top_unique fun a _ =>
    (Submodule.span_le (p := S.restrictScalars κ)).2 (Set.range_subset_iff.2 hR) (hL a)
  exact ⟨⟨hS ▸ Submodule.fg_span (Set.finite_range _)⟩, by simpa using finrank_le_of_span_eq_top hS⟩

theorem polesLE_algebraMap {f t : R} {N : ℕ} (h : PolesLE K f t N) :
    PolesLE κ (algebraMap R L f) (algebraMap R L t) N := by
  intro P hP
  by_cases hf : algebraMap R L f ∈ P
  · exact ((P.valuation_le_one_iff _).2 hf).trans (one_le_pow₀ (le_max_left _ _))
  let Q := P.comap (algebraMap R L)
  have hQ : Q.valuation.IsEquiv (P.valuation.comap (algebraMap R L)) :=
    Valuation.isEquiv_iff_val_le_one.2 (by simp [Q, ValuationSubring.valuation_le_one_iff])
  have := h Q ⟨fun e => hf (e.ge (ValuationSubring.mem_top f)), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K κ L]
    exact hP.mem _⟩
  rcases max_choice 1 (Q.valuation t) with e | e <;> rw [e] at this
  · exact absurd ((Q.valuation_le_one_iff f).1 (by rwa [one_pow] at this)) hf
  · rw [← map_pow, hQ, map_pow] at this
    exact this.trans (pow_le_pow_left₀ zero_le (le_max_right _ _) N)

end Compositum

theorem eventually_card_add_genus_le (p : ℕ) [Fact p.Prime] {K R : Type} [Field K] [Field R]
    [Algebra K R] [CharP R p] [PerfectField K] (hK : ∀ a : K, IsIntegral ℤ a)
    (hconst : ∀ a : R, IsAlgebraic K a → a ∈ (algebraMap K R).range) {t : R} (ht : ¬ IsIntegral ℤ t)
    [FiniteDimensional K⟮t⟯ R] {g : ℕ} (hg : g ≤ genus K R) :
    ∀ᶠ N in Filter.atTop, ∀ (e n : ℕ) (u : R) (f : Fin n → R), 0 < e → u ≠ 0 →
      LinearIndependent K f → (∀ i, PolesLE K (u * f i ^ e) t (e * N)) →
      n + g ≤ N * finrank K⟮t⟯ R + 1 := by
  obtain ⟨κ, _, _, _, _⟩ : ∃ (κ : Type) (_ : Field κ) (_ : Algebra K κ),
      IsAlgClosed κ ∧ Algebra.IsAlgebraic K κ := ⟨AlgebraicClosure K, _, _, inferInstance, inferInstance⟩
  obtain ⟨L, _, _, _, _, _, _, hL⟩ := exists_compositum K κ R
  have : Algebra.IsIntegral ℤ K := ⟨hK⟩
  have hκ : Algebra.IsIntegral ℤ κ := .trans K
  have : CharP κ p := (Algebra.charP_iff K κ p).1 ((Algebra.charP_iff K R p).2 ‹_›)
  have ht' : Transcendental κ (algebraMap R L t) := fun h =>
    ht ((isIntegral_trans (R := ℤ) _ h.isIntegral).tower_bot (algebraMap R L).injective)
  obtain ⟨hfin, hdeg⟩ := finrank_le (K := K) hL t
  obtain ⟨_, _, _, d, x, hx⟩ := coordinateStep κ L ⟨⟨_, ht', hfin⟩, fun a ha =>
    minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))⟩
  obtain ⟨γ, hγ, hG⟩ := (canonicalStep p κ { F := L }).2.1
  have hgγ : g ≤ γ := Nat.cast_le.1 (hg.trans
    ((GenusBound.genus_le (C := { F := L }) p hx hK hκ.1 hconst (algebraMap R L)).trans hγ.le))
  filter_upwards [Filter.eventually_ge_atTop (2 * γ)] with N hN e n u f he hu hf h
  have := card_add_genus_le (L := L) hG ht' ((map_ne_zero (algebraMap R L)).2 hu) hN he
    (GenusBound.linearIndependent_algebraMap hconst hf) fun i => by
      simpa only [map_mul, map_pow] using polesLE_algebraMap (κ := κ) (L := L) (h i)
  have := Nat.mul_le_mul_left N hdeg
  omega

end ResidueBound

theorem residueBoundStep : ResidueBoundStep := by
  intro p _ R _ _ t g ht _ hg
  have := Subfield.fintypeBot R p
  have : PerfectField (primeClosure R) := Algebra.IsAlgebraic.perfectField (⊥ : Subfield R)
  exact ResidueBound.eventually_card_add_genus_le p (K := primeClosure R)
    (fun a => isIntegral_trans (A := (⊥ : Subfield R)) a (Algebra.IsIntegral.isIntegral a))
    (fun a ha => ⟨⟨a, mem_algebraicClosure_iff.2 (ha.restrictScalars _)⟩, rfl⟩) ht hg

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
