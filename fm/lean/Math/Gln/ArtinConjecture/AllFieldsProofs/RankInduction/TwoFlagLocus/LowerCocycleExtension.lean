import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.CocycleLifting
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Kronecker

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {B α : Type} [CommRing B] [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem low_mul {rk : α → ℤ} {X Y U : Matrix α α B} (h : ∀ i l, rk l < rk i → X i l = Y i l) (hU : ∀ i j, rk j < rk i → U i j = 0)
    (i l : α) (o : rk l < rk i) : (X * U) i l = (Y * U) i l := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases c : rk l < rk j
  · rw [hU j l c, mul_zero, mul_zero]
  · rw [h i j (by omega)]

theorem lift_low [IsCNL B] [IsDomain B] (hp : (p : B) ∈ maximalIdeal B) (ψ : ℤ_[p] →+* B) {v : F.Prime} (rk : α → ℤ)
    (inj : Function.Injective rk) (V : Dec v →* Matrix α α B) (cV : ∀ i j, IsCont B fun g => V g i j)
    (tV : ∀ g i j, rk j < rk i → V g i j = 0) (av : ∀ i l, ∃ g, V g i i ≠ ψ (F.ε g.1) * V g l l)
    (m : Dec v → Matrix α α B) (mc : ∀ i l, rk l < rk i → IsCont B fun g => m g i l)
    (mm : ∀ g h i l, rk l < rk i → m (g * h) i l = (V g * m h + m g * V h) i l) :
    ∃ u : B, u ≠ 0 ∧ ∃ N : Dec v → Matrix α α B, (∀ i l, IsCont B fun g => N g i l) ∧ (∀ g h, N (g * h) = V g * N h + N g * V h) ∧
      ∀ g i l, rk l < rk i → N g i l = u * m g i l := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), IsFractionRing B K := ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  have ij := IsFractionRing.injective B K
  obtain ⟨e, ec, e1, e2⟩ : ∃ e : Tate.Loc F.G v.place →* Dec v, Continuous e ∧ (∀ g, e (FlaggedLoci.toD v g) = g) ∧ ∀ g, FlaggedLoci.toD v (e g) = g :=
    ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _, fun _ => rfl, fun _ => rfl⟩
  let R0 : Dec v →* Matrix (α × α) (α × α) B :=
    { toFun := fun g => V g ⊗ₖ (V g⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun a b => by rw [_root_.mul_inv_rev, map_mul, map_mul, transpose_mul, mul_kronecker_mul] }
  have R0a (g i j) : R0 g i j = V g i.1 j.1 * V g⁻¹ j.2 i.2 := rfl
  let R : MatRep (Tate.Loc F.G v.place) (α × α) K := ((algebraMap B K).mapMatrix.toMonoidHom.comp R0).comp e
  have Ra (g i j) : R g i j = algebraMap B K (V (e g) i.1 j.1 * V (e g)⁻¹ j.2 i.2) := rfl
  have conj (g) (X : Matrix α α B) (i : α × α) : ∑ j, R0 g i j * X j.1 j.2 = (V g * X * V g⁻¹) i.1 i.2 := by
    simp only [R0a, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have dg (g h i) : V (g * h) i i = V g i i * V h i i := by
    rw [map_mul, Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    rcases lt_or_gt_of_ne (inj.ne hj) with o | o
    · rw [tV g i j o, zero_mul]
    · rw [tV h j i o, mul_zero]
  have vi (g : Dec v) : V g⁻¹ * V g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨N, hN, eN⟩ := tate_lift (A := B) (K := F.K) (w := v.place) hp R
    (fun i j => ((((cV i.1 j.1).mul ((cV j.2 i.2).comp continuous_inv)).algebraMap K).comp ec)) (fun i => rk i.1 - rk i.2)
    (fun g i j ne o => by
      rw [Ra]
      by_cases a : rk j.1 < rk i.1
      · simp [tV _ _ _ a]
      by_cases b : rk i.2 < rk j.2
      · simp [tV _ _ _ b]
      exact (ne (Prod.ext (inj (by omega)) (inj (by omega)))).elim)
    (fun i => by
      obtain ⟨g, hg⟩ := av i.1 i.2
      refine ⟨FlaggedLoci.toD v g, fun k => hg ?_⟩
      rw [Ra, Tate.ep_eq_map_eps hp ψ, map_inv, e1, inv_inv, Algebra.smul_def, ← map_mul, ← map_one (algebraMap B K)] at k
      have k := ij k
      have o : V g⁻¹ i.1 i.1 * V g i.1 i.1 = 1 := by rw [← dg, inv_mul_cancel, map_one, Matrix.one_apply_eq]
      change ψ (F.ε g.1) * _ = 1 at k
      linear_combination (-(V g i.1 i.1)) * k + ψ (F.ε g.1) * V g i.2 i.2 * o)
    (fun i => ¬ rk i.2 < rk i.1)
    (fun g i j a b => by
      rw [Ra]
      by_cases c : rk j.1 < rk i.1
      · simp [tV _ _ _ c]
      · simp [tV (e g)⁻¹ j.2 i.2 (by omega)])
    (fun g i => algebraMap B K ((m (e g) * V (e g)⁻¹) i.1 i.2))
    (fun i a => by
      refine IsCont.comp (h := fun g => algebraMap B K ((m g * V g⁻¹) i.1 i.2)) (IsCont.algebraMap K ?_) ec
      simp only [Matrix.mul_apply]
      refine IsCont.sum _ fun j _ => ?_
      by_cases c : rk i.2 < rk j
      · simp only [tV _ _ _ c, mul_zero]; exact .const _
      · exact (mc i.1 j (by omega)).mul ((cV j i.2).comp continuous_inv))
    (fun g h i a => by
      simp only [Ra, ← map_mul (algebraMap B K), ← map_sum, ← map_add, ← R0a, conj]
      congr 1
      rw [map_mul e, low_mul (mm (e g) (e h)) (tV _) _ _ (not_not.1 a), _root_.mul_inv_rev, map_mul V, ← Matrix.add_apply]
      congr 2
      have : V (e h) * V (e h)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [add_mul, add_comm, mul_assoc (m (e g)), ← mul_assoc (V (e h)), this, one_mul]
      simp only [mul_assoc])
  have c (i) : IsCont B fun g => N (FlaggedLoci.toD v g) i := (hN.cont.apply i).comp (FlaggedLoci.toD v).continuous
  have : ∀ i, ∃ a ∈ nonZeroDivisors B, ∀ g, IsLocalization.IsInteger B (a • N (FlaggedLoci.toD v g) i) := fun i => by
    obtain ⟨M, fg, mem, -⟩ := c i
    obtain ⟨a, a0, H⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) fg
    exact ⟨a, a0, fun g => H _ (mem g)⟩
  choose a a0 H using this
  have : ∀ g i, ∃ z : B, algebraMap B K z = (∏ i, a i) • N (FlaggedLoci.toD v g) i := fun g i => by
    obtain ⟨z, hz⟩ := H i g
    refine ⟨(∏ j ∈ Finset.univ.erase i, a j) * z, ?_⟩
    rw [map_mul, hz, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul, Algebra.smul_def (∏ j ∈ _, a j)]
  choose z hz using this
  let Z : Dec v → Matrix α α B := fun g => .of fun i l => z g (i, l)
  have mul (g h) : Z (g * h) = Z g + V g * Z h * V g⁻¹ := by
    ext i l
    apply ij
    rw [Matrix.add_apply, ← conj g (Z h) (i, l)]
    simp only [Z, of_apply, map_add, map_sum, map_mul, hz, hN.mul, Pi.add_apply, MatRep.lin_apply, mulVec, dotProduct, Ra, e1, R0a, smul_add,
      Finset.smul_sum, mul_smul_comm]
  have cZ (i l) : IsCont B fun g => Z g i l :=
    .of_injective (Algebra.linearMap B K) ij (((c (i, l)).const_smul (∏ i, a i)).congr fun g => (hz g _).symm)
  refine ⟨∏ i, a i, nonZeroDivisors.ne_zero (prod_mem fun i _ => a0 i), fun g => Z g * V g, fun i l => ?_, fun g h => ?_, fun g i l o => ?_⟩
  · simp only [Matrix.mul_apply]
    exact IsCont.sum _ fun j _ => (cZ i j).mul (cV j l)
  · beta_reduce
    rw [mul, map_mul, add_mul, add_comm, mul_assoc _ (V g⁻¹), ← mul_assoc (V g⁻¹), vi, one_mul]
    simp only [mul_assoc]
  · beta_reduce
    rw [low_mul (Y := (∏ i, a i) • (m g * V g⁻¹)) (fun i l o => ij (by
      simp only [Z, of_apply, hz, eN _ (i, l) (not_not.2 o), e1, Matrix.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def])) (tV g) i l o,
      smul_mul_assoc, mul_assoc, vi, mul_one]
    rfl

end ArtinAllFieldsProofs.TwoFlagLocus.L
