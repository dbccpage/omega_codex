import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DualBasesStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.PointDescent
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DegreeZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem prod_mul_smul_eq_sum_prod_erase_smul {G : Type} [AddCommGroup G] {n : ℕ} (N : ℕ) (A : G) (d W : Fin n → G) (Ms : Fin n → ℤ)
    (hA : N • A = ∑ s, d s) (hW : ∀ s, Ms s • d s = W s) :
    ((∏ s, Ms s) * N) • A = ∑ s, (∏ t ∈ Finset.univ.erase s, Ms t) • W s := by
  rw [mul_smul, natCast_zsmul, hA, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hW s, ← mul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
theorem smul_quaternion_combination_apply {G : Type} [AddCommGroup G] (c : Fin 4 → ℤ) (e : ℤ) (I J : AddMonoid.End G) (p : G) :
    e • (c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J)) p = (e * c 0) • p + (e * c 1) • I p + (e * c 2) • J p + (e * c 3) • I (J p) := by
  show e • (c 0 • p + c 1 • I p + c 2 • J p + c 3 • I (J p)) = _
  simp only [smul_add, mul_smul]
theorem zsmul_nsmul_end_apply {G : Type} [AddCommGroup G] (c : ℤ) (m : ℕ) (δ : AddMonoid.End G) (p : G) :
    (c • (m • δ)) p = c • (m • δ p) := rfl
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem readingQuaternionReduction_of (hT1 : T1) (hX2 : X2) (hU0 : U0) (hW1 : W1) (hN1 : N1) : ReadingQuaternionReduction := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i n u u' N hD v J hJ
  have hXt := U.xt.1 i
  have hS := E.ok.2.1
  have hex : ∀ s, ∃ J', IsInducedByPoint X E i (u' s) J' := fun s => (hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (u' s)).2.1.exists
  choose Js hJs using hex
  obtain ⟨hN0, hDb2, hDb3⟩ := hX2 l κ (M.Fb i) B (U.L i) a ε n N u u' (U.up i) hXt hS (fun w => rfl) hD
  have hRtv : HasCoordsIn₂ (Set.range (algebraMap (M.Fb i) (U.L i))) (U.up i v) := rt_range_im _ _ v
  have hT := (hT1 l κ (M.Fb i) B (U.L i) hXt a ε hS (U.up i v) hRtv).1
  have hr : ∀ s, ∃ rr : ℕ, IsRationalEndomorphism _ (Set.range (algebraMap κ B)) (l ^ rr • (pu _ (U.up i v)).comp (pl _ (U.up i (u s)))) :=
    fun s => hT _ (hDb2 s).1 (hDb2 s).2.2.1
  choose rr hrr using hr
  have hq := fun s => Y.tt.2.1.2.2.2.2 _ (hrr s)
  choose Nq cq hNq hcq using hq
  have hl : (l : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hMs : ∀ s, Nq s * (l : ℤ) ^ rr s ≠ 0 := fun s => mul_ne_zero (hNq s) (pow_ne_zero _ hl)
  refine ⟨(∏ s, Nq s * (l : ℤ) ^ rr s) * N, fun s q => (∏ t ∈ Finset.univ.erase s, Nq t * (l : ℤ) ^ rr t) * cq s q, Js, ?_, hJs, ?_⟩
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ => hMs s) (by exact_mod_cast hN0.ne')
  apply LinearMap.ext
  intro z
  apply Y.be.1
  funext nn
  have hx0 : U.mu z nn i ∈ P0 B (U.L i) := partClass_mem_degreeZero hW1 hN1 U z nn i
  have key : ∀ s, Y.β (Js s z) nn = pu _ (U.up i (u' s)) (U.mu z nn i) := fun s =>
    ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (u' s)).2.2 _ (hJs s)).2 z nn
  have keyJ : Y.β (J z) nn = pu _ (U.up i v) (U.mu z nn i) :=
    ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i v).2.2 J hJ).2 z nn
  have hI : ∀ q y m, Y.β (Y.I q y) m = Y.I' q (Y.β y m) := fun q y m => Y.tt.2.2 q y m
  have hA : N • pu _ (U.up i v) (U.mu z nn i) =
      ∑ s, (pu _ (U.up i v)).comp (pl _ (U.up i (u s))) (pu _ (U.up i (u' s)) (U.mu z nn i)) := by
    have h3 := hDb3 (U.up i v) hRtv (U.mu z nn i) hx0
    rw [map_sub, map_nsmul, map_sum, sub_eq_zero] at h3
    exact h3
  have hW : ∀ s, (Nq s * (l : ℤ) ^ rr s) • (pu _ (U.up i v)).comp (pl _ (U.up i (u s))) (pu _ (U.up i (u' s)) (U.mu z nn i)) =
      (cq s 0 • 1 + cq s 1 • Y.I' 0 + cq s 2 • Y.I' 1 + cq s 3 • (Y.I' 0 * Y.I' 1)) (pu _ (U.up i (u' s)) (U.mu z nn i)) := by
    intro s
    rw [← hcq s]
    show _ = Nq s • ((l ^ rr s) • ((pu _ (U.up i v)).comp (pl _ (U.up i (u s)))) (pu _ (U.up i (u' s)) (U.mu z nn i)))
    rw [mul_smul, ← natCast_zsmul, Nat.cast_pow]
  let Φ : CoverHom E S →+ Pt (algebraMap κ B a) :=
    { toFun := fun j => Y.β (j z) nn
      map_zero' := by simp
      map_add' := fun j j' => by simp [map_add] }
  change Φ (((∏ s, Nq s * (l : ℤ) ^ rr s) * N) • J) = Φ (∑ s, _)
  rw [map_zsmul, map_sum]
  simp only [map_add, map_zsmul]
  have e0 : ∀ s, Φ (Js s) = pu _ (U.up i (u' s)) (U.mu z nn i) := key
  have e1 : ∀ s q, Φ (Y.I q ∘ₗ Js s) = Y.I' q (pu _ (U.up i (u' s)) (U.mu z nn i)) := fun s q => by
    show Y.β (Y.I q (Js s z)) nn = _
    rw [hI, key]
  have e3 : ∀ s, Φ ((Y.I 0 * Y.I 1) ∘ₗ Js s) = Y.I' 0 (Y.I' 1 (pu _ (U.up i (u' s)) (U.mu z nn i))) := fun s => by
    show Y.β (Y.I 0 (Y.I 1 (Js s z))) nn = _
    rw [hI, hI, key]
  have eJ : Φ J = pu _ (U.up i v) (U.mu z nn i) := keyJ
  rw [eJ]
  simp only [e0, e1, e3]
  refine (prod_mul_smul_eq_sum_prod_erase_smul N _ _ _ (fun s => Nq s * (l : ℤ) ^ rr s) hA hW).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [smul_quaternion_combination_apply]
end PadicSections.G.LocalCurveModels
