import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSeven.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.TorsionPoints

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {κ L : Type} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L] {a : κ} (hL : IsFunField κ L) (ha : IsLegendreParameter a)
def pushforwardAddHom : PtL a L →+ (Pic κ L →+ Pt a) := AddMonoidHom.mk' (pu a) fun u v => (hE2 κ L a hL ha u).2.1 v
theorem pushforwardAddHom_apply (u : PtL a L) : pushforwardAddHom hL ha u = pu a u := rfl
def skC : AddSubgroup (PtL a L) where
  carrier := {u | ∀ x ∈ PadicSections.G.LocalCurveModels.P0 κ L, pu a u x = 0}
  add_mem' := fun {u v} hu hv x hx => by rw [(hE2 κ L a hL ha u).2.1 v, AddMonoidHom.add_apply, hu x hx, hv x hx, add_zero]
  zero_mem' := fun x _ => by rw [← pushforwardAddHom_apply hL ha, map_zero]; rfl
  neg_mem' := fun {u} hu x hx => by rw [← pushforwardAddHom_apply hL ha, map_neg, AddMonoidHom.neg_apply, pushforwardAddHom_apply, hu x hx, neg_zero]
theorem mem_constantPoints_iff {u : PtL a L} : u ∈ skC hL ha ↔ ¬ IsNonconstantPoint a u := (hE2 κ L a hL ha u).2.2.symm
theorem notMem_constantPoints_iff {u : PtL a L} : u ∉ skC hL ha ↔ IsNonconstantPoint a u := by rw [mem_constantPoints_iff, not_not]
theorem const_mem_constantPoints (c : Pt a) : (ct a c : PtL a L) ∈ skC hL ha := (mem_constantPoints_iff hL ha).2 fun h => h ⟨c, rfl⟩
variable (ch : (Pt a →+ Pt a) →+ ℚ)
def pushforwardPairingHom (y : PtL a L) : PtL a L →+ ℚ := AddMonoidHom.mk' (fun x => ch ((pu a x).comp (pl a y))) fun x x' => by
  rw [(hE2 κ L a hL ha x).2.1 x', AddMonoidHom.add_comp, map_add]
theorem pushforwardPairingHom_constant_eq_zero : ∀ c ∈ skC hL ha, ∀ y ∉ skC hL ha, pushforwardPairingHom hL ha ch y c = 0 := fun c hc y hy => by
  obtain ⟨d, -, h⟩ := (hE3 κ L a hL ha y ((notMem_constantPoints_iff hL ha).1 hy)).2.2.1
  show ch ((pu a c).comp (pl a y)) = 0
  rw [show (pu a c).comp (pl a y) = 0 from AddMonoidHom.ext fun P => hc _ (h P).1, map_zero]
theorem pushforwardPairingHom_self_ne_zero (h1 : ch (AddMonoidHom.id _) = 1) : ∀ x ∉ skC hL ha, pushforwardPairingHom hL ha ch x x ≠ 0 := fun x hx => by
  obtain ⟨d, d0, h⟩ := (hE3 κ L a hL ha x ((notMem_constantPoints_iff hL ha).1 hx)).2.2.1
  show ch ((pu a x).comp (pl a x)) ≠ 0
  rw [show (pu a x).comp (pl a x) = d • AddMonoidHom.id _ from AddMonoidHom.ext fun P => (h P).2, map_nsmul, h1]
  simpa using d0.ne'
include hL ha in
theorem degree_nsmul₂ (u : PtL a L) (n : ℕ) : H.dg a (n • u) = n ^ 2 * H.dg a u := by
  have z : H.dg a (0 : PtL a L) = 0 := if_neg ((mem_constantPoints_iff hL ha).1 (skC hL ha).zero_mem)
  induction n using Nat.twoStepInduction with
  | zero => simp [z]
  | one => simp
  | more n h0 h1 =>
    have := (auxiliaryLemma_PG κ L a hL ha ((n + 1) • u) u).1
    rw [← succ_nsmul, show (n + 1) • u - u = n • u by rw [succ_nsmul]; abel, h0, h1] at this
    push_cast at this ⊢
    linarith
theorem sk_rk {l : ℕ} {ε : ℤˣ} (hX : IsConstantFieldExtension₄ l κ L κ L) (hS : IsSupersingularParameter l ε a) {n : ℕ} {u u' : Fin n → PtL a L} {N : ℕ} (hD : IsDualBasisOfMaps a Set.univ Set.univ u u' N)
    (v : Fin (Fintype.card (Fin n × Fin 4) + 1) → PtL a L) : ∃ g : Fin (Fintype.card (Fin n × Fin 4) + 1) → ℤ, g ≠ 0 ∧ ∑ s, g s • v s ∈ skC hL ha := by
  obtain ⟨I, J, -, -, -, -, hq⟩ : ∃ I J : AddMonoid.End (Pt a), IsQuaternionPair a (Set.range (algebraMap κ κ)) I J :=
    (hT2 l κ κ a ε hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.1 hS).1
  let Δ : PtL a L →+ (Fin n → AddMonoid.End (Pt a)) := AddMonoidHom.mk' (fun w i => (pu a w).comp (pl a (u i))) fun w w' => funext fun i => by
    rw [(hE2 κ L a hL ha w).2.1 w', AddMonoidHom.add_comp]; rfl
  have hs : ∀ w i, ∃ N' : ℤ, N' ≠ 0 ∧ N' • Δ w i ∈ Submodule.span ℤ (Set.range ![(1 : AddMonoid.End (Pt a)), I, J, I * J]) := fun w i => by
    obtain ⟨r, hr⟩ := (DualSystemBaseCase.exists_point_pu_eq_endomorphism hT1 hX hS w).1 (u i) (hD.2.1 i).2.2.1
    obtain ⟨N', c, h0, e⟩ := hq _ hr
    refine ⟨N' * ((l ^ r : ℕ) : ℤ), mul_ne_zero h0 (by exact_mod_cast pow_ne_zero r hX.1.ne_zero), ?_⟩
    rw [mul_smul, natCast_zsmul, show N' • (l ^ r • Δ w i) = _ from e]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  obtain ⟨g, g0, hg⟩ := sk_rank (fun z : Fin n × Fin 4 => (Pi.single z.1 (![(1 : AddMonoid.End (Pt a)), I, J, I * J] z.2) : Fin n → AddMonoid.End (Pt a)))
    (fun j => Δ (v j)) fun j => sk_pi _ _ (hs (v j))
  refine ⟨fun s => N * g s, fun k => g0 (funext fun s => (mul_eq_zero.1 (congrFun k s)).resolve_left (by exact_mod_cast hD.1.ne')), fun x hx => ?_⟩
  have hw : Δ (∑ s, g s • v s) = 0 := by rw [map_sum]; simpa only [map_zsmul] using hg
  have e : ∑ s, ((N : ℤ) * g s) • v s = N • ∑ s, g s • v s := by simp only [mul_smul, Finset.smul_sum, natCast_zsmul]
  have := hD.2.2 (∑ s, g s • v s) (fun _ _ _ => ⟨trivial, trivial⟩) x hx
  rw [map_sub, map_nsmul, map_sum, sub_eq_zero] at this
  rw [e, ← pushforwardAddHom_apply hL ha, map_nsmul, pushforwardAddHom_apply]
  show N • pu a (∑ s, g s • v s) x = 0
  rw [this]
  exact Finset.sum_eq_zero fun i _ => DFunLike.congr_fun (congrFun hw i) _
end
theorem sk_nz {κ : Type} [Field κ] [IsAlgClosed κ] {a : κ} (ha : IsLegendreParameter a) (N : ℤ) (hN : N ≠ 0) : N • AddMonoidHom.id (Pt a) ≠ 0 := fun k => by
  obtain ⟨L, _, _, u, hG⟩ := (auxiliaryLemma_KE κ a ha).1
  have hn := ((auxiliaryLemma_KE κ a ha).2 L u hG).1
  have hk : ∀ P : Pt a, N.natAbs • P = 0 := fun P => natAbs_nsmul_eq_zero.2 (DFunLike.congr_fun k P)
  have hc : N.natAbs • u ∈ skC hG.1 ha := fun x _ => by
    rw [← pushforwardAddHom_apply hG.1 ha, map_nsmul, pushforwardAddHom_apply]; exact hk _
  have d := degree_nsmul₂ hG.1 ha u N.natAbs
  rw [show H.dg a (N.natAbs • u) = 0 from if_neg ((mem_constantPoints_iff hG.1 ha).1 hc)] at d
  exact mul_ne_zero (pow_ne_zero 2 (by simpa using hN)) ((auxiliaryLemma_PG κ L a hG.1 ha u u).2.1 hn).ne' d.symm
end ProPGrothendieck.ProPGrothendieckLemmas
