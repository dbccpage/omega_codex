import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.DeterminedByFreeFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.InducedSystem

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
noncomputable section

theorem card_graphSystems_le_card_surfaceData {P T : Type} [Group P] [Finite P] [Finite T] {r k n g : ℕ} (gv : Fin (r + 1) → ℕ)
    (h1 : (∑ v, gv v) + k = g + r) (h2 : Nat.card T + (r + 1) ≤ k + n) (hn : 0 < n) :
    Nat.card ((∀ v, Fin (gv v) → P) × (∀ v, Fin (gv v) → P) × (Fin k → P) × (T → P)) ≤
      Nat.card ((Fin (2 * g + n - 1) → P) × (Fin r → P)) := by
  have h3 : Nat.card (∀ v, Fin (gv v) → P) = Nat.card P ^ ∑ v, gv v := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun v _ => by rw [Nat.card_fun, Nat.card_fin]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, h3]
  simp only [Nat.card_fun, Nat.card_fin, ← pow_add]
  exact Nat.pow_le_pow_right Nat.card_pos (by omega)

theorem ct_count (p : ℕ) [Fact p.Prime] : Count_Cut p := by
  intro F _ _ _ _ _ _ k n g G x e j0 b0 ht P _ _ c hF hW hC hN hR hc hE
  choose t ht1 using fun a : Fin (2 * g + n - 1) → P => (hF P a).exists
  choose A A' Ξ S hT hI using fun y : (Fin (2 * g + n - 1) → P) × (Fin G.r → P) =>
    exists_tuple_inducing_hom hW hE (t y.1) (ht1 y.1).1 (Fin.cons 1 y.2)
  let Θ : (Fin (2 * g + n - 1) → P) × (Fin G.r → P) →
      (∀ v, Fin (G.gv v) → P) × (∀ v, Fin (G.gv v) → P) × (Fin k → P) × ({b : GraphFlag k n // Free G j0 b0 b} → P) :=
    fun y => (A y, A' y, S y, fun b => Ξ y b.1)
  have hinj : Function.Injective Θ := by
    intro y y' h
    simp only [Θ, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3, e4⟩ := h
    have T' := hT y'
    have I' := hI y'
    rw [← e1, ← e2, ← e3] at T' I'
    rw [← system_eq_of_eq_on_freeFlags hR hc (hT y) T' fun b hb => congrFun e4 ⟨b, hb⟩] at I'
    have hu := inducingPair_unique_of_normalised hW hC (t y.1, Fin.cons 1 y.2) (t y'.1, Fin.cons 1 y'.2) (ht1 _).1 (ht1 _).1 rfl rfl (hI y) I'
    have u1 : t y.1 = t y'.1 := congrArg Prod.fst hu
    have u2 : (Fin.cons 1 y.2 : Fin (G.r + 1) → P) = Fin.cons 1 y'.2 := congrArg Prod.snd hu
    refine Prod.ext (funext fun i => ?_) (funext fun i => congrFun u2 i.succ)
    rw [← (ht1 y.1).2 i, u1, (ht1 y'.1).2 i]
  have hs := (hinj.bijective_of_nat_card_le (card_graphSystems_le_card_surfaceData G.gv hN (free_card hR) j0.pos)).2
  refine ⟨fun a a' ξ s h => ?_, fun a a' ξ0 s => ?_⟩
  · obtain ⟨y, hy⟩ := hs (a, a', s, fun b => ξ b.1)
    simp only [Θ, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl, rfl, e4⟩ := hy
    obtain rfl := system_eq_of_eq_on_freeFlags hR hc (hT y) h fun b hb => congrFun e4 ⟨b, hb⟩
    exact ⟨(t y.1, Fin.cons 1 y.2), ⟨(ht1 _).1, rfl, hI y⟩, fun u hu =>
      inducingPair_unique_of_normalised hW hC u _ hu.1 (ht1 _).1 hu.2.1 rfl hu.2.2 (hI y)⟩
  · obtain ⟨y, hy⟩ := hs (a, a', s, fun b => ξ0 b.1)
    simp only [Θ, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl, rfl, e4⟩ := hy
    exact ⟨Ξ y, hT y, fun b hb => congrFun e4 ⟨b, hb⟩⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
