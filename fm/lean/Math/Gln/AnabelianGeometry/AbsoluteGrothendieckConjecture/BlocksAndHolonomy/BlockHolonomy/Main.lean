import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockHolonomy.OrbitPrimeToP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockHolonomy.LinkOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockHolonomy.HolonomyConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockHolonomy.FiniteIndexPowers

namespace AbsoluteGrothendieck.HolonomyTower.Holo
open Pointwise

theorem ho_main : InvariantBlockHolonomy := by
  intro m
  refine ⟨(m ^ 3).factorial, Nat.factorial_pos _, ?_⟩
  intro p G X Ω A _ _ _ _ _ _ G0 A0 tn ed ν κ hp hN ht0 htadd hcomp hinv hY hT hκ _ hconj hact hA0
    hfix htor hnu hadd hpν g g' hg'
  haveI := hN
  have hne : ∀ x, ∃ y, ed x y := by
    intro x; obtain ⟨Y, -, ⟨y, hy⟩, hYy⟩ := hY x; exact ⟨y, (hYy y).2 hy⟩
  have hL : ∀ x y y', ed x y → ed x y' → ∃ g1 ∈ G0,
      g ^ (m ^ 3).factorial • y = g1 • y ∧ g ^ (m ^ 3).factorial • y' = g1 • y' := by
    intro x y y' h1 h2
    obtain ⟨g1, hg1, -, e1, e2⟩ := ho_link m G0 ed hinv hY hT g x y y' h1 h2
    exact ⟨g1, hg1, e1, e2⟩
  obtain ⟨x0, hx0⟩ := ho_exists_block ed p G0 ν hinv hnu hadd hpν
  have hind : (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index =
      (MulAction.orbit (↥G0) (edgeBlock ed x0)).ncard := MulAction.index_stabilizer (↥G0) _
  have hmain : ∀ u ∈ MulAction.stabilizer (↥G0) (edgeBlock ed x0),
      g ^ (m ^ 3).factorial • κ (u : G) - κ (u : G) ∈ A0 := by
    intro u hu
    have hfx : u • edgeBlock ed x0 = edgeBlock ed x0 := MulAction.mem_stabilizer_iff.1 hu
    have hux : (u : G) • x0 ∈ edgeBlock ed x0 := by
      rw [← hfx]; exact Set.smul_mem_smul_set (mem_edgeBlock_self ed x0)
    exact ho_core G0 A0 tn ed κ ht0 htadd hcomp hinv hne hκ hconj hact hfix _ hL x0 u u.2 hux
  obtain ⟨u, hu, hue⟩ := ho_index (fun a : G0 => κ a) (fun a b => hκ a a.2 b b.2)
    (MulAction.stabilizer (↥G0) (edgeBlock ed x0)) ⟨g', hg'⟩
  have hue' : κ (u : G) = (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index • κ g' := hue
  obtain ⟨e, he⟩ := htor (κ g')
  have hcop : Nat.Coprime (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index (p ^ e) := by
    rw [hind]
    exact (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hx0)).symm
  have hB := Nat.gcd_eq_gcd_ab (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index (p ^ e)
  rw [hcop.gcd_eq_one] at hB
  have hdec : κ g' = Nat.gcdA (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index (p ^ e) • κ (u : G) +
      Nat.gcdB (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index (p ^ e) • (p ^ e • κ g') := by
    rw [hue', ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
      mul_comm (Nat.gcdA _ _), mul_comm (Nat.gcdB _ _), ← hB]
    simp
  have hz : ∀ (z : ℤ) (v : A), g ^ (m ^ 3).factorial • (z • v) = z • (g ^ (m ^ 3).factorial • v) :=
    fun z v => map_zsmul (DistribSMul.toAddMonoidHom A (g ^ (m ^ 3).factorial)) z v
  have hA : g ^ (m ^ 3).factorial • (p ^ e • κ g') - p ^ e • κ g' ∈ A0 :=
    A0.sub_mem (hA0 _ _ he) he
  have := A0.add_mem
    (A0.zsmul_mem (hmain u hu) (Nat.gcdA (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index (p ^ e)))
    (A0.zsmul_mem hA (Nat.gcdB (MulAction.stabilizer (↥G0) (edgeBlock ed x0)).index (p ^ e)))
  rw [hdec, smul_add, hz, hz]
  convert this using 1
  rw [smul_sub, smul_sub]; abel

end AbsoluteGrothendieck.HolonomyTower.Holo
