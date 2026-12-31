import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Centralisers.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCuspsExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Zn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_subgroup_three_cusps_atEveryPrime (X : CtxAtEveryPrime p) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ W83.T3AtEveryPrime X N := by
  by_cases h2 : 2 ≤ X.n
  · exact W83.CuspsOfOpenSubgroups₂.t3_exists_atEveryPrime X h2
  have hn : 1 ≤ X.n := X.hyp.2.1.1
  have hg : 0 < X.g := by have := X.hyp.2.1.2.1; omega
  have hp : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2
  have hrel : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel (fun i : Fin X.g => if i = ⟨0, hg⟩ then Multiplicative.ofAdd (1 : ZMod (p ^ 2)) else 1)
      (fun _ => 1) (fun _ : Fin X.n => 1) = 1 := by simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel]
  obtain ⟨T, ⟨hT, hα, -, hx⟩, -⟩ := X.hyp.2.1.2.2.2 (Multiplicative (ZMod (p ^ 2)))
    (.of_card (n := 2) (by simp)) _ _ _ hrel
  refine ⟨T.ker, ?_, fun _ => ⟨0, by omega⟩, fun i => X.α ⟨0, hg⟩ ^ (i : ℕ), ?_⟩
  · have : ((T.ker : Subgroup X.F) : Set X.F) = {z | T z = 1} := by ext; simp
    rw [this]; exact hT.isOpen_fiber 1
  · intro i j _ ⟨v, hv, s, hs, he⟩
    have hv1 : T v = 1 := (MonoidHom.mem_ker).1 hv
    have hs1 : T s = 1 := W83.CuspsOfOpenSubgroups₂.t3_cyc_ker_atEveryPrime X T hT _ s (hx _) hs
    have ha : T (X.α ⟨0, hg⟩) = Multiplicative.ofAdd (1 : ZMod (p ^ 2)) := by rw [hα]; simp
    have h1 := congrArg T he
    simp only [map_mul, map_pow, hv1, hs1, ha, one_mul, mul_one] at h1
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_one, nsmul_one] at h1
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ (p ^ 2)).1 (Multiplicative.ofAdd.injective h1)
    rw [Nat.mod_eq_of_lt (by have := j.2; omega), Nat.mod_eq_of_lt (by have := i.2; omega)] at h2
    exact Fin.ext h2.symm

theorem eq_one_of_mem_all_cusp_groups_atEveryPrime (X : CtxAtEveryPrime p) (f : X.F) (hf : ∀ (c : Fin X.n) (t : X.F), f ∈ Cyc (t * X.x c * t⁻¹)) : f = 1 := by
  by_contra h1
  obtain ⟨N, -, c, t, hT⟩ := exists_open_subgroup_three_cusps_atEveryPrime X
  obtain ⟨hc, hs⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 (c 0) (c 1) (t 0) (t 1) f h1
    (hf _ _) (hf _ _)
  have := hT 0 1 hc ⟨1, N.one_mem, _, hs, by group⟩
  exact absurd this (by decide)

theorem eq_one_of_centralises_open_subgroup_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (V : Subgroup X.F) (f : X.F) (hV : IsOpen (V : Set X.F))
    (hf : ∀ v ∈ V, f * v = v * f) : f = 1 := by
  refine eq_one_of_mem_all_cusp_groups_atEveryPrime X f fun c t => ?_
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have ha : t * X.x c * t⁻¹ ≠ 1 := by
    intro h'; apply W83.CuspsOfOpenSubgroups₂.t3_x_ne_atEveryPrime X c
    calc X.x c = t⁻¹ * (t * X.x c * t⁻¹) * t := by group
      _ = 1 := by rw [h']; group
  obtain ⟨k, hk, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := V)) (t * X.x c * t⁻¹)
  have hy := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self (t * X.x c * t⁻¹)
  have hd := (Cyc (t * X.x c * t⁻¹)).pow_mem hy k
  have hne := (TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h.w.w X c t _ hy ha).1 k hk
  refine (TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h.w.w X c t _ hd hne).2.2 f ?_
  rw [hf _ hm, mul_inv_cancel_right]
  exact hd

theorem torsion_subgroup_eq_bot_of_finite_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (J : Subgroup X.F) (hJ : Finite J) : J = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Subgroup.mem_bot]
  by_contra h1
  have h2 : (⟨y, hy⟩ : J) ^ Nat.card J = 1 := pow_card_eq_one'
  exact (h.gi X.F (TowerFormsPoints.CU.sg_F_holds_atEveryPrime X) y h1).1 (Nat.card J) Nat.card_pos (congrArg Subtype.val h2)

theorem centralizer_torsion_three_cusps_atEveryPrime (h : InAtEveryPrime p) : Zen_Cut_atEveryPrime p := fun X =>
  ⟨W83.CuspsOfOpenSubgroups₂.t3_x_ne_atEveryPrime X, fun V f hV hf => eq_one_of_centralises_open_subgroup_atEveryPrime h X V f hV hf, torsion_subgroup_eq_bot_of_finite_atEveryPrime h X, exists_open_subgroup_three_cusps_atEveryPrime X⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Zn
