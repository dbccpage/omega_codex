import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.PlaceStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.CuspConjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.KummerSubgroup

namespace AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK)

theorem exists_open_preserves_place_below_atEveryPrime (t0 : T.KK) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ N → (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U →
        (∀ z ∈ T.M ⊤, z ∈ O.1 ↔ T.act e z ∈ O.1) ∧ T.act e t0 = t0 := by
  classical
  haveI := finiteDimensional_fixedField_top₅_atEveryPrime T
  obtain ⟨t1, -, htM, ht0, htv, -⟩ := exists_isUnif_and_parameter₃_atEveryPrime T ⊤ isOpen_univ O
  set t : T.KK := (t1 : T.KK)
  have hs : t⁻¹ ∉ O.1 := fun h => by
    have h1 := (O.1.valuation_le_one_iff _).2 h
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))] at h1
    exact absurd htv (not_lt.2 h1)
  let t' : T.M ⊤ := ⟨t, htM⟩
  have ht' : t' ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have hfin := AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.geo_fin_small (k := Qb p) (G := T.M ⊤)
    (fun _ hp hirr => finite_liesOver_thm (F := T.M ⊤) hp hirr) (finite_liesOverInfty_thm (F := T.M ⊤)) t' ht'
  let sep : Place (Qb p) (T.M ⊤) → T.KK := fun b =>
    if h : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) then (h.choose : T.M ⊤) else 0
  obtain ⟨N, U, hN, hU, h⟩ := AbsoluteGrothendieck.CrossedProductExtension.W77.Tw.tw_fix_fin_atEveryPrime T (insert t0 (insert t (sep '' _)))
    (((hfin.image sep).insert t).insert t0)
  refine ⟨N, U, hN, hU, fun e h1 h2 => ⟨?_, h e h1 h2 t0 (Or.inl rfl)⟩⟩
  have het : T.act e t = t := h e h1 h2 t (Or.inr (Or.inl rfl))
  let V : ValuationSubring (T.M ⊤) := O.1.comap ((T.act e).toRingHom.comp (algebraMap (T.M ⊤) T.KK))
  have hV : ∀ z : T.M ⊤, z ∈ V ↔ T.act e z ∈ O.1 := fun z => Iff.rfl
  have hVt : t'⁻¹ ∉ V := by
    rw [hV]
    change T.act e t⁻¹ ∉ O.1
    rw [map_inv₀, het]; exact hs
  let b : Place (Qb p) (T.M ⊤) := ⟨V, fun c => by
    rw [hV]
    change T.act e (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [T.semi]; exact O.2.1 _, fun h => hVt (h ▸ trivial)⟩
  have hb : b.1.valuation t' < 1 := by
    refine not_le.1 fun h1 => hVt ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  by_contra hn
  have hex : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) := by
    by_contra hx
    exact hn fun z hz => not_not.1 fun h' => hx ⟨⟨z, hz⟩, h'⟩
  have h3 := h e h1 h2 (sep b) (Or.inr (Or.inr ⟨b, hb, rfl⟩))
  simp only [sep, dif_pos hex] at h3
  exact hex.choose_spec (by rw [show (hex.choose ∈ b.1) = (T.act e hex.choose ∈ O.1) from rfl, h3])

theorem exists_preservesPlace_fixes_right_eq_atEveryPrime (t0 : T.KK) (ht0 : t0 ∈ T.M ⊤) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ N → (((e : GroupCrossedProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U →
        ∃ e' : T.E, spKAtEveryPrime T O e' ∧ T.act e' t0 = t0 ∧ (e' : GroupCrossedProductAtEveryPrime A).right = (e : GroupCrossedProductAtEveryPrime A).right := by
  obtain ⟨N, U, hN, hU, hfix⟩ := exists_open_preserves_place_below_atEveryPrime T O t0
  refine ⟨N, U, hN, hU, fun e h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := hfix e h1 h2
  let O' : Place (Qb p) T.KK := ⟨O.1.comap (T.act e).toRingHom, fun s => by
      change T.act e _ ∈ O.1
      rw [T.semi]; exact O.2.1 _, fun h => O.2.2 (top_unique fun z _ => by
        have : (T.act e).symm z ∈ O.1.comap (T.act e).toRingHom := by rw [h]; exact ValuationSubring.mem_top _
        simpa using this)⟩
  obtain ⟨d, -, hd, hd'⟩ := (same_trace_iff_exists_moves₃_atEveryPrime T ⊤ isOpen_univ O O').1 h3
  refine ⟨e * ⟨_, (hd : GroupCrossedProductAtEveryPrime.inl d ∈ T.E)⟩, fun z => ?_, ?_, by simp⟩
  · rw [hd' z, action_eq_act_of_inl_mem_atEveryPrime T hd, tower_act_mul_apply_atEveryPrime]; exact Iff.rfl
  · rw [tower_act_mul_apply_atEveryPrime, ← action_eq_act_of_inl_mem_atEveryPrime T hd, ht0 d ⟨hd, trivial⟩, h4]

end

end AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
