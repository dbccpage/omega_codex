import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.ScaleProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.ClassRationality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets

namespace AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_gaussField_level_subfield {g : ℕ} (G : GaussField₂ p g) (lv : Fin g → ℕ) (k : ℕ) :
    ∃ (g0 : ℕ) (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin g) (ψ : G0.CC →+* G.CC), Sub G lv k G0 ι ψ := by
  obtain ⟨g0, ι, hι⟩ : ∃ (g0 : ℕ) (ι : Fin g0 ↪ Fin g), ∀ l, l ∈ Set.range ι ↔ lv l ≤ k := by
    refine ⟨_, ((Finset.univ.filter fun l => lv l ≤ k).orderEmbOfFin rfl).toEmbedding, fun l => ?_⟩
    have h1 := Finset.range_orderEmbOfFin (Finset.univ.filter fun l => lv l ≤ k) rfl
    have h2 : l ∈ Set.range ((Finset.univ.filter fun l => lv l ≤ k).orderEmbOfFin rfl) ↔ lv l ≤ k := by
      rw [h1]; simp
    exact h2
  obtain ⟨G0⟩ := (AbsoluteGrothendieck.W71.w71_Ex p).2.1 g0
  obtain ⟨ψ, h1, h2, h3, -⟩ := (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p g0 g G0 G 1 (Matrix.of fun l j => if l = ι j then 1 else 0)
    (Matrix.of fun j l => if l = ι j then 1 else 0)
    (fun l j => by rw [Matrix.of_apply]; split_ifs <;> simp)
    (fun j l => by rw [Matrix.of_apply]; split_ifs <;> simp)
    (by
      ext j j'
      simp [Matrix.mul_apply, Matrix.one_apply, eq_comm])).1
  refine ⟨g0, G0, ι, ψ, hι, h1, fun a => (h2 a).trans (congrArg G.io (one_smul (padicAbsGaloisGroup p) a)), fun j => ?_⟩
  rw [h3]
  simp [apply_ite]

variable (p)

theorem classesNearLevelFields_holds₂ : ClassesNearLevelFields p := by
  intro hS hCls hBC hD M g G lv c i m0 B hL hw hli h0 _ hm _
  refine ⟨levelExponent₂ M G lv c m0 B, levelScale M G lv c m0 B, levelScale_pos M G lv c m0 B hm, levelScale_succ_le M G lv c m0 B,
    fun j k hjk => (levelScale_antitone M G lv c m0 B hjk).trans_lt (levelScale_lt_mul_zpow M G lv c m0 B hm j),
    mul_zpow_levelExponent_le_levelScale M G lv c m0 B hD hL hw hli h0 hm, fun k hk => ?_⟩
  obtain ⟨g0, G0, ι, ψ, hSub⟩ := exists_gaussField_level_subfield G lv k
  refine ⟨g0, G0, ι, ψ, hSub, fun x hx => ?_⟩
  have h1 := line_multiplicity_pos_mono M hS hCls hL G (isPt_levelPoint M hw hli h0 _ i) (levelScale_pos M G lv c m0 B hm i)
    (levelScale_antitone M G lv c m0 B hk) x hx
  rw [multiplicity_levelPoint_eq_of_le M G lv c m0 B hD hL hw hli h0 hm k i hk x] at h1
  exact exists_near_levelField_of_multiplicity_pos M hS hCls hBC hL G G0 ι ψ hSub hw hli h0 _ (levelScale_pos M G lv c m0 B hm k) x h1

end
end AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
