import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.LineClasses

namespace AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (M : Dat p)

theorem exists_near_levelField_of_multiplicity_pos (hS : T0.ThickLeafTheorem p) (hCls : T0.ClassesStatement p) (hBC : T0.BaseChangeStatement p) (hL : M.L1) (G : GaussField₂ p g)
    {g0 : ℕ} (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin g) (ψ : G0.CC →+* G.CC) {lv : Fin g → ℕ} {k : ℕ}
    (hSub : Sub G lv k G0 ι ψ) {c : Fin g → Fin M.h → ℂ_[p]} (hw : ∀ l, WtF p M.act 1 (c l))
    (hli : LinearIndependent ℂ_[p] c) (h0 : ∃ l, lv l = 0) (n : ℕ → ℕ) {μ : ℝ} (hμ : 0 < μ) (x : G.CC)
    (hx : 0 < (M.ln G (pt lv c n k)).mul μ x) :
    ∃ κ, T0.Near ((M.ln G (pt lv c n k)).β 0) μ (ψ κ) x := by
  have hP' : M.IsPt (fun j => pt lv c n k (ι j)) Fin.elim0 Fin.elim0 := by
    refine isPt_of_natCast_smul_of_linearIndependent M (c := fun j => c (ι j)) (fun j => hw _) (hli.comp _ ι.injective) _
      (fun j => ⟨_, congrFun (levelPoint_eq_natCast_smul lv c n k) (ι j)⟩) ?_
    obtain ⟨l0, hl0⟩ := h0
    obtain ⟨j0, hj0⟩ := (hSub.1 l0).2 (by omega)
    intro h
    have h1 := congrFun h j0
    simp only [hj0, pt, hl0, Nat.zero_le, if_true, Pi.zero_apply] at h1
    exact smul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (hli.ne_zero l0) h1
  have hP := isPt_levelPoint M hw hli h0 n k
  have hio : ψ.comp G0.io = G.io := RingHom.ext hSub.2.2.1
  have hβ : (fun i a => ψ (M.bt G0 (fun j => pt lv c n k (ι j)) Fin.elim0 i a)) =
      M.bt G (pt lv c n k) Fin.elim0 := by
    funext i a
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [pointForm_zero, pointForm_zero, map_sum]
    simp only [map_mul, hSub.2.2.2, hSub.2.2.1]
    rw [← Finset.sum_map Finset.univ ι (fun l => G.θ l * G.io (form (pt lv c n k l) a))]
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    have hk : ¬ lv l ≤ k := fun h => by
      obtain ⟨j, hj⟩ := (hSub.1 l).2 h
      exact hl (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
    simp [pt, hk, form_zero_left₃]
  have hlf : M.lf (ψ.comp G0.io) (fun i a => ψ (M.bt G0 (fun j => pt lv c n k (ι j)) Fin.elim0 i a))
      (Fin.cons 1 Fin.elim0) = M.ln G (pt lv c n k) := by
    rw [hio, hβ]; rfl
  have hgood0 := exists_good_radius_ge M hS hL G0 hP' hμ
  have hgood := exists_good_radius_ge M hS hL G hP hμ
  have hbc : ∀ κ, (M.ln G (pt lv c n k)).mul μ (ψ κ) = (M.ln G0 (fun j => pt lv c n k (ι j))).mul μ κ := by
    intro κ
    have h1 := hBC M G0.CC G.CC G0.io ψ (M.bt G0 (fun j => pt lv c n k (ι j)) Fin.elim0) (Fin.cons 1 Fin.elim0) μ
      hL (pt_tan M hP') hSub.2.1 hμ hgood0 (by rw [hlf]; exact hgood) κ
    rw [hlf] at h1
    exact h1
  have hC0 := hCls M G0.CC G0.io (M.bt G0 (fun j => pt lv c n k (ι j)) Fin.elim0) (Fin.cons 1 Fin.elim0)
    (M.ln G0 (fun j => pt lv c n k (ι j))) μ rfl hL (pt_tan M hP') hμ ((hgood0 0).imp fun _ h => h.2)
  obtain ⟨XX0, hXX0⟩ := hC0.2.2.2.1
  have hsum0 := (hC0.2.2.2.2.1 XX0 hXX0).1
  have hC := hCls M G.CC G.io (M.bt G (pt lv c n k) Fin.elim0) (Fin.cons 1 Fin.elim0)
    (M.ln G (pt lv c n k)) μ rfl hL (pt_tan M hP) hμ ((hgood 0).imp fun _ h => h.2)
  obtain ⟨XX, hXX⟩ := hC.2.2.2.1
  have hE := hC.2.2.2.2.1 XX hXX
  have hadd := lineForm_add M G (pt lv c n k)
  obtain ⟨a, -, ha⟩ := exists_rel_of_sum_eq_total_multiplicity (T0.Near ((M.ln G (pt lv c n k)).β 0) μ)
    (fun _ _ h => thickLeaves_near_symm hadd h) (fun _ _ _ h1 h2 => thickLeaves_near_trans hadd h1 h2)
    ((M.ln G (pt lv c n k)).mul μ) M.n XX hXX.1 hXX.2.2 (fun x' => hE.2.2 μ le_rfl x') hE.1 XX0 ψ
    (fun a ha b hb hab => hXX0.2.1 a ha b hb (by
      obtain ⟨t, ht⟩ := hab
      refine ⟨t, ?_⟩
      have e1 : (M.ln G (pt lv c n k)).β 0 t = ψ (M.bt G0 (fun j => pt lv c n k (ι j)) Fin.elim0 0 t) :=
        (congrFun (congrFun hβ 0) t).symm
      rw [e1, ← map_sub, ← map_sub, hSub.2.1] at ht
      exact ht))
    (by rw [Finset.sum_congr rfl fun κ _ => hbc κ]; exact hsum0) x hx
  exact ⟨a, ha⟩

end
end AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
