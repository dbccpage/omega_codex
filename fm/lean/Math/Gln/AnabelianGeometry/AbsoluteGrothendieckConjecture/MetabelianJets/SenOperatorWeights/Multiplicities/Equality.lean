import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.WeightOnePoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.CosetRepresentatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Counting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Statements

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form GaussField₂)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

theorem sh_mul_near {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ} (L : LeafModule₂ p CC 0 h R f) {μ : ℝ}
    (hG : ∃ r, L.Good μ r) (h3 : ∀ r x x', L.Good μ r → Near (L.β 0) μ x x' → L.GrowthClassSpan r μ x = L.GrowthClassSpan r μ x')
    (x y : CC) (hxy : Near (L.β 0) μ x y) : L.mul μ x = L.mul μ y := by
  unfold LeafModule₂.mul
  rw [h3 _ x y (Classical.epsilon_spec hG) hxy]

theorem lineForm_ab_eq_of_form_ab_eq (M M' : Mod X) {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (c' : Fin g → Fin M'.h → ℂ_[p]) (hf : ∀ k, ∀ v ∈ M'.V, form (c' k) (M'.ab v) = form (c k) (M.ab v))
    (v : X.F) (hv : v ∈ M'.V) : M'.bt G c' Fin.elim0 0 (M'.ab v) = M.bt G c Fin.elim0 0 (M.ab v) := by
  simp only [lineForm_eq_sum_form, hf _ v hv]

theorem sh_relIndex_ne (hEx : MetabelianModulesExist p) (M M' : Mod X) (hV : M'.V ≤ M.V) : M'.V.relIndex M.V ≠ 0 := by
  intro h0
  have e := Subgroup.relIndex_mul_index hV
  rw [h0, zero_mul, ← ((hEx X).2 M').1] at e
  obtain ⟨k, -⟩ := M'.cos 1
  exact absurd k.2 (by omega)

theorem sh_of_le (hEx : MetabelianModulesExist p) (hLoc : EigenbasisWeightCount p) (hCls : ClassesStatement p) (hLe : MultiplicityLeSubgroupMultiplicity p) :
    SeparatedSubgroupShrinking p := by
  intro X M M' g G c c' μ hP hV hf hμ hs hG hG'
  classical
  have hT := sh_tan M.toDat G c hP.1 (sh_N M c hP.2.1)
  have hT' := tangent_weight_one_point_of_subgroup hEx M M' G c c' hP.1 hV hP.2.1 hf hμ hs
  obtain ⟨-, -, h3, ⟨XX, hXX⟩, h5, -⟩ := hCls M.toDat G.CC G.io (M.bt G c Fin.elim0) (Fin.cons 1 Fin.elim0)
    (M.ln G c) μ rfl (hLoc X M).1 hT hμ hG
  obtain ⟨-, -, h3', ⟨XX', hXX'⟩, h5', -⟩ := hCls M'.toDat G.CC G.io (M'.bt G c' Fin.elim0)
    (Fin.cons 1 Fin.elim0) (M'.ln G c') μ rfl (hLoc X M').1 hT' hμ hG'
  have hβ := sh_lin_add G.io (hT.2.2 0).2.1
  have hβ' := sh_lin_add G.io (hT'.2.2 0).2.1
  have hsub : ∀ a', ∃ w ∈ M'.V, M'.bt G c' Fin.elim0 0 a' = M.bt G c Fin.elim0 0 (M.ab w) := fun a' => by
    obtain ⟨w, hw, rfl⟩ := M'.pair.2.2.2.1 a'
    exact ⟨w, hw, lineForm_ab_eq_of_form_ab_eq M M' G c c' hf w hw⟩
  have hNN : ∀ x y, Near (M'.bt G c' Fin.elim0 0) μ x y → Near (M.bt G c Fin.elim0 0) μ x y := by
    rintro x y ⟨a', ha⟩
    obtain ⟨w, -, e⟩ := hsub a'
    exact ⟨M.ab w, e ▸ ha⟩
  obtain ⟨Q, hQ, -, hQs⟩ := sh_cos hV (sh_relIndex_ne hEx M M' hV) M.pair.2.2.1 M.pair.2.2.2.1 hβ hμ.le hs
  obtain ⟨w1, hw1, e1⟩ := hsub 0
  rw [sh_add_zero hβ'] at e1
  refine sh_count (Near (M.bt G c Fin.elim0 0) μ) (Near (M'.bt G c' Fin.elim0 0) μ) ((M.ln G c).mul μ)
    ((M'.ln G c').mul μ) XX XX' (Q.image (M.bt G c Fin.elim0 0)) M.n (M'.V.relIndex M.V) hNN
    (sh_near_refl hβ' hμ.le) (fun _ _ => sh_near_symm hβ') (fun _ _ _ => sh_near_trans hβ')
    (sh_mul_near _ hG h3) (sh_mul_near _ hG' h3') hXX.1 (h5 XX hXX).1 hXX'.1 hXX'.2.2 ?_ ?_ ?_ ?_
    (hLe X M M' g G c c' μ hP hV hf hμ hs hG hG')
  · rw [(h5' XX' hXX').1, ((hEx X).2 M').2.1, ((hEx X).2 M).2.1, ← Subgroup.relIndex_mul_index hV]
    ring
  · rw [Finset.card_image_of_injOn, hQ]
    intro q hq q' hq' e
    refine hQs q hq q' hq' w1 hw1 ?_
    rw [e, ← e1]; simpa using hμ.le
  · intro x _ q hq
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
    exact sh_near_add hμ.le x a
  · intro x hx y hy q hq q' hq' hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hq'
    have e : x = y := hXX.2.1 x hx y hy (sh_near_trans hβ (sh_near_trans hβ (sh_near_add hμ.le x a) (hNN _ _ hn))
      (sh_near_symm hβ (sh_near_add hμ.le y a')))
    subst e
    obtain ⟨b, hb⟩ := hn
    obtain ⟨w, hw, e⟩ := hsub b
    rw [e, add_sub_add_left_eq_sub] at hb
    exact ⟨rfl, by rw [hQs a ha a' ha' w hw hb]⟩

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
