import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Tangency
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Nearness

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weightHom_restrict_mem {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {V V' : Subgroup F} (hV : V' ≤ V) {k : ℤ} {φ : V → ℂ_[p]}
    (hφ : φ ∈ HomsOfWeight₂ p ρ V k) : (fun v : V' => φ ⟨v, hV v.2⟩) ∈ HomsOfWeight₂ p ρ V' k := by
  obtain ⟨H, hHo, hH0, ⟨hc, hadd⟩, heq⟩ := hφ
  refine ⟨H, hHo, hH0, ⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · exact hc.comp (Continuous.subtype_mk continuous_subtype_val _)
  · exact hadd ⟨u, hV u.2⟩ ⟨v, hV v.2⟩
  · exact heq σ hσ ⟨u, hV u.2⟩ (hV hu)

variable {X : AbsoluteGrothendieck.TM.Ctx p}

theorem senMatrix_mulVec_eq_self_of_weight_one (hEx : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (M M' : AbsoluteGrothendieck.TM.Mod X) {g : ℕ} (c : Fin g → Fin M.h → ℂ_[p])
    (c' : Fin g → Fin M'.h → ℂ_[p]) (hV : M'.V ≤ M.V) (hw : ∀ k, WtF p M.act 1 (c k))
    (hf : ∀ k, ∀ v ∈ M'.V, form (c' k) (M'.ab v) = form (c k) (M.ab v)) (k : Fin g) :
    M'.N.mulVec (c' k) = c' k := by
  have h1 := ((hEx X).2 M).2.2.1 1 (c k) |>.1 (hw k)
  have h2 := weightHom_restrict_mem X.ρ hV h1
  have h3 : (fun v : M'.V => form (c' k) (M'.ab v)) ∈ HomsOfWeight₂ p X.ρ M'.V 1 := by
    convert h2 using 1
    funext v
    exact hf k v v.2
  have h4 := ((hEx X).2 M').2.2.1 1 (c' k) |>.2 h3
  have := M'.sen 1 (c' k) h4
  simpa using this

theorem sh_N (M : AbsoluteGrothendieck.TM.Mod X) {g : ℕ} (c : Fin g → Fin M.h → ℂ_[p]) (hw : ∀ k, WtF p M.act 1 (c k))
    (k : Fin g) : M.N.mulVec (c k) = c k := by
  have := M.sen 1 (c k) (hw k)
  simpa using this

theorem sh_ex_ne (M M' : AbsoluteGrothendieck.TM.Mod X) {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (hc : c ≠ 0) (hw : ∀ k, WtF p M.act 1 (c k)) {μ : ℝ} (hμ : 0 < μ)
    (hs : ∀ v ∈ M.V, ‖(M.ln G c).β 0 (M.ab v)‖ ≤ μ → v ∈ M'.V) :
    ∃ v ∈ M'.V, (M.ln G c).β 0 (M.ab v) ≠ 0 := by
  have hT := sh_tan M.toDat G c hc (sh_N M c hw)
  obtain ⟨hne, hl, -⟩ := hT.2.2 0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  have hp : ‖(p : G.CC)‖ < 1 := by
    rw [G.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨N, hN⟩ := sh_small_pow G.io hl hp hμ a
  obtain ⟨v, hvV, hv⟩ := M.pair.2.2.2.1 (((p : ℤ_[p]) ^ N) • a)
  refine ⟨v, hs v hvV ?_, ?_⟩
  · change ‖M.bt G c Fin.elim0 0 (M.ab v)‖ ≤ μ
    rw [hv]; exact hN
  · change M.bt G c Fin.elim0 0 (M.ab v) ≠ 0
    rw [hv, sh_lin_pow G.io hl]
    refine mul_ne_zero (pow_ne_zero _ ?_) ha
    exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem tangent_weight_one_point_of_subgroup (hEx : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (M M' : AbsoluteGrothendieck.TM.Mod X) {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (c' : Fin g → Fin M'.h → ℂ_[p]) (hc : c ≠ 0) (hV : M'.V ≤ M.V) (hw : ∀ k, WtF p M.act 1 (c k))
    (hf : ∀ k, ∀ v ∈ M'.V, form (c' k) (M'.ab v) = form (c k) (M.ab v)) {μ : ℝ} (hμ : 0 < μ)
    (hs : ∀ v ∈ M.V, ‖(M.ln G c).β 0 (M.ab v)‖ ≤ μ → v ∈ M'.V) :
    M'.Tan G.io (M'.bt G c' Fin.elim0) (Fin.cons 1 Fin.elim0) := by
  refine sh_tan M'.toDat G c' ?_ (senMatrix_mulVec_eq_self_of_weight_one hEx M M' c c' hV hw hf)
  rintro rfl
  obtain ⟨v, hv, hne⟩ := sh_ex_ne M M' G c hc hw hμ hs
  apply hne
  change ∑ k, G.θ k * G.io (form (c k) (M.ab v)) = 0
  simp only [← hf _ v hv, Pi.zero_apply]
  simp [form]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
