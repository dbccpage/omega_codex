import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.Positivity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.TestFunctionConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (uni_inv upperLeftEmbedding_mem_maximalCompact)
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (unipotent_archEmbed superdiagonal_archEmbed)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem uni_up (hm : St_mat) {R : Type} [CommRing R] {y : GL (Fin m) R} (h : Uni y) : Uni (up m.le_succ y) := by
  rw [((hm R (m + 1)).z0 _).2.1]
  exact ((hm R (m + 1)).up m m.le_succ y).2.2.1 0 ((((hm R m).z0 _).2.1).1 h)

theorem inv_of (hp : St_psi) (hm : St_mat) (v : Pl k) (c : k) (κ₁ : G k (m + 1) → ℂ) (κ' : G k m → ℂ)
    (ty₁ : ∀ y g, Uni y → κ₁ (y * g) = psi (algebraMap k _ c * (sup 0 y - ev v (pv v (sup 0 y)))) * κ₁ g)
    (ty' : ∀ y g, Uni y → κ' (y * g) = psi (algebraMap k _ (-c) * (sup 0 y - ev v (pv v (sup 0 y)))) * κ' g) (y h : G k m) (hy : Uni y) :
    κ₁ (up m.le_succ (y * h)) * κ' (y * h) = κ₁ (up m.le_succ h) * κ' h := by
  rw [map_mul, ty₁ _ _ (uni_up hm hy), ty' _ _ hy, ((hm (Ad k) (m + 1)).up m m.le_succ y).2.2.2.1 0]
  linear_combination (κ₁ (up m.le_succ h) * κ' h) * psi_neg hp c (sup 0 y - ev v (pv v (sup 0 y)))

theorem unipotent_equivariant_of_localComponent_eq_one (hm : St_mat) (v : Pl k) (c : k) (κ : G k n → ℂ)
    (ty : ∀ y g, Uni y → κ (y * g) = psi (algebraMap k _ c * (sup 0 y - ev v (pv v (sup 0 y)))) * κ g) (y g : G k n) (hy : Uni y) (hv : gv v y = 1) :
    κ (y * g) = psi (algebraMap k _ c * sup 0 y) * κ g := by
  rw [ty y g hy, pv_sup_eq_zero_of_localComponent_eq_one hm v hv, ev_zero, sub_zero]

theorem norm_sub_one_entry_le_one (hb : St_bas) (hc : St_cmp) (u : Pl k) {κ : GL (Fin n) (u.adicCompletion k)} (h : κ ∈ KO u n) (a b : Fin n) : ‖(κ.val - 1) a b‖ ≤ 1 := by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine (((hb k).nrm u _).2.2 _).2.trans (max_le (((hc k n).ko u κ).1 h a b).1 ?_)
  rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp

theorem k0_lev (hb : St_bas) (hc : St_cmp) {S : Finset (Pl k)} {v : Pl k} {M : (Ad k)ˣ} (hM : IsModulus₂ (S : Set (Pl k)) M) {z : G k n} (h1 : ∀ u ∈ S.erase v, gv u z = 1) (h2 : ∀ u, gv u z ∈ KO u n) :
    ∀ u ≠ v, gv u z ∈ KO u n ∧ ∀ a b, ‖((gv u z).val - 1) a b‖ ≤ ‖pv u M.val‖ := by
  intro u hu
  refine ⟨h2 u, fun a b => ?_⟩
  by_cases hS : u ∈ S
  · rw [h1 u (Finset.mem_erase.2 ⟨hu, hS⟩)]; simp
  · rw [hM.2.2 u (by simpa using hS)]; exact norm_sub_one_entry_le_one hb hc u (h2 u) a b

theorem near_lev {S' : Finset (Pl k)} {M₀ M : (Ad k)ˣ} {η : G k n} (h : Near (S' : Set (Pl k)) 0 M₀ η) (hM : ∀ u ∈ S', ‖pv u M₀.val‖ ≤ ‖pv u M.val‖) (u : Pl k) :
    gv u η ∈ KO u n ∧ ∀ a b, ‖((gv u η).val - 1) a b‖ ≤ ‖pv u M.val‖ := (near_mono h hM).2.2 u

theorem cut_of (hc : St_cmp) (hm : St_mat) (v : Pl k) (c : k) {S' : Finset (Pl k)} (hv : v ∉ S') (M₀ M : (Ad k)ˣ) (μ : G k (m + 1) →₀ ℂ) (Λ W₁ κ₁ : G k (m + 1) → ℂ)
    (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (hw : w 1 ≠ 0) (a : GL (Fin m) (EE k) → ℂ) (z₀ : ℂ) (hFk : ∀ h, W₁ h = w (gv v h) * κ₁ h) (hW : W₁ = act μ Λ)
    (hΛ : ∀ σ, Λ (jE (up m.le_succ σ)) = a σ * (w 1 * z₀))
    (hcH : ∀ (h : G k m) (x : G k (m + 1)), IsTrivialOffPlaces S' h → Ofs S' x →
      (act μ Λ (up m.le_succ h * x) = 0 ∨ ∃ b η : G k m, Uni b ∧ IsTrivialOffPlaces S' b ∧ Near S' 0 M₀ η ∧ h = b * η ∧ act μ Λ (up m.le_succ h * x) = psi (algebraMap k _ c * sup 0 b) * Λ x) ∧
      (Near S' 0 M h → Near S' 0 M₀ h ∧ act μ Λ (up m.le_succ h * x) = Λ x))
    (σ : GL (Fin m) (EE k)) (hS : G k m) (hOn : IsTrivialOffPlaces S' hS) :
    (κ₁ (up m.le_succ (jE σ * hS)) = 0 ∨ ∃ b η : G k m, Uni b ∧ IsTrivialOffPlaces S' b ∧ Near S' 0 M₀ η ∧ hS = b * η ∧
        κ₁ (up m.le_succ (jE σ * hS)) = psi (algebraMap k _ c * sup 0 b) * (a σ * z₀)) ∧
      (Near S' 0 M hS → Near S' 0 M₀ hS ∧ κ₁ (up m.le_succ (jE σ * hS)) = a σ * z₀) := by
  have e1 : up m.le_succ (jE σ * hS) = up m.le_succ hS * jE (up m.le_succ σ) := by
    rw [archEmbedding_mul_comm hc hOn.1, map_mul, upperBlock_archEmbedding hc hm]
  have e2 : gv v (up m.le_succ hS * jE (up m.le_succ σ)) = 1 := by
    rw [map_mul, ((hc k (m + 1)).jE _).2 v, localComponent_upperBlock hm, hOn.2 v (by simpa using hv), map_one, one_mul]
  have e3 : act μ Λ (up m.le_succ hS * jE (up m.le_succ σ)) = w 1 * κ₁ (up m.le_succ (jE σ * hS)) := by
    rw [← hW, hFk, e2, e1]
  obtain ⟨c1, c2⟩ := hcH hS (jE (up m.le_succ σ)) hOn (fun u _ => ((hc k (m + 1)).jE _).2 u)
  rw [e3, hΛ] at c1 c2
  constructor
  · rcases c1 with h0 | ⟨b, η, hb, hbO, hη, e, hval⟩
    · left; exact (mul_eq_zero.1 h0).resolve_left hw
    · right
      refine ⟨b, η, hb, hbO, hη, e, mul_left_cancel₀ hw ?_⟩
      rw [hval]; ring
  · intro hN
    obtain ⟨h1, h2⟩ := c2 hN
    exact ⟨h1, mul_left_cancel₀ hw (by rw [h2]; ring)⟩

end GeneralLinearForms.Proofs₂.TestFunctionConstruction
