import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.Relation
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]

theorem satake_twist_twist (A : Sat ka K Om) (c c' : Om) : (A.tw c).tw c' = A.tw (c' * c) := by
  funext V; simp [Sat.tw, mul_pow, mul_assoc]

theorem cuspidal_support_holds : Lo.ZMu → G0 → G1 → F1 → C0 → CuspFormsFiniteSupport → B0 → ConstantTermHeckeFormula → FiniteCuspDataOfLevel → CuspFormTwistsAndAdjoints → LocalZetaHeckeIdentity → CSup := by
  intro zm g0 g1 f1 c0 fs b0 zp cl tw _ ka K Om _ _ _ _ gen K0 om ψ k fr sq S N φ A hsq
  have := fr.2.2.1
  have := fr.1
  have s0 : sq ≠ 0 := fun e => (Nat.cast_ne_zero.2 (Nat.card_pos (α := ka)).ne' : (Nat.card ka : Om) ≠ 0) (by rw [← hsq, e]; simp)
  induction k using Nat.strong_induction_on generalizing A with
  | _ k ih =>
  rintro h ⟨g, hg, h0⟩
  by_cases c : ∀ V, V ∉ S → A V = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simpa using c⟩
  push Not at c
  obtain ⟨V₀, hV, c⟩ := c
  have k0 : 0 < k := (h.2 V₀ hV).2.2.1 ▸ Multiset.card_pos.2 c
  have ex : ∃ j, 0 < j ∧ j ≤ k ∧ ∃ g, IsAdelicFamily g ∧ ct j φ g ≠ 0 := ⟨k, k0, le_rfl, g, hg, by
    have u1 : ∀ u, (uj k u : Fam ka K k) = 1 := fun u => funext fun V => by
      have : (Matrix.of fun a b : Fin k => if a = b then (1 : K) else if (a : ℕ) < k ∧ k ≤ b then u (a, b) V else 0) = 1 := by
        ext a b; simp [Matrix.one_apply, b.2.not_ge]
      simp only [uj, this, gl]
      rw [dif_pos (by simp)]; exact Units.ext rfl
    simp only [ct, u1, one_mul]
    rwa [(f1 ka K Om gen K0 om ψ k fr _ _ ⟨0, fun _ _ _ _ _ => rfl⟩).2.2.1 (φ g) fun _ _ => rfl]⟩
  obtain ⟨a, ⟨a0, ak, x, hx, nz⟩, hm⟩ : ∃ a, (0 < a ∧ a ≤ k ∧ ∃ g, IsAdelicFamily g ∧ ct a φ g ≠ 0) ∧ ∀ j, 0 < j → j < a → ∀ g, IsAdelicFamily g → ct j φ g = 0 :=
    ⟨_, Nat.find_spec ex, fun j p q g r => by_contra fun e => Nat.find_min ex q ⟨p, q.le.trans (Nat.find_spec ex).2.1, g, r, e⟩⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a0.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ak
  obtain ⟨A₁, G, cu, h1, g0', hR⟩ := exists_heckeConvolutionRelation zm g0 g1 f1 c0 fs b0 zp cl tw fr hsq h hm hx nz hV
  have nA : ∀ V, V ∉ S → 0 ∉ A.tw (sq ^ (a + 1 + b - 1)) V := fun V hV => by simpa [Sat.tw, s0] using (h.2 V hV).2.1
  obtain ⟨r, φ', A₂, au, n', e⟩ := satake_splitting_integralCosetSum_eq zm g1 fr hR g0' hV fun V hV => ⟨(h.2 V hV).1, nA V hV, by simpa [Sat.tw, s0] using (h1 V hV).1,
    Multiset.card_pos.1 (by simp [Sat.tw, (h1 V hV).2])⟩
  obtain ⟨s, ρ, A', la, p, q⟩ := ih b (by omega) φ' (A₂.tw (sq ^ (b - 1))⁻¹) ⟨au, fun V hV => ⟨(h.2 V hV).1, by
      have : 0 ∉ A₂ V := fun c => nA V hV ((e V hV).1 ▸ Multiset.mem_add.2 (.inr c))
      simpa [Sat.tw, s0] using this, by
      have := congrArg Multiset.card (e V hV).1
      simp only [Sat.tw, Multiset.card_map, Multiset.card_add, (h1 V hV).2, (h.2 V hV).2.2.1] at this ⊢
      omega, fun n t ht y hy => ((e V hV).2 (Units.mk0 t (uniformizer_ne_zero₂ ht)) ht n y hy).trans (by
      rw [Sat.tw, hC_map_mul, pow_mul, pow_mul, inv_pow, inv_pow, mul_inv_cancel_left₀ (by simp [s0])])⟩⟩ n'
  refine ⟨s + 1, Fin.cons (a + 1) ρ, Fin.cons A₁ A', Fin.cons ((sq ^ (a + 1 + b - 1))⁻¹ * (r * ((sq ^ 2) ^ b * sq ^ a)))
    fun i => (sq ^ (a + 1 + b - 1))⁻¹ * sq ^ (b - 1) * la i, Fin.forall_fin_succ.2 ⟨cu, p⟩, fun V hV => ?_⟩
  have e1 : A V = (A.tw (sq ^ (a + 1 + b - 1))).tw (sq ^ (a + 1 + b - 1))⁻¹ V := by
    rw [satake_twist_twist, inv_mul_cancel₀ (by simp [s0])]; simp [Sat.tw]
  have e2 : A₂.tw (sq ^ (a + 1 + b - 1))⁻¹ V = (A₂.tw (sq ^ (b - 1))⁻¹).tw ((sq ^ (a + 1 + b - 1))⁻¹ * sq ^ (b - 1)) V := by
    rw [satake_twist_twist, mul_inv_cancel_right₀ (by simp [s0])]
  rw [e1, Sat.tw, (e V hV).1, Multiset.map_add, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (e2.trans ?_)
  · simp only [Fin.cons_zero]
    rw [satake_twist_twist, ← satake_twist_twist A₁ (r * _)]; rfl
  · rw [Sat.tw, q V hV]
    refine (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Fin.cons_succ]
    rw [← satake_twist_twist (A' i) (la i)]; rfl
end PadicSections.G.FunctionFieldLanglands.B2
