import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TateBound.ConstantField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TateBound.PolynomialGaussNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.Tf

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup MvPolynomial Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M}

theorem eq_and_eq_of_le_of_mul_eq {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (hApos : 0 < A) (hBpos : 0 < B) (h : a * b = A * B) : a = A ∧ b = B := by
  constructor
  · by_contra hne
    have hlt := lt_of_le_of_ne hA hne
    have : a * b < A * B := calc a * b ≤ a * B := mul_le_mul_of_nonneg_left hB ha
      _ < A * B := mul_lt_mul_of_pos_right hlt hBpos
    linarith
  · by_contra hne
    have hlt := lt_of_le_of_ne hB hne
    have : a * b < A * B := calc a * b ≤ A * b := mul_le_mul_of_nonneg_right hA hb
      _ < A * B := mul_lt_mul_of_pos_left hlt hApos
    linarith

theorem mem_leafConstants_iff (s : Src z) (x : s.G.CC) : x ∈ s.S.C ↔ x ∈ s.G.C' := by
  rw [s.O.memIffMemRangeEmbedding, s.G.memIffMemRangeEmbedding, s.io_eq]

theorem smul_mem_constantField (s : Src z) (σ : s.Γ) {x : s.G.CC} (hx : x ∈ s.G.C') : σ • x ∈ s.G.C' := by
  obtain ⟨a, rfl⟩ := (s.G.memIffMemRangeEmbedding x).1 hx
  rw [← s.io_eq, s.O.io_equiv, s.io_eq]
  exact (s.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩

theorem character_mem_constantField (s : Src z) (σ : s.Γ) : s.ck σ ∈ s.G.C' := (s.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩

theorem norm_character_eq_one₃ (s : Src z) (σ : s.Γ) : ‖s.ck σ‖ = 1 := by
  unfold Src.ck
  rw [s.G.io_norm]
  exact (AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe _).trans (PadicInt.norm_units _)

def restrictActionRingHom (s : Src z) (σ : s.Γ) : s.G.C' →+* s.G.C' :=
  ((MulSemiringAction.toRingHom s.Γ s.G.CC σ).comp s.G.C'.subtype).codRestrict s.G.C'
    fun x => smul_mem_constantField s σ x.2

theorem eval_map_eq_smul_eval (s : Src z) (σ : s.Γ) (v : Fin (M.d + 1 + M.e) → s.G.CC)
    (hv : ∀ k, σ • v k = v k) (P : MvPolynomial (Fin (M.d + 1 + M.e)) s.G.C') :
    eval₂ s.G.C'.subtype v (map (restrictActionRingHom s σ) P) = σ • eval₂ s.G.C'.subtype v P := by
  rw [eval₂_map]
  have h1 : s.G.C'.subtype.comp (restrictActionRingHom s σ) =
      (MulSemiringAction.toRingHom s.Γ s.G.CC σ).comp s.G.C'.subtype := RingHom.ext fun x => rfl
  have h2 : (MulSemiringAction.toRingHom s.Γ s.G.CC σ) ∘ v = v := funext fun k => hv k
  rw [h1]
  conv_lhs => rw [← h2]
  rw [← eval₂_comp_left]
  rfl

theorem eval_mem_constantField (s : Src z) (v : Fin (M.d + 1 + M.e) → s.G.CC) (hv : ∀ k, v k ∈ s.G.C')
    (P : MvPolynomial (Fin (M.d + 1 + M.e)) s.G.C') : eval₂ s.G.C'.subtype v P ∈ s.G.C' := by
  rw [eval₂_eq']
  exact sum_mem fun u _ => mul_mem (P.coeff u).2 (prod_mem fun j _ => pow_mem (hv j) _)

end

end AbsoluteGrothendieck.ConstantClassPlane.Tf
