import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Intertwiners
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.UnramifiedTwist
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2 Weight algHom algHom_apply)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {A B C : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B]
  [CommRing A] [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C] {F : Model 𝔈 K} {P : Par (n + 1)} {ρ : GL (Fin (n + 1)) K → B} {𝒯 : Torus K} {Θ : MC.𝔸 A 𝒯.G} {x : BanachAlgebraPoint p A C}
  {η : 𝒯.G →* Aˣ} {ϖ : Kˣ} {q : ℕ}

variable (η) in
structure IsTw : Prop where
  small : ∀ g, (η g).val - 1 ∈ maximalIdeal A
  unr : ∀ g ∈ 𝒯.E.D, η g = 1

theorem isTw_one : IsTw (1 : 𝒯.G →* Aˣ) := ⟨by simp, fun _ _ => rfl⟩
theorem tw_one : MC.tw (p := p) 1 Θ = Θ := by
  rw [Diag.tw_eq isTw_one.small]; exact Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F' := .id _) (by simp) (by simp) (by simp) Θ

variable (tw : IsTw η)
include tw

theorem IsTw.smul (a : A) : MC.tw (p := p) η (a • Θ) = a • MC.tw (p := p) η Θ := by
  rw [← algebraMap_smul (𝕆 A), Algebra.smul_def, map_mul, MC.tw, ArtinAllFields.Pt.ofChr_algebraMap, ← Algebra.smul_def, algebraMap_smul]
theorem IsTw.pow {t : Kˣ} {e : ℕ} (h : ‖t.val‖ = ‖ϖ.val‖ ^ e) : η (𝒯.S.π t) = η (𝒯.S.π ϖ) ^ e := by
  simpa only [map_div, map_pow, div_eq_one] using tw.unr _ (𝒯.S.mem (t / ϖ ^ e) (by
    rw [Units.val_div_eq_div_val, norm_div, Units.val_pow_eq_pow_val, norm_pow, ← h, div_self (norm_ne_zero_iff.2 t.ne_zero)]))

variable [IsAddTorsionFree A] [Algebra (NormalClosureIntegers K)[X] A] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] A] [Algebra (NormalClosureIntegers K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers K)[X] A (𝕆 A)]
  {Z : (𝒯.G → ArtinSoluble.C.Rec.Pole p (F.Idx (n + 1)) → B) →ₗ[(NormalClosureIntegers K)[X]] 𝕆 A} (sub : P.IsSub ρ) {φ : GL (Fin (n + 1)) K → A}
include sub

theorem IsTw.form (ε : 𝒯.Ext F P.s φ Θ) (bd : HasBdry F P ρ 𝒯.S Z (ε.m.edge ε.θ)) :
    ∃ (ε' : 𝒯.Ext F P.s φ (MC.tw (p := p) η Θ)) (Z' : _), HasBdry F P ρ 𝒯.S Z' (ε'.m.edge ε'.θ) ∧ ∀ H m a (c : Aˣ), IsHecke (P.J K) (P.hk ρ 1) H →
      (∀ g, H g ≠ 0 → η (𝒯.S.π g.det) = c) → Eig F P ρ 𝒯.S Z H m a → Eig F P ρ 𝒯.S Z' H m (algebraMap A _ c * a) := by
  obtain ⟨ε', e⟩ := Diag.ext_twist tw.small tw.unr ε
  obtain ⟨Z', b, k⟩ := Diag.form_twist sub (Diag.small_map tw.small (algebraMap A (𝕆 A))) (fun g m => by rw [MonoidHom.comp_apply, tw.unr g m, map_one]) bd
  exact ⟨ε', Z', e ▸ b, fun H m a c _ h => k H m a (c.map (algebraMap A (𝕆 A)).toMonoidHom) fun g n => by rw [MonoidHom.comp_apply, h g n]⟩

theorem IsTw.hasForm (un : IsUnif ϖ q) {z} (h : HasForm F P ρ 𝒯 φ (Rooted ϖ q z) Θ) :
    HasForm F P ρ 𝒯 φ (Rooted ϖ q (z · * (cond P.o (η (𝒯.S.π ϖ)) (η (𝒯.S.π ϖ))⁻¹).val)) (MC.tw (p := p) η Θ) := by
  obtain ⟨ε, Z, bd, eig⟩ := h
  obtain ⟨ε', Z', bd', k⟩ := tw.form sub ε bd
  generalize hu : cond P.o (η (𝒯.S.π ϖ)) (η (𝒯.S.π ϖ))⁻¹ = u
  have dt (j) (t : Kˣ) : (dg (n + 1) j t).det = ∏ i : Fin (n + 1) with j ≤ i.1, t := Units.ext <| Matrix.det_diagonal.trans <| by
    simp only [Finset.prod_filter, ← not_lt, ite_not, Units.coe_prod]; rfl
  have root {y m b'} (r : Rooted ϖ q (z · * u.val) y m b') : ∃ (e : ℕ) (b : A), Rooted ϖ q z y m b ∧ b' = (u ^ e).1 * b ∧ η (𝒯.S.π y.det) = η (𝒯.S.π ϖ) ^ e := by
    cases r with
    | U j l => exact ⟨(Finset.univ.filter fun i : Fin (n + 1) => j ≤ i.1).card, _, .U j l, by simp [Finset.prod_mul_distrib, mul_comm], by simp [dt]⟩
    | cen t e h => exact ⟨(e + 1) * (n + 1), _, .cen t e h, by simp [Finset.prod_mul_distrib]; ring, by simp [dt, tw.pow h, pow_mul]⟩
  have supp {y} {e : ℕ} (d : η (𝒯.S.π (Matrix.GeneralLinearGroup.det y)) = η (𝒯.S.π ϖ) ^ e) (g) (ne : P.hk ρ y g ≠ 0) : η (𝒯.S.π g.det) = u ^ e := by
    obtain ⟨a, i, b, j, h⟩ := (ite_ne_right_iff.1 ne).1
    have := congrArg (fun x => η (𝒯.S.π x.det)) h
    simp only [map_mul, tw.unr _ (𝒯.S.mem a.det (mem_iwahori_iff₆.1 i).1.2), tw.unr _ (𝒯.S.mem b.det (mem_iwahori_iff₆.1 j).1.2), one_mul, mul_one, d] at this
    rw [← hu]; revert this; cases P.o
    · rw [show (idOrInverseTranspose false g).det = g⁻¹.det from Units.ext (Matrix.det_transpose _)]; simp [inv_eq_iff_eq_inv]
    · exact id
  refine ⟨ε', Z', bd', fun y i m a r => ?_, fun t l Q hQ m c ω hc reg r => ?_⟩ <;> obtain ⟨e, b, r, h, d⟩ := root r
  · rw [h, map_mul]; exact k _ _ _ _ (sub.isHecke_heckeFunction₂ i) (supp d) (eig.hk y i m b r)
  have := k _ _ _ (η (𝒯.S.π ϖ) ^ e) (sub.isHecke_central₂ t) (fun g ne => Eq.symm <| by simpa [d, inv_mul_eq_one] using supp (y := 1) (e := 0) (by simp) _ ne)
    (eig.ctr t l Q hQ m c ((u ^ e)⁻¹ * ω) hc reg (by rwa [Units.val_mul, mul_left_comm, h, Units.inv_mul_cancel_left]))
  rwa [← map_mul, mul_left_comm, ← Units.val_mul, show η (𝒯.S.π ϖ) ^ e * cond P.o ((u ^ e)⁻¹ * ω) ((u ^ e)⁻¹ * ω)⁻¹ = cond P.o ω ω⁻¹ by rw [← hu]; cases P.o <;> simp] at this

end ArtinAllFields.EF.An.Find
