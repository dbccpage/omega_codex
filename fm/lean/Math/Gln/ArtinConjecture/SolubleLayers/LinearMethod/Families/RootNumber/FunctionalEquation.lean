import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RootNumber.TameGaussSums
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.Complex

noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  {S : Set QPlace} {c : GQ}
open Complex Polynomial Pointwise

theorem gam_pow {m : ℤ} (h : W.top < m) : ((∏ k ∈ W.weights.image (· + m), I ^ k / Gammaℂ (0 + k)) *
    ∏ k ∈ W.weights.image (· + (1 - m)), I ^ (-k) * Gammaℂ (1 - 0 - k)) ^ 4 = 1 := by
  have e : W.weights.image (· + (1 - m)) = (W.weights.image (· + m)).image (1 - ·) := by
    conv_lhs => rw [Basic.weights, ← Finset.image_univ_of_surjective Fin.rev_surjective]
    simp only [Basic.weights, Finset.image_image]
    refine Finset.image_congr fun j _ => ?_
    have : ((j.rev : ℕ) : ℤ) = 2 * W.b - (j : ℕ) := by have : W.N = 2 * W.b + 1 := rfl; rw [Fin.val_rev]; omega
    simp only [comp_apply, Basic.wt, this, Basic.top, Nat.cast_mul]; ring
  rw [e, Finset.prod_image sub_right_injective.injOn, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun k hk => ?_
  have : 0 < k := by
    rw [Basic.weights, Finset.image_image] at hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    have : (0 : ℤ) ≤ (j : ℕ) * W.κ := by positivity
    simp only [comp_apply, Basic.wt]; omega
  have ne : Gammaℂ k ≠ 0 := mul_ne_zero (by simp) (Gamma_ne_zero_of_re_pos (by simpa))
  have i (k : ℤ) : (I ^ k) ^ 4 = 1 := by rw [← zpow_natCast, zpow_comm, zpow_natCast]; simp
  simp [mul_pow, div_pow, i, ne]

theorem mem_F₀ {g} : ofAbsGaloisRat p g ∈ B.E₀ ↔ g ∈ grp B.F₀ := show toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ grp B.F₀ ↔ _ by rw [toAbsGaloisRat_ofAbsGaloisRat]

variable (π) in
@[reducible] def shift : Form := { π with
  x := π.x - 1
  weights σ := (π.weights σ).map ⟨(· - 1), sub_left_injective⟩
  inf σ := by simpa using π.inf σ }

theorem shift_euler (w : RamanujanSelberg.Pl π.K) : (shift π).euler w = (π.euler w).comp (.C ((LocalCorrespondence.lf w).q : ℂ) * X) := Polynomial.funext fun z => by
  obtain ⟨V, h⟩ := π.exists_isPar w
  obtain ⟨Φ, f⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf w)
  rw [eval_comp, h.eval_euler f, Z.Form.IsPar.eval_euler (π := shift π) h f]
  refine congrArg (fun z : ℂ => LinearMap.det (1 - z • Z.Form.FC.frob V Φ)) ?_
  simp [sub_eq_add_neg, cpow_add _ _ (Z.Form.FC.q_ne _)]; ring

theorem shift_bracket {F} : (shift π).IsBracket ∅ ∅ F → π.IsBracket ∅ ∅ fun s => F (1 + s) := fun ⟨d, r, h⟩ =>
  ⟨by fun_prop, r, fun s hs => (h (1 + s) (hs.trans (lt_one_add _))).imp fun L h => ⟨h.1.congr_fun fun w => by
    rw [shift_euler]; simp [neg_add, -neg_add_rev, cpow_add _ _ (Z.Form.FC.q_ne _), cpow_neg_one, mul_inv_cancel_left₀ (Z.Form.FC.q_ne _)], by simpa using h.2⟩⟩

theorem isDual_shift {ρ ρ₁ : Form} (d : ArtinGalois.Z.IsDual π π₁) (t : π.IsTwist B.ι χ ρ) (t₁ : π₁.IsTwist B.ι (C.cyc p / χ) ρ₁) : ArtinGalois.Z.IsDual ρ (shift ρ₁) := by
  refine ⟨t₁.field.trans (d.1.trans t.field.symm), ?_⟩
  filter_upwards [Z.PartialLFunctionIdentity.ae_val t, Z.PartialLFunctionIdentity.ae_euler t, Z.PartialLFunctionIdentity.ae_euler t₁, d.2, (eventually_ne_atTop p).comap QPlace.char] with v ⟨φ, z, f, e⟩ a b ⟨m, e1, e2⟩ ne
  rw [a φ z f e, show (shift ρ₁).pl v = ρ₁.pl v from rfl, shift_euler, b φ (((LocalCorrespondence.lf (ρ₁.pl v)).q : ℂ)⁻¹ / z) (d.1 ▸ f)
    (by simp [e, cyc_frob ne f, Z.PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, t₁.field, d.1]), e1, e2]
  simp only [Z.PartialLFunctionIdentity.ofRoots_comp]
  refine ⟨_, rfl, congrArg _ ?_⟩
  simp only [Multiset.map_map, comp_apply]
  have := Z.Form.FC.q_ne (LocalCorrespondence.lf (ρ₁.pl v))
  exact Multiset.map_congr rfl fun _ _ => by field_simp

end ArtinSoluble.L.Fam.RootNumber₂
