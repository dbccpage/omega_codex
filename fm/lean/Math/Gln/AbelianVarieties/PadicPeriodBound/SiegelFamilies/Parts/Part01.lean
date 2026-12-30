import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.Relations
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.Generator
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.FrameCocycle

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace A
variable {K₀ K₁ : IntermediateField ℚ ℂ} {r n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {d : MP (Fin (r * n)) (IntegersAwayFrom₂ K₁ Φ.b)}
  {c : Fin r → IntegersAwayFrom₂ K₁ Φ.b} {io : ℂ →+* ℂ_[p]}

theorem slow_pw (H : Φ.Fam l) {τ} (q : ∀ a, sl fp a τ ∈ Φ.T) (C : Fin r → ℕ) (h : ∀ a, Φ.Slow io (C a) (sl fp a τ)) :
    (pw Φ d c).Slow io (∑ a, C a) τ := fun e i j => by
  obtain ⟨⟨a, i⟩, rfl⟩ := (ix r g).surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := (ix r g).surjective j
  have v : ((pw Φ d c).per τ)⁻¹ = bk (ix r g) (ix r g) fun a => (Φ.per (sl fp a τ))⁻¹ := inv_eq_right_inv (by
    rw [period_familyPower, reindexedBlockDiagonal_mul₃, ← reindexedBlockDiagonal_one₃ (ix r g)]
    exact congrArg _ (funext fun a => mul_nonsing_inv _ (H.per_unit (q a))))
  have k := H.chart.2 _ (q a)
  have s : (pw Φ d c).ser τ (fun y => ((pw Φ d c).per y * ((pw Φ d c).per τ)⁻¹) (ix r g (a, i)) (ix r g (b, j))) = tc fun ξ =>
      (if a = b then 1 else 0) * ((fun y => (Φ.per y * (Φ.per (sl fp a τ))⁻¹) i j) ∘ Φ.sec (sl fp a τ)) (sl fp a ξ) :=
    congrArg tc (funext fun ξ => by rw [Function.comp_apply, v, period_familyPower, reindexedBlockDiagonal_mul₃, blockDiagonalMatrix_apply_equiv]; simp [sl_sec])
  have an : AnalyticAt ℂ (fun y => (Φ.per y * (Φ.per (sl fp a τ))⁻¹) i j) (sl fp a τ) := by
    simp only [mul_apply]
    exact Finset.analyticAt_fun_sum _ fun s _ => (H.an.2.1 i s _ (q a)).mul analyticAt_const
  rw [s, coeff_taylorSeries_const_mul, coeff_taylorSeries_comp_blockSlice fp a e _ (an.comp_of_eq k.1 k.2.1)]
  have z : (0 : ℝ) ≤ (e.degree + 2) ^ ∑ a, C a := by positivity
  split_ifs
  · rw [one_mul]
    refine (h a _ i j).trans ?_
    have : (Finsupp.equivFunOnFinite.symm (sl fp a e)).degree ≤ e.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← fp.sum_comp, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun a => ∑ i, e (fp (a, i))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    exact_mod_cast (Nat.pow_le_pow_left (Nat.add_le_add_right this 2) _).trans
      (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)))
  all_goals simpa using z
end A
open A

theorem powStmt_of (hS : Stk) (hL : LawRow) (hP : PreRow) (hB : BrgRow) (hK : KleinRow) (hA : ApartRow) : PowStmt := by
  intro K₀ n g p _ Φ Z l _ io w s F hw G _ _ r
  have H := (hP _ _ _ Φ Z _ l s F).1
  have l0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨K₁, d, c, h, hζ, nm⟩ := ex_adm io.toRingHom H s.fin (C.g0 hw G) (ζ := ee (1 / (32 * l)))
    (IsIntegral.of_pow (n := 32 * l) (mul_pos (by norm_num) (Fact.out : l.Prime).pos) (by
      rw [ee, ← exp_nat_mul, show _ * _ = 2 * Real.pi * I by push_cast; field_simp, exp_two_pi_mul_I]
      exact isIntegral_one)) r
  choose L m hl using h.lift
  have hl' : ∀ a (f : Φ.Reg), ∀ τ ∈ (pw Φ d c).T, (⟨_, m a f.1 f.2⟩ : (pw Φ d c).Reg).1 τ = f.1 (sl fp a τ) := fun a f => hl a f.1 f.2
  have S := h.std hS hB s
  have P := h.pre H
  have B : Bas (pw Φ d c) l := ⟨⟨F.b_dvd.1, F.b_dvd.2.1, F.b_dvd.2.2, hζ⟩, P.dom, P.chart, P.an, P.etale⟩
  have R := relations_familyPower hl' F
  refine ⟨K₁, pw Φ d c, _, _, ix r g, .refl _, h.le, S, isFamily_familyPower hl' F B (hK hL _ _ _ _ _ _ l S B R) (hA _ _ _ _ _ _ l S B R),
    fun s t => by rw [symplecticMatrix_eq_blockDiagonal, blockDiagonalMatrix_apply_equiv], fun τ q => ⟨fun a => ⟨q.1 a, congrFun (blockSlice_coord_familyPower τ a)⟩, fun s t => by rw [period_familyPower, blockDiagonalMatrix_apply_equiv]; rfl,
      fun i x => congrFun (psi_familyPower Φ d c i x τ) 0⟩, fun τ t => ?_⟩
  choose γ t using t
  have gd := fun a => (C.tr_good ⟨F, le_rfl, s.fin⟩ (fun y q => (H.dom.2.2 y q).2) hw G (t a)).1
  have e := nm ((pw Φ d c).y τ) fun a i => by
    rw [show (pw Φ d c).y τ (fp (a, i)) = _ from congrFun (blockSlice_coord_familyPower τ a) i]; exact (t a).2.1 i
  choose C k using fun a => (gd a).2.2.2
  refine ⟨⟨fun a => (t a).1, fun z => ?_⟩, G.1, fun i => (gd (fp.symm i).1).2.1 (fp.symm i).2, e, _, slow_pw F (fun a => (t a).1) C k⟩
  exact zero_ne_one (by rw [← e, show MvPolynomial.aeval ((pw Φ d c).y τ) d = 0 from z, map_zero, norm_zero])

end MumfordTateTateForms.LG.LevelRing
