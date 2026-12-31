import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.CharacterExtension
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.UnramifiedTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.HeckeCharacterForms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

namespace LocalConstantHomomorphism
open ArtinMapAndLocalConstantLaws
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {v : Pl K} {Y : RealIsobaricSum K} {γ : Sys K}

theorem norm_monodromy (Q : ℝ) (β : Multiset ℂ) : ‖monodromy Q β‖ = 1 := by
  induction β using Multiset.induction_on with
  | empty => simp [monodromy]
  | cons z β ih =>
    rw [monodromy, Multiset.map_cons, Multiset.prod_cons, norm_mul, ← monodromy, ih]
    by_cases h : z = 0 <;> simp [h]
theorem continuous_residueCpow_imaginary : Continuous fun y : ℝ => qs v (y * I) :=
  Continuous.const_cpow (by fun_prop) (.inl (ofReal_ne_zero.2 (one_pos.trans (EpsilonFactors₂.Loc.q1 v)).ne'))
theorem norm_residueCpow_imaginary (y : ℝ) : ‖qs v (y * I)‖ = 1 := by rw [qs, norm_cpow_eq_rpow_re_of_pos (one_pos.trans (EpsilonFactors₂.Loc.q1 v))]; simp
theorem continuous_monodromy (β : Multiset ℂ) : Continuous fun y : ℝ => monodromy (q v) (β.map (· * qs v (y * I))) := by
  simp only [monodromy, Multiset.map_map, Function.comp_def, norm_mul, norm_residueCpow_imaginary, mul_one]
  exact continuous_multiset_prod _ fun z _ => ((continuous_const.mul continuous_residueCpow_imaginary).neg.div_const _).pow _
theorem lr_systemOf (h : Has Y γ) : lr (systemOf Y) = lr γ := ((api K).congr _ _ (members h).2).symm

theorem exists_add {Y' γ'} (h : Has Y γ) (h' : Has Y' γ') : ∃ Z : RealIsobaricSum K, Has Z (γ + γ') ∧ plain v Z = plain v Y * plain v Y' ∧
    ∀ F : Form K → LG p → ℂ, ∑ i, F (Z.f i) = ∑ i, F (Y.f i) + ∑ i, F (Y'.f i) := by
  have z : Has ⟨Y.r + Y'.r, Fin.append Y.f Y'.f, 0⟩ (γ + γ') := ⟨fun _ => rfl, (h.2.and h'.2).mono fun u ⟨⟨b, s, e⟩, b', s', e'⟩ =>
    ⟨Fin.append b b', fun i => by
      induction i using Fin.addCases
      exacts [by dsimp only; rw [Fin.append_left, Fin.append_left]; exact s _, by dsimp only; rw [Fin.append_right, Fin.append_right]; exact s' _], by simp [Fin.sum_univ_add, e, e', h.1 _, h'.1 _]⟩⟩
  refine ⟨_, z, ?_, fun F => by simp [Fin.sum_univ_add]⟩
  simp only [plain, lr_systemOf z, lr_systemOf h, lr_systemOf h', (api K).add.2 _ _ ((api K).sat _ _ h).1 ((api K).sat _ _ h').1]
  simp [EpsilonFactors₂.root, Fin.prod_univ_add, monodromy, div_mul_div_comm]

theorem finOrder [Footing] (P : Piece t) (r : ℚ) : IsOfFinOrder (absPow P.u (r * (2 * Real.pi / Real.log (p : ℕ)))) := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨r.den, r.pos, ContinuousMonoidHom.ext fun x => Circle.ext ?_⟩
  obtain ⟨w, rfl⟩ := ((classField _ p _ _ P.artin.1).2 _ P.artin).1 x
  have l : (Real.log (p : ℕ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)).ne'
  rw [ContinuousMonoidHom.pow_apply, Circle.coe_pow, absPow_artin P.artin, normPow, ← exp_nat_mul]
  refine exp_eq_one_iff.2 ⟨-(r.num * WeilGroup.deg w.1), ?_⟩
  rw [Rat.cast_def]
  simp only [ofReal_mul, ofReal_div]
  push_cast [-natCast_log]
  field_simp

def steady (e : AddChar (Weil t → ℂ) Circle) : AddSubgroup (Weil t → ℂ) where
  carrier := {σ | Continuous fun y => e (σ * normPow t y)}
  zero_mem' := by simpa using continuous_const
  add_mem' a b := (Continuous.mul a b).congr fun y => by rw [add_mul, e.map_add_eq_mul]; rfl
  neg_mem' a := (Continuous.inv a).congr fun y => by rw [neg_mul, e.map_neg_eq_inv]; rfl

theorem of_finOrder [Footing] {e : AddChar (Weil t → ℂ) Circle} (one : 1 ∈ steady e) (fin : ∀ P : Piece t, IsOfFinOrder P.ξ → P.char ∈ steady e ∧ IsTate P.ξ (e P.char))
    (P : Piece t) : IsTate P.ξ (e P.char) := by
  have move {σ} (h : σ ∈ steady e) (x : ℝ) : normPow t x * σ ∈ steady e :=
    (Continuous.comp h (continuous_const_add x)).congr fun y => by simp only [Function.comp_apply, normPow_add, mul_left_comm, mul_assoc]
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨Q, y, f, rfl⟩ : ∃ (Q : Piece t) (y : ℝ), IsOfFinOrder Q.ξ ∧ P = twist Q y :=
    have := Main.Top.s_Ra_adelesLocallyCompact P.E
    have ⟨ξ, y, f, hy⟩ := ((s_grunwald _).2 _ P.ξ).2
    ⟨withChar P ξ, y, f, congrArg (withChar P) (show P.ξ = ξ * absPow P.u y from ContinuousMonoidHom.ext fun x => Circle.ext (by rw [hy, ← absPow_apply]; rfl))⟩
  have c : full Q ∈ steady e := by
    obtain ⟨n, h⟩ := isChar_induce (t := t) (t' := Q.t')
    rw [← sub_add_cancel (full Q) (induce Q.t' t 1), ← char_eq]
    refine add_mem (fin Q f).1 (((steady e).closure_le.2 ?_) (s_generators K p t n _ h))
    rintro _ ⟨x, rfl | ⟨P, g, rfl⟩⟩
    exacts [mul_one (normPow t x) ▸ move one x, move (fin P g).1 x]
  obtain ⟨j, hj⟩ := tate_twist Q (fin Q f).2
  obtain ⟨z, hz, -⟩ := (tate _ _ (twist Q y).ξ).1
  have c0 : 2 * Real.pi / Real.log (p : ℕ) ≠ 0 := (div_pos Real.two_pi_pos (Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt))).ne'
  have := ((mul_right_surjective₀ c0).denseRange.comp Rat.denseRange_cast (continuous_mul_const _)).equalizer
    (g := fun x => (e (twist Q x).char : ℂ)) (h := fun x => qs Q.u (x * I) ^ j * e Q.char)
    (by simp only [char_twist, e.map_sub_eq_div]; exact continuous_subtype_val.comp (Continuous.div' c continuous_const))
    ((continuous_residueCpow_imaginary.zpow₀ j fun x => .inl (norm_ne_zero_iff.1 ((norm_residueCpow_imaginary x).trans_ne one_ne_zero))).mul continuous_const)
    (funext fun r => hj _ _ (fin (twist Q _) (f.mul (finOrder Q r))).2)
  rwa [Circle.ext ((congrFun this y).trans (hj y z hz).symm)]

variable [AdeleTopologyProperties K] {R : Family} (k : GoodField K) (L : Laws R) (hv : PlaceOf t v)
include k L
theorem all : EpsilonFactors₂.All K := have := Main.Top.s_Ra_adelesLocallyCompact ℚ; ((L.2.choose_spec K).1 k).2.1
include hv
theorem exists_one : ∃ Y γ, Has Y γ ∧ onWeil t (R t γ) = 1 ∧ plain v Y = 1 := by
  obtain ⟨Y, h, -, -, r, s⟩ := EpsilonFactors₂.ind.triv (all k L)
  obtain ⟨χ, c, e⟩ := NormTwistShift.exists_norm K 0
  refine ⟨Y, _, h, funext fun w => ?_, by simp [plain, lr_systemOf h, ((api K).sat _ _ h).2 v _ (s v), r, monodromy]⟩
  rw [show (ch 1 : Sys K) = system χ from funext fun u => by simp [system_eq (e u), qs, ch]]
  simpa [onWeil] using NormTwistShift.par_norm L.1 (LocalArtinMap₄.lawsAt L t) hv c (e v) ⟨(w.1, 1), w.2⟩

theorem exists_character (d : Depends K R) : ∃ e : AddChar (Weil t → ℂ) Circle, ∀ Y γ, Has Y γ → (e (onWeil t (R t γ)) : ℂ) = plain v Y := by
  have l := LocalArtinMap₄.lawsAt L t
  have h : Has (⟨0, Fin.elim0, 0⟩ : RealIsobaricSum K) 0 := ⟨fun _ => rfl, .of_forall fun _ => ⟨Fin.elim0, (·.elim0), rfl⟩⟩
  obtain ⟨e, he⟩ := exists_addChar (fun σ (z : Circle) => ∃ Y γ, Has Y γ ∧ σ = onWeil t (R t γ) ∧ (z : ℂ) = plain v Y)
    ⟨_, _, h, by rw [l.sum _ _ k h]; rfl, by rw [plain, lr_systemOf h, (api K).add.1]; simp [EpsilonFactors₂.root, monodromy]⟩
    (by
      rintro _ z _ w ⟨Y, γ, h, rfl, e⟩ ⟨Y', γ', h', rfl, e'⟩
      obtain ⟨Z, a, b, c⟩ := exists_add (v := v) (p := p) h h'
      exact ⟨Z, _, a, by rw [l.sum _ _ k h, l.sum _ _ k h', l.sum _ _ k a, c fun f => R t (FunctorialLifts₂.sat f)]; rfl, by rw [b, ← e, ← e', Circle.coe_mul]⟩)
    (by
      rintro _ z w ⟨Y, γ, h, rfl, e⟩ ⟨Y', γ', h', a, e'⟩
      exact Circle.ext (e.trans ((d p t v Y γ Y' γ' hv h h' a).trans e'.symm)))
  refine ⟨e, fun Y γ h => congrArg _ (he _ ⟨plain v Y, mem_sphere_zero_iff_norm.2 ?_⟩ ⟨Y, γ, h, rfl, rfl⟩)⟩
  rw [plain, norm_div, norm_monodromy, EpsilonFactors₂.ind.norm_root (all k L).2.1.loc h, div_one]

theorem shift {e : AddChar (Weil t → ℂ) Circle} (he : ∀ Y γ, Has Y γ → (e (onWeil t (R t γ)) : ℂ) = plain v Y) (h : Has Y γ) {D} (hD : IsDif D) (y : ℝ) :
    (e (onWeil t (R t γ) * normPow t y) : ℂ) = Pairs.epsilon Y D v (1 / 2 + y * I) / monodromy (q v) ((lr γ v).map (· * qs v (y * I))) := by
  obtain ⟨Y', γ', h', a, b, c⟩ := s_shift K k R p t v L hv Y γ D y h hD
  rw [← a, he _ _ h', plain, lr_systemOf h', b, c]

end LocalConstantHomomorphism
open LocalConstantHomomorphism

theorem s_hom [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_hom K := by
  intro k R p t v L hv d
  obtain ⟨e, he⟩ := exists_character k L hv d
  obtain ⟨Y₁, γ₁, h₁, a₁, b₁⟩ := exists_one k L hv
  obtain ⟨_, ⟨_, D, _, _, hD, -⟩, -⟩ := (tate K v 1).1
  have par {Y γ} (h : Has Y γ) : onWeil t (R t γ) ∈ steady e := continuous_induced_rng.2 <| by
    refine Continuous.congr (.div₀ (continuous_const.mul (.const_cpow (by fun_prop) (.inl (ofReal_ne_zero.2 ?_)))) (continuous_monodromy _) fun y => ?_) fun y => (shift k L hv he h hD y).symm
    · have := one_pos.trans (EpsilonFactors₂.Loc.q1 v)
      have := norm_pos_iff.2 (Proofs₂.DeepTwistGaussSums.idele_component_ne_zero_twist v D)
      positivity
    · exact norm_ne_zero_iff.1 ((norm_monodromy ..).trans_ne one_ne_zero)
  refine ⟨e, Circle.ext (a₁ ▸ (he _ _ h₁).trans b₁), he, of_finOrder (a₁ ▸ par h₁) fun P f => ?_⟩
  obtain ⟨z, hz, -⟩ := (tate _ _ P.ξ).1
  obtain ⟨Y, γ, Y₀, γ₀, h, h₀, a, b⟩ := s_isolated K k R p t v L hv d P z f hz
  replace a : P.char = onWeil t (R t γ) - onWeil t (R t γ₀) := a.symm
  rw [← he _ _ h, ← he _ _ h₀, ← Circle.coe_mul, Circle.coe_inj] at b
  rw [a, e.map_sub_eq_div, b, mul_div_cancel_right]
  exact ⟨sub_mem (par h) (par h₀), hz⟩

end GeneralLinearForms.Deligne
