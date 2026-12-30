import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopesAndTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Surjectivity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopeDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace ParameterBijection
open GeneralLinearForms.Cuspidal BoundedParameterInverseRoots ParameterAdditivity
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m m' : ℕ} [AdeleTopologyProperties K] {L : Place v} {R : Family} {par : Map v t}
  {φ φ' : CompletionLanglandsSubgroup t → ℂ} {x y : ℝ} {π π' : Irr v n} {τ : Irr v m} {τ' : Irr v m'} {h : m + m' = n}

theorem exists_top (L : Place v) (π : Irr v n) : ∃ c, π.Exponent L n c := ((s_exponents L).finite n π n).2.2.imp fun c h => (h.2 c).2 rfl

theorem pure_iff (a : π.Pure L x) : (π.Pure L y ↔ x = y) ∧ (π.Above L y ↔ y < x) := by
  obtain ⟨c, e⟩ := exists_top L π
  have z : (0 : ℝ) < n := by exact_mod_cast π.pos
  have u := (a n c e).2 rfl
  exact ⟨⟨fun b => mul_left_cancel₀ z.ne' (u.symm.trans ((b n c e).2 rfl)), fun e => e ▸ a⟩,
    fun b => lt_of_mul_lt_mul_left (u ▸ b n c π.pos e) z.le, fun l k c k0 e => (mul_lt_mul_of_pos_left l (by exact_mod_cast k0)).trans_le (a k c e).1⟩

theorem datum_exponent (d : π.HasDatum L h x τ τ') : ∃ c, π.Exponent L m c ∧ order v c = m * x :=
  (exists_top L τ).imp fun c e => ⟨(s_stages L n m m' h π τ τ' d.2.2).1 m c e, (d.1 m c e).2 rfl⟩

theorem datum_iff (d : π.HasDatum L h x τ τ') : ¬ π.Pure L y ∧ (π.Above L y ↔ y < x) := by
  obtain ⟨c, e, u⟩ := datum_exponent d
  obtain ⟨c', e'⟩ := exists_top L π
  have z : (0 : ℝ) < m := by exact_mod_cast τ.pos
  have s := fun k c => (s_langlands L).slope n m m' h π x τ τ' k c d
  refine ⟨fun b => ?_, fun b => lt_of_mul_lt_mul_left (u ▸ b m c τ.pos e) z.le, fun l k c k0 e => (mul_lt_mul_of_pos_left l (by exact_mod_cast k0)).trans_le (s k c e).1⟩
  have := τ'.pos
  exact (lt_of_mul_lt_mul_left ((b n c' e').2 rfl ▸ (s n c' e').2 (by omega)) n.cast_nonneg).not_ge (le_of_mul_le_mul_left (u ▸ (b m c e).1) z)

theorem datum_unique {r r'} {h' : r + r' = n} {σ : Irr v r} {σ' : Irr v r'} (d : π.HasDatum L h x τ τ') (d' : π.HasDatum L h' y σ σ') : x = y ∧ m = r := by
  obtain rfl : x = y := eq_of_forall_lt_iff fun _ => (datum_iff d).2.symm.trans (datum_iff d').2
  obtain ⟨c, e, u⟩ := datum_exponent d
  obtain ⟨c', e', u'⟩ := datum_exponent d'
  exact ⟨rfl, le_antisymm (not_lt.1 fun l => (((s_langlands L).slope _ _ _ _ _ _ _ _ _ _ d' e).2 l).ne' u) (not_lt.1 fun l => (((s_langlands L).slope _ _ _ _ _ _ _ _ _ _ d e').2 l).ne' u')⟩

theorem pure_of_twist (a : π.Tempered) (b : π.Twist π' (absPow x)) : π'.Pure L x := by simpa using pure_twist b (((s_decay L).tempered n π).1 a)

variable (L par) in
inductive HasParameter : ∀ {n}, Irr v n → (CompletionLanglandsSubgroup t → ℂ) → Prop
  | pure {n : ℕ} {π₀ π : Irr v n} (x : ℝ) : π₀.Tempered → π₀.Twist π (absPow x) → HasParameter π (nu x * par π₀)
  | datum {n m m' : ℕ} (h : m + m' = n) {π : Irr v n} {τ : Irr v m} {τ' : Irr v m'} {φ φ' : CompletionLanglandsSubgroup t → ℂ} (x : ℝ) :
      π.HasDatum L h x τ τ' → HasParameter τ φ → HasParameter τ' φ' → HasParameter π (φ + φ')

theorem HasParameter.tempered (a : π.Tempered) : HasParameter L par π (par π) := by simpa [nu_zero] using HasParameter.pure (L := L) (par := par) 0 a twist_refl

theorem HasParameter.ex (π : Irr v n) : ∃ φ, HasParameter L par π φ := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨x, a | ⟨m, m', h, τ, τ', d⟩⟩ := (s_langlands L).datum n π
  · obtain ⟨π₀, b⟩ := ((s_exponents L).twist n π (-x)).1
    exact ⟨_, .pure x (((s_decay L).tempered n π₀).2 (by simpa using pure_twist b a)) (by simpa using twist_symm b)⟩
  · have := τ.pos
    have := τ'.pos
    exact (ih m (by omega) τ).elim fun _ a => (ih m' (by omega) τ').elim fun _ b => ⟨_, .datum h x d a b⟩

variable (H : Setting t L R) (hpar : ByLimits L R par)
include hpar
theorem HasParameter.map_one (r : HasParameter L par π φ) : φ 1 = n := by
  induction r with
  | pure x a => simp [nu_one, hpar.map_one a]
  | datum h x _ _ _ a b => simp [a, b, ← h]
theorem HasParameter.ne_zero (r : HasParameter L par π φ) : φ ≠ 0 := fun e => π.pos.ne' (Nat.cast_eq_zero.1 ((r.map_one hpar).symm.trans (congrFun e 1)))

include H
theorem HasParameter.slopes (r : HasParameter L par π φ) : Slopes φ Set.univ ∧ ∀ y, (π.Pure L y ↔ Slopes φ {y}) ∧ (π.Above L y ↔ Slopes φ (Set.Ioi y)) := by
  have S := s_slopes H.place
  induction r with
  | pure x a b =>
    have z := (HasParameter.pure x a b).ne_zero hpar
    have s := slopes_single (φ := nu x * par _) (x := x).2 (by rw [nu_neg_mul]; exact hpar.eff a)
    simpa only [slopes_mem S s z] using ⟨trivial, fun y => pure_iff (pure_of_twist a b)⟩
  | datum h x d r r' a b =>
    have s := (a.2 x).1.1 d.1
    have s' := (b.2 x).2.1 d.2.1
    refine ⟨slopes_add a.1 b.1, fun y => ⟨iff_of_false (datum_iff d).1 fun k => ?_, (datum_iff d).2.trans ⟨fun l => ?_, fun k => by simpa using slopes_meet S s s' k (r.ne_zero hpar)⟩⟩⟩
    · obtain ⟨_, rfl, rfl⟩ := slopes_meet S s s' k (r.ne_zero hpar)
      obtain ⟨_, u, rfl⟩ := slopes_meet S s' s (by rwa [add_comm] at k) (r'.ne_zero hpar)
      simp at u
    · exact slopes_add (slopes_mono s (by simpa)) (slopes_mono s' (Set.Ioi_subset_Ioi l.le))

theorem HasParameter.eq_iff [Footing] (r : HasParameter L par π φ) (r' : HasParameter L par π' φ') : φ = φ' ↔ π.Iso π' := by
  have key {n} {π π' : Irr v n} {φ φ'} (r : HasParameter L par π φ) (r' : HasParameter L par π' φ') (e : φ = φ' ∨ π.Iso π') (y) : π.Pure L y ↔ π'.Pure L y := by
    rcases e with rfl | e
    · exact ((r.slopes H hpar).2 y).1.trans ((r'.slopes H hpar).2 y).1.symm
    · exact ⟨fun a => by simpa using pure_twist (iso_iff.1 e) a, fun a => by simpa using pure_twist (twist_symm (iso_iff.1 e)) a⟩
  induction r generalizing φ' with
  | pure x a b =>
    refine by_contra fun k => k ?_
    have u := (key (.pure x a b) r' (by tauto) x).1 (pure_of_twist a b)
    cases r' with
    | datum h y d => exact ((datum_iff d).1 u).elim
    | pure y a' b' =>
      obtain rfl := (pure_iff u).1.1 (pure_of_twist a' b')
      refine .trans ⟨fun e => by rw [← nu_neg_mul x (par _), e, nu_neg_mul], congrArg _⟩ ((hpar.injective H a a').trans ?_)
      rw [iso_iff, iso_iff]
      exact ⟨fun e => by simpa using twist_trans (twist_symm b) (twist_trans e b'), fun e => by simpa using twist_trans b (twist_trans e (twist_symm b'))⟩
  | datum h x d r₁ r₂ a b =>
    refine by_contra fun k => k ?_
    have u := key (.datum h x d r₁ r₂) r' (by tauto)
    cases r' with
    | pure y a' b' => exact ((datum_iff d).1 ((u y).2 (pure_of_twist a' b'))).elim
    | datum h' y d' s₁ s₂ =>
      have sp := split_unique (s_slopes H.place) (((r₁.slopes H hpar).2 x).1.1 d.1) (((r₂.slopes H hpar).2 x).2.1 d.2.1) (((s₁.slopes H hpar).2 y).1.1 d'.1) (((s₂.slopes H hpar).2 y).2.1 d'.2.1)
        (r₁.ne_zero hpar) (s₁.ne_zero hpar)
      obtain ⟨rfl, rfl⟩ := (show _ ∨ _ from by_contra fun z => k (iff_of_false (fun e => z (.inl e)) fun e => z (.inr e))).elim
        (fun e => ⟨(sp e).1, by exact_mod_cast (r₁.map_one hpar).symm.trans ((sp e).2.1 ▸ s₁.map_one hpar)⟩)
        fun e => datum_unique ⟨d.1, d.2.1, embeds_twist d.2.2 (iso_iff.1 e) twist_refl twist_refl⟩ d'
      obtain rfl := Nat.add_left_cancel (h.trans h'.symm)
      rw [(s_langlands L).unique _ _ _ h _ _ x _ _ _ _ d d']
      exact .trans ⟨fun e => (sp e).2, fun e => by rw [e.1, e.2]⟩ (and_congr (a s₁) (b s₂))

theorem HasParameter.twist [Footing] (r : HasParameter L par π φ) {s : ℂ} (a : π.Twist π' (absPow s)) : HasParameter L par π' (nu s * φ) := by
  induction r with
  | pure x b c =>
    obtain ⟨σ, d, e, f⟩ := hpar.exists_twist H b s.im
    have k : s + x = ((s.re + x : ℝ) : ℂ) + s.im * I := by simp [Complex.ext_iff]
    rw [← mul_assoc, ← nu_add, k, nu_add, mul_assoc, ← f]
    exact .pure _ e (by simpa only [k, add_neg_cancel_right] using twist_trans (twist_symm d) (twist_trans c a))
  | datum h x d _ _ u u' =>
    obtain ⟨σ, b⟩ := ((s_exponents L).twist _ _ s).1
    obtain ⟨σ', b'⟩ := ((s_exponents L).twist _ _ s).1
    rw [mul_add]
    exact .datum h _ ⟨pure_twist b d.1, above_twist b' d.2.1, embeds_twist d.2.2 a b b'⟩ (u b) (u' b')

theorem HasParameter.onto [Footing] (z : 0 < n) (a : IsParameter n φ) : ∃ π : Irr v n, HasParameter L par π φ := by
  have S := s_slopes H.place
  induction n using Nat.strong_induction_on generalizing φ with | _ n ih => ?_
  obtain ⟨e, s⟩ := (S.1 n φ).1 a
  obtain ⟨x, ψ, ψ', z₁, s₁, s₂, rfl⟩ := slopes_split s fun k => z.ne' (Nat.cast_eq_zero.1 (e.symm.trans (congrFun k 1)))
  obtain ⟨m, τ₀, b, u⟩ := s_onto H hpar _ (slopes_single.1 s₁) fun k => z₁ (by rw [← nu_mul_neg x ψ, k, mul_zero])
  obtain ⟨τ, c⟩ := ((s_exponents L).twist m τ₀ x).1
  have r : HasParameter L par τ ψ := by simpa only [show par τ₀ = _ from u, nu_mul_neg] using HasParameter.pure (L := L) (par := par) x b c
  rw [Pi.add_apply, r.map_one hpar] at e
  rcases eq_or_ne ψ' 0 with rfl | z₂
  · obtain rfl : m = n := by simpa using e
    exact ⟨τ, by rwa [add_zero]⟩
  obtain ⟨m', z', a'⟩ := slopes_rank S s₂ z₂
  obtain rfl : m + m' = n := by rw [((S.1 m' ψ').1 a').1] at e; exact_mod_cast e
  obtain ⟨τ', r'⟩ := ih m' (Nat.lt_add_of_pos_left τ.pos) z' a'
  have d := ((r'.slopes H hpar).2 x).2.2 s₂
  exact ((s_langlands L).ex _ m m' rfl x τ τ' (pure_of_twist b c) d).imp fun π em => .datum rfl x ⟨pure_of_twist b c, d, em⟩ r r'

end ParameterBijection

end GeneralLinearForms.LocalBijection
