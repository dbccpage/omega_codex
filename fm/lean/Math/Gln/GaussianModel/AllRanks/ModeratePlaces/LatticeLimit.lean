import Gln.GaussianModel.AllRanks.ModeratePlaces.PartialActions
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Puiseux.Main
import Gln.GaussianModel.QuaternionForms.Rings.Action.Constructions

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Filter Topology

variable {L : Type} [CField L] {b b' : L} {g : 𝔖} {a a' : ℕ}

structure Filtered (B : CSubring L) where
  E : Type
  [field : VField E]
  act : Act B.Ty E
  [unital : act.Unital]
  bounded (b : B.Ty) : ∃ a : ℕ, ∀ g : 𝔖, (-a : ℝ) ≤ v (act (g • b))
  const (c) : 0 ≤ v (act (B.ofConst c))
  rank_le (b : B.Ty) : ‖act b‖ ≤ ‖(b : L)‖
  len_le {b : B.Ty} : IsUnit (b : L) → len (act b) ≤ pole (act b)

attribute [instance] Filtered.field Filtered.unital

theorem exists_series (K : Type) [OpField K] : ∃ (E : Type) (_ : VField E), Nonempty (Series K E) := by
  obtain ⟨P⟩ := nonempty_puiseux K
  let _ := P.field
  refine ⟨_, _, ⟨⟨((Const.incl _).comp P.const).toNHom, fun a => v_const_nonneg (P.const a).mem, _, fun a => ?_, P.within_X⟩⟩⟩
  refine (𝒪.coe_apart (.of_fixed fun g => ?_)).commute
  rw [P.smul_series]; congr; ext n; simp [PowerSeries.coeff_X]

variable (S : ∀ t, Level L t)

def frames (t : ℕ) : Frame := (S t).frame

def HasDegree (a : ℕ) (b : L) : Prop := ∀ g : 𝔖, g • b ⫫ frames S → ∀ t, ∃ m, (S t).Rep a (g • b) m

variable {S} in
theorem HasDegree.of (p : g • b ⫫ frames S) (h : ∀ t, ∃ m, (S t).Rep a (g • b) m) : HasDegree S a b := fun g' q t => by
  obtain ⟨k, e, f⟩ := p.exists_glue (g := g' * g⁻¹) (h := 1) (by simpa [mul_smul])
  obtain ⟨m, r⟩ := h t
  exact ⟨k • m, by simpa [e, mul_smul] using r.smul (g := k) (by simpa [frames] using congrFun f t)⟩

variable {S} in
theorem HasDegree.const (h : b ∈ consts L) : HasDegree S 0 b := fun g p t => (S t).exists_const (CField.smul_const g h) (p.symm.apply t).symm

def sections : CSubring L where
  carrier := {b | ∃ a, HasDegree S a b}
  const_le _ h := ⟨0, .const h⟩
  one_mem' := ⟨0, .const (one_mem _)⟩
  zero_mem' := ⟨0, .const (zero_mem _)⟩
  neg_mem' {b} := fun ⟨a, h⟩ => ⟨a, fun g p t =>
    let ⟨m, r⟩ := h g (by simpa using p.neg) t; ⟨-m, by simpa using (Level.Rep.one.sub .one).sub r⟩⟩
  add_mem' {b c} := fun ⟨a, h⟩ ⟨a', k⟩ => by
    obtain ⟨g, p⟩ := exists_apart_copy (b, c) (frames S)
    obtain ⟨p, q⟩ := prod_apart.1 p
    exact ⟨a + a', .of (g := g) (smul_add g b c ▸ p.add q) fun t => ⟨_, smul_add g b c ▸ (h g p t).choose_spec.add (k g q t).choose_spec⟩⟩
  mul_mem' {b c} := fun ⟨a, h⟩ ⟨a', k⟩ => by
    obtain ⟨g, p⟩ := exists_apart_copy (b, c) (frames S)
    obtain ⟨p, q⟩ := prod_apart.1 p
    exact ⟨a' + a, .of (g := g) (smul_mul' g b c ▸ p.mul q) fun t => ⟨_, smul_mul' g b c ▸ (h g p t).choose_spec.mul (k g q t).choose_spec⟩⟩
  smul_mem' g _ := fun ⟨a, h⟩ => ⟨a, fun k => by simpa only [mul_smul] using h (k * g)⟩

theorem exists_filtered (thin : ∀ a, Tendsto (fun t => ‖(S t).e (t - a)‖) atTop (𝓝 1)) :
    ∃ M : Filtered (sections S), (∀ {a} {b : (sections S).Ty}, HasDegree S a b → (-a : ℝ) ≤ v (M.act b)) ∧
      ∀ b : (sections S).Ty, ∃ g : 𝔖, g • (b : L) ⫫ frames S ∧ ∀ a (m : ∀ t, (S t).K), (∀ t, (S t).Rep a (g • b) (m t)) →
      Tendsto (fun t => ENNReal.ofReal (∑ s ∈ .range t, ‖(1 - (S t).e s) * (m t * (S t).e s)‖)) (hyperfilter ℕ) (𝓝 (pole (M.act b))) := by
  choose E _ P using fun t => exists_series (S t).K
  replace P := fun t => (P t).some
  choose w hw _ using fun t => (P t).exists_basis (S t).chain
  have thin' (a) : Tendsto (fun t => 1 - ‖(S t).e (t - a)‖) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ((thin a).const_sub 1).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨c, hc⟩ : ∃ c : (∀ t, (S t).K) → ∀ t, E t, ∀ m t, c m t = Ring.inverse (w t) * (P t).const (m t) * w t := ⟨_, fun _ _ => rfl⟩
  have low {a b m} (r : ∀ t, (S t).Rep a b (m t)) (t) : (-a : ℝ) ≤ v (c m t) := hc m t ▸ (hw t).le_v (r t).shift
  have tight {a b m} (r : ∀ t, (S t).Rep a b (m t)) : Tight (hyperfilter ℕ) (c m) := .of_v (low r)
  have (b : L) : ∃ x, ∀ {a m}, (∀ t, (S t).Rep a b (m t)) → x = ulim (hyperfilter ℕ) (c m) := by
    by_cases h : ∃ (a : ℕ) (m : ∀ t, (S t).K), ∀ t, (S t).Rep a b (m t)
    swap; · exact ⟨0, fun r => absurd ⟨_, _, r⟩ h⟩
    obtain ⟨a, m, r⟩ := h
    refine ⟨ulim _ (c m), fun {a' m'} r' => (Ultra.of_near (tight r') (Nominal.lies _) ?_).2⟩
    refine squeeze_zero' (by simp) (Nat.hyperfilter_le_atTop ((eventually_ge_atTop (a' + a)).mono fun t l => ?_)) (thin' (a' + a))
    rw [hc, hc, ← sub_mul, ← mul_sub, ← map_sub]
    exact (rank_mul_le_mid ..).trans (by rw [NHom.rank_map]; simpa using ((r' t).sub (r t)).rank_le (by simp) l)
  choose F hF using this
  have rep (b : (sections S).Ty) (p : b ⫫ (frames S, w)) : ∃ (a : ℕ) (m : ∀ t, (S t).K), ∀ t, (S t).Rep a b (m t) :=
    let ⟨a, h⟩ := b.mem; ⟨a, Classical.skolem.1 (by simpa using h 1 (by simpa using (apart_prod.1 p).1))⟩
  obtain ⟨τ, -, one, -, copy⟩ := Act.exists_of_partial (fun b : (sections S).Ty => F b) (w := (frames S, w)) (z := ()) apart_unit
    (fun g f b p => by
      obtain ⟨a, m, r⟩ := rep b p
      obtain ⟨f, e⟩ := Prod.ext_iff.1 f
      rw [CSubring.Ty.coe_smul, hF _ r, hF _ fun t => (r t).smul (congrFun f t), ← Lim.map_smul]
      exact congrArg _ (funext fun t => by simp [hc, show g • w t = w t from congrFun e t]))
    (fun b b' p q => by
      obtain ⟨a, m, r⟩ := rep b p
      obtain ⟨a', m', r'⟩ := rep b' q
      rw [CSubring.Ty.coe_add, hF _ r, hF _ r', hF _ fun t => (r t).add (r' t), ← Lim.map_add _ (tight r) (tight r')]
      exact congrArg _ (funext fun t => by simp [hc, mul_add, add_mul]))
    (fun b b' p q => by
      obtain ⟨a, m, r⟩ := rep b p
      obtain ⟨a', m', r'⟩ := rep b' q
      rw [CSubring.Ty.coe_mul, hF _ r, hF _ r', hF _ fun t => (r t).mul (r' t), ← Lim.map_mul _ (tight r) (tight r')]
      exact congrArg _ (funext fun t => by simp [hc, mul_assoc, Ring.mul_inverse_cancel_left _ _ (hw t).isUnit]))
  have poles {a b m} (r : ∀ t, (S t).Rep a b (m t)) : Tendsto (fun t => pole (c m t)) (hyperfilter ℕ) (𝓝 (pole (F b))) :=
    hF _ r ▸ ((ulim _).lawTo (tight r)).tendsto_pole (.of_forall (low r))
  replace copy (b : (sections S).Ty) : ∃ g : 𝔖, g • (b : L) ⫫ frames S ∧ τ b = F (g • b) :=
    (copy b).imp fun g h => ⟨CSubring.Ty.coe_apart (c := g • b) (apart_prod.1 h.1).1, h.2⟩
  have bound {a} {b : (sections S).Ty} (h : HasDegree S a b) : (-a : ℝ) ≤ v (τ b) := by
    obtain ⟨g, p, e⟩ := copy b
    choose m r using h g p
    exact e ▸ hF _ r ▸ Lim.le_v _ (.of_forall (low r))
  have : τ.Unital := ⟨by
    rw [one, CSubring.Ty.coe_one, hF _ fun t => .one, ← Lim.map_one (ulim _)]
    exact congrArg _ (funext fun t => by simp [hc, Ring.inverse_mul_cancel _ (hw t).isUnit])⟩
  refine ⟨⟨_, τ, fun b => ?_, fun c => by simpa using bound (b := (sections S).ofConst c) (.const c.mem), fun b => ?_, fun {b} u => ?_⟩, bound, fun b => ?_⟩
  · exact b.mem.imp fun a h g => bound fun k => by simpa only [mul_smul, CSubring.Ty.coe_smul] using h (k * g)
  all_goals obtain ⟨g, p, e⟩ := copy b; obtain ⟨a, h⟩ := b.mem; choose m r using h g p
  · refine e ▸ hF _ r ▸ le_of_forall_pos_le_add fun ε q => Lim.rank_le _ ?_
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop a), (thin' a).eventually_le_const q] with t l k
    grw [hc, rank_mul_le_mid, NHom.rank_map, (r t).rank_le (p.symm.apply t).symm l, k, rank_smul]
  · choose m' un r' using fun t => (r t).exists_unit (p.symm.apply t).symm (isUnit_copy_iff.2 u)
    rw [e, ← (poles r').liminf_eq, hF _ r']
    exact ((ulim _).lawTo (tight r')).len_le_liminf.trans (by simp only [hc, (hw _).len_eq (un _), le_rfl])
  · exact ⟨g, p, fun a m r => by simpa only [hc, (hw _).pole_eq (S _).chain (S _).idem, e] using poles r⟩

end Grand.Place
