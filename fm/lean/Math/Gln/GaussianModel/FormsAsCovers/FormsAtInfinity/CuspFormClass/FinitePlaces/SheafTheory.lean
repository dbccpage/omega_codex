import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials

noncomputable section

namespace FormsAsCovers.Infinity.True.Finite

open Tests Sheaves Finset

variable {X : Type} (Y : Space X) (S : Sheaves X) (Ω : Set X) (Q : S.Ob → Prop) (C : ℕ)

def ActsNef (u : X → ℝ) : Prop := ∃ v ∈ S.Nef, ∀ (c : ℝ) M, Q M → S.twist (c • (u - v)) M = M

structure IsFinite : Prop extends S.IsThick Q where
  le : S.C ≤ C
  cone (D) {M} : Q M → Q (S.cone D M)
  cancel {D E M} : Q M → S.Eff D → S.Eff E → E ∈ Y.Div → (∀ p : Ω, E p = 0) → S.Kills (D + E) M → S.Kills D M
  inf {D a b M} : Q M → S.Eff D → S.Eff a → S.Eff b → a ⊓ b ∈ Y.Div → (∀ p : Ω, min (a p) (b p) = 0) → S.Kills (D + a) M → S.Kills (D + b) M → S.Kills (D + D) M
  cut {R : ℝ} {M} {k : ℕ} {E : ℕ → X → ℝ} : Q M → 1 ≤ R → (∀ i, S.Eff (E i)) →
    (∀ i ≤ k, ActsNef S Q (R • S.H + ∑ j ∈ range i, E j) ∧ ActsNef S Q (R • S.H - ∑ j ∈ range i, E j)) → S.Kills (∑ j ∈ range k, E j) M →
      S.Built (fun N => Q N ∧ ∃ i < k, S.Kills (E i) N) ((2 * R) ^ C * S.mass M) M
  layers {D K M} : Q M → S.Eff D → S.Eff K → D ⊓ K ∈ Y.Div → (∀ p : Ω, min (D p) (K p) = 0) → ActsNef S Q K → ActsNef S Q (K - D) → S.LiesOn D M →
    S.Built (fun N => Q N ∧ S.Kills D N) ((2 * 1) ^ C * S.mass M) M
  glue {D D' t t'} : S.Eff D → S.Eff D' → S.Additive (fun M => Q M ∧ S.LiesOn D M) t → S.Additive (fun M => Q M ∧ S.LiesOn D' M) t' →
    (∀ M, Q M → S.LiesOn D M → S.LiesOn D' M → t M = t' M) →
    ∃ s, S.Additive (fun M => Q M ∧ S.LiesOn (D + D') M) s ∧ (∀ M, Q M → S.LiesOn D M → s M = t M) ∧ ∀ M, Q M → S.LiesOn D' M → s M = t' M

def on : (X → ℝ) →ₗ[ℝ] Ω → ℝ := .funLeft ℝ ℝ Subtype.val

def IsTame (V : Submodule ℝ (X → ℝ)) : Prop := ∀ g ∈ V, 0 ≤ on Ω g → ∃ E ∈ V, 0 ≤ E ∧ on Ω E = 0 ∧ 0 ≤ g + E

structure Small where
  V : Submodule ℝ (X → ℝ)
  H : X → ℝ
  fin : IsFinite Y S Ω Q C
  le : V ≤ Y.Div
  tame : IsTame Ω V
  div : V ≤ S.Div
  mem : H ∈ V
  nef : H ∈ S.Nef
  below : S.H - H ∈ S.Nef

variable {Y S Ω Q C}

namespace Small

variable (s : Small Y S Ω Q C) {u v D E : X → ℝ} {a : Ω → ℝ} {M : S.Ob}

theorem exists_lift (a : Ω → ℝ) : ∃ v ∈ s.V, (0 ≤ a → 0 ≤ v) ∧ (a ∈ s.V.map (on Ω) → on Ω v = a) := by
  by_cases m : a ∈ s.V.map (on Ω)
  swap; exact ⟨0, zero_mem _, fun _ => le_rfl, fun k => (m k).elim⟩
  obtain ⟨v, m, rfl⟩ := m
  by_cases p : 0 ≤ on Ω v
  swap; exact ⟨v, m, fun k => (p k).elim, fun _ => rfl⟩
  obtain ⟨E, n, -, z, k⟩ := s.tame v m p
  exact ⟨_, add_mem m n, fun _ => k, fun _ => by simp [z]⟩

def lift (a : Ω → ℝ) : X → ℝ := (s.exists_lift a).choose

theorem lift_mem (a) : s.lift a ∈ s.V := (s.exists_lift a).choose_spec.1

theorem lift_eff (p : 0 ≤ a) : S.Eff (s.lift a) := ⟨s.div (s.lift_mem a), (s.exists_lift a).choose_spec.2.1 p⟩

theorem on_lift (m : u ∈ s.V) : on Ω (s.lift (on Ω u)) = on Ω u := (s.exists_lift _).choose_spec.2.2 ⟨u, m, rfl⟩

theorem mass_cone (q : Q M) (m : E ∈ s.V) (p : 0 ≤ E) (z : on Ω E = 0) : S.mass (S.cone E M) = 0 :=
  have n := s.V.smul_mem 2 m
  S.kills_zero.1 (s.fin.cancel (s.fin.cone _ q) ⟨zero_mem _, le_rfl⟩ ⟨s.div n, smul_nonneg zero_le_two p⟩ (s.le n)
    (fun p => mul_eq_zero_of_right _ (congrFun z p)) (by simpa using S.kills_cone ⟨s.div m, p⟩ M))

theorem twist_eq_self_of_on_eq_zero (q : Q M) (m : u ∈ s.V) (z : on Ω u = 0) : S.twist u M = M := by
  obtain ⟨E, n, p, e, k⟩ := s.tame _ (neg_mem m) (by simp [z])
  have one {E} (n : E ∈ s.V) (p : 0 ≤ E) e := (S.ext_zero (s.mass_cone q n p e)).1 (S.ext_cone ⟨s.div n, p⟩ M)
  have := one (add_mem (neg_mem m) n) k (by simp [z, e])
  rwa [neg_add, neg_neg, S.twist_add (s.div m) (s.div (neg_mem n)), one n p e] at this

theorem twist_eq (q : Q M) (m : u ∈ s.V) (n : v ∈ s.V) (e : on Ω u = on Ω v) : S.twist u M = S.twist v M := by
  rw [← add_sub_cancel v u, S.twist_add (s.div n) (s.div (sub_mem m n)), s.twist_eq_self_of_on_eq_zero q (sub_mem m n) (by simp [e])]

theorem cone_eq (q : Q M) (m : u ∈ s.V) (n : v ∈ s.V) (a : 0 ≤ u) (b : 0 ≤ v) (e : on Ω u = on Ω v) : S.cone u M = S.cone v M := by
  obtain ⟨E, i, p, z, k⟩ := s.tame _ (sub_mem m n) (by simp [e])
  have one {D E} (d : S.Eff D) (n : E ∈ s.V) (p : 0 ≤ E) e := (S.ext_zero (s.mass_cone q n p e)).1
    (s.twist_eq_self_of_on_eq_zero (s.fin.cone D q) (neg_mem n) (by rw [map_neg, e, neg_zero]) ▸ S.cone_add d ⟨s.div n, p⟩ M)
  rw [one ⟨s.div m, a⟩ i p z, one ⟨s.div n, b⟩ (add_mem (sub_mem m n) i) k (by simp [e, z]), ← add_assoc, add_sub_cancel]

theorem kills_le (q : Q M) (m : u ∈ s.V) (n : v ∈ s.V) (b : 0 ≤ v) (l : on Ω u ≤ on Ω v) (k : S.Kills u M) : S.Kills v M := by
  obtain ⟨E, i, p, z, l⟩ := s.tame _ (sub_mem n m) (by simpa)
  exact s.fin.cancel q ⟨s.div n, b⟩ ⟨s.div i, p⟩ (s.le i) (congrFun z) (S.kills_mono k fun p _ => by have : 0 ≤ v p - u p + E p := l p; dsimp; linarith)

def cone : PointedCone ℝ (X → ℝ) where
  carrier := {v | v ∈ s.V ∧ v ∈ S.Nef ∧ ∃ R : ℝ, R • s.H - v ∈ S.Nef}
  zero_mem' := ⟨zero_mem _, zero_mem _, 0, by simp⟩
  add_mem' := fun ⟨a, b, R, c⟩ ⟨a', b', R', c'⟩ => ⟨add_mem a a', add_mem b b', R + R', by convert add_mem c c' using 1; module⟩
  smul_mem' := fun ⟨t, p⟩ v ⟨a, b, R, c⟩ => ⟨s.V.smul_mem t a, S.Nef.smul_mem p b, t * R, by simpa [smul_sub, mul_smul] using S.Nef.smul_mem p c⟩

abbrev objects : Objects Ω := ⟨Subtype Q, fun A B C => S.Ext A B C, fun M => S.mass M, fun a M => ∃ D ∈ s.V, 0 ≤ D ∧ on Ω D ≤ a ⊔ 0 ∧ S.Kills D M,
  fun a M => ⟨_, s.fin.twist (s.lift a) M.2⟩, fun a M => ⟨_, s.fin.cone (s.lift a) M.2⟩, s.cone.map (on Ω), on Ω s.H, C⟩

theorem exists_div (h : a ∈ s.objects.Div) : ∃ u ∈ s.V, on Ω u = a :=
  Submodule.span_le (p := s.V.map (on Ω)).2 (by rintro _ ⟨v, m, rfl⟩; exact ⟨v, m.1, rfl⟩) h

theorem on_div (h : a ∈ s.objects.Div) : on Ω (s.lift a) = a := by obtain ⟨u, m, rfl⟩ := s.exists_div h; exact s.on_lift m

theorem exists_eff (h : s.objects.Eff a) : ∃ D ∈ s.V, S.Eff D ∧ on Ω D = a := ⟨_, s.lift_mem a, s.lift_eff h.2, s.on_div h.1⟩

section

variable {N : Subtype Q}

theorem twist_on (m : u ∈ s.V) (q : Q M) : S.twist (s.lift (on Ω u)) M = S.twist u M := s.twist_eq q (s.lift_mem _) m (s.on_lift m)

theorem twist_neg (m : u ∈ s.V) (q : Q M) : S.twist (s.lift (-on Ω u)) M = S.twist (-u) M := s.twist_on (neg_mem m) q

theorem cone_on (m : D ∈ s.V) (p : 0 ≤ D) (q : Q M) : S.cone (s.lift (on Ω D)) M = S.cone D M :=
  s.cone_eq q (s.lift_mem _) m (s.lift_eff fun _ => p _).2 p (s.on_lift m)

theorem kills_on (m : D ∈ s.V) (p : 0 ≤ D) : s.objects.Kills (on Ω D) N ↔ S.Kills D N.1 :=
  ⟨fun ⟨_, n, _, l, k⟩ => s.kills_le N.2 n m p (l.trans (sup_le le_rfl fun _ => p _)) k, fun k => ⟨D, m, p, le_sup_left, k⟩⟩

theorem liesOn_on (m : D ∈ s.V) (p : 0 ≤ D) : s.objects.LiesOn (on Ω D) N ↔ S.LiesOn D N.1 :=
  exists_congr fun n => s.kills_on (s.V.smul_mem (n : ℝ) m) (smul_nonneg n.cast_nonneg p)

theorem kills_mono {a b} (h : s.objects.Kills a N) (l : ∀ p, 0 < a p → a p ≤ b p) : s.objects.Kills b N :=
  let ⟨D, m, p, x, k⟩ := h; ⟨D, m, p, x.trans fun p => by have := l p; dsimp; grind, k⟩

end

theorem built {P : S.Ob → Prop} {P' : Subtype Q → Prop} {c} (h : S.Built (fun N => Q N ∧ P N) c M) (l : ∀ N : Subtype Q, P N.1 → P' N) : ∃ m, s.objects.Built P' c ⟨M, m⟩ := by
  induction h with
  | zero z l => exact ⟨s.fin.zero z, .zero z l⟩
  | of m k => exact ⟨m.1, .of (l _ m.2) k⟩
  | ext t _ _ l a c => exact ⟨s.fin.ext₂ t a.1 c.1, .ext (by exact t) a.2 c.2 l⟩

theorem actsNef {R : ℝ} (p : 0 ≤ R) (m : u ∈ s.V) (h : R • on Ω s.H + on Ω u ∈ s.objects.Nef) : ActsNef S Q (R • S.H + u) := by
  obtain ⟨v, n, e : on Ω v = _⟩ := h
  refine ⟨_, add_mem (S.Nef.smul_mem p s.below) n.2.1, fun c M q => ?_⟩
  rw [show R • S.H + u - (R • (S.H - s.H) + v) = R • s.H + u - v by module]
  exact s.twist_eq_self_of_on_eq_zero q (s.V.smul_mem _ (sub_mem (add_mem (s.V.smul_mem _ s.mem) m) n.1)) (by simp [e])

def sheaves : Sheaves Ω where
  T := s.objects
  one_le := S.one_le.trans s.fin.le
  nef := ⟨_, ⟨s.mem, s.nef, 1, by simp⟩, rfl⟩
  absorbs := by rintro _ ⟨v, ⟨a, b, R, c⟩, rfl⟩; exact ⟨R, _, ⟨sub_mem (s.V.smul_mem R s.mem) a, c, R, by simpa⟩, rfl⟩
  rotate {_ B C} t := let ⟨A, e, m, k⟩ := S.rotate t; ⟨⟨A, s.fin.ext₃ e B.2 C.2⟩, e, m, fun _ => by simp only [k]⟩
  mass_nonneg _ := S.mass_nonneg _
  mass_ext := S.mass_ext
  ext_zero z := (S.ext_zero z).trans Subtype.val_inj
  kills_zero := (s.kills_on (zero_mem _) le_rfl).trans S.kills_zero
  kills_mono := s.kills_mono
  kills_ext t a b := fun ⟨D, m, p, l, k⟩ ⟨D', m', p', l', k'⟩ =>
    ⟨_, add_mem m m', add_nonneg p p', le_sup_of_le_left (add_le_add (l.trans (sup_le le_rfl a)) (l'.trans (sup_le le_rfl b))), S.kills_ext t p p' k k'⟩
  kills_inf {a b M} x y d k l := by
    obtain ⟨D, m, e, o⟩ := s.exists_eff ⟨d, le_inf x.2 y.2⟩
    obtain ⟨u, mu, eu, ou⟩ := s.exists_eff ⟨sub_mem x.1 d, sub_nonneg.2 inf_le_left⟩
    obtain ⟨v, mv, ev, ov⟩ := s.exists_eff ⟨sub_mem y.1 d, sub_nonneg.2 inf_le_right⟩
    have z : on Ω u ⊓ on Ω v = 0 := by rw [ou, ov, ← inf_sub, sub_self]
    rw [← o, two_smul]
    exact (s.kills_on (add_mem m m) (add_nonneg e.2 e.2)).2 (s.fin.inf M.2 e eu ev (Y.inf_div (s.le mu) (s.le mv)) (congrFun z)
      ((s.kills_on (add_mem m mu) (add_nonneg e.2 eu.2)).1 (by rwa [map_add, o, ou, add_sub_cancel]))
      ((s.kills_on (add_mem m mv) (add_nonneg e.2 ev.2)).1 (by rwa [map_add, o, ov, add_sub_cancel])))
  twist_zero M := Subtype.ext ((s.twist_on (zero_mem _) M.2).trans (S.twist_zero _))
  twist_add a b M := by
    obtain ⟨⟨u, m, rfl⟩, v, n, rfl⟩ := And.intro (s.exists_div a) (s.exists_div b)
    refine Subtype.ext ((s.twist_on (add_mem m n) M.2).trans ?_)
    dsimp only
    rw [s.twist_on n M.2, s.twist_on m (s.fin.twist _ M.2), S.twist_add (s.div m) (s.div n)]
  ext_twist _ := S.ext_twist _
  kills_twist _ := fun ⟨D, m, p, l, k⟩ => ⟨D, m, p, l, S.kills_twist _ k⟩
  koszul := by
    rintro _ ⟨u, h, rfl⟩ M
    obtain ⟨N, e, z, t⟩ := S.koszul h.2.1 M.1
    have q k : Q (N k) := k.rec (e ▸ M.2) fun k m => s.fin.ext₃ (t k) (s.fin.twist _ m) m
    refine ⟨fun k => ⟨N k, q k⟩, Subtype.ext e, Nat.le_induction (P := fun k _ => S.mass (N k) = 0) z (fun k _ z => ?_) _ s.fin.le,
      fun k => (congrArg (S.Ext · _ _) (s.twist_neg h.1 (q k))).mpr (t k)⟩
    have T := thick_liesOn (T := S) 0
    exact (T.ext₃ (t k) (T.twist _ (T.zero z)) (T.zero z)).mass_eq le_rfl
  mass_twist := by
    rintro R a b M one ⟨u, m, x : on Ω u = _⟩ ⟨v, n, y : on Ω v = _⟩ e
    obtain rfl : a = on Ω (u - R • s.H) := by simp [x]
    obtain rfl : b = on Ω (R • s.H - v) := by simp [y]
    have h := s.V.smul_mem R s.mem
    have l := S.Nef.smul_mem (zero_le_one.trans one) s.below
    replace e := (s.twist_on (sub_mem m.1 h) M.2).symm.trans ((congrArg Subtype.val e).trans (s.twist_on (sub_mem h n.1) M.2))
    exact (congrArg S.mass (s.twist_on (sub_mem m.1 h) M.2)).trans_le ((S.mass_twist one (by convert add_mem l m.2.1 using 1; module)
      (by convert add_mem l n.2.1 using 1; module) e).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) s.fin.le) (S.mass_nonneg _)))
  ext_cone a M := by
    obtain ⟨D, m, e, rfl⟩ := s.exists_eff a
    simpa only [s.twist_neg m M.2, s.cone_on m e.2 M.2] using S.ext_cone e _
  kills_cone e M := ⟨_, s.V.smul_mem 2 (s.lift_mem _), smul_nonneg zero_le_two (s.lift_eff e.2).2, by rw [map_smul, s.on_div e.1]; exact le_sup_left,
    S.kills_cone (s.lift_eff e.2) _⟩
  cone_add a b M := by
    obtain ⟨⟨u, m, x, rfl⟩, v, n, y, rfl⟩ := And.intro (s.exists_eff a) (s.exists_eff b)
    simpa only [s.twist_neg n (s.fin.cone _ M.2), s.cone_on m x.2 M.2, s.cone_on n y.2 M.2, ← map_add, s.cone_on (add_mem m n) (add_nonneg x.2 y.2) M.2]
      using S.cone_add x y _
  cone_twist a _ _ := Subtype.ext (S.cone_twist (s.lift_eff a.2) (s.div (s.lift_mem _)) _)
  cone_comm a b _ := Subtype.ext (S.cone_comm (s.lift_eff a.2) (s.lift_eff b.2) _)
  cone_ext a := S.cone_ext (s.lift_eff a.2)
  cut {R M k a} one z mono d h := by
    have div i (l : i ≤ k) : a i ∈ s.objects.Div := by
      convert s.objects.Div.smul_mem 2⁻¹ (sub_mem (Submodule.subset_span (d i l).1) (Submodule.subset_span (d i l).2)) using 1; module
    have e i := s.lift_eff (sub_nonneg.2 (mono (Nat.le_succ i)))
    have step i (l : i < k) := s.on_div (sub_mem (div _ l) (div i l.le))
    have m i : ∑ j ∈ range i, s.lift (a (j + 1) - a j) ∈ s.V := sum_mem fun _ _ => s.lift_mem _
    have sum i (l : i ≤ k) : on Ω (∑ j ∈ range i, s.lift (a (j + 1) - a j)) = a i := by
      rw [map_sum, sum_congr rfl fun j m => step j ((mem_range.1 m).trans_le l), sum_range_sub, z, sub_zero]
    have p := zero_le_one.trans one
    exact (s.built (s.fin.cut M.2 one e (fun i l => ⟨s.actsNef p (m i) (by rw [sum i l]; exact (d i l).1),
      (s.actsNef p (s.V.neg_mem (m i)) (by rw [map_neg, sum i l]; exact (d i l).2) :)⟩) ((s.kills_on (m k) (sum_nonneg fun i _ => (e i).2)).1 (by rwa [sum k le_rfl])))
        fun N ⟨i, l, k⟩ => ⟨i, l, _, s.lift_mem _, (e i).2, (step i l).trans_le le_sup_left, k⟩).2
  layers {A M} := by
    rintro ⟨u, m, x : on Ω u = _⟩ ⟨v, n, y : on Ω v = _⟩ h
    have e : on Ω (v - u) = A ⊔ 0 := by rw [map_sub, x, y]; ext p; dsimp; grind
    have d := s.lift_eff (le_sup_right.trans e.ge)
    have a := (s.on_lift (sub_mem n.1 m.1)).trans e
    have b := (s.on_lift n.1).trans y
    have nef {w} (m : w ∈ s.V) (k : on Ω w ∈ s.objects.Nef) : ActsNef S Q w := by simpa using s.actsNef le_rfl m (by rwa [zero_smul, zero_add])
    refine (s.built (s.fin.layers M.2 d (s.lift_eff (le_sup_right.trans y.ge)) (Y.inf_div (s.le (s.lift_mem _)) (s.le (s.lift_mem _)))
      (fun p => (congrArg₂ min (congrFun a p) (congrFun b p)).trans (by dsimp; grind))
      (nef (s.lift_mem _) ⟨v, n, (s.on_lift n.1).symm⟩) (nef (sub_mem (s.lift_mem _) (s.lift_mem _)) ⟨u, m, ?_⟩)
      ((s.liesOn_on (s.lift_mem _) d.2).1 (h.imp fun j k => s.kills_mono k fun p _ => ?_))) fun N k => ⟨_, s.lift_mem _, d.2, a.le, k⟩).2
    · rw [map_sub (on Ω), s.on_lift n.1, s.on_lift (sub_mem n.1 m.1), map_sub, sub_sub_cancel]; rfl
    · rw [a]; exact mul_le_mul_of_nonneg_left (le_max_left ..) j.cast_nonneg
  glue {_ _ t t'} a b x y same := by
    obtain ⟨⟨D, m, e, rfl⟩, D', n, e', rfl⟩ := And.intro (s.exists_eff a) (s.exists_eff b)
    obtain ⟨t, rfl⟩ := Subtype.val_injective.surjective_comp_right t
    obtain ⟨t', rfl⟩ := Subtype.val_injective.surjective_comp_right t'
    simp only [Objects.Additive, ← map_add, s.liesOn_on m e.2, s.liesOn_on n e'.2, s.liesOn_on (add_mem m n) (add_nonneg e.2 e'.2)] at x y same ⊢
    obtain ⟨s, add, u, u'⟩ := s.fin.glue (t := t) (t' := t') e e' (fun A B C h a b c => @x ⟨A, a.1⟩ ⟨B, b.1⟩ ⟨C, c.1⟩ h a.2 b.2 c.2)
      (fun A B C h a b c => @y ⟨A, a.1⟩ ⟨B, b.1⟩ ⟨C, c.1⟩ h a.2 b.2 c.2) fun M m => same ⟨M, m⟩
    exact ⟨fun M => s M.1, fun A B C h x y z => add h ⟨A.2, x⟩ ⟨B.2, y⟩ ⟨C.2, z⟩, fun M => u M.1 M.2, fun M => u' M.1 M.2⟩

end Small

end FormsAsCovers.Infinity.True.Finite
