import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.Subquotients
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.Purity
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ColengthAlongChains
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.FiniteLengthIntervals

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical ValLat PeriodBoundConeSystems.Gw
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open scoped ENNReal
namespace Ww
variable {L : Type} [Field L] [NumberField L] {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]
def rz (L : Type) [Field L] [NumberField L] : 𝓞 L →+* Matrix (B L) (B L) ℤ := (Algebra.leftMulMatrix (RingOfIntegers.basis L)).toRingHom
omit [Fintype ι] [Fintype κ] in
theorem restrictedMatrix_eq_integerMatrix (θ : Matrix κ ι (𝓞 L)) : mm (rz L) θ = zM θ := by ext p q; exact Algebra.leftMulMatrix_eq_repr_mul _ _ _ _
omit [Fintype ι] in
theorem sc_add (a c : 𝓞 L) : Gw.sc ι (a + c) = Gw.sc ι a + Gw.sc ι c := by
  ext p q; by_cases e : p.1 = q.1 <;> simp [Gw.sc, zM, e, add_mul]
structure IsUniformizerAt (v : Plc L) (a : 𝓞 L) : Prop where
  mem : a ∈ v.I
  ne : a ≠ 0
  gen : ∃ u, IsCoprime u (v.p.1 : 𝓞 L) ∧ ∀ x ∈ v.I, a ∣ u * x
  tau : ∃ a' ≠ 0, (v.p.1 : 𝓞 L) ∣ a' * a ∧ ∀ {A : Arith} (_ : Degree A) {ι : Type} [Fintype ι] {S : A.M.Sub (ι × B L)}, Stable S → A.Word S →
    A.tauAt v.p (Gw.sc ι a) S + A.tauAt v.p (Gw.sc ι a') S = lg S ∧
      A.tauAt v.p (Gw.sc ι a) S * (Real.log v.p.1 * card (B L)) = Real.log (Nat.card v.k) * lg S
theorem exists_isUniformizerAt (v : Plc L) : ∃ a, IsUniformizerAt v a := by
  haveI : Fact v.p.1.Prime := ⟨v.p.2⟩
  obtain ⟨a, a', u', π, π', u, h, h0, aI, a'I, e₁, c₁, e₂, c₂, e₃, nm⟩ := MumfordTateTateForms.N.exists_generator_prime_ideal_pow v.p.1 v.p.2 v.I v.max v.mem v.unr
  have p0 : (v.p.1 : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 v.p.2.ne_zero
  have nu : ∀ x : 𝓞 L, IsCoprime x v.p.1 → x ≠ 0 := fun x c z =>
    v.max.ne_top (Ideal.eq_top_of_isUnit_mem _ v.mem (isCoprime_zero_left.1 (z ▸ c)))
  have n₁ := mul_ne_zero_iff.1 (e₁.trans_ne (mul_ne_zero p0 (nu _ c₁)))
  have n₂ := mul_ne_zero_iff.1 (e₃.trans_ne (pow_ne_zero _ p0))
  refine ⟨a, aI, n₁.1, ⟨u', c₁, fun x hx => ?_⟩, a', n₁.2, a'I a aI, fun {A} dg ι _ S s w => ?_⟩
  · obtain ⟨y, e⟩ := a'I x hx
    exact ⟨y, mul_left_cancel₀ p0 (by linear_combination a * e - x * e₁)⟩
  obtain ⟨Ta, ⟨C, -, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  have t₁ := tau_mul dg s w v.p n₁.1 n₁.2
  rw [e₁, tau_mul dg s w v.p p0 (nu _ c₁), tau_cop dg s w v.p (nu _ c₁) c₁, tau_nat _ v.p.2.ne_zero, padicValNat_self] at t₁
  have t₂ := tau_pow dg s w v.p n₁.1 h
  rw [e₂, tau_mul dg s w v.p n₂.1 (nu _ c₂), tau_cop dg s w v.p (nu _ c₂) c₂] at t₂
  have t₃ := (Fl L).index ι S π w s (RingOfIntegers.coe_ne_zero_iff.2 n₂.1)
  rw [← sc_cast, (Ta.int _ S w).1, Arith.tau, tsum_eq_single v.p fun l hl => by
    rw [tau_dvd dg s w l (e₃.trans (Nat.cast_pow _ _).symm) fun d =>
      hl (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 v.p.2).1 (l.2.dvd_of_dvd_pow d))), mul_zero], ← Rat.cast_abs, nm,
    eq_div_iff (Nat.cast_ne_zero.2 card_ne_zero)] at t₃
  push_cast at t₃ t₁
  rw [add_zero] at t₂
  rw [Real.log_pow, t₂] at t₃
  exact ⟨by linarith, mul_left_cancel₀ (Nat.cast_ne_zero.2 h0.ne' : (h : ℝ) ≠ 0) (by
    change _ = _ * (Real.log (Nat.card (𝓞 L ⧸ v.I)) * _); linarith)⟩
def av (v : Plc L) : 𝓞 L := (exists_isUniformizerAt v).choose
theorem uf (v : Plc L) : IsUniformizerAt v (av v) := (exists_isUniformizerAt v).choose_spec
theorem IsUniformizerAt.two {v : Plc L} {a} (h : IsUniformizerAt v a) {d x} (hx : x ∈ v.I ^ d) : ∃ y z, x = a ^ d * y + (v.p.1 : 𝓞 L) ^ d * z := by
  obtain ⟨u, c, g⟩ := h.gen
  have : Ideal.span {u} * v.I ≤ Ideal.span {a} := Ideal.span_singleton_mul_le_iff.2 fun x hx => Ideal.mem_span_singleton.2 (g x hx)
  have k := Ideal.pow_right_mono this d
  rw [mul_pow, Ideal.span_singleton_pow, Ideal.span_singleton_pow] at k
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (k (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx))
  obtain ⟨s, t, e'⟩ := c.pow (m := d) (n := d)
  exact ⟨s * y, t * x, by linear_combination s * e - x * e'⟩
variable (A) (P : Nat.Primes) (a : 𝓞 L) (d : ℕ) (ι)
abbrev LocalSubobjects (ι : Type) := (A.pl P).T.toPP.Sub ι
abbrev oo (ι : Type) [Fintype ι] : LocalSubobjects A P ι := (A.pl P).T.o.pow ι
def Kw : LocalSubobjects A P (ι × B L) := (oo A P _).map (Gw.sc ι (a ^ d)) ⊔ (oo A P _).map (Gw.sc ι ((P.1 : 𝓞 L) ^ d))
theorem wn : (oo A P (ι × B L)).map (Gw.sc ι ((P.1 : 𝓞 L) ^ d)) = PlaceTorsion.win (A.pl P).T d _ := by
  rw [← Nat.cast_pow, sc_nat, Nat.cast_pow]; exact PeriodBoundJetGap.Wi.b_eq A P d _
theorem window_le_auxSubobject : PlaceTorsion.win (A.pl P).T d _ ≤ Kw A ι P a d := (wn A ι P d).ge.trans le_sup_right
theorem weightedLattice_le_standardLattice : Kw A ι P a d ≤ oo A P _ := sup_le (Sub.map_pow_le _ _) (Sub.map_pow_le _ _)
theorem weightedLattice_mem : Kw A ι P a d ∈ (A.pl P).T.L _ := by
  rw [Kw, wn]; exact (A.pl P).T.map_sup_mem _ _ ((A.pl P).T.o_mem _) _ (Closed.uniformizerPow_mem_L _ ((A.pl P).T.o_mem _))
variable {A ι P}
def df (X Y : LocalSubobjects A P (ι × B L)) : ℝ := ((A.pl P).T.rel X (Y ⊔ Kw A ι P a d)).toReal
variable {a d} {X Y : LocalSubobjects A P (ι × B L)}
theorem fin_K (h : X ≤ oo A P _) (h' : Kw A ι P a d ≤ Y) : (A.pl P).T.rel X Y ≠ ∞ :=
  ne_top_of_le_ne_top (PlaceTorsion.rel_window_ne_top_of_pure PlaceTorsion.pure_o (Nat.cast_nonneg d)) (((A.pl P).T.rel_mono_left h _).trans
    ((A.pl P).T.rel_anti_right _ ((window_le_auxSubobject A ι P a d).trans h')))
theorem mul_le (x y : 𝓞 L) : (oo A P _).map (Gw.sc ι (x * y)) ≤ (oo A P _).map (Gw.sc ι x) := by
  rw [Gw.sc_mul, ← Sub.map_map]; exact Sub.map_mono _ (Sub.map_pow_le _ _)
theorem IsUniformizerAt.kill {v : Plc L} (h : IsUniformizerAt v a) (e : v.p = P) {x} (hx : x ∈ v.I ^ d) : (oo A P _).map (Gw.sc ι x) ≤ Kw A ι P a d := by
  obtain ⟨y, z, rfl⟩ := h.two hx
  rw [sc_add, e]
  exact (PeriodBoundJetGap.Wi.map_add_le _ _ _).trans (sup_le_sup (mul_le _ _) (mul_le _ _))
def ColengthSubobjectCondition (X : LocalSubobjects A P (ι × B L)) : Prop := ∀ c, X.map (Gw.sc ι c) ≤ X
theorem ColengthSubobjectCondition.sup (h : ColengthSubobjectCondition X) (h' : ColengthSubobjectCondition Y) : ColengthSubobjectCondition (X ⊔ Y) := fun c => (Sub.map_sup _ _ _).trans_le (sup_le_sup (h c) (h' c))
theorem ColengthSubobjectCondition.inf (h : ColengthSubobjectCondition X) (h' : ColengthSubobjectCondition Y) : ColengthSubobjectCondition (X ⊓ Y) := fun c => (Sub.map_inf_le _ _ _).trans (inf_le_inf (h c) (h' c))
theorem integerMatrix_mul {μ : Type} (s : Matrix μ κ (𝓞 L)) {ι : Type} (t : Matrix κ ι (𝓞 L)) : zM (s * t) = zM s * zM t := by
  simp only [← restrictedMatrix_eq_integerMatrix]
  ext p q; simp [mm, mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
theorem ColengthSubobjectCondition.map (h : ColengthSubobjectCondition X) (θ : Matrix κ ι (𝓞 L)) : ColengthSubobjectCondition (X.map (zM θ)) := fun c => by
  rw [Sub.map_map, Gw.sc, ← integerMatrix_mul, show (diagonal fun _ => c : Matrix κ κ _) * θ = θ * (diagonal fun _ => c : Matrix ι ι _) from by
    ext; simp [mul_comm], integerMatrix_mul, ← Sub.map_map]
  exact Sub.map_mono _ (h c)
theorem stable_standardLattice : ColengthSubobjectCondition (oo A P (ι × B L)) := fun _ => Sub.map_pow_le _ _
theorem stable_weightedLattice : ColengthSubobjectCondition (Kw A ι P a d) := (stable_standardLattice.map _).sup (stable_standardLattice.map _)
theorem stable_at_prime_of_stable {S : A.M.Sub (ι × B L)} (s : Stable S) : ColengthSubobjectCondition (A.bar P S) := fun c =>
  (A.bar_map P _ S).trans ((A.bar P).monotone (by rw [sc_cast]; exact s _))
theorem bar_o (S : A.M.Sub κ) : A.bar P S ≤ oo A P _ := (A.bar_pure P S).1.2.1
theorem sum_P (Q : Finset (Plc L)) : (∀ v ∈ Q, v.p = P) → ∀ X : LocalSubobjects A P (ι × B L), ColengthSubobjectCondition X → ColengthSubobjectCondition Y → X ≤ oo A P _ →
    ∑ v ∈ Q, (A.pl P).T.rel X (Y ⊔ Kw A ι P (av v) d) ≤ (A.pl P).T.rel X Y := by
  induction Q using Finset.induction_on with
  | empty => exact fun _ _ _ _ _ => zero_le
  | insert v Q n ih =>
    intro m X s s' o
    have mv := m v (Finset.mem_insert_self _ _)
    have i := ih (fun w a => m w (Finset.mem_insert_of_mem a)) _ (s.inf (s'.sup (stable_weightedLattice (a := av v) (d := d)))) s' (inf_le_left.trans o)
    rw [Finset.sum_insert n, ← (A.pl P).T.rel_inf X Y, (A.pl P).T.rel_add (inf_le_inf_left X (le_sup_left (b := Kw A ι P (av v) d))) inf_le_left,
      (A.pl P).T.rel_inf]
    refine add_le_add le_rfl (le_trans (Finset.sum_le_sum fun w hw => ?_) (i.trans ((A.pl P).T.rel_anti_right _ inf_le_right)))
    have mw := m w (Finset.mem_insert_of_mem hw)
    obtain ⟨c, hc, c', hc', e⟩ := Ideal.isCoprime_iff_exists.1 ((Ideal.isCoprime_iff_sup_eq.2 (v.max.coprime_of_ne w.max fun z => n (by
      obtain rfl : v = w := by
        have := mv.trans mw.symm
        cases v; cases w; cases z; cases this; rfl
      exact hw))).pow (m := d) (n := d))
    rw [← (A.pl P).T.rel_sup_left (X ⊓ _)]
    refine (A.pl P).T.rel_mono_left ((Sub.map_one X).ge.trans ?_) _
    rw [show (1 : Matrix (ι × B L) _ ℤ) = Gw.sc ι (c + c') from by rw [e, ← Nat.cast_one (R := 𝓞 L), sc_nat]; simp, sc_add]
    exact (PeriodBoundJetGap.Wi.map_add_le _ _ _).trans (sup_le_sup (le_inf (s c) (le_sup_of_le_right ((Sub.map_mono _ o).trans ((uf v).kill mv hc))))
      (le_sup_of_le_right ((Sub.map_mono _ o).trans ((uf w).kill mw hc'))))
theorem sum_df (Q : Finset (Plc L)) (X Y : ∀ P, LocalSubobjects A P (ι × B L)) (t : Nat.Primes → ℝ≥0∞)
    (h : ∀ P, ColengthSubobjectCondition (X P) ∧ ColengthSubobjectCondition (Y P) ∧ X P ≤ oo A P _ ∧ (A.pl P).T.rel (X P) (Y P) ≤ t P ∧ t P ≠ ∞) :
    ∑ v ∈ Q, Real.log v.p.1 * df (av v) d (X v.p) (Y v.p) ≤ ∑ P ∈ Q.image (·.p), Real.log P.1 * (t P).toReal := by
  refine (Finset.sum_fiberwise_of_maps_to (g := fun v : Plc L => v.p) (t := Q.image (·.p)) (fun _ => Finset.mem_image_of_mem _) _).ge.trans
    (Finset.sum_le_sum fun P _ => ?_)
  rw [Finset.sum_congr rfl (g := fun v => Real.log P.1 * df (av v) d (X P) (Y P)) fun v a => by rw [(Finset.mem_filter.1 a).2], ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  obtain ⟨s, s', o, l, f⟩ := h P
  exact (ENNReal.toReal_sum fun _ _ => fin_K o le_sup_right).ge.trans
    (ENNReal.toReal_mono f ((sum_P _ (fun v a => (Finset.mem_filter.1 a).2) _ s s' o).trans l))
variable {v : Plc L} (dg : Degree A) {S : A.M.Sub (ι × B L)}
include dg
theorem df_w (s : Stable S) (w : A.Word S) : df (av v) d (A.bar v.p S) ⊥ = d * A.tauAt v.p (Gw.sc ι (av v)) S := by
  obtain ⟨a', n, ⟨y, e⟩, t⟩ := (uf v).tau
  have k : ∀ {c : 𝓞 L}, c ≠ 0 → ∀ {Y}, (A.pl v.p).T.rel ((A.bar v.p S).map (Gw.sc ι (c ^ d))) Y ≠ ∞ → ((A.pl v.p).T.rel (A.bar v.p S) Y).toReal ≤
      d * A.tauAt v.p (Gw.sc ι c) S + ((A.pl v.p).T.rel ((A.bar v.p S).map (Gw.sc ι (c ^ d))) Y).toReal := fun {c} n Y f => by
    have q := Arith.tauAtE_ne_top v.p (dg.summable (Gw.sc ι (c ^ d)) S w)
    rw [← tau_pow dg s w v.p n, Arith.tauAt_eq, ← ENNReal.toReal_add q f]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨q, f⟩) ?_
    rw [Arith.tauAtE, show S.map _ = S from img_sc s (pow_ne_zero d n)]
    exact (A.pl v.p).T.rel_triangle _ _ _
  rw [df, bot_sup_eq]
  have z := (A.pl v.p).T.rel_of_le ((Sub.map_mono _ (bar_o S)).trans (le_sup_left : _ ≤ Kw A ι v.p (av v) d))
  have k₁ := k (uf v).ne (z.trans_ne ENNReal.zero_ne_top)
  have l : (A.pl v.p).T.rel ((A.bar v.p S).map (Gw.sc ι (a' ^ d))) (PlaceTorsion.win (A.pl v.p).T d _) ≤ (A.pl v.p).T.rel (A.bar v.p S) (Kw A ι v.p (av v) d) :=
    ((A.pl v.p).T.rel_anti_right _ (by
      rw [Kw, Sub.map_sup, Sub.map_map, Sub.map_map, ← Gw.sc_mul, ← Gw.sc_mul, ← mul_pow, e, mul_pow, mul_comm (a' ^ d), ← wn]
      exact sup_le (mul_le _ _) (mul_le _ _))).trans ((A.pl v.p).T.rel_map_le _ _ _)
  have f := fin_K (a := av v) (d := d) (bar_o (P := v.p) S) le_rfl
  have k₂ := (k n (ne_top_of_le_ne_top f l)).trans (add_le_add le_rfl (ENNReal.toReal_mono f l))
  rw [PlaceTorsion.rel_window_of_pure₂ (A.bar_pure _ S).1 (Nat.cast_nonneg _), (A.bar_pure _ S).2,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_length_nonneg _)), ← (t dg s w).1] at k₂
  rw [z] at k₁
  exact le_antisymm (k₁.trans_eq (add_zero _)) (by linarith)
theorem by_dense {f : A.M.Sub (ι × B L) → ℝ} {c m : ℝ} (l : ∀ S S', f S ≤ f S' + c * d1 S S') (h : ∀ S, Stable S → A.Word S → f S = m * lg S)
    (s : Stable S) : f S = m * lg S := by
  obtain ⟨-, ⟨C, -, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨T, _, e, ve, re, de⟩ := (Fl L).lat ι 1 one_pos
  obtain ⟨x, rfl⟩ := re.ge s
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨y, w, n⟩ := de.ge (Set.mem_univ x) (ε / (|c| + |m| + 1)) (by positivity)
  have q : d1 x y = d1 (e x) (e y) := by rw [d1, ve, ve, SupHomClass.map_sup, InfHomClass.map_inf, one_mul, one_mul]; rfl
  have a := abs_le.1 ((abs_mul m _).trans_le (mul_le_mul_of_nonneg_left (abs_val_sub_le (e x) (e y)) (abs_nonneg m)))
  have l₁ := l (e x) (e y)
  have l₂ := l (e y) (e x)
  have z := d1_nonneg (e x) (e y)
  have := mul_le_mul_of_nonneg_right (le_abs_self c) z
  rw [q, lt_div_iff₀ (by positivity)] at n
  rw [d1_comm, h _ (re.le ⟨y, rfl⟩) w] at l₂
  rw [h _ (re.le ⟨y, rfl⟩) w] at l₁
  simp only [val_eq_length] at a
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [a.1, a.2]
theorem df_bar (s : Stable S) : df (av v) d (A.bar v.p S) ⊥ = d * Real.log (Nat.card v.k) / (Real.log v.p.1 * card (B L)) * lg S := by
  refine by_dense dg (f := fun S => df (av v) d (A.bar v.p S) ⊥) (c := d) (fun S S' => ?_) (fun S s w => ?_) s
  · have r := ((A.pl v.p).T.rel_anti_right _ (sup_le_sup_left (window_le_auxSubobject A ι v.p (av v) d) _)).trans ((A.bars v.p).rel_bar_window_le S S' (Nat.cast_nonneg d))
    have t := ((A.pl v.p).T.rel_triangle _ _ (Kw A ι v.p (av v) d)).trans (add_le_add r ((A.pl v.p).T.rel_sup_left _ _).le)
    have f := fin_K (a := av v) (d := d) (bar_o (P := v.p) S') le_rfl
    have f' := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := d)) (rel_ne_top S S')
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f', f⟩) t
    rw [ENNReal.toReal_add f' f, ENNReal.toReal_mul, toReal_rel, ENNReal.toReal_ofReal (Nat.cast_nonneg _), add_comm] at this
    simp only [df, bot_sup_eq]
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right (val_mono le_sup_left) _) (Nat.cast_nonneg _)))
  · obtain ⟨_, -, -, t⟩ := (uf v).tau
    have q0 : 0 < Real.log v.p.1 := Real.log_pos (by exact_mod_cast v.p.2.one_lt)
    have g : (0 : ℝ) < card (B L) := Nat.cast_pos.2 card_pos
    beta_reduce
    rw [df_w dg s w, eq_div_of_mul_eq (mul_pos q0 g).ne' (t dg s w).2]; ring
end Ww

end JetModuleSystems
