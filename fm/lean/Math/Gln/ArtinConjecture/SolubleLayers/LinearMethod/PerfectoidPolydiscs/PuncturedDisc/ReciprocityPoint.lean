import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.TeichmullerEvaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.TateModuleAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.EquivariantMeans
noncomputable section
open PadicHodge Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open C.Rec hiding deg Emb
open Blk Blk.Tilt Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F)

theorem base (σ : Emb p K) : Λ.B1.IsBase (fun _ => cEmb σ) (Λ.t σ) := by
  have := Λ.base 0 (Nat.zero_le _) (fun _ => σ) (Function.injective_of_subsingleton (α := Fin 1) _)
  rwa [Λ.T.prod_zero] at this
theorem std : Λ.B1.IsStd Λ.U := Λ.T.isStd 0 Λ.T.pos
include Λ in
theorem two : 2 ≤ Module.finrank ℚ_[p] K := by have := Λ.T.pos; rw [Λ.T.rank]; omega
theorem t_ne (σ) : Λ.t σ ≠ 0 := fun h => one_ne_zero (α := K) ((base Λ σ).zeros.inj (by simp [h]))

def gen : Pts Λ := ⟨Λ.t K.val, t_ne Λ _⟩
theorem base_gen : Λ.B1.IsBase (fun _ => C.Rec.emb K 1) (gen Λ) := base Λ K.val

def dil (a : K) : Hol Λ.B1.D →ₐ[ℂ_[p]] Hol Λ.B1.D :=
  (Pi.algHom _ _ fun y => Hol.ev Λ.B1.D (a • y)).codRestrict (holAlg Λ.B1.D) fun f => ((Λ.B1.smul_mor a).mono le_top).comp_mem (Hol.mem _ f)
@[simp] theorem ev_dil (a y f) : Hol.ev _ y (dil Λ a f) = Hol.ev _ (a • y) f := rfl

theorem iota_dil (a y f) : iota _ y (dil Λ a f) = iota _ (a • y) f := iota_pull (Λ.B1.smul_mor a) _ (ev_dil Λ a) f
theorem move_smul (w) (a : K) (y) : move Λ.B1.D w (a • y) = a • move Λ.B1.D w y :=
  iota_inj (D := Λ.B1.D) fun f => by rw [← smul_iota, ← iota_dil, smul_iota, iota_dil]
theorem move_ne (w) (y : Pts Λ) : move Λ.B1.D w y ≠ 0 := fun h => y.2 <| by
  have := move_smul Λ w⁻¹ 0 0
  rwa [zero_smul, zero_smul, ← congrArg (move Λ.B1.D w⁻¹) h, ← move_mul, inv_mul_cancel, move_one] at this

theorem deg_eq_iff {w : weil K} {n : ℤ} : deg w.1 = n ↔ ‖(recip w : K)‖ ^ Module.finrank ℚ_[p] K = (p : ℝ) ^ (-n) := by
  rw [norm_recip, zpow_right_inj₀ Tilt.p_pos Tilt.one_lt_p.ne', neg_inj]
theorem deg_eq_zero {w : weil K} : deg w.1 = 0 ↔ ‖(recip w : K)‖ = 1 := by
  rw [deg_eq_iff, neg_zero, zpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne']

theorem move_gen (w : weil K) : move Λ.B1.D w (gen Λ) = (recip w : K) • (gen Λ).1 := by
  obtain ⟨M, hM⟩ : ∃ M : C.Rec.Model K, ∀ w : weil K, (weilToGalois w, recip w) ∈ M.R := by
    obtain ⟨M⟩ : Nonempty (C.Rec.Model K) := inferInstance
    exact ⟨M, fun w => M.mem_R.2 ((L.ClassFieldTheory₃.Model.mk M.x M.e M.emb M.eq).artin_eq_iff.1 ((recip_eq_iff w _).1 rfl))⟩
  obtain ⟨ρ, -, h⟩ := Leg.Dwork₂.exists_char M (std Λ) (two Λ) (base_gen Λ)
  let G : Subgroup (weil K) := ⟨⟨⟨{w | move Λ.B1.D w (gen Λ) = (recip w : K) • (gen Λ).1}, fun {v w} (a : _ = _) (b : _ = _) => by
    simp [move_mul, move_smul, a, b, smul_smul, mul_comm]⟩, by simp⟩, fun {w} (a : _ = _) => by
      have := congrArg (move Λ.B1.D w.1⁻¹) a
      rw [← move_mul, inv_mul_cancel, move_one, move_smul, ← inv_smul_eq_iff₀ (Units.ne_zero _)] at this
      simpa using this.symm⟩
  obtain ⟨Φ, e⟩ := recip_surjective (Units.mk0 _ Λ.U.ne)
  have a : Φ ∈ G := pt_ext (D := Λ.B1.D) fun b => by
    have := (h (weilToGalois Φ)).2.1 b
    rw [(h _).2.2.1 (M.isSymbol Λ.U (e ▸ hM Φ)), one_smul] at this
    rw [T_move (n := Λ.U.f) (deg_eq_iff.2 ?_), e, Units.val_mk0, Leg.T_pi_smul (std Λ) (two Λ) (base_gen Λ)]
    · exact congrArg (· ^ _) this
    · rw [e, zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left Λ.U.norm_pow
  have b (w) (k : ‖(recip w : K)‖ = 1) : w ∈ G := pt_ext (D := Λ.B1.D) fun b => by
    rw [T_move (n := 0) (deg_eq_zero.2 k), pow_zero, pow_one, ← (h _).2.2.2 _ (hM w) k]; exact (h (weilToGalois w)).2.1 b
  obtain ⟨j, hj⟩ := Λ.U.exists_zpow (recip w).ne_zero
  have := mul_mem (b (w / Φ ^ j) (by
    rw [map_div, map_zpow, e, Units.val_div_eq_div_val, norm_div, hj, Units.val_zpow_eq_zpow_val, norm_zpow]
    exact div_self (zpow_ne_zero _ (norm_ne_zero_iff.2 Λ.U.ne)))) (zpow_mem a j)
  rwa [div_mul_cancel] at this

theorem smul_iota_gen (w : weil K) (f) : w.1 • iota Λ.B1.D (gen Λ) f = iota Λ.B1.D (gen Λ) (dil Λ (recip w) f) := by
  rw [smul_iota, move_gen, iota_dil]

def holomorphicEmbeddingFunction (σ : Emb p K) : Hol Λ.B1.D := Hol.mk _ (Λ.l σ)
@[simp] theorem eval_ellFunction (σ y) : Hol.ev _ y (holomorphicEmbeddingFunction Λ σ) = Λ.l σ y := Hol.ev_mk (Disc.mem_hol (Λ.B1.q_mem _)) y
theorem l_smul (σ) (a : K) (y) : Λ.l σ (a • y) = (σ a : ℂ_[p]) * Λ.l σ y := Λ.B1.q_smul _ a y
theorem l_ne {σ τ : Emb p K} (h : σ ≠ τ) : Λ.l τ (Λ.t σ) ≠ 0 :=
  (base Λ σ).ne _ fun ⟨_, e⟩ => h (AlgHom.ext fun a => (algebraMap _ ℂ_[p]).injective congr($e a))
theorem per_ne (σ τ) : Λ.per σ τ ≠ 0 := by
  unfold Legs.per; split_ifs with h
  · exact mul_ne_zero (by simp [Λ.c_ne, hp.out.ne_zero]) (Finset.prod_ne_zero_iff.2 fun _ h => l_ne Λ (Finset.ne_of_mem_erase h))
  · exact inv_ne_zero (l_ne Λ (Ne.symm h))

variable (K) in
def reciprocityKer : Subgroup (Weil p) := (recip (K := K)).toMonoidHom.ker.map (weil K).subtype

omit [FiniteDimensional ℚ_[p] K] in
theorem mem_reciprocityKer {w : weil K} (h : recip w = 1) : w.1 ∈ reciprocityKer K := ⟨w, h, rfl⟩
theorem reciprocityKer_le_inertia : reciprocityKer K ≤ inertia K := by
  rintro _ ⟨w, h : recip w = 1, rfl⟩; exact mem_inertia.2 ⟨w.2, deg_eq_zero.2 (by simp [h])⟩
variable (K) in
theorem reciprocityKer_le_cycKer : reciprocityKer K ≤ cycKer p := by
  rintro _ ⟨w, h : recip w = 1, rfl⟩
  have d : deg w.1 = 0 := deg_eq_zero.2 (by simp [h])
  exact mem_cycKer.2 ⟨d, Units.ext (Subtype.ext (by simpa [h, d] using (algNorm_recip w).symm))⟩
theorem isClosed_reciprocityKer : IsClosed (reciprocityKer K : Set (Weil p)) :=
  (Subgroup.isClosed_of_isOpen _ (WeilDegreesDigits.isOpen_weil K)).isClosedMap_subtype_val _ (isClosed_eq recip.continuous continuous_const)
instance : CompactSpace (reciprocityKer K) :=
  isCompact_iff_compactSpace.1 (WeilDegreesDigits.isCompact_deg.of_isClosed_subset isClosed_reciprocityKer fun _ h => (mem_inertia.1 (reciprocityKer_le_inertia h)).2)

variable (K) in
def adj (t : Qp p) : Subring (Qp p) := .closure (insert t (Unr p ∪ {a | a ∈ K ∧ ‖a‖ ≤ 1}))

theorem mem_adj (U : C.Rec.Unif p K) {t y : Qp p} (t1 : ‖t‖ < 1) (d : ∃ a ∈ adj K t, U.π = t * a) (N : ℕ) (y1 : ‖y‖ ≤ 1) (h : t ^ N * y ∈ adj K t) :
    y ∈ adj K t := by
  obtain ⟨e, e1, e2⟩ := d
  have π0 : (U.π : Qp p) ≠ 0 := by simpa using U.ne
  have t0 : t ≠ 0 := left_ne_zero_of_mul (e2 ▸ π0)
  have mu {u} (h : u ∈ Unr p) : u ∈ adj K t := Subring.subset_closure (.inr (.inl h))
  have dk (a : K) (h : ‖a‖ < 1) : a / t ∈ adj K t := by
    have : ((a / U.π : K) : Qp p) ∈ adj K t := Subring.subset_closure (.inr (.inr ⟨Subtype.prop _,
      (norm_div a U.π).trans_le (div_le_one_of_le₀ (U.max a h) (norm_nonneg _))⟩))
    convert mul_mem this e1 using 1
    push_cast; field_simp; rw [e2]; ring
  have dec {x} (h : x ∈ adj K t) : ‖x‖ ≤ 1 ∧ ∃ u ∈ Unr p, (x - u) / t ∈ adj K t := by
    induction h using Subring.closure_induction with
    | mem x h =>
      obtain rfl | h | h := h
      · exact ⟨t1.le, 0, zero_mem _, by simp [t0]⟩
      · exact ⟨norm_unr_le ⟨x, h⟩, x, h, by simp⟩
      · obtain ⟨u, ⟨a, b⟩, -⟩ := U.existsUnique_digit (a := ⟨x, h.1⟩) h.2
        exact ⟨h.2, u, Algebra.subset_adjoin ⟨_, U.f_pos, by exact_mod_cast a⟩, dk _ b⟩
    | zero => exact ⟨by simp, 0, by simp⟩
    | one => exact ⟨by simp, 1, by simp⟩
    | neg x _ a => obtain ⟨a, u, b, c⟩ := a; exact ⟨by simpa, _, neg_mem b, by convert neg_mem c using 1; ring⟩
    | add x y _ _ a d =>
      obtain ⟨a, u, b, c⟩ := a; obtain ⟨d, v, e, f⟩ := d
      exact ⟨ultrametric_norm_le_of_eq_add a d rfl, _, add_mem b e, by convert add_mem c f using 1; ring⟩
    | mul x y h _ a d =>
      obtain ⟨a, u, b, c⟩ := a; obtain ⟨d, v, e, f⟩ := d
      exact ⟨by simpa using norm_mul_le_of_le a d, _, mul_mem b e, by convert add_mem (mul_mem c (mu e)) (mul_mem f h) using 1; ring⟩
  have tp := norm_pos_iff.2 t0
  have dv (n : ℕ) : ∀ x, ‖x‖ ≤ 1 → t ^ n * x ∈ adj K t → x ∈ adj K t := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x x1 h
      have l : ‖t * x‖ ≤ ‖t‖ := (norm_mul_le_of_le le_rfl x1).trans (mul_one _).le
      obtain ⟨-, u, a, b⟩ := dec (ih _ (l.trans t1.le) (by rwa [← mul_assoc, ← pow_succ]))
      have c := (dec b).1
      rw [norm_div, div_le_one tp, norm_sub_rev] at c
      obtain ⟨v, e⟩ := p_dvd_unr (u := ⟨u, a⟩) ((ultrametric_norm_le_of_eq_add c l (by simp)).trans_lt t1)
      obtain rfl : u = p * v := congrArg Subtype.val e
      convert add_mem b (mul_mem (dk p ((LF.norm_p p K).trans_lt prime_inv_lt_one)) (mu v.2)) using 1
      push_cast; field_simp; ring
  exact dv N y y1 h

theorem exists_mem_adj (U : C.Rec.Unif p K) {Q : ℕ} {t : ℕ → Qp p} (t1 : ∀ n, ‖t n‖ < 1) (z : U.π + t 0 ^ (Q + 1) = 0)
    (s : ∀ n, t n = U.π * t (n + 1) + t (n + 1) ^ (Q + 2)) {y : Qp p} (y1 : ‖y‖ ≤ 1)
    (h : ∀ w : weil K, deg w.1 = 0 → (∀ n, gal w.1 (t n) = t n) → gal w.1 y = y) : ∃ n, y ∈ adj K (t n) := by
  have mk {t} (a : K) (h : ‖a‖ ≤ 1) : a.1 ∈ adj K t := Subring.subset_closure (.inr (.inr ⟨a.2, h⟩))
  have mt {t} : t ∈ adj K t := Subring.subset_closure (.inl rfl)
  have eis (B : Subring (Qp p)) (π : B) (e : π.1 = U.π) (n) : ∀ a : B, a.1 = t n → a ∣ π ∧ (∃ m, π ∣ a ^ m) ∧ ∀ k ≤ n, t k ∈ B := by
    induction n with
    | zero =>
      intro a h
      obtain rfl : π = -a ^ (Q + 1) := Subtype.ext (by simpa [e, h, eq_neg_iff_add_eq_zero] using z)
      exact ⟨by simp, ⟨Q + 1, by simp⟩, by simp [← h]⟩
    | succ n ih =>
      intro a h
      obtain ⟨b, ⟨m, c⟩, d⟩ := ih (π * a + a ^ (Q + 2)) (by rw [s n]; simp [h, e])
      refine ⟨.trans (by simp [dvd_add_right]) b, ⟨(Q + 2) * m, ?_⟩, fun k hk => (Nat.le_succ_iff.1 hk).elim (d k) fun e => by simp [e, ← h]⟩
      rw [pow_mul, ← dvd_sub_right c]
      exact .trans (by simp) (sub_dvd_pow_sub_pow _ _ m)
  replace eis (n) := eis (adj K (t n)) ⟨_, mk _ U.lt.le⟩ rfl n ⟨_, mt⟩ rfl
  have : y ∈ IntermediateField.adjoin ℚ_[p] (Set.range t ∪ (digits p ∪ K)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin _ _)]
    intro g
    have fx (x) (h) : g.1 x = x := g.2 ⟨x, IntermediateField.subset_adjoin _ _ h⟩
    exact h ⟨Inert.weil (g := g.1) fun x h => fx x (.inr (.inl h)), fun x => fx x (.inr (.inr x.2))⟩ rfl fun n => fx _ (.inl ⟨n, rfl⟩)
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra] at this
  suffices ∀ᶠ n in atTop, ∃ N : ℕ, t n ^ N * y ∈ adj K (t n) from
    this.exists.imp fun n ⟨N, h⟩ => mem_adj U (t1 n) ((eis n).1.elim fun a e => ⟨a, a.2, congrArg Subtype.val e⟩) N y1 h
  have k (a : K) (n) : ∃ N : ℕ, t n ^ N * a ∈ adj K (t n) := by
    obtain ⟨m, c, e⟩ := (eis n).2.1
    obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one U.lt).mul_const a).norm.eventually_le_const (u := 1) (by simp)).exists
    refine ⟨m * j, ?_⟩
    convert mul_mem (mk _ hj) (pow_mem c.2 j) using 1
    rw [pow_mul, show t n ^ m = U.π * c from congrArg Subtype.val e]; push_cast; ring
  clear h y1
  induction this using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, rfl⟩ | h | h := h
    · exact (eventually_ge_atTop j).mono fun n h => ⟨0, by simpa using (eis n).2.2 j h⟩
    · exact .of_forall fun n => ⟨0, mul_mem (pow_mem mt _) (Subring.subset_closure (.inr (.inl (Algebra.subset_adjoin h))))⟩
    · exact .of_forall (k ⟨x, h⟩)
  | algebraMap r => exact .of_forall (k (algebraMap _ _ r))
  | add x y _ _ a b =>
    filter_upwards [a, b] with n ⟨i, a⟩ ⟨j, b⟩
    exact ⟨i + j, by convert add_mem (mul_mem a (pow_mem mt j)) (mul_mem b (pow_mem mt i)) using 1; ring⟩
  | mul x y _ _ a b =>
    filter_upwards [a, b] with n ⟨i, a⟩ ⟨j, b⟩
    exact ⟨i + j, by convert mul_mem a b using 1; ring⟩

open Polynomial in
theorem exists_value {y : Qp p} (y1 : ‖y‖ ≤ 1) (h : ∀ w ∈ reciprocityKer K, gal w y = y) : ∃ f ∈ Λ.B1.D.holIn (CompletedUnramifiedIntegers p K), f (gen Λ) = algebraMap _ _ y := by
  obtain ⟨Z, P, z, nz⟩ := Leg.Dwork₂.exists_proj (std Λ) (two Λ) (base_gen Λ)
  obtain ⟨Q, hQ⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow Λ.U.f_pos.ne' hp.out.one_lt)
  obtain ⟨i, hi⟩ : ∃ i, i = algebraMap (Qp p) ℂ_[p] := ⟨_, rfl⟩
  have ni (a) : ‖i a‖ = ‖a‖ := hi ▸ PadicComplex.norm_extends p a
  have sm (x) : Z (Λ.U.π • x) = i Λ.U.π * Z x + Z x ^ (Q + 2) := by
    rw [(P.coord (Leg.Dwork₂.q_ne (base_gen Λ)) z nz).smul, hQ, hi]; rfl
  have alg (x) (a) (e : i a = Z (Λ.U.π • x)) : ∃ b, i b = Z x := by
    refine (IsAlgClosed.splits (Polynomial.C Λ.U.π.1 * X + X ^ (Q + 2) - Polynomial.C a)).mem_range_of_isRoot (fun h => ?_) (by simp [e, sm])
    simpa using congr(Polynomial.coeff $h (Q + 2))
  have st (n : ℕ) : Λ.U.π • Λ.U.π⁻¹ ^ (n + 1) • (gen Λ).1 = Λ.U.π⁻¹ ^ n • (gen Λ).1 := by rw [smul_smul, pow_succ', mul_inv_cancel_left₀ Λ.U.ne]
  have (n : ℕ) : ∃ a, i a = Z (Λ.U.π⁻¹ ^ n • (gen Λ).1) := by
    induction n with
    | zero => exact alg _ 0 (by simp [z])
    | succ n ih => exact ih.elim fun a e => alg _ a (by rw [st, e])
  choose t ht using this
  obtain ⟨n, hn⟩ := exists_mem_adj Λ.U (Q := Q) (t := t) (fun n => by rw [← ni, ht]; exact P.lt _)
    (i.injective (mul_right_cancel₀ nz (by simp only [map_add, map_pow, ht, pow_zero, one_smul, map_zero]; linear_combination z - sm _)))
    (fun n => i.injective (by simp only [map_add, map_mul, map_pow, ht, ← sm, st])) y1 fun w d e => h _ <| mem_reciprocityKer <| by
      have g (a) : σC (gal w.1) (i a) = i (gal w.1 a) := by rw [hi]; exact σC_coe _ _
      have this (x) : σC (gal w.1) (Z x) = Z (move Λ.B1.D w x) := by
        have s := (Disc.isSeries_coeff (Disc.mem_hol P.mem)).sum
        refine ((s x).map _ (Leg.CoverConjugation.continuous_σC _)).unique ((s _).congr_fun fun a => ?_)
        obtain ⟨c, hc⟩ := Leg.Dwork₂.mem_map.1 (Disc.coeff_mem IsRingOfIntegersOfClosed.closed P.mem a).1
        replace hc : i c = Λ.B1.D.coeff Z a := by rw [hi]; exact hc
        simp [← hc, Leg.mon_eq, T_move (n := 0) d, g, show gal w.1 c = c from w.2 c]
      refine Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Λ.U.lt) fun n => ?_)))
      have k := g (t n)
      rw [e, ht, this, move_smul, move_gen, smul_smul, P.eq_iff z nz, ← mul_sub_one, norm_mul, inv_pow, norm_inv, norm_pow,
        inv_mul_lt_one₀ (pow_pos (norm_pos_iff.2 Λ.U.ne) n)] at k
      exact k.le
  rw [← hi]
  refine (Subring.closure_le (t := ((Λ.B1.D.holIn (CompletedUnramifiedIntegers p K)).map (Pi.evalRingHom _ (gen Λ).1)).comap i)).2 ?_ hn
  have c {a} (h : i a ∈ CompletedUnramifiedField p K) (k : ‖a‖ ≤ 1) : ∃ f ∈ Λ.B1.D.holIn (CompletedUnramifiedIntegers p K), f (gen Λ) = i a := ⟨_, Disc.const_mem ⟨h, (ni a).trans_le k⟩, rfl⟩
  have k (a : K) : i a ∈ CompletedUnramifiedField p K := hi ▸ LF.emb_mem_Wf (C.Rec.emb K 1) a
  rintro a (rfl | h | h)
  · exact ⟨_, (Λ.B1.smul_mor _).comp_mem (Disc.holIn_mono (inf_le_inf_right _ Leg.coefficientFieldInCp_le_completedUnramified) P.mem), (ht n).symm⟩
  · refine c ?_ (norm_unr_le ⟨a, h⟩)
    induction h using Algebra.adjoin_induction with
    | mem x h => exact Subring.le_topologicalClosure _ (Subring.subset_closure (.inr (h.imp fun n h => ⟨h.1, by rw [← map_pow, h.2]⟩)))
    | algebraMap r => exact k (algebraMap _ _ r.1)
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  · exact c (k ⟨a, h.1⟩) h.2

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
