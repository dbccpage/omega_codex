import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Dwork
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Curve
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ReciprocityMap
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

namespace Dwork₂
open Ser

theorem Par.lubinTateLog_endomorphism {R : Type} [CommRing R] {i : R →+* ℂ_[p]} (hi : ∀ r, ‖i r‖ ≤ 1) {π a : R} {Q : ℕ} (P : Par (i π) Q) {c} (h : ClassFieldsTheory.LT.Br π Q a c)
    {z : ℂ_[p]} (hz : ‖z‖ < 1) : lg (i π) Q (ClassFieldsTheory.LT.E hi hz c) = i a * lg (i π) Q z := by
  obtain ⟨d, e⟩ := h.dvd2
  have it (n) : (ff (i π) Q)^[n] (ClassFieldsTheory.LT.E hi hz c) = ClassFieldsTheory.LT.E hi (P.iter_lt hz n) c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [h.ev_f hi P.two (P.iter_lt hz n) (P.iter_lt hz (n + 1)) (Function.iterate_succ_apply' (ff (i π) Q) n z).symm,
        Function.iterate_succ_apply', ih, ff]
  have t := (((P.iter_tendsto hz).zero_mul_isBoundedUnder_le (g := fun n => ClassFieldsTheory.LT.E hi (P.iter_lt hz n) d)
    (isBoundedUnder_of ⟨1, fun _ => ClassFieldsTheory.LT.E_le ..⟩)).add_const (i a)).mul (P.tendsto hz)
  rw [zero_add] at t
  refine tendsto_nhds_unique (P.tendsto (ClassFieldsTheory.LT.E_lt hi hz h.dvd)) (t.congr fun n => ?_)
  rw [it, sub_eq_iff_eq_add.1 e]
  simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow, ClassFieldsTheory.LT.E_C, ClassFieldsTheory.LT.E_X]; ring

theorem series_mem {R : Type} [CommRing R] {i : R →+* ℂ_[p]} (hi : ∀ r, ‖i r‖ ≤ 1) {Z} (h : Z ∈ D.int) (l : ∀ x, ‖Z x‖ < 1) (c) :
    (fun x => ClassFieldsTheory.LT.E hi (l x) c) ∈ D.hol := by
  refine mem_holIn_of_tendstoUniformlyOn (g := fun N x => ∑ n ∈ .range N, i (c.coeff n) * Z x ^ n) (fun N => ?_) fun ρ hρ => ?_
  · rw [← Finset.sum_fn]; exact sum_mem fun n _ => mul_mem (Disc.const_mem (Subring.mem_top _)) (pow_mem (Disc.mem_hol h) n)
  obtain ⟨B, l, b⟩ := Disc.exists_bound_lt h (l D.nonempty.some) hρ
  obtain ⟨r, r0, r1, le⟩ := exists_rho l
  exact tendstoUniformlyOn_tsum_nat ((summable_geometric_of_lt_one r0.le r1).mul_left 1) fun n x hx =>
    norm_mul_le_of_le (hi _) (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((b x hx).trans le) n)

theorem exists_dvd {Z} (h : Z ∈ D.int) {π : ℂ_[p]} (l : ‖π‖ < 1) (gap : ∀ a, ‖D.coeff Z a‖ < 1 → ‖D.coeff Z a‖ ≤ ‖π‖) (n : ¬ ∀ x, ‖Z x‖ ≤ ‖π‖) :
    ∃ c, ∃ A ∈ D.int, ∀ x, ‖D.T x 0 c - A x * Z x‖ ≤ ‖π‖ := by
  have m := Disc.mem_hol h
  have mn (S : (Fin 1 → PInvertedNaturals p) → Prop) (a) (ha : S a) : ∃ c, S c ∧ ∀ b, 1 ≤ ‖D.coeff Z b‖ → S b → c 0 ≤ b 0 := by
    have f := eventually_cofinite.1 (((Disc.isSeries_coeff m).conv 2⁻¹ (by norm_num) (by norm_num)).eventually_lt_const
      (u := 2⁻¹ ^ deg a) (by positivity))
    obtain ⟨c, hc, k⟩ := Set.exists_min_image _ (· 0) ((f.insert a).inter_of_left {b | S b}) ⟨a, .inl rfl, ha⟩
    refine ⟨c, hc.2, fun b l s => (le_total (a 0) (b 0)).elim (k a ⟨.inl rfl, ha⟩).trans fun le => k b ⟨.inr (not_lt.2 ?_), s⟩⟩
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by simpa [deg] using le)).trans (le_mul_of_one_le_left (by positivity) l)
  obtain ⟨a, ha⟩ := not_forall.1 (mt (Disc.norm_le_iff m).2 n)
  obtain ⟨c, c1, hc⟩ := mn (1 ≤ ‖D.coeff Z ·‖) a (not_lt.1 (mt (gap a) ha))
  obtain ⟨e, lt, he⟩ := mn (c 0 < · 0) (c + 1) (show (c 0 : ℚ) < c 0 + 1 from lt_add_one _)
  obtain ⟨d, hd⟩ := exponent_exists_add_of_le lt.le
  have u := Disc.coeff_mem IsRingOfIntegersOfClosed.closed h c
  have t : D.coeff Z c • D.mon c ∈ D.int := mul_mem (Disc.const_mem u) (Disc.mon_mem c)
  have k := (Disc.mem_span_iff (R := padicComplexIntegers₄ p) l.le {0} e ⟨_, sub_mem h t⟩).2 fun b hb => by
    have := congrFun (Disc.coeff_add (Disc.mem_hol (sub_mem h t)) (Disc.mem_hol t)) b
    rw [sub_add_cancel, Disc.coeff_smul _ (Disc.mon_mem c), Pi.add_apply, Pi.smul_apply, Disc.coeff_mon, ← sub_eq_iff_eq_add] at this
    rw [← this]
    split_ifs with q
    · simp [q]
    · simpa using gap b (not_le.1 fun g => (hb 0 rfl).not_ge (he b g ((hc b g g).lt_of_ne fun e => q (funext (Fin.forall_fin_one.2 e.symm)))))
  rw [Set.image_singleton, Ideal.mem_span_pair] at k
  obtain ⟨A, B, k⟩ := k
  obtain ⟨x⟩ := D.nonempty
  obtain ⟨w, hw⟩ := ((Disc.isUnit_iff (⟨_, Disc.const_mem u⟩ + B * D.var _ 0 d) x).2 (by
    refine (LF.norm_eq_of_near (x := D.coeff Z c) (y := D.coeff Z c + B.1 x * D.T x 0 d) ?_).trans (le_antisymm u c1)
    rw [sub_add_cancel_left, norm_neg, norm_mul, norm_addChar]
    have : (c 0 : ℚ) < c 0 + d := lt.trans_eq hd
    exact (mul_lt_one_of_nonneg_of_lt_one_right ((Disc.mem_int.1 B.2).2 x) (by positivity)
      (Real.rpow_lt_one (norm_nonneg _) (D.lt x 0) (Rat.cast_pos.2 (by linarith)))).trans_le c1)).exists_left_inv
  refine ⟨c 0, w, w.2, fun x => ?_⟩
  have k : A.1 x * π + B.1 x * D.T x 0 (e 0) = Z x - D.coeff Z c * D.mon c x := congrArg (·.1 x) k
  have hw : w.1 x * (D.coeff Z c + B.1 x * D.T x 0 d) = 1 := congrArg (·.1 x) hw
  rw [hd, AddChar.map_add_eq_mul, Disc.mon, Fin.prod_univ_one] at k
  rw [show D.T x 0 (c 0) - w.1 x * Z x = -(w.1 x * A.1 x) * π by linear_combination w.1 x * k - D.T x 0 (c 0) * hw, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((Disc.mem_int.1 (-(w * A)).2).2 x)

theorem mem_map {z : ℂ_[p]} : z ∈ CoefficientFieldInCp (K.map s.toAlgHom) ↔ ∃ a, emb K s a = z :=
  ⟨by rintro ⟨_, ⟨a, h, rfl⟩, rfl⟩; exact ⟨⟨a, h⟩, rfl⟩, fun ⟨a, h⟩ => ⟨_, ⟨a, a.2, rfl⟩, h⟩⟩

variable (U) in
theorem gap {z : ℂ_[p]} (h : z ∈ CoefficientFieldInCp (K.map s.toAlgHom)) : ‖z‖ < 1 → ‖z‖ ≤ ‖emb K s U.π‖ := by
  obtain ⟨a, rfl⟩ := mem_map.1 h
  simpa only [norm_emb] using U.max a

variable (U s) in
theorem par : Par (emb K s U.π) (p ^ U.f) := ⟨(map_ne_zero _).2 U.ne, (norm_emb _ _).trans_lt U.lt, Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt,
  gap U (natCast_mem _ _) (by rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Ser.norm_p_lt U.f_pos.ne')⟩

theorem q_mem (hL : L.IsStd U) : L.q (emb K s) ∈ L.D.holIn (CoefficientFieldInCp (K.map s.toAlgHom)) := Disc.Approx.mem fun ρ hρ ε hε => by
  obtain ⟨r, r0, r1, hr⟩ := exists_rho hρ
  have hs := eventually_cofinite.1 ((Tower₄.null (norm_pos_iff.2 U.ne) U.lt r0.le r1 (pow_pos (P.Phase.pR0 (p := p)) (U.d (emb K s)))
    (Tower₄.one_lt_Q U)).eventually_le_const hε)
  refine ⟨∑ i ∈ hs.toFinset, fun x => emb K s U.π ^ (-i) * L.D.T x 0 (ppow p (U.d (emb K s) + U.f * i)), Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ (Disc.const_mem (mem_map.2 ⟨_, map_zpow₀ _ _ _⟩)) (Disc.T_mem _ _), fun x hx => ?_⟩
  have h := hL (emb K s) x
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_one, zero_sub] at h
  rw [Finset.sum_apply]
  refine hasSum_norm_le ((Finset.hasSum_iff_compl _).1 h) hε.le fun i => le_trans ?_ (not_not.1 (mt hs.mem_toFinset.2 i.2))
  rw [Tower₄.T_eq, ← Tower₄.term, Tower₄.norm_term]; gcongr; exact (Tower₄.co_le x 0).trans (hx.trans hr)

variable (U) in
theorem exists_ring_of_integers_LR : ∃ (R : Type) (_ : CommRing R) (i : R →+* K) (π : R), (∀ a b, a ∣ b ↔ ‖i b‖ ≤ ‖i a‖) ∧
    (∀ a, ‖a‖ ≤ 1 → ∃ r, i r = a) ∧ i π = U.π ∧ ClassFieldsTheory.LT.LR π (p ^ U.f) := by
  obtain ⟨M⟩ : Nonempty (Model K) := inferInstance
  obtain ⟨π, u, e⟩ := M.exists_pi U
  refine ⟨_, _, M.E.toRingHom.comp (ClassFieldsTheory.LT.inO M.x), π, fun a b => ClassFieldsTheory.LT.dvd_iff.trans (M.norm_le_iff _ _).symm, fun a l => ?_,
    Subtype.ext e, M.q_eq U ▸ ClassFieldsTheory.LT.lr u⟩
  exact (ClassFieldsTheory.LT.exO (((M.norm_le_iff (M.E.symm a) 1).1 (by rwa [M.e_symm, map_one, norm_one])).trans (map_one _).le)).imp fun _ => M.E.eq_symm_apply.1

variable (U s) in
structure IsProj (Z : L.X → ℂ_[p]) : Prop where
  mem : Z ∈ L.D.holIn (CoefficientIntegersInCp (K.map s.toAlgHom))
  zero : Z 0 = 0
  log : ∃ c : K, c ≠ 0 ∧ ∀ x, lg (emb K s U.π) (p ^ U.f) (Z x) = emb K s c * L.q (emb K s) x

namespace IsProj
variable {Z : L.X → ℂ_[p]} {v : L.X} (h : IsProj U s Z)
include h

theorem int : Z ∈ L.D.int := Disc.holIn_mono inf_le_right h.mem
theorem lt : ∀ x, ‖Z x‖ < 1 := lt_one (o := 0) h.int (by simp [h.zero])

theorem eq_of {f} (m : f ∈ L.D.hol) (z : f 0 = 0) (a : K)
    (e : ∀ x, lg (emb K s U.π) (p ^ U.f) (f x) = emb K s a * lg (emb K s U.π) (p ^ U.f) (Z x)) : ∀ x, Z (a • x) = f x :=
  let ⟨_, _, l⟩ := h.log
  (par U s).rigid L.rad_zero (Disc.mem_hol ((L.smul_mor a).int.comp_mem h.int)) m (by simp [h.zero]) z fun x => by
    rw [e, l, l, L.q_smul, mul_left_comm]

theorem smul : ∀ x, Z (U.π • x) = ff (emb K s U.π) (p ^ U.f) (Z x) :=
  h.eq_of (Par.lubinTatePoly_mem_holIn (Subring.mem_top _) (Disc.mem_hol h.mem)) (by rw [h.zero, (par U s).lubinTatePoly_zero]) _ fun x => (par U s).lubinTateLog_ff_eq_mul (h.lt x)

theorem pow_smul (n : ℕ) (x) : Z (U.π ^ n • x) = (ff (emb K s U.π) (p ^ U.f))^[n] (Z x) := by
  rw [← smul_iterate_apply]; exact Function.Semiconj.iterate_right h.smul n x

theorem br {R : Type} [CommRing R] {i : R →+* ℂ_[p]} (hi : ∀ r, ‖i r‖ ≤ 1) {π r : R} {c} (b : ClassFieldsTheory.LT.Br π (p ^ U.f) r c) (e : i π = emb K s U.π)
    {a : K} (ha : i r = emb K s a) : ∀ x, Z (a • x) = ClassFieldsTheory.LT.E hi (h.lt x) c :=
  h.eq_of (series_mem hi h.int h.lt c) (norm_le_zero_iff.1 ((ClassFieldsTheory.LT.E_le' hi _ b.dvd).trans (by simp [h.zero]))) a fun x => by
    rw [← e, ← ha]; exact Par.lubinTateLog_endomorphism hi (e ▸ par U s) b _

theorem tow (a : Z (U.π • v) = 0) (b : Z v ≠ 0) : ClassFieldsTheory.LT.Tow (emb K s U.π) (p ^ U.f) fun n => Z ((U.π / U.π ^ n) • v) :=
  ⟨by simpa, by simpa [U.ne], fun n => (h.smul _).symm.trans (by rw [smul_smul, pow_succ, ← div_div, mul_div_cancel₀ _ U.ne])⟩

theorem eq_iff (z : Z (U.π • v) = 0) (nz : Z v ≠ 0) (a b : K) : Z (a • v) = Z (b • v) ↔ ‖a - b‖ < 1 := by
  obtain ⟨R, _, i, π, d, ex, e, lr⟩ := exists_ring_of_integers_LR U
  have hi (r) : ‖(emb K s).toRingHom.comp i r‖ ≤ 1 := (norm_emb (emb K s) _).trans_le (by simpa only [map_one, norm_one] using (d 1 r).1 (one_dvd r))
  have e' : (emb K s).toRingHom.comp i π = emb K s U.π := congrArg (emb K s) e
  have k (a : K) : ∀ᶠ n : ℕ in atTop, ∃ r c, i r = U.π ^ n * a ∧ ClassFieldsTheory.LT.Br π (p ^ U.f) r c ∧ Z (a • v) = ClassFieldsTheory.LT.E hi (h.lt ((U.π / U.π ^ (n + 1)) • v)) c := by
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one U.lt).mul_const a).norm.eventually_le_const (u := 1) (by simp)] with n l
    obtain ⟨r, hr⟩ := ex _ l
    obtain ⟨c, b⟩ := lr.ex r
    exact ⟨r, c, hr, b, by
      rw [← h.br hi b e' (congrArg (emb K s) hr), smul_smul, mul_right_comm, mul_div, ← pow_succ, div_self (pow_ne_zero _ U.ne), one_mul]⟩
  obtain ⟨n, ⟨r, c, a1, a2, a3⟩, r', c', b1, b2, b3⟩ := ((k a).and (k b)).exists
  have t := h.tow z nz
  rw [← e'] at t
  rw [a3, b3, t.inj hi lr (fun _ => h.lt _) (n + 1) a2 b2, d, map_sub, a1, b1, map_pow, e, ← mul_sub, pow_succ, norm_mul, norm_mul,
    mul_le_mul_iff_right₀ (norm_pos_iff.2 (pow_ne_zero n U.ne))]
  exact ⟨fun l => l.trans_lt U.lt, U.max _⟩

theorem dvd (n : ∃ x, L.q (emb K s) x ≠ 0) : ∃ c, ∃ A ∈ L.D.int, ∀ x, ‖L.D.T x 0 c - A x * Z x‖ ≤ ‖emb K s U.π‖ := by
  have P := par U s
  refine exists_dvd h.int P.lt (fun a => gap U (Disc.coeff_mem IsRingOfIntegersOfClosed.closed h.mem a).1) fun b => ?_
  obtain ⟨x, n⟩ := n
  obtain ⟨c, c0, l⟩ := h.log
  have z : Z x = 0 := norm_le_zero_iff.1 <|
    ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one P.pos.le P.lt).comp (tendsto_add_atTop_nat 1)) fun n => by
      rw [← smul_inv_smul₀ (pow_ne_zero n U.ne) x, h.pow_smul]; exact P.iter_le le_rfl P.lt.le (b _) n
  exact mul_ne_zero ((map_ne_zero (emb K s)).2 c0) n (by rw [← l, z, lubinTateLog_zero])

theorem coord (n : ∃ x, L.q (emb K s) x ≠ 0) (z : Z (U.π • v) = 0) (nz : Z v ≠ 0) : Coord U s v Z := by
  have P := par U s
  refine ⟨h.mem, ?_, h.zero, h.smul, h.eq_iff z nz, ?_⟩
  · obtain ⟨c, A, m, l⟩ := h.dvd n
    refine ⟨fun _ => h.int, _, P.lt, Pole.add ⟨1, fun _ => one_pos⟩ fun _ => c, fun _ _ => (L.D.T · 0 1) * A, P.pos.le,
      fun _ _ => mul_mem (Disc.T_mem _ _) m, Fin.forall_fin_one.2 fun x => ?_⟩
    simpa [Disc.pows, Pole.add, Matrix.mulVec, dotProduct, AddChar.map_add_eq_mul, mul_sub, mul_assoc] using norm_mul_le_of_le (L.D.lt x 0).le (l x)
  obtain ⟨c, c0, l⟩ := h.log
  have c0 := (map_ne_zero (emb K s)).2 c0
  have m := (mem_map (s := s)).2 ⟨U.π, rfl⟩
  have k (a : K) : Z (a • v) = 0 ↔ ‖a‖ < 1 := by simpa only [zero_smul, h.zero, sub_zero] using h.eq_iff z nz a 0
  refine ⟨fun x => (emb K s c * emb K s U.π)⁻¹ * Z x * quo (emb K s U.π) (p ^ U.f) (ff (emb K s U.π) (p ^ U.f) (Z x)),
    Subring.mul_mem _ (Subring.mul_mem _ (Disc.const_mem (mem_map.2 ⟨(c * U.π)⁻¹, by rw [map_inv₀, map_mul]⟩)) (Disc.holIn_mono inf_le_left h.mem))
      (P.quo_mem (o := 0) m (mem_map.2 ⟨_, map_inv₀ _ _⟩) (Par.lubinTatePoly_mem_holIn ⟨m, P.lt.le⟩ h.mem) (P.iter_lt (h.lt 0) 1)), funext fun x => ?_, fun a ha => ?_⟩
  · have e := P.lubinTateLog_ff_eq_mul (h.lt x)
    rw [l, lg, P.lubinTatePoly_eq] at e
    rw [Pi.mul_apply, lubinTateCoordinateRatio, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero c0 P.ne), P.lubinTatePoly_eq]; linear_combination -e
  · refine mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero c0 P.ne)) (mt (k a).1 ha.not_lt)) ?_
    rw [← h.smul, smul_smul, (k _).2 (by rw [norm_mul, ha, mul_one]; exact U.lt), P.quo_zero]; exact one_ne_zero

end IsProj

theorem q_ne {σ : Emb p K} {v} (hv : L.IsBase (fun _ => σ) v) : ∃ x, L.q σ x ≠ 0 := by
  by_contra! H
  have c := ((hv.zeros.proper 2⁻¹ (by norm_num)).image (hv.zeros.cont 0 1)).of_isClosed_subset (IsUltrametricDist.isClosed_ball 0 2⁻¹) fun z hz => by
    obtain ⟨t, rfl⟩ := exists_addChar (d := 1) one_ne_zero z
    rw [mem_ball_zero_iff] at hz
    obtain ⟨x, e⟩ := L.D.surj (fun _ => t) fun _ => by linarith
    obtain ⟨a, rfl⟩ := CoverConjugation.exists_smul hv (H x)
    exact ⟨a, by simpa [Disc.rad, e] using hz.le, by simp [e]⟩
  obtain ⟨z, m, mx⟩ := c.exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  obtain ⟨r, a, b⟩ := exists_between (mem_ball_zero_iff.1 m)
  obtain ⟨w, c, d⟩ := exists_norm_btwn p ((norm_nonneg z).trans_lt a) b
  exact (a.trans c).not_ge (mx (mem_ball_zero_iff.2 d))

theorem exists_proj (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K) {v} (hv : L.IsBase (fun _ => emb K s) v) :
    ∃ Z, IsProj U s Z ∧ Z (U.π • v) = 0 ∧ Z v ≠ 0 := by
  have P := par U s
  have hφ (x : L.X) : ∀ i b, L.D.T (U.π • x) i b = L.D.T x i b ^ p ^ U.f := Fin.forall_fin_one.2 (T_pi_smul hL two hv x)
  obtain ⟨Z, m, z, l⟩ := P.exists_exp hφ (isClosed_coefficientFieldInCp (K.map s.toAlgHom)) (mem_map.2 ⟨_, rfl⟩) (mem_map.2 ⟨_, map_inv₀ _ _⟩) L.rad_zero
    (fun _ => frob_lift hφ rfl inf_le_right (gap U (natCast_mem _ _) Ser.norm_p_lt) fun z h => by
      obtain ⟨R, _, i, π, d, ex, e, lr⟩ := exists_ring_of_integers_LR U
      obtain ⟨a, rfl⟩ := mem_map.1 h.1
      obtain ⟨r, rfl⟩ := ex a ((norm_emb _ _).ge.trans h.2)
      simpa only [← map_pow, ← map_sub, norm_emb, e] using (d _ _).1 (lr.frob r)) (q_mem hL) (Tower₄.q_zero _) (L.q_smul _ _)
  have H (c : K) (c0 : c ≠ 0) : IsProj U s fun x => Z (c • x) := ⟨(smul_mor hL two hv (fun t ht => by
    obtain ⟨a, -, e⟩ := CoverConjugation.exists_digit U (emb K s) (z := algebraMap _ _ t) (by rw [← map_pow, ht])
    exact ⟨a, a.2, (algebraMap (Qp p) ℂ_[p]).injective e⟩) c).comp_mem m, by simpa, c, c0, fun x => by rw [l, L.q_smul]⟩
  have h : IsProj U s Z := by simpa using H 1 one_ne_zero
  by_contra! N
  have N (n : ℕ) (c : K) (c0 : c ≠ 0) (e : Z (U.π ^ n • c • v) = 0) : Z (c • v) = 0 := by
    induction n generalizing c with
    | zero => simpa using e
    | succ n ih => exact N _ (H c c0) (by rw [smul_comm, smul_smul]; exact ih _ (mul_ne_zero U.ne c0) (by simpa only [pow_succ, mul_smul] using e))
  obtain ⟨c, A, -, b⟩ := h.dvd (q_ne hv)
  have k (n : ℕ) (a : K) (a0 : a ≠ 0) : ‖L.D.T (a • v) 0 c‖ ≤ ‖emb K s U.π‖ ^ (p ^ U.f) ^ n := by
    induction n generalizing a with
    | zero =>
      obtain ⟨n, e⟩ := P.torsion (h.lt (a • v)) ((l _).trans (hv.zeros.zero 0 a))
      simpa [N n a a0 ((h.pow_smul _ _).trans e)] using b (a • v)
    | succ n ih =>
      rw [← mul_div_cancel₀ a U.ne, mul_smul, hφ, norm_pow, pow_succ, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (ih _ (div_ne_zero a0 U.ne)) _
  have k := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one P.pos.le P.lt).comp (tendsto_pow_atTop_atTop_of_one_lt P.two)) (k · 1 one_ne_zero)
  rw [one_smul, norm_addChar] at k
  have r : L.D.rad v = 0 := le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).2 (Fin.forall_fin_one.2
    (not_lt.1 fun l => k.not_gt (Real.rpow_pos_of_pos l _)))) (norm_nonneg _)
  obtain ⟨τ, n⟩ := CoverConjugation.exists_q_ne two hv
  exact n ((tendsto_nhds_unique (l := (atTop : Filter ℕ)) tendsto_const_nhds ((tendsto_origin L.rad_zero (Disc.mem_hol (L.q_mem τ))).comp
    (f := fun _ => v) (tendsto_comap_iff.2 (r ▸ tendsto_const_nhds)))).trans (Tower₄.q_zero τ))

end Dwork₂

theorem exists_coord (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K) {v} (hv : L.IsBase (fun _ => emb K s) v) : ∃ Z, Coord U s v Z := 
  (Dwork₂.exists_proj hL two hv).imp fun _ h => h.1.coord (Dwork₂.q_ne hv) h.2.1 h.2.2

end ArtinSoluble.C.Rec.Leg
