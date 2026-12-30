import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open C.Zeta.TateFactors LocalCorrespondence LocalCorrespondence.LF Z Form.FC Matrix
open WeilDeligneTheory.F (CompletionUnits od mem_completionUnits_iff_ord mem_completionUnits_iff_valued psi_good)
variable {x : WeilDeligneTheory.Pt} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {n : ℕ} {V U : WD (lf x.v) n} {t : ℂ} {μ : Fin n → x.Kˣ →* ℂˣ} {θ α : x.Kˣ →* ℂˣ}

variable (a V t μ) in
structure Sum : Prop where
  cont : ∀ i, Continuous (μ i)
  nil : V.N = 0
  diag : ∃ X : GL (Fin n) ℂ, ∀ u, nrm t u • (V.ρ u * X.1) = X.1 * diagonal fun i => (μ i (a (lf x.v) u) : ℂ)

def ep (θ : x.Kˣ →* ℂˣ) : ℂ := WeilDeligneTheory.tate x θ (WeilDeligneTheory.psi x) (dx x)

theorem exists_deg (A : IsArt a) {b : x.Kˣ} (h : b ∈ CompletionUnits x.v) : ∃ u : (lf x.v).W, deg u = 0 ∧ a (lf x.v) u = b := by
  obtain ⟨u, rfl⟩ := (A (lf x.v)).1 b
  exact ⟨u, by rwa [mem_completionUnits_iff_ord, ord_artin_eq_neg_deg A, neg_eq_zero] at h, rfl⟩

theorem exists_entry {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : G →* Mat n) (o : IsOpen {u | r u = 1})
    (d : ∀ w, (r w).IsDiag) (i) : ∃ ρ : G →* Mat 1, IsOpen {u | ρ u = 1} ∧ ∀ u, r u i i = (ρ u).trace := by
  let ρ : G →* Mat 1 := ⟨⟨fun u => diagonal fun _ => r u i i, by simp⟩, fun u v => by
    dsimp only
    rw [diagonal_mul_diagonal, r.map_mul, ← (d u).diagonal_diag, diagonal_mul, diagonal_apply_eq]⟩
  exact ⟨ρ, Subgroup.isOpen_mono (H₁ := r.ker) (H₂ := ρ.ker) (fun u (h : r u = 1) => by simp [ρ, h]) o, by simp [ρ]⟩

theorem exists_character_trace_eq (ρ : x.W →* Mat 1) (h : WeilDeligneTheory.Smooth ρ) : ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ ∀ u, (ρ u).trace = χ (WeilDeligneTheory.weilReciprocityMap x u) := by
  obtain ⟨χ, c, e⟩ := (WeilDeligneTheory.F.ch1 ClassFieldsTheory.classFieldTheory_of_reciprocity x _).1 ⟨ρ, h, rfl⟩
  exact ⟨χ, c, fun u => by simpa only [WeilDeligneTheory.ch, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos u.2] using congrFun e u⟩

theorem exists_char (L : IsLocalLanglandsData a ε r) (ρ : (lf x.v).W →* Mat 1) (o : IsOpen {u | ρ u = 1}) :
    ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ ∀ u, (ρ u).trace = χ (a (lf x.v) u) := by
  obtain ⟨⟨_, c, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩, e, e'⟩ := Fin0.modelExistsAtPoint_holds (lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at e
  obtain rfl := e.symm
  obtain rfl : c = .refl _ := e'
  obtain ⟨mA, -⟩ := MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ ⟨_, _, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩
  obtain ⟨χ, c, e⟩ := exists_character_trace_eq _ ((p6 1 ρ).1 o)
  refine ⟨χ, c, fun u => ?_⟩
  rw [show a _ u = WeilDeligneTheory.weilReciprocityMap x (θ u) from Units.ext (mA u), ← e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, θ.symm_apply_apply]

theorem om_artin_eq_nrm (A : IsArt a) (u : (lf x.v).W) : (WeilDeligneTheory.E.om x t (a (lf x.v) u) : ℂ) = nrm t u := by
  rw [LocalCoefficients.GlobalHeckeLFunctions.om_coe_eq_q_cpow_neg_od_mul, ord_artin_eq_neg_deg A, ← localField_q_eq, Int.cast_neg, neg_neg, nrm]

theorem sum_of_diagonal_characters (A : IsArt a) (nil : V.N = 0) (c : ∀ i, Continuous (μ i)) (e : ∀ u, V.ρ u = diagonal fun i => (μ i (a (lf x.v) u) : ℂ)) :
    Sum a V t fun i => WeilDeligneTheory.E.om x t * μ i := by
  have h := om_artin_eq_nrm (x := x) (t := t) A
  have k := WeilDeligneTheory.E.continuous_normQuasicharacter (x := x) t
  generalize WeilDeligneTheory.E.om x t = θ at *
  refine ⟨fun i => k.mul (c i), nil, 1, fun u => ?_⟩
  rw [Units.val_one, Matrix.one_mul, Matrix.mul_one, e, ← diagonal_smul, ← h]
  rfl

theorem exists_sum (L : IsLocalLanglandsData a ε r) (nil : V.N = 0) (d : ∀ w, (V.ρ w).IsDiag) (t) : ∃ μ, Sum a V t μ := by
  have key (i) : ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ ∀ u, V.ρ u i i = χ (a (lf x.v) u) := by
    obtain ⟨ρ, o, e⟩ := exists_entry V.ρ V.smooth d i
    simpa only [e] using exists_char L ρ o
  choose χ c e using key
  exact ⟨_, sum_of_diagonal_characters L.1 nil c fun u => (d u).diagonal_diag.symm.trans (congrArg diagonal (funext fun i => e i u))⟩

theorem linv_eq_one_of_scalar {u} (d : deg u = 0) {z : ℂ} (ne : z ≠ 1) (e : V.ρ u = z • 1) (Φ s) : V.WeilDeligneLFactorInv Φ s = 1 := by
  have : Subsingleton V.inertiaInvariantsKerMonodromy := subsingleton_of_forall_eq 0 fun y => Subtype.ext (by_contra fun y0 =>
    ne (smul_left_injective ℂ (m := y.1) y0 (by simpa [e, smul_mulVec] using (mem_inertiaInvariants_ker_monodromy₂.1 y.2).1 u d)))
  rw [linv_eq_det_one_sub_frobenius, LinearMap.det_eq_one_of_subsingleton]

namespace Sum
variable (h : Sum a V t μ)
include h

theorem tw (X : GL (Fin n) ℂ) {c : (lf x.v).W → ℂ} (hN : U.N * X.val = X.val * V.N) (hX : ∀ w, U.ρ w * X.val = c w • (X.val * V.ρ w))
    (hθ : Continuous θ) {s} (e : ∀ u, nrm s u * c u = θ (a (lf x.v) u) * nrm t u) : Sum a U s fun i => θ * μ i := by
  obtain ⟨Y, hY⟩ := h.diag
  refine ⟨fun i => hθ.mul (h.cont i), by simpa [h.nil] using hN, X * Y, fun u => ?_⟩
  rw [Units.val_mul, ← mul_assoc, hX, smul_mul_assoc, smul_smul, e, mul_smul, mul_assoc, ← mul_smul_comm, hY, ← mul_assoc, ← mul_smul_comm,
    ← diagonal_smul]
  rfl

theorem iso (i : V.Iso U) : Sum a U t μ := by
  obtain ⟨X, hN, hX⟩ := i
  simpa using h.tw (c := 1) (θ := 1) (s := t) X hN (fun w => by simpa using hX w) continuous_const (by simp)

theorem scalar {u} (d : deg u = 0) (z : ℂˣ) : V.ρ u = z.1 • 1 ↔ ∀ i, μ i (a (lf x.v) u) = z := by
  obtain ⟨X, e⟩ := h.diag
  have e := e u
  rw [show nrm t u = 1 by simp [nrm, d], one_smul] at e
  rw [← X.mul_left_inj, e, smul_one_mul, ← mul_smul_one z.1 X.1, X.mul_right_inj, smul_one_eq_diagonal, diagonal_eq_diagonal_iff]
  simp only [Units.val_inj]

theorem pow (A : IsArt a) {e : ℕ} (k : ∀ u, deg u = 0 → V.ρ u ^ e = 1) (i) (b) (hb : b ∈ CompletionUnits x.v) : μ i b ^ e = 1 := by
  obtain ⟨u, d, rfl⟩ := exists_deg A hb
  have := pow_mem hb e
  rw [← map_pow, mem_completionUnits_iff_ord, ord_artin_eq_neg_deg A, neg_eq_zero] at this
  simpa only [map_pow] using (h.scalar this 1).1 (by simpa using k u d) i

theorem linv (A : IsArt a) {b z} (hb : b ∈ CompletionUnits x.v) (ne : z ≠ 1) (e : ∀ i, μ i b = z) (d : V.IsDual U) (Φ s) : V.WeilDeligneLFactorInv Φ s = 1 ∧ U.WeilDeligneLFactorInv Φ s = 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_deg A hb
  obtain ⟨B, -, q⟩ := d
  have e := (h.scalar hu z).2 e
  exact ⟨linv_eq_one_of_scalar hu (by simpa) e .., linv_eq_one_of_scalar hu (by simpa) ((eq_inv_smul_iff₀ z.ne_zero).2 (B.mul_right_inj.1 (by simpa [e] using q u))) ..⟩

theorem eps (L : IsLocalLanglandsData a ε r) (n0 : 0 < n) {Φ} (_ : deg Φ = -1) : V.eps ε Φ (WeilDeligneTheory.psi x) t = ∏ i, ep (μ i) := by
  obtain ⟨W, hW⟩ := (Fin1.parameterFacts_holds dic).tws _ _ V t
  obtain ⟨D, hD⟩ := (llc.2.1.1 (lf x.v)).2.1 (WeilDeligneTheory.psi x) (psi_good x).1 (psi_good x).2
  obtain ⟨⟨_, c, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩, e, e'⟩ := Fin0.modelExistsAtPoint_holds (lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at e
  obtain rfl := e.symm
  obtain rfl : c = .refl _ := e'
  obtain ⟨mA, mE, -⟩ := MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r L _ ⟨_, _, tp, ι, p1, p2, θ, p3, p4, p5, p6⟩
  have ne := ((Fin1.parameterFacts_holds dic).eps _ _ ε D n V Φ t mE ‹_›).trans_ne ((Fin1.parameterFacts_holds dic).epsne _ _ _ _ (by rw [hD]; exact psi_good x))
  rw [WD.eps, show V.inertiaInvariantsKerMonodromy = V.inv by simp [WD.inertiaInvariantsKerMonodromy, h.nil]] at ne ⊢
  rw [div_self (div_ne_zero_iff.1 (right_ne_zero_of_mul ne)).1, mul_one]
  have mE := mE D n W
  rw [hD, hW] at mE
  have E := WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41
  have key (s : Finset (Fin n)) (ne : s.Nonempty) : ∃ m, WeilDeligneTheory.IsCh x.k x.P m (∑ i ∈ s, WeilDeligneTheory.chQ x (μ i)) ∧
      WeilDeligneTheory.deligneEpsilon x (WeilDeligneTheory.psi x) (dx x) (∑ i ∈ s, WeilDeligneTheory.chQ x (μ i)) = ∏ i ∈ s, ep (μ i) := by
    have c (i) := ClassFieldsTheory.X.isCh_one_chQ_of_continuous ClassFieldsTheory.classFieldTheory_of_reciprocity (h.cont i)
    have o (i) := E.one x _ (dx x) _ (psi_good x) inferInstance (h.cont i)
    induction ne using Finset.Nonempty.cons_induction with
    | singleton i => rw [Finset.sum_singleton, Finset.prod_singleton]; exact ⟨1, c i, o i⟩
    | cons i s _ _ ih =>
      obtain ⟨m, a, b⟩ := ih
      rw [Finset.sum_cons, Finset.prod_cons, E.add _ _ _ _ _ _ _ (psi_good x) inferInstance (c i) a, b, o]
      exact ⟨1 + m, LocalLanglandsCorrespondence.ga.isWeilChar_add (c i) a, rfl⟩
  obtain ⟨_, -, key⟩ := key .univ ⟨⟨0, n0⟩, by simp⟩
  refine mE.trans (.trans (congrArg (WeilDeligneTheory.deligneEpsilon x (WeilDeligneTheory.psi x) (dx x)) (funext fun u => ?_)) key)
  change WeilDeligneTheory.subgroupExtendByZero₃ (fun u => V.tr (θ.symm u) * nrm t (θ.symm u)) u = _
  by_cases m : u ∈ x.W <;> simp only [Finset.sum_apply, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, m, dite_true, dite_false, Finset.sum_const_zero]
  obtain ⟨u, e⟩ := θ.surjective ⟨u, m⟩
  obtain ⟨X, k⟩ := h.diag
  rw [← e, θ.symm_apply_apply, ← show a (lf x.v) u = WeilDeligneTheory.weilReciprocityMap x (θ u) from Units.ext (mA u), ← trace_diagonal, ← trace_units_conj X, ← k,
    smul_mul_assoc, X.mul_inv_cancel_right, trace_smul, mul_comm]
  rfl

end Sum

theorem ep_mul_of_unramified (h : ∀ u ∈ CompletionUnits x.v, α u = 1) {γ} (e : od γ = WeilDeligneTheory.cond x θ + dif x) : ep (α * θ) = α γ * ep θ := by
  obtain ⟨s, hs⟩ := ClassFieldsTheory.D.exists_normCharacter_eq_zpow x (α (SymplecticTransfer.unif x.v))
  obtain rfl : α = WeilDeligneTheory.E.om x s := MonoidHom.ext fun u => (ClassFieldsTheory.H.unr_eq h (LocalCoefficients.Loc.od_uniformizer x) u).trans (hs u).symm
  rw [mul_comm]
  exact ClassFieldsTheory.D.ep_mul_om_eq_om_mul_ep e s

open WithZero ClassFieldsTheory.H NumberField

theorem val_coe (b : x.k) : Valued.v (algebraMap x.k x.K b) = x.v.valuation x.k b := x.v.valuedAdicCompletion_eq_valuation' b

theorem val_nat (M : ℕ) : Valued.v (M : x.K) ≤ 1 := natCast_mem (Valued.v : Valuation x.K _).integer M

theorem cond_le_of_pow (hα : Continuous α) {M c : ℕ} (h : ∀ u ∈ CompletionUnits x.v, α u ^ M = 1) (lt : exp (-c : ℤ) < Valued.v (M : x.K) ^ 2) : WeilDeligneTheory.cond x α ≤ c := by
  by_contra! k
  refine not_tr (χ := α) (by omega) fun u u1 u2 => ?_
  have M0 : (M : x.K) ≠ 0 := fun z => by simp [z] at lt
  obtain ⟨z, e⟩ := M0.isUnit.dvd (a := u.1 - 1)
  obtain rfl | z0 := eq_or_ne z 0
  · rw [mul_zero, sub_eq_zero, Units.val_eq_one] at e; rw [e, map_one]
  rw [e, map_mul] at u2
  have lt : Valued.v z < Valued.v (M : x.K) := lt_of_mul_lt_mul_left' ((u2.trans (exp_le_exp.2 (by omega))).trans_lt (lt.trans_eq (sq _)))
  have z1 := lt.trans_le (val_nat M)
  have y1 := Valuation.map_one_add_of_lt _ z1
  obtain ⟨y, hy⟩ : IsUnit (1 + z) := Ne.isUnit fun h => by simp [h] at y1
  rw [← h y (mem_completionUnits_iff_valued.2 (hy ▸ y1)), ← map_pow, eq_comm, ← div_eq_one, ← map_div]
  refine tr_cond hα _ (by simp [hy, y1, u1]) ?_
  obtain ⟨w, hw⟩ := Polynomial.powAddExpansion (1 : (Valued.v : Valuation x.K _).integer) ⟨z, z1.le⟩ M
  have hw : (1 + z) ^ M = 1 + M * z + w * z ^ 2 := by simpa using congrArg Subtype.val hw
  rw [Units.val_div_eq_div_val, div_sub_one u.ne_zero, map_div₀, u1, div_one, Units.val_pow_eq_pow_val, hy, hw, ← e, add_sub_cancel,
    add_sub_cancel_left, map_mul, map_pow, sq]
  refine mul_le_of_le_one_of_le w.2 ((lt_mul_exp_iff_le exp_ne_zero).1
    ((mul_lt_mul_of_pos_right lt ((Valuation.pos_iff _).2 z0)).trans_le (u2.trans ?_)))
  rw [← exp_add, exp_le_exp]; omega

theorem approx {u r : x.K} (hu : Valued.v u ≤ 1) (r0 : r ≠ 0) (r1 : Valued.v r ≤ 1) : ∃ a : 𝓞 x.k, Valued.v (algebraMap x.k x.K a - u) ≤ Valued.v r := by
  obtain ⟨b, hb⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap x.k x.v).exists_dist_lt u (norm_pos_iff.2 r0)
  rw [dist_comm, dist_eq_norm] at hb
  have hb := Valued.toNormedField.norm_le_iff.1 hb.le
  have := Valuation.map_add_le _ (hb.trans r1) hu
  rw [sub_add_cancel, val_coe] at this
  obtain ⟨a, ha⟩ := x.v.exists_valuation_sub_lt_of_integer this (.mk0 (Valued.v r) (by simpa))
  rw [← val_coe, map_sub] at ha
  exact ⟨a, by rw [← sub_add_sub_cancel _ (algebraMap x.k x.K b)]; exact Valuation.map_add_le _ ha.le hb⟩

theorem pow_sub_le {u : x.K} (hu : Valued.v u = 1) {M : ℕ} (M0 : M ≠ 0) :
    Valued.v (u ^ (M ^ Module.finrank ℚ x.k).factorial - 1) ≤ Valued.v (M : x.K) := by
  choose a ha using fun i : ℕ => approx (u := u ^ i) (by simp [hu])
    (by rwa [← map_natCast (algebraMap x.k x.K), map_ne_zero, Nat.cast_ne_zero]) (val_nat M)
  have card : Nat.card (𝓞 x.k ⧸ Ideal.span {(M : 𝓞 x.k)}) = M ^ Module.finrank ℚ x.k := RingOfIntegers.rank x.k ▸ Ideal.absNorm_span_natCast M
  have := Nat.finite_of_card_ne_zero (card.trans_ne (by positivity))
  generalize M ^ Module.finrank ℚ x.k = N at *
  obtain ⟨i, j, lt, e⟩ : ∃ i j : Fin (N + 1), i < j ∧ Ideal.Quotient.mk (.span {(M : 𝓞 x.k)}) (a i) = Ideal.Quotient.mk _ (a j) := by
    by_contra! h
    simpa [card] using Nat.card_le_card_of_injective _ (.of_lt_imp_ne h)
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have : Valued.v (algebraMap x.k x.K (a i - a j : 𝓞 x.k)) ≤ Valued.v (M : x.K) := by
    simp only [e, RingOfIntegers.val, map_mul, map_natCast]
    exact mul_le_of_le_one_right' ((val_coe _).trans_le (x.v.valuation_le_one b))
  have := Valuation.map_sub_le _ (Valuation.map_sub_le _ (ha i) (ha j)) this
  rw [show algebraMap x.k x.K (a i) - u ^ i.1 - (algebraMap x.k x.K (a j) - u ^ j.1) - algebraMap x.k x.K (a i - a j : 𝓞 x.k) =
      u ^ i.1 * (u ^ (j.1 - i) - 1) by rw [mul_sub, pow_mul_pow_sub _ lt.le]; simp only [RingOfIntegers.val, map_sub]; ring,
    map_mul, map_pow, hu, one_pow, one_mul] at this
  obtain ⟨k, e⟩ : j.1 - i ∣ N.factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [e, pow_mul, ← geom_sum_mul, map_mul]
  exact mul_le_of_le_one_of_le (Valuation.map_sum_le _ (by simp [hu])) this

theorem cond_stable {p M : ℕ} (p0 : p ≠ 0) (M0 : M ≠ 0) (hp : (p : 𝓞 x.k) ∈ x.v.asIdeal) (hθ : Continuous θ) (hα : Continuous α)
    (h : ∀ u ∈ CompletionUnits x.v, α u ^ M = 1) {u} (hu : u ∈ CompletionUnits x.v) (ne : θ u ^ ((M ^ 2 * p) ^ Module.finrank ℚ x.k).factorial ≠ 1) :
    WeilDeligneTheory.cond x (α * θ) = WeilDeligneTheory.cond x θ := by
  have le := pow_sub_le (x := x) (mem_completionUnits_iff_valued.1 hu) (M := M ^ 2 * p) (by positivity)
  generalize Nat.factorial _ = N at *
  rw [← map_pow] at ne
  rw [← Units.val_pow_eq_pow_val] at le
  have hu := mem_completionUnits_iff_valued.1 (pow_mem hu N)
  generalize u ^ N = u at *
  have n : Valued.v (u.1 - 1) ≠ 0 := by rw [map_ne_zero, sub_ne_zero, Ne, Units.val_eq_one]; rintro rfl; exact ne θ.map_one
  obtain ⟨c, e⟩ := Int.exists_eq_neg_ofNat ((log_le_iff_le_exp n).2 (le.trans (val_nat _)))
  have e : Valued.v (u.1 - 1) = exp (-c : ℤ) := by rw [← e, exp_log n]
  refine cond_mul hθ hα ((cond_le_of_pow hα h (e ▸ le.trans_lt ?_)).trans_lt (not_le.1 fun h => ne ((tr_iff hθ).2 h u hu e.le)))
  rw [← map_natCast (algebraMap x.k x.K), ← map_natCast (algebraMap x.k x.K), val_coe, val_coe, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
  exact mul_lt_of_lt_one_right (pow_pos ((Valuation.pos_iff _).2 (by simpa)) _) (by simpa using (x.v.valuation_lt_one_iff_mem (K := x.k) _).2 hp)

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
