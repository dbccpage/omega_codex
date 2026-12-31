import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part42
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part59

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.O (mem_valuationSubring_of_isIntegral₃ eq_sum_kummer_eigencomponents primitiveRoot_pow_appr_eq_one_iff exists_pow_dvd_character_pow_iff_pow_dvd eventually_div_pow_lt exists_small_dominant_linear_term exists_algebraic_norm_sub_lt tlP seriesExpansionOfElement seriesExpansionOfElement_derivation constantCoeff_seriesExpansionOfElement)
open AbsoluteGrothendieck.L0 (Qb)
section
open PowerSeries Finset IntermediateField
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {W : ResidueDisc₂ T.KK}
theorem af_mem_rw_of_mem (s : ∀ a ∈ W.A, a ∈ fx (Qb p) T.af ⊤) (q : Y.Q) {a : T.KK} (h : a ∈ LocalDiscRegularFunctions T W) : T.af q a ∈ LocalDiscRegularFunctions T W := by
  obtain ⟨c, c0, i⟩ := h
  have := i.map_of_comp_eq (RingHom.id _) (T.af q).toRingHom (RingHom.ext fun b => ((section12_lemma19 T ⊤ _).1 (s _ b.2) q trivial).symm)
  exact ⟨c, c0, by simpa [Algebra.smul_def, T.lin.1] using this⟩
theorem exists_root_closed_subalgebra (h : ∀ a, a ∈ LocalDiscRegularFunctions T W ↔ ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V) : ∃ R : Subalgebra (Qb p) T.KK, (∀ a, a ∈ R ↔ a ∈ LocalDiscRegularFunctions T W) ∧ (∀ a n, n ≠ 0 → a ^ n ∈ R → a ∈ R) ∧
    ∀ (d : Derivation (Qb p) T.KK T.KK) z, ∀ r ∈ R, IsLocalDiscPoint T W z → d r = 1 → (∀ a ∈ R, d a ∈ R) → tlP R d z r := by
  let R : Subalgebra (Qb p) T.KK :=
    { carrier := LocalDiscRegularFunctions T W
      mul_mem' := fun o o' => (h _).2 fun V m => mul_mem ((h _).1 o V m) ((h _).1 o' V m)
      add_mem' := fun o o' => (h _).2 fun V m => add_mem ((h _).1 o V m) ((h _).1 o' V m)
      algebraMap_mem' := fun c => (h _).2 fun V m => m.1.2 _ (isAlgebraic_algebraMap c) }
  refine ⟨R, fun _ => Iff.rfl, fun a n o m => (h _).2 fun V s => ?_, fun d z r m pn dx dm => ?_⟩
  · have := (h _).1 m V s
    rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff o, V.valuation_le_one_iff] at this
  have al := tower_isAlgebraic_adjoin_transcendental T (x := r) fun h => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ r (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    simp at dx
  refine ⟨dm, pn.1, pn.2.1, m, dx, al, fun e => ?_⟩
  obtain ⟨⟨y, my⟩, y0, i⟩ := ((isAlgebraic_adjoin_iff_top.1 al).1 e).exists_integral_multiple
  obtain ⟨q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval (Qb p) r ▸ my
  exact ⟨q, fun o => y0 (Subtype.ext (by simp [o])), (h _).2 fun V s => mem_valuationSubring_of_isIntegral₃ V (fun a => (h _).1 (Algebra.adjoin_le (S := R) (Set.singleton_subset_iff.2 m) a.2) V s) i⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {O : Subgroup Y.Q} {ψ : O →* Qb p} {a : T.KK}
theorem mem_fixedField_ker_map_iff : a ∈ fx (Qb p) T.af (ψ.ker.map O.subtype) ↔ ∀ e : O, ψ e = 1 → T.af e a = a := by
  rw [section12_lemma19]
  exact ⟨fun h e o => h _ ⟨e, o, rfl⟩, by rintro h _ ⟨e, o, rfl⟩; exact h e o⟩
theorem action_eq_of_mem_fixedField_ker (m : a ∈ fx (Qb p) T.af (ψ.ker.map O.subtype)) {e e' : O} (h : ψ e = ψ e') : T.af e a = T.af e' a := by
  have := mem_fixedField_ker_map_iff.1 m (e'⁻¹ * e) (by rw [map_mul, h, ← map_mul]; simp)
  conv_rhs => rw [← this]
  rw [← RingAut.mul_apply, ← map_mul]; simp
theorem action_apply_comm_of_commute {σ : RingAut T.KK} (h : ∀ q, Commute σ (T.af q)) (q : Y.Q) (a : T.KK) : T.af q (σ a) = σ (T.af q a) := (DFunLike.congr_fun (h q).eq a).symm
theorem map_mem_fx_of_commute_af {σ : RingAut T.KK} (h : ∀ q, Commute σ (T.af q)) {V : Subgroup Y.Q} (m : a ∈ fx (Qb p) T.af V) : σ a ∈ fx (Qb p) T.af V :=
  (section12_lemma19 T _ _).2 fun q o => by rw [action_apply_comm_of_commute h, (section12_lemma19 T _ _).1 m q o]
theorem sum_action_pow_mem_fixedField (m : a ∈ fx (Qb p) T.af (ψ.ker.map O.subtype)) {d : O} {N : ℕ} (hN : ψ (d ^ N) = 1) (h : ∀ e, ∃ j : ℕ, ψ e = ψ (d ^ j)) : ∑ i ∈ range N, (T.af d ^ i) a ∈ fx (Qb p) T.af O := by
  have e1 : T.af d (∑ i ∈ range N, (T.af d ^ i) a) = ∑ i ∈ range N, (T.af d ^ i) a := by
    have := (sum_range_succ' (fun i => (T.af d ^ i) a) N).symm.trans (sum_range_succ _ N)
    rw [← map_pow T.af _ N, show T.af (d.1 ^ N) a = a from mem_fixedField_ker_map_iff.1 m _ hN, pow_zero] at this
    simpa [pow_succ'] using this
  refine (section12_lemma19 T _ _).2 fun q o => ?_
  obtain ⟨j, hj⟩ := h ⟨q, o⟩
  have e2 : ∀ j : ℕ, (T.af d ^ j) (∑ i ∈ range N, (T.af d ^ i) a) = ∑ i ∈ range N, (T.af d ^ i) a := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', RingAut.mul_apply, ih, e1]
  conv_rhs => rw [← e2 j]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  simpa using action_eq_of_mem_fixedField_ker m (e := ⟨q, o⟩ * d ^ i) (e' := d ^ j * d ^ i) (by rw [map_mul, map_mul, hj])
end
theorem valuation_action_comp_twice_sub_lt_one (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) (sh : ProPGrothendieck.CurveTowers.T.L.LocalSheetsOfOneRadius) (mx : ProPGrothendieck.CurveTowers.T.L.LocalPoleRemovalLemma) (ky : ProPGrothendieck.CurveTowers.T.L.LocalKummerRootsExist) : AW fun p _ _ T v D ζ O => ∀ W s (l : O →* Multiplicative ℤ_[p]) z (d : O), Continuous l → IsLocalSimpleZero T v D ζ W s l z →
    ∀ᶠ M : ℕ in atTop, ∀ (m : ℕ) (ψ : O →* Qb p) C y (B : IntermediateField (Qb p) T.KK), Km T ζ l M y → s ∈ B → (∀ j, (p : ℤ_[p]) ^ M ∣ (l (d ^ j)).toAdd ↔ p ^ (m + 1) ∣ j) → (∀ e, ψ e = 1 ↔ (p : ℤ_[p]) ^ M ∣ (l e).toAdd) → (∀ e, ∃ j : ℕ, ψ e = ψ (d ^ j)) →
    C = fx (Qb p) T.af (ψ.ker.map O.subtype) → ∃ r ∈ B, ∃ w ∈ B⟮y⟯, ∃ U : ValuationSubring T.KK,
    (∀ c : Qb p, (algebraMap _ _ c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ _ c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ T.af d r = r ∧ U.valuation ((T.af d ^ p ^ m) w - w - 1) < 1 ∧
    (∀ a ∈ C, a ∈ U → (T.af d ^ p ^ m) a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) _ '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1) ∧
    ∀ N, ∀ σ ∈ LocalTowerAutomorphisms T v N, ∀ e : O, LocalAutomorphismCondition T v σ → (∀ a ∈ LocalDiscRegularFunctions T W, σ a ∈ LocalDiscRegularFunctions T W) → MovesLocalPointTo T W σ z (z ∘ T.af e) → ∀ a ∈ C, a ∈ U → U.valuation (T.af e (σ (T.af e (σ a))) - a) < 1 := by
  intro p hp Y T v D x ζ O na vc gd dx vq inn hζ W s l z d cl ⟨co, pn, z1, δ, δ0, r0, z2⟩
  obtain ⟨dm, -, cr, pz⟩ := pt p Y T v D x ζ O na vc gd dx vq inn hζ W s co
  obtain ⟨ρ1, r1, hs⟩ := sh p Y T v D x ζ O na vc gd dx vq inn hζ W s co
  obtain ⟨ρ2, r2, A, hm⟩ := mx p Y T v D x ζ O na vc gd dx vq inn hζ W s co
  replace ky := ky p Y T v D x ζ O na vc gd dx vq inn hζ
  obtain ⟨R, hR, rt, mk⟩ := exists_root_closed_subalgebra cr
  obtain ⟨ρ, ρ0, q1, q2, q3⟩ : ∃ ρ > 0, ρ ≤ ρ1 ∧ ρ ≤ ρ2 ∧ ρ ≤ 1 := ⟨min ρ1 (min ρ2 1), by positivity, by simp only [← le_min_iff]; exact le_rfl⟩
  filter_upwards [exists_small_dominant_linear_term Y.odd A ρ0 δ0 (by positivity : 0 < ρ ^ 2 / 2), eventually_div_pow_lt (p := p) (z2 0).1 A] with M et m1
  rintro m ψ _ y B km sB hd hψ hj rfl
  obtain ⟨a, ax, va, h⟩ := hm l M y cl km
  obtain ⟨g, gL, h⟩ := h z pn
  obtain ⟨fR, f0, hω⟩ := h _ rfl
  have a1 := (z2 a).2 ⟨ax.1, ax.2.1, cl, ax.2.2.2.mono fun _ h y o => (h y o).trans m1⟩
  have z0 : z 0 = 0 := by simpa using pn.1 0
  have Ds : D s ≠ 0 := fun e => by simp [e, z0, δ0.not_ge] at a1
  obtain ⟨d0, hd0⟩ : ∃ d0 : Derivation (Qb p) T.KK T.KK, (fun b => D b / D s) = d0 := ⟨(D s)⁻¹ • D, funext fun b => by simp [div_eq_inv_mul]⟩
  have e0 : ∀ b, D b / D s = d0 b := congrFun hd0
  have ety : ∀ b, PowerSeries.mk (ty T D s z b) = seriesExpansionOfElement d0 z b := fun b => by rw [seriesExpansionOfElement, ← hd0]; rfl
  have ety' : ∀ b n, ty T D s z b n = coeff n (seriesExpansionOfElement d0 z b) := fun b n => by rw [← ety, coeff_mk]
  have sR : s ∈ R := (hR _).2 ⟨1, one_ne_zero, by rw [one_smul]; exact isIntegral_algebraMap (x := (⟨s, co.1.sA⟩ : W.A))⟩
  have dm0 : ∀ b ∈ R, d0 b ∈ R := fun b o => (hR _).2 (e0 b ▸ dm b ((hR _).1 o))
  have P0 := mk d0 z s sR pn (by rw [← e0, div_self Ds]) dm0
  have hs' : ∀ b ∈ R, b ∈ fx (Qb p) T.af O.toSubgroup → ∀ n, ‖ty T D s z b n‖ * ρ ^ n ≤ v b := fun b o o' n => le_trans (by gcongr) ((hs z pn).1 b ((hR _).1 o) o' n)
  set ξ := ζ M ^ (l d).toAdd.appr M
  have dy : ∀ j : ℕ, (T.af d ^ j) y = ξ ^ j • y := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', RingAut.mul_apply, ih, Algebra.smul_def, map_mul, T.lin.1, km.2, ← Algebra.smul_def, smul_smul, pow_succ]
  have hξ : IsPrimitiveRoot ξ (p ^ (m + 1)) := by
    have : ∀ j, ξ ^ j = 1 ↔ p ^ (m + 1) ∣ j := fun j => by
      rw [← hd, ← primitiveRoot_pow_appr_eq_one_iff (hζ M).1, smul_left_injective _ km.1 ((dy j).symm.trans (by simpa using km.2 (d ^ j)))]
      simp
    exact ⟨(this _).2 dvd_rfl, fun j => (this j).1⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ξ ^ p ^ m - 1 := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ sub_ne_zero.2 (hξ.pow_ne_one_of_pos_of_lt (pow_pos hp.1.pos _).ne' (Nat.pow_lt_pow_right hp.1.one_lt m.lt_succ_self))
  have t1 : (1 + t) ^ p = 1 := by rw [ht, add_sub_cancel, ← pow_mul, ← pow_succ, hξ.pow_eq_one]
  obtain ⟨c, c0, cε, η1, ηn⟩ := et _ _ t t0 t1 (fun n => le_trans (by gcongr) (hω n)) (fun n => (hs' a ((hR _).2 ax.1) ax.2.1 n).trans va) (by simpa [ty] using z1 a _ ax) (by simpa [ty] using a1)
  have c1 := norm_pos_iff.2 c0
  obtain ⟨b, hb⟩ := exists_algebraic_norm_sub_lt (z s) c1
  have sb := sub_mem sR (R.algebraMap_mem b)
  have rT : c⁻¹ • (s - algebraMap _ _ b) ∈ fx (Qb p) T.af ⊤ := smul_mem _ (sub_mem co.1.2.1.1 (IntermediateField.algebraMap_mem _ b))
  have vr : v (c⁻¹ • (s - algebraMap _ _ b)) ≤ ‖c‖⁻¹ := by
    have s1 : v s ≤ 1 := co.1.le co.1.sA
    have := IsUltrametricDist.norm_add_le_max (z s) (-(z s - b))
    rw [norm_neg, neg_sub, add_sub_cancel, PadicComplex.norm_extends] at this
    rw [Algebra.smul_def, map_mul, vc, norm_inv, sub_eq_add_neg]
    refine mul_le_of_le_one_right (by positivity) ((na _ _).trans (max_le s1 ?_))
    rw [v.map_neg, vc]
    exact this.trans (max_le (((pz z pn).1 s ((hR _).1 sR)).trans s1) (by nlinarith))
  have zr : ‖z (c⁻¹ • (s - algebraMap _ _ b))‖ < 1 := by
    rw [← constantCoeff_seriesExpansionOfElement (d := d0) (z := z), P0.smul sb, P0.sub sR (R.algebraMap_mem b), P0.con]
    simpa [constantCoeff_seriesExpansionOfElement, inv_mul_lt_one₀ c1] using hb
  have P := mk (c • d0) z _ (R.smul_mem sb c⁻¹) pn (by simp [P0.dr, c0]) fun a o => R.smul_mem (dm0 a o) c
  have rB : c⁻¹ • (s - algebraMap _ _ b) ∈ B := smul_mem _ (sub_mem sB (B.algebraMap_mem b))
  generalize c⁻¹ • (s - algebraMap _ _ b) = r at *
  have sc : ∀ a ∈ R, seriesExpansionOfElement (c • d0) z a = rescale (c : ℂ_[p]) (seriesExpansionOfElement d0 z a) := fun a o => by
    ext n
    have : ∀ a, (c • d0)^[n] a = c ^ n • d0^[n] a := fun a => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [Function.iterate_succ_apply', smul_smul, pow_succ, mul_comm]
    have e := congrArg constantCoeff (P0.smul (P0.it o n) (c ^ n))
    rw [map_mul, constantCoeff_seriesExpansionOfElement, constantCoeff_seriesExpansionOfElement, constantCoeff_C, PadicComplex.coe_eq, map_pow] at e
    rw [coeff_rescale, seriesExpansionOfElement, seriesExpansionOfElement, coeff_mk, coeff_mk, this, e, mul_div_assoc, PadicComplex.coe_eq]
  have hB : ∀ a ∈ R, a ∈ fx (Qb p) T.af O.toSubgroup → ∀ n, ‖coeff n (seriesExpansionOfElement (c • d0) z a)‖ ≤ v a * (‖c‖ / ρ) ^ n := fun a o o' n => by
    rw [sc a o, coeff_rescale, ← ety', norm_mul, norm_pow, PadicComplex.norm_extends, div_pow, mul_div_left_comm]
    gcongr
    exact (le_div_iff₀ (by positivity)).2 (hs' a o o' n)
  have pM : p ^ M ≠ 0 := pow_ne_zero _ hp.1.ne_zero
  have YR := rt _ _ pM ((hR _).2 fR)
  have F0 : z (g * y) ≠ 0 := fun e => f0 (by rw [← constantCoeff_seriesExpansionOfElement (d := d0) (z := z), P0.pow YR, map_pow, constantCoeff_seriesExpansionOfElement, e, zero_pow pM])
  have pc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have pt0 : 0 < ‖(p : ℂ_[p]) * t‖ := norm_pos_iff.2 (mul_ne_zero pc ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 t0))
  obtain ⟨β, hβ⟩ := exists_algebraic_norm_sub_lt (z (g * y))⁻¹ (div_pos pt0 (norm_pos_iff.2 F0))
  have zY : ‖z (β • (g * y)) - 1‖ < ‖(p : ℂ_[p]) * t‖ := by
    rw [lt_div_iff₀ (norm_pos_iff.2 F0), ← norm_mul, sub_mul, inv_mul_cancel₀ F0, norm_sub_rev] at hβ
    rwa [← constantCoeff_seriesExpansionOfElement (d := d0) (z := z), P0.smul YR, map_mul, constantCoeff_seriesExpansionOfElement, constantCoeff_C]
  have Y0 : β • (g * y) ≠ 0 := fun e => by
    rw [e, z0, norm_mul, PadicComplex.norm_extends] at zY
    exact absurd zY (by simpa using mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one ℂ_[p] p) (norm_nonneg _) (AbsoluteGenusZero.N.norm_lt_one_of_one_add_pow_prime_eq_one t1).le)
  rw [ety, ety, e0, seriesExpansionOfElement_derivation, P0.pow YR] at η1 ηn
  set ω := derivative (R := ℂ_[p]) (seriesExpansionOfElement d0 z (g * y) ^ p ^ M) * (seriesExpansionOfElement d0 z (g * y) ^ p ^ M)⁻¹ with eω
  have od : C ((p : ℂ_[p]) ^ M)⁻¹ * (ω * seriesExpansionOfElement d0 z (g * y)) = derivative (R := _) (seriesExpansionOfElement d0 z (g * y)) := by
    have i := PowerSeries.mul_inv_cancel (seriesExpansionOfElement d0 z (g * y) ^ p ^ M) (by rw [map_pow, constantCoeff_seriesExpansionOfElement]; exact pow_ne_zero _ F0)
    have j : C ((p : ℂ_[p]) ^ M)⁻¹ * ((p ^ M : ℕ) : ℂ_[p]⟦X⟧) = 1 := by rw [← map_natCast C, ← map_mul, Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero _ pc), map_one]
    rw [eω, derivative_pow]
    nth_rw 1 [← pow_sub_one_mul pM] at i
    linear_combination (derivative (R := _) (seriesExpansionOfElement d0 z (g * y))) * (C ((p : ℂ_[p]) ^ M)⁻¹ * ((p ^ M : ℕ) : ℂ_[p]⟦X⟧) * i + j)
  have rC : ∀ u : ℂ_[p], rescale (c : ℂ_[p]) (C u) = C u := fun u => by ext n; rw [coeff_rescale, coeff_C]; split_ifs with o <;> simp [o]
  have gO := (section12_lemma19 T _ _).1 gL
  have kY : ∀ e : O.toSubgroup, T.af e (β • (g * y)) = algebraMap _ _ (ζ M) ^ (l e).toAdd.appr M * β • (g * y) := fun e => by
    simp only [Algebra.smul_def, map_mul, T.lin.1, gO e e.2, km.2, map_pow]; ring
  have dL : ∀ (j : ℕ), ∀ a ∈ fx (Qb p) T.af O.toSubgroup, (T.af d ^ j) a = a := fun j a o => by rw [← map_pow]; exact (section12_lemma19 T _ _).1 o _ (pow_mem d.2 j)
  have dY : ∀ j : ℕ, (T.af d ^ j) (β • (g * y)) = algebraMap _ _ ξ ^ j * β • (g * y) := fun j => by
    simp only [Algebra.smul_def, map_mul, dL j _ gL, dL j _ (IntermediateField.algebraMap_mem _ β), dy, map_pow]; ring
  have YC : β • (g * y) ∈ fx (Qb p) T.af (ψ.ker.map O.toSubgroup.subtype) := mem_fixedField_ker_map_iff.2 fun e o => by rw [kY, ← map_pow, (primitiveRoot_pow_appr_eq_one_iff (hζ M).1 _).2 ((hψ e).1 o), map_one, one_mul]
  have rL : ∀ V, r ∈ fx (Qb p) T.af V := fun V => (section12_lemma19 T _ _).2 fun q _ => (section12_lemma19 T _ _).1 rT q trivial
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have cρ : ‖c‖ / ρ * (3 / 2) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one ρ0]; nlinarith
  have g0 : g ≠ 0 := fun e => Y0 (by simp [e])
  obtain ⟨g', mg, w, ew, U, u1, u2, u3, u4, u5, u6⟩ := seriesDerivative_mid P Y.odd zr (R.smul_mem YR β) t0 t1 (η := C (c / p ^ M : ℂ_[p]) * rescale (c : ℂ_[p]) ω) (by
      rw [← seriesExpansionOfElement_derivation, Derivation.map_smul, P.smul (P.dm _ YR), P.smul YR, Derivation.smul_apply, P.smul (dm0 _ YR), sc _ (dm0 _ YR), sc _ YR, seriesExpansionOfElement_derivation, ← od, map_mul, map_mul, rC, div_eq_mul_inv, map_mul C]
      ring) zY (by rwa [coeff_C_mul, coeff_rescale]) (fun n o => by rw [coeff_C_mul, coeff_rescale]; exact ηn n o) (rL O.toSubgroup)
    (fun a o o' => ⟨v a, fun n => (mul_le_mul_of_nonneg_right (hB a o o' n) (by positivity)).trans (by
      rw [mul_assoc, ← mul_pow]; exact mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (by positivity) cρ))⟩) (dL (p ^ m)) (by rw [dY, ht]; simp)
    (E := fx (Qb p) T.af (ψ.ker.map O.toSubgroup.subtype)) (fun e o => ⟨_, _, fun j => mul_mem (inv_mem (_root_.natCast_mem _ _)) (sum_action_pow_mem_fixedField (div_mem o (pow_mem YC j)) ((hψ _).2 ((hd _).2 dvd_rfl)) hj),
      eq_sum_kummer_eigencomponents (pow_pos hp.1.pos _) (hξ.map_of_injective (algebraMap _ T.KK).injective) Y0 dY e⟩) gL g0
  have wB : w ∈ B⟮y⟯.restrictScalars (Qb p) := by
    rw [ew, mul_smul_comm, ← mul_assoc, div_mul_cancel₀ _ g0]
    exact smul_mem (B⟮y⟯.restrictScalars (Qb p)) (sub_mem (smul_mem (B⟮y⟯.restrictScalars (Qb p)) (B⟮y⟯.mul_mem (B⟮y⟯.algebraMap_mem ⟨g', adjoin_simple_le_iff.2 rB mg⟩) (mem_adjoin_simple_self B y))) (one_mem _))
  refine ⟨r, rB, w, wB, U, u1, u2, u3, (section12_lemma19 T _ _).1 rT _ trivial, u4, u5, fun N σ zg e ie σR ⟨h, hc, hz⟩ => ?_⟩
  have kζ := (ky M).2 N σ zg
  have it : ∀ n : ℕ, (T.af e * σ)^[n] r ∈ R ∧ (T.af e * σ)^[n] r ∈ fx (Qb p) T.af O.toSubgroup ∧ v ((T.af e * σ)^[n] r) ≤ ‖c‖⁻¹ := fun n => by
    induction n with
    | zero => exact ⟨P.rm, rL _, vr⟩
    | succ n ih =>
      have := map_mem_fx_of_commute_af zg.2.1 ih.2.1
      rw [Function.iterate_succ_apply', RingAut.mul_apply, (section12_lemma19 T _ _).1 this _ e.2, zg.2.2]
      exact ⟨(hR _).2 (σR _ ((hR _).1 ih.1)), this, ih.2.2⟩
  refine u6 (T.af e * σ) h _ (fun a o => (hR _).2 (af_mem_rw_of_mem (fun _ => co.1.mL) _ (σR _ ((hR _).1 o)))) (fun u => by rw [RingAut.mul_apply, hc, T.lin.1]) (fun a o => hz a ((hR _).1 o)) (fun u o => ?_)
    (fun n => (hB _ (it n).1 (it n).2.1 1).trans (mul_le_mul_of_nonneg_right (it n).2.2 (by positivity))) (fun n o => ?_) ?_ ⟨_ / _, (section12_lemma19 T _ _).2 fun q o => ?_, (div_mul_cancel₀ _ Y0).symm⟩
  · have := ie u o
    rwa [hc, ← map_sub, vc] at this
  · refine ((hB _ (it 1).1 (it 1).2.1 n).trans (mul_le_mul (it 1).2.2 (pow_le_pow_of_le_one (by positivity) (by linarith [div_pos c1 ρ0]) o) (by positivity) (by positivity))).trans_lt ?_
    rw [show ‖c‖⁻¹ * (‖c‖ / ρ) ^ 2 = ‖c‖ / ρ ^ 2 by field_simp, div_lt_one (by positivity)]
    linarith [pow_pos ρ0 2]
  · apply (algebraMap _ T.KK).injective
    simp only [← hc, ht, ξ, map_sub, map_pow, map_one, kζ]
  · have z0 : algebraMap _ T.KK (ζ M) ≠ 0 := (map_ne_zero _).2 ((hζ M).1.ne_zero pM)
    simp only [RingAut.mul_apply, map_div₀, action_apply_comm_of_commute zg.2.1, kY, kY ⟨q, o⟩, map_mul, map_pow, T.lin.1, kζ]
    field_simp
end
theorem conj_preserves_regularFunctions_and_moves {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {W W' : ResidueDisc₂ T.KK} {N : Subgroup (RingAut T.KK)} (s : ∀ a ∈ W.A, a ∈ fx (Qb p) T.af ⊤) (s' : ∀ a ∈ W'.A, a ∈ fx (Qb p) T.af ⊤)
    {γ σ : RingAut T.KK} {z z' : T.KK → ℂ_[p]} {κ κ' : Y.Q} (hγ : γ ∈ LocalTowerAutomorphisms T v N) (hσ : σ ∈ LocalTowerAutomorphisms T v N) (ie : LocalAutomorphismCondition T v σ) (i : γ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W') (i' : σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W)
    (m : MovesLocalPointTo T W γ z (z' ∘ T.af κ)) (m' : MovesLocalPointTo T W σ z (z ∘ T.af κ')) : γ * σ * γ⁻¹ ∈ LocalTowerAutomorphisms T v N ∧ LocalAutomorphismCondition T v (γ * σ * γ⁻¹) ∧ (∀ a ∈ LocalDiscRegularFunctions T W', (γ * σ * γ⁻¹) a ∈ LocalDiscRegularFunctions T W') ∧
      MovesLocalPointTo T W' (γ * σ * γ⁻¹) z' (z' ∘ T.af (κ * κ' * κ⁻¹)) := by
  obtain ⟨g, gc, gz⟩ := m
  obtain ⟨h, hc, hz⟩ := m'
  have e : ∀ a, (γ * σ * γ⁻¹) (γ a) = γ (σ a) := fun a => by rw [← RingAut.mul_apply, inv_mul_cancel_right]; rfl
  have σR : ∀ a ∈ LocalDiscRegularFunctions T W, σ a ∈ LocalDiscRegularFunctions T W := fun a o => i' ▸ ⟨a, o, rfl⟩
  refine ⟨⟨⟨mul_mem (mul_mem hγ.1.1 hσ.1.1) (inv_mem hγ.1.1), fun a k o => ?_⟩, fun q => ((hγ.2.1 q).mul_left (hσ.2.1 q)).mul_left (hγ.2.1 q).inv_left, fun a => ?_⟩, fun c o => ?_, fun a o => ?_, g * h * g⁻¹, fun c => ?_, fun a o => ?_⟩
  · nth_rw 1 [← hγ.1.2 a k o]
    rw [e, hσ.1.2 a k o, hγ.1.2 a k o]
  · obtain ⟨a, rfl⟩ := γ.surjective a
    rw [e, hγ.2.2, hγ.2.2, hσ.2.2]
  · obtain ⟨c, rfl⟩ := g.surjective c
    rw [← gc, e, ← map_sub, hγ.2.2]
    exact ie c (by rwa [isom_bar] at o)
  · obtain ⟨a, o', rfl⟩ := i.symm ▸ o
    rw [e]
    exact i ▸ ⟨_, σR a o', rfl⟩
  · obtain ⟨c, rfl⟩ := g.surjective c
    rw [← gc, e, hc, gc]
    simp
  obtain ⟨b, o', hb⟩ := i.symm ▸ af_mem_rw_of_mem s' κ⁻¹ o
  obtain rfl : a = T.af κ (γ b) := by rw [hb, ← RingAut.mul_apply, ← map_mul]; simp
  have h1 := gz _ (af_mem_rw_of_mem s κ' (σR b o'))
  have h2 := gz _ o'
  have h3 := hz _ o'
  simp only [Function.comp] at h1 h2 h3 ⊢
  have ms : ∀ (a b : padicAbsGaloisGroup p) (y : ℂ_[p]), (a * b) • y = a • b • y := fun a b y => mul_smul a b y
  rw [h2, ← ms, inv_mul_cancel_right, ms, ← h3, ← h1, action_apply_comm_of_commute hγ.2.1 κ b, e, ← action_apply_comm_of_commute hσ.2.1, ← action_apply_comm_of_commute hγ.2.1, ← action_apply_comm_of_commute hγ.2.1]
  simp
theorem local_disc_statement_of_kummer_roots (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) (sh : ProPGrothendieck.CurveTowers.T.L.LocalSheetsOfOneRadius) (mx : ProPGrothendieck.CurveTowers.T.L.LocalPoleRemovalLemma) (ky : ProPGrothendieck.CurveTowers.T.L.LocalKummerRootsExist) (_ : ProPGrothendieck.CurveTowers.T.L.LocalDiscEquivariance) : ProPGrothendieck.CurveTowers.T.L.TM := by
  intro p hp Y T v D x ζ O na vc gd dx vq inn hζ N B l BO ⟨cl, W, s, z, H⟩
  have n2 : 1 < Y.nn O.toSubgroup := Y.sf _
  let o : Fin (Y.nn O.toSubgroup) := ⟨0, by omega⟩
  obtain ⟨d, u, hu, hd⟩ := exists_pow_dvd_character_pow_iff_pow_dvd l (by
    obtain ⟨_, _, _, κ, _, h⟩ := ((H o).2 ⟨1, n2⟩).2 (by simp [o])
    exact ⟨_, _, h⟩)
  choose γ hγ κ hκ using fun i => ((H i).2 o).1
  have E : ∀ᶠ M : ℕ in atTop, ∀ i k, i ≠ k → ∃ σ ∈ LocalTowerAutomorphisms T v N, LocalAutomorphismCondition T v σ ∧ ∃ κ : _ → O.toSubgroup, (∀ j, σ '' LocalDiscRegularFunctions T (W j) = LocalDiscRegularFunctions T (W j) ∧ MovesLocalPointTo T (W j) σ (z j) (z j ∘ T.af (κ j))) ∧
      ¬ (p : ℤ_[p]) ^ M ∣ (l (κ i / κ k)).toAdd := eventually_all.2 fun i => eventually_all.2 fun k => eventually_imp_distrib_left.2 fun ne => by
    obtain ⟨σ, h1, h2, κ, h3, h⟩ := ((H i).2 k).2 ne
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (b := (l (κ i / κ k)).toAdd) PadicInt.prime_p.not_isUnit (by simpa [sub_eq_zero] using h)
    exact (eventually_ge_atTop (n + 1)).mono fun M m => ⟨σ, h1, h2, κ, h3, fun q => hn ((pow_dvd_pow _ m).trans q)⟩
  filter_upwards [E, valuation_action_comp_twice_sub_lt_one pt sh mx ky p Y T v D x ζ O na vc gd dx vq inn hζ _ _ l _ d cl (H o).1.2, eventually_gt_atTop u] with M E lc uM y km
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 + u := ⟨M - u - 1, by omega⟩
  have hθ := (hζ (m + 1 + u)).1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O.toSubgroup →* Qb p, ∀ e, ψ e = ζ (m + 1 + u) ^ (l e).toAdd.appr (m + 1 + u) := ⟨⟨⟨fun e => ζ (m + 1 + u) ^ (l e).toAdd.appr (m + 1 + u), by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) hθ.pow_eq_one (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq hθ.pow_eq_one (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩, fun _ => rfl⟩
  have le : ∀ a ∈ IntermediateField.adjoin B {y}, a ∈ fx (Qb p) T.af (ψ.ker.map O.toSubgroup.subtype) := fun a h => mem_fixedField_ker_map_iff.2 fun e o => IntermediateField.adjoin_induction B (s := {y}) (p := fun a _ => T.af e a = a)
    (by rintro _ rfl; rw [km.2, ← hψ, o, one_smul]) (fun b => (section12_lemma19 T _ _).1 (BO b.2) e e.2) (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a]) (fun _ _ _ _ a b => by rw [map_mul, a, b]) h
  have k1 : ∀ e, ψ e = 1 ↔ (p : ℤ_[p]) ^ (m + 1 + u) ∣ (l e).toAdd := fun e => by rw [hψ, primitiveRoot_pow_appr_eq_one_iff hθ]
  have k2 : ∀ j, ψ d ^ j = 1 ↔ p ^ (m + 1) ∣ j := fun j => by rw [← map_pow, k1, hd]
  have pr : IsPrimitiveRoot (ψ d) (p ^ (m + 1)) := ⟨(k2 _).2 dvd_rfl, fun j => (k2 j).1⟩
  have k3 : ∀ e, ψ e ^ p ^ (m + 1) = 1 := fun e => by
    rw [← map_pow, k1, map_pow, toAdd_pow, nsmul_eq_mul, pow_add _ (m + 1), Nat.cast_pow]
    exact mul_dvd_mul_left _ (hu e)
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have k4 : ∀ e, ∃ j : ℕ, ψ e = ψ (d ^ j) := fun e => by
    obtain ⟨j, -, h⟩ := pr.eq_pow_of_pow_eq_one (k3 e)
    exact ⟨j, by rw [map_pow, h]⟩
  obtain ⟨r, mr, w, mw, U, u1, u2, u3, u4, u5, u6, u7⟩ := lc m ψ _ y B km (H o).1.1 (hd _) k1 k4 rfl
  refine ⟨d, m, hψ d ▸ pr, r, ⟨mr, (IntermediateField.adjoin B {y}).algebraMap_mem ⟨r, mr⟩⟩, w, mw, U, u1, u2, u3, u4, u5, fun a h => u6 a (le a h), fun i => ⟨γ i, (hγ i).1.1⟩, fun i k ne => ?_⟩
  obtain ⟨σ, hσ, ie, κ', h1, h2⟩ := E i k ne
  choose a ha using fun j => k4 (κ' j)
  refine ⟨σ * σ, mul_mem hσ.1.1 hσ.1.1, fun j => 2 * a j, fun q => h2 ?_, fun j b mb bU => ?_⟩
  · have := q.cancel_left_of_coprime (((Nat.coprime_primes hp.1 Nat.prime_two).2 Y.odd).pow_left _)
    rw [← k1, div_eq_mul_inv, map_mul, ha, map_pow, pow_eq_pow_of_modEq this pr.pow_eq_one, ← map_pow, ← ha, ← map_mul, mul_inv_cancel, map_one]
  replace mb := le b mb
  obtain ⟨c1, c2, c3, c4⟩ := conj_preserves_regularFunctions_and_moves (fun _ => (H j).1.2.1.1.mL) (fun _ => (H o).1.2.1.1.mL) (hγ j) hσ ie (hκ j).1 (h1 j).1 (hκ j).2 (h1 j).2
  have := u7 N _ c1 (κ j * κ' j * (κ j)⁻¹) c2 c3 c4 b mb bU
  rw [← action_apply_comm_of_commute c1.2.1, ← RingAut.mul_apply (T.af _), ← map_mul, ← Subgroup.coe_mul, action_eq_of_mem_fixedField_ker (map_mem_fx_of_commute_af c1.2.1 (map_mem_fx_of_commute_af c1.2.1 mb)) (e' := d ^ (2 * a j)) (by
    have : ψ (κ j * κ' j * (κ j)⁻¹) = ψ (d ^ a j) := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, ha]
    rw [map_mul, this, ← map_mul, ← pow_add, two_mul])] at this
  convert this using 3
  simp
end ProPGrothendieck.CurveTowers.T.L
