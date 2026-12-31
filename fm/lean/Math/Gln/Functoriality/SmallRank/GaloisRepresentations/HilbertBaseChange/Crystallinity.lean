import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.SplitQuadraticField
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
section
open scoped NumberField Matrix
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A
section nrm
variable {A : Type} [NormedField A] [IsUltrametricDist A]

lemma tr_pow {R : Type} [CommRing R] [Nontrivial R] (M : Matrix (Fin 2) (Fin 2) R) {x y : R} (h1 : x + y = M.trace) (h2 : x * y = M.det) :
    ∀ n : ℕ, (M ^ n).trace = x ^ n + y ^ n ∧ (M ^ (n + 1)).trace = x ^ (n + 1) + y ^ (n + 1) := by
  have ch : M ^ 2 = M.trace • M - M.det • 1 := by
    have := Matrix.aeval_self_charpoly M
    rw [Matrix.charpoly_fin_two] at this
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [sub_eq_zero.1 (by simpa [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_assoc, add_comm] using this : M ^ 2 - (M.trace • M - M.det • 1) = 0)]
  intro n
  induction n with
  | zero => exact ⟨by simp [Matrix.trace_one]; norm_num, by simp [h1]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have : M ^ (n + 1 + 1) = M ^ n * M ^ 2 := by rw [pow_add M n 2]
    rw [this, ch, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, mul_one,
      ← pow_succ, ih.1, ih.2, ← h1, ← h2, smul_eq_mul, smul_eq_mul]
    ring

lemma norm_le_one_of {v : A} (h : ‖v - 1‖ < 1) : ‖v‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (v - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  exact this.trans (max_le h.le le_rfl)

lemma pow_sub_one_le {v : A} (h : ‖v‖ ≤ 1) (i : ℕ) : ‖v ^ i - 1‖ ≤ ‖v - 1‖ := by
  have e := mul_geom_sum v i
  rw [← e, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rcases (Finset.range i).eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs (fun j => v ^ j)
    exact hj.trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h)

lemma step {v : A} {l : ℕ} {c : ℝ} (hv : ‖v - 1‖ ≤ c) (hl : ‖(l : A)‖ ≤ c) (hc : c < 1) :
    ‖v ^ l - 1‖ ≤ ‖v - 1‖ * c := by
  have h1 := norm_le_one_of (hv.trans_lt hc)
  rw [← mul_geom_sum v l, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : ∑ i ∈ Finset.range l, v ^ i = ∑ i ∈ Finset.range l, (v ^ i - 1) + (l : A) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hl)
  rcases (Finset.range l).eq_empty_or_nonempty with hs | hs
  · simp [hs]; exact (norm_nonneg _).trans hl
  · obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs (fun j => v ^ j - 1)
    exact hj.trans ((pow_sub_one_le h1 j).trans hv)

lemma pow_tendsto {u : A} {l : ℕ} (hl : ‖(l : A)‖ < 1) (hu : ‖u - 1‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ‖u ^ l ^ N - 1‖ < ε := by
  set c := max ‖(l : A)‖ ‖u - 1‖
  have hc : c < 1 := max_lt hl hu
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (le_max_left _ _)
  have key : ∀ N, ‖u ^ l ^ N - 1‖ ≤ c ^ (N + 1) := by
    intro N
    induction N with
    | zero => rw [pow_zero, pow_one, zero_add, pow_one]; exact le_max_right _ _
    | succ N ih =>
      have := step (v := u ^ l ^ N) (ih.trans (pow_le_of_le_one hc0 hc.le (by omega))) (le_max_left _ _) hc
      rw [← pow_mul, ← pow_succ] at this
      exact this.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih hc0)
  have t : Tendsto (fun N => c ^ (N + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).comp (tendsto_add_atTop_nat 1)
  filter_upwards [t.eventually (gt_mem_nhds hε)] with N h using (key N).trans_lt h

lemma eig_tendsto {x y : A} {l : ℕ} (ho : Odd l) (hl : ‖(l : A)‖ < 1) (ht : ‖x + y‖ < 1) (hd : ‖x * y‖ = 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ N in atTop, ‖x ^ l ^ N + y ^ l ^ N‖ < ε := by
  have hne : ‖x‖ = ‖y‖ := by
    by_contra h
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h
    rw [norm_mul] at hd
    rw [e] at ht
    have a := lt_of_le_of_lt (le_max_left _ _) ht
    have b := lt_of_le_of_lt (le_max_right _ _) ht
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hx : ‖x‖ = 1 := by
    rw [norm_mul, ← hne] at hd
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]
  have x0 : x ≠ 0 := by intro h; simp [h] at hx
  have hu : ‖-y / x - 1‖ < 1 := by
    have : -y / x - 1 = -(x + y) / x := by field_simp; ring
    rw [this, norm_div, norm_neg, hx, div_one]; exact ht
  filter_upwards [pow_tendsto hl hu hε] with N h
  have ey : y = -(-y / x) * x := by field_simp
  have : x ^ l ^ N + y ^ l ^ N = -(x ^ l ^ N * ((-y / x) ^ l ^ N - 1)) := by
    conv_lhs => rw [ey, mul_pow, (ho.pow (n := N)).neg_pow]
    ring
  rw [this, norm_neg, norm_mul, norm_pow, hx, one_pow, one_mul]; exact h
end nrm
section gal
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {r : Rep 2 (Ol l)}

lemma norm_l : ‖(l : Ql l)‖ = (l : ℝ)⁻¹ := by
  have : (l : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends, Padic.norm_p]

lemma norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  rw [norm_l]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

lemma unit_norm (u : (Ol l)ˣ) : ‖((u : Ol l) : Ql l)‖ = 1 := by
  refine le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 (u : Ol l).2) ?_
  have h : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have := congrArg norm h
  rw [norm_mul, norm_one] at this
  have b := mem_padicClosureIntegers_iff_norm_le_one₂.1 ((u⁻¹ : (Ol l)ˣ) : Ol l).2
  nlinarith [norm_nonneg ((u : Ol l) : Ql l)]

lemma eps_one : eps l 1 = 1 := by
  have : (1 : G).toRingEquiv = 1 := rfl
  simp [eps, this]

lemma eps_pow (g : G) (n : ℕ) : eps l (g ^ n) = eps l g ^ n := by
  induction n with
  | zero => simp [eps_one]
  | succ n ih => rw [pow_succ, pow_succ, LocalLiftingRing.B.eps_mul, ih]

lemma gen_pow {H : Subgroup G} (h : IsHom H r) {g : G} (hg : g ∈ H) (n : ℕ) :
    (gen r (g ^ n)).val = (gen r g).val ^ n := by
  have h' := UnitarySimilitudeShimura.FromSplitPrimes.hom_gen h
  have e1 : gen r 1 = 1 := by simpa using h' 1 H.one_mem 1 H.one_mem
  induction n with
  | zero => simp [e1]
  | succ n ih => rw [pow_succ, pow_succ, h' _ (pow_mem hg n) _ hg, Units.val_mul, ih]

theorem small (hr : IsRep (Gal k) r) {g : G} (hg : g ∈ Gal k) (he : ‖eps l g + 1‖ < 1)
    (ht : (red r g).val.trace = 0) (ho : Odd l) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ Gal k, ‖(gen r h).val.trace‖ < ε ∧ ‖eps l h + 1‖ < ε := by
  set M := (gen r g).val with hM
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root M.charpoly (by rw [Matrix.charpoly_degree_eq_dim]; simp)
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hx
  have h1 : x + (M.trace - x) = M.trace := by ring
  have h2 : x * (M.trace - x) = M.det := by linear_combination -hx
  have nt : ‖M.trace‖ < 1 := by
    have e : M.trace = (((r g).val.trace : Ol l) : Ql l) := by
      simp [hM, Matrix.trace_fin_two, gen]
    have z : IsLocalRing.residue (Ol l) (r g).val.trace = 0 := by
      rw [← ht]; simp [Matrix.trace_fin_two, red]
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at z
    rw [e, ← PadicAlgCl.valuation_coe]; exact_mod_cast z
  have nd : ‖M.det‖ = 1 := by
    have e : M.det = (((Matrix.GeneralLinearGroup.det (r g) : (Ol l)ˣ) : Ol l) : Ql l) := by
      simp [hM, Matrix.det_fin_two, gen]
    rw [e]; exact unit_norm _
  have a := eig_tendsto ho norm_l_lt (by rwa [h1]) (by rwa [h2]) hε
  have b := pow_tendsto (u := -eps l g) norm_l_lt (by
    rw [show -eps l g - 1 = -(eps l g + 1) by ring, norm_neg]; exact he) hε
  obtain ⟨N, c1, c2⟩ := (a.and b).exists
  refine ⟨g ^ l ^ N, pow_mem hg _, ?_, ?_⟩
  · rw [gen_pow hr.1 hg, ← hM, (tr_pow M h1 h2 _).1]; exact c1
  · rw [eps_pow, show eps l g ^ l ^ N + 1 = -((-eps l g) ^ l ^ N - 1) by
      rw [(ho.pow (n := N)).neg_pow]; ring, norm_neg]
    exact c2

theorem frob_small (hr : IsRep (Gal k) r) {g : G} (hg : g ∈ Gal k) (he : ‖eps l g + 1‖ < 1)
    (ht : (red r g).val.trace = 0) (ho : Odd l) {ε : ℝ} (hε : 0 < ε) (B : Finset ℕ) :
    ∃ (P : Ideal Zb) (_ : P.IsMaximal), Off B P ∧ Dec P ≤ Gal k ∧ ∃ φ, IsFrob k P φ ∧
      ‖(gen r φ⁻¹).val.trace‖ < ε ∧ ‖eps l φ⁻¹ + 1‖ < ε := by
  obtain ⟨h, hh, a, b⟩ := small hr hg he ht ho hε
  have c : ContinuousOn (fun g => (gen r g).val.trace) (Gal k : Set G) :=
    continuous_id.matrix_trace.comp_continuousOn hr.2
  have o := (c.isOpen_inter_preimage (isOpen_Gal k) (isOpen_lt continuous_norm continuous_const
    (g := fun _ => ε))).inter (isOpen_lt ((LocalLiftingRing.B.eps_cont (l := l)).add continuous_const
      (g := fun _ => (1 : Ql l))).norm continuous_const (g := fun _ => ε))
  obtain ⟨_, ⟨⟨-, x1⟩, x2⟩, P, hP, p1, p2, φ, p3, rfl⟩ :=
    mem_closure_iff.1 (UnitarySimilitudeShimura.Cg.dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := k) B hh) _ o ⟨⟨hh, a⟩, b⟩
  exact ⟨P, hP, p1, p2, φ, p3, x1, x2⟩

lemma dvd_of_norm {x : Ol l} {n : ℕ} (h : ‖(x : Ql l)‖ < ‖(l : Ql l)‖ ^ n) : (l : Ol l) ^ n ∣ x := by
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have y : (x : Ql l) / (l : Ql l) ^ n ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div, norm_pow]
    exact (div_lt_one (pow_pos (norm_pos_iff.2 l0) n)).2 h |>.le)
  refine ⟨⟨_, y⟩, Subtype.ext ?_⟩
  change (x : Ql l) = ((l : Ol l) : Ql l) ^ n * ((x : Ql l) / (l : Ql l) ^ n)
  rw [show ((l : Ol l) : Ql l) = (l : Ql l) by simp]
  field_simp

lemma nat_dvd_of_norm {a n : ℕ} (h : ‖(a : Ql l)‖ < ‖(l : Ql l)‖ ^ n) : l ^ n ∣ a := by
  have e : (a : Ql l) = ((a : ℚ_[l]) : Ql l) := by simp
  rw [e, PadicAlgCl.norm_extends, norm_l] at h
  have := (Padic.norm_int_le_pow_iff_dvd (p := l) (a : ℤ) n).1 (by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; exact_mod_cast h.le)
  exact_mod_cast this

lemma q_dvd {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) {n : ℕ}
    (h : ‖eps l φ⁻¹ + 1‖ < ‖(l : Ql l)‖ ^ n) : l ^ n ∣ GaloisComparison.qq k P + 1 := by
  refine nat_dvd_of_norm ?_
  have f := LocalLiftingRing.B.eps_frob (l := l) hP hl hφ
  have m : eps l φ * eps l φ⁻¹ = 1 := by rw [← LocalLiftingRing.B.eps_mul, mul_inv_cancel, eps_one]
  have e : ((GaloisComparison.qq k P + 1 : ℕ) : Ql l) = eps l φ * (eps l φ⁻¹ + 1) := by
    rw [mul_add, m, mul_one, f]; push_cast; ring
  have q1 : ‖eps l φ‖ ≤ 1 := by
    have : (GaloisComparison.qq k P : Ql l) ∈ Ol l := natCast_mem _ _
    rw [f]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 this
  rw [e, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) q1).trans_lt h
end gal
end HilbertGaloisRepresentation.A
end
end
section
open scoped NumberField Classical Matrix
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open QuaternionJacquetLanglands (pw)
open UnitarySimilitudeShimura (GLw KOs SplitE Over CrisBox qw Far)
open UnitarySimilitudeShimura.Cg (splitE_ne nat_over good_of dense_set)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A
variable (d : CMQuaternionData) {l : ℕ} [Fact l.Prime]

lemma out_of (K : AdelicUnitaryGroupFacts d) {U : Subgroup d.Γ} (h : d.IsOpenCompactLevel U) (R : Finset (Pl d.K)) :
    ∃ R', R ⊆ R' ∧ Out d U R' := by
  have hf := Filter.eventually_cofinite.1 (K.good U h)
  refine ⟨R ∪ hf.toFinset, Finset.subset_union_left, fun w hw i hs hi => ?_⟩
  by_contra hn
  exact hw (Finset.mem_union_right _ (hf.mem_toFinset.2 fun h => hn (h i (splitE_ne hs) hi)))

variable {d}
abbrev IwahoriLevelAt₂ (U : Subgroup d.Γ) (s : Pl d.K) : Subgroup d.Γ := U ⊓ (AutomorphicRepresentationsGL.Iw s 2).comap (pw d.C s)

lemma at_new {U : Subgroup d.Γ} {s w : Pl d.K} {i : GLw w 2 →* d.Γ} {T : Subgroup (GLw w 2)} (h : d.At U i T)
    (h1 : s ≠ w) (h2 : s ≠ conjPlace d.K w) : d.At (IwahoriLevelAt₂ U s) i T :=
  ⟨h.1, fun u hu => h.2.1 u hu.1, fun k hk => ⟨h.2.2 k hk, by
    show pw d.C s (i k) ∈ AutomorphicRepresentationsGL.Iw s 2
    rw [(h.1 k).2 s h1 h2]; exact one_mem _⟩⟩

lemma splitPlaceTransport_iwahoriLevelAt {U : Subgroup d.Γ} {s : Pl d.K} {i : GLw s 2 →* d.Γ} (h : d.At U i (KOs s 2)) :
    d.At (IwahoriLevelAt₂ U s) i (AutomorphicRepresentationsGL.Iw s 2) :=
  ⟨h.1, fun u hu => hu.2, fun k hk => ⟨h.2.2 k (by
    rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact (Subgroup.closure_le _).2 (fun _ hg => hg.1) hk), by
    show pw d.C s (i k) ∈ AutomorphicRepresentationsGL.Iw s 2
    rw [(h.1 k).1]; exact hk⟩⟩

lemma far_ne {s w : Pl d.K} (h : Far {s} w) : s ≠ w ∧ s ≠ conjPlace d.K w := by
  obtain ⟨s', hs', h⟩ := h
  obtain rfl := Finset.mem_singleton.1 hs'
  obtain ⟨p, hp, hw⟩ := UnitarySimilitudeShimura.FromSplitPrimes.exists_prime_mem_asIdeal w
  exact ⟨by rintro rfl; exact h p hp hw hw, by rintro rfl; exact h p hp hw ((DefiniteUnitaryGroup.nat_c w p).2 hw)⟩

lemma far_l {s w : Pl d.K} (hs : (l : 𝓞 d.K) ∉ s.asIdeal) (hw : (l : 𝓞 d.K) ∈ w.asIdeal) : Far {s} w :=
  ⟨s, Finset.mem_singleton_self _, fun p hp h h' => by
    obtain rfl := UnitarySimilitudeShimura.FromSplitPrimes.prime_uniq hp Fact.out h hw
    exact hs h'⟩

lemma gen_tr (r : Rep 2 (Ol l)) (g : G) : (gen r g).val.trace = (((r g).val.trace : Ol l) : Ql l) := by
  simp [Matrix.trace_fin_two, gen]

lemma tr_of_poly {M : Matrix (Fin 2) (Fin 2) (Ql l)} {ι : Ql l ≃+* ℂ} {β : Fin 2 → ℂ}
    (h : M.charpoly.map ι.toRingHom = ∏ a, (X - C (β a))) : ι M.trace = β 0 + β 1 := by
  rw [Matrix.charpoly_fin_two, Fin.prod_univ_two] at h
  have := congrArg (fun p => p.coeff 1) h
  simp [coeff_X, coeff_C, mul_sub, sub_mul, coeff_X_pow] at this
  linear_combination -this

theorem crystalline_unitary_of_crystallineLimit : AllAdelicUnitaryGroupFacts → SatakeRatioForcesDetOneInvariance → EigenvalueIntegrality₂ → LRz → GaloisRepSteinbergPlace → CrystallineLimit → UnitaryGaloisRepCrystalline := by
  intro hK hGL hINT hLR hG1 hCL d l _ ι U f α R r hl2 hE hD hr hI hF ⟨g, hg, he, ht⟩ w i v hsw hAt hlv
  have K := hK d
  obtain ⟨R', hRR, hO⟩ := out_of d K hE.oc R
  obtain ⟨a, ha, -⟩ := hINT d l ι U f α R' K hE hO
  obtain ⟨c, hc⟩ := hLR d l ι U f α R' a K hE hD hO ha
  have hta : ∀ (w' : Pl d.K) (v' : Over d.K w') φ, w' ∉ R' → SplitE d.E₀ w' → (l : Zb) ∉ v'.P →
      IsFrob d.K v'.P φ → (r φ⁻¹).val.trace = a (w', 0) := by
    intro w' v' φ h1 h2 h3 h4
    obtain ⟨i', hi', -⟩ := K.inc w' (splitE_ne h2)
    have := (hF w' i' v' (fun h => h1 (hRR h)) h2 (hO w' h1 i' h2 hi') h3 φ h4).1
    rw [gen_tr, ← (ha w' h1 h2).1] at this
    exact Subtype.ext (ι.injective this)
  have hodd : Odd l := (Fact.out : l.Prime).odd_of_ne_two hl2
  have hlw : (l : 𝓞 d.K) ∈ w.asIdeal := (nat_over v l).2 hlv
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine hCL l 2 1 d.K v.P r v.max hlv hr hI fun m => ?_
  obtain ⟨B₁, hB₁⟩ := good_of d.base {w} ⟨w, Finset.mem_singleton_self _⟩ (R' ∪ R'.image (conjPlace d.K)) l
  obtain ⟨P, hP, o, dec, φ, hφ, n1, n2⟩ := frob_small hr hg he ht hodd (pow_pos (norm_pos_iff.2 l0) (m + c)) B₁
  obtain ⟨x1, x2, -, x4⟩ := hB₁ P hP o dec
  set s : Pl d.K := (UnitarySimilitudeShimura.FromSplitPrimes.pk d.K P hP).v with hs
  let vs : Over d.K s := ⟨P, hP, rfl⟩
  have s1 : s ∉ R' := fun h => x1 (Finset.mem_union_left _ h)
  have s2 : conjPlace d.K s ∉ R' := fun h => x1 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, cPl_cPl s⟩))
  obtain ⟨is, his, -⟩ := K.inc s (splitE_ne x2)
  have q : l ^ (m + c) ∣ qw s + 1 := q_dvd hP x4 hφ n2
  have ha0 : (l : Ol l) ^ (m + c) ∣ a (s, 0) := by
    rw [← hta s vs φ s1 x2 x4 hφ]; refine dvd_of_norm ?_; rwa [← gen_tr]
  obtain ⟨J, _, gj, β, ⟨b, hb, hcg⟩, hj⟩ := hc s is m s1 s2 x2 his ha0 q
  have hrj : ∀ j, ∃ ρ, d.IsAttachedAtGoodPlaces ι (IwahoriLevelAt₂ U s) (β j) (Far {s}) ρ ∧ d.IsCrystallineAtGoodPlaces (IwahoriLevelAt₂ U s) (Far {s}) ρ := fun j =>
    hG1 d l ι s is (IwahoriLevelAt₂ U s) (gj j) (β j) x2 (splitPlaceTransport_iwahoriLevelAt (hO s s1 is x2 his)) (hj j).1 (hj j).2.2
      (hGL d _ (gj j) (β j) K (hj j).2.2 (hj j).2.1)
  choose ρ hρ using hrj
  have hsl : (l : 𝓞 d.K) ∉ s.asIdeal := fun h => x4 ((nat_over vs l).1 h)
  obtain ⟨B₂, hB₂⟩ := good_of d.base {s} ⟨s, Finset.mem_singleton_self _⟩ (insert s (insert (conjPlace d.K s) R')) l
  let D : Set G := {g | ∃ (P : Ideal Zb) (_ : P.IsMaximal), Off B₂ P ∧ Dec P ≤ Gal d.K ∧
    ∃ φ, IsFrob d.K P φ ∧ g = φ⁻¹}
  have key : ∀ g : D, ∃ e : {p : Pl d.K × Fin 2 // p.1 ∉ insert s (insert (conjPlace d.K s) R') ∧ SplitE d.E₀ p.1},
      (r g).val.trace = a e.1 ∧ ∀ j, (ρ j g).val.trace = b j e.1 := by
    rintro ⟨_, P', hP', o', dec', φ', hφ', rfl⟩
    obtain ⟨y1, y2, y3, y4⟩ := hB₂ P' hP' o' dec'
    set w' : Pl d.K := (UnitarySimilitudeShimura.FromSplitPrimes.pk d.K P' hP').v
    let v' : Over d.K w' := ⟨P', hP', rfl⟩
    have y1' : w' ∉ R' := fun h => y1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    refine ⟨⟨(w', 0), y1, y2⟩, hta w' v' φ' y1' y2 y4 hφ', fun j => ?_⟩
    obtain ⟨i', hi', -⟩ := K.inc w' (splitE_ne y2)
    have fr := ((hρ j).1.2.2 w' i' v' y2 (at_new (hO w' y1' i' y2 hi') (far_ne y3).1 (far_ne y3).2) y3 y4).2 φ' hφ'
    have := tr_of_poly fr
    rw [gen_tr, ← ((hb j) w' y1 y2).1] at this
    exact Subtype.ext (ι.injective this)
  choose e he using key
  have fs := far_l hsl hlw
  have hsub : D ⊆ (Gal d.K : Set G) := by
    rintro _ ⟨P', -, -, -, φ', hφ', rfl⟩; exact inv_mem hφ'.1
  have hbox : ∀ j, TameTaylorWilesSystems.Box 2 1 d.K v.P (ρ j) := fun j => by
    have := (hρ j).2 w i v hsw (at_new hAt (far_ne fs).1 (far_ne fs).2) fs hlv
    exact ⟨this.1, this.2.imp fun M h => ⟨h.1, fun j' _ a ha => h.2 j' a ha⟩⟩
  refine ⟨J, ‹_›, ρ, D, hsub, dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) B₂, fun j => ⟨(hρ j).1.1, hbox j⟩, fun Q hQ => ?_⟩
  have := hcg (MvPolynomial.rename e Q) fun j => by
    rw [MvPolynomial.eval_rename, show (fun p => b j p.1) ∘ e = fun g : D => (ρ j g).val.trace from
      funext fun g => ((he g).2 j).symm]; exact hQ j
  rwa [MvPolynomial.eval_rename, show (fun p => a p.1) ∘ e = fun g : D => (r g).val.trace from
    funext fun g => ((he g).1).symm] at this
end HilbertGaloisRepresentation.A
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.AuxiliaryQuadraticFields
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura.ImaginaryQuadraticFields₂

theorem cast_mem_prime_of_inertia_neg_sqrt {P : Ideal Zb} {d : ℕ} (h4 : 4 ∣ d + 1) {δ : Qb} (hδ : δ ^ 2 = -(d : Qb)) {g : G} (hg : g ∈ Ine P)
    (e : g δ = -δ) : (d : Zb) ∈ P := by
  obtain ⟨j, hj⟩ := h4
  have e4 : (d : Qb) = 4 * j - 1 := by
    have : ((d + 1 : ℕ) : Qb) = ((4 * j : ℕ) : Qb) := by rw [hj]
    push_cast at this; linear_combination this
  let z : Qb := ((1 / 2 : ℚ) : Qb) + ((1 / 2 : ℚ) : Qb) * δ
  have zi : IsIntegral ℤ z := int_of 1 j (by
    simp only [z]; push_cast; linear_combination (1 / 4 : Qb) * hδ - (1 / 4 : Qb) * e4)
  have hu := mem_Ine.1 hg (mkZ z zi)
  have gz : g z = z - δ := by
    simp only [z]; rw [map_add, map_mul, e, map_ratCast]; push_cast; ring
  have e2 : (g • mkZ z zi - mkZ z zi) * (g • mkZ z zi - mkZ z zi) = -(d : Zb) := RingOfIntegers.ext (by
    have c : ((g • mkZ z zi - mkZ z zi : Zb) : Qb) = -δ := by
      show ((g • mkZ z zi : Zb) : Qb) - z = -δ
      rw [CharactersWithLocalConditions.coe_smul, coe_mk_algebraicInteger, gz]; ring
    rw [coe_mul', c]
    show _ = -((d : Zb) : Qb)
    rw [coe_nat']; linear_combination hδ)
  have := P.mul_mem_left (g • mkZ z zi - mkZ z zi) hu
  rw [e2] at this
  exact neg_mem_iff.1 this

section
variable (F : Fld) (δ δ₁ : Qb)
def ProductAdjoinField : Fld := F ⊔ IntermediateField.adjoin ℚ {δ * δ₁}
def ProductAndFactorAdjoinField : Fld := ProductAdjoinField F δ δ₁ ⊔ IntermediateField.adjoin ℚ {δ}
variable {F δ δ₁}
theorem mem_Fd {g : G} : g ∈ Gal (ProductAdjoinField F δ δ₁) ↔ g ∈ Gal F ∧ g δ * g δ₁ = δ * δ₁ := by
  rw [ProductAdjoinField, mem_Gal_sup, mem_Gal_adjoin, map_mul]
theorem mem_gal_productAndFactorAdjoinField_iff {g : G} : g ∈ Gal (ProductAndFactorAdjoinField F δ δ₁) ↔ g ∈ Gal (ProductAdjoinField F δ δ₁) ∧ g δ = δ := by
  rw [ProductAndFactorAdjoinField, mem_Gal_sup, mem_Gal_adjoin]
variable {d d₁ : ℕ} (hd : δ ^ 2 = -(d : Qb)) (d0 : 0 < d) (hd₁ : δ₁ ^ 2 = -(d₁ : Qb)) (d₁0 : 0 < d₁)
include hd d0 hd₁ d₁0
theorem both {g : G} (hg : g ∈ Gal (ProductAdjoinField F δ δ₁)) (e : g δ ≠ δ) : g δ = -δ ∧ g δ₁ = -δ₁ := by
  have a := (galois_apply_sqrt_neg_eq_or_eq_neg g hd).resolve_left e
  refine ⟨a, (galois_apply_sqrt_neg_eq_or_eq_neg g hd₁).resolve_left fun b => ?_⟩
  have := (mem_Fd.1 hg).2
  rw [a, b] at this
  have h0 : δ * δ₁ = 0 := eq_of_neg (by linear_combination -this)
  rcases mul_eq_zero.1 h0 with h | h
  · exact ne_zero_of_sq d0.ne' hd h
  · exact ne_zero_of_sq d₁0.ne' hd₁ h
omit hd₁ d₁0 in
theorem fix_both {g : G} (hg : g ∈ Gal F) : g ∈ Gal (ProductAndFactorAdjoinField F δ δ₁) ↔ g δ = δ ∧ g δ₁ = δ₁ := by
  rw [mem_gal_productAndFactorAdjoinField_iff, mem_Fd]
  refine ⟨fun ⟨⟨_, h⟩, e⟩ => ⟨e, ?_⟩, fun ⟨a, b⟩ => ⟨⟨hg, by rw [a, b]⟩, a⟩⟩
  rw [e] at h
  exact mul_left_cancel₀ (ne_zero_of_sq d0.ne' hd) h
theorem galOver (hF : F ≤ ProductAndFactorAdjoinField F δ δ₁) : GalOver F (ProductAndFactorAdjoinField F δ δ₁) := by
  refine ⟨hF, fun g hg h hh => ?_⟩
  have hh' := Gal_anti hF hh
  have hi := (fix_both hd d0 hh').1 hh
  refine (fix_both hd d0 (mul_mem (mul_mem hg hh') (inv_mem hg))).2 ⟨?_, ?_⟩
  · have : h (g⁻¹ δ) = g⁻¹ δ := by rcases galois_apply_sqrt_neg_eq_or_eq_neg g⁻¹ hd with e | e <;> rw [e] <;> simp [hi.1]
    simp only [AlgEquiv.mul_apply, this]; exact (AlgEquiv.apply_symm_apply g δ)
  · have : h (g⁻¹ δ₁) = g⁻¹ δ₁ := by rcases galois_apply_sqrt_neg_eq_or_eq_neg g⁻¹ hd₁ with e | e <;> rw [e] <;> simp [hi.2]
    simp only [AlgEquiv.mul_apply, this]; exact (AlgEquiv.apply_symm_apply g δ₁)
theorem unramifiedCM_productAndFactorAdjoinField (h4 : 4 ∣ d + 1) (h4₁ : 4 ∣ d₁ + 1) (dp : d.Prime) (dp₁ : d₁.Prime) (dne : d ≠ d₁)
    [NumberField (ProductAdjoinField F δ δ₁)] [IsTotallyReal (ProductAdjoinField F δ δ₁)] [NumberField (ProductAndFactorAdjoinField F δ δ₁)] [IsCMField (ProductAndFactorAdjoinField F δ δ₁)] :
    AutomorphicTensorProduct.IsUnramifiedCMField (ProductAndFactorAdjoinField F δ δ₁) := by
  rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le]
  intro P hP g ⟨gi, gp⟩
  have gF : g ∈ Gal (ProductAdjoinField F δ δ₁) := Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal (ProductAndFactorAdjoinField F δ δ₁) le_sup_left) gp
  refine mem_gal_productAndFactorAdjoinField_iff.2 ⟨gF, ?_⟩
  by_contra hne
  obtain ⟨a, b⟩ := both hd d0 hd₁ d₁0 gF hne
  exact dne (prime_unique hP.ne_top dp dp₁ (cast_mem_prime_of_inertia_neg_sqrt h4 hd gi a) (cast_mem_prime_of_inertia_neg_sqrt h4₁ hd₁ gi b))
theorem idx2 [NumberField (ProductAdjoinField F δ δ₁)] [IsTotallyReal (ProductAdjoinField F δ δ₁)] [NumberField (ProductAndFactorAdjoinField F δ δ₁)]
    [IsCMField (ProductAndFactorAdjoinField F δ δ₁)] : (Gal (ProductAndFactorAdjoinField F δ δ₁)).relIndex (Gal (ProductAdjoinField F δ δ₁)) = 2 := by
  obtain ⟨s, hs, hs'⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s (ProductAndFactorAdjoinField F δ δ₁)
  have sF : s ∈ Gal (ProductAdjoinField F δ δ₁) := Gal_anti (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal (ProductAndFactorAdjoinField F δ δ₁) le_sup_left) hs
  have hs2 : s δ = -δ := (galois_apply_sqrt_neg_eq_or_eq_neg s hd).resolve_left fun e => hs' (mem_gal_productAndFactorAdjoinField_iff.2 ⟨sF, e⟩)
  have hn : -δ ≠ δ := fun e => ne_zero_of_sq d0.ne' hd (eq_of_neg e.symm)
  have key : ∀ g ∈ Gal (ProductAdjoinField F δ δ₁), g ∈ Gal (ProductAndFactorAdjoinField F δ δ₁) ↔ g δ = δ := fun g hg => by simp [mem_gal_productAndFactorAdjoinField_iff, hg]
  unfold Subgroup.relIndex
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨s, sF⟩, fun b => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, key _ (mul_mem b.2 sF), key _ b.2,
    AlgEquiv.mul_apply, hs2, map_neg]
  rcases galois_apply_sqrt_neg_eq_or_eq_neg (b : G) hd with h | h <;> rw [h] <;> simp [Xor, hn]
end

theorem splitCMFieldFamilyExists_of_exQ (exq : QuaternionJacquetLanglands.ExQ) : SplitCMFieldFamilyExists := by
  intro F _ _ l B hl hB
  have hBp : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB p hp).pos
  have M2 : 2 ≤ 8 * (l * ∏ p ∈ B, p) := by have := Nat.mul_pos hl.pos hBp; omega
  obtain ⟨d, dp, hMd, δ, hδ, -⟩ := exists_dp (⊥ : Fld) _ M2
  have := fd_adjoin δ
  obtain ⟨d₁, dp₁, hMd₁, δ₁, hδ₁, hout⟩ := exists_dp (IntermediateField.adjoin ℚ {δ}) _ M2
  have mem := IntermediateField.mem_adjoin_simple_self ℚ δ
  have dne : d ≠ d₁ := by
    rintro rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hδ₁.trans hδ.symm) with e | e
    · exact hout (e ▸ mem)
    · exact hout (e ▸ neg_mem mem)
  have d0 := dp.pos
  have d₁0 := dp₁.pos
  have h8 : 8 ∣ 8 * (l * ∏ p ∈ B, p) := Dvd.intro _ rfl
  have h4 : 4 ∣ 8 * (l * ∏ p ∈ B, p) := (by norm_num : 4 ∣ 8).trans h8
  have hl' : l ∣ 8 * (l * ∏ p ∈ B, p) := (Dvd.intro _ rfl).mul_left _
  have hp : ∀ p ∈ B, p ∣ 8 * (l * ∏ p ∈ B, p) := fun p h => ((Finset.dvd_prod_of_mem _ h).mul_left _).mul_left _
  have tF : TR (ProductAdjoinField F δ δ₁) := TR.sup ⟨inferInstance, inferInstance⟩ (tr_adj d0 d₁0 hδ hδ₁)
  have hE : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨d, δ, d0, hδ, rfl⟩
  obtain ⟨fK, cK⟩ : FiniteDimensional ℚ (ProductAndFactorAdjoinField F δ δ₁) ∧ IsCMField (ProductAndFactorAdjoinField F δ δ₁) := AutomorphyLiftingStatement.isCMField_sup_of_totallyReal_imaginaryQuadratic tF hE
  have := tF.1
  have := tF.2
  have := nf (ProductAdjoinField F δ δ₁)
  have := nf (ProductAndFactorAdjoinField F δ δ₁)
  have hle : ProductAdjoinField F δ δ₁ ≤ ProductAndFactorAdjoinField F δ δ₁ := le_sup_left
  have two : letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
      Module.finrank (ProductAdjoinField F δ δ₁) (ProductAndFactorAdjoinField F δ δ₁) = 2 := (WeilDeligneTheory.F.index_Gal hle).symm.trans (idx2 hδ d0 hδ₁ d₁0)
  have unr : UnitarySimilitudeShimura.Unr (ProductAndFactorAdjoinField F δ δ₁) := UnitarySimilitudeShimura.unr_of (unramifiedCM_productAndFactorAdjoinField hδ d0 hδ₁ d₁0 (h4.trans hMd) (h4.trans hMd₁) dp dp₁ dne)
  have base : UnitarySimilitudeShimura.Base (ProductAndFactorAdjoinField F δ δ₁) (IntermediateField.adjoin ℚ {δ}) := by
    refine ⟨hE, le_sup_right, ⟨d * d₁, δ * δ₁, ?_, hle (le_sup_right (α := Fld) (IntermediateField.mem_adjoin_simple_self ℚ _)), ?_⟩,
      ⟨d, δ, ?_, mem, hδ⟩⟩
    · rintro ⟨r, hr⟩
      exact not_sq dp dp₁ dne r (by rw [hr]; push_cast; ring)
    · rw [mul_pow, hδ, hδ₁]; push_cast; ring
    · obtain ⟨t, ht⟩ := h8.trans hMd; omega
  let _ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  obtain ⟨Q⟩ := exq (ProductAdjoinField F δ δ₁) (ProductAndFactorAdjoinField F δ δ₁) two unr
  obtain ⟨C⟩ := adConjExists (ProductAndFactorAdjoinField F δ δ₁)
  refine ⟨A.CMQuaternionData.mk (ProductAdjoinField F δ δ₁) (ProductAndFactorAdjoinField F δ δ₁) (IntermediateField.adjoin ℚ {δ}) hle two base unr C Q, le_sup_left, galOver hδ d0 hδ₁ d₁0 (le_sup_left.trans hle), fK, ?_, ?_⟩
  · intro P hP hlP
    have := hP
    exact dec_le hl hlP (h8.trans hMd) (hl'.trans hMd) hδ
  · rintro P hP ⟨p, pB, hpP⟩ g ⟨gD, gF⟩
    have := hP
    exact (fix_both hδ d0 gF).2 ⟨mem_Gal_adjoin.1 (dec_le (hB p pB) hpP (h8.trans hMd) ((hp p pB).trans hMd) hδ gD),
      mem_Gal_adjoin.1 (dec_le (hB p pB) hpP (h8.trans hMd₁) ((hp p pB).trans hMd₁) hδ₁ gD)⟩
end HilbertGaloisRepresentation.AuxiliaryQuadraticFields

namespace HilbertGaloisRepresentation
theorem splitCMFieldFamilyExists_holds (exq : QuaternionJacquetLanglands.ExQ) : SplitCMFieldFamilyExists := AuxiliaryQuadraticFields.splitCMFieldFamilyExists_of_exQ exq
end HilbertGaloisRepresentation
end
end
