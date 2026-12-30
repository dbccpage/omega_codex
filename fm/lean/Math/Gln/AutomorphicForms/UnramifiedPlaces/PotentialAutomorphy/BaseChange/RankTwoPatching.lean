import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.Descent
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.DegreeOnePlaces
import Gln.AutomorphicForms.UnramifiedPlaces.LowRank.UnramifiedModuliOne

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.Two
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent UnramifiedPlaces.PotentialAutomorphy.CuspidalSystemBaseChange
open GeneralLinearForms.Descent.Part (bt)
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne tn)

variable {k : Type} [Field k] [NumberField k]

omit [NumberField k] in
theorem bd_mul {φ ψ : Pl k → ℂ} : Bd φ → Bd ψ → Bd (φ * ψ) := fun ⟨C, h⟩ ⟨D, h'⟩ => ⟨C * D, fun v => by
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (h v) (h' v) (norm_nonneg _) ((norm_nonneg _).trans (h v))⟩

theorem ev_eq {η : ℕ → Pl k → ℂ} {φ : Pl k → ℂ} (o : Orth η) (bφ : Bd φ) : ∀ᶠ j in atTop, ∀ a b : ℕ, HasDirichletMean₂ (η j * φ) ((a : ℂ) - b) → a = b := by
  obtain ⟨⟨M, hM⟩, h2, -⟩ := Descent.s_lim k
  have L := h2 M hM
  obtain ⟨C, hC⟩ := o.1
  filter_upwards [Metric.tendsto_nhds.1 (s_null k M η φ L o bφ) 1 one_pos] with j hj a b h
  rw [L.mn _ _ (bd_mul ((auxiliary_assembly_step_holds k).bd _ C (hC j)) bφ) h, dist_zero_right] at hj
  have l := (abs_re_le_norm _).trans_lt hj
  rw [sub_re, natCast_re, natCast_re, abs_lt] at l
  have l1 : (b : ℝ) < a + 1 := by linarith [l.1]
  have l2 : (a : ℝ) < b + 1 := by linarith [l.2]
  have l3 : b < a + 1 := by exact_mod_cast l1
  have l4 : a < b + 1 := by exact_mod_cast l2
  omega

theorem rk_pos {α : Sys k} {d : ℕ} (i : Irr α) (r : HasRank₃ d α) : 0 < d := by
  refine Nat.pos_of_ne_zero fun h => ?_
  subst h
  have z : HasMeanInnerProduct (tr α) (tr α) 0 := hasDirichletMean_zero_of_eventually_zero (Filter.Eventually.mono r fun v hv => by
    have e : α v = 0 := Multiset.card_eq_zero.1 hv
    simp [tr, e])
  exact one_ne_zero (Pair.unique i z)

theorem res_one : res k (SatakeSystemBackground.one : Sys ℚ) = SatakeSystemBackground.one := funext fun v => by simp [res, SatakeSystemBackground.one]

theorem weaklyAutomorphic_one : IsWeaklyAutomorphic (SatakeSystemBackground.one : Sys k) := (UnramifiedPlaces.Rank.Cus_empty_ch_of_Chr (allFieldsUnramifiedCharacterRules_holds k).one).wa

theorem res_apply_eq_apply_under {v : Pl k} (p : HasResidueDegreeOne ℚ v) (γ : Sys ℚ) : res k γ v = γ (v.under (𝓞 ℚ)) := by
  have e : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := p
  simp [res, e]

theorem res_tensor (a b : Sys ℚ) : res k (tn a b) = tn (res k a) (res k b) := funext fun v => by
  simp [res, tn, ten, Multiset.map_bind, Multiset.bind_map, mul_pow]

theorem res_det₂ (a : Sys ℚ) : res k (dt a) = dt (res k a) := funext fun v => by
  simp [res, dt, ch, Multiset.prod_map_pow]

theorem res_ae {a b : Sys ℚ} (h : a =ᶠ[cofinite] b) : res k a =ᶠ[cofinite] res k b :=
  ((degs k).up _ h).mono fun v hv => by simp only [res, hv]

theorem mem_ind {α : Sys k} {w : Pl ℚ} {z : ℂ} : z ∈ inductionToRat α w ↔ ∃ x : Pl k, x.under (𝓞 ℚ) = w ∧ z ^ x.asIdeal.inertiaDeg (𝓞 ℚ) ∈ α x := by
  choose T _ hT using (degs k).fib
  have f0 := fun x : Pl k => ((Main.Top.numberFieldPlaces_aux_holds ℚ k).2.2 x).1
  rw [inductionToRat_eq_sum_nthRoots hT, Multiset.mem_sum]
  refine exists_congr fun x => and_congr (hT w x) ?_
  rw [Multiset.mem_bind]
  exact ⟨fun ⟨y, hy, hz⟩ => ((Polynomial.mem_nthRoots (f0 x)).1 hz).symm ▸ hy, fun h => ⟨_, h, (Polynomial.mem_nthRoots (f0 x)).2 rfl⟩⟩

section
variable (I : InductionRestrictionRules k)
include I

theorem ps_one (w : Pl ℚ) (j : ℕ) : ∃ m ≤ Module.finrank ℚ k, FunctorialLifts₂.ps j (inductionToRat (SatakeSystemBackground.one : Sys k) w) = (m : ℕ) ∧ ∀ γ, FunctorialLifts₂.ps j (IR k γ w) = (m : ℕ) * FunctorialLifts₂.ps j (γ w) := by
  obtain ⟨m, hm, -, e⟩ := I.pow w j
  refine ⟨m, hm, ?_, e⟩
  have e1 := e SatakeSystemBackground.one
  rw [IR, res_one] at e1
  rw [e1]
  simp [FunctorialLifts₂.ps, SatakeSystemBackground.one]

theorem tr_one (w : Pl ℚ) : ∃ m ≤ Module.finrank ℚ k, tr (inductionToRat (SatakeSystemBackground.one : Sys k)) w = (m : ℕ) ∧ ∀ γ, tr (inductionToRat (res k γ)) w = (m : ℕ) * tr γ w := by
  obtain ⟨m, hm, e1, e2⟩ := ps_one I w 1
  exact ⟨m, hm, by simpa [FunctorialLifts₂.ps, tr] using e1, fun γ => by simpa [FunctorialLifts₂.ps, tr, IR] using e2 γ⟩

theorem norm_res {γ : Sys ℚ} (t : Tm γ) {a : ℂ} (h : HasMeanInnerProduct (tr (res k γ)) (tr (res k γ)) a) : HasMeanInnerProduct (tr (inductionToRat (SatakeSystemBackground.one : Sys k)) * tr γ) (tr γ) a := by
  choose T _ hT using (degs k).fib
  have b := (auxiliary_assembly_step_holds k).tm _ (tempered_res₂ (K := k) t)
  have m := (hasDirichletMean_degreeOnePlaceSum_iff hT (degs k) (Pair.bounded_mul_conj b b) a).2 h
  rw [degreeOnePlaceSum_projection_formula hT, ← trace_inductionToRat hT] at m
  have e : tr (inductionToRat (SatakeSystemBackground.one : Sys k)) * tr γ = tr (inductionToRat (res k γ)) := funext fun w => by
    obtain ⟨n, -, e1, e2⟩ := tr_one I w
    rw [Pi.mul_apply, e1, e2]
  rw [e]
  exact m

theorem norm_le {γ : Sys ℚ} (t : Tm γ) (i : Irr γ) {a : ℕ} (h : HasMeanInnerProduct (tr (res k γ)) (tr (res k γ)) a) : a ≤ Module.finrank ℚ k := by
  have b := (auxiliary_assembly_step_holds ℚ).tm _ t
  have l : a ≤ Module.finrank ℚ k * 1 := UnramifiedPlaces.Rank.inner_le_mul_inner_of_eventually (bd_mul (bt (I.down _ weaklyAutomorphic_one)) b) b b (norm_res I t h) (by rw [Nat.cast_one]; exact i)
    (.of_forall fun w => by
      obtain ⟨n, hn, e1, -⟩ := tr_one I w
      refine ⟨n, by exact_mod_cast hn, ?_⟩
      rw [Pi.mul_apply, e1, ofReal_natCast, mul_assoc])
  rwa [mul_one] at l
end

theorem stable (ir : Irs) (X : ℕ → Cubic) (o : Orth fun j => tr (inductionToRat (SatakeSystemBackground.one : Sys (X j).E)) - tr (inductionToRat (SatakeSystemBackground.one : Sys k))) {γ : Sys ℚ} (t : Tm γ) {b : ℕ}
    (hb : HasMeanInnerProduct (tr (res k γ)) (tr (res k γ)) b) : ∀ᶠ j in atTop, ∀ a : ℕ, HasMeanInnerProduct (tr (res (X j).E γ)) (tr (res (X j).E γ)) a → a = b := by
  have bγ := (auxiliary_assembly_step_holds ℚ).tm _ t
  filter_upwards [ev_eq o (Pair.bounded_mul_conj bγ bγ)] with j hj a ha
  have s := Pair.sub_l (auxiliary_assembly_step_holds ℚ) (bd_mul (bt ((ir _).down _ weaklyAutomorphic_one)) bγ) (bd_mul (bt ((ir _).down _ weaklyAutomorphic_one)) bγ) bγ (norm_res (ir _) t ha) (norm_res (ir _) t hb)
  refine hj a b ?_
  unfold HasMeanInnerProduct at s
  convert s using 1
  funext w
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

theorem norm_two (ir : Irs) (X : ℕ → Cubic) (o : Orth fun j v => tr (res k (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))) v ^ 2 - 2) {c : Sys ℚ} (t : Tm c) (i : Irr (res k c)) :
    ∀ᶠ j in atTop, ∀ a : ℕ, HasMeanInnerProduct (tr (res k (tn c (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))))) (tr (res k (tn c (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))))) a → a = 2 := by
  have bc := (auxiliary_assembly_step_holds k).tm _ (tempered_res₂ (K := k) t)
  filter_upwards [ev_eq o (Pair.bounded_mul_conj bc bc)] with j hj a ha
  have bs := bt ((ir k).up _ ((ir (X j).K).down _ weaklyAutomorphic_one))
  have e : tr (res k (tn c (inductionToRat (SatakeSystemBackground.one : Sys (X j).K)))) = tr (res k c) * tr (res k (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))) := funext fun v => by
    rw [res_tensor, UnramifiedPlaces.Rank.tr_mul, Pi.mul_apply]
  rw [e] at ha
  have s := (auxiliary_assembly_step_holds k).add _ _ _ _ (Pair.bounded_mul_conj (bd_mul bc bs) (bd_mul bc bs)) (Pair.bd_smul (-2 : ℂ) (Pair.bounded_mul_conj bc bc)) ha ((auxiliary_assembly_step_holds k).mul _ _ (-2) i)
  refine hj a 2 ?_
  convert s using 1
  · funext v
    obtain ⟨n, -, e1, -⟩ := ps_one (ir (X j).K) (v.under (𝓞 ℚ)) (v.asIdeal.inertiaDeg (𝓞 ℚ))
    have e2 : tr (res k (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))) v = n := e1
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e2, map_mul, map_natCast]
    ring
  · push_cast
    ring

theorem exists_three {p : Sys k} (wp : IsWeaklyAutomorphic p) (rp : HasRank₃ 6 p) (np : ∀ a : ℕ, HasMeanInnerProduct (tr p) (tr p) a → a = 2) :
    ∃ (T : Finset (Pl k)) (g : Form k) (d : Sys k), 3 ≤ g.n ∧ Par g T d ∧ ∀ v ∉ T, d v ⊆ p v := by
  obtain ⟨T, r, d, hd, e⟩ := wp.fam
  choose g hg using fun i => (hd i).1
  obtain ⟨a, ha⟩ := (waP k _ _ wp wp).1
  have h1 := UnramifiedPlaces.Rank.count hd e wp ha
  rw [np a ha] at h1
  obtain ⟨i, hi⟩ : ∃ i, 3 ≤ (g i).n := by
    by_contra! h
    obtain ⟨v, -, v1, v2⟩ := ((degs k).inf.and_eventually ((ev_notMem T).and rp)).exists
    have q := congrArg Multiset.card (e v v1)
    rw [v2, Multiset.card_sum] at q
    have q' : ∑ i, (d i v).card ≤ r * 2 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (d i v).card) 2 fun i _ => (hg i v v1).1.trans_le (Nat.le_of_lt_succ (h i))
    omega
  refine ⟨T, g i, d i, hi, hg i, fun v hv z hz => ?_⟩
  rw [e v hv, Multiset.mem_sum]
  exact ⟨i, Finset.mem_univ i, hz⟩

theorem ind_one (X : Cubic) (I : InductionRestrictionRules X.K) : ∀ᶠ u : Pl X.E in cofinite, HasResidueDegreeOne ℚ u → inductionToRat (SatakeSystemBackground.one : Sys X.K) (u.under (𝓞 ℚ)) = 3 • {1} := by
  have := X.gal
  filter_upwards [(degs X.E).up _ ((degs X.K).down _ (unram X.K))] with u hu p
  have e := I.split (u.under (𝓞 ℚ)) (fun y hy => ⟨hu y hy, deg_one X.K X.E u y hy p⟩) SatakeSystemBackground.one
  rw [IR, res_one, X.three] at e
  exact e

theorem rk_three (X : Cubic) (I : InductionRestrictionRules X.K) : HasRank₃ 3 (inductionToRat (SatakeSystemBackground.one : Sys X.K)) := by
  obtain ⟨n, hn⟩ := exists_hasRank_of_tempered ((was ℚ).tm _ (I.down _ weaklyAutomorphic_one))
  obtain ⟨u, p, h1, h2⟩ := ((degs X.E).inf.and_eventually (((degs X.E).up _ hn).and (ind_one X I))).exists
  rw [h2 p] at h1
  obtain rfl : 3 = n := by simpa using h1
  exact hn

theorem exists_member {R : Cls} (P : Pre R) (A : AllAlg R) {α : Sys k} (r : R k α) (i : Irr α) :
    ∃ θ, R ℚ θ ∧ Irr θ ∧ ∀ᶠ w in cofinite, θ w ⊆ inductionToRat α w := by
  obtain ⟨n, θ, hθ, e⟩ := (A ℚ).split _ (P.induce k α r)
  have e' : ∀ᶠ w in cofinite, ∀ z, z ∈ inductionToRat α w ↔ ∃ t, z ∈ θ t w := e.mono fun w hw z => by
    rw [hw, Finset.sum_apply, Multiset.mem_sum]
    simp
  obtain ⟨d, hd⟩ := exists_hasRank_of_tempered ((A k).tm α r)
  obtain ⟨x, p, h1, h2⟩ := ((degs k).inf.and_eventually (Filter.Eventually.and hd ((degs k).up _ e'))).exists
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 (h1 ▸ rk_pos i hd : 0 < (α x).card)
  have p1 : x.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := p
  obtain ⟨t, -⟩ := (h2 y).1 (mem_ind.2 ⟨x, rfl, by rwa [p1, pow_one]⟩)
  exact ⟨θ t, (hθ t).1, (hθ t).2, e'.mono fun w hw z hz => (hw z).2 ⟨t, hz⟩⟩

theorem exists_inside {R : Cls} (K : ParameterClassHypotheses R) (X : Cubic) {S : Finset (Pl ℚ)} {c : Sys ℚ} (hc : IsUnimodularCuspidalOff S c) (rc : HasRank₃ 2 c)
    (np : ∀ a : ℕ, HasMeanInnerProduct (tr (res GaussianRationalField (tn c (inductionToRat (SatakeSystemBackground.one : Sys X.K))))) (tr (res GaussianRationalField (tn c (inductionToRat (SatakeSystemBackground.one : Sys X.K))))) a → a = 2) :
    ∃ θ, R ℚ θ ∧ Irr θ ∧ Inside (res X.E θ) (res X.E c) := by
  have := X.gal
  have ir := K.ex.1
  have wp := (ir GaussianRationalField).up _ (UnramifiedPlaces.Rank.weaklyAutomorphic_tensor_of_cuspidal (UnramifiedPlaces.Rank.unitModuli_of_unramified (K.unr ℚ)) (K.prods ℚ) hc ((ir X.K).down _ weaklyAutomorphic_one))
  have r6 : HasRank₃ 6 (tn c (inductionToRat (SatakeSystemBackground.one : Sys X.K))) := (Filter.Eventually.and rc (rk_three X (ir _))).mono fun w hw => by
    rw [tn, UnramifiedPlaces.Rank.card_tensor₄, hw.1, hw.2]
  obtain ⟨T, g, d, g3, hg, sub⟩ := exists_three wp (rk_res r6) np
  obtain ⟨α, rα, iα, ins⟩ := K.es T g d g3 hg
  obtain ⟨θ, rθ, iθ, le⟩ := exists_member K.pre K.alg rα iα
  refine ⟨θ, rθ, iθ, ?_⟩
  filter_upwards [(degs X.E).up _ le, (degs X.E).up _ ((degs GaussianRationalField).down _ (Filter.Eventually.and ins (ev_notMem T))), ind_one X (ir _)] with u h1 h2 h3 p z hz
  rw [res_apply_eq_apply_under p] at hz ⊢
  obtain ⟨x, hx, hz⟩ := mem_ind.1 (h1 hz)
  have p1 := deg_one GaussianRationalField X.E u x hx p
  rw [p1, pow_one] at hz
  have m := sub x (h2 x hx).2 ((h2 x hx).1 p1 hz)
  rw [res_apply_eq_apply_under p1, hx, tn, h3 p] at m
  obtain ⟨y, hy, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨o, ho, rfl⟩ := Multiset.mem_map.1 m
  rw [Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul ho), mul_one]
  exact hy

theorem finrank_rat_gaussian_le_two : Module.finrank ℚ GaussianRationalField ≤ 2 := by
  have cy := FormsAsCovers.Close.cyclotomic
  exact (IsCyclotomicExtension.Rat.finrank 4 GaussianRationalField).trans_le (by decide)

theorem patch {R : Cls} (P : Pre R) (A : AllAlg R) (ir : Irs) (X : ℕ → Cubic) (o : Orth fun j => tr (inductionToRat (SatakeSystemBackground.one : Sys (X j).E)) - tr (inductionToRat (SatakeSystemBackground.one : Sys k)))
    (two : Module.finrank ℚ k ≤ 2) {M : (Pl ℚ → ℂ) → ℂ} (L : MeanOverPlacesRules M) {c : Sys ℚ} (tc : Tm c) {ε : ℝ} (e0 : 0 < ε)
    (H : ∀ᶠ j in atTop, ∃ (θ : Sys ℚ) (m : ℕ), R ℚ θ ∧ Irr θ ∧ HasRank₃ (m * 2) θ ∧ HasMeanInnerProduct (tr (res (X j).E θ)) (tr (res (X j).E θ)) (m ^ 2 : ℕ) ∧
      ε ≤ (M fun v => tr θ v * conj (tr c v)).re) : ∃ γ, R ℚ γ ∧ Irr γ ∧ HasRank₃ 2 γ ∧ ε ≤ (M fun v => tr γ v * conj (tr c v)).re := by
  by_contra no
  obtain ⟨J, hJ⟩ := eventually_atTop.1 H
  choose θ m rθ iθ kθ nθ cθ using fun j => hJ (j + J) (Nat.le_add_left J j)
  have tθ := fun j => (A ℚ).tm _ (rθ j)
  have m2 : ∀ j, 2 ≤ m j := fun j => by
    have h0 := rk_pos (iθ j) (kθ j)
    have h1 : m j ≠ 1 := fun h => no ⟨θ j, rθ j, iθ j, by simpa only [h, one_mul] using kθ j, cθ j⟩
    omega
  have m3 : ∀ j, m j * 2 ≤ 12 := fun j => by
    have h := (norm_le (ir _) (tθ j) (iθ j) (nθ j)).trans (X (j + J)).le
    nlinarith [m2 j]
  have O : Orth fun j => tr (θ j) := by
    refine ⟨⟨12, fun j => (tr_le (tθ j) (kθ j)).mono fun v hv => hv.trans (by exact_mod_cast m3 j)⟩, fun i => ?_⟩
    have rr := P.restrict k _ (rθ i)
    obtain ⟨b, hb⟩ := (A k).ip _ _ rr rr
    have b2 := (norm_le (ir k) (tθ i) (iθ i) hb).trans two
    have s := (tendsto_add_atTop_nat J).eventually (stable ir X o (tθ i) hb)
    rw [← Nat.cofinite_eq_atTop] at s
    refine eventually_cofinite.1 (s.mono fun j hj => ?_)
    obtain ⟨a, ha⟩ := (A ℚ).ip _ _ (rθ j) (rθ i)
    rcases a.eq_zero_or_pos with rfl | a0
    · simpa using Pair.symm (auxiliary_assembly_step_holds ℚ) ha
    have e := tr_ae (res_ae (k := (X (j + J)).E) (eventuallyEq_of_irreducible_of_not_orthogonal (A ℚ) (rθ j) (rθ i) (iθ j) (iθ i) ha a0))
    have bj := (auxiliary_assembly_step_holds _).tm _ (tempered_res₂ (K := (X (j + J)).E) (tθ j))
    have q := hj _ (Pair.congr (auxiliary_assembly_step_holds _) bj bj e e (nθ j))
    exfalso
    nlinarith [m2 j]
  obtain ⟨C, hC⟩ := (auxiliary_assembly_step_holds ℚ).tm _ tc
  have z := s_null ℚ M _ (fun v => conj (tr c v)) L O ⟨C, fun v => by simpa using hC v⟩
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 z ε e0).exists
  rw [dist_zero_right] at hj
  exact absurd ((cθ j).trans (re_le_norm _)) (not_le.2 hj)

theorem seed {R : Cls} (F : Fields) (K : ParameterClassHypotheses R) : ∃ h, ∀ S (c : Sys ℚ), IsUnimodularCuspidalOff S c → HasRank₃ 2 c → Irr (res GaussianRationalField c) →
    (∀ X : Cubic, Irr (res X.E c) → ∃ S' c', IsUnimodularCuspidalOff S' c' ∧ c' =ᶠ[cofinite] res X.E c ∧ ∃ v ∉ S', Gen h (c' v)) →
    ∃ γ, R ℚ γ ∧ Irr γ ∧ HasRank₃ 2 γ ∧ HasPositiveUpperDirichletMean fun v => tr γ v * conj (tr c v) := by
  obtain ⟨X, o1, o2⟩ := F
  obtain ⟨ε, e0, down⟩ := K.down 2 12
  obtain ⟨h, dim⟩ := K.dim 2 le_rfl 12 ε e0
  obtain ⟨M, L, dir⟩ := K.dir
  have ir := K.ex.1
  refine ⟨h, fun S c hc rc ic cu => ?_⟩
  obtain ⟨γ, rγ, iγ, kγ, cγ⟩ := patch K.pre K.alg ir X o1 finrank_rat_gaussian_le_two L hc.tm e0 (by
    filter_upwards [stable ir X o1 hc.tm (b := 1) (by rw [Nat.cast_one]; exact ic), norm_two ir X o2 hc.tm ic] with j h1 h2
    have := (X j).gal
    have wE := (ir (X j).E).up _ hc.wa
    obtain ⟨a, ha⟩ := (waP _ _ _ wE wE).1
    have iE : Irr (res (X j).E c) := by
      rw [h1 a ha, Nat.cast_one] at ha
      exact ha
    obtain ⟨S', c', hc', e, g⟩ := cu (X j) iE
    obtain ⟨θ, rθ, iθ, ins⟩ := exists_inside K (X j) hc rc h2
    have tθ := (K.alg ℚ).tm θ rθ
    obtain ⟨d, kθ⟩ := exists_hasRank_of_tempered tθ
    have rr := K.pre.restrict (X j).E θ rθ
    obtain ⟨m, hm⟩ := (K.alg _).ip _ _ rr rr
    have wd : IsWeaklyAutomorphic (dt (res (X j).E θ)) := res_det₂ (k := (X j).E) θ ▸ (ir _).up _ (K.chars.2 _ ((K.alg ℚ).dt θ rθ)).1
    have rc' : HasRank₃ 2 c' := (Filter.Eventually.and e (rk_res rc)).mono fun v hv => by rw [hv.1]; exact hv.2
    have ins' : Inside (res (X j).E θ) c' := (Filter.Eventually.and e ins).mono fun v hv => by rw [hv.1]; exact hv.2
    obtain ⟨ρ, rρ, kρ, ψ, μ, n1, n2, n3, n4, n5⟩ := dim _ S' c' _ d m hc' rc' g rr (rk_res kθ) (rk_pos iθ kθ) hm ((norm_le (ir _) tθ iθ hm).trans (X j).le) wd ins'
    exact down _ c ρ M (X j).le hc.tm rc iE rρ kρ ⟨ψ, μ, n1, n2, n3, n4, (Filter.Eventually.and e n5).mono fun v hv => by rw [← hv.1]; exact hv.2⟩ L)
  exact ⟨γ, rγ, iγ, kγ, dir _ (Pair.bounded_mul_conj (bd (K.alg ℚ) rγ) ((auxiliary_assembly_step_holds ℚ).tm _ hc.tm)) (e0.trans_le cγ)⟩

end UnramifiedPlaces.PotentialAutomorphy.Two
