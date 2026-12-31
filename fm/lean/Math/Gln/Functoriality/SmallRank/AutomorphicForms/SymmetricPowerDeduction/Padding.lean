import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Poles
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem summable_residueCard_rpow_neg₃ (S : Finset (Pl K)) {σ : ℝ} (h : 1 < σ) :
    Summable fun v : Out S => (qv v.1 : ℝ) ^ (-σ) := by
  have h0 := (DirichletSeriesPositivity.placesNF K.K ∅ Set.finite_empty).2.1 σ h
  have h1 : Summable fun v : TotallyRealFieldFinitePlace K => (qv v : ℝ) ^ (-σ) := by
    rw [← (Equiv.Set.univ (TotallyRealFieldFinitePlace K)).summable_iff]
    rw [Set.compl_empty] at h0
    exact h0
  exact h1.subtype {v | Sum.inl v ∉ S}

theorem eul_diff {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S : Finset (Pl K)} {n b : ℝ}
    (hc : ∀ v, Sum.inl v ∉ S → ∀ k : ℕ, ‖c v k‖ ≤ n * (qv v : ℝ) ^ (k * b)) {s : ℂ}
    (hs : 1 + b < s.re) : Summable (term c S s) ∧ AnalyticAt ℂ (fun s => ∑' x, term c S s x) s := by
  obtain ⟨σ, h1, h2⟩ := exists_between hs
  let u : Out S × ℕ → ℝ := fun x => (|n| * (qv x.1.1 : ℝ) ^ (-(σ - b))) * ((2 : ℝ) ^ (-(σ - b))) ^ x.2
  have hu : Summable u :=
    Summable.mul_of_nonneg (f := fun v : Out S => |n| * (qv v.1 : ℝ) ^ (-(σ - b)))
      (g := fun k : ℕ => ((2 : ℝ) ^ (-(σ - b))) ^ k) ((summable_residueCard_rpow_neg₃ S (by linarith)).mul_left _)
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
      (fun _ => by positivity) fun _ => by positivity
  have hb : ∀ x, ∀ w ∈ {w : ℂ | σ < w.re}, ‖term c S w x‖ ≤ u x := by
    intro x w hw
    have hw : σ < w.re := hw
    have q2 : (2 : ℝ) ≤ qv x.1.1 := by exact_mod_cast two_le_qv₂ x.1.1
    have q0 : (0 : ℝ) < qv x.1.1 := by linarith
    have k0 : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
    have e1 : ‖(qv x.1.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * w))‖ = (qv x.1.1 : ℝ) ^ (-((x.2 + 1) * w.re)) := by
      rw [show (qv x.1.1 : ℂ) = ((qv x.1.1 : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
    have e2 : (1 : ℝ) ≤ ‖(x.2 + 1 : ℂ)‖ := by
      rw [show (x.2 + 1 : ℂ) = ((x.2 + 1 : ℕ) : ℂ) by simp, Complex.norm_natCast]; simp
    rw [term, norm_div, norm_mul, e1]
    refine (div_le_self (by positivity) e2).trans ?_
    have := (hc _ x.1.2 (x.2 + 1)).trans (mul_le_mul_of_nonneg_right (le_abs_self n) (by positivity))
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    simp only [u, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg n)
    rw [← Real.rpow_add q0]
    calc _ ≤ (qv x.1.1 : ℝ) ^ (-(σ - b) + -(σ - b) * x.2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; nlinarith)
      _ = (qv x.1.1 : ℝ) ^ (-(σ - b)) * ((qv x.1.1 : ℝ) ^ (-(σ - b))) ^ x.2 := by
          rw [Real.rpow_add q0, Real.rpow_mul_natCast q0.le]
      _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow_of_nonpos (by norm_num) q2 (by linarith)) _) (by positivity)
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨.of_norm_bounded hu fun x => hb x s h2, ?_⟩
  refine (Complex.differentiableOn_tsum_of_summable_norm hu (fun x => ?_) hU hb).analyticAt
    (hU.mem_nhds h2)
  refine Differentiable.differentiableOn ?_
  unfold term
  refine Differentiable.div_const (Differentiable.const_mul ?_ _) _
  exact Differentiable.const_cpow (by fun_prop) (.inl (residueCard_cast_ne_zero₇ _))

theorem tr_bound (H : LocalFacts W) {φ : W.Fam K} {v : TotallyRealFieldFinitePlace K} {b : ℝ} (u : Unr (φ (.inl v)))
    (hb : ∀ a ∈ φ (.inl v), |a.2| ≤ b) (k : ℕ) :
    ‖tr φ v k‖ ≤ parameterDim (φ (.inl v)) * (qv v : ℝ) ^ (k * b) := by
  have q2 : (2 : ℝ) ≤ qv v := by exact_mod_cast two_le_qv₂ v
  have hq : 0 < (W.loc K (.inl v)).q := by rw [H.q_eq]; linarith
  rw [← (H.laws _ _).card_unr u, tr, DirichletSeriesPositivity.trPow]
  refine (norm_multiset_sum_le _).trans ?_
  refine (Multiset.sum_le_card_nsmul _ ((qv v : ℝ) ^ (k * b)) fun x hx => ?_).trans (by simp [sat])
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at hx
  obtain ⟨α, hα, rfl⟩ := hx
  obtain ⟨a, ha, e⟩ := (H.laws _ _).norm_sat hq u hα
  rw [norm_pow, e, H.q_eq, ← Real.rpow_mul_natCast (by linarith)]
  have := (abs_le.1 (hb a ha)).1
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

theorem isobaricParameter_add_eq_add (S T : W.IsobaricSumRealShifts K) : isobaricParameter (S + T) = isobaricParameter S + isobaricParameter T := by ext1 v; simp [isobaricParameter]
theorem isobaricParameter_cons (p) (S : W.IsobaricSumRealShifts K) : isobaricParameter (p ::ₘ S) = shiftFamily p.2 (W.par p.1) + isobaricParameter S := by
  ext1 v; simp [isobaricParameter, shiftFamily]
theorem isobaricParameter_zero_eq_zero : isobaricParameter (0 : W.IsobaricSumRealShifts K) = 0 := by ext1 v; simp [isobaricParameter]

theorem eulerProduct_isobaricParameter (H : LocalFacts W) (S₀ : Finset (Pl K)) (L : W.Cusp K × ℝ → ℂ → ℂ) (M : W.IsobaricSumRealShifts K)
    (h : ∀ p ∈ M, ∀ s : ℂ, 1 < s.re + p.2 → HasPartialEulerProduct (tr (W.par p.1)) S₀ (s + p.2) (L p s)) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → HasPartialEulerProduct (tr (isobaricParameter M)) S₀ s (M.map fun p => L p s).prod := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, fun s _ => by simpa [isobaricParameter_zero_eq_zero, tr_zero] using eul_zero S₀ s⟩
  | cons p M ih =>
    obtain ⟨c, hc⟩ := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
    refine ⟨max c (1 - p.2), fun s hs => ?_⟩
    rw [max_lt_iff] at hs
    rw [isobaricParameter_cons, tr_add, Multiset.map_cons, Multiset.prod_cons, mul_comm, add_comm]
    exact (hc s hs.1).add ((eul_shift H _ _).2 (h p (Multiset.mem_cons_self _ _) s (by linarith)))

def pad (W : AutomorphicData) (K : TotallyRealSubfield) (n k : ℕ) (b : ℝ) : W.IsobaricSumRealShifts K :=
  (Multiset.range k).map fun j : ℕ => (W.one K, -((b + n + 2) * (j + 1)))

theorem unpad (H : Hyp W) {n k : ℕ} {b : ℝ} (hb : 0 ≤ b) {φ : W.Fam K} (D : Datum n b φ)
    (M : W.IsobaricSumRealShifts K)
    (e : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, isobaricParameter M (.inl v) = (φ + isobaricParameter (pad W K n k b)) (.inl v)) :
    ∃ Sg, M = Sg + pad W K n k b := by
  classical
  let G : Finset (Pl K) → W.Cusp K → Prop := fun S ρ => ∃ L : ℂ → ℂ,
    MeromorphicOn L Set.univ ∧ (∀ s : ℂ, 1 < s.re → HasPartialEulerProduct (tr (W.par ρ)) S s (L s)) ∧
    (∀ x : ℝ, meromorphicOrderAt L x < 0 → ρ = W.one K ∧ x = 1) ∧
    (ρ = W.one K → meromorphicOrderAt L 1 < 0)
  have g1 : ∀ᶠ S in atTop, ∀ p ∈ M.toFinset, G S p.1 :=
    (eventually_all_finset _).2 fun p _ => H.af.gj p.1
  obtain ⟨S, ⟨h1, h2⟩, h3⟩ := ((g1.and (H.af.gj (W.one K))).and (ev_out (e.and D.2.1))).exists
  have h2 : G S (W.one K) := h2
  have : ∀ ρ, ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧
      (G S ρ → ∀ s : ℂ, 1 < s.re → HasPartialEulerProduct (tr (W.par ρ)) S s (L s)) ∧
      (∀ x : ℝ, meromorphicOrderAt L x < 0 → ρ = W.one K ∧ x = 1) ∧
      (ρ = W.one K → meromorphicOrderAt L 1 < 0) := fun ρ => by
    by_cases g : G S ρ
    · obtain ⟨L, a, b, c⟩ := g; exact ⟨L, a, fun _ => b, c⟩
    · refine ⟨fun _ => 1, fun _ _ => by fun_prop, fun g' => absurd g' g, fun x hx => ?_,
        fun e => absurd (e ▸ h2) g⟩
      exact absurd hx (not_lt.2 (analyticAt_const.meromorphicOrderAt_nonneg))
  choose L l1 l2 l3 l4 using this
  let L' : W.Cusp K × ℝ → ℂ → ℂ := fun p s => L p.1 (s + p.2)
  have ana : ∀ {ψ : W.Fam K} {n : ℕ} {b : ℝ}, (∀ v, Sum.inl v ∉ S → Unr (ψ (.inl v))) →
      (∀ v, parameterDim (ψ v) = n) → (∀ v, ∀ a ∈ ψ v, |a.2| ≤ b) → ∀ s : ℂ, 1 + b < s.re →
      HasPartialEulerProduct (tr ψ) S s (Complex.exp (∑' x, term (tr ψ) S s x)) ∧
      AnalyticAt ℂ (fun s => Complex.exp (∑' x, term (tr ψ) S s x)) s := by
    intro ψ n b u d x s hs
    have := eul_diff (n := n) (fun v hv k => d _ ▸ tr_bound H.lf (u v hv) (x _) k) hs
    exact ⟨⟨_, this.1.hasSum, rfl⟩, this.2.cexp'⟩
  obtain ⟨c1, e1⟩ := eulerProduct_isobaricParameter H.lf S L' M fun p hp s hs =>
    l2 _ (h1 p (Multiset.mem_toFinset.2 hp)) _ (by simpa)
  obtain ⟨c2, e2⟩ := eulerProduct_isobaricParameter H.lf S L' (pad W K n k b) fun p hp s hs => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hp
    exact l2 _ h2 _ (by simpa using hs)
  have := CellEstimates.MirabolicSeriesAndConstantTerms.lemma55poles (W.Cusp K × ℝ) M (fun x => x) L' (fun A => (W.one K, -A)) (L (W.one K))
    (fun s => Complex.exp (∑' x, term (tr φ) S s x)) b n k hb
    (fun p s _ => (l1 p.1 (s + p.2) trivial).comp_analyticAt (g := fun s => s + (p.2 : ℂ)) (by fun_prop))
    (fun p A h => ?_) (fun A => by ext s; simp [L', sub_eq_add_neg]) (l4 _ rfl) (fun s hs => ?_)
    (fun s hs => ⟨(ana (fun v hv => (h3 v hv).2) D.1 D.2.2 s hs).2, Complex.exp_ne_zero _⟩)
    ⟨max (max c1 c2) (1 + b), fun s hs => ?_⟩
  · obtain ⟨Sg, h, -⟩ := this
    exact ⟨Sg, by rw [← Multiset.map_univ_coe M]; exact h⟩
  · have := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := L p.1) 
      (x := (1 + A : ℂ)) (c := (p.2 : ℂ))
    obtain ⟨a, b⟩ := l3 p.1 (1 + A + p.2) (by push_cast; exact this ▸ h)
    exact Prod.ext a (by simp only; linarith)
  · have o := fun s hs => ana (ψ := W.par (W.one K)) (n := 1) (b := 0)
      (fun v _ a ha => by
        rw [H.af.par_one, Multiset.mem_singleton] at ha; rw [ha]; exact (H.lf.unr_one _ _).1)
      (fun v => by simp [H.af.par_one, parameterDim, (H.lf.laws _ _).dim_one])
      (fun v a ha => by rw [H.af.par_one, Multiset.mem_singleton] at ha; simp [ha]) s hs
    refine ⟨(o s (by simpa)).2.congr ?_, (l2 _ h2 s hs).ne⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    exact (o w (by simpa using hw)).1.uniq (l2 _ h2 w hw)
  · simp only [max_lt_iff] at hs
    have a := ((e1 s hs.1.1).congr fun v hv => by ext j; rw [tr, (h3 v hv).1]; rfl).uniq
      (tr_add φ _ ▸ (ana (fun v hv => (h3 v hv).2) D.1 D.2.2 s hs.2).1.add (e2 s hs.1.2))
    rw [← Multiset.map_univ_coe M, Multiset.map_map] at a
    refine a.trans ?_
    simp only [pad, Multiset.map_map, Function.comp_def, L', Finset.prod, Finset.range_val]
    push_cast; simp only [sub_eq_add_neg]
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem mem_pad (H : AutFacts W) {n k b v x} : x ∈ isobaricParameter (pad W K n k b) v ↔
    ∃ j : ℕ, j < k ∧ x = ((W.loc K v).one, -((b + n + 2) * (j + 1))) := by
  simp [isobaricParameter, pad, Multiset.bind_map, H.par_one, shift, eq_comm]
theorem dim_isobaricParameter (H : AutFacts W) (S : W.IsobaricSumRealShifts K) (v) : parameterDim (isobaricParameter S v) = isobaricRank S := by
  induction S using Multiset.induction_on with
  | empty => simp [isobaricParameter, isobaricRank]
  | cons p S ih => rw [isobaricParameter_cons]; simp [isobaricRank, shiftFamily, H.par_dim] at ih ⊢; exact ih
theorem rank_one' (H : Hyp W) (v : Pl K) : W.rank (W.one K) = 1 := by
  rw [← H.af.par_dim _ v, H.af.par_one]; simp [parameterDim, (H.lf.laws _ _).dim_one]
theorem rank_pad (H : Hyp W) (v : Pl K) (n k b) : isobaricRank (pad W K n k b) = k := by
  simp [isobaricRank, pad, rank_one' H v]
theorem tensorFamily_isobaric_cons (φ : W.Fam K) (p) (S : W.IsobaricSumRealShifts K) :
    tensorFamily₂ φ (isobaricParameter (p ::ₘ S)) = shiftFamily p.2 (tensorFamily₂ φ (W.par p.1)) + tensorFamily₂ φ (isobaricParameter S) := by
  ext1 v; simp [isobaricParameter_cons, tensorFamily₂, shiftFamily, tensorParameter_shift]
theorem nice_tensor_isobaricParameter (H : Hyp W) (φ : W.Fam K) (S : W.IsobaricSumRealShifts K)
    (h : ∀ p ∈ S, Nice (tensorFamily₂ φ (W.par p.1))) : Nice (tensorFamily₂ φ (isobaricParameter S)) := by
  induction S using Multiset.induction_on with
  | empty =>
    rw [show tensorFamily₂ φ (isobaricParameter 0) = 0 by ext1 v; simp [tensorFamily₂, isobaricParameter]]; exact nice_zero
  | cons p S ih =>
    rw [tensorFamily_isobaric_cons]
    exact nice_add (nice_shift H.lf _ (h p (Multiset.mem_cons_self _ _)))
      (ih fun p hp => h p (Multiset.mem_cons_of_mem hp))
theorem hasMeromorphicFunctionalEq_tensor_isobaricParameter (H : Hyp W) (φ : W.Fam K) (S : W.IsobaricSumRealShifts K)
    (h : ∀ p ∈ S, HasMeromorphicFunctionalEq (tensorFamily₂ φ (W.par p.1))) : HasMeromorphicFunctionalEq (tensorFamily₂ φ (isobaricParameter S)) := by
  induction S using Multiset.induction_on with
  | empty =>
    rw [show tensorFamily₂ φ (isobaricParameter 0) = 0 by ext1 v; simp [tensorFamily₂, isobaricParameter]]; exact meroFuncEq_zero
  | cons p S ih =>
    rw [tensorFamily_isobaric_cons]
    exact meroFuncEq_add (meroFuncEq_shift H.lf _ (h p (Multiset.mem_cons_self _ _)))
      (ih fun p hp => h p (Multiset.mem_cons_of_mem hp))
theorem small_isobaricParameter_of_unitary (H : AutFacts W) {S : W.IsobaricSumRealShifts K} (u : Unitary S) (v) : Small (isobaricParameter S v) := by
  intro a ha
  obtain ⟨p, hp, ha⟩ := Multiset.mem_bind.1 ha
  rw [u p hp, shift_zero] at ha
  exact (H.exp _ _).1 a ha

theorem unlinked_pad (H : Hyp W) {n k : ℕ} {b : ℝ} (hb : 0 ≤ b) {S : W.IsobaricSumRealShifts K} (u : Unitary S)
    (r : isobaricRank S = n) (v : TotallyRealFieldFinitePlace K) : Unlinked (isobaricParameter S (.inl v) + isobaricParameter (pad W K n k b) (.inl v)) := by
  have law := H.lf.laws K (.inl v)
  have l1 : (W.loc K (.inl v)).len (W.loc K (.inl v)).one = 1 :=
    le_antisymm (law.dim_one ▸ law.len_le _) (law.len_pos _)
  have seg : ∀ a ∈ isobaricParameter S (.inl v), |a.2| < 1 / 2 ∧ ((W.loc K (.inl v)).len a.1 : ℝ) ≤ n ∧
      (1 : ℝ) ≤ (W.loc K (.inl v)).len a.1 := fun a ha =>
    ⟨small_isobaricParameter_of_unitary H.af u _ a ha, by
      exact_mod_cast (law.len_le _).trans ((Laws.dim_le_parameterDim ha).trans (by rw [dim_isobaricParameter H.af, r])),
      by exact_mod_cast law.len_pos _⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  intro a ha c hc P
  rw [Multiset.mem_add] at ha hc
  rcases ha with ha | ha <;> rcases hc with hc | hc
  · exact H.af.ber S u v a ha c hc P
  all_goals obtain ⟨-, m, m1, m2, e, -⟩ := P
  · obtain ⟨j, -, rfl⟩ := (mem_pad H.af).1 hc
    obtain ⟨s1, s2, s3⟩ := seg a ha
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [l1] at e; simp only at e
    have := abs_lt.1 s1
    push_cast at e; nlinarith
  · obtain ⟨j, -, rfl⟩ := (mem_pad H.af).1 ha
    obtain ⟨s1, s2, s3⟩ := seg c hc
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [l1] at e m2
    have : (m : ℝ) ≤ 1 := by exact_mod_cast m2
    have := abs_lt.1 s1
    push_cast at e; nlinarith
  · obtain ⟨j, -, rfl⟩ := (mem_pad H.af).1 ha
    obtain ⟨i, -, rfl⟩ := (mem_pad H.af).1 hc
    simp only [l1] at e m2
    obtain rfl : m = 1 := le_antisymm m2 m1
    push_cast at e
    rcases lt_or_ge i j with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
    · have : (j : ℝ) ≤ i := by exact_mod_cast h
      nlinarith

theorem l55 (H : Hyp W) : PaddingLemma W := by
  intro K n N b hb hn hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨L, hL⟩ := H.A K (n + k) (b + (b + n + 2) * k) hp
  refine ⟨max L 1, fun v₀ lam φ d2 sp D T => ?_⟩
  have mono : ∀ L', L' ≤ max L 1 → ∀ v, Spread L' (lam v) := fun L' h v =>
    ⟨(sp v).1, (sp v).2.1, fun ε a c => le_trans (by exact_mod_cast h) ((sp v).2.2 ε a c)⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have uP : ∀ v : TotallyRealFieldFinitePlace K, Unr (isobaricParameter (pad W K n k b) (.inl v)) := fun v a ha => by
    obtain ⟨j, -, rfl⟩ := (mem_pad H.af).1 ha; exact (H.lf.unr_one _ _).1
  obtain ⟨M, rM, hM⟩ := hL v₀ lam (φ + isobaricParameter (pad W K n k b)) d2 (mono L (le_max_left _ _))
    ⟨fun v => by simp [D.1, dim_isobaricParameter H.af, rank_pad H v],
      D.2.1.mono fun v h => unr_add.2 ⟨h, uP v⟩, fun v a ha => by
        rcases Multiset.mem_add.1 ha with ha | ha
        · exact (D.2.2 v a ha).trans (by nlinarith)
        · obtain ⟨j, hj, rfl⟩ := (mem_pad H.af).1 ha
          have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith⟩
    fun τ hτ => by
      rw [show tensorFamily₂ (W.par τ) (φ + isobaricParameter (pad W K n k b))
        = tensorFamily₂ (W.par τ) φ + tensorFamily₂ (W.par τ) (isobaricParameter (pad W K n k b)) by ext1 v; simp [tensorFamily₂]]
      refine nice_add (T τ hτ) (nice_tensor_isobaricParameter H _ _ fun p hp' => ?_)
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hp'
      refine (H.af.rankinSelberg_functionalEq _ _).2 ?_
      rw [(H.l11 K _ lam v₀ hp d2 (mono 1 (le_max_right _ _)) τ hτ).1, rank_one' H (.inl v₀)]
      exact hp.ne_one
  obtain ⟨S, rfl⟩ := unpad H hb D M (by
    filter_upwards [D.2.1, eventually_cofinite_ne v₀] with v h1 h2
    exact (hM v h2).2.1 (unr_add.2 ⟨h1, uP v⟩))
  have r : isobaricRank S = n := by
    have := rank_pad H (.inl v₀) n k b
    simp only [isobaricRank, Multiset.map_add, Multiset.sum_add] at rM this ⊢; omega
  refine ⟨S, r, fun v hv => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hM v hv
  simp only [isobaricParameter_add_eq_add, Pi.add_apply, sup_add, add_left_inj] at a1 a2 a3
  exact ⟨a1, fun u => a2 (unr_add.2 ⟨u, uP v⟩), fun u => a3 (unlinked_pad H hb u r v)⟩
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem toRealWeilRep_inl (c : Bool × ℝ) (x : ℝ) (m) : toRealWeilRep ((.inl c, x) ::ₘ m)
    = ((c.1, (x : ℂ) + c.2 * Complex.I) ::ₘ (toRealWeilRep m).1, (toRealWeilRep m).2) := by
  simp [toRealWeilRep, Multiset.filterMap_cons]
theorem toRealWeilRep_inr (c : ℕ+ × ℝ) (x : ℝ) (m) : toRealWeilRep ((.inr c, x) ::ₘ m)
    = ((toRealWeilRep m).1, (c.1, (x : ℂ) + c.2 * Complex.I) ::ₘ (toRealWeilRep m).2) := by
  simp [toRealWeilRep, Multiset.filterMap_cons]
theorem toRealWeilRep_rec (m) : m = (toRealWeilRep m).1.map (fun c => (.inl (c.1, c.2.im), c.2.re))
    + (toRealWeilRep m).2.map (fun c => (.inr (c.1, c.2.im), c.2.re)) := by
  induction m using Multiset.induction_on with
  | empty => simp [toRealWeilRep]
  | cons a m ih =>
    obtain ⟨c | c, x⟩ := a
    · rw [toRealWeilRep_inl]; simp [← ih]
    · rw [toRealWeilRep_inr]; simp [← ih]
theorem toRealWeilRep_inj {m m'} (h : toRealWeilRep m = toRealWeilRep m') : m = m' := by
  rw [toRealWeilRep_rec m, toRealWeilRep_rec m', h]
theorem smallExp {m : Multiset (RI × ℝ)} (h : ∀ a ∈ m, |a.2| < 1 / 2) : DirichletSeriesPositivity.SmallExp (toRealWeilRep m) := by
  constructor
  · intro c hc
    refine h (.inl (c.1, c.2.im), c.2.re) ?_
    rw [toRealWeilRep_rec m]; exact Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hc))
  · intro c hc
    refine h (.inr (c.1, c.2.im), c.2.re) ?_
    rw [toRealWeilRep_rec m]; exact Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hc))

def twR (j : Bool) (t : ℝ) : RI → RI :=
  Sum.map (fun c => (xor c.1 j, c.2 + t)) fun c => (c.1, c.2 + t)
noncomputable def LR (m : Multiset (RI × ℝ)) (s : ℂ) : ℂ := (m.map fun a => a.1.RealWeilLFactorInv (s + a.2)).prod
def twM (j : Bool) (t : ℝ) (m : Multiset (RI × ℝ)) : Multiset (RI × ℝ) :=
  m.map fun a => (twR j t a.1, a.2)
def duM (m : Multiset (RI × ℝ)) : Multiset (RI × ℝ) := m.map fun a => (a.1.dual, -a.2)
def imR : RI → ℝ := Sum.elim (·.2) (·.2)

theorem gam_eq (m j) (t : ℝ) (s : ℂ) : DirichletSeriesPositivity.gam (toRealWeilRep m) j (s + t * Complex.I)
    = LR (twM j t m) s / LR (duM (twM j t m)) (1 - s) := by
  induction m using Multiset.induction_on with
  | empty => simp [toRealWeilRep, DirichletSeriesPositivity.gam, LR, twM, duM]
  | cons a m ih =>
    simp only [LR, twM, duM, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [mul_div_mul_comm, ← ih]
    obtain ⟨c | c, x⟩ := a
    · rw [toRealWeilRep_inl]
      simp only [DirichletSeriesPositivity.gam, Multiset.map_cons, Multiset.prod_cons, twR, RI.dual, Sum.map_inl, RI.RealWeilLFactorInv,
        inv_div_inv, mul_assoc]
      congr 3 <;> (push_cast; ring)
    · rw [toRealWeilRep_inr]
      simp only [DirichletSeriesPositivity.gam, Multiset.map_cons, Multiset.prod_cons, twR, RI.dual, Sum.map_inr, RI.RealWeilLFactorInv,
        inv_div_inv]
      rw [mul_left_comm]
      congr 3 <;> (push_cast; ring)

theorem inverseLFactor_ne_zero (a : RI) (s : ℂ) (h : s.im + imR a ≠ 0) : a.RealWeilLFactorInv s ≠ 0 := by
  rcases a with c | c
  · refine inv_ne_zero fun e => h ?_
    obtain ⟨n, e⟩ := Complex.Gammaℝ_eq_zero_iff.1 e
    simpa [imR] using congrArg Complex.im e
  · refine inv_ne_zero ?_
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) fun e => h ?_
    · simp [Real.pi_ne_zero]
    · obtain ⟨n, e⟩ := (Complex.Gamma_eq_zero_iff _).1 e
      simpa [imR] using congrArg Complex.im e
theorem LR_ne {m : Multiset (RI × ℝ)} {j t} {s : ℂ} (h : ∀ a ∈ m, s.im + t + imR a.1 ≠ 0) :
    LR (twM j t m) s ≠ 0 ∧ LR (duM (twM j t m)) (1 - s) ≠ 0 := by
  constructor <;>
  · refine Multiset.prod_ne_zero fun e => ?_
    simp only [twM, duM, Multiset.map_map, Multiset.mem_map, Function.comp] at e
    obtain ⟨⟨c | c, x⟩, ha, e⟩ := e <;>
    · refine inverseLFactor_ne_zero _ _ (fun e => h _ ha ?_) e
      simp [imR, twR, RI.dual] at e ⊢
      linarith

theorem parameterLFactorInv_re (H : LocalFacts W) (φ : W.Fam K) (v s) :
    ParameterLFactorInv (φ (.inr v)) s = LR (reP φ v) s := by simp [ParameterLFactorInv, LR, reP, H.re_L]
theorem realParameter_dual (H : LocalFacts W) (φ : W.Fam K) (v) : reP (dualFamily₂ φ) v = duM (reP φ v) := by
  simp [reP, dualFamily₂, dualP, duM, H.re_dual]
theorem realParameter_tensor_character (H : LocalFacts W) (φ μ : W.Fam K) {v j t} (h : reP μ v = {(.inl (j, t), 0)}) :
    reP (tensorFamily₂ φ μ) v = twM j t (reP φ v) := by
  obtain ⟨⟨b, x⟩, e, hb⟩ := Multiset.map_eq_singleton.1 h
  obtain ⟨h1, h2⟩ := Prod.mk.inj hb
  simp only at h1 h2
  subst h2
  simp only [reP, tensorFamily₂, tenP, e, Multiset.singleton_bind, Multiset.map_bind, Multiset.map_map,
    Function.comp_def, twM, add_zero]
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun a _ => ?_
  have := congrArg (Multiset.map fun c => (c, a.2)) (H.real_tensor K v a.1 b)
  rw [Multiset.map_map] at this
  refine this.trans ?_
  rw [h1]
  rcases W.re v a.1 with c | c <;> simp [RI.realWeilTensorDecomposition, twR]

theorem avoid {E ι : Type} [AddCommGroup E] (Λ : AddSubgroup E) (f : ι → E →+ ℝ) (B : ι → Set ℝ)
    (hB : ∀ i, (B i).Finite) (s : Finset ι) (h : ∀ i ∈ s, ∃ t ∈ Λ, f i t ≠ 0) :
    ∃ t ∈ Λ, ∀ i ∈ s, f i t ∉ B i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Λ.zero_mem, by simp⟩
  | insert j s _ ih =>
    obtain ⟨t, ht, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨t', ht', h2⟩ := h j (Finset.mem_insert_self _ _)
    have k : ∀ i, f i t' ≠ 0 → ∀ᶠ n : ℕ in cofinite, f i (t + n • t') ∉ B i := fun i hi => by
      have : Function.Injective fun n : ℕ => f i (t + n • t') := fun a b e => by
        simpa [hi] using e
      exact this.tendsto_cofinite.eventually (hB i).compl_mem_cofinite
    have : ∀ᶠ n : ℕ in cofinite, ∀ i ∈ insert j s, f i (t + n • t') ∉ B i := by
      refine (eventually_all_finset _).2 fun i hi => ?_
      by_cases e : f i t' = 0
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact absurd e h2
        · exact .of_forall fun n => by simpa [e] using h1 i hi
      · exact k i e
    obtain ⟨n, hn⟩ := this.exists
    exact ⟨_, Λ.add_mem ht (Λ.nsmul_mem ht' n), hn⟩

theorem avoid' (Λ : AddSubgroup (TotallyRealFieldInfinitePlace K → ℝ))
    (h : ∀ t : TotallyRealFieldInfinitePlace K → ℝ, ∑ v, t v = 0 → t ∈ Submodule.span ℝ (Λ : Set (TotallyRealFieldInfinitePlace K → ℝ))) (v₀ : TotallyRealFieldInfinitePlace K)
    (B : TotallyRealFieldInfinitePlace K → Set ℝ) (hB : ∀ i, (B i).Finite) : ∃ t ∈ Λ, ∀ v ≠ v₀, t v - t v₀ ∉ B v := by
  classical
  let f : TotallyRealFieldInfinitePlace K → (TotallyRealFieldInfinitePlace K → ℝ) →ₗ[ℝ] ℝ := fun v =>
    LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) v - LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) v₀
  obtain ⟨t, ht, h1⟩ := avoid Λ (fun v => (f v).toAddMonoidHom) B hB (Finset.univ.erase v₀) (by
    intro v hv
    have hv : v ≠ v₀ := Finset.ne_of_mem_erase hv
    by_contra c
    push Not at c
    have : Submodule.span ℝ (Λ : Set (TotallyRealFieldInfinitePlace K → ℝ)) ≤ LinearMap.ker (f v) :=
      Submodule.span_le.2 fun t ht => c t ht
    have := this (h (Pi.single v 1 - Pi.single v₀ 1) (by simp [Finset.sum_sub_distrib]))
    simp [f, hv, hv.symm] at this)
  exact ⟨t, ht, fun v hv => h1 v (by simp [hv])⟩
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem holdsCodiscretely_one_sub_ne_zero {p : ℂ → ℂ} (hp : Differentiable ℂ p) (h : HoldsCodiscretely fun s => p s ≠ 0) :
    HoldsCodiscretely fun s => p (1 - s) ≠ 0 := by
  obtain ⟨s, hs⟩ := h.ex
  exact holdsCodiscretely_ne_zero_of_differentiable (hp.comp ((differentiable_const 1).sub differentiable_id)) ⟨1 - s, by simpa using hs⟩

theorem lam_ne {φ : W.Fam K} {P f : ℂ → ℂ} (hP : Differentiable ℂ P) (h0 : P ≠ 0)
    (a : IsLam φ P f) : ∃ s, f s ≠ 0 := by
  obtain ⟨S, x, hx⟩ := a.exists
  have h1 : ∀ᶠ s in 𝓝[≠] ((x + 1 : ℝ) : ℂ), x < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  obtain ⟨s, h2, h3⟩ := (h1.and (holdsCodiscretely_ne_zero_of_differentiable hP (ne_ex h0) _)).exists
  obtain ⟨z, a, b⟩ := hx s h2
  exact ⟨s, fun e => mul_ne_zero h3 a.ne (by rw [← b, e, zero_mul])⟩

noncomputable def cr {l : Loc} (a b : l.Par) (s : ℂ) : ℂ :=
  parameterEpsilon a s * ParameterLFactorInv a s * ParameterLFactorInv (dualP b) (1 - s)
theorem holdsCodiscretely_cr_ne_zero {l : Loc} (H : l.Laws) (a b : l.Par) : HoldsCodiscretely fun s => cr a b s ≠ 0 :=
  ((H.diff_L a).2.and (holdsCodiscretely_one_sub_ne_zero (H.diff_L (dualP b)).1 (H.diff_L _).2)).mono fun s h =>
    mul_ne_zero (mul_ne_zero ((H.diff_eps a).2 s) h.1) h.2
theorem cr_symm_of_sup_eq {l : Loc} (H : l.Laws) {a b : l.Par} (e : sup a = sup b) :
    HoldsCodiscretely fun s => cr a b s = cr b a s :=
  (holdsCodiscretely_one_sub_ne_zero (H.diff_L (dualP (sup b))).1 (H.diff_L _).2).mono fun s h => by
    have h1 := H.gam a s
    have h2 := H.gam b s
    rw [e] at h1
    refine mul_right_cancel₀ h ?_
    unfold cr
    linear_combination ParameterLFactorInv (dualP b) (1 - s) * h1 - ParameterLFactorInv (dualP a) (1 - s) * h2

theorem cmp_inf (H : LocalFacts W) {A B : W.Fam K} (a : HasMeromorphicFunctionalEq A) (b : HasMeromorphicFunctionalEq B)
    (e : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, A (.inl v) = B (.inl v))
    (e' : ∀ v : TotallyRealFieldFinitePlace K, sup (A (.inl v)) = sup (B (.inl v))) :
    HoldsCodiscretely fun s => ∏ v : TotallyRealFieldInfinitePlace K, cr (A (.inr v)) (B (.inr v)) s
      = ∏ v : TotallyRealFieldInfinitePlace K, cr (B (.inr v)) (A (.inr v)) s := by
  obtain ⟨f, g, ε, P, Q, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
  obtain ⟨f', g', ε', P', Q', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := b
  obtain ⟨S, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := (((((lam_cmp H a1 b1 a3 b3 a7 b7 e).and
    (lam_cmp H a2 b2 a4 b4 a8 b8 (e.mono fun v h => by simp [dualFamily₂, h]))).and a9).and b9).and
    prod_split').exists
  have k : HoldsCodiscretely fun s => ∏ v ∈ S, cr (A v) (B v) s = ∏ v ∈ S, cr (B v) (A v) s :=
    (((holdsCodiscretely_ne_zero_of_differentiable a3 (ne_ex a5)).and (holdsCodiscretely_ne_zero_of_differentiable b3 (ne_ex b5))).and
      ((holdsCodiscretely_one_sub_ne_zero b2 (holdsCodiscretely_ne_zero_of_differentiable b2 (lam_ne b4 b6 b8))).and (holdsCodiscretely_one_sub_ne_zero a4 (holdsCodiscretely_ne_zero_of_differentiable a4 (ne_ex a6))))).mono
    fun s h => by
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h.1.1 h.1.2) (mul_ne_zero h.2.1 h.2.2)) ?_
      simp only [cr, Finset.prod_mul_distrib, ← c3 s, ← c4 s]
      have h1 := c1 s
      have h2 := c2 (1 - s)
      have h3 := a10 s
      have h4 := b10 s
      simp only [dualFamily₂] at h2
      generalize ∏ v ∈ S, ParameterLFactorInv (A v) s = LA at *
      generalize ∏ v ∈ S, ParameterLFactorInv (B v) s = LB at *
      generalize ∏ v ∈ S, ParameterLFactorInv (dualP (A v)) (1 - s) = DA at *
      generalize ∏ v ∈ S, ParameterLFactorInv (dualP (B v)) (1 - s) = DB at *
      linear_combination (Q (1 - s) * Q' (1 - s) * DA) * h1 - (P' s * Q' (1 - s) * LA * DA) * h3
        + (P s * Q (1 - s) * LB * DA) * h4 - (ε s * P s * P' s * LA) * h2
  have k1 : HoldsCodiscretely fun s => ∀ v ∈ S.toLeft, cr (A (.inl v)) (B (.inl v)) s = cr (B (.inl v)) (A (.inl v)) s :=
    fun z => (eventually_all_finset _).2 fun v _ => cr_symm_of_sup_eq (H.laws _ _) (e' v) z
  refine ((k.and k1).and (holdsCodiscretely_prod_ne_zero S.toLeft (fun v => cr (B (.inl v)) (A (.inl v)))
    fun v _ => holdsCodiscretely_cr_ne_zero (H.laws _ _) _ _)).mono fun s h => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [c5 fun v => cr (A v) (B v) s, c5 fun v => cr (B v) (A v) s, Finset.prod_congr rfl h2] at h1
  exact mul_left_cancel₀ h3 h1

theorem differentiable_cr {l : Loc} (H : l.Laws) (a b : l.Par) : Differentiable ℂ (cr a b) :=
  ((H.diff_eps a).1.mul (H.diff_L a).1).mul
    ((H.diff_L _).1.comp ((differentiable_const 1).sub differentiable_id))

theorem ord_gam (H : Hyp W) {φ ψ : W.Fam K}
    (a : ∀ μ : W.Cusp K, W.rank μ = 1 → HasMeromorphicFunctionalEq (tensorFamily₂ φ (W.par μ)))
    (b : ∀ μ : W.Cusp K, W.rank μ = 1 → HasMeromorphicFunctionalEq (tensorFamily₂ ψ (W.par μ)))
    (e : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, φ (.inl v) = ψ (.inl v))
    (e' : ∀ v : TotallyRealFieldFinitePlace K, sup (φ (.inl v)) = sup (ψ (.inl v))) (v₀ j y) :
    meromorphicOrderAt (DirichletSeriesPositivity.gam (toRealWeilRep (reP φ v₀)) j) y
      = meromorphicOrderAt (DirichletSeriesPositivity.gam (toRealWeilRep (reP ψ v₀)) j) y := by
  classical
  obtain ⟨Λ, h1, h2⟩ := H.af.hecke K
  obtain ⟨t, ht, h3⟩ := avoid' Λ h1 v₀
    (fun v => ((reP φ v + reP ψ v).map fun a => -y.im - imR a.1).toFinset) fun _ => Finset.finite_toSet _
  obtain ⟨μ, r, hμ⟩ := h2 t ht fun _ => j
  have law := H.lf.laws K
  have k := cmp_inf H.lf (a μ r) (b μ r) (e.mono fun v h => by simp [tensorFamily₂, h])
    fun v => by simp only [tensorFamily₂, (law _).supTensor, e' v]
  set A := tensorFamily₂ φ (W.par μ)
  set B := tensorFamily₂ ψ (W.par μ)
  set x : ℂ := y - t v₀ * Complex.I
  let U : W.Fam K → W.Fam K → ℂ → ℂ := fun A B s =>
    parameterEpsilon (A (.inr v₀)) s * ∏ v ∈ Finset.univ.erase v₀, cr (A (.inr v)) (B (.inr v)) s
  have dU : ∀ A B, AnalyticAt ℂ (U A B) x := fun A B =>
    (((law _).diff_eps _).1.mul
      (Differentiable.fun_finsetProd fun v _ => differentiable_cr (law _) _ _)).analyticAt x
  have nz : ∀ v ≠ v₀, ∀ χ : W.Fam K, reP χ v ≤ reP φ v + reP ψ v →
      ParameterLFactorInv (tensorFamily₂ χ (W.par μ) (.inr v)) x ≠ 0 ∧
      ParameterLFactorInv (dualP (tensorFamily₂ χ (W.par μ) (.inr v))) (1 - x) ≠ 0 := fun v hv χ hχ => by
    have := parameterLFactorInv_re H.lf (dualFamily₂ (tensorFamily₂ χ (W.par μ))) v (1 - x)
    rw [dualFamily₂] at this
    rw [this, parameterLFactorInv_re H.lf, realParameter_dual H.lf, realParameter_tensor_character H.lf _ _ (hμ v)]
    refine LR_ne fun a ha c => h3 v hv ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
    refine ⟨a, Multiset.mem_of_le hχ ha, ?_⟩
    simp [x] at c; linarith
  have g : ∀ χ : W.Fam K, ∀ s, DirichletSeriesPositivity.gam (toRealWeilRep (reP χ v₀)) j (s + t v₀ * Complex.I)
      = ParameterLFactorInv (tensorFamily₂ χ (W.par μ) (.inr v₀)) s
        / ParameterLFactorInv (dualP (tensorFamily₂ χ (W.par μ) (.inr v₀))) (1 - s) := fun χ s => by
    have := parameterLFactorInv_re H.lf (dualFamily₂ (tensorFamily₂ χ (W.par μ))) v₀ (1 - s)
    rw [dualFamily₂] at this
    rw [this, parameterLFactorInv_re H.lf, realParameter_dual H.lf, realParameter_tensor_character H.lf _ _ (hμ v₀), gam_eq]
  have key : (U A B • fun s => DirichletSeriesPositivity.gam (toRealWeilRep (reP φ v₀)) j (s + t v₀ * Complex.I)) =ᶠ[𝓝[≠] x]
      U B A • fun s => DirichletSeriesPositivity.gam (toRealWeilRep (reP ψ v₀)) j (s + t v₀ * Complex.I) := by
    filter_upwards [k x, holdsCodiscretely_one_sub_ne_zero ((law _).diff_L (dualP (A (.inr v₀)))).1 ((law _).diff_L _).2 x,
      holdsCodiscretely_one_sub_ne_zero ((law _).diff_L (dualP (B (.inr v₀)))).1 ((law _).diff_L _).2 x] with s h d1 d2
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)] at h
    simp only [Pi.smul_apply', smul_eq_mul, g, U]
    rw [cr, cr] at h
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff d1 d2]
    linear_combination h
  have n1 : U A B x ≠ 0 := mul_ne_zero (((law _).diff_eps _).2 _) (Finset.prod_ne_zero_iff.2
    fun v hv => mul_ne_zero (mul_ne_zero (((law _).diff_eps _).2 _)
      (nz v (Finset.ne_of_mem_erase hv) φ le_self_add).1) (nz v (Finset.ne_of_mem_erase hv) ψ le_add_self).2)
  have n2 : U B A x ≠ 0 := mul_ne_zero (((law _).diff_eps _).2 _) (Finset.prod_ne_zero_iff.2
    fun v hv => mul_ne_zero (mul_ne_zero (((law _).diff_eps _).2 _)
      (nz v (Finset.ne_of_mem_erase hv) ψ le_add_self).1) (nz v (Finset.ne_of_mem_erase hv) φ le_self_add).2)
  have := meromorphicOrderAt_congr key
  rw [meromorphicOrderAt_smul_of_ne_zero (dU _ _) n1, meromorphicOrderAt_smul_of_ne_zero (dU _ _) n2]
    at this
  have c := fun f : ℂ → ℂ => meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := f)
    (x := x) (c := t v₀ * Complex.I)
  simp only [x, sub_add_cancel] at c
  rw [← c, ← c]
  exact this

theorem eventually_unramified_isobaricParameter (H : AutFacts W) (S : W.IsobaricSumRealShifts K) :
    ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (isobaricParameter S (.inl v)) := by
  induction S using Multiset.induction_on with
  | empty => exact .of_forall fun v => by simp [isobaricParameter, Unr]
  | cons p S ih =>
    filter_upwards [ih, H.par_unr p.1] with v a b
    rw [isobaricParameter_cons]; exact unr_add.2 ⟨unr_shift.2 b, a⟩

theorem isobaricParameterComparison_holds (H : Hyp W) : IsobaricParameterComparison W := by
  intro K n b φ S D e a v
  have law := H.lf.laws K
  have := DirichletSeriesPositivity.lemma102 (toRealWeilRep (reP (isobaricParameter S) v)) (toRealWeilRep (reP φ v)) (ord_gam H (fun μ _ => by
      rw [show tensorFamily₂ (isobaricParameter S) (W.par μ) = tensorFamily₂ (W.par μ) (isobaricParameter S) by
        ext1 v; exact (law _).tensorComm₂ _ _]
      exact hasMeromorphicFunctionalEq_tensor_isobaricParameter H _ _ fun p _ => (H.af.rankinSelberg_functionalEq _ _).1) a (by
      filter_upwards [eventually_unramified_isobaricParameter H.af S, D.2.1] with v h1 h2
      rw [← (law _).sup_unr h1, e, (law _).sup_unr h2]) e v)
  refine ⟨this.1, fun u s => ?_⟩
  have k : ∀ χ : W.Fam K, Small (χ (.inr v)) → DirichletSeriesPositivity.SmallExp (toRealWeilRep (reP χ v)) := fun χ h =>
    smallExp fun a ha => by obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha; exact h c hc
  exact Multiset.map_injective (f := fun a : (W.loc K (.inr v)).Irr × ℝ => (W.re v a.1, a.2))
    (fun a b h => Prod.ext ((W.re v).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (toRealWeilRep_inj (this.2 (k _ (small_isobaricParameter_of_unitary H.af u _)) (k _ s)))
end SymmetricPowerDeduction
end
section
namespace SymmetricPowerDeduction
end SymmetricPowerDeduction
end
