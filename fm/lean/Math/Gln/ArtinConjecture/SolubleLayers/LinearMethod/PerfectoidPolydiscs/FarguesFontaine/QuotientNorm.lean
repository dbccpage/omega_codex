import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.Defs
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}
  {P : Per U r} {t a b δ l : ℝ} {u v w y ξ : P.B} {x z : T} {j : ℕ}
namespace Per

theorem pi_pos (U : Unif p K) : 0 < ‖U.π‖ := norm_pos_iff.2 U.ne
theorem N_smul (k : K) : P.N t (k • w) = ‖k‖ * P.N t w := by rw [Algebra.smul_def, map_mul, P.N_const]
theorem gaussNorm_add_le₂ (h : P.N t u ≤ δ) (k : P.N t v ≤ δ) : P.N t (u + v) ≤ δ := (P.N_add t u v).trans (max_le h k)
theorem gaussNorm_sub_le (h : P.N t u ≤ δ) (k : P.N t v ≤ δ) : P.N t (u - v) ≤ δ := by rw [sub_eq_add_neg]; exact gaussNorm_add_le₂ h (by simpa)
theorem gaussNorm_sub_le_symm (h : P.N t (u - v) ≤ δ) : P.N t (v - u) ≤ δ := by rwa [AbsoluteValue.map_sub]
theorem ntr (h : P.N t (u - v) ≤ δ) (k : P.N t (v - w) ≤ δ) : P.N t (u - w) ≤ δ := by simpa using gaussNorm_add_le₂ h k
theorem nle (h : P.N t (u - v) ≤ δ) (k : P.N t v ≤ δ) : P.N t u ≤ δ := by simpa using gaussNorm_add_le₂ h k
theorem gaussNorm_le_of_eq (h : P.N t u ≤ δ) (e : v = u) : P.N t v ≤ δ := e ▸ h
theorem gaussNorm_sum_le₂ {I : Type} {s : Finset I} {f : I → P.B} (h0 : 0 ≤ δ) (h : ∀ i ∈ s, P.N t (f i) ≤ δ) : P.N t (∑ i ∈ s, f i) ≤ δ :=
  Finset.sum_induction _ (P.N t · ≤ δ) (fun _ _ => gaussNorm_add_le₂) (by simpa) h
theorem gaussNorm_add_lt (h : P.N t u < δ) (k : P.N t v < δ) : P.N t (u + v) < δ := (P.N_add t u v).trans_lt (max_lt h k)
theorem norm_sub_lt_of_lt_of_lt (h : P.N t (u - v) < δ) (k : P.N t (v - w) < δ) : P.N t (u - w) < δ := by simpa using gaussNorm_add_lt h k
theorem nsum' {I : Type} {s : Finset I} {f : I → P.B} (h0 : 0 < δ) (h : ∀ i ∈ s, P.N t (f i) < δ) : P.N t (∑ i ∈ s, f i) < δ :=
  Finset.sum_induction _ (P.N t · < δ) (fun _ _ => gaussNorm_add_lt) (by simpa) h
theorem neq (h : P.N t (u - v) < P.N t v) : P.N t u = P.N t v :=
  (nle h.le le_rfl).eq_of_not_lt fun k => by rw [AbsoluteValue.map_sub] at h; simpa using gaussNorm_add_lt h k

theorem gaussNorm_teichmuller_le_iff : P.N t (P.tm x) ≤ P.N t (P.tm z) ↔ ‖x‖ ≤ ‖z‖ := by
  rw [P.NormTeichmuller, P.NormTeichmuller, Real.rpow_le_rpow_iff] <;> positivity
theorem isUnit_teichmuller (h : x ≠ 0) : IsUnit (P.tm x) := h.isUnit.map P.tm
theorem mon_unit {k : K} (h : k • P.tm x ≠ 0) : IsUnit (k • P.tm x) := by
  rw [Algebra.smul_def]; exact ((left_ne_zero_of_smul h).isUnit.map _).mul (isUnit_teichmuller fun e => h (by simp [e]))

theorem norm_smul_teichmuller_add_sub_le {k : K} (h : P.N t (k • P.tm x) ≤ δ) (h' : P.N t (k • P.tm z) ≤ δ) :
    P.N t (k • P.tm (x + z) - (k • P.tm x + k • P.tm z)) ≤ ‖U.π‖ * δ := by
  rw [← sub_sub, ← smul_sub, ← smul_sub]; rw [N_smul] at *
  grw [P.teichmullerAdd, mul_left_comm, mul_max_of_nonneg _ _ (norm_nonneg k), max_le h h']

theorem norm_smul_teichmuller_sub_sub_le {k : K} (h : P.N t (k • P.tm x) ≤ δ) (h' : P.N t (k • P.tm z) ≤ δ) :
    P.N t (k • P.tm (x - z) - (k • P.tm x - k • P.tm z)) ≤ ‖U.π‖ * δ := by
  have n : P.N t (k • P.tm (-z)) ≤ δ := by simpa [N_smul, P.NormTeichmuller] using h'
  have := nle ((norm_smul_teichmuller_add_sub_le h n).trans (mul_le_of_le_one_left (le_trans (by simp) h) U.lt.le)) (gaussNorm_add_le₂ h n)
  exact gaussNorm_le_of_eq (gaussNorm_sub_le_symm (norm_smul_teichmuller_add_sub_le this h')) (by rw [← sub_eq_add_neg, sub_add_cancel]; ring)

theorem gaussNorm_teichmuller_sum_sub_le {I : Type} {s : Finset I} {c : I → T} (h0 : 0 ≤ δ) (h : ∀ i ∈ s, P.N t (P.tm (c i)) ≤ δ) :
    P.N t (P.tm (∑ i ∈ s, c i) - ∑ i ∈ s, P.tm (c i)) ≤ ‖U.π‖ * δ := by
  induction s using Finset.cons_induction with
  | empty => simp; positivity
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    have := nle ((ih h.2).trans (mul_le_of_le_one_left h0 U.lt.le)) (gaussNorm_sum_le₂ h0 h.2)
    exact gaussNorm_le_of_eq (gaussNorm_add_le₂ (ih h.2) ((P.teichmullerAdd t _ _).trans (mul_le_mul_of_nonneg_left (max_le h.1 this) (norm_nonneg _))))
      (by simp only [Finset.sum_cons]; ring)

def Sim (t l : ℝ) (u v : P.B) : Prop := P.N t (u - v) ≤ l * P.N t v

theorem Sim.refl (h : 0 ≤ l) (u : P.B) : Sim t l u u := by rw [Sim, sub_self, map_zero]; exact mul_nonneg h (by simp)
theorem Sim.lt (h : Sim t l u v) (l1 : l < 1) (v0 : v ≠ 0) : P.N t (u - v) < P.N t v :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (by simpa) l1)
theorem Sim.eq (h : Sim t l u v) (l1 : l < 1) : P.N t u = P.N t v := by
  obtain rfl | v0 := eq_or_ne v 0
  exacts [by simpa [Sim] using h, neq (h.lt l1 v0)]
theorem Sim.symm (h : Sim t l u v) (l1 : l < 1) : Sim t l v u := by rw [Sim, h.eq l1]; exact gaussNorm_sub_le_symm h
theorem Sim.trans (h : Sim t l u v) (k : Sim t l v w) (l1 : l < 1) : Sim t l u w := ntr (by rwa [← k.eq l1]) k
theorem Sim.mul_left (h : Sim t l u v) (w : P.B) : Sim t l (w * u) (w * v) := by
  rw [Sim, ← mul_sub, map_mul, map_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left h (by simp)
theorem Sim.smul (h : Sim t l u v) (k : K) : Sim t l (k • u) (k • v) := by simp only [Algebra.smul_def]; exact h.mul_left _
theorem Sim.mul (h : Sim t l u v) (k : Sim t l w y) (l1 : l < 1) : Sim t l (u * w) (v * y) :=
  (k.mul_left u).trans (by simpa only [mul_comm y] using h.mul_left y) l1
theorem Sim.pow (h : Sim t l u v) (l0 : 0 ≤ l) (l1 : l < 1) : ∀ n : ℕ, Sim t l (u ^ n) (v ^ n)
  | 0 => by simpa [Sim]
  | n + 1 => by simpa only [pow_succ] using (h.pow l0 l1 n).mul h l1
theorem Sim.mono (h : Sim t l u v) (k : l ≤ δ) : Sim t δ u v := le_trans h (mul_le_mul_of_nonneg_right k (by simp))
theorem sim_of_lt (h : P.N t (u - v) < P.N t v) : ∃ l < 1, Sim t l u v :=
  have := lt_of_le_of_lt ((P.N t).nonneg _) h
  ⟨_, (div_lt_one this).2 h, (div_mul_cancel₀ _ this.ne').ge⟩

def Q (t : ℝ) (ξ w : P.B) : ℝ := ⨅ g, P.N t (w - ξ * g)

theorem Q_lt : Q t ξ w < δ ↔ ∃ g, P.N t (w - ξ * g) < δ := ciInf_lt_iff ⟨0, by simp [lowerBounds]⟩
theorem Q_le (g : P.B) : Q t ξ w ≤ P.N t (w - ξ * g) := le_of_forall_gt fun _ h => Q_lt.2 ⟨g, h⟩
theorem Q_nonneg : 0 ≤ Q t ξ w := le_ciInf (by simp)
theorem Q_le_N : Q t ξ w ≤ P.N t w := (Q_le 0).trans (by simp)
theorem Q_dvd (h : ξ ∣ w) : Q t ξ w = 0 := let ⟨g, e⟩ := h; ((Q_le g).trans (by simp [e])).antisymm Q_nonneg
theorem quotientNorm_add_le₂ (h : Q t ξ u ≤ δ) (k : Q t ξ v ≤ δ) : Q t ξ (u + v) ≤ δ := le_of_forall_gt fun _ e =>
  let ⟨f, h⟩ := Q_lt.1 (h.trans_lt e); let ⟨g, k⟩ := Q_lt.1 (k.trans_lt e)
  Q_lt.2 ⟨f + g, by rw [mul_add, add_sub_add_comm]; exact gaussNorm_add_lt h k⟩
theorem quotientNorm_mul_le (h : Q t ξ u ≤ a) (k : Q t ξ v ≤ b) : Q t ξ (u * v) ≤ a * b := by
  refine le_trans ?_ (mul_le_mul h k Q_nonneg (Q_nonneg.trans h))
  refine (le_ciInf fun g => ?_).trans (Real.mul_iInf_of_nonneg Q_nonneg _).ge
  refine (le_ciInf fun f => ?_).trans (Real.iInf_mul_of_nonneg (by simp) _).ge
  rw [← map_mul]; exact (Q_le (f * v + u * g - ξ * f * g)).trans (gaussNorm_le_of_eq le_rfl (by ring))
theorem quotientNorm_neg_le (h : Q t ξ u ≤ δ) : Q t ξ (-u) ≤ δ := by simpa using quotientNorm_mul_le (Q_le_N (w := -1)) h
theorem quotientNorm_sub_le_symm (h : Q t ξ (u - v) ≤ δ) : Q t ξ (v - u) ≤ δ := by simpa using quotientNorm_neg_le h
theorem quotientNorm_sub_le_trans (h : Q t ξ (u - v) ≤ δ) (k : Q t ξ (v - w) ≤ δ) : Q t ξ (u - w) ≤ δ := by simpa using quotientNorm_add_le₂ h k
theorem qle (h : Q t ξ (u - v) ≤ δ) (k : Q t ξ v ≤ δ) : Q t ξ u ≤ δ := by simpa using quotientNorm_add_le₂ h k
theorem quotientNorm_le_of_eq (h : Q t ξ u ≤ δ) (e : v = u) : Q t ξ v ≤ δ := e ▸ h
theorem quotientNorm_le_of_dvd_sub (h : Q t ξ u ≤ δ) (e : ξ ∣ v - u) : Q t ξ v ≤ δ := qle ((Q_dvd e).trans_le (Q_nonneg.trans h)) h
theorem quotientNorm_eq_of_sub_lt (h : Q t ξ (u - v) < Q t ξ v) : Q t ξ u = Q t ξ v :=
  (qle h.le le_rfl).antisymm ((le_max_iff.1 (qle (quotientNorm_sub_le_symm (le_max_left _ _)) (le_max_right _ _))).resolve_left h.not_ge)
theorem quotientNorm_sum_le {I : Type} {s : Finset I} {f : I → P.B} (h0 : 0 ≤ δ) (h : ∀ i ∈ s, Q t ξ (f i) ≤ δ) : Q t ξ (∑ i ∈ s, f i) ≤ δ :=
  Finset.sum_induction _ (Q t ξ · ≤ δ) (fun _ _ => quotientNorm_add_le₂) (by simpa [Q_dvd]) h
theorem Q_mono (h : ξ ∣ y) : Q t ξ w ≤ Q t y w := let ⟨f, e⟩ := h; le_ciInf fun g => by rw [e, mul_assoc]; exact Q_le _
theorem Q_unit (h : IsUnit u) : Q t (u * ξ) = Q t ξ :=
  funext fun _ => (Q_mono (h.mul_left_dvd.2 dvd_rfl)).antisymm (Q_mono (dvd_mul_left _ _))
theorem Q_mul : Q t (u * ξ) (u * w) = P.N t u * Q t ξ w := by
  simp only [Q, Real.mul_iInf_of_nonneg ((P.N t).nonneg u), mul_assoc, ← mul_sub, map_mul]
theorem Q_of_unit (h : Q t ξ 1 = 1) (k : IsUnit u) : Q t ξ u = P.N t u := by
  simpa [Q_unit k, h] using Q_mul (t := t) (u := u) (ξ := ξ) (w := 1)
theorem quotientNorm_teichmuller (h : Q t ξ 1 = 1) : Q t ξ (P.tm x) = P.N t (P.tm x) := by
  obtain rfl | k := eq_or_ne x 0
  exacts [by simp [Q_dvd], Q_of_unit h (isUnit_teichmuller k)]

theorem Sim.Q_le (s : Sim t l y ξ) (l0 : 0 ≤ l) (l1 : l < 1) (h : Q t ξ w ≤ δ) (k : l * P.N t w ≤ δ) : Q t y w ≤ δ := by
  refine le_of_forall_gt fun c e => Q_lt.2 ((Q_lt.1 (h.trans_lt e)).imp fun g h => norm_sub_lt_of_lt_of_lt h ?_)
  have : P.N t (ξ * g) ≤ max (P.N t (w - ξ * g)) (P.N t w) := nle (gaussNorm_sub_le_symm (le_max_left _ _)) (le_max_right _ _)
  grw [gaussNorm_sub_le_symm (s.mul (.refl l0 g) l1), this, mul_max_of_nonneg _ _ l0]
  exact max_lt ((mul_le_of_le_one_left (by simp) l1.le).trans_lt h) (k.trans_lt e)

theorem Sim.Q_eq (s : Sim t l y ξ) (l0 : 0 ≤ l) (l1 : l < 1) (h : Q t ξ w = P.N t w) : Q t y w = P.N t w := by
  have := (s.symm l1).Q_le (w := w) l0 l1 (le_max_left _ _) (le_max_right _ _)
  exact Q_le_N.eq_of_not_lt fun k => (h ▸ this).not_gt (max_lt k (mul_lt_of_lt_one_left (Q_nonneg.trans_lt k) l1))

structure Gen (t l : ℝ) (ξ : P.B) : Prop where
  le : ‖U.π‖ ≤ l
  lt : l < 1
  one : Q t ξ 1 = 1
  gen : ∀ w, ∃ c, Q t ξ (w - P.tm c) ≤ l * P.N t w

theorem Gen.pos (h : Gen t l ξ) : 0 < l := (pi_pos U).trans_le h.le

theorem Gen.gaussNorm_teichmuller_le_of_quotientNorm_le (h : Gen t l ξ) (k : Q t ξ (w - P.tm x) ≤ l * P.N t w) : P.N t (P.tm x) ≤ P.N t w :=
  (quotientNorm_teichmuller h.one).ge.trans (qle (quotientNorm_sub_le_symm (k.trans (mul_le_of_le_one_left (by simp) h.lt.le))) Q_le_N)

theorem Gen.digit (h : Gen t l ξ) (w) : ∃ c, Q t ξ (w - P.tm c) ≤ l * Q t ξ w ∧ P.N t (P.tm c) = Q t ξ w := by
  obtain e | w0 := (Q_nonneg (t := t) (ξ := ξ) (w := w)).eq_or_lt
  · exact ⟨0, by simp [← e]⟩
  have G g : ∃ c, Q t ξ (w - P.tm c) ≤ l * P.N t (w - ξ * g) := (h.gen _).imp fun c k => quotientNorm_le_of_dvd_sub k ⟨g, by ring⟩
  have E {c} (k : Q t ξ (w - P.tm c) < Q t ξ w) := (quotientNorm_teichmuller h.one).symm.trans (quotientNorm_eq_of_sub_lt ((quotientNorm_sub_le_symm le_rfl).trans_lt k))
  obtain ⟨g, k⟩ := Q_lt.1 ((lt_div_iff₀' h.pos).2 (mul_lt_of_lt_one_left w0 h.lt))
  obtain ⟨c, e⟩ := G g
  have k := e.trans_lt ((lt_div_iff₀' h.pos).1 k)
  obtain ⟨g, hg⟩ := Q_lt.1 k
  obtain ⟨c, e⟩ := G g
  rw [sub_right_comm] at hg
  have e := e.trans (mul_le_mul_of_nonneg_left (nle hg.le (E k).le) h.pos.le)
  exact ⟨c, e, E (e.trans_lt (mul_lt_of_lt_one_left w0 h.lt))⟩

theorem q_near (l1 : l < 1) (h : Q t ξ (u - v) ≤ l * a) (k : Q t ξ (w - y) ≤ l * b) (hv : P.N t v ≤ a) (hy : P.N t y ≤ b) :
    Q t ξ (u * w - v * y) ≤ l * (a * b) :=
  quotientNorm_le_of_eq (quotientNorm_add_le₂ ((quotientNorm_mul_le h (qle (k.trans (mul_le_of_le_one_left (le_trans (by simp) hy) l1.le)) (Q_le_N.trans hy))).trans_eq (mul_assoc _ _ _))
    ((quotientNorm_mul_le (Q_le_N.trans hv) k).trans_eq (mul_left_comm _ _ _))) (by ring)

def Gen.abs (h : Gen t l ξ) : MulRingSeminorm P.B where
  toFun := Q t ξ
  map_zero' := Q_dvd (dvd_zero _)
  add_le' _ _ := quotientNorm_add_le₂ (le_add_of_nonneg_right Q_nonneg) (le_add_of_nonneg_left Q_nonneg)
  neg' u := (quotientNorm_neg_le le_rfl).antisymm (quotientNorm_le_of_eq (quotientNorm_neg_le le_rfl) (neg_neg u).symm)
  map_one' := h.one
  map_mul' u v := (quotientNorm_mul_le le_rfl le_rfl).eq_of_not_lt fun lt => by
    obtain ⟨⟨c, k, e⟩, c', k', e'⟩ := And.intro (h.digit u) (h.digit v)
    have E : Q t ξ (P.tm c * P.tm c') = Q t ξ u * Q t ξ v := by rw [← map_mul, quotientNorm_teichmuller h.one, map_mul, map_mul, e, e']
    exact lt.ne ((quotientNorm_eq_of_sub_lt ((q_near h.lt k k' e.le e'.le).trans_lt 
      ((mul_lt_of_lt_one_left (Q_nonneg.trans_lt lt) h.lt).trans_eq E.symm))).trans E)

open Polynomial in
theorem exists_root [IsAlgClosed T] {I : Type} (s : Finset I) (c : I → T) (n : I → ℕ) (inj : Set.InjOn n s) (n0 : ∀ i, n i ≠ 0)
    {o} (ho : o ∈ s) (c0 : c o ≠ 0) (x : T) : ∃ z, ∑ i ∈ s, c i * z ^ n i = x ∧ ∀ i ∈ s, ‖c i * z ^ n i‖ ≤ ‖x‖ := by
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ i ∈ s, monomial (n i) (c i) - Polynomial.C x := ⟨_, rfl⟩
  have co (i) (hi : i ∈ s) : F.coeff (n i) = c i := by
    rw [hF, coeff_sub, finset_sum_coeff, Finset.sum_eq_single_of_mem i hi fun j hj e => by simp [coeff_monomial, inj.ne hj hi e]]
    simp [coeff_C, n0]
  have sp := (IsAlgClosed.splits F).eq_prod_roots
  obtain ⟨z, hz, min⟩ := Multiset.exists_min_image (s := F.roots) norm fun e => c0 (by rw [← co o ho, sp, e]; simp [coeff_C, n0])
  have key : ∀ m, ‖F.coeff m * z ^ m‖ ≤ ‖F.coeff 0‖ := by
    rw [sp]
    generalize F.roots = S at min
    induction S using Multiset.induction with
    | empty => rintro (_ | m) <;> simp
    | cons y S ih =>
      rw [Multiset.forall_mem_cons] at min
      rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
      generalize Polynomial.C F.leadingCoeff * _ = G at ih
      rintro (_ | m); · simp
      rw [show coeff ((X - Polynomial.C y) * G : T[X]) (m + 1) * z ^ (m + 1) = z * (G.coeff m * z ^ m) + -y * (G.coeff (m + 1) * z ^ (m + 1)) by
        simp [sub_mul]; ring]
      exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_mul_le_of_le min.1 (ih min.2 _))
        (norm_mul_le_of_le (norm_neg y).le (ih min.2 _)))).trans (by simp)
  exact ⟨z, by simpa [hF, eval_finset_sum, sub_eq_zero] using isRoot_of_mem_roots hz,
    fun i hi => co i hi ▸ (key _).trans (by simp [hF, coeff_monomial, n0])⟩

theorem Gen.step [IsAlgClosed T] (h : Gen t a ξ) (al : a < l) (l1 : l < 1) (hξ : P.N t ξ = 1) (hw : P.N t w = 1) {m : ℕ}
    (ord : Q t (ξ ^ m) w = 1) (b0 : 0 < b) (bl : b ≤ l) (small : Q t ξ w ≤ b ^ m) :
    ∃ γ, P.N t γ ≤ b ∧ ∀ y, Q t y (ξ - γ) ≤ l * P.N t γ → Q t y w ≤ l * b ^ m := by
  have l0 := h.pos.trans al
  have m0 : m ≠ 0 := fun e => by simp [e, Q_dvd] at ord
  have b1 : b ^ m < 1 := pow_lt_one₀ b0.le (bl.trans_lt l1) m0
  obtain ⟨g, c, g0, ec, E⟩ : ∃ (g : ℕ → P.B) (c : ℕ → T), g 0 = w ∧ (∀ n, P.N t (P.tm (c n)) = Q t ξ (g n)) ∧
      ∀ n, P.N t (g n - ξ * g (n + 1) - P.tm (c n)) ≤ l * max (P.N t (P.tm (c n))) (b ^ m) := by
    choose c k e using h.digit
    choose g E using fun w => Q_lt.1 ((k w).trans_lt (mul_lt_mul_of_nonneg_of_pos al
      ((e w).ge.trans (le_max_left _ (b ^ m))) h.pos.le (by positivity)))
    exact ⟨fun n => n.rec w fun _ => g, _, rfl, fun n => e _, fun n => gaussNorm_le_of_eq (E _).le (sub_right_comm _ _ _)⟩
  have B n := nle ((E n).trans (mul_le_of_le_one_left (by positivity) l1.le)) (le_max_left _ _)
  have g1 n : P.N t (g n) ≤ 1 := by
    induction n with
    | zero => rw [g0, hw]
    | succ n ih => simpa [hξ] using gaussNorm_sub_le ih ((B n).trans (max_le ((ec n).trans_le (Q_le_N.trans ih)) b1.le))
  have S n : w - ξ ^ n * g n = ∑ i ∈ .range n, (g i - ξ * g (i + 1)) * ξ ^ i := by
    induction n with
    | zero => simp [g0]
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  rw [← g0, ← ec] at small
  obtain ⟨_ | o, om, ho⟩ : ∃ o < m, 1 ≤ P.N t (P.tm (c o)) := by
    by_contra! k
    refine ((Q_le (g m)).trans_lt ?_).ne ord
    rw [S]; exact nsum' one_pos fun i hi => by simpa [hξ] using (B i).trans_lt (max_lt (k i (by simpa using hi)) b1)
  · linarith
  obtain ⟨z, ez, bz⟩ := exists_root (.range m) (fun i => c (i + 1)) (· + 1) Nat.succ_injective.injOn (by simp) (o := o)
    (by simp; omega) (fun e => by norm_num [e] at ho) (-c 0)
  have bz : ∀ i ∈ Finset.range (m + 1), P.N t (P.tm (c i * z ^ i)) ≤ b ^ m := by
    rintro (_ | i) hi
    exacts [by simpa, (Per.gaussNorm_teichmuller_le_iff.2 ((bz i (by simpa using hi)).trans (norm_neg _).le)).trans small]
  have k := bz (o + 1) (by simp; omega)
  simp only [map_mul, map_pow] at k
  have k := (le_mul_of_one_le_left (by simp) ho).trans k
  have z1 : P.N t (P.tm z) ≤ 1 := (pow_le_one_iff_of_nonneg (by simp) (by simp)).1 (k.trans b1.le)
  have zb := le_of_pow_le_pow_left₀ m0 b0.le ((pow_le_pow_of_le_one (by simp) z1 om.le).trans k)
  refine ⟨_, zb, fun y hy => ?_⟩
  have pw (n : ℕ) : Q t y (ξ ^ n - P.tm z ^ n) ≤ l * P.N t (P.tm z) ^ n := by
    induction n with
    | zero => simp [Q_dvd, l0.le]
    | succ n ih => simpa only [pow_succ] using q_near l1 ih hy (by simp) le_rfl
  have Z := gaussNorm_sub_le_symm (gaussNorm_teichmuller_sum_sub_le (by positivity) bz)
  rw [show ∑ i ∈ .range (m + 1), c i * z ^ i = 0 by simp [Finset.sum_range_succ', ez], map_zero, sub_zero] at Z
  refine qle (v := ξ ^ (m + 1) * g (m + 1)) (qle ?_ (Q_le_N.trans (Z.trans (by gcongr; exact h.le.trans al.le)))) ?_
  · rw [S, ← Finset.sum_sub_distrib]
    refine quotientNorm_sum_le (by positivity) fun i hi => ?_
    grw [map_mul, map_pow, q_near l1 (Q_le_N.trans (E i)) (pw i) (le_max_left _ _) (by simp), max_mul_of_nonneg _ _ (by simp)]
    gcongr
    exact max_le (by simpa using bz i hi) (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by simp) z1))
  · grw [quotientNorm_mul_le (qle ((pw _).trans (mul_le_of_le_one_left (by simp) l1.le)) (Q_le_N.trans (by simp))) (Q_le_N.trans (g1 _)),
      pow_le_pow_left₀ (by simp) zb, mul_one, pow_succ']
    gcongr

end Per
end ArtinSoluble.L.BerkovichSpaces.Far
