import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SaturatedSubgroupLinearForm
variable {n : ℕ}

def cq (w : W n) : Fin n → ℚ := fun i => (w i : ℚ)

theorem span_mem (S : AddSubgroup (W n)) {x : Fin n → ℚ}
    (hx : x ∈ Submodule.span ℚ (cq '' (S : Set (W n)))) :
    ∃ m : ℕ, 0 < m ∧ ∃ β ∈ S, (m : ℚ) • x = cq β := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨β, hβ, rfl⟩ := h
    exact ⟨1, one_pos, β, hβ, by simp⟩
  | zero => exact ⟨1, one_pos, 0, S.zero_mem, by ext; simp [cq]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, β, hβ, e⟩ := hx
    obtain ⟨m', hm', β', hβ', e'⟩ := hy
    refine ⟨m * m', Nat.mul_pos hm hm', m' • β + m • β',
      S.add_mem (S.nsmul_mem hβ _) (S.nsmul_mem hβ' _), ?_⟩
    ext i
    have h1 := congrFun e i
    have h2 := congrFun e' i
    simp only [cq, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1 h2 ⊢
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination (m' : ℚ) * h1 + (m : ℚ) * h2
  | smul q x _ hx =>
    obtain ⟨m, hm, β, hβ, e⟩ := hx
    refine ⟨q.den * m, Nat.mul_pos q.den_pos hm, q.num • β, S.zsmul_mem hβ _, ?_⟩
    ext i
    have h1 := congrFun e i
    have hq : q * q.den = q.num := Rat.mul_den_eq_num q
    simp only [cq, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    push_cast
    linear_combination (q.den * q) * h1 + (β i : ℚ) * hq

theorem sep (S : AddSubgroup (W n)) (hsat : ∀ (m : ℕ) (β : W n), 0 < m → m • β ∈ S → β ∈ S)
    (E : Finset (W n)) (hE : ∀ e ∈ E, e ∉ S) :
    ∃ a : Fin n → ℤ, (∀ w ∈ S, ∑ i, w i * a i = 0) ∧ ∀ e ∈ E, ∑ i, e i * a i ≠ 0 := by
  set V := Submodule.span ℚ (cq '' (S : Set (W n))) with hV
  have hne : ∀ e : E, V.mkQ (cq e.1) ≠ 0 := by
    intro e h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨m, hm, β, hβ, he⟩ := span_mem S h
    refine hE e.1 e.2 (hsat m _ hm ?_)
    have : m • e.1 = β := by
      ext i
      have := congrFun he i
      simp only [cq, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.smul_apply, nsmul_eq_mul]
      exact_mod_cast this
    rwa [this]
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun e : E => V.mkQ (cq e.1)) hne
  let g : (Fin n → ℚ) →ₗ[ℚ] ℚ := f ∘ₗ V.mkQ
  let c : Fin n → ℚ := fun i => g fun j => if i = j then 1 else 0
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose a ha using hD
  have hD0 : ((D : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero D.2
  have key : ∀ w : W n, ((∑ i, w i * a i : ℤ) : ℚ) = (D : ℤ) * g (cq w) := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ g (cq w), Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (a i : ℚ) = (D : ℤ) * c i := by
      have := ha i
      simpa [Submonoid.smul_def, zsmul_eq_mul] using this
    change (w i : ℚ) * (a i : ℚ) = _ * ((w i : ℚ) * c i)
    rw [h]; ring
  refine ⟨a, fun w hw => ?_, fun e he h => ?_⟩
  · have h0 : g (cq w) = 0 := by
      show f (V.mkQ (cq w)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).2
        (Submodule.subset_span ⟨w, hw, rfl⟩), map_zero]
    have := key w
    rw [h0, mul_zero] at this
    exact_mod_cast this
  · have := key e
    rw [h] at this
    have h2 : g (cq e) ≠ 0 := hf ⟨e, he⟩
    exact (mul_ne_zero hD0 h2) (by simpa using this.symm)

end SaturatedSubgroupLinearForm
end SchurFunctorLifts
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.LatticeTopTermCongruence
variable {n : ℕ}

theorem sg_congr₂ (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) : ∀ (k l : ℕ) (M M' : ℕ → ℤ),
    (∀ q, l ≤ q → q < l + k → M q = M' q) → t.sg c k l M = t.sg c k l M'
  | 0, _, _, _, _ => rfl
  | k + 1, l, M, M', h => by
    show (t.S l).rep (t.sg c k (l + 1) M) (M l) = (t.S l).rep (t.sg c k (l + 1) M') (M' l)
    rw [sg_congr₂ t c k (l + 1) M M' (fun q h1 h2 => h q (by omega) (by omega)), h l le_rfl (by omega)]

theorem wt_cg (t : LevelTower₂ n) (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q, l ≤ q → q < l + k → M q = M' q) :
    t.wt k l M = t.wt k l M' := by
  unfold LevelTower₂.wt
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_Ico] at hq
  rw [h q hq.1 hq.2]

theorem wt_add (t : LevelTower₂ n) (k k' l : ℕ) (M : ℕ → ℤ) :
    t.wt (k + k') l M = t.wt k l M + t.wt k' (l + k) M := by
  unfold LevelTower₂.wt
  rw [Finset.sum_Ico_consecutive _ (by omega) (by omega), Nat.add_assoc]

theorem wt_sub (t : LevelTower₂ n) (k l : ℕ) (M M' : ℕ → ℤ) :
    t.wt k l (M - M') = t.wt k l M - t.wt k l M' := by
  unfold LevelTower₂.wt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [sub_smul]

theorem wt_succ (t : LevelTower₂ n) (k l : ℕ) (M : ℕ → ℤ) :
    t.wt (k + 1) l M = M l • er (t.x l) + t.wt k (l + 1) M := by
  unfold LevelTower₂.wt
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [show l + (k + 1) = l + 1 + k by omega]

theorem sg_eq_s_add (t : LevelTower₂ n) (m kt : ℕ) (M0 : ℕ → ℤ) : ∀ (k l : ℕ) (M : ℕ → ℤ), l + k + kt = m →
    (∀ q, l + k ≤ q → M q = M0 q) → t.sg (fun l' => t.s (m - l') l' M0) k l M = t.s (k + kt) l M
  | 0, l, M, hm, h => by
    show t.s (m - l) l M0 = t.s (0 + kt) l M
    rw [show m - l = kt by omega, Nat.zero_add]
    exact sg_congr₂ t _ kt l M0 M fun q h1 _ => (h q (by omega)).symm
  | k + 1, l, M, hm, h => by
    rw [show k + 1 + kt = (k + kt) + 1 by omega]
    show (t.S l).rep (t.sg _ k (l + 1) M) (M l) = (t.S l).rep (t.s (k + kt) (l + 1) M) (M l)
    rw [sg_eq_s_add t m kt M0 k (l + 1) M (by omega) fun q hq => h q (by omega)]

theorem I_succ (t : LevelTower₂ n) {m l : ℕ} (hU : t.Up m) (hl : l < m) :
    (t.L (l + 1)).I = (t.L l).I.erase (t.x l) := (hU l hl).1.I'

theorem x_notin (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m) (q : ℕ) : ∀ r, q < r → r ≤ m → t.x q ∉ (t.L r).I := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro hm
    rw [I_succ t hU (by omega)]
    simp
  | succ r hr ih =>
    intro hm hx
    rw [I_succ t hU (by omega)] at hx
    exact ih (by omega) (Finset.mem_of_mem_erase hx)

theorem x_inj (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m) {q q' : ℕ} (hq : q < m) (hq' : q' < m)
    (h : t.x q = t.x q') : q = q' := by
  rcases lt_trichotomy q q' with hlt | he | hlt
  · exact absurd (h ▸ (hU q' hq').1.xI) (x_notin t hU q q' hlt hq'.le)
  · exact he
  · exact absurd (h ▸ (hU q hq).1.xI) (x_notin t hU q' q hlt hq.le)

theorem wt_x (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m) (k l : ℕ) (hk : l + k ≤ m) (M : ℕ → ℤ) {q : ℕ} (hq : q < m) :
    t.wt k l M (t.x q) = if l ≤ q ∧ q < l + k then M q else 0 := by
  unfold LevelTower₂.wt
  rw [Finset.sum_apply]
  have hterm : ∀ r ∈ Finset.Ico l (l + k), (M r • er (t.x r)) (t.x q) = if r = q then M q else 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    by_cases hrq : r = q
    · subst hrq
      simp [er]
    · have : t.x q ≠ t.x r := fun h => hrq (x_inj t hU hq (by omega) h).symm
      simp [er, this, hrq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_Ico]

theorem bt_cast_eq_coeff (L : Lv0 n) (a : L.B) (d : W n) : (L.bt a d : ℤ) = (L.β (L.𝓑.b a)).coeff d :=
  Int.toNat_of_nonneg ((L.βn a).1 d)

theorem bt_le_convolution (hB : LevelHeightBasicFacts) (L : Lv0 n) (x : Fin n) (a c e : L.B) (h : 0 < L.N a c e) (D : W n) :
    L.bt e D ≤ ∑ v ∈ (L.β (L.𝓑.b c)).coeff.support, L.bt a (D - v) * L.bt c v := by
  have h3 := (hB n L x).2.2.1 a c D
  have he : e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    simp [Lv0.N, h0] at h
  have h1 : (L.N a c e : ℤ) * L.bt e D ≤ (L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff D := by
    rw [← h3]
    exact Finset.single_le_sum (f := fun e' => (L.N a c e' : ℤ) * L.bt e' D)
      (fun _ _ => by positivity) he
  have h2 : (L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff D =
      ∑ v ∈ (L.β (L.𝓑.b c)).coeff.support, (L.bt a (D - v) : ℤ) * L.bt c v := by
    rw [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [bt_cast_eq_coeff, bt_cast_eq_coeff, sub_eq_add_neg]
  have h4 : (L.bt e D : ℤ) ≤ (L.N a c e : ℤ) * L.bt e D := by
    have : (1 : ℤ) ≤ L.N a c e := by exact_mod_cast h
    nlinarith [Int.natCast_nonneg (L.bt e D)]
  have h5 : (L.bt e D : ℤ) ≤ ∑ v ∈ (L.β (L.𝓑.b c)).coeff.support, (L.bt a (D - v) : ℤ) * L.bt c v := by
    rw [← h2]; exact h4.trans h1
  exact_mod_cast h5

theorem D_lift (h : DpL) {k l : ℕ} {p : (ℕ → ℤ) → Prop}
    (hloc : ∀ M j, p M → p (Function.update M l j)) (hp : ∀ᶠ M in D k (l + 1), p M) :
    ∀ᶠ M in D (k + 1) l, p M := by
  obtain ⟨_, _, _, _, h5, _, _, _⟩ := h
  refine (h5 k l p).2 ?_
  filter_upwards [hp] with M hM
  exact Eventually.of_forall fun j => hloc M j hM

theorem D_shift (h : DpL) (k l : ℕ) (Mb : ℕ → ℤ) {p : (ℕ → ℤ) → Prop}
    (hloc : ∀ N N', (∀ q, l ≤ q → q < l + k → N q = N' q) → p N → p N') (hp : ∀ᶠ N in D k l, p N) :
    ∀ᶠ M in D k l, p (M - Mb) := by
  obtain ⟨_, _, h3, _, _, _, _, _⟩ := h
  have a := h3 k l p hp (fun q => if q ∈ Finset.Ico l (l + k) then -Mb q else 0)
    (fun q hq => by
      by_contra hn
      exact hq (if_neg hn))
  filter_upwards [a] with M hM
  refine hloc _ _ (fun q h1 h2 => ?_) hM
  have : q ∈ Finset.Ico l (l + k) := Finset.mem_Ico.2 ⟨h1, h2⟩
  show M q + (if q ∈ Finset.Ico l (l + k) then -Mb q else 0) = M q - Mb q
  rw [if_pos this, sub_eq_add_neg]

def LatticePointLevelClass (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) (k r : ℕ) (M : ℕ → ℤ) : Prop :=
  (t.L r).h (t.x r) (t.sg c k r M) = M r ∧
    (t.S r).cl (t.sg c k r M) = (t.L (r + 1)).𝓑.b (t.sg c (k - 1) (r + 1) M)

theorem Fc_congr₂ (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) (k r : ℕ) {M M' : ℕ → ℤ} (h : ∀ q, r ≤ q → M q = M' q)
    (hF : LatticePointLevelClass t c k r M) : LatticePointLevelClass t c k r M' := by
  obtain ⟨a, b⟩ := hF
  refine ⟨?_, ?_⟩
  · rw [sg_congr₂ t c k r M' M fun q h1 _ => (h q h1).symm, ← h r le_rfl]
    exact a
  · rw [sg_congr₂ t c k r M' M fun q h1 _ => (h q h1).symm,
      sg_congr₂ t c (k - 1) (r + 1) M' M fun q h1 _ => (h q (by omega)).symm]
    exact b

theorem F_all (h : DpL) (hL : Lat) (hK : StepLemmas) (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m) (c : ∀ l, (t.L l).B)
    (T : ℕ) (hT : T ≤ m) : ∀ k l, l + k = T → ∀ᶠ M in D k l, ∀ r, l ≤ r → r < T → LatticePointLevelClass t c (T - r) r M := by
  intro k
  induction k with
  | zero => exact fun l hl => Eventually.of_forall fun M r h1 h2 => by omega
  | succ k ih =>
    intro l hl
    have hlift := D_lift h (fun M j hM r h1 h2 => Fc_congr₂ t c _ r (fun q hq =>
      (Function.update_of_ne (show q ≠ l by omega) _ _).symm) (hM r h1 h2)) (ih (l + 1) (by omega))
    filter_upwards [hlift, hL n t m hK hU c (k + 1) l (by omega)] with M h1 h2 r hr hr'
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · rw [show T - l = k + 1 by omega]
      exact h2.1 (by omega)
    · exact h1 r hlt hr'

theorem con (h : DpL) (hK : StepLemmas) (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m) (c : ∀ l, (t.L l).B)
    (T : ℕ) (hT : T ≤ m) (Mb : ℕ → ℤ) : ∀ k l, l + k = T → (∀ r, l ≤ r → r < T → LatticePointLevelClass t c (T - r) r Mb) →
    ∀ᶠ M in D k l, 0 < (t.L l).N (t.s k l (M - Mb)) (t.sg c k l Mb) (t.sg c k l M) := by
  intro k
  induction k with
  | zero =>
    intro l _ _
    refine Eventually.of_forall fun M => ?_
    show 0 < (t.L l).N (t.L l).𝓑.o (c l) (c l)
    simp [Lv0.N, Based.bo]
  | succ k ih =>
    intro l hl hF
    obtain ⟨_, _, _, _, h5, _, _, _⟩ := id h
    refine (h5 k l _).2 ?_
    filter_upwards [ih (l + 1) (by omega) fun r h1 h2 => hF r (by omega) h2] with M hM
    have F := hF l le_rfl (by omega)
    rw [show T - l = k + 1 by omega] at F
    have der := (hK.2.2.2.1 n _ _ (t.S l) (hU l (by omega)).1).2.2.2.2.2.2
      (t.s k (l + 1) (M - Mb)) (t.sg c k (l + 1) M) (t.sg c (k + 1) l Mb) (by
        rw [F.2]
        have : 0 < ((t.L (l + 1)).N (t.s k (l + 1) (M - Mb)) (t.sg c k (l + 1) Mb) (t.sg c k (l + 1) M)) := hM
        unfold Lv0.N at this
        simpa using this)
    have tt : Tendsto (fun j : ℤ => j - Mb l) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-Mb l) tendsto_id
    filter_upwards [tt.eventually der] with j hj
    have e1 : t.s (k + 1) l (Function.update M l j - Mb) = (t.S l).rep (t.s k (l + 1) (M - Mb)) (j - Mb l) := by
      show (t.S l).rep (t.s k (l + 1) (Function.update M l j - Mb)) ((Function.update M l j - Mb) l) = _
      rw [show t.s k (l + 1) (Function.update M l j - Mb) = t.s k (l + 1) (M - Mb) from
        sg_congr₂ t _ k (l + 1) _ _ fun q h1 _ => by simp [Function.update_of_ne (show q ≠ l by omega)]]
      simp
    have e2 : t.sg c (k + 1) l (Function.update M l j) = (t.S l).rep (t.sg c k (l + 1) M) j := by
      show (t.S l).rep (t.sg c k (l + 1) (Function.update M l j)) (Function.update M l j l) = _
      rw [sg_congr₂ t c k (l + 1) (Function.update M l j) M fun q h1 _ => by
        simp [Function.update_of_ne (show q ≠ l by omega)]]
      simp
    rw [e1, e2]
    have e3 : (t.L l).h (t.S l).x (t.sg c (k + 1) l Mb) = Mb l := F.1
    rw [e3, sub_add_cancel] at hj
    exact hj
end SchurFunctorLifts.LL.LatticeTopTermCongruence
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.LatticeTopTermCongruence
variable {n : ℕ}

def g (t : LevelTower₂ n) (k l : ℕ) (d : W n) (N : ℕ → ℤ) : ℕ :=
  (t.L l).bt (t.s k l N) (t.wt k l N + d - er (t.x l))

theorem g_cg (t : LevelTower₂ n) (k l : ℕ) (d : W n) {N N' : ℕ → ℤ} (h : ∀ q, l ≤ q → q < l + k → N q = N' q) :
    g t k l d N = g t k l d N' := by
  unfold g
  rw [show t.s k l N = t.s k l N' from sg_congr₂ t _ k l N N' h, wt_cg t k l N N' h]

theorem weightDivisibility_spec (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m) (l ka kt : ℕ) (hm : l + (ka + 1) + kt = m) (hkt : 0 < kt)
    (M0 Mb : ℕ → ℤ) (b : (t.L l).B) (cT : (t.L (l + (ka + 1))).B)
    (h2 : ∀ d : W n, (∀ q ∈ Ico l (l + (ka + 1)), d (t.x q) = 0) →
      (t.L l).bt b (t.wt (ka + 1) l Mb + d) = (t.L (l + (ka + 1))).bt cT d)
    (h3 : ∀ w, (t.L l).bt b w ≠ 0 → (∀ q ∈ Ico l (l + (ka + 1)), w (t.x q) = Mb q) ∨
      ∃ r ∈ Ico l (l + (ka + 1)), (∀ q ∈ Ico l r, w (t.x q) = Mb q) ∧ w (t.x r) < Mb r)
    (hM0 : ∀ w, (t.L (l + (ka + 1))).bt cT w ≠ 0 → w (t.x (l + (ka + 1))) ≤ M0 (l + (ka + 1)))
    (v : W n) (hv : v ∈ ((t.L l).β ((t.L l).𝓑.b b)).coeff.support) :
    ∃ p, l ≤ p ∧ p ≤ l + (ka + 1) ∧
      (∀ q < p, (t.wt (ka + 1) l Mb + t.wt kt (l + (ka + 1)) M0 + er (t.x (l + (ka + 1))) - v) (t.x q) = 0) ∧
      0 < (t.wt (ka + 1) l Mb + t.wt kt (l + (ka + 1)) M0 + er (t.x (l + (ka + 1))) - v) (t.x p) := by
  have hne : ((t.L l).β ((t.L l).𝓑.b b)).coeff v ≠ 0 := Finsupp.mem_support_iff.1 hv
  have hbt : (t.L l).bt b v ≠ 0 := by
    intro h0
    have := bt_cast_eq_coeff (t.L l).toLv0 b v
    rw [show (t.L l).toLv0.bt b v = 0 from h0] at this
    exact hne (by simpa using this.symm)
  have hval : ∀ q, q < l + (ka + 1) →
      (t.wt (ka + 1) l Mb + t.wt kt (l + (ka + 1)) M0 + er (t.x (l + (ka + 1))) - v) (t.x q) =
        (if l ≤ q then Mb q else 0) - v (t.x q) := by
    intro q hq
    have hxne : t.x q ≠ t.x (l + (ka + 1)) := fun h => by
      have := x_inj t hU (by omega) (by omega) h
      omega
    have e0 : er (t.x (l + (ka + 1))) (t.x q) = 0 := by simp [er, hxne]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [wt_x t hU (ka + 1) l (by omega) Mb (by omega), wt_x t hU kt (l + (ka + 1)) (by omega) M0 (by omega), e0]
    by_cases hl : l ≤ q
    · rw [if_pos ⟨hl, hq⟩, if_pos hl, if_neg (by omega)]
      ring
    · rw [if_neg (by omega), if_neg hl, if_neg (by omega)]
      ring
  have hvT : (t.wt (ka + 1) l Mb + t.wt kt (l + (ka + 1)) M0 + er (t.x (l + (ka + 1))) - v) (t.x (l + (ka + 1))) =
      M0 (l + (ka + 1)) + 1 - v (t.x (l + (ka + 1))) := by
    have e0 : er (t.x (l + (ka + 1))) (t.x (l + (ka + 1))) = 1 := by simp [er]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [wt_x t hU (ka + 1) l (by omega) Mb (by omega), wt_x t hU kt (l + (ka + 1)) (by omega) M0 (by omega), e0,
      if_neg (by omega), if_pos (by omega)]
    ring
  have hlow : ∀ q, q < l → v (t.x q) = 0 := fun q hq =>
    (t.L l).βI b v hne _ (x_notin t hU q l hq (by omega))
  rcases h3 v hbt with hall | ⟨r, hr, hlt, hrv⟩
  · refine ⟨l + (ka + 1), by omega, le_rfl, fun q hq => ?_, ?_⟩
    · rw [hval q hq]
      by_cases hl : l ≤ q
      · rw [if_pos hl, hall q (Finset.mem_Ico.2 ⟨hl, hq⟩), sub_self]
      · rw [if_neg hl, hlow q (by omega), sub_self]
    · have hd : ∀ q ∈ Ico l (l + (ka + 1)), (v - t.wt (ka + 1) l Mb) (t.x q) = 0 := by
        intro q hq
        have hq' := Finset.mem_Ico.1 hq
        simp only [Pi.sub_apply]
        rw [wt_x t hU (ka + 1) l (by omega) Mb (by omega), if_pos hq', hall q hq, sub_self]
      have e2 := h2 _ hd
      rw [add_sub_cancel] at e2
      have e3 := hM0 (v - t.wt (ka + 1) l Mb) (by rw [← e2]; exact hbt)
      simp only [Pi.sub_apply] at e3
      rw [wt_x t hU (ka + 1) l (by omega) Mb (by omega), if_neg (by omega)] at e3
      rw [hvT]
      omega
  · have hr' := Finset.mem_Ico.1 hr
    refine ⟨r, hr'.1, hr'.2.le, fun q hq => ?_, ?_⟩
    · rw [hval q (by omega)]
      by_cases hl : l ≤ q
      · rw [if_pos hl, hlt q (Finset.mem_Ico.2 ⟨hl, hq⟩), sub_self]
      · rw [if_neg hl, hlow q (by omega), sub_self]
    · rw [hval r hr'.2, if_pos hr'.1]
      omega

theorem main_M0 (h : DpL) (hL : Lat) (h6 : L6a) (hK : StepLemmas) (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m)
    (l ka kt : ℕ) (hm : l + (ka + 1) + kt = m) (hkt : 0 < kt) (hH : t.H (l + (ka + 1))) (M0 : ℕ → ℤ)
    (hM0 : ∀ w, (t.L (l + (ka + 1))).bt (t.s kt (l + (ka + 1)) M0) w ≠ 0 →
      w (t.x (l + (ka + 1))) ≤ M0 (l + (ka + 1))) :
    ∀ᶠ M in dp ka (l + 1) M0, ∃ C : ℕ, ∀ᶠ j in atTop,
      (t.L l).bt (t.s (ka + 1 + kt) l (Function.update M l j))
        (t.wt (ka + 1 + kt) l (Function.update M l j) + er (t.x (l + (ka + 1))) - er (t.x l)) ≤ C := by
  obtain ⟨h1, _, _, _, _, h6', _, _⟩ := id h
  let c : ∀ l', (t.L l').B := fun l' => t.s (m - l') l' M0
  have hcT : c (l + (ka + 1)) = t.s kt (l + (ka + 1)) M0 := by
    show t.s (m - (l + (ka + 1))) _ M0 = _
    rw [show m - (l + (ka + 1)) = kt by omega]
  haveI := h1 (ka + 1) l
  obtain ⟨Mb, hF, hLb⟩ := ((F_all h hL hK t hU c (l + (ka + 1)) (by omega) (ka + 1) l rfl).and
    (hL n t m hK hU c (ka + 1) l (by omega))).exists
  let b := t.sg c (ka + 1) l Mb
  let V := ((t.L l).β ((t.L l).𝓑.b b)).coeff.support
  let wb : W n := t.wt (ka + 1) l Mb + t.wt kt (l + (ka + 1)) M0
  have hV : ∀ v ∈ V, _ := fun v hv => weightDivisibility_spec t hU l ka kt hm hkt M0 Mb b (t.s kt (l + (ka + 1)) M0)
    (fun d hd => by rw [← hcT]; exact hLb.2.1 d hd) hLb.2.2 hM0 v hv
  have A := con h hK t hU c (l + (ka + 1)) (by omega) Mb (ka + 1) l rfl hF
  have B : ∀ᶠ M in D (ka + 1) l, ∀ v ∈ V,
      g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (M - Mb + dl l) =
        g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (M - Mb) := by
    rw [Filter.eventually_all_finset]
    intro v hv
    obtain ⟨p, hp1, hp2, hp3, hp4⟩ := hV v hv
    have up : t.Up (l + (ka + 1) + 1) := fun r hr => hU r (by omega)
    have L := h6 n t (l + (ka + 1)) hK up hH _ p hp2 hp3 hp4 l hp1 (by omega)
    simp only [Nat.add_sub_cancel_left] at L
    refine D_shift h (ka + 1) l Mb
      (p := fun N => g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (N + dl l) =
        g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) N) ?_ L
    intro N N' hN hE
    have e1 := g_cg t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) hN
    have e2 : g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (N + dl l) =
        g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (N' + dl l) :=
      g_cg t _ _ _ fun q a1 a2 => by simp [hN q a1 a2]
    show g _ _ _ _ _ = g _ _ _ _ _
    rw [← e1, ← e2]
    exact hE
  have AB := A.and B
  unfold D at AB
  have E := Filter.eventually_iSup.1 AB M0
  have E2 : ∀ᶠ M in (dp ka (l + 1) M0).bind (fun M' => atTop.map fun j => Function.update M' l j), _ := E
  have E3 := Filter.eventually_bind.1 E2
  have tail := h6' ka (l + 1) M0 (fun _ => True) (Eventually.of_forall fun _ => trivial)
  filter_upwards [E3, tail] with M' hE ht
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (Filter.eventually_map.1 hE)
  have gstep : ∀ j, J ≤ j → ∀ v ∈ V,
      g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (Function.update M' l (j + 1) - Mb) =
        g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (Function.update M' l j - Mb) := by
    intro j hj v hv
    have := (hJ j hj).2 v hv
    have e : Function.update M' l j - Mb + dl l = Function.update M' l (j + 1) - Mb := by
      funext q
      by_cases hq : q = l
      · subst hq
        simp [dl]
        ring
      · simp [dl, hq]
    rw [e] at this
    exact this
  have gconst : ∀ j, J ≤ j → ∀ v ∈ V,
      g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (Function.update M' l j - Mb) =
        g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (Function.update M' l J - Mb) := by
    intro j hj v hv
    induction j, hj using Int.le_induction with
    | base => rfl
    | succ j hj ih => rw [gstep j hj v hv, ih]
  refine ⟨∑ v ∈ V, g t (ka + 1) l (wb + er (t.x (l + (ka + 1))) - v) (Function.update M' l J - Mb) *
    (t.L l).bt b v, ?_⟩
  filter_upwards [eventually_ge_atTop J] with j hj
  have hA := (hJ j hj).1
  have hagree : ∀ q, l + (ka + 1) ≤ q → Function.update M' l j q = M0 q := fun q hq => by
    rw [Function.update_of_ne (by omega)]
    exact ht q (by rw [Finset.mem_Ico]; omega)
  have hs : t.sg c (ka + 1) l (Function.update M' l j) = t.s (ka + 1 + kt) l (Function.update M' l j) :=
    sg_eq_s_add t m kt M0 (ka + 1) l _ hm hagree
  rw [hs] at hA
  refine (bt_le_convolution hK.1 (t.L l).toLv0 (t.x l) _ _ _ hA _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← gconst j hj v hv]
  congr 1
  unfold g
  congr 1
  rw [wt_add, wt_cg t kt (l + (ka + 1)) _ M0 fun q a1 _ => hagree q a1, wt_sub]
  show _ = t.wt (ka + 1) l (Function.update M' l j) - t.wt (ka + 1) l Mb + (t.wt (ka + 1) l Mb + t.wt kt (l + (ka + 1)) M0 + er (t.x (l + (ka + 1))) - v) - er (t.x l)
  abel
end SchurFunctorLifts.LL.LatticeTopTermCongruence
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
variable {n : ℕ}

namespace LatticeTopTermCongruence

theorem top_term (h : DpL) (hL : Lat) (hK : StepLemmas) (t : LevelTower₂ n) {m : ℕ} (hU : t.Up m) (k l : ℕ)
    (hk : l + (k + 1) = m) :
    ∀ᶠ M in D k (l + 1), ∀ e : W n, e (t.x l) = 0 → ∀ᶠ j in atTop,
      (t.L l).bt (t.s (k + 1) l (Function.update M l j)) (t.wt (k + 1) l (Function.update M l j) + e) =
        (t.L (l + 1)).bt (t.s k (l + 1) M) (t.wt k (l + 1) M + e) := by
  obtain ⟨_, _, _, _, h5, _, _, _⟩ := id h
  have a := (h5 k l _).1 (hL n t m hK hU (fun l => (t.L l).𝓑.o) (k + 1) l (by omega))
  filter_upwards [a] with M hM e he
  filter_upwards [hM] with j hj
  obtain ⟨hh, hc⟩ := hj.1 (by omega)
  have e1 : t.s k (l + 1) (Function.update M l j) = t.s k (l + 1) M :=
    sg_congr₂ t _ k (l + 1) _ _ fun q a1 _ => Function.update_of_ne (by omega) _ _
  have hh2 : (t.L l).h (t.x l) (t.s (k + 1) l (Function.update M l j)) = j := by
    have : (t.L l).h (t.x l) (t.s (k + 1) l (Function.update M l j)) = Function.update M l j l := hh
    rw [this, Function.update_self]
  have hc2 : (t.S l).cl (t.s (k + 1) l (Function.update M l j)) = (t.L (l + 1)).𝓑.b (t.s k (l + 1) M) := by
    rw [← e1]
    exact hc
  have hd : (t.wt k (l + 1) M + e) (t.x l) = 0 := by
    simp only [Pi.add_apply]
    rw [wt_x t hU k (l + 1) (by omega) M (by omega), he, if_neg (by omega)]
    simp
  have top : ((t.L (l + 1)).β ((t.S l).cl (t.s (k + 1) l (Function.update M l j)))).coeff (t.wt k (l + 1) M + e) =
      ((t.L l).β ((t.L l).𝓑.b (t.s (k + 1) l (Function.update M l j)))).coeff
        (t.wt k (l + 1) M + e + j • er (t.x l)) := by
    have := (hU l (by omega)).1.top (t.s (k + 1) l (Function.update M l j)) _ hd
    rw [show (t.L l).h (t.S l).x (t.s (k + 1) l (Function.update M l j)) = j from hh2] at this
    exact this
  have w : t.wt (k + 1) l (Function.update M l j) + e = t.wt k (l + 1) M + e + j • er (t.x l) := by
    rw [wt_succ, Function.update_self, wt_cg t k (l + 1) _ M fun q a1 _ => Function.update_of_ne (by omega) _ _]
    abel
  unfold Lv0.bt
  rw [w, ← top, hc2]

end LatticeTopTermCongruence

open LatticeTopTermCongruence in
theorem l6 (h : DpL) (h' : Lat) (h2 : L6a) (h3 : GrownLatticeAdjacent) : L6 := by
  intro n t m l0 hK hU hl0 hH l hl
  obtain ⟨ka, rfl⟩ : ∃ ka, l0 = l + (ka + 1) := ⟨l0 - l - 1, by omega⟩
  obtain ⟨kt, rfl⟩ : ∃ kt, m = l + (ka + 1) + kt := ⟨m - (l + (ka + 1)), by omega⟩
  have hkt : 0 < kt := by omega
  rw [show l + (ka + 1) + kt - (l + 1) = ka + kt by omega, show l + (ka + 1) + kt - l = ka + kt + 1 by omega]
  obtain ⟨_, _, _, h4, _, _, _, _⟩ := id h
  have hMain : ∀ᶠ M in D (ka + kt) (l + 1), ∃ C : ℕ, ∀ᶠ j in atTop,
      (t.L l).bt (t.s (ka + kt + 1) l (Function.update M l j))
        (t.wt (ka + kt + 1) l (Function.update M l j) + er (t.x (l + (ka + 1))) - er (t.x l)) ≤ C := by
    rw [show ka + kt + 1 = ka + 1 + kt by omega]
    refine (h4 ka kt (l + 1) _).2 ?_
    rw [show l + 1 + ka = l + (ka + 1) by omega]
    filter_upwards [h' n t _ hK hU (fun l => (t.L l).𝓑.o) kt (l + (ka + 1)) le_rfl] with M0 hM0
    refine main_M0 h h' h2 hK t hU l ka kt rfl hkt hH M0 fun w hw => ?_
    have hmem : l + (ka + 1) ∈ Finset.Ico (l + (ka + 1)) (l + (ka + 1) + kt) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    rcases hM0.2.2 w hw with hall | ⟨r, hr, hlt, hrv⟩
    · exact (hall _ hmem).le
    · have hr' := Finset.mem_Ico.1 hr
      rcases Nat.eq_or_lt_of_le hr'.1 with he | hlt'
      · rw [he]
        exact hrv.le
      · exact (hlt _ (Finset.mem_Ico.2 ⟨le_rfl, hlt'⟩)).le
  have hTop := top_term h h' hK t hU (ka + kt) l (by omega)
  filter_upwards [hMain, hTop] with M hC hT
  obtain ⟨C0, hC0⟩ := hC
  have key : ∀ i ∈ (t.L l).I, ∃ C : ℕ, ∀ᶠ j in atTop,
      (t.L l).bt (t.s (ka + kt + 1) l (Function.update M l j))
        (t.wt (ka + kt + 1) l (Function.update M l j) + er (t.x (l + (ka + 1))) - er i) ≤ C := by
    intro i _
    by_cases hix : i = t.x l
    · subst hix
      exact ⟨C0, hC0⟩
    · refine ⟨(t.L (l + 1)).bt (t.s (ka + kt) (l + 1) M)
        (t.wt (ka + kt) (l + 1) M + (er (t.x (l + (ka + 1))) - er i)), ?_⟩
      have hxne : t.x l ≠ t.x (l + (ka + 1)) := fun hx => by
        have := x_inj t hU (by omega) (by omega) hx
        omega
      have he : (er (t.x (l + (ka + 1))) - er i) (t.x l) = 0 := by
        show er (t.x (l + (ka + 1))) (t.x l) - er i (t.x l) = 0
        unfold er
        rw [Pi.single_eq_of_ne hxne, Pi.single_eq_of_ne (Ne.symm hix), sub_self]
      filter_upwards [hT _ he] with j hj
      rw [add_sub_assoc, hj]
  choose! Cf hCf using key
  refine ⟨∑ i ∈ (t.L l).I, Cf i, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 hCf] with j hj
  exact Finset.sum_le_sum hj

end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeSignRecursion
variable {n : ℕ}

theorem latticePoint_congr_window (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) : ∀ (k l : ℕ) (M M' : ℕ → ℤ),
    (∀ q ∈ Ico l (l + k), M q = M' q) → t.sg c k l M = t.sg c k l M' := by
  intro k
  induction k with
  | zero => intro l M M' _; rfl
  | succ k ih =>
    intro l M M' H
    have h1 : t.sg c k (l + 1) M = t.sg c k (l + 1) M' :=
      ih (l + 1) M M' fun q hq => H q (by simp only [mem_Ico] at hq ⊢; omega)
    have h2 : M l = M' l := H l (by simp only [mem_Ico]; omega)
    show (t.S l).rep (t.sg c k (l + 1) M) (M l) = (t.S l).rep (t.sg c k (l + 1) M') (M' l)
    rw [h1, h2]

theorem s_succ (t : LevelTower₂ n) (k l : ℕ) (N M : ℕ → ℤ) (j : ℤ)
    (hN : ∀ q ∈ Ico (l + 1) (l + 1 + k), N q = M q) (hj : N l = j) :
    t.s (k + 1) l N = (t.S l).rep (t.s k (l + 1) M) j := by
  show (t.S l).rep (t.sg _ k (l + 1) N) (N l) = (t.S l).rep (t.sg _ k (l + 1) M) j
  rw [latticePoint_congr_window t _ k (l + 1) N M hN, hj]

theorem kroneckerDelta_eq_zero_of_ne {r q : ℕ} (h : q ≠ r) : dl r q = 0 := by
  simp [dl, h]

theorem kroneckerDelta_self_eq_one (r : ℕ) : dl r r = 1 := by
  simp [dl]

theorem key (t : LevelTower₂ n) (k l : ℕ) (b0 : LevelHeightBasicFacts) (b1 : LevelSaturationBase) (der : Der) (star : Star) (l3 : L3) (l4 : StepL4)
    (hok : (t.S l).Ok) (hav : IsAveragedAdjacency t.Λ (t.S l)) (M : ℕ → ℤ) (hP : t.P k (l + 1) M)
    (hE : ∀ᶠ j : ℤ in atTop, 1 ≤ (t.L l).T (t.s (k + 1) l (Function.update M l j))
      (t.s (k + 1) l (Function.update M l j + dl l))) :
    ∀ᶠ j : ℤ in atTop, t.P (k + 1) l (Function.update M l j) := by
  have hyp : Hyp t.Λ (t.L l) (t.L (l + 1)) (t.S l) := ⟨b0, b1, der, hok, hav⟩
  have c4 := l4 n t.Λ (t.L l) (t.L (l + 1)) (t.S l) hyp star l3 (t.s k (l + 1) M) hP.2
  have hr : ∀ r ∈ Ico (l + 1) (l + 1 + k), ∀ᶠ j : ℤ in atTop,
      (t.L (l + 1)).T (t.s k (l + 1) M) (t.s k (l + 1) (M + dl r)) =
        (t.L l).T ((t.S l).rep (t.s k (l + 1) M) j) ((t.S l).rep (t.s k (l + 1) (M + dl r)) j) :=
    fun r _ => (der n _ _ (t.S l) hok).1 _ _
  have hall := (Filter.eventually_all_finset (Ico (l + 1) (l + 1 + k))).2 hr
  filter_upwards [c4, hE, hall] with j hj hej hrj
  have hne : ∀ q ∈ Ico (l + 1) (l + 1 + k), q ≠ l := fun q hq => by
    simp only [mem_Ico] at hq; omega
  have sU : t.s (k + 1) l (Function.update M l j) = (t.S l).rep (t.s k (l + 1) M) j :=
    s_succ t k l _ M j (fun q hq => Function.update_of_ne (hne q hq) _ _) (Function.update_self _ _ _)
  have sE : t.s (k + 1) l (Function.update M l j + dl l) = (t.S l).rep (t.s k (l + 1) M) (j + 1) :=
    s_succ t k l _ M (j + 1)
      (fun q hq => by
        simp only [Pi.add_apply, kroneckerDelta_eq_zero_of_ne (hne q hq), add_zero]
        exact Function.update_of_ne (hne q hq) _ _)
      (by simp only [Pi.add_apply, kroneckerDelta_self_eq_one, Function.update_self])
  have sR : ∀ r ∈ Ico (l + 1) (l + 1 + k), t.s (k + 1) l (Function.update M l j + dl r) =
      (t.S l).rep (t.s k (l + 1) (M + dl r)) j := fun r hr' =>
    s_succ t k l _ _ j
      (fun q hq => by
        simp only [Pi.add_apply]
        rw [Function.update_of_ne (hne q hq)])
      (by simp only [Pi.add_apply, kroneckerDelta_eq_zero_of_ne (hne r hr').symm, add_zero, Function.update_self])
  rw [sU, sE] at hej
  refine ⟨fun r hr' => ?_, ?_⟩
  · rw [sU]
    have hcase : r = l ∨ r ∈ Ico (l + 1) (l + 1 + k) := by
      simp only [mem_Ico] at hr' ⊢; omega
    rcases hcase with rfl | hq
    · rw [sE]; exact hej
    · rw [sR r hq, ← hrj r hq]
      exact hP.1 r hq
  · rw [sU]
    exact hj.2.2 hej

end LatticeSignRecursion

theorem indStep (h : DpL) (h' : Lat) : IndStep := by
  intro n t m l0 hK hU hl hP hE
  obtain ⟨b0, b1, -, der, star, l3, l4, -, -⟩ := hK
  obtain ⟨k, rfl⟩ : ∃ k, m = l0 + 1 + k := ⟨m - (l0 + 1), by omega⟩
  have e1 : l0 + 1 + k - (l0 + 1) = k := by omega
  have e2 : l0 + 1 + k - l0 = k + 1 := by omega
  unfold LevelTower₂.Edge at hE
  rw [e1] at hP
  rw [e2] at hE ⊢
  obtain ⟨hok, hav⟩ := hU l0 hl
  obtain ⟨-, -, -, -, h5, -⟩ := h
  refine (h5 k l0 _).2 ?_
  filter_upwards [hP, (h5 k l0 _).1 hE] with M hPM hEM
  exact LatticeSignRecursion.key t k l0 b0 b1 der star l3 l4 hok hav M hPM hEM

end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeTopIndex
variable {n : ℕ}

theorem I_sub (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) (a : ℕ) :
    ∀ b, a < b → b ≤ m → t.x a ∉ (t.L b).I := by
  intro b
  induction b with
  | zero => intro hb; omega
  | succ b ih =>
    intro hab hb
    have ok := (h b (by omega)).1
    have e1 : (t.L (b + 1)).I = (t.L b).I.erase (t.S b).x := ok.I'
    rw [e1]
    intro hm
    rcases Nat.lt_or_ge a b with h1 | h1
    · exact ih h1 (by omega) (Finset.mem_of_mem_erase hm)
    · have : a = b := by omega
      subst this
      exact (Finset.mem_erase.1 hm).1 rfl

theorem x_ne (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) {a b : ℕ} (hab : a < b) (hb : b < m) : t.x a ≠ t.x b := by
  intro e
  have h1 : t.x b ∈ (t.L b).I := (h b hb).1.xI
  rw [← e] at h1
  exact I_sub t m h a b hab hb.le h1

theorem latticePoint_eq_of_eqOn_Ico (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) : ∀ (k l : ℕ) (M M' : ℕ → ℤ),
    (∀ q ∈ Ico l (l + k), M q = M' q) → t.sg c k l M = t.sg c k l M'
  | 0, _, _, _, _ => rfl
  | k + 1, l, M, M', h => by
    have e : M l = M' l := h l (by simp)
    have e2 := latticePoint_eq_of_eqOn_Ico t c k (l + 1) M M' (fun q hq => h q (by
      simp only [Finset.mem_Ico] at hq ⊢; omega))
    simp only [LevelTower₂.sg]
    rw [e2, e]

theorem wt_congr (t : LevelTower₂ n) (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q ∈ Ico l (l + k), M q = M' q) :
    t.wt k l M = t.wt k l M' :=
  Finset.sum_congr rfl fun q hq => by rw [h q hq]

theorem wt_succ (t : LevelTower₂ n) (k l : ℕ) (M : ℕ → ℤ) :
    t.wt (k + 1) l M = M l • er (t.x l) + t.wt k (l + 1) M := by
  unfold LevelTower₂.wt
  have e : Ico l (l + (k + 1)) = insert l (Ico (l + 1) (l + 1 + k)) := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [e, Finset.sum_insert (by simp)]

theorem wt_zero (t : LevelTower₂ n) (k l : ℕ) (M : ℕ → ℤ) (y : Fin n)
    (h : ∀ q ∈ Ico l (l + k), t.x q ≠ y) : t.wt k l M y = 0 := by
  unfold LevelTower₂.wt
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun q hq => ?_
  have : er (t.x q) y = 0 := by
    unfold er
    exact Pi.single_eq_of_ne (h q hq).symm _
  simp [this]

theorem bt_congr_index (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) {a b : ℕ} (e : a = b) (d : W n) :
    (t.L a).bt (c a) d = (t.L b).bt (c b) d := by
  subst e; rfl

theorem weightMult_top_eq_of_class_eq_basis {L L' : Lv0 n} (S : PreLevelTowerStep L L') (ok : S.Ok) (a0 : L.B) (a : L'.B)
    (hc : S.cl a0 = L'.𝓑.b a) (d : W n) (hd : d S.x = 0) :
    L.bt a0 (d + L.h S.x a0 • er S.x) = L'.bt a d := by
  have e := ok.top a0 d hd
  rw [hc] at e
  simp only [Lv0.bt]
  rw [e]

theorem main (h : DpL) (K : StepLemmas) (t : LevelTower₂ n) (m : ℕ) (hU : t.Up m) (c : ∀ l, (t.L l).B) :
    ∀ (k l : ℕ), l + k ≤ m → ∀ᶠ M in D k l,
    (0 < k → (t.L l).h (t.x l) (t.sg c k l M) = M l ∧ (t.S l).cl (t.sg c k l M) = (t.L (l + 1)).𝓑.b (t.sg c (k - 1) (l + 1) M)) ∧
    (∀ d, (∀ q ∈ Ico l (l + k), d (t.x q) = 0) → (t.L l).bt (t.sg c k l M) (t.wt k l M + d) = (t.L (l + k)).bt (c (l + k)) d) ∧
    ∀ w, (t.L l).bt (t.sg c k l M) w ≠ 0 → (∀ q ∈ Ico l (l + k), w (t.x q) = M q) ∨
      ∃ r ∈ Ico l (l + k), (∀ q ∈ Ico l r, w (t.x q) = M q) ∧ w (t.x r) < M r := by
  intro k
  induction k with
  | zero =>
    intro l _
    refine Filter.Eventually.of_forall fun M => ⟨fun h0 => absurd h0 (lt_irrefl 0), fun d _ => ?_, fun w _ => ?_⟩
    · simp [LevelTower₂.wt, LevelTower₂.sg]
    · left; simp
  | succ k ih =>
    intro l hl
    refine (h.2.2.2.2.1 k l _).2 ?_
    filter_upwards [ih (l + 1) (by omega)] with M hM
    obtain ⟨-, hB, hC⟩ := hM
    have ok := (hU l (by omega)).1
    filter_upwards [ok.repl (t.sg c k (l + 1) M)] with j hj
    obtain ⟨hj1, hj2, -⟩ := hj
    have hne : ∀ q ∈ Ico (l + 1) (l + 1 + k), q ≠ l := fun q hq => by
      simp only [Finset.mem_Ico] at hq; omega
    have hxne : ∀ q ∈ Ico (l + 1) (l + 1 + k), t.x q ≠ t.x l := fun q hq => by
      simp only [Finset.mem_Ico] at hq
      exact (x_ne t m hU (by omega) (by omega)).symm
    have hupd : ∀ q ∈ Ico (l + 1) (l + 1 + k), Function.update M l j q = M q := fun q hq =>
      Function.update_of_ne (hne q hq) _ _
    have es : t.sg c k (l + 1) (Function.update M l j) = t.sg c k (l + 1) M :=
      latticePoint_eq_of_eqOn_Ico t c k (l + 1) _ _ hupd
    have e1 : t.sg c (k + 1) l (Function.update M l j) = (t.S l).rep (t.sg c k (l + 1) M) j := by
      simp only [LevelTower₂.sg, es, Function.update_self]
    have ew : t.wt k (l + 1) (Function.update M l j) = t.wt k (l + 1) M :=
      wt_congr t k (l + 1) _ _ hupd
    refine ⟨fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e1, Function.update_self]; exact hj1
    · rw [e1]
      show (t.S l).cl _ = (t.L (l + 1)).𝓑.b (t.sg c k (l + 1) (Function.update M l j))
      rw [es]; exact hj2
    · intro d hd
      have hd1 : d (t.S l).x = 0 := hd l (by simp)
      have hd' : (t.wt k (l + 1) M + d) (t.S l).x = 0 := by
        have hz : t.wt k (l + 1) M (t.S l).x = 0 := wt_zero t k (l + 1) M _ hxne
        rw [Pi.add_apply, hz, zero_add]; exact hd1
      have e3 := weightMult_top_eq_of_class_eq_basis (t.S l) ok _ _ hj2 _ hd'
      rw [hj1] at e3
      have e2 : t.wt (k + 1) l (Function.update M l j) + d = t.wt k (l + 1) M + d + j • er (t.S l).x := by
        rw [wt_succ, ew, Function.update_self]
        show j • er (t.S l).x + _ + d = _
        abel
      rw [e1, e2]
      refine e3.trans ((hB d fun q hq => hd q ?_).trans (bt_congr_index t c (by omega) d))
      simp only [Finset.mem_Ico] at hq ⊢; omega
    · intro w hw
      rw [e1] at hw
      have hle : w (t.x l) ≤ j := by
        have := ((K.1 n (t.L l).toLv0 (t.x l)).2.1 _).2 w hw
        rw [show (t.x l) = (t.S l).x from rfl, hj1] at this
        exact this
      rcases lt_or_eq_of_le hle with hlt | heq
      · right
        refine ⟨l, by simp, fun q hq => ?_, ?_⟩
        · simp at hq
        · rw [Function.update_self]; exact hlt
      · have hd : (w - j • er (t.S l).x) (t.S l).x = 0 := by
          have : er (t.S l).x (t.S l).x = 1 := by simp [er]
          simp only [Pi.sub_apply, Pi.smul_apply, this, smul_eq_mul, mul_one]
          show w (t.x l) - j = 0
          omega
        have e3 := weightMult_top_eq_of_class_eq_basis (t.S l) ok _ _ hj2 _ hd
        rw [hj1, sub_add_cancel] at e3
        have hqq : ∀ q ∈ Ico (l + 1) (l + 1 + k), w (t.x q) = (w - j • er (t.S l).x) (t.x q) := fun q hq => by
          have : er (t.S l).x (t.x q) = 0 := by
            unfold er
            exact Pi.single_eq_of_ne (hxne q hq) _
          simp [this]
        rcases hC _ (by rw [← e3]; exact hw) with hA | ⟨r, hr, hr1, hr2⟩
        · left
          intro q hq
          rcases Nat.eq_or_lt_of_le (Finset.mem_Ico.1 hq).1 with e | e
          · subst e; rw [Function.update_self]; exact heq
          · have hq' : q ∈ Ico (l + 1) (l + 1 + k) := by
              simp only [Finset.mem_Ico] at hq ⊢; omega
            rw [hupd q hq', hqq q hq']; exact hA q hq'
        · right
          have hsub : ∀ q, q ∈ Ico (l + 1) r → q ∈ Ico (l + 1) (l + 1 + k) := fun q hq => by
            simp only [Finset.mem_Ico] at hq hr ⊢; omega
          refine ⟨r, ?_, fun q hq => ?_, ?_⟩
          · simp only [Finset.mem_Ico] at hr ⊢; omega
          · rcases Nat.eq_or_lt_of_le (Finset.mem_Ico.1 hq).1 with e | e
            · subst e; rw [Function.update_self]; exact heq
            · have hq' : q ∈ Ico (l + 1) r := by
                simp only [Finset.mem_Ico] at hq ⊢; omega
              rw [hupd q (hsub q hq'), hqq q (hsub q hq')]; exact hr1 q hq'
          · rw [hupd r hr, hqq r hr]; exact hr2

end LatticeTopIndex

theorem lat (h : DpL) : Lat := fun _ t m K hU c k l hl => LatticeTopIndex.main h K t m hU c k l hl

end SchurFunctorLifts.LL
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterLimitHom₂
variable {R B : Type} [CommRing R]

theorem mkHom {A : Type} [CommRing A] (𝓑 : Based R B) (f : B → A) (h1 : f 𝓑.o = 1)
    (hm : ∀ a c, (𝓑.b.repr (𝓑.b a * 𝓑.b c)).sum (fun e m => m • f e) = f a * f c) :
    ∃ φ : R →+* A, (∀ a, φ (𝓑.b a) = f a) ∧ ∀ x, φ x = (𝓑.b.repr x).sum fun e m => m • f e := by
  let l : R →ₗ[ℤ] A := 𝓑.b.constr ℤ f
  have hl : ∀ a, l (𝓑.b a) = f a := fun a => 𝓑.b.constr_basis ℤ f a
  have hr : ∀ x, l x = (𝓑.b.repr x).sum fun e m => m • f e := fun x => 𝓑.b.constr_apply ℤ f x
  have key : (LinearMap.mul ℤ R).compr₂ l = (LinearMap.mul ℤ A).compl₁₂ l l := by
    refine 𝓑.b.ext fun a => 𝓑.b.ext fun c => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, hl]
    rw [← hm, hr]
  have hmul : ∀ x y, l (x * y) = l x * l y := fun x y => by
    simpa using LinearMap.congr_fun₂ key x y
  refine ⟨⟨⟨⟨l, ?_⟩, hmul⟩, map_zero l, map_add l⟩, hl, hr⟩
  show l 1 = 1
  rw [← 𝓑.bo, hl, h1]

theorem repr_mul_b (𝓑 : Based R B) (x : R) (c e : B) :
    𝓑.b.repr (x * 𝓑.b c) e = (𝓑.b.repr x).sum fun a r => r * 𝓑.b.repr (𝓑.b a * 𝓑.b c) e := by
  conv_lhs => rw [← 𝓑.b.linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_mul, map_finsuppSum, Finsupp.sum_apply,
    smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem nonneg_homogeneous_mul_basis (𝓑 : Based R B) (deg : B → ℤ)
    (hdeg : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → deg e = deg a + deg c) (x : R) (d : ℤ)
    (hx : ∀ e, 0 ≤ 𝓑.b.repr x e ∧ (𝓑.b.repr x e ≠ 0 → deg e = d)) (c : B) :
    ∀ e, 0 ≤ 𝓑.b.repr (x * 𝓑.b c) e ∧ (𝓑.b.repr (x * 𝓑.b c) e ≠ 0 → deg e = d + deg c) := by
  intro e
  rw [repr_mul_b]
  refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hx a).1 (𝓑.pos a c e), fun h => ?_⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hdeg a c e (right_ne_zero_of_mul ha), (hx a).2 (left_ne_zero_of_mul ha)]

theorem nonneg_homogeneous_pow_mul_pow (𝓑 : Based R B) (deg : B → ℤ)
    (hdeg : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → deg e = deg a + deg c) (h0 : deg 𝓑.o = 0)
    (u v : B) (i j : ℕ) : ∀ e, 0 ≤ 𝓑.b.repr (𝓑.b u ^ i * 𝓑.b v ^ j) e ∧
      (𝓑.b.repr (𝓑.b u ^ i * 𝓑.b v ^ j) e ≠ 0 → deg e = i * deg u + j * deg v) := by
  induction j with
  | zero =>
    induction i with
    | zero =>
      intro e
      rw [pow_zero, pow_zero, mul_one, ← 𝓑.bo, Module.Basis.repr_self]
      refine ⟨by rw [Finsupp.single_apply]; split_ifs <;> simp, fun h => ?_⟩
      rw [Finsupp.single_apply] at h
      split_ifs at h with h'
      · simp [← h', h0]
      · exact absurd rfl h
    | succ i ih =>
      intro e
      have := nonneg_homogeneous_mul_basis 𝓑 deg hdeg _ _ ih u e
      rw [show 𝓑.b u ^ (i + 1) * 𝓑.b v ^ 0 = 𝓑.b u ^ i * 𝓑.b v ^ 0 * 𝓑.b u by ring]
      refine ⟨this.1, fun h => ?_⟩
      rw [this.2 h]; push_cast; ring
  | succ j ih =>
    intro e
    have := nonneg_homogeneous_mul_basis 𝓑 deg hdeg _ _ ih v e
    rw [show 𝓑.b u ^ i * 𝓑.b v ^ (j + 1) = 𝓑.b u ^ i * 𝓑.b v ^ j * 𝓑.b v by ring]
    refine ⟨this.1, fun h => ?_⟩
    rw [this.2 h]; push_cast; ring

theorem le_map {α β : Type} (f : α → β) (s : Multiset α) :
    ∀ t : Multiset β, t ≤ s.map f → ∃ s' ≤ s, t = s'.map f := by
  induction s using Multiset.induction_on with
  | empty => intro t h; exact ⟨0, le_refl _, by simpa using h⟩
  | cons a s ih =>
    intro t h
    by_cases ha : f a ∈ t
    · have h2 : t.erase (f a) ≤ s.map f := by
        have := Multiset.erase_le_erase (f a) h
        rwa [Multiset.map_cons, Multiset.erase_cons_head] at this
      obtain ⟨s', hs', e⟩ := ih _ h2
      refine ⟨a ::ₘ s', Multiset.cons_le_cons a hs', ?_⟩
      rw [Multiset.map_cons, ← e, Multiset.cons_erase ha]
    · rw [Multiset.map_cons, Multiset.le_cons_of_notMem ha] at h
      obtain ⟨s', hs', e⟩ := ih _ h
      exact ⟨s', hs'.trans (Multiset.le_cons_self s a), e⟩

theorem exists_le_eventually_ultrafilter {ι α : Type} (𝒰 : Ultrafilter ι) (G : Multiset α) (P : ι → Multiset α → Prop)
    (h : ∀ p, ∃ S ≤ G, P p S) : ∃ S ≤ G, ∀ᶠ p in (𝒰 : Filter ι), P p S := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have : ∀ᶠ p in (𝒰 : Filter ι), ∀ S ∈ G.powerset.toFinset, ¬ P p S := by
    rw [Filter.eventually_all_finset]
    intro S hS
    rw [Multiset.mem_toFinset, Multiset.mem_powerset] at hS
    exact Ultrafilter.eventually_not.2 (hc S hS)
  obtain ⟨p, hp⟩ := this.exists
  obtain ⟨S, hS, hP⟩ := h p
  exact hp S (by rw [Multiset.mem_toFinset, Multiset.mem_powerset]; exact hS) hP

theorem map_inj {α β : Type} (f : α → β) (S : Multiset α) :
    ∀ T : Multiset α, Set.InjOn f {x | x ∈ S ∨ x ∈ T} → S.map f = T.map f → S = T := by
  induction S using Multiset.induction_on with
  | empty => intro T _ h; exact (Multiset.map_eq_zero.1 h.symm).symm
  | cons a S ih =>
    intro T hi h
    have : f a ∈ T.map f := by rw [← h]; simp
    obtain ⟨b, hb, hab⟩ := Multiset.mem_map.1 this
    have hba : b = a := hi (Or.inr hb) (Or.inl (Multiset.mem_cons_self a S)) hab
    subst hba
    rw [← Multiset.cons_erase hb] at h ⊢
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.cons_inj_right] at h
    rw [ih _ (fun x hx y hy => hi (hx.imp Multiset.mem_cons_of_mem Multiset.mem_of_mem_erase)
      (hy.imp Multiset.mem_cons_of_mem Multiset.mem_of_mem_erase)) h]

end UltrafilterLimitHom₂
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterLimitHom₂
open CyclicBaseChange (tn)
variable {n : ℕ}

def mc (S : Multiset ℂ) : MonoidAlgebra ℤ ℂ := (S.map fun z => MonoidAlgebra.single z (1 : ℤ)).sum

def multisetToMonoidAlgebraHom : Multiset ℂ →+ MonoidAlgebra ℤ ℂ where
  toFun := mc
  map_zero' := by simp [mc]
  map_add' := fun a b => by simp [mc]

@[simp] theorem mc_cons (a : ℂ) (S : Multiset ℂ) : mc (a ::ₘ S) = MonoidAlgebra.single a 1 + mc S := by
  simp [mc]

theorem mc_map_mul (a : ℂ) (T : Multiset ℂ) :
    mc (T.map (a * ·)) = MonoidAlgebra.single a 1 * mc T := by
  induction T using Multiset.induction_on with
  | empty => simp [mc]
  | cons b T ih => simp [ih, mul_add, MonoidAlgebra.single_mul_single]

theorem mc_tensor_eq_mul (S T : Multiset ℂ) : mc (tn S T) = mc S * mc T := by
  induction S using Multiset.induction_on with
  | empty => simp [mc, tn]
  | cons a S ih =>
    have : tn (a ::ₘ S) T = T.map (a * ·) + tn S T := by simp [tn]
    rw [this, show mc (T.map (a * ·) + tn S T) = mc (T.map (a * ·)) + mc (tn S T) from
      map_add multisetToMonoidAlgebraHom _ _, ih, mc_map_mul, mc_cons, add_mul]

theorem coeff_mc (S : Multiset ℂ) (z : ℂ) : (mc S).coeff z = S.count z := by
  induction S using Multiset.induction_on with
  | empty => simp [mc]
  | cons a S ih =>
    rw [mc_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, MonoidAlgebra.coeff_single,
      Multiset.count_cons, Finsupp.single_apply]
    by_cases h : a = z
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

theorem mc_inj {S T : Multiset ℂ} (h : mc S = mc T) : S = T :=
  Multiset.ext.2 fun z => by
    have := congrArg (fun x => x.coeff z) h
    simp only [coeff_mc] at this
    exact_mod_cast this

theorem mc_one : mc {1} = 1 := by simp [mc, MonoidAlgebra.one_def]

theorem mc_sum {B : Type} (r : B →₀ ℤ) (f : B → Multiset ℂ) (hr : ∀ e, 0 ≤ r e) :
    (r.sum fun e m => m • mc (f e)) = mc (r.sum fun e m => m.toNat • f e) := by
  change _ = multisetToMonoidAlgebraHom _
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun e _ => ?_
  show r e • mc (f e) = multisetToMonoidAlgebraHom ((r e).toNat • f e)
  rw [map_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg (hr e)]
  rfl

def lam (x : Fin n → ℂˣ) (w : W n) : ℂ := evC x (laurentMonomial₃ w)

theorem lam_add (x : Fin n → ℂˣ) (a b : W n) : lam x (a + b) = lam x a * lam x b := by
  simp [lam, laurentMonomial_add, map_mul]

theorem lam_zero (x : Fin n → ℂˣ) : lam x 0 = 1 := by simp [lam]

theorem lam_ne (x : Fin n → ℂˣ) (w : W n) : lam x w ≠ 0 := by
  rw [lam, evalUnits_monomial]; exact Units.ne_zero _

theorem weightEval_unitVector (x : Fin n → ℂˣ) (r : Fin n) : lam x (er r) = x r := by
  simp [lam, evalUnits_monomial, er, Pi.single_apply]

theorem lam_neg_basisWeight_eq_conj (x : Fin n → ℂˣ) (r : Fin n) (h : ‖(x r : ℂ)‖ = 1) : lam x (-er r) = conj (x r : ℂ) := by
  have h1 : lam x (-er r) * lam x (er r) = 1 := by rw [← lam_add, neg_add_cancel, lam_zero]
  rw [weightEval_unitVector] at h1
  have h2 : conj (x r : ℂ) * (x r : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
  exact mul_right_cancel₀ (Units.ne_zero (x r)) (h1.trans h2.symm)

def tw (S T : Multiset (W n)) : Multiset (W n) := S.bind fun a => T.map (a + ·)

theorem map_tw (x : Fin n → ℂˣ) (S T : Multiset (W n)) :
    (tw S T).map (lam x) = tn (S.map (lam x)) (T.map (lam x)) := by
  simp [tw, tn, Multiset.map_bind, Multiset.bind_map, lam_add]

def gp (S : Multiset (W n)) : ℕ → Multiset (W n)
  | 0 => {0}
  | k + 1 => tw (gp S k) S

theorem mc_tensorPower_eq_pow (x : Fin n → ℂˣ) (S : Multiset (W n)) (k : ℕ) :
    mc ((gp S k).map (lam x)) = mc (S.map (lam x)) ^ k := by
  induction k with
  | zero => simp [gp, lam_zero, mc_one]
  | succ k ih => rw [gp, map_tw, mc_tensor_eq_mul, ih, pow_succ]

theorem deg_tw {S T : Multiset (W n)} {d d' : ℤ} (hS : ∀ w ∈ S, ∑ i, w i = d)
    (hT : ∀ w ∈ T, ∑ i, w i = d') : ∀ w ∈ tw S T, ∑ i, w i = d + d' := by
  intro w hw
  simp only [tw, Multiset.mem_bind, Multiset.mem_map] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := hw
  simp [Finset.sum_add_distrib, hS a ha, hT b hb]

theorem degree_of_mem_tensorPower {S : Multiset (W n)} {d : ℤ} (hS : ∀ w ∈ S, ∑ i, w i = d) (k : ℕ) :
    ∀ w ∈ gp S k, ∑ i, w i = k * d := by
  induction k with
  | zero => intro w hw; simp [gp] at hw; simp [hw]
  | succ k ih =>
    intro w hw
    rw [deg_tw ih hS w hw]; push_cast; ring

end UltrafilterLimitHom₂
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterLimitHom₂
open CyclicBaseChange (tn)
variable {n : ℕ}

def E1 (n : ℕ) : Multiset (W n) := Finset.univ.val.map er
def E2 (n : ℕ) : Multiset (W n) := Finset.univ.val.map fun r => -er r

theorem deg_E1 : ∀ w ∈ E1 n, ∑ i, w i = 1 := by
  intro w hw; simp only [E1, Multiset.mem_map] at hw; obtain ⟨r, _, rfl⟩ := hw; simp [er]

theorem deg_E2 : ∀ w ∈ E2 n, ∑ i, w i = -1 := by
  intro w hw; simp only [E2, Multiset.mem_map] at hw; obtain ⟨r, _, rfl⟩ := hw; simp [er]

theorem monomialSum_E1 : ms (E1 n) = e1 n := by
  simp only [ms, E1, e1, Multiset.map_map]; rfl

theorem monomialSum_E2 : ms (E2 n) = bar (e1 n) := by
  rw [e1, map_sum]; simp only [bar_laurentMonomial, ms, E2, Multiset.map_map]; rfl

variable {R B ι : Type} [CommRing R] {D : Dat R B}

theorem psi_pi (L : Loc D n ι) (p : ι) : L.ψ p L.π = (E1 n).map (lam (L.α p)) := by
  rw [L.ψπ, E1, Multiset.map_map]; congr 1; funext r; simp [Function.comp, weightEval_unitVector]

theorem psi_dual_generator (L : Loc D n ι) (p : ι) : L.ψ p (D.d L.π) = (E2 n).map (lam (L.α p)) := by
  rw [L.dual, L.ψπ, E2, Multiset.map_map, Multiset.map_map]; congr 1; funext r
  simp [Function.comp, lam_neg_basisWeight_eq_conj _ r (L.unit p r)]

theorem exG (L : Loc D n ι) (ρ : B) :
    ∃ G : Multiset (W n), (∀ w ∈ G, ∑ i, w i = L.deg ρ) ∧
      ∀ p, ∃ S ≤ G, L.ψ p ρ = S.map (lam (L.α p)) := by
  obtain ⟨i, j, hij⟩ := D.gen ρ
  have hθ : D.θ D.π = D.b (D.d L.π) := by rw [L.hπ, D.θb]
  rw [hθ, L.hπ] at hij
  have hnh := nonneg_homogeneous_pow_mul_pow D.toBased L.deg L.degm L.degOne₂ L.π (D.d L.π) i j
  have hd : L.deg ρ = i - j := by rw [(hnh ρ).2 hij.ne', L.degDual, L.degπ]; ring
  refine ⟨tw (gp (E1 n) i) (gp (E2 n) j), fun w hw => ?_, fun p => ?_⟩
  · rw [deg_tw (degree_of_mem_tensorPower deg_E1 i) (degree_of_mem_tensorPower deg_E2 j) w hw, hd]; ring
  obtain ⟨Ψ, hΨb, hΨ⟩ := mkHom D.toBased (fun ρ => mc (L.ψ p ρ))
    (by show mc (L.ψ p D.o) = 1; rw [L.one, mc_one])
    (fun a c => by rw [mc_sum _ _ (D.pos a c), ← L.mul p a c, mc_tensor_eq_mul])
  have hP : Ψ (D.b L.π ^ i * D.b (D.d L.π) ^ j) =
      mc ((tw (gp (E1 n) i) (gp (E2 n) j)).map (lam (L.α p))) := by
    rw [map_tw, mc_tensor_eq_mul, mc_tensorPower_eq_pow, mc_tensorPower_eq_pow, ← psi_pi, ← psi_dual_generator, map_mul, map_pow, map_pow, hΨb, hΨb]
  rw [hΨ, mc_sum _ _ (fun e => (hnh e).1)] at hP
  apply le_map
  rw [← mc_inj hP]
  have hs : ρ ∈ (D.b.repr (D.b L.π ^ i * D.b (D.d L.π) ^ j)).support :=
    Finsupp.mem_support_iff.2 hij.ne'
  obtain ⟨k, hk⟩ : ∃ k, (D.b.repr (D.b L.π ^ i * D.b (D.d L.π) ^ j) ρ).toNat = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  calc L.ψ p ρ ≤ (D.b.repr (D.b L.π ^ i * D.b (D.d L.π) ^ j) ρ).toNat • L.ψ p ρ := by
        rw [hk, succ_nsmul]; exact le_add_self
    _ ≤ _ := Finset.single_le_sum
        (f := fun e => (D.b.repr (D.b L.π ^ i * D.b (D.d L.π) ^ j) e).toNat • L.ψ p e)
        (fun e _ => Multiset.zero_le _) hs

theorem inj_ev {α : ι → Fin n → ℂˣ} {𝓕 : Filter ι} (hI : Indep α 𝓕) (F : Finset (W n)) (d : ℤ)
    (hF : ∀ w ∈ F, ∑ i, w i = d) : ∀ᶠ p in 𝓕, Set.InjOn (lam (α p)) F := by
  have : ∀ᶠ p in 𝓕, ∀ w ∈ F, ∀ w' ∈ F, w ≠ w' → lam (α p) w ≠ lam (α p) w' := by
    rw [eventually_all_finset]; intro w hw
    rw [eventually_all_finset]; intro w' hw'
    by_cases h : w = w'
    · exact Eventually.of_forall fun p h' => absurd h h'
    · have hs : ∑ i, (w - w') i = 0 := by
        simp [Finset.sum_sub_distrib, hF w hw, hF w' hw']
      filter_upwards [hI (w - w') (sub_ne_zero.2 h) hs] with p hp _ he
      apply hp
      change lam (α p) (w - w') = 1
      have h3 : lam (α p) (w - w') * lam (α p) w' = 1 * lam (α p) w' := by
        rw [← lam_add, sub_add_cancel, he, one_mul]
      exact (mul_left_inj' (lam_ne _ _)).1 h3
  filter_upwards [this] with p hp w hw w' hw' he
  by_contra h; exact hp w hw w' hw' h he

theorem meq {α : ι → Fin n → ℂˣ} {𝓕 : Filter ι} [𝓕.NeBot] (hI : Indep α 𝓕) (S T : Multiset (W n))
    (d : ℤ) (hS : ∀ w ∈ S, ∑ i, w i = d) (hT : ∀ w ∈ T, ∑ i, w i = d)
    (h : ∀ᶠ p in 𝓕, S.map (lam (α p)) = T.map (lam (α p))) : S = T := by
  have hi := inj_ev hI (S.toFinset ∪ T.toFinset) d (by
    intro w hw; simp only [Finset.mem_union, Multiset.mem_toFinset] at hw
    rcases hw with hw | hw; exacts [hS w hw, hT w hw])
  obtain ⟨p, hp1, hp2⟩ := (hi.and h).exists
  exact map_inj _ S T (hp1.mono fun x hx => by simpa using hx) hp2

theorem exC (L : Loc D n ι) (𝒰 : Ultrafilter ι) : ∃ c : B → Multiset (W n), ∀ ρ,
    (∀ w ∈ c ρ, ∑ i, w i = L.deg ρ) ∧ ∀ᶠ p in (𝒰 : Filter ι), L.ψ p ρ = (c ρ).map (lam (L.α p)) := by
  have : ∀ ρ, ∃ S : Multiset (W n), (∀ w ∈ S, ∑ i, w i = L.deg ρ) ∧
      ∀ᶠ p in (𝒰 : Filter ι), L.ψ p ρ = S.map (lam (L.α p)) := fun ρ => by
    obtain ⟨G, hG, hp⟩ := exG L ρ
    obtain ⟨S, hS, hev⟩ := exists_le_eventually_ultrafilter 𝒰 G (fun p S => L.ψ p ρ = S.map (lam (L.α p))) hp
    exact ⟨S, fun w hw => hG w (Multiset.mem_of_le hS hw), hev⟩
  choose c hc using this
  exact ⟨c, hc⟩

def monomialSumHom : Multiset (W n) →+ IntLaurentPolynomialRing n where
  toFun := ms
  map_zero' := monomialSum_zero
  map_add' := monomialSum_add

theorem sum_smul_monomialSum {B : Type} (r : B →₀ ℤ) (f : B → Multiset (W n)) (hr : ∀ e, 0 ≤ r e) :
    (r.sum fun e m => m • ms (f e)) = ms (r.sum fun e m => m.toNat • f e) := by
  change _ = monomialSumHom _
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun e _ => ?_
  show r e • ms (f e) = monomialSumHom ((r e).toNat • f e)
  rw [map_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg (hr e)]
  rfl

theorem weights_act (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : weightMultiset₂ (act s f) = (weightMultiset₂ f).map (pw s) := by
  ext w
  have hinj : Function.Injective (pw s) := fun a b h => by
    rw [← permWeight_inv_permWeight s a, h, permWeight_inv_permWeight]
  conv_rhs => rw [← permWeight_permWeight_inv s w]
  rw [Multiset.count_map_eq_count' _ _ hinj, count_weights_eq_toNat_coeff, count_weights_eq_toNat_coeff, coeff_act]

theorem mass_act (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : mass (act s f) = mass f := by
  have : massHom.comp (act s) = (massHom : IntLaurentPolynomialRing n →+* ℤ) := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, act_laurentMonomial]; simp [massHom, laurentMonomial₃]
  rw [mass_eq, mass_eq, ← RingHom.comp_apply, this]

theorem weightEval_permWeight (x : Fin n → ℂˣ) (s : Perm (Fin n)) (w : W n) :
    lam x (pw s w) = evC (x ∘ s) (laurentMonomial₃ w) := by
  rw [lam, ← act_laurentMonomial, evalUnits_perm_act]

end UltrafilterLimitHom₂
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open UltrafilterLimitHom₂

theorem ult : UltralimitsAreSheets := by
  intro n R B _ D ι L
  refine ⟨fun p ρ y hy => ?_, fun 𝒰 hI => ?_⟩
  · obtain ⟨G, -, hG⟩ := exG L ρ
    obtain ⟨S, -, hS⟩ := hG p
    rw [hS, Multiset.mem_map] at hy
    obtain ⟨w, -, rfl⟩ := hy
    exact ⟨w, rfl⟩
  obtain ⟨c, hc⟩ := exC L 𝒰
  have h0 : c D.o = {0} := meq hI _ _ 0 (fun w hw => ((hc D.o).1 w hw).trans L.degOne₂) (by simp)
    (by filter_upwards [(hc D.o).2] with p hp; rw [← hp, L.one]; simp [lam_zero])
  have hπ : c L.π = E1 n := meq hI _ _ 1 (fun w hw => ((hc L.π).1 w hw).trans L.degπ) deg_E1
    (by filter_upwards [(hc L.π).2] with p hp; rw [← hp, psi_pi])
  have hdπ : c (D.d L.π) = E2 n := meq hI _ _ (-1)
    (fun w hw => ((hc _).1 w hw).trans (by rw [L.degDual, L.degπ])) deg_E2
    (by filter_upwards [(hc _).2] with p hp; rw [← hp, psi_dual_generator])
  have hm : ∀ a e, (D.b.repr (D.b a * D.b e)).sum (fun f m => m • ms (c f)) = ms (c a) * ms (c e) := by
    intro a e
    rw [sum_smul_monomialSum _ _ (D.pos a e), ← monomialSum_bind_add]
    congr 1
    refine meq hI _ _ (L.deg a + L.deg e) ?_ (deg_tw (hc a).1 (hc e).1) ?_
    · intro w hw
      rw [Finsupp.sum, Multiset.mem_sum] at hw
      obtain ⟨f, hf, hw⟩ := hw
      rw [← L.degm a e f (Finsupp.mem_support_iff.1 hf)]
      exact (hc f).1 w (Multiset.mem_of_mem_nsmul hw)
    · have hsupp := (Filter.eventually_all_finset (D.b.repr (D.b a * D.b e)).support).2
        fun f _ => (hc f).2
      filter_upwards [hsupp, (hc a).2, (hc e).2] with p hp ha he
      show _ = (tw (c a) (c e)).map _
      rw [map_tw, ← ha, ← he, L.mul]
      change Multiset.mapAddMonoidHom (lam (L.α p)) _ = _
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun f hf => ?_
      rw [map_nsmul, hp f hf]; rfl
  obtain ⟨φ, hφb, -⟩ := mkHom D.toBased (fun ρ => ms (c ρ))
    (by show ms (c D.o) = 1; rw [h0]; simp [ms]) hm
  have hφ : ∀ a, φ (D.b a) = ms (c a) := fun a => hφb a
  have hθπ : D.θ D.π = D.b (D.d L.π) := by rw [L.hπ, D.θb]
  refine ⟨φ, ?_, fun ρ => ⟨fun w hw => ?_, ?_⟩⟩
  · show (∀ a, HasNonnegCoeffs (φ (D.b a)) ∧ φ (D.b a) ≠ 0) ∧ φ D.π = e1 n ∧ φ (D.θ D.π) = bar (e1 n)
    refine ⟨fun a => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hφ]; exact HasNonnegCoeffs.ms _
    · rw [hφ]; intro h
      obtain ⟨p, hp⟩ := (hc a).2.exists
      have h1 : ((c a).card : ℤ) = 0 := by rw [← mass_monomialSum, h]; simp [mass]
      have h2 := congrArg Multiset.card hp
      rw [Multiset.card_map, L.card] at h2
      have := L.pos a
      omega
    · rw [L.hπ, hφ, hπ, monomialSum_E1]
    · rw [hθπ, hφ, hdπ, monomialSum_E2]
  · rw [hφ, coeff_monomialSum] at hw
    exact (hc ρ).1 w (Multiset.count_ne_zero.1 (by exact_mod_cast hw))
  · filter_upwards [(hc ρ).2] with p hp
    rw [hφ, weights_monomialSum, hp]; rfl

theorem a3 : A3 := by
  intro hU n R B _ D ι L 𝓕 hF hI
  have hIu : ∀ 𝒰 : Ultrafilter ι, (𝒰 : Filter ι) ≤ 𝓕 → Indep L.α 𝒰 :=
    fun 𝒰 h β h1 h2 => h (hI β h1 h2)
  obtain ⟨φ, hφ, hφρ⟩ := (hU n R B D ι L).2 (Ultrafilter.of 𝓕) (hIu _ (Ultrafilter.of_le 𝓕))
  refine ⟨⟨φ, hφ⟩, fun g => ⟨fun ρ => ?_, fun F0 => ?_⟩⟩
  · obtain ⟨s, hs⟩ := g.uniq φ hφ
    have hSh : (∀ a, HasNonnegCoeffs (φ (D.b a)) ∧ φ (D.b a) ≠ 0) ∧ φ D.π = e1 n ∧ φ (D.θ D.π) = bar (e1 n) := hφ
    have hN : HasNonnegCoeffs (φ (D.b ρ)) := (hSh.1 ρ).1
    obtain ⟨p, hp⟩ := (hφρ ρ).2.exists
    refine ⟨?_, fun w hw => ?_⟩
    · rw [← mass_act s, ← hs, ← card_weights_eq_mass hN, ← L.card p ρ, hp, Multiset.card_map]
    · have h1 : (φ (D.b ρ)).coeff (pw s w) ≠ 0 := by rwa [hs, coeff_act, permWeight_inv_permWeight]
      rw [← (hφρ ρ).1 _ h1]
      simp only [permWeight_apply₂]
      exact (Equiv.sum_comp s⁻¹ w).symm
  · by_contra hc
    rw [Filter.not_eventually, Filter.frequently_iff_neBot] at hc
    obtain ⟨𝒰, hle⟩ := @Ultrafilter.exists_le _ _ hc
    obtain ⟨φ', hφ', hρ'⟩ := (hU n R B D ι L).2 𝒰 (hIu _ (hle.trans inf_le_left))
    obtain ⟨s, hs⟩ := g.uniq φ' hφ'
    have hgood := (eventually_all_finset F0).2 fun ρ _ => (hρ' ρ).2
    obtain ⟨p, hp1, hp2⟩ :=
      (Filter.Eventually.and (hle (mem_inf_of_right (mem_principal_self _))) hgood).exists
    apply hp1
    refine ⟨s, fun ρ hρ => ?_⟩
    rw [hp2 ρ hρ, hs, weights_act, Multiset.map_map]
    congr 1; funext w
    show evC (L.α p) (laurentMonomial₃ (pw s w)) = _
    rw [← act_laurentMonomial, evalUnits_perm_act]

end SchurFunctorLifts

end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SaturatedSubgroupLinearForm
open UltrafilterLimitHom₂
variable {n : ℕ} {ι : Type}

theorem lam_neg (x : Fin n → ℂˣ) (a : W n) (h : lam x a = 1) : lam x (-a) = 1 := by
  have := lam_add x (-a) a
  rwa [neg_add_cancel, lam_zero, h, mul_one, eq_comm] at this

theorem lam_nsmul (x : Fin n → ℂˣ) (a : W n) (m : ℕ) : lam x (m • a) = lam x a ^ m := by
  induction m with
  | zero => simp [lam_zero]
  | succ m ih => rw [succ_nsmul, lam_add, ih, pow_succ]

theorem lam_eq (x : Fin n → ℂˣ) {v w : W n} : lam x (v - w) = 1 ↔ lam x v = lam x w := by
  have h : lam x v = lam x (v - w) * lam x w := by rw [← lam_add, sub_add_cancel]
  constructor
  · intro e; rw [h, e, one_mul]
  · intro e
    rw [e] at h
    exact (mul_right_cancel₀ (lam_ne x w) ((one_mul _).trans h)).symm

def UltrafilterRelationLattice (𝒰 : Ultrafilter ι) (x : ι → Fin n → ℂˣ) : AddSubgroup (W n) where
  carrier := {β | ∑ i, β i = 0 ∧ ∀ᶠ p in (𝒰 : Filter ι), lam (x p) β = 1}
  zero_mem' := ⟨by simp, Eventually.of_forall fun p => lam_zero _⟩
  add_mem' := fun {a b} ha hb => ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1], by
    filter_upwards [ha.2, hb.2] with p h1 h2
    rw [lam_add, h1, h2, one_mul]⟩
  neg_mem' := fun {a} ha => ⟨by simp [ha.1], by
    filter_upwards [ha.2] with p h1
    exact lam_neg _ _ h1⟩

theorem mem_ultrafilterRelationLattice {𝒰 : Ultrafilter ι} {x : ι → Fin n → ℂˣ} {β : W n} :
    β ∈ UltrafilterRelationLattice 𝒰 x ↔ ∑ i, β i = 0 ∧ ∀ᶠ p in (𝒰 : Filter ι), lam (x p) β = 1 := Iff.rfl

theorem mem_Ls_of_nsmul_mem {𝒰 : Ultrafilter ι} {x : ι → Fin n → ℂˣ} (hS : EventuallyNoNontrivialRootOfUnity x (𝒰 : Filter ι)) (m : ℕ) (β : W n)
    (hm : 0 < m) (h : m • β ∈ UltrafilterRelationLattice 𝒰 x) : β ∈ UltrafilterRelationLattice 𝒰 x := by
  obtain ⟨h1, h2⟩ := mem_ultrafilterRelationLattice.1 h
  have h0 : ∑ i, β i = 0 := by
    have : (m : ℤ) * ∑ i, β i = 0 := by
      rw [Finset.mul_sum, ← h1]
      exact Finset.sum_congr rfl fun i _ => by simp
    rcases mul_eq_zero.1 this with h | h
    · omega
    · exact h
  refine mem_ultrafilterRelationLattice.2 ⟨h0, ?_⟩
  filter_upwards [hS β h0, h2] with p h3 h4
  refine h3 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩)
  rw [lam_nsmul] at h4
  exact h4

theorem ex_eq (𝒰 : Ultrafilter ι) {X : Type} (T : Multiset X) (f : ι → X → ℂ) (z : ι → ℂ)
    (h : ∀ᶠ p in (𝒰 : Filter ι), z p ∈ T.map (f p)) :
    ∃ y ∈ T, ∀ᶠ p in (𝒰 : Filter ι), z p = f p y := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have : ∀ᶠ p in (𝒰 : Filter ι), ∀ y ∈ T.toFinset, ¬ z p = f p y := by
    rw [Filter.eventually_all_finset]
    intro y hy
    exact Ultrafilter.eventually_not.2 (hc y (Multiset.mem_toFinset.1 hy))
  obtain ⟨p, hp, hp2⟩ := (this.and h).exists
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 hp2
  exact hp y (Multiset.mem_toFinset.2 hy) e.symm

theorem eq_mod (𝒰 : Ultrafilter ι) (x : ι → Fin n → ℂˣ) {X : Type} (q : W n → X)
    (hq : ∀ v w, v - w ∈ UltrafilterRelationLattice 𝒰 x → q v = q w) (d : ℤ) (S : Multiset (W n)) :
    ∀ T : Multiset (W n), (∀ w ∈ S, ∑ i, w i = d) → (∀ w ∈ T, ∑ i, w i = d) →
      (∀ᶠ p in (𝒰 : Filter ι), S.map (lam (x p)) = T.map (lam (x p))) → S.map q = T.map q := by
  induction S using Multiset.induction_on with
  | empty =>
    intro T _ _ h
    obtain ⟨p, hp⟩ := h.exists
    have : T = 0 := by simpa using hp.symm
    simp [this]
  | cons v S ih =>
    intro T hS hT h
    obtain ⟨y, hy, hev⟩ := ex_eq 𝒰 T (fun p => lam (x p)) (fun p => lam (x p) v) (by
      filter_upwards [h] with p hp
      rw [← hp]; simp)
    have hv := hS v (Multiset.mem_cons_self v S)
    have hmem : v - y ∈ UltrafilterRelationLattice 𝒰 x := mem_ultrafilterRelationLattice.2 ⟨by simp [Finset.sum_sub_distrib, hv, hT y hy], by
      filter_upwards [hev] with p hp
      exact (lam_eq _).2 hp⟩
    have hT' : T = y ::ₘ T.erase y := (Multiset.cons_erase hy).symm
    rw [hT', Multiset.map_cons, Multiset.map_cons, hq v y hmem, Multiset.cons_inj_right]
    refine ih _ (fun w hw => hS w (Multiset.mem_cons_of_mem hw))
      (fun w hw => hT w (Multiset.mem_of_mem_erase hw)) ?_
    filter_upwards [h, hev] with p hp hp2
    rw [hT', Multiset.map_cons, Multiset.map_cons, hp2, Multiset.cons_inj_right] at hp
    exact hp

theorem map_pull {X Y Z : Type} (f : X → Y) (g : X → Z) (A : Multiset X) :
    ∀ B : Multiset X, A.map f = B.map f → (∀ v ∈ A, ∀ w ∈ B, f v = f w → g v = g w) →
      A.map g = B.map g := by
  induction A using Multiset.induction_on with
  | empty =>
    intro B h _
    have : B = 0 := by simpa using h.symm
    simp [this]
  | cons v A ih =>
    intro B h hc
    have hm : f v ∈ B.map f := by rw [← h]; simp
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 hm
    have hB : B = y ::ₘ B.erase y := (Multiset.cons_erase hy).symm
    rw [hB, Multiset.map_cons, Multiset.map_cons, e, Multiset.cons_inj_right] at h
    rw [hB, Multiset.map_cons, Multiset.map_cons,
      hc v (Multiset.mem_cons_self v A) y hy e.symm, Multiset.cons_inj_right]
    exact ih _ h fun a ha b hb => hc a (Multiset.mem_cons_of_mem ha) b (Multiset.mem_of_mem_erase hb)

def dt (a : Fin n → ℤ) (w : W n) : W 1 := fun _ => ∑ i, w i * a i

theorem specialize_monomial_eq_monomial_dot (a : Fin n → ℤ) (w : W n) : spec a (laurentMonomial₃ w) = laurentMonomial₃ (dt a w) := by
  simp [spec, laurentMonomial₃, AddMonoidAlgebra.mapDomainRingHom_apply]
  rfl

theorem specialize_monomialSum (a : Fin n → ℤ) (S : Multiset (W n)) : spec a (ms S) = ms (S.map (dt a)) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons v S ih => simp [ih, specialize_monomial_eq_monomial_dot]

theorem spec_comp (a : Fin n → ℤ) (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) :
    spec (a ∘ s) f = spec a (act s f) := by
  have : spec (a ∘ s) = (spec a).comp (act s) := laurent_ringHom_ext_monomial fun w => by
    rw [RingHom.comp_apply, act_laurentMonomial, specialize_monomial_eq_monomial_dot, specialize_monomial_eq_monomial_dot]
    congr 1
    funext _
    simp only [dt, permWeight_apply₂, Function.comp]
    exact (Finset.sum_congr rfl fun i _ => by simp).trans (Equiv.sum_comp s fun i => w (s⁻¹ i) * a i)
  rw [this]; rfl

end SaturatedSubgroupLinearForm
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SaturatedSubgroupLinearForm
open UltrafilterLimitHom₂
variable {n : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B}

theorem dot_eq_of_sub_mem_relationLattice {𝒰 : Ultrafilter ι} {x : ι → Fin n → ℂˣ} {a : Fin n → ℤ}
    (ha : ∀ w ∈ UltrafilterRelationLattice 𝒰 x, ∑ i, w i * a i = 0) (v w : W n) (h : v - w ∈ UltrafilterRelationLattice 𝒰 x) : dt a v = dt a w := by
  funext _
  have := ha _ h
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at this
  exact sub_eq_zero.1 this

theorem spec_eq {𝒰 : Ultrafilter ι} {x : ι → Fin n → ℂˣ} {a : Fin n → ℤ}
    (ha : ∀ w ∈ UltrafilterRelationLattice 𝒰 x, ∑ i, w i * a i = 0) (d : ℤ) (S T : Multiset (W n))
    (hS : ∀ w ∈ S, ∑ i, w i = d) (hT : ∀ w ∈ T, ∑ i, w i = d)
    (h : ∀ᶠ p in (𝒰 : Filter ι), S.map (lam (x p)) = T.map (lam (x p))) :
    spec a (ms S) = spec a (ms T) := by
  rw [specialize_monomialSum, specialize_monomialSum, eq_mod 𝒰 x (dt a) (dot_eq_of_sub_mem_relationLattice ha) d S T hS hT h]

theorem ex_phi (L : Loc D n ι) (𝒰 : Ultrafilter ι) (c : B → Multiset (W n))
    (hc : ∀ ρ, (∀ w ∈ c ρ, ∑ i, w i = L.deg ρ) ∧
      ∀ᶠ p in (𝒰 : Filter ι), L.ψ p ρ = (c ρ).map (lam (L.α p)))
    (a : Fin n → ℤ) (ha : ∀ w ∈ UltrafilterRelationLattice 𝒰 L.α, ∑ i, w i * a i = 0) :
    ∃ φ : R →+* IntLaurentPolynomialRing 1, ∀ ρ, φ (D.b ρ) = spec a (ms (c ρ)) := by
  have h0 : spec a (ms (c D.o)) = 1 := by
    rw [spec_eq ha 0 (c D.o) {0} (fun w hw => ((hc D.o).1 w hw).trans L.degOne₂) (by simp)
      (by filter_upwards [(hc D.o).2] with p hp; rw [← hp, L.one]; simp [lam_zero])]
    simp [ms]
  have hm : ∀ u e, (D.b.repr (D.b u * D.b e)).sum (fun f m => m • spec a (ms (c f))) =
      spec a (ms (c u)) * spec a (ms (c e)) := by
    intro u e
    have h1 : (D.b.repr (D.b u * D.b e)).sum (fun f m => m • spec a (ms (c f))) =
        spec a ((D.b.repr (D.b u * D.b e)).sum fun f m => m • ms (c f)) := by
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun f _ => (map_zsmul _ _ _).symm
    rw [h1, sum_smul_monomialSum _ _ (D.pos u e), ← map_mul (spec a), ← monomialSum_bind_add]
    refine spec_eq ha (L.deg u + L.deg e) _ _ ?_ (deg_tw (hc u).1 (hc e).1) ?_
    · intro w hw
      rw [Finsupp.sum, Multiset.mem_sum] at hw
      obtain ⟨f, hf, hw⟩ := hw
      rw [← L.degm u e f (Finsupp.mem_support_iff.1 hf)]
      exact (hc f).1 w (Multiset.mem_of_mem_nsmul hw)
    · have hsupp := (Filter.eventually_all_finset (D.b.repr (D.b u * D.b e)).support).2
        fun f _ => (hc f).2
      filter_upwards [hsupp, (hc u).2, (hc e).2] with p hp hu he
      show _ = (tw (c u) (c e)).map _
      rw [map_tw, ← hu, ← he, L.mul]
      change Multiset.mapAddMonoidHom (lam (L.α p)) _ = _
      rw [map_finsuppSum]
      refine (Finsupp.sum_congr fun f hf => ?_).symm
      rw [map_nsmul, hp f hf]; rfl
  obtain ⟨φ, hφ, -⟩ := mkHom D.toBased (fun ρ => spec a (ms (c ρ))) h0 hm
  exact ⟨φ, hφ⟩

end SaturatedSubgroupLinearForm
open SaturatedSubgroupLinearForm UltrafilterLimitHom₂

theorem a3' : A3' := by
  intro hA n R B _ D ι L hn g 𝓕 hS _ F0
  by_contra hbad
  rw [Filter.not_eventually, Filter.frequently_iff_neBot] at hbad
  obtain ⟨𝒰, hle⟩ := @Ultrafilter.exists_le _ _ hbad
  have hS' : EventuallyNoNontrivialRootOfUnity L.α (𝒰 : Filter ι) := fun β h0 =>
    Filter.Eventually.filter_mono (hle.trans inf_le_left) (hS β h0)
  obtain ⟨c, hc⟩ := exC L 𝒰
  let T : B → Perm (Fin n) → Multiset (W n) := fun ρ s => weightMultiset₂ (act s (g.k (D.b ρ)))
  let E0 : Finset (W n) := F0.biUnion fun ρ => Finset.univ.biUnion fun s =>
    ((c ρ).toFinset ×ˢ (T ρ s).toFinset).image fun v => v.1 - v.2
  have hE0 : ∀ ρ ∈ F0, ∀ s, ∀ v ∈ c ρ, ∀ w ∈ T ρ s, v - w ∈ E0 := by
    intro ρ hρ s v hv w hw
    refine Finset.mem_biUnion.2 ⟨ρ, hρ, Finset.mem_biUnion.2 ⟨s, Finset.mem_univ s,
      Finset.mem_image.2 ⟨(v, w), ?_, rfl⟩⟩⟩
    exact Finset.mem_product.2 ⟨Multiset.mem_toFinset.2 hv, Multiset.mem_toFinset.2 hw⟩
  obtain ⟨a, ha, hne⟩ := sep (UltrafilterRelationLattice 𝒰 L.α) (fun m β hm h => mem_Ls_of_nsmul_mem hS' m β hm h)
    (E0.filter fun e => e ∉ UltrafilterRelationLattice 𝒰 L.α) (fun e he => (Finset.mem_filter.1 he).2)
  obtain ⟨φ, hφ⟩ := ex_phi L 𝒰 c hc a ha
  have hθπ : D.θ D.π = D.b (D.d L.π) := by rw [L.hπ, D.θb]
  have hpos : ∀ ρ, HasNonnegCoeffs (φ (D.b ρ)) ∧ φ (D.b ρ) ≠ 0 := by
    intro ρ
    rw [hφ, specialize_monomialSum]
    refine ⟨HasNonnegCoeffs.ms _, fun h => ?_⟩
    obtain ⟨p, hp⟩ := (hc ρ).2.exists
    have h1 : (((c ρ).map (dt a)).card : ℤ) = 0 := by rw [← mass_monomialSum, h]; simp [mass]
    have h2 := congrArg Multiset.card hp
    rw [Multiset.card_map, L.card] at h2
    rw [Multiset.card_map] at h1
    have := L.pos ρ
    omega
  have hpi : φ D.π = ∑ i, laurentMonomial₃ fun _ => a i := by
    rw [L.hπ, hφ, spec_eq ha 1 (c L.π) (E1 n) (fun w hw => ((hc L.π).1 w hw).trans L.degπ) deg_E1
      (by filter_upwards [(hc L.π).2] with p hp; rw [← hp, psi_pi]), monomialSum_E1, e1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [specialize_monomial_eq_monomial_dot]
    congr 1
    funext _
    simp [dt, er, Pi.single_apply]
  have hdpi : φ (D.θ D.π) = ∑ i, laurentMonomial₃ fun _ => -a i := by
    rw [hθπ, hφ, spec_eq ha (-1) (c (D.d L.π)) (E2 n)
      (fun w hw => ((hc _).1 w hw).trans (by rw [L.degDual, L.degπ])) deg_E2
      (by filter_upwards [(hc _).2] with p hp; rw [← hp, psi_dual_generator]), monomialSum_E2, e1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bar_laurentMonomial, specialize_monomial_eq_monomial_dot]
    congr 1
    funext _
    simp [dt, er, Pi.single_apply]
  obtain ⟨s, hs⟩ := hA n R B D hn g φ a hpos hpi hdpi
  have hsh : ∀ u, HasNonnegCoeffs (g.k (D.b u)) := fun u =>
    ((show (∀ u, HasNonnegCoeffs (g.k (D.b u)) ∧ g.k (D.b u) ≠ 0) ∧ g.k D.π = e1 n ∧
      g.k (D.θ D.π) = bar (e1 n) from g.sh).1 u).1
  have hmap : ∀ ρ, (c ρ).map (dt a) = (T ρ s).map (dt a) := by
    intro ρ
    have h1 : ms (T ρ s) = act s (g.k (D.b ρ)) := (eq_sum_monomial_weights ((hsh ρ).act s)).symm
    have h2 : ms ((c ρ).map (dt a)) = ms ((T ρ s).map (dt a)) := by
      rw [← specialize_monomialSum, ← specialize_monomialSum, h1, ← hφ, hs, spec_comp]
    have := congrArg weightMultiset₂ h2
    simpa only [weights_monomialSum] using this
  have hgood1 := (eventually_all_finset F0).2 fun ρ _ => (hc ρ).2
  have hgood2 : ∀ᶠ p in (𝒰 : Filter ι), ∀ e ∈ E0, e ∈ UltrafilterRelationLattice 𝒰 L.α → lam (L.α p) e = 1 := by
    rw [eventually_all_finset]
    intro e _
    by_cases h : e ∈ UltrafilterRelationLattice 𝒰 L.α
    · filter_upwards [(mem_ultrafilterRelationLattice.1 h).2] with p hp _ using hp
    · exact Eventually.of_forall fun p h' => absurd h' h
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    (Filter.Eventually.and (hle (mem_inf_of_right (mem_principal_self _)))
      (hgood1.and hgood2)).exists
  apply hp1
  refine ⟨s, fun ρ hρ => ?_⟩
  rw [hp2 ρ hρ, map_pull (dt a) (lam (L.α p)) (c ρ) (T ρ s) (hmap ρ) fun v hv w hw e => ?_]
  · show (weightMultiset₂ (act s (g.k (D.b ρ)))).map _ = _
    rw [weights_act, Multiset.map_map]
    congr 1
    funext w
    exact weightEval_permWeight _ _ _
  · have he := hE0 ρ hρ s v hv w hw
    by_cases h : v - w ∈ UltrafilterRelationLattice 𝒰 L.α
    · exact (lam_eq _).1 (hp3 _ he h)
    · refine absurd ?_ (hne (v - w) (Finset.mem_filter.2 ⟨he, h⟩))
      have h0 := congrFun e 0
      simp only [dt] at h0
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h0, sub_self]

end SchurFunctorLifts

end
end
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace BlockDegree
open UltrafilterLimitHom₂
open CyclicBaseChange (tn)
variable {n r : ℕ}

theorem blockDegrees_add (bk : Fin n → Fin r) (a b : W n) : blockDegrees bk (a + b) = blockDegrees bk a + blockDegrees bk b := by
  funext i; simp [blockDegrees, Finset.sum_add_distrib]

theorem blockDegree_zero (bk : Fin n → Fin r) : blockDegrees bk (0 : W n) = 0 := by
  funext i; simp [blockDegrees]

theorem blockDegree_neg (bk : Fin n → Fin r) (a : W n) : blockDegrees bk (-a) = -blockDegrees bk a := by
  funext i; simp [blockDegrees]

theorem blockDegree_sub (bk : Fin n → Fin r) (a b : W n) : blockDegrees bk (a - b) = blockDegrees bk a - blockDegrees bk b := by
  rw [sub_eq_add_neg, blockDegrees_add, blockDegree_neg, sub_eq_add_neg]

theorem blockDegree_basisWeight (bk : Fin n → Fin r) (j : Fin n) : blockDegrees bk (er j) = Pi.single (bk j) 1 := by
  funext i
  simp only [blockDegrees, er, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : bk j = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem blockDegree_permWeight (bk : Fin n → Fin r) (s : Perm (Fin n)) (w : W n) :
    blockDegrees bk (pw s w) = blockDegrees (bk ∘ s) w := by
  funext i
  simp only [blockDegrees, permWeight_apply₂]
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp s]
  simp

theorem permWeight_unitVector_eq (s : Perm (Fin n)) (j : Fin n) : pw s (er j) = er (s j) := by
  funext x
  simp [er, Pi.single_apply, Equiv.symm_apply_eq]

def BlockBasisWeights (bk : Fin n → Fin r) (i : Fin r) : Multiset (W n) :=
  (Finset.univ.filter fun j => bk j = i).val.map er
def BlockNegativeBasisWeights (bk : Fin n → Fin r) (i : Fin r) : Multiset (W n) :=
  (Finset.univ.filter fun j => bk j = i).val.map fun j => -er j

theorem blockDegrees_of_mem_blockBasisWeights {bk : Fin n → Fin r} {i : Fin r} : ∀ w ∈ BlockBasisWeights bk i, blockDegrees bk w = Pi.single i 1 := by
  intro w hw
  simp only [BlockBasisWeights, Multiset.mem_map] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  have hj2 : bk j = i := by simpa using hj
  rw [blockDegree_basisWeight, hj2]

theorem blockDegrees_of_mem_dualBlockWeights {bk : Fin n → Fin r} {i : Fin r} : ∀ w ∈ BlockNegativeBasisWeights bk i, blockDegrees bk w = -Pi.single i 1 := by
  intro w hw
  simp only [BlockNegativeBasisWeights, Multiset.mem_map] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  have hj2 : bk j = i := by simpa using hj
  rw [blockDegree_neg, blockDegree_basisWeight, hj2]

theorem monomialSum_Eb (bk : Fin n → Fin r) (i : Fin r) : ms (BlockBasisWeights bk i) = ∑ j with bk j = i, laurentMonomial₃ (er j) := by
  simp only [ms, BlockBasisWeights, Multiset.map_map]; rfl

theorem monomialSum_Fb (bk : Fin n → Fin r) (i : Fin r) :
    ms (BlockNegativeBasisWeights bk i) = bar (∑ j with bk j = i, laurentMonomial₃ (er j)) := by
  rw [map_sum]; simp only [bar_laurentMonomial, ms, BlockNegativeBasisWeights, Multiset.map_map]; rfl

theorem unitVector_mem_blockBasisWeights {bk : Fin n → Fin r} {i : Fin r} {m : Fin n} : er m ∈ BlockBasisWeights bk i ↔ bk m = i := by
  simp only [BlockBasisWeights, Multiset.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    have : j = m := by
      have h := congrFun he m
      by_contra hne
      simp [er, Pi.single_apply, Ne.symm hne] at h
    subst this
    simpa using hj
  · intro h
    exact ⟨m, by simpa using h, rfl⟩

theorem tw_le {S G T H : Multiset (W n)} (hS : S ≤ G) (hT : T ≤ H) : tw S T ≤ tw G H := by
  obtain ⟨S', rfl⟩ := Multiset.le_iff_exists_add.1 hS
  obtain ⟨T', rfl⟩ := Multiset.le_iff_exists_add.1 hT
  have : tw (S + S') (T + T') = tw S T + (tw S T' + tw S' (T + T')) := by
    simp [tw, Multiset.add_bind, Multiset.bind_add, add_assoc, add_left_comm]
  rw [this]
  exact Multiset.le_add_right _ _

theorem deg_tw {bk : Fin n → Fin r} {S T : Multiset (W n)} {d d' : Fin r → ℤ}
    (hS : ∀ w ∈ S, blockDegrees bk w = d) (hT : ∀ w ∈ T, blockDegrees bk w = d') :
    ∀ w ∈ tw S T, blockDegrees bk w = d + d' := by
  intro w hw
  simp only [tw, Multiset.mem_bind, Multiset.mem_map] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := hw
  rw [blockDegrees_add, hS a ha, hT b hb]

theorem le_finsupp_sum_toNat_smul {B : Type} (f : B →₀ ℤ) (g : B → Multiset ℂ) (e : B) (h0 : 0 ≤ f e) (h : f e ≠ 0) :
    g e ≤ f.sum fun e m => m.toNat • g e := by
  have hs : e ∈ f.support := Finsupp.mem_support_iff.2 h
  obtain ⟨k, hk⟩ : ∃ k, (f e).toNat = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  calc g e ≤ (f e).toNat • g e := by rw [hk, succ_nsmul]; exact le_add_self
    _ ≤ _ := Finset.single_le_sum (f := fun e => (f e).toNat • g e)
        (fun e _ => Multiset.zero_le _) hs

variable {R B ι : Type} [CommRing R] {D : Dat R B}

theorem psi_pi (L : BlockLocalParameterData D n r ι) (p : ι) (i : Fin r) :
    L.ψ p (L.π i) = (BlockBasisWeights L.bk i).map (lam (L.α p)) := by
  rw [L.ψπ, BlockBasisWeights, Multiset.map_map]; congr 1; funext j; simp [Function.comp, weightEval_unitVector]

theorem psi_dual_block_generator (L : BlockLocalParameterData D n r ι) (p : ι) (i : Fin r) :
    L.ψ p (D.d (L.π i)) = (BlockNegativeBasisWeights L.bk i).map (lam (L.α p)) := by
  rw [L.dual, L.ψπ, BlockNegativeBasisWeights, Multiset.map_map, Multiset.map_map]; congr 1; funext j
  simp [Function.comp, lam_neg_basisWeight_eq_conj _ j (L.unit p j)]

def Good (L : BlockLocalParameterData D n r ι) (ρ : B) : Prop := ∃ G : Multiset (W n),
  (∀ w ∈ G, blockDegrees L.bk w = L.deg ρ) ∧ ∀ p, ∃ S ≤ G, L.ψ p ρ = S.map (lam (L.α p))

theorem good_o (L : BlockLocalParameterData D n r ι) : Good L D.o :=
  ⟨{0}, fun w hw => by rw [Multiset.mem_singleton.1 hw, blockDegree_zero, L.degOne₂],
    fun p => ⟨{0}, le_refl _, by rw [L.one]; simp [lam_zero]⟩⟩

theorem good_pi (L : BlockLocalParameterData D n r ι) (i : Fin r) : Good L (L.π i) :=
  ⟨BlockBasisWeights L.bk i, fun w hw => (blockDegrees_of_mem_blockBasisWeights w hw).trans (L.degπ i).symm,
    fun p => ⟨_, le_refl _, psi_pi L p i⟩⟩

theorem good_d_pi (L : BlockLocalParameterData D n r ι) (i : Fin r) : Good L (D.d (L.π i)) :=
  ⟨BlockNegativeBasisWeights L.bk i, fun w hw => (blockDegrees_of_mem_dualBlockWeights w hw).trans (by rw [L.degDual, L.degπ]),
    fun p => ⟨_, le_refl _, psi_dual_block_generator L p i⟩⟩

theorem good_mul (L : BlockLocalParameterData D n r ι) (a c e : B) (ha : Good L a) (hc : Good L c)
    (h : D.b.repr (D.b a * D.b c) e ≠ 0) : Good L e := by
  obtain ⟨G, hG, hp⟩ := ha
  obtain ⟨H, hH, hq⟩ := hc
  refine ⟨tw G H, fun w hw => ?_, fun p => ?_⟩
  · rw [deg_tw hG hH w hw, L.degm a c e h]
  obtain ⟨S, hS, hSp⟩ := hp p
  obtain ⟨T, hT, hTp⟩ := hq p
  have hle : L.ψ p e ≤ (tw S T).map (lam (L.α p)) := by
    rw [map_tw, ← hSp, ← hTp, L.mul]
    exact le_finsupp_sum_toNat_smul _ _ e (D.pos a c e) h
  obtain ⟨U, hU, hUe⟩ := le_map _ _ _ hle
  exact ⟨U, hU.trans (tw_le hS hT), hUe⟩

def Gd (L : BlockLocalParameterData D n r ι) (x : R) : Prop := ∀ e, D.b.repr x e ≠ 0 → Good L e

theorem hasGoodSupport_one (L : BlockLocalParameterData D n r ι) : Gd L (1 : R) := by
  intro e h
  rw [← D.bo, Module.Basis.repr_self, Finsupp.single_apply] at h
  split_ifs at h with h'
  · exact h' ▸ good_o L
  · exact absurd rfl h

theorem gd_mul_basis (L : BlockLocalParameterData D n r ι) {x : R} (hx : Gd L x) {c : B} (hc : Good L c) :
    Gd L (x * D.b c) := by
  intro e h
  rw [repr_mul_b D.toBased] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact good_mul L a c e (hx a (left_ne_zero_of_mul ha)) hc (right_ne_zero_of_mul ha)

theorem hasGoodSupport_sum (L : BlockLocalParameterData D n r ι) (x : Fin r → R) (hx : ∀ i, Gd L (x i)) : Gd L (∑ i, x i) := by
  intro e h
  rw [map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hx i e hi

theorem theta_pi (L : BlockLocalParameterData D n r ι) : D.θ D.π = ∑ i, D.b (D.d (L.π i)) := by
  rw [L.hπ, map_sum]; simp only [D.θb]

theorem mul_pi (L : BlockLocalParameterData D n r ι) {x : R} (hx : Gd L x) : Gd L (x * D.π) := by
  rw [L.hπ, Finset.mul_sum]
  exact hasGoodSupport_sum L _ fun c => gd_mul_basis L hx (good_pi L c)

theorem gd_mul_theta_pi (L : BlockLocalParameterData D n r ι) {x : R} (hx : Gd L x) : Gd L (x * D.θ D.π) := by
  rw [theta_pi L, Finset.mul_sum]
  exact hasGoodSupport_sum L _ fun c => gd_mul_basis L hx (good_d_pi L c)

theorem gd_generator_pow_mul_dual_pow (L : BlockLocalParameterData D n r ι) (i j : ℕ) : Gd L (D.π ^ i * D.θ D.π ^ j) := by
  induction j with
  | zero =>
    induction i with
    | zero => simpa using hasGoodSupport_one L
    | succ i ih =>
      rw [pow_zero, mul_one] at ih ⊢
      rw [pow_succ]
      exact mul_pi L ih
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    exact gd_mul_theta_pi L ih

theorem good_all (L : BlockLocalParameterData D n r ι) (ρ : B) : Good L ρ := by
  obtain ⟨i, j, hij⟩ := D.gen ρ
  exact gd_generator_pow_mul_dual_pow L i j ρ hij.ne'

end BlockDegree
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace BlockDegree
open UltrafilterLimitHom₂
open CyclicBaseChange (tn)
variable {n r : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B}

theorem inj_ev {bk : Fin n → Fin r} {α : ι → Fin n → ℂˣ} {𝓕 : Filter ι} (hI : IndepM bk α 𝓕)
    (F : Finset (W n)) (d : Fin r → ℤ) (hF : ∀ w ∈ F, blockDegrees bk w = d) :
    ∀ᶠ p in 𝓕, Set.InjOn (lam (α p)) F := by
  have : ∀ᶠ p in 𝓕, ∀ w ∈ F, ∀ w' ∈ F, w ≠ w' → lam (α p) w ≠ lam (α p) w' := by
    rw [eventually_all_finset]; intro w hw
    rw [eventually_all_finset]; intro w' hw'
    by_cases h : w = w'
    · exact Eventually.of_forall fun p h' => absurd h h'
    · have hs : blockDegrees bk (w - w') = 0 := by rw [blockDegree_sub, hF w hw, hF w' hw', sub_self]
      filter_upwards [hI (w - w') (sub_ne_zero.2 h) hs] with p hp _ he
      apply hp
      change lam (α p) (w - w') = 1
      have h3 : lam (α p) (w - w') * lam (α p) w' = 1 * lam (α p) w' := by
        rw [← lam_add, sub_add_cancel, he, one_mul]
      exact (mul_left_inj' (lam_ne _ _)).1 h3
  filter_upwards [this] with p hp w hw w' hw' he
  by_contra h; exact hp w hw w' hw' h he

theorem meq {bk : Fin n → Fin r} {α : ι → Fin n → ℂˣ} {𝓕 : Filter ι} [𝓕.NeBot] (hI : IndepM bk α 𝓕)
    (S T : Multiset (W n)) (d : Fin r → ℤ) (hS : ∀ w ∈ S, blockDegrees bk w = d)
    (hT : ∀ w ∈ T, blockDegrees bk w = d)
    (h : ∀ᶠ p in 𝓕, S.map (lam (α p)) = T.map (lam (α p))) : S = T := by
  have hi := inj_ev hI (S.toFinset ∪ T.toFinset) d (by
    intro w hw; simp only [Finset.mem_union, Multiset.mem_toFinset] at hw
    rcases hw with hw | hw; exacts [hS w hw, hT w hw])
  obtain ⟨p, hp1, hp2⟩ := (hi.and h).exists
  exact map_inj _ S T (hp1.mono fun x hx => by simpa using hx) hp2

theorem exC (L : BlockLocalParameterData D n r ι) (𝒰 : Ultrafilter ι) : ∃ c : B → Multiset (W n), ∀ ρ,
    (∀ w ∈ c ρ, blockDegrees L.bk w = L.deg ρ) ∧ ∀ᶠ p in (𝒰 : Filter ι), L.ψ p ρ = (c ρ).map (lam (L.α p)) := by
  have : ∀ ρ, ∃ S : Multiset (W n), (∀ w ∈ S, blockDegrees L.bk w = L.deg ρ) ∧
      ∀ᶠ p in (𝒰 : Filter ι), L.ψ p ρ = S.map (lam (L.α p)) := fun ρ => by
    obtain ⟨G, hG, hp⟩ := good_all L ρ
    obtain ⟨S, hS, hev⟩ := exists_le_eventually_ultrafilter 𝒰 G (fun p S => L.ψ p ρ = S.map (lam (L.α p))) hp
    exact ⟨S, fun w hw => hG w (Multiset.mem_of_le hS hw), hev⟩
  choose c hc using this
  exact ⟨c, hc⟩

theorem exists_hom_eventually_eq_weights (L : BlockLocalParameterData D n r ι) (𝒰 : Ultrafilter ι) (hI : IndepM L.bk L.α 𝒰) :
    ∃ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ ∧ (∀ i, φ (D.b (L.π i)) = ∑ j with L.bk j = i, laurentMonomial₃ (er j)) ∧ ∀ ρ,
      (∀ w, (φ (D.b ρ)).coeff w ≠ 0 → blockDegrees L.bk w = L.deg ρ) ∧
      ∀ᶠ p in (𝒰 : Filter ι), L.ψ p ρ = (weightMultiset₂ (φ (D.b ρ))).map (lam (L.α p)) := by
  obtain ⟨c, hc⟩ := exC L 𝒰
  have h0 : c D.o = {0} := meq hI _ _ 0 (fun w hw => ((hc D.o).1 w hw).trans L.degOne₂)
    (by simp [blockDegree_zero])
    (by filter_upwards [(hc D.o).2] with p hp; rw [← hp, L.one]; simp [lam_zero])
  have hπ : ∀ i, c (L.π i) = BlockBasisWeights L.bk i := fun i => meq hI _ _ (Pi.single i 1)
    (fun w hw => ((hc _).1 w hw).trans (L.degπ i)) blockDegrees_of_mem_blockBasisWeights
    (by filter_upwards [(hc (L.π i)).2] with p hp; rw [← hp, psi_pi])
  have hdπ : ∀ i, c (D.d (L.π i)) = BlockNegativeBasisWeights L.bk i := fun i => meq hI _ _ (-Pi.single i 1)
    (fun w hw => ((hc _).1 w hw).trans (by rw [L.degDual, L.degπ])) blockDegrees_of_mem_dualBlockWeights
    (by filter_upwards [(hc (D.d (L.π i))).2] with p hp; rw [← hp, psi_dual_block_generator])
  have hm : ∀ a e, (D.b.repr (D.b a * D.b e)).sum (fun f m => m • ms (c f)) = ms (c a) * ms (c e) := by
    intro a e
    rw [sum_smul_monomialSum _ _ (D.pos a e), ← monomialSum_bind_add]
    congr 1
    refine meq hI _ _ (L.deg a + L.deg e) ?_ (deg_tw (hc a).1 (hc e).1) ?_
    · intro w hw
      rw [Finsupp.sum, Multiset.mem_sum] at hw
      obtain ⟨f, hf, hw⟩ := hw
      rw [← L.degm a e f (Finsupp.mem_support_iff.1 hf)]
      exact (hc f).1 w (Multiset.mem_of_mem_nsmul hw)
    · have hsupp := (Filter.eventually_all_finset (D.b.repr (D.b a * D.b e)).support).2
        fun f _ => (hc f).2
      filter_upwards [hsupp, (hc a).2, (hc e).2] with p hp ha he
      show _ = (tw (c a) (c e)).map _
      rw [map_tw, ← ha, ← he, L.mul]
      change Multiset.mapAddMonoidHom (lam (L.α p)) _ = _
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun f hf => ?_
      rw [map_nsmul, hp f hf]; rfl
  obtain ⟨φ, hφb, -⟩ := mkHom D.toBased (fun ρ => ms (c ρ))
    (by show ms (c D.o) = 1; rw [h0]; simp [ms]) hm
  have hφ : ∀ a, φ (D.b a) = ms (c a) := fun a => hφb a
  have hsum : ∑ i, ∑ j with L.bk j = i, laurentMonomial₃ (er j) = e1 n := Finset.sum_fiberwise _ _ _
  refine ⟨φ, ?_, fun i => ?_, fun ρ => ⟨fun w hw => ?_, ?_⟩⟩
  · show (∀ a, HasNonnegCoeffs (φ (D.b a)) ∧ φ (D.b a) ≠ 0) ∧ φ D.π = e1 n ∧ φ (D.θ D.π) = bar (e1 n)
    refine ⟨fun a => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hφ]; exact HasNonnegCoeffs.ms _
    · rw [hφ]; intro h
      obtain ⟨p, hp⟩ := (hc a).2.exists
      have h1 : ((c a).card : ℤ) = 0 := by rw [← mass_monomialSum, h]; simp [mass]
      have h2 := congrArg Multiset.card hp
      rw [Multiset.card_map, L.card] at h2
      have := L.pos a
      omega
    · rw [L.hπ, map_sum, ← hsum]
      exact Finset.sum_congr rfl fun i _ => by rw [hφ, hπ, monomialSum_Eb]
    · rw [theta_pi L, map_sum, ← hsum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hφ, hdπ, monomialSum_Fb]
  · rw [hφ, hπ, monomialSum_Eb]
  · rw [hφ, coeff_monomialSum] at hw
    exact (hc ρ).1 w (Multiset.count_ne_zero.1 (by exact_mod_cast hw))
  · filter_upwards [(hc ρ).2] with p hp
    rw [hφ, weights_monomialSum, hp]

theorem act_inj (s : Perm (Fin n)) {x y : IntLaurentPolynomialRing n} (h : act s x = act s y) : x = y := by
  have h1 : ∀ f : IntLaurentPolynomialRing n, act s⁻¹ (act s f) = f := fun f => by
    rw [← act_mul, inv_mul_cancel, act_one]
  rw [← h1 x, h, h1]

theorem act_blk (bk : Fin n → Fin r) (s : Perm (Fin n)) (i : Fin r) :
    act s (∑ j with (bk ∘ s) j = i, laurentMonomial₃ (er j)) = ∑ j with bk j = i, laurentMonomial₃ (er j) := by
  rw [map_sum]
  simp only [act_laurentMonomial, permWeight_unitVector_eq]
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Equiv.sum_comp s fun a => if bk a = i then laurentMonomial₃ (er a) else 0

theorem perm_blk (bk bk' : Fin n → Fin r) (s : Perm (Fin n)) (f : Fin r → IntLaurentPolynomialRing n)
    (h1 : ∀ i, f i = ∑ j with bk' j = i, laurentMonomial₃ (er j))
    (h2 : ∀ i, act s (f i) = ∑ j with bk j = i, laurentMonomial₃ (er j)) (j : Fin n) : bk (s j) = bk' j := by
  have c : (act s (f (bk' j))).coeff (er (s j)) =
      (∑ j' with bk j' = bk' j, laurentMonomial₃ (er j')).coeff (er (s j)) := by rw [h2]
  rw [coeff_act, ← permWeight_unitVector_eq, permWeight_inv_permWeight, h1, ← monomialSum_Eb, ← monomialSum_Eb, coeff_monomialSum, coeff_monomialSum, permWeight_unitVector_eq] at c
  have hp : 0 < (BlockBasisWeights bk' (bk' j)).count (er j) := Multiset.count_pos.2 (unitVector_mem_blockBasisWeights.2 rfl)
  have hq : 0 < (BlockBasisWeights bk (bk' j)).count (er (s j)) := by
    have : (BlockBasisWeights bk' (bk' j)).count (er j) = (BlockBasisWeights bk (bk' j)).count (er (s j)) := by exact_mod_cast c
    omega
  exact unitVector_mem_blockBasisWeights.1 (Multiset.count_pos.1 hq)

end BlockDegree
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open UltrafilterLimitHom₂ BlockDegree

theorem a3M : A3M := by
  intro n r R B _ D ι L 𝓕 hF hI
  have hIu : ∀ 𝒰 : Ultrafilter ι, (𝒰 : Filter ι) ≤ 𝓕 → IndepM L.bk L.α 𝒰 :=
    fun 𝒰 h β h1 h2 => h (hI β h1 h2)
  obtain ⟨φ, hφ, hπ₀, hφρ⟩ := exists_hom_eventually_eq_weights L (Ultrafilter.of 𝓕) (hIu _ (Ultrafilter.of_le 𝓕))
  refine ⟨⟨φ, hφ⟩, fun g => ?_⟩
  obtain ⟨s₀, hs₀⟩ := g.uniq φ hφ
  have hk : ∀ i, g.k (D.b (L.π i)) = ∑ j with (L.bk ∘ s₀) j = i, laurentMonomial₃ (er j) := fun i => by
    apply act_inj s₀
    rw [← hs₀, hπ₀, act_blk]
  refine ⟨L.bk ∘ s₀, ⟨fun ρ => ?_, hk⟩, fun F0 => ?_⟩
  · have hSh : (∀ a, HasNonnegCoeffs (φ (D.b a)) ∧ φ (D.b a) ≠ 0) ∧ φ D.π = e1 n ∧ φ (D.θ D.π) = bar (e1 n) := hφ
    have hN : HasNonnegCoeffs (φ (D.b ρ)) := (hSh.1 ρ).1
    obtain ⟨p, hp⟩ := (hφρ ρ).2.exists
    refine ⟨?_, fun w hw => ?_⟩
    · rw [← mass_act s₀, ← hs₀, ← card_weights_eq_mass hN, ← L.card p ρ, hp, Multiset.card_map]
    · have h1 : (φ (D.b ρ)).coeff (pw s₀ w) ≠ 0 := by rwa [hs₀, coeff_act, permWeight_inv_permWeight]
      rw [← (hφρ ρ).1 _ h1, blockDegree_permWeight]
  · by_contra hc
    rw [Filter.not_eventually, Filter.frequently_iff_neBot] at hc
    obtain ⟨𝒰, hle⟩ := @Ultrafilter.exists_le _ _ hc
    obtain ⟨φ', hφ', hπ', hρ'⟩ := exists_hom_eventually_eq_weights L 𝒰 (hIu _ (hle.trans inf_le_left))
    obtain ⟨s, hs⟩ := g.uniq φ' hφ'
    have hgood := (eventually_all_finset F0).2 fun ρ _ => (hρ' ρ).2
    obtain ⟨p, hp1, hp2⟩ :=
      (Filter.Eventually.and (hle (mem_inf_of_right (mem_principal_self _))) hgood).exists
    apply hp1
    refine ⟨s, perm_blk L.bk _ s (fun i => g.k (D.b (L.π i))) hk
      (fun i => by rw [← hs, hπ']), fun ρ hρ => ?_⟩
    rw [hp2 ρ hρ, hs, weights_act, Multiset.map_map]
    congr 1; funext w
    show evC (L.α p) (laurentMonomial₃ (pw s w)) = _
    rw [← act_laurentMonomial, evalUnits_perm_act]

end SchurFunctorLifts

end
end
