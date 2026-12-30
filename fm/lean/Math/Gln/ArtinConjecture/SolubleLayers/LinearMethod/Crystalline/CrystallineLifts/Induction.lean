import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.HodgeFiltration
set_option linter.unusedSectionVars false
open TensorProduct Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
variable {k A B G ν : Type} [NormedField k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Module.Finite k A] [Fintype ν] [DecidableEq ν] [Group G] [TopologicalSpace G] [R : Aug k A] {s : Set ν}

variable (A s) in
def pr : Matrix ν ν A := diagonal (s.indicator 1)

theorem mul_pr_compl_eq_det_smul (one : sᶜ.Subsingleton) {M : Matrix ν ν A} (h : pr A s * M = pr A s) : M * pr A sᶜ = M.det • pr A sᶜ := by
  ext i j
  by_cases m : j ∈ s
  · by_cases e : i = j <;> simp [pr, m, e]
  have r (i) (n : i ≠ j) (l) : M i l = if i = l then 1 else 0 := by
    simpa [pr, diagonal_apply, show i ∈ s from not_not.1 fun a => n (one a m)] using congrFun₂ h i l
  have : M = updateRow 1 j (∑ l, M j l • (1 : Matrix ν ν A) l) := by ext i l; by_cases e : i = j <;> simp [e, r, one_apply]
  have := (congrArg det this).trans (det_updateRow_sum ..)
  by_cases e : i = j <;> simp [pr, m, e, r, this]

namespace Fund
variable (F : Fund k B G ν) {U V ρ : G → Matrix ν ν A} {Y : Matrix ν ν (A ⊗[k] B)} {ϑ : A} {ψ : G → ν → A}

def Triv (d : G → A) (d₀ : G → k) : Prop := ∃ u ∈ tensorSubalgebra A F.Cr, rd u = 1 ∧ ∀ g, d g • tm A (F.σ g) u = d₀ g • u

variable (s U Y ψ) in
structure IsAdaptedLift : Prop where
  iso : F.Iso U (diagonal <| ψ ·) Y F.E
  off : ∀ i j, i ∉ s ∨ j ∉ s → Y i j = (if i = j then 1 else 0) ∧ ∀ g, U g i j = diagonal (ψ g) i j

variable {F}

theorem ad_one : F.IsAdaptedLift s (diagonal <| ψ ·) 1 ψ := ⟨⟨one_mem _, map_one _, by simp⟩, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem IsAdaptedLift.comm (h : F.IsAdaptedLift s U Y ψ) (g) : U g * pr A s = pr A s * U g := by
  ext i j
  by_cases m : i ∈ s ∧ j ∈ s
  · simp [pr, m]
  · by_cases e : i = j <;> simp only [pr, mul_diagonal, diagonal_mul, (h.off i j (not_and_or.1 m)).2] <;> simp [e, mul_comm]

open Classical in
theorem IsAdaptedLift.modify (a : F.IsAdaptedLift s U Y ψ) (c : F.Const U) (h : R.r ϑ = 0) {x : ν → ν → G → k} (hx : ∀ i ∈ s, ∀ j ∈ s, x i j ∈ F.ExponentialImage i j) :
    ∃ (y : Matrix ν ν (A ⊗[k] B)) (c : G → Matrix ν ν A), (∀ g i j, R.r (c g i j) = if i ∈ s ∧ j ∈ s then x i j g else 0) ∧ F.IsAdaptedLift s (U + ϑ • c) (Y + ϑ • y) ψ := by
  obtain ⟨b, c, r, I⟩ := c.modify h a.comm (fun g => (a.comm g).symm) (x := fun i j => if i ∈ s ∧ j ∈ s then x i j else 0) fun i j => by
    split_ifs with m; exacts [hx i m.1 j m.2, zero_mem _]
  have I := I.trans a.iso
  rw [add_mul, one_mul, smul_mul_assoc] at I
  refine ⟨_, fun g => pr A s * c g * pr A s, fun g i j => ?_, I, fun i j m => ⟨.trans ?_ (a.off i j m).1, fun g => .trans ?_ ((a.off i j m).2 g)⟩⟩
  · by_cases m : i ∈ s <;> by_cases n : j ∈ s <;> simp [pr, m, n, r]
  · rw [Matrix.add_apply, Matrix.smul_apply, mul_apply]
    obtain m | m := m
    · simp [pr, diag_mul, mul_diag, m]
    · simp [pr, diag_mul, mul_diag, m, fun l => (a.off l j (.inr m)).1]
  · obtain m | m := m <;> simp [pr, m]

theorem const_diag (h : ∀ j, F.Triv (ψ · j) (F.χ j ·)) : F.Const (diagonal <| ψ ·) := by
  choose u m r e using h
  refine ⟨diagonal u, fun i j => ?_, by simp [r], fun g => ext fun i j => ?_⟩ <;> by_cases h : i = j <;> simp [-diagonal_mul, h, m, seed, diag_mul, mul_diag, act_apply, e]

theorem Const.det : F.Const U → F.Triv (fun g => (U g).det) fun g => ∏ i, F.χ i g := by
  rintro ⟨W, m, r, e⟩
  refine ⟨W.det, ?_, by rw [AlgHom.map_det, r, det_one], fun g => ?_⟩
  · rw [det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => m _ _)
  · simpa only [det_mul, inc, act, ← AlgHom.map_det, seed, det_diagonal, ← map_prod, Algebra.ofId_apply, mul_comm W.det, ← Algebra.smul_def, algebraMap_smul]
      using congrArg Matrix.det (e g)

variable (s ρ U) in
def df (T : Matrix ν ν A) (g : G) : Matrix ν ν A := pr A s * T * ρ g - U g * (pr A s * T)

theorem exists_quotient (hρ : F.Rep ρ) (hψ : F.Const (diagonal <| ψ ·)) (Q : (G → Matrix ν ν A) → Matrix ν ν (A ⊗[k] B) → Matrix ν ν A → Ideal A → Prop)
    (start : Q (diagonal <| ψ ·) 1 1 (RingHom.ker R.r))
    (congr : ∀ U Y T I, Q U Y T I → ∀ ϑ ∈ I, ∀ (c : G → Matrix ν ν A) (y : Matrix ν ν (A ⊗[k] B)) (m : Matrix ν ν A),
      F.IsAdaptedLift s (U + ϑ • c) (Y + ϑ • y) ψ → Q (U + ϑ • c) (Y + ϑ • y) (T + ϑ • m) I)
    (obs : ∀ i ∈ s, ∀ j, ∃ N : Submodule k (G → k), (∀ U Y T I J μ ϑ, Q U Y T I → Cut I J μ ϑ → (fun g => μ (df s U ρ T g i j)) ∈ N) ∧
      (j ∈ s → F.ExponentialImage i j ≤ N → N ≤ F.ExponentialImage i j) ∧ (j ∉ s → N ≤ k ∙ fun g => (F.χ i g : k) - F.χ j g))
    (nxt : ∀ U Y T I J (μ : A →ₗ[k] k) ϑ, Q U Y T I → Cut I J μ ϑ → (∀ g i j, μ (df s U ρ T g i j) = 0) → Q U Y T J) :
    ∃ U Y T, F.IsAdaptedLift s U Y ψ ∧ R.r.mapMatrix T = 1 ∧ Q U Y T ⊥ := by
  classical
  refine devissage k (fun I => ∃ U Y T, F.IsAdaptedLift s U Y ψ ∧ R.r.mapMatrix T = 1 ∧ Q U Y T I) _ ⟨_, _, _, ad_one, map_one _, start⟩ ?_
  rintro I le J μ ϑ C ⟨U, Y, T, a, t, q⟩
  have z : R.r ϑ = 0 := le C.mem
  have key (x : ν → ν → G → k) (hx : ∀ i ∈ s, ∀ j ∈ s, x i j ∈ F.ExponentialImage i j) (m : ν → ν → k) : ∃ U' Y' T', F.IsAdaptedLift s U' Y' ψ ∧ R.r.mapMatrix T' = 1 ∧ Q U' Y' T' I ∧
      ∀ i ∈ s, ∀ g j, μ (df s U' ρ T' g i j) = μ (df s U ρ T g i j) - m i j * (F.χ i g - F.χ j g) - if j ∈ s then x i j g else 0 := by
    obtain ⟨y, c, r, a'⟩ := a.modify (a.iso.const hψ) z hx
    obtain ⟨M, hM⟩ : ∃ M, R.r.mapMatrix M = of m := ⟨(of m).map (algebraMap k A), by ext; simp⟩
    have t' : R.r.mapMatrix (T + ϑ • M) = 1 := by rw [← t]; ext; simp [z]
    refine ⟨_, _, _, a', t', congr _ _ _ _ q ϑ C.mem _ _ _ a', fun i hi g j => ?_⟩
    have : df s (U + ϑ • c) ρ (T + ϑ • M) g = df s U ρ T g + ϑ • (df s U ρ M g - c g * (pr A s * (T + ϑ • M))) := by
      simp only [df, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [this, Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul, C.mul]
    generalize μ (df s U ρ T g i j) = u
    change u + R.r.mapMatrix (df s U ρ M g - c g * (pr A s * (T + ϑ • M))) i j = _
    simp only [df, map_sub, map_mul, t', hM, hρ.red, (a.iso.const hψ).rep.red]
    by_cases hj : j ∈ s <;> simp [pr, hi, hj, r] <;> ring
  choose! N mem up big using obs
  choose! m hm using fun i hi j hj => Submodule.mem_span_singleton.1 (big i hi j hj (mem i hi j _ _ _ _ _ _ _ q C))
  obtain ⟨U', Y', T', a', t', q', e⟩ := key (fun i j g => μ (df s U ρ T g i j)) (fun i hi j hj => up i hi j hj (fun x hx => by
    obtain ⟨U', Y', T', -, -, q', e⟩ := key (fun a b => if a = i ∧ b = j then x else 0) (fun a _ b _ => by split_ifs with h <;> simp [h, hx]) 0
    simpa [Pi.sub_def, e i hi, hj] using sub_mem (mem i hi j _ _ _ _ _ _ _ q C) (mem i hi j _ _ _ _ _ _ _ q' C))
    (mem i hi j _ _ _ _ _ _ _ q C)) fun i j => if j ∈ s then 0 else m i j
  refine ⟨_, _, _, a', t', nxt _ _ _ _ _ _ _ q' C fun g i j => ?_⟩
  by_cases hi : i ∈ s
  · rw [e i hi]; split_ifs with hj
    · ring
    · rw [← congrFun (hm i hi j hj) g]; simp
  · rw [df, ← mul_assoc, a'.comm, mul_assoc, mul_assoc]; simp [pr, hi]

variable (pos : ∀ i ∉ s, ∀ j ∈ s, ∀ x : G → k, Continuous x → (∀ g h, x (g * h) = F.χ i g * x h + x g * F.χ j h) → x ∈ F.ExponentialImage i j)
include pos

theorem Const.extension (hU : F.Const U) (hρ : F.Rep ρ) (c₁ : ∀ g, U g * pr A sᶜ = pr A sᶜ * U g) (c₂ : ∀ g, pr A s * U g = U g * pr A s)
    (h₁ : ∀ g, ρ g * pr A sᶜ = pr A sᶜ * U g) (h₂ : ∀ g, pr A s * ρ g = U g * pr A s) : F.Const ρ := by
  refine (devissage k (fun I => ∃ V, F.Const V ∧ (∀ g i j, (ρ g - V g) i j ∈ I) ∧ (∀ g, V g * pr A sᶜ = pr A sᶜ * U g) ∧ ∀ g, pr A s * V g = U g * pr A s)
    (RingHom.ker R.r) ⟨U, hU, by simp [hρ.entry, hU.rep.entry], c₁, c₂⟩ ?_).elim fun V h => ?_
  swap; · rw [show ρ = V from funext fun g => sub_eq_zero.1 (ext (h.2.1 g))]; exact h.1
  rintro I le J μ ϑ C ⟨V, hV, m, k₁, k₂⟩
  have z {i j} (h : i ∈ s ∨ j ∉ s) (g) : ρ g i j = V g i j := by
    obtain h | h := h
    · simpa [pr, h] using congrFun₂ ((h₂ g).trans (k₂ g).symm) i j
    · simpa [pr, h] using congrFun₂ ((h₁ g).trans (k₁ g).symm) i j
  obtain ⟨b, c, r, e⟩ := hU.modify (le C.mem) k₁ k₂ (x := fun i j g => μ ((ρ g - V g) i j)) fun i j => by
    by_cases! h : i ∈ s ∨ j ∉ s
    · simp only [Matrix.sub_apply, z h, sub_self, map_zero]; exact zero_mem _
    refine pos i h.1 j h.2 _ (by simpa using (hρ.cont μ i j).fun_sub (hV.rep.cont μ i j)) fun g h => ?_
    rw [show ρ (g * h) - V (g * h) = ρ g * (ρ h - V h) + (ρ g - V g) * V h by rw [hρ.mul, hV.rep.mul]; noncomm_ring]
    simp only [Matrix.add_apply, mul_apply, map_add, map_sum, mul_comm _ (V h _ _), C.small _ (m _ _ _), hρ.entry, hV.rep.entry]
    simp [mul_comm]
  have o : pr A s * pr A sᶜ = 0 := by ext i j; by_cases h : i ∈ s <;> simp [-mul_diagonal, -diagonal_mul, pr, h, diagonal_apply]
  refine ⟨_, e.const hV, fun g i j => ?_, fun g => by simp [add_mul, mul_assoc, o, k₁], fun g => by simp [mul_add, ← mul_assoc, o, k₂]⟩
  rw [← sub_sub]
  refine C.ker _ (sub_mem (m g i j) (I.mul_mem_right _ C.mem)) ?_
  by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> simp [pr, a, b, z, C.mul, r]

theorem Const.of_quotient (hU : F.Const U) (hρ : F.Rep ρ) (one : sᶜ.Subsingleton) (c : ∀ g, U g * pr A s = pr A s * U g)
    (h : ∀ g, pr A s * ρ g = pr A s * U g) (hd : F.Triv (fun g => (ρ g).det) fun g => ∏ i, F.χ i g) : F.Const ρ := by
  classical
  have s1 : pr A sᶜ = 1 - pr A s := by rw [pr, pr, ← diagonal_one, diagonal_sub, Set.indicator_compl]; rfl
  have s2 : pr A s * pr A s = pr A s := by ext i j; by_cases h : i ∈ s <;> simp [-mul_diagonal, -diagonal_mul, pr, h, diagonal_apply]
  have s3 (M) : pr A s * (pr A s * M) = pr A s * (M : Matrix ν ν A) := by rw [← mul_assoc, s2]
  have c' (g) : U g * pr A sᶜ = pr A sᶜ * U g := by simp [s1, mul_sub, sub_mul, c]
  have (g : G) : ∃ d : A, d * (U g).det = (ρ g).det ∧ ρ g * pr A sᶜ = d • (pr A sᶜ * U g) := by
    have u := (isUnit_iff_isUnit_det _).2 (hU.rep.unit g)
    obtain ⟨M, (e : M * U g = _)⟩ := (IsUnit.isUnit_iff_mulRight_bijective.1 u).2 (ρ g)
    exact ⟨M.det, by rw [← det_mul, e], by rw [← e, mul_assoc, c', ← mul_assoc, mul_pr_compl_eq_det_smul one (u.mul_right_cancel (by rw [mul_assoc, e, h])), smul_mul_assoc]⟩
  choose d d1 d2 using this
  obtain ⟨u, m, r, e⟩ : ∃ u ∈ tensorSubalgebra A F.Cr, rd u = 1 ∧ ∀ g, d g • tm A (F.σ g) u = u := by
    obtain ⟨a, ma, ra, ea⟩ := hd
    obtain ⟨b, mb, rb, eb⟩ := hU.det
    obtain ⟨y, my, -, i⟩ := exists_inv _ mb (isNilpotent_of_rd_eq_zero (by rw [map_sub, rb, map_one, sub_self]))
    have i : a * y * b = a := by rw [mul_assoc, i, mul_one]
    refine ⟨a * y, mul_mem ma my, by rwa [← i, map_mul, rb, mul_one] at ra, fun g => ?_⟩
    refine (((hU.rep.unit g).map (algebraMap A _)).mul ((isUnit_of_rd_eq_one rb).map (tm A (F.σ g)))).mul_right_cancel ?_
    rw [← Algebra.smul_def, smul_mul_smul_comm, d1, ← map_mul, i, ea, eb, mul_smul_comm, i]
  obtain ⟨W, hW⟩ := hU
  refine Const.extension pos (U := fun g => (pr A s + d g • pr A sᶜ) * U g) ⟨_, .trans (Y := diagonal fun i => if i ∈ s then 1 else u) ?_ hW⟩ hρ ?_ ?_ ?_ ?_
  · refine ⟨fun i j => ?_, by simp [apply_ite rd, r], fun g => ext fun i j => ?_⟩
    · rw [diagonal_apply]; split_ifs; exacts [(tensorSubalgebra A _).one_mem, m, (tensorSubalgebra A _).zero_mem]
    have c := congrFun₂ (c g) i j
    rw [act, AlgHom.mapMatrix_apply, diagonal_map (map_zero _), mul_diagonal, diagonal_mul, mul_comm (ite ..), inc_apply, inc_apply, ← Algebra.smul_def, ← Algebra.smul_def]
    by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> simp [pr, a, b, add_mul, eq_comm (a := (0 : A))] at c ⊢
    · simp [c]
    · simp [c]
    · rw [mul_comm, mul_smul, e]
  all_goals intro g; (try rw [d2]); simp [s1, h, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, c, s3]

omit pos in
theorem Rep.conj (h : F.Rep ρ) {T} (t : R.r.mapMatrix T = 1) : IsUnit T ∧ ∃ V, F.Rep V ∧ ∀ g, V g * T = T * ρ g ∧ (V g).det = (ρ g).det := by
  have u : IsUnit T := (isUnit_iff_isUnit_det _).2 (r_unit (k := k) (by rw [AlgHom.map_det, t, det_one]; exact one_ne_zero))
  obtain ⟨T', a, b⟩ := isUnit_iff_exists.1 u
  have t' : R.r.mapMatrix T' = 1 := by simpa only [map_mul, map_one, t, one_mul] using congrArg R.r.mapMatrix a
  refine ⟨u, fun g => T * ρ g * T', ⟨fun _ _ => ?_, fun μ i j => ?_, fun g => by rw [map_mul, map_mul, t, t', h.red, one_mul, mul_one]⟩,
    fun g => ⟨by rw [mul_assoc, b, mul_one], by rw [det_mul_comm, ← mul_assoc, b, one_mul]⟩⟩
  · simp only [h.mul, mul_assoc]; rw [← mul_assoc T', b, one_mul]
  · simp only [mul_apply, Finset.sum_mul, map_sum]
    exact continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => h.cont (μ ∘ₗ .mulRight k (T' x j) ∘ₗ .mulLeft k (T i y)) y x

end Fund
end ArtinSoluble.L.Crys.CrystallineLifts
