import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HolomorphicFunctions
noncomputable section
open Filter Topology IsUltrametricDist
namespace ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
variable {p : ℕ} [Fact p.Prime] {J W A : Type} [Fintype J] [DecidableEq J] {L : ℝ} [NormedAddCommGroup W] [NormedSpace ℂ_[p] W]

def len (k : J → ℤ) : ℕ := ∑ j, (k j).natAbs

def gen (e : J × ℤˣ) : J → ℤ := Pi.single e.1 e.2

@[simp] theorem len_zero : len (0 : J → ℤ) = 0 := by simp [len]

@[simp] theorem len_gen (e : J × ℤˣ) : len (gen e) = 1 := by simp [len, gen, Pi.single_apply, apply_ite]

@[elab_as_elim] theorem len_ind {P : (J → ℤ) → Prop} (zero : P 0) (step : ∀ e k, len (gen e + k) = len k + 1 → P k → P (gen e + k)) (k) : P k := by
  induction h : len k generalizing k with
  | zero => rwa [show k = 0 from funext (by simpa [len] using h)]
  | succ n ih =>
    obtain ⟨j, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne n.succ_ne_zero)
    obtain ⟨s, hs⟩ : ∃ s : ℤˣ, (k j).natAbs = (k j - s).natAbs + 1 := by
      by_cases q : 0 < k j; exacts [⟨1, by simp; omega⟩, ⟨-1, by simp; omega⟩]
    have e : len k = len (k - gen (j, s)) + 1 := by
      rw [← len_gen (j, s), len, len, len, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by by_cases q : i = j <;> simp [gen, q, hs]
    simpa using step (j, s) (k - gen (j, s)) (by simpa) (ih _ (by omega))

theorem norm_le_len (h : 0 ≤ L) (y : (J → ℤ) → W) (step : ∀ e k, ‖y (gen e + k)‖ ≤ L * ‖y k‖) (k) : ‖y k‖ ≤ ‖y 0‖ * L ^ len k := by
  induction k using len_ind with
  | zero => simp
  | step e k q ih => grw [step, ih, q]; exact le_of_eq (by ring)

variable (p J L) in
structure Ann where
  R : Type
  [ring : NormedCommRing R] [algC : NormedAlgebra ℂ_[p] R] [alg : NormedAlgebra (PadicAlgCl p) R] [tower : IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [one : NormOneClass R] [ultra : IsUltrametricDist R] [complete : CompleteSpace R]
  one_le : 1 ≤ L
  α : AddChar (J → ℤ) R
  norm_le : ∀ k, ‖α k‖ ≤ L ^ len k
  dense : Dense (Submodule.span ℂ_[p] (.range α) : Set R)
  lift : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [IsUltrametricDist W] [CompleteSpace W] (y : (J → ℤ) → W) (C : ℝ),
    (∀ k, ‖y k‖ ≤ C * L ^ len k) → ∃ l : R →L[ℂ_[p]] W, (∀ k, l (α k) = y k) ∧ ∀ f, ‖l f‖ ≤ C * ‖f‖

attribute [instance] Ann.ring Ann.algC Ann.alg Ann.tower Ann.one Ann.ultra Ann.complete

open UniformSpace in
theorem Ann.nonempty (h : 1 ≤ L) : Nonempty (Ann p J L) := by
  obtain ⟨P, _, _, b, b0, ba⟩ : ∃ (P : Type) (_ : CommRing P) (_ : Algebra ℂ_[p] P) (b : Module.Basis (J → ℤ) ℂ_[p] P), b 0 = 1 ∧ ∀ k l, b (k + l) = b k * b l :=
    ⟨AddMonoidAlgebra ℂ_[p] (J → ℤ), inferInstance, inferInstance, AddMonoidAlgebra.basis _ _, rfl, by simp⟩
  lift L to NNReal using zero_le_one.trans h
  obtain ⟨ν, le⟩ : ∃ ν : P → NNReal, ∀ {f C}, ν f ≤ C ↔ ∀ k, ‖b.repr f k‖₊ * L ^ len k ≤ C :=
    ⟨fun f => (b.repr f).support.sup fun k => ‖b.repr f k‖₊ * L ^ len k, fun {f C} => Finset.sup_le_iff.trans
      (forall_congr' fun k => by by_cases q : b.repr f k = 0 <;> simp [q])⟩
  have ge (f) := le.1 (le_refl (ν f))
  have na (f g) : ν (f + g) ≤ max (ν f) (ν g) := le.2 fun k => by grw [map_add, Finsupp.add_apply, nnnorm_add_le_max, max_mul, ge, ge]
  have nb (k) : ν (b k) = L ^ len k := (le.2 fun l => by by_cases q : k = l <;> simp [q]).antisymm (by simpa using ge (b k) k)
  let _ : SeminormedAddCommGroup P := AddGroupSeminorm.toSeminormedAddCommGroup ⟨fun f => ν f, by simpa using le (f := 0) (C := 0),
    fun f g => NNReal.coe_le_coe.2 ((na f g).trans (max_le le_self_add le_add_self)), fun f => congrArg _ (eq_of_forall_ge_iff (by simp [le]))⟩
  have : IsUltrametricDist P := isUltrametricDist_of_forall_nnnorm_add_le_max_nnnorm na
  let _ : NormedSpace ℂ_[p] P := ⟨fun c f => show ν (c • f) ≤ ‖c‖₊ * ν f from le.2 fun k => by grw [map_smul, Finsupp.smul_apply, nnnorm_smul, mul_assoc, ge]⟩
  replace nb (k) : ‖b k‖ = L ^ len k := congrArg NNReal.toReal (nb k)
  have bd {W : Type} [SeminormedAddCommGroup W] [NormedSpace ℂ_[p] W] [IsUltrametricDist W] (l : P →ₗ[ℂ_[p]] W) (C : ℝ)
      (q : ∀ k, ‖l (b k)‖ ≤ C * L ^ len k) (f) : ‖l f‖ ≤ C * ‖f‖ := by
    have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (q 0)
    conv_lhs => rw [← b.linearCombination_repr f, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    dsimp only [Function.comp]; grw [norm_smul, q, mul_left_comm]; exact mul_le_mul_of_nonneg_left (ge f k) C0
  let _ : SeminormedCommRing P := { ‹CommRing P›, ‹SeminormedAddCommGroup P› with
    norm_mul_le := fun f => bd (.mulLeft _ f) _ fun k => (bd (.mulRight _ (b k)) (L ^ len k) (fun l => by
      rw [LinearMap.mulRight_apply, mul_comm, ← ba, nb, ← pow_add]
      exact pow_le_pow_right₀ h ((Finset.sum_le_sum fun j _ => Int.natAbs_add_le ..).trans Finset.sum_add_distrib.le)) f).trans (mul_comm ..).le }
  let _ : NormedAlgebra ℂ_[p] P := ⟨norm_smul_le⟩
  let _ := NormedAlgebra.restrictScalars (PadicAlgCl p) ℂ_[p] (Completion P)
  refine ⟨{
    R := Completion P, one_le := h, tower := .of_algebraMap_eq fun _ => rfl
    one := ⟨by rw [← Completion.coe_one, Completion.norm_coe, ← b0, nb]; simp⟩
    ultra := isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => Completion.induction_on₂ f g (isClosed_le (by fun_prop) (by fun_prop))
      fun f g => by simpa only [← Completion.coe_add, Completion.norm_coe] using norm_add_le_max f g
    α := ⟨fun k => b k, by rw [b0]; rfl, fun k l => by rw [ba, Completion.coe_mul]⟩
    norm_le := by simp [nb]
    dense := Completion.denseRange_coe.mono (Set.range_subset_iff.2 fun f => ?_), lift := fun y C q => ?_ }⟩
  · have := Submodule.apply_mem_span_image_of_mem_span (Completion.toComplL : P →L[ℂ_[p]] _).1 (b.mem_span f)
    rwa [← Set.range_comp] at this
  have k := bd (b.constr ℂ_[p] y) C (by simpa)
  have e := (LinearMap.mkContinuous _ C k).extend_eq (e := Completion.toComplL) Completion.denseRange_coe (Completion.isUniformInducing_coe P)
  exact ⟨_, fun k => (e _).trans (b.constr_basis ..), fun f => Completion.induction_on f (isClosed_le (by fun_prop) (by fun_prop))
    fun f => (congrArg norm (e f)).trans_le (by simpa using k f)⟩

namespace Ann
variable (𝒜 : Ann p J L)

theorem ext (l l' : 𝒜.R →L[ℂ_[p]] W) (h : ∀ k, l (𝒜.α k) = l' (𝒜.α k)) (f) : l f = l' f :=
  DFunLike.congr_fun (ContinuousLinearMap.ext_on 𝒜.dense (Set.forall_mem_range.2 h)) f

theorem exists_hom [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] (y : AddChar (J → ℤ) A)
    (h : ∀ e, ‖y (gen e)‖ ≤ L) : ∃ ρ : 𝒜.R →ₐ[ℂ_[p]] A, (∀ k, ρ (𝒜.α k) = y k) ∧ ∀ f, ‖ρ f‖ ≤ ‖f‖ := by
  obtain ⟨l, e, b⟩ := 𝒜.lift y _ (norm_le_len (zero_le_one.trans 𝒜.one_le) y fun e k => y.map_add_eq_mul .. ▸ norm_mul_le_of_le (h e) le_rfl)
  refine ⟨.ofLinearMap l (by simpa using e 0) fun f => ?_, e, by simpa using b⟩
  have key (f) := 𝒜.ext (l.comp (f • .id _ _)) (l f • l)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at key
  exact key f fun k => by rw [mul_comm, mul_comm (l f)]; exact key _ (by simp [← AddChar.map_add_eq_mul, e]) f

theorem divide (x : J × ℤˣ → ℂ_[p]) (h : ∀ e, ‖x e‖ ≤ L) (f : 𝒜.R) :
    ∃ (c : ℂ_[p]) (y : _ → 𝒜.R), f = c • 1 + ∑ e, (𝒜.α (gen e) - x e • 1) * y e := by
  have L1 := 𝒜.one_le
  have key (k) : ∃ (c : ℂ_[p]) (y : _ → 𝒜.R), ‖c‖ ≤ L ^ len k ∧ (∀ e, ‖y e‖ ≤ L ^ len k) ∧ 𝒜.α k = c • 1 + ∑ e, (𝒜.α (gen e) - x e • 1) * y e := by
    induction k using len_ind with
    | zero => exact ⟨1, 0, by simp⟩
    | step e k q ih =>
      obtain ⟨c, y, hc, hy, eq⟩ := ih
      rw [q, pow_succ']
      refine ⟨x e * c, fun i => x e • y i + if i = e then 𝒜.α k else 0, norm_mul_le_of_le (h e) hc,
        fun i => (norm_add_le_max ..).trans (max_le (by grw [norm_smul, hy, h]) ?_), ?_⟩
      · split_ifs; exacts [(𝒜.norm_le k).trans (le_mul_of_one_le_left (by positivity) L1), by rw [norm_zero]; positivity]
      simp only [mul_add, mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum, mul_ite, mul_zero, Fintype.sum_ite_eq']
      rw [← add_assoc, mul_smul, ← smul_add, ← eq]; simp [sub_mul, AddChar.map_add_eq_mul]
  choose c y hc hy eq using key
  obtain ⟨l, e, -⟩ := 𝒜.lift c 1 (by simpa)
  choose l' e' _ using fun e => 𝒜.lift (y · e) 1 (by simp [hy])
  refine ⟨l f, (l' · f), (𝒜.ext (.id _ _) (l.smulRight 1 + ∑ e, (𝒜.α (gen e) - x e • 1) • l' e) (by simpa [e, e'] using eq) f).trans ?_⟩
  simp

variable [IsUltrametricDist W] [CompleteSpace W]

theorem bound (l : 𝒜.R →L[ℂ_[p]] W) {C : ℝ} (h : ∀ k, ‖l (𝒜.α k)‖ ≤ C * L ^ len k) (f) : ‖l f‖ ≤ C * ‖f‖ :=
  (𝒜.lift _ C h).elim fun _ q => 𝒜.ext _ _ q.1 f ▸ q.2 f

variable (W) in
theorem exists_const : ∃ c : 𝒜.R →L[ℂ_[p]] ℂ_[p], (∀ k f, L ^ len k * ‖c (𝒜.α k * f)‖ ≤ ‖f‖) ∧
    ∀ (l : 𝒜.R →L[ℂ_[p]] W) f, HasSum (fun k => c (𝒜.α (-k) * f) • l (𝒜.α k)) (l f) := by
  have L1 := 𝒜.one_le
  obtain ⟨c, e, -⟩ := 𝒜.lift (fun k => if k = 0 then (1 : ℂ_[p]) else 0) 1 fun k => by split_ifs <;> simp [*]; positivity
  replace e (k l) : c (𝒜.α k * 𝒜.α l) = if -k = l then 1 else 0 := by simp only [← AddChar.map_add_eq_mul, e, neg_eq_iff_add_eq_zero]
  refine ⟨c, fun k f => (le_inv_mul_iff₀ (by positivity)).1 (𝒜.bound (c.comp (𝒜.α k • .id _ _)) (fun l => ?_) f), fun l f => ?_⟩
  · rw [le_inv_mul_iff₀ (by positivity)]; rcases eq_or_ne (-k) l with rfl | q; simp [e, len]; simp [e, q]; positivity
  let S (s : Finset (J → ℤ)) : 𝒜.R →L[ℂ_[p]] 𝒜.R := ∑ k ∈ s, (c.comp (𝒜.α (-k) • .id _ _)).smulRight (𝒜.α k)
  have hS (s k) : S s (𝒜.α k) = if k ∈ s then 𝒜.α k else 0 := by simp [S, e]
  suffices HasSum (fun k => c (𝒜.α (-k) * f) • 𝒜.α k) f by simpa using this.mapL l
  have cl := (LipschitzWith.uniformEquicontinuous (fun s => S s) _ fun s => AddMonoidHomClass.lipschitz_of_bound (S s) 1
    (𝒜.bound _ fun k => by rw [hS]; split_ifs <;> simp [𝒜.norm_le]; positivity)).equicontinuous.isClosed_setOf_tendsto (l := atTop) continuous_id
  refine Tendsto.congr (f₁ := (S · f)) (by simp [S]) (𝒜.dense.induction (fun f m => ?_) cl f)
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨k, rfl⟩ := m; exact tendsto_atTop_of_eventually_const (i₀ := {k}) (by simp +contextual [hS])
  | zero => simp
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.const_smul c

theorem unifLim {X : Type} {M : Submonoid (X → ℂ_[p])} {U} (hM : UnifLim.Bdd M U) (l : X → 𝒜.R →L[ℂ_[p]] W) {C : ℝ} (b : ∀ x ∈ U, ∀ f, ‖l x f‖ ≤ C * ‖f‖)
    (h : ∀ k, UnifLim M U (l · (𝒜.α k))) {f : X → 𝒜.R} (hf : UnifLim M U f) : UnifLim M U fun x => l x (f x) := by
  have near {x f g ε} (m : x ∈ U) (q : ‖f - g‖ ≤ ε) : ‖l x f - l x g‖ ≤ |C| * ε := by grw [← map_sub, b x m, ← q, ← le_abs_self]
  refine .of_approx |C| fun ε pos => ?_
  obtain ⟨g, c, q⟩ := hf ε pos
  refine ⟨fun x => l x (g x), ?_, fun x m => near m (q x m)⟩
  clear q
  induction c with
  | add _ _ a b => simpa using a.add b
  | single m v =>
    simp only [map_smul]
    refine .smul hM (.of_mem m) (.of_approx |C| fun ε pos => ?_)
    obtain ⟨w, m, q⟩ := 𝒜.dense.exists_dist_lt v pos
    refine ⟨(l · w), ?_, fun x m => near m (dist_eq_norm v w ▸ q.le)⟩
    clear q
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨k, rfl⟩ := m; exact h k
    | zero => simpa using .const 0
    | add _ _ _ _ a b => simpa using a.add b
    | smul c _ _ a => simpa using (UnifLim.const c).smul hM a

structure Reg (τ : (J → ℤ) → W →L[ℂ_[p]] W) (L : ℝ) (w : W) : Prop where
  le : ∀ e, ‖τ (gen e)‖ ≤ L
  zero : τ 0 w = w
  add : ∀ k l, τ k (τ l w) = τ (k + l) w

def op (τ : (J → ℤ) → W →L[ℂ_[p]] W) (w : W) : 𝒜.R →L[ℂ_[p]] W := Classical.epsilon fun l => (∀ k, l (𝒜.α k) = τ k w) ∧ ∀ f, ‖l f‖ ≤ ‖w‖ * ‖f‖

variable {τ : (J → ℤ) → W →L[ℂ_[p]] W} {w : W}

theorem op_spec (h : Reg τ L w) : (∀ k, 𝒜.op τ w (𝒜.α k) = τ k w) ∧ ∀ f, ‖𝒜.op τ w f‖ ≤ ‖w‖ * ‖f‖ :=
  Classical.epsilon_spec (𝒜.lift (τ · w) ‖w‖ (by
    simpa only [h.zero] using norm_le_len (zero_le_one.trans 𝒜.one_le) (τ · w) fun e k => by rw [← h.add]; exact (τ _).le_of_opNorm_le (h.le e) _))

theorem op_mul (h : Reg τ L w) (k f) : τ k (𝒜.op τ w f) = 𝒜.op τ w (𝒜.α k * f) :=
  𝒜.ext ((τ k).comp (𝒜.op τ w)) ((𝒜.op τ w).comp (.mul ℂ_[p] 𝒜.R (𝒜.α k))) (by simp [← AddChar.map_add_eq_mul, (𝒜.op_spec h).1, h.add]) f

theorem eigen [CommRing A] [Algebra ℂ_[p] A] (ρ : 𝒜.R →ₐ[ℂ_[p]] A) {I : Ideal A} (nil : IsNilpotent I) (x : J × ℤˣ → ℂ_[p]) (le : ∀ e, ‖x e‖ ≤ L)
    (mem : ∀ e, ρ (𝒜.α (gen e)) - x e • 1 ∈ I) (Z : 𝒜.R →ₗ[ℂ_[p]] A) (h : ∀ k f, Z (𝒜.α k * f) = ρ (𝒜.α k) * Z f) (f) : Z f = ρ f * Z 1 := by
  suffices ∀ n : ℕ, Z f - ρ f * Z 1 ∈ I ^ n from nil.elim fun n e => sub_eq_zero.1 (by simpa [e] using this n)
  intro n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, y, rfl⟩ := 𝒜.divide x le f
    simp only [map_add, map_smul, map_one, add_mul, smul_one_mul, add_sub_add_left_eq_sub, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, pow_succ]
    refine Ideal.sum_mem _ fun e _ => (congrArg (· ∈ _) ?_).mp (Ideal.mul_mem_mul (ih (y e)) (mem e))
    simp only [sub_mul, map_sub, smul_one_mul, map_smul, h, map_mul]; simp only [Algebra.smul_def]; ring

end Ann
end ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
