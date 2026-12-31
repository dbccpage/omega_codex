import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.CompletionIntegers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing Topology
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
set_option linter.unusedSectionVars false

section H
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def hSet (m : ℕ) : Set (Mat K N N) := {z | ∀ i k, ∃ x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, z i k = (m : Af K) * x}

theorem zero_mem_hSet (m : ℕ) : (0 : Mat K N N) ∈ hSet m := fun _ _ => ⟨0, zero_mem _, by simp⟩

theorem add_mem_hSet {m : ℕ} {z z' : Mat K N N} (h : z ∈ hSet m) (h' : z' ∈ hSet m) : z + z' ∈ hSet m := fun i k => by
  obtain ⟨x, hx, e⟩ := h i k
  obtain ⟨x', hx', e'⟩ := h' i k
  exact ⟨x + x', add_mem hx hx', by simp [e, e', mul_add]⟩

theorem neg_mem_hSet {m : ℕ} {z : Mat K N N} (h : z ∈ hSet m) : -z ∈ hSet m := fun i k => by
  obtain ⟨x, hx, e⟩ := h i k
  exact ⟨-x, neg_mem hx, by simp [e]⟩

theorem sub_mem_hSet {m : ℕ} {z z' : Mat K N N} (h : z ∈ hSet m) (h' : z' ∈ hSet m) : z - z' ∈ hSet m := by
  rw [sub_eq_add_neg]; exact add_mem_hSet h (neg_mem_hSet h')

theorem mul_mem_hSet {m : ℕ} {M z : Mat K N N} (hM : ∀ i k, M i k ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) (h : z ∈ hSet m) : M * z ∈ hSet m :=
  fun i l => by
  choose x hx e using h
  refine ⟨∑ k, M i k * x k l, sum_mem fun k _ => mul_mem (hM i k) (hx k l), ?_⟩
  simp only [Matrix.mul_apply, e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem idempotent_mem_integralAdeles (T : Set (Pl K)) : idem T ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun w => by
  rw [ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem]; split_ifs <;> simp

theorem smul_mem_hSet {m : ℕ} {c : Af K} (hc : c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) {z : Mat K N N} (h : z ∈ hSet m) : c • z ∈ hSet m :=
  fun i k => by
  obtain ⟨x, hx, e⟩ := h i k
  exact ⟨c * x, mul_mem hc hx, by simp [e]; ring⟩

theorem hSet_mono {m m' : ℕ} (d : m ∣ m') : hSet (K := K) (N := N) m' ⊆ hSet m := fun z h i k => by
  obtain ⟨x, hx, e⟩ := h i k
  obtain ⟨c, rfl⟩ := d
  refine ⟨(c : Af K) * x, mul_mem ?_ hx, by rw [e]; push_cast; ring⟩
  rw [← map_natCast (algebraMap K (Af K))]
  have := ArtinSoluble.Z.K.Ad.alg_mem (k := K) (c : 𝓞 K)
  convert this using 2; simp

theorem isOpen_hSet {m : ℕ} (hm : m ≠ 0) : IsOpen (hSet (K := K) (N := N) m) := by
  have hu : IsUnit (m : Af K) := by
    rw [← map_natCast (algebraMap K (Af K))]
    exact (IsUnit.mk0 (m : K) (by exact_mod_cast hm)).map _
  have : hSet (K := K) (N := N) m = ⋂ i, ⋂ k, (fun z : Mat K N N => hu.unit⁻¹.val * z i k) ⁻¹' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)) := by
    ext z
    simp only [hSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    refine forall_congr' fun i => forall_congr' fun k => ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
    · rw [e, ← mul_assoc, IsUnit.val_inv_mul, one_mul]; exact hx
    · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage (continuous_const.mul ((continuous_apply k).comp (continuous_apply i) : Continuous fun z : Mat K N N => z i k))

theorem exists_hSet_sub {U : Set (Mat K N N)} (hU : U ∈ 𝓝 0) : ∃ m : ℕ, m ≠ 0 ∧ hSet m ⊆ U := by
  let S : Set (Mat K N N) := {M | ∀ i k, M i k ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K}
  have hS : IsCompact S := by
    have : S = Set.univ.pi fun _ => Set.univ.pi fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)) := by
      ext M; exact ⟨fun h i _ k _ => h i k, fun h i k => h i trivial k trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
  have : ∀ᶠ a in 𝓝 (0 : Af K), ∀ s ∈ S, a • s ∈ U := hS.eventually_forall_of_forall_eventually fun s _ =>
    continuous_smul.tendsto' ((0 : Af K), s) 0 (zero_smul _ _) hU
  obtain ⟨j, hj⟩ := (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually this).exists
  refine ⟨j.factorial, j.factorial_ne_zero, fun z hz => ?_⟩
  choose x hx e using hz
  have : z = ((j.factorial : ℕ) : Af K) • Matrix.of x := by ext i k; simp [e]
  rw [this]
  exact hj _ hx
end H

section Orb
variable {K : Type} [Field K] [NumberField K] {a b : ℕ} (W : Set (Pl K)) (G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K)))
  (m : ℕ)

def mv (μ : Matrix (Fin a) (Fin b) (Af K)) : Mat K (a + b) (a + b) := tri 1 (idem W • μ)

theorem mv_mul (μ μ' : Matrix (Fin a) (Fin b) (Af K)) : mv W μ * mv W μ' = mv W (μ + μ') := by
  simp only [mv, tri_mul]
  congr 1
  · ext <;> simp
  · simp [smul_add, add_comm]

theorem mv_zero : mv W (0 : Matrix (Fin a) (Fin b) (Af K)) = 1 := by simp [mv]

theorem mv_apply_mem_ints {μ : Matrix (Fin a) (Fin b) (Af K)} (hμ : ∀ r c, idem W * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) (i k : Fin (a + b)) :
    mv W μ i k ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
  simp only [mv, tri_apply]
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
  rcases i' with i' | i' <;> rcases k' with k' | k' <;>
    simp only [Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Prod.fst_one, Prod.snd_one, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  · split_ifs; exacts [one_mem _, zero_mem _]
  · exact hμ _ _
  · exact zero_mem _
  · split_ifs; exacts [one_mem _, zero_mem _]

def orb (y : Mat K (a + b) (a + b)) : Set (Mat K (a + b) (a + b)) := {z | ∃ μ ∈ G, z - mv W μ * y ∈ hSet m}

variable {W G m}

theorem mem_orb_self (y : Mat K (a + b) (a + b)) : y ∈ orb W G m y := ⟨0, zero_mem _, by simp [mv_zero, zero_mem_hSet]⟩

theorem orb_add {y z h : Mat K (a + b) (a + b)} (hz : z ∈ orb W G m y) (hh : h ∈ hSet m) : z + h ∈ orb W G m y := by
  obtain ⟨μ, hμ, e⟩ := hz
  exact ⟨μ, hμ, by rw [add_sub_right_comm]; exact add_mem_hSet e hh⟩

variable (hG : ∀ μ ∈ G, ∀ r c, idem W * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)
include hG

theorem orb_mv {y z : Mat K (a + b) (a + b)} (hz : z ∈ orb W G m y) {μ' : Matrix (Fin a) (Fin b) (Af K)} (hμ' : μ' ∈ G) :
    mv W μ' * z ∈ orb W G m y := by
  obtain ⟨μ, hμ, e⟩ := hz
  refine ⟨μ' + μ, add_mem hμ' hμ, ?_⟩
  rw [← mv_mul, mul_assoc, ← mul_sub]
  exact mul_mem_hSet (mv_apply_mem_ints W (hG μ' hμ')) e

theorem orb_eq {y z : Mat K (a + b) (a + b)} (hz : z ∈ orb W G m y) : orb W G m z = orb W G m y := by
  obtain ⟨μ, hμ, e⟩ := hz
  ext w
  constructor
  · rintro ⟨ν, hν, e'⟩
    refine ⟨ν + μ, add_mem hν hμ, ?_⟩
    have : w - mv W (ν + μ) * y = (w - mv W ν * z) + mv W ν * (z - mv W μ * y) := by
      rw [← mv_mul, mul_sub, mul_assoc]; abel
    rw [this]; exact add_mem_hSet e' (mul_mem_hSet (mv_apply_mem_ints W (hG ν hν)) e)
  · rintro ⟨ν, hν, e'⟩
    refine ⟨ν + -μ, add_mem hν (neg_mem hμ), ?_⟩
    have : w - mv W (ν + -μ) * z = (w - mv W ν * y) - mv W (ν + -μ) * (z - mv W μ * y) := by
      rw [mul_sub, ← mul_assoc, mv_mul, neg_add_cancel_right]; abel
    rw [this]; exact sub_mem_hSet e' (mul_mem_hSet (mv_apply_mem_ints W (hG _ (add_mem hν (neg_mem hμ)))) e)

theorem orb_eq_or_disjoint (y y' : Mat K (a + b) (a + b)) : orb W G m y = orb W G m y' ∨ Disjoint (orb W G m y) (orb W G m y') := by
  by_cases h : Disjoint (orb W G m y) (orb W G m y')
  · exact Or.inr h
  · obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.1 h
    exact Or.inl ((orb_eq hG hz).symm.trans (orb_eq hG hz'))

omit hG in
theorem isOpen_orb (hm : m ≠ 0) (y : Mat K (a + b) (a + b)) : IsOpen (orb W G m y) := by
  have : orb W G m y = ⋃ μ ∈ G, (fun z => z - mv W μ * y) ⁻¹' hSet m := by ext z; simp [orb]
  rw [this]
  exact isOpen_biUnion fun μ _ => (isOpen_hSet hm).preimage (continuous_sub_right _)

omit hG in
theorem isClosed_orb (hm : m ≠ 0) (y : Mat K (a + b) (a + b)) : IsClosed (orb W G m y) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun z hz => ⟨(fun w => w - z) ⁻¹' hSet m, fun w hw hw' => hz ?_,
    (isOpen_hSet hm).preimage (continuous_sub_right _), by simp [zero_mem_hSet]⟩)
  have := orb_add hw' (neg_mem_hSet hw)
  simpa using this

end Orb

section Fin
variable {K : Type} [Field K] [NumberField K] {a b : ℕ} {W : Set (Pl K)} {G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K))} {m : ℕ}

theorem orb_sub {Y : Set (Mat K (a + b) (a + b))} (hYH : ∀ y ∈ Y, ∀ h ∈ hSet m, y + h ∈ Y)
    (hYG : ∀ μ ∈ G, ∀ y ∈ Y, mv W μ * y ∈ Y) {y : Mat K (a + b) (a + b)} (hy : y ∈ Y) : orb W G m y ⊆ Y := by
  rintro z ⟨μ, hμ, e⟩
  have := hYH _ (hYG μ hμ y hy) _ e
  simpa using this

variable (hG : ∀ μ ∈ G, ∀ r c, idem W * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)
include hG

theorem exists_finset_disjoint_orb_cover {Y : Set (Mat K (a + b) (a + b))} (hY : IsCompact Y) (hm : m ≠ 0) (hYH : ∀ y ∈ Y, ∀ h ∈ hSet m, y + h ∈ Y)
    (hYG : ∀ μ ∈ G, ∀ y ∈ Y, mv W μ * y ∈ Y) :
    ∃ F : Finset (Mat K (a + b) (a + b)), (∀ y ∈ F, y ∈ Y) ∧ (↑F : Set _).PairwiseDisjoint (orb W G m) ∧
      (⋃ y ∈ F, orb W G m y) = Y := by
  obtain ⟨F0, hF0Y, hF0, hcov⟩ := hY.elim_finite_subcover_image (b := Y) (c := orb W G m)
    (fun y _ => isOpen_orb hm y) (fun y hy => Set.mem_biUnion hy (mem_orb_self y))
  let T : Finset (Set (Mat K (a + b) (a + b))) := hF0.toFinset.image (orb W G m)
  have hrep : ∀ S ∈ T, ∃ y ∈ F0, orb W G m y = S := fun S hS => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hS
    exact ⟨y, hF0.mem_toFinset.1 hy, rfl⟩
  choose! rep hrepF hrepS using hrep
  refine ⟨T.image rep, fun y hy => ?_, fun y hy y' hy' ne => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hy
    exact hF0Y (hrepF S hS)
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy')
    rcases orb_eq_or_disjoint hG (rep S) (rep S') with e | d
    · exact absurd (by rw [← hrepS S hS, ← hrepS S' hS', e]) ne
    · exact d
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun y hy => ?_) fun z hz => ?_
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hy
      exact orb_sub hYH hYG (hF0Y (hrepF S hS))
    · obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hcov hz)
      have hS : orb W G m y ∈ T := Finset.mem_image.2 ⟨y, hF0.mem_toFinset.2 hy, rfl⟩
      refine Set.mem_iUnion₂.2 ⟨rep _, Finset.mem_image.2 ⟨_, hS, rfl⟩, ?_⟩
      rw [hrepS _ hS]; exact hzy
end Fin

section Ev
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem mat_ext_ev {A B : Mat K n n} (h : ∀ w, A.map (ArtinSoluble.Z.K.Ad.ev w) = B.map (ArtinSoluble.Z.K.Ad.ev w)) : A = B :=
  Matrix.ext fun i k => ArtinSoluble.Z.K.Ad.ev_ext fun w => congrFun (congrFun (h w) i) k

theorem map_ev_idem_smul (T : Set (Pl K)) (A : Mat K n n) (w : Pl K) :
    (idem T • A).map (ArtinSoluble.Z.K.Ad.ev w) = if w ∈ T then A.map (ArtinSoluble.Z.K.Ad.ev w) else 0 := by
  ext i k; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
  split_ifs <;> simp

theorem mem_hSet_iff_split {m : ℕ} (T : Set (Pl K)) {z : Mat K n n} :
    z ∈ hSet m ↔ idem Tᶜ • z ∈ hSet m ∧ idem T • z ∈ hSet m := by
  refine ⟨fun h => ⟨smul_mem_hSet (idempotent_mem_integralAdeles _) h, smul_mem_hSet (idempotent_mem_integralAdeles _) h⟩, fun h => ?_⟩
  have : z = idem Tᶜ • z + idem T • z := by rw [← add_smul, add_comm, idem_add_compl, one_smul]
  rw [this]; exact add_mem_hSet h.1 h.2

theorem sum_mem_hSet {m : ℕ} {ι : Type} (s : Finset ι) {z : ι → Mat K n n} (h : ∀ i ∈ s, z i ∈ hSet m) :
    ∑ i ∈ s, z i ∈ hSet m :=
  Finset.sum_induction z (· ∈ hSet m) (fun _ _ => add_mem_hSet) (zero_mem_hSet m) h
end Ev

theorem tri_map {a b : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (l : SquareMatrix₁₃ a R × SquareMatrix₁₃ b R)
    (w : Matrix (Fin a) (Fin b) R) : (tri l w).map f = tri (l.1.map f, l.2.map f) (w.map f) := by
  ext i j; simp only [Matrix.map_apply, tri_apply]
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp

section Mv
variable {K : Type} [Field K] [NumberField K] {a b : ℕ} (W : Set (Pl K))

theorem map_ev_mv (μ : Matrix (Fin a) (Fin b) (Af K)) (w : Pl K) :
    (mv W μ).map (ArtinSoluble.Z.K.Ad.ev w) = if w ∈ W then tri 1 (μ.map (ArtinSoluble.Z.K.Ad.ev w)) else 1 := by
  rw [mv, tri_map]
  split_ifs with hw
  · congr 1
    · refine Prod.ext ?_ ?_ <;> simp [Matrix.map_one]
    · ext r c; simp [Matrix.smul_apply, ArtinSoluble.Z.K.Ad.ev_idem, hw]
  · rw [← tri_one]; congr 1
    · refine Prod.ext ?_ ?_ <;> simp [Matrix.map_one]
    · ext r c; simp [Matrix.smul_apply, ArtinSoluble.Z.K.Ad.ev_idem, hw]

theorem idem_compl_mv (μ : Matrix (Fin a) (Fin b) (Af K)) (y : Mat K (a + b) (a + b)) :
    idem Wᶜ • (mv W μ * y) = idem Wᶜ • y := by
  refine mat_ext_ev fun w => ?_
  rw [map_ev_idem_smul, map_ev_idem_smul, Matrix.map_mul, map_ev_mv]
  by_cases hw : w ∈ W <;> simp [hw]
end Mv

section Box
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)}

theorem map_π_eq (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {n : ℕ} (z : Mat K n n) (v : P) :
    z.map (X.π v) = (z.map (ArtinSoluble.Z.K.Ad.ev (X.pl v))).map (X.iso v) := by
  ext i j; simp [X.π_eq]; rfl

theorem map_π_inj (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {n : ℕ} {z z' : Mat K n n} {v : P} (h : z.map (X.π v) = z'.map (X.π v)) :
    z.map (ArtinSoluble.Z.K.Ad.ev (X.pl v)) = z'.map (ArtinSoluble.Z.K.Ad.ev (X.pl v)) := by
  rw [map_π_eq, map_π_eq] at h
  exact Matrix.map_injective (X.iso v).injective h

theorem glue_map (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {n m' : Type}
    (M : P → Matrix n m' (Af K)) (v0 : P) :
    (∑ v, idem {X.pl v} • M v).map (ArtinSoluble.Z.K.Ad.ev (X.pl v0)) = (M v0).map (ArtinSoluble.Z.K.Ad.ev (X.pl v0)) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.sum_apply, map_sum, Finset.sum_eq_single v0]
  · rw [Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, if_pos (Set.mem_singleton _), one_mul, Matrix.map_apply]
  · intro v _ hv
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem,
      if_neg (fun e => hv (X.pl.injective (Set.mem_singleton_iff.1 e)).symm), zero_mul]
  · simp

theorem glue_map_out (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {n m' : Type} (M : P → Matrix n m' (Af K)) {w : Pl K}
    (hw : w ∉ Set.range X.pl) : (∑ v, idem {X.pl v} • M v).map (ArtinSoluble.Z.K.Ad.ev w) = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem,
    if_neg (fun e => hw ⟨v, (Set.mem_singleton_iff.1 e).symm⟩), zero_mul]

variable (𝔰 : Stage Q K F) {a b : ℕ} (G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K))) (m : ℕ)

def pieceSlice (W : Set (Pl K)) (y : Mat K (a + b) (a + b)) : Set (Mat K (a + b) (a + b)) :=
  {z | idem Wᶜ • (z - y) ∈ hSet m ∧ idem W • (z - 1) ∈ hSet m}

def localImageAbovePrime (O : Set (Mat K (a + b) (a + b))) (v : P) : Set (GL (Fin (a + b)) (𝒦 v)) := {g | ∃ z ∈ O, z.map (𝔰.X.π v) = g.val}

variable {𝔰 G m}

theorem box_orb (hG : ∀ μ ∈ G, ∀ r c, idem (wild p K) * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)
    (hglue : ∀ μs : P → Matrix (Fin a) (Fin b) (Af K), (∀ v, μs v ∈ G) → ∑ v, idem {𝔰.X.pl v} • μs v ∈ G)
    {y : Mat K (a + b) (a + b)} (hO : orb (wild p K) G m y ⊆ dom p 𝔰.j K (a + b)) :
    𝔰.box (pieceSlice m (wild p K) y) (localImageAbovePrime 𝔰 (orb (wild p K) G m y)) = orb (wild p K) G m y := by
  set W := wild p K with hW
  have hWr : W = Set.range 𝔰.X.pl := wild_eq_range 𝔰.X
  have hs : ∀ z : Mat K (a + b) (a + b), idem Wᶜ • ((idem Wᶜ • (z - 1) + 1) - y) = idem Wᶜ • (z - y) := fun z => by
    rw [smul_sub, smul_add, smul_smul, idem_mul, Set.inter_self, smul_sub, smul_sub]; abel
  have hs' : ∀ z : Mat K (a + b) (a + b), idem W • ((idem Wᶜ • (z - 1) + 1) - 1) = 0 := fun z => by
    rw [add_sub_cancel_right, smul_smul, idem_mul, Set.inter_compl_self, idem_empty, zero_smul]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have hc : idem Wᶜ • (z - y) ∈ hSet m := by rw [← hs]; exact h1.1
    choose g hg hgz using h2
    choose zv hzv hzvz using hg
    choose μs hμs hH using hzv
    refine ⟨∑ v, idem {𝔰.X.pl v} • μs v, hglue μs hμs, (mem_hSet_iff_split W).2 ⟨?_, ?_⟩⟩
    · rw [smul_sub, idem_compl_mv, ← smul_sub]; exact hc
    · have : idem W • (z - mv W (∑ v, idem {𝔰.X.pl v} • μs v) * y) =
          ∑ v, idem {𝔰.X.pl v} • (zv v - mv W (μs v) * y) := by
        refine mat_ext_ev fun w => ?_
        rw [map_ev_idem_smul]
        split_ifs with hw
        · rw [hWr] at hw
          obtain ⟨v0, rfl⟩ := hw
          rw [glue_map 𝔰.X, Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, map_ev_mv, map_ev_mv,
            if_pos (hWr ▸ ⟨v0, rfl⟩), if_pos (hWr ▸ ⟨v0, rfl⟩), glue_map 𝔰.X,
            map_π_inj 𝔰.X ((hgz v0).trans (hzvz v0).symm)]
        · rw [glue_map_out 𝔰.X _ (hWr ▸ hw)]
      rw [this]
      exact sum_mem_hSet _ fun v _ => smul_mem_hSet (idempotent_mem_integralAdeles _) (hH v)
  · intro hz
    obtain ⟨μ, hμ, e⟩ := hz
    refine ⟨⟨by rw [hs, smul_sub, ← idem_compl_mv W μ y, ← smul_sub]; exact smul_mem_hSet (idempotent_mem_integralAdeles _) e,
      by rw [hs']; exact zero_mem_hSet m⟩, fun v => ?_⟩
    have hdet : (z.map (𝔰.X.π v)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, 𝔰.X.π_eq]
      refine (map_ne_zero (𝔰.X.iso v)).2 ?_
      exact (hO ⟨μ, hμ, e⟩).1 _ (wild_sub_mul_right p 𝔰.j (by rw [wild_eq_range 𝔰.X]; exact ⟨v, rfl⟩))
    exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, ⟨z, ⟨μ, hμ, e⟩, rfl⟩, rfl⟩
end Box

section Test
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem isCompact_hSet (m : ℕ) : IsCompact (hSet (K := K) (N := n) m) := by
  let S : Set (Mat K n n) := {M | ∀ i k, M i k ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K}
  have hS : IsCompact S := by
    have : S = Set.univ.pi fun _ => Set.univ.pi fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)) := by
      ext M; exact ⟨fun h i _ k _ => h i k, fun h i k => h i trivial k trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
  have : hSet (K := K) (N := n) m = (fun M => (m : Af K) • M) '' S := by
    ext z
    constructor
    · intro hz
      choose x hx e using hz
      exact ⟨Matrix.of x, hx, by ext i k; simp [e]⟩
    · rintro ⟨M, hM, rfl⟩ i k
      exact ⟨M i k, hM i k, by simp⟩
  rw [this]
  exact hS.image (continuous_const_smul _)

theorem map_ev_compl_eq {W : Set (Pl K)} {z z' : Mat K n n} (h : idem Wᶜ • z = idem Wᶜ • z') {w : Pl K} (hw : w ∉ W) :
    z.map (ArtinSoluble.Z.K.Ad.ev w) = z'.map (ArtinSoluble.Z.K.Ad.ev w) := by
  have := congrArg (fun A : Mat K n n => A.map (ArtinSoluble.Z.K.Ad.ev w)) h
  simpa [map_ev_idem_smul, hw] using this

theorem ev_det (w : Pl K) (z : Mat K n n) : ArtinSoluble.Z.K.Ad.ev w z.det = (z.map (ArtinSoluble.Z.K.Ad.ev w)).det := by
  rw [RingHom.map_det]; rfl
end Test

section BoxTest
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)}
  {𝔰 : Stage Q K F} {a b : ℕ} {G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K))} {m : ℕ}

theorem transfer {y z : Mat K (a + b) (a + b)} (hz : z ∈ pieceSlice m (wild p K) y) :
    idem (wild p K)ᶜ • z + idem (wild p K) • y ∈ orb (wild p K) G m y ∧
      idem (wild p K)ᶜ • z = idem (wild p K)ᶜ • (idem (wild p K)ᶜ • z + idem (wild p K) • y) := by
  have e1 : idem (wild p K)ᶜ • z + idem (wild p K) • y - y = idem (wild p K)ᶜ • (z - y) := by
    have hc : idem (wild p K)ᶜ = 1 - idem (wild p K) := by rw [← idem_add_compl (wild p K)]; ring
    rw [smul_sub, hc, sub_smul, sub_smul, one_smul, one_smul]; abel
  refine ⟨⟨0, zero_mem _, by rw [mv_zero, one_mul, e1]; exact hz.1⟩, ?_⟩
  rw [smul_add, smul_smul, smul_smul, idem_mul, idem_mul, Set.inter_self, Set.inter_comm, Set.inter_compl_self, idem_empty,
    zero_smul, add_zero]

theorem pieceSlice_test (hm : m ≠ 0) (hV : ∀ h ∈ hSet (K := K) (N := a + b) m, ∀ w ∈ wild p K, ArtinSoluble.Z.K.Ad.ev w (1 + h).det ≠ 0)
    {y : Mat K (a + b) (a + b)} (hO : orb (wild p K) G m y ⊆ dom p 𝔰.j K (a + b)) :
    Kron.IsTest (dom p 𝔰.j K (a + b)) (pieceSlice m (wild p K) y) := by
  set W := wild p K with hW
  set c : Mat K (a + b) (a + b) := idem Wᶜ • y + idem W • 1 with hc
  have hmem : ∀ z, z ∈ pieceSlice m W y ↔ z - c ∈ hSet m := fun z => by
    rw [mem_hSet_iff_split W]
    have e1 : idem Wᶜ • (z - c) = idem Wᶜ • (z - y) := by
      rw [hc, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, idem_mul, idem_mul, Set.inter_self, Set.inter_comm,
        Set.inter_compl_self, idem_empty, zero_smul, add_zero]
    have e2 : idem W • (z - c) = idem W • (z - 1) := by
      rw [hc, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, idem_mul, idem_mul, Set.inter_self,
        Set.inter_compl_self, idem_empty, zero_smul, zero_add]
    rw [e1, e2]; rfl
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · have : pieceSlice m W y = (fun h => c + h) '' hSet m := by
      ext z; rw [hmem]; exact ⟨fun h => ⟨_, h, add_sub_cancel _ _⟩, by rintro ⟨h, hh, rfl⟩; simpa using hh⟩
    rw [this]; exact (isCompact_hSet m).image (continuous_const_add c)
  · have : pieceSlice m W y = (fun z => z - c) ⁻¹' hSet m := by ext z; exact hmem z
    rw [this]; exact (isOpen_hSet hm).preimage (continuous_sub_right c)
  · obtain ⟨hz', e⟩ := transfer (G := G) hz
    have hd := hO hz'
    have hWpj : W ⊆ wild (p * 𝔰.j) K := wild_sub_mul_right p 𝔰.j
    have hz1 : ∀ w ∈ W, ArtinSoluble.Z.K.Ad.ev w z.det ≠ 0 := fun w hw => by
      have h1 := hV _ hz.2 w hw
      rw [ev_det] at h1 ⊢
      convert h1 using 2
      rw [Matrix.map_add _ (map_add _), map_ev_idem_smul, if_pos hw, Matrix.map_sub _ (map_sub _),
        Matrix.map_one _ (map_zero _) (map_one _)]
      abel
    refine ⟨fun w hw => ?_, ?_⟩
    · by_cases hwW : w ∈ W
      · exact hz1 w hwW
      · rw [ev_det, map_ev_compl_eq e hwW, ← ev_det]; exact hd.1 w hw
    · obtain ⟨w, hw, hne⟩ := hd.2
      refine ⟨w, hw, ?_⟩
      rw [ev_det, map_ev_compl_eq e (fun h => hw (hWpj h)), ← ev_det]; exact hne
end BoxTest

section Ubox
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)}
  {𝔰 : Stage Q K F} {a b : ℕ} {G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K))} {m : ℕ}

theorem proj_single₂ (X : ArtinSoluble.L.Op.Frame Q K 𝒦) (v : P) (e : IsDedekindDomain.HeightOneSpectrum.adicCompletion K (X.pl v)) :
    X.π v (singleTerm₂ (X.pl v) e) = X.iso v e := by
  rw [X.π_eq]; change X.iso v (Pi.single (M := fun w => IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) (X.pl v) e (X.pl v)) = _
  rw [Pi.single_eq_same]

theorem matrix_of_sgl_mem_hSet_of_valuation_le (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {n : ℕ} (hm : m ≠ 0) (v : P) (E : Matrix (Fin n) (Fin n) (𝒦 v))
    (hE : ∀ i k, Valued.v ((X.iso v).symm (E i k)) ≤ (X.pl v).valuation K (m : K)) :
    Matrix.of (fun i k => singleTerm₂ (X.pl v) ((X.iso v).symm (E i k))) ∈ hSet (K := K) (N := n) m := fun i k => by
  set e := (X.iso v).symm (E i k)
  have hm' : algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K (X.pl v)) (m : K) ≠ 0 :=
    (map_ne_zero _).2 (by exact_mod_cast hm)
  refine ⟨singleTerm₂ (X.pl v) (e / algebraMap K _ (m : K)), fun w => ?_, ?_⟩
  · rw [ArtinSoluble.Z.K.Ad.val_eq, eval_single_place]
    by_cases hw : w = X.pl v
    · subst hw
      rw [Pi.single_eq_same, map_div₀, ArtinSoluble.Z.K.Ad.v_alg]
      exact div_le_one_of_le₀ (hE i k) zero_le
    · rw [Pi.single_eq_of_ne hw, map_zero]; exact zero_le
  · refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    rw [map_mul, ← map_natCast (algebraMap K (Af K)), Matrix.of_apply, eval_single_place, eval_single_place]
    by_cases hw : w = X.pl v
    · subst hw
      rw [Pi.single_eq_same, Pi.single_eq_same]
      change e = algebraMap K _ (m : K) * (e / algebraMap K _ (m : K))
      field_simp
    · rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw, mul_zero]

theorem isTest_ubox_orb (hm : m ≠ 0) {y : Mat K (a + b) (a + b)} (hO : orb (wild p K) G m y ⊆ dom p 𝔰.j K (a + b))
    (hc : IsCompact (orb (wild p K) G m y)) (v : P) : Kron.IsTest .univ (localImageAbovePrime 𝔰 (orb (wild p K) G m y) v) := by
  set O := orb (wild p K) G m y with hOdef
  have hdet : ∀ z ∈ O, (z.map (𝔰.X.π v)).det ≠ 0 := fun z hz => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, 𝔰.X.π_eq]
    refine (map_ne_zero (𝔰.X.iso v)).2 ?_
    exact (hO hz).1 _ (wild_sub_mul_right p 𝔰.j (by rw [wild_eq_range 𝔰.X]; exact ⟨v, rfl⟩))
  refine ⟨?_, ?_, Set.subset_univ _⟩
  · have : CompactSpace O := isCompact_iff_compactSpace.1 hc
    let f : O → GL (Fin (a + b)) (𝒦 v) := fun z => GeneralLinearGroup.mkOfDetNeZero _ (hdet z.1 z.2)
    have hA : Continuous fun z : O => z.1.map (𝔰.X.π v) := continuous_subtype_val.matrix_map (𝔰.X.cont v)
    have hf : Continuous f := by
      refine Units.continuous_iff.2 ⟨hA, ?_⟩
      have : (fun z : O => ((f z)⁻¹ : GL (Fin (a + b)) (𝒦 v)).val) =
          fun z => (z.1.map (𝔰.X.π v)).det⁻¹ • (z.1.map (𝔰.X.π v)).adjugate := by
        funext z
        rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
      rw [this]
      exact (hA.matrix_det.inv₀ fun z => hdet z.1 z.2).smul hA.matrix_adjugate
    have : localImageAbovePrime 𝔰 O v = Set.range f := by
      ext g
      constructor
      · rintro ⟨z, hz, e⟩; exact ⟨⟨z, hz⟩, Units.ext e⟩
      · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, rfl⟩
    rw [this]; exact isCompact_range hf
  · have hS : IsOpen ((fun z : Mat K (a + b) (a + b) => z.map (𝔰.X.π v)) '' O) := by
      refine isOpen_iff_forall_mem_open.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      let B : Set (IsDedekindDomain.HeightOneSpectrum.adicCompletion K (𝔰.X.pl v)) :=
        {x | Valued.v x ≤ (𝔰.X.pl v).valuation K (m : K)}
      have hB : IsOpen B := (ArtinSoluble.Z.K.Ad.isClopen_v (𝔰.X.pl v) (by exact_mod_cast hm)).isOpen
      refine ⟨{M | ∀ i k, (𝔰.X.iso v).symm ((M - z.map (𝔰.X.π v)) i k) ∈ B}, ?_, ?_, ?_⟩
      · intro M hM
        refine ⟨z + Matrix.of (fun i k => singleTerm₂ (𝔰.X.pl v) ((𝔰.X.iso v).symm ((M - z.map (𝔰.X.π v)) i k))),
          orb_add hz (matrix_of_sgl_mem_hSet_of_valuation_le 𝔰.X hm v _ hM), ?_⟩
        ext i k
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, proj_single₂, RingEquiv.apply_symm_apply,
          Matrix.sub_apply]
        abel
      · have hB' : IsOpen ((𝔰.X.iso v) '' B) := (𝔰.X.homeo v).isOpenMap _ hB
        have hiff : ∀ x, (𝔰.X.iso v).symm x ∈ B ↔ x ∈ (𝔰.X.iso v) '' B := fun x =>
          ⟨fun h => ⟨_, h, RingEquiv.apply_symm_apply _ _⟩, fun ⟨c, hc, e⟩ => by rw [← e, RingEquiv.symm_apply_apply]; exact hc⟩
        have : {M : Matrix (Fin (a + b)) (Fin (a + b)) (𝒦 v) | ∀ i k, (𝔰.X.iso v).symm ((M - z.map (𝔰.X.π v)) i k) ∈ B} =
            ⋂ i, ⋂ k, (fun M : Matrix (Fin (a + b)) (Fin (a + b)) (𝒦 v) =>
              M i k - z.map (𝔰.X.π v) i k) ⁻¹' ((𝔰.X.iso v) '' B) := by ext; simp only [hiff, Matrix.sub_apply]; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
          hB'.preimage ((continuous_apply_apply i k).sub continuous_const)
      · intro i k; simp [B]
    exact hS.preimage Units.continuous_val
end Ubox

section Inv
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)}
  {𝔰 : Stage Q K F} {a b : ℕ} {G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K))} {m : ℕ}

def lift (X : ArtinSoluble.L.Op.Frame Q K 𝒦) (v : P) (m' : Matrix (Fin a) (Fin b) (𝒦 v)) : Matrix (Fin a) (Fin b) (Af K) :=
  Matrix.of fun r c => singleTerm₂ (X.pl v) ((X.iso v).symm (m' r c))

theorem map_π_mv_lift (X : ArtinSoluble.L.Op.Frame Q K 𝒦) (v : P) (m' : Matrix (Fin a) (Fin b) (𝒦 v)) :
    (mv (wild p K) (lift X v m')).map (X.π v) = tri 1 m' := by
  rw [map_π_eq, map_ev_mv, if_pos (by rw [wild_eq_range X]; exact ⟨v, rfl⟩)]
  have := tri_map (X.iso v).toRingHom (1 : SquareMatrix₁₃ a (IsDedekindDomain.HeightOneSpectrum.adicCompletion K (X.pl v)) ×
    SquareMatrix₁₃ b (IsDedekindDomain.HeightOneSpectrum.adicCompletion K (X.pl v))) ((lift X v m').map (ArtinSoluble.Z.K.Ad.ev (X.pl v)))
  refine this.trans ?_
  congr 1
  · refine Prod.ext ?_ ?_ <;> simp [Matrix.map_one]
  · ext r c
    simp only [Matrix.map_apply, lift, Matrix.of_apply, eval_single_place, Pi.single_eq_same, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.apply_symm_apply]

theorem rad_neg_mul {R : Type} [CommRing R] (m' : Matrix (Fin a) (Fin b) R) : rad (-m') * rad m' = 1 :=
  Units.ext (by simp [rad, tri_mul])

theorem radInv_indicator_ubox_orb (hG : ∀ μ ∈ G, ∀ r c, idem (wild p K) * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) (v : P)
    (hlift : ∀ m' : Matrix (Fin a) (Fin b) (𝒦 v), m' ∈ radInt (𝒦 v) a b → lift 𝔰.X v m' ∈ G)
    (y : Mat K (a + b) (a + b)) (B : Type) [Zero B] [One B] :
    RadInv ((localImageAbovePrime 𝔰 (orb (wild p K) G m y) v).indicator fun _ => (1 : B)) := by
  set U := localImageAbovePrime 𝔰 (orb (wild p K) G m y) v
  have step : ∀ m' ∈ radInt (𝒦 v) a b, ∀ g ∈ U, rad m' * g ∈ U := by
    rintro m' hm' g ⟨z, hz, e⟩
    refine ⟨mv (wild p K) (lift 𝔰.X v m') * z, orb_mv hG hz (hlift m' hm'), ?_⟩
    rw [Matrix.map_mul, map_π_mv_lift, e]; rfl
  intro m' hm' g
  by_cases h : g ∈ U
  · rw [Set.indicator_of_mem (step m' hm' g h), Set.indicator_of_mem h]
  · have hneg : -m' ∈ radInt (𝒦 v) a b := fun r c => by simpa using hm' r c
    have : rad m' * g ∉ U := fun h' => h (by
      have := step (-m') hneg _ h'
      rwa [← mul_assoc, rad_neg_mul, one_mul] at this)
    rw [Set.indicator_of_notMem this, Set.indicator_of_notMem h]
end Inv

section Choose
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exists_m {W : Set (Pl K)} (hW : W.Finite) {Y : Set (Mat K n n)} (hY : IsCompact Y) (hYo : IsOpen Y) {ι' : Type}
    (c : ι' → Set (Mat K n n)) (hc : ∀ i, IsOpen (c i)) (hYc : Y ⊆ ⋃ i, c i) :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ h ∈ hSet (K := K) (N := n) m, ∀ w ∈ W, ArtinSoluble.Z.K.Ad.ev w (1 + h).det ≠ 0) ∧
      (∀ y ∈ Y, ∀ h ∈ hSet m, y + h ∈ Y) ∧ ∀ y ∈ Y, ∃ i, ∀ h ∈ hSet m, y + h ∈ c i := by
  have hV : {h : Mat K n n | ∀ w ∈ W, ArtinSoluble.Z.K.Ad.ev w (1 + h).det ≠ 0} ∈ 𝓝 0 := by
    have : {h : Mat K n n | ∀ w ∈ W, ArtinSoluble.Z.K.Ad.ev w (1 + h).det ≠ 0} = ⋂ w ∈ W, {h | ArtinSoluble.Z.K.Ad.ev w (1 + h).det ≠ 0} := by
      ext; simp
    rw [this]
    refine (Filter.biInter_mem hW).2 fun w _ => IsOpen.mem_nhds ?_ (by simp)
    exact isOpen_ne_fun ((ArtinSoluble.Z.K.Ad.continuous_ev w).comp ((continuous_const.add continuous_id).matrix_det)) continuous_const
  obtain ⟨m0, hm0, hm0V⟩ := exists_hSet_sub hV
  have hloc : ∀ y ∈ Y, ∃ i, ∃ my : ℕ, my ≠ 0 ∧ ∀ h ∈ hSet (K := K) (N := n) my, y + h ∈ Y ∧ y + h ∈ c i := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hYc hy)
    have : (fun h => y + h) ⁻¹' (Y ∩ c i) ∈ 𝓝 (0 : Mat K n n) :=
      ((hYo.inter (hc i)).preimage (continuous_const_add y)).mem_nhds (by simpa using And.intro hy hi)
    obtain ⟨my, hmy, hsub⟩ := exists_hSet_sub this
    exact ⟨i, my, hmy, fun h hh => hsub hh⟩
  choose! i my hmy hsub using hloc
  obtain ⟨F0, hF0Y, hF0, hcov⟩ := hY.elim_finite_subcover_image (b := Y) (c := fun y => (fun z => z - y) ⁻¹' hSet (my y))
    (fun y hy => (isOpen_hSet (hmy y hy)).preimage (continuous_sub_right y))
    (fun y hy => Set.mem_biUnion hy (by simpa using zero_mem_hSet (my y)))
  refine ⟨m0 * ∏ y ∈ hF0.toFinset, my y, ?_, fun h hh => hm0V (hSet_mono (dvd_mul_right _ _) hh), ?_, ?_⟩
  · exact mul_ne_zero hm0 (Finset.prod_ne_zero_iff.2 fun y hy => hmy y (hF0Y (hF0.mem_toFinset.1 hy)))
  all_goals
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hcov hz)
    have hyY := hF0Y hy
    have hd : my y ∣ m0 * ∏ y ∈ hF0.toFinset, my y :=
      (Finset.dvd_prod_of_mem _ (hF0.mem_toFinset.2 hy)).trans (dvd_mul_left _ _)
    have key : ∀ h ∈ hSet (K := K) (N := n) (m0 * ∏ y ∈ hF0.toFinset, my y), z + h = y + ((z - y) + h) ∧
        (z - y) + h ∈ hSet (my y) := fun h hh => ⟨by abel, add_mem_hSet hzy (hSet_mono hd hh)⟩
  · intro h hh
    obtain ⟨e, hm⟩ := key h hh
    rw [e]; exact (hsub y hyY _ hm).1
  · refine ⟨i y hyY, fun h hh => ?_⟩
    obtain ⟨e, hm⟩ := key h hh
    rw [e]; exact (hsub y hyY _ hm).2
end Choose

section Final
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)}

theorem pieces (𝔰 : Stage Q K F) {a b : ℕ} (G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K)))
    (hG : ∀ μ ∈ G, ∀ r c, idem (wild p K) * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)
    (hglue : ∀ μs : P → Matrix (Fin a) (Fin b) (Af K), (∀ v, μs v ∈ G) → ∑ v, idem {𝔰.X.pl v} • μs v ∈ G)
    {Y : Set (Mat K (a + b) (a + b))} (hY : Kron.IsTest (dom p 𝔰.j K (a + b)) Y)
    (hYG : ∀ μ ∈ G, ∀ y ∈ Y, mv (wild p K) μ * y ∈ Y) {m : ℕ} (hm : m ≠ 0)
    (hV : ∀ h ∈ hSet (K := K) (N := a + b) m, ∀ w ∈ wild p K, ArtinSoluble.Z.K.Ad.ev w (1 + h).det ≠ 0)
    (hYH : ∀ y ∈ Y, ∀ h ∈ hSet m, y + h ∈ Y) :
    ∃ S : Finset (Mat K (a + b) (a + b)), (∀ y ∈ S, y ∈ Y) ∧ (↑S : Set _).PairwiseDisjoint (orb (wild p K) G m) ∧
      (⋃ y ∈ S, orb (wild p K) G m y) = Y ∧ ∀ y ∈ S,
        𝔰.box (pieceSlice m (wild p K) y) (localImageAbovePrime 𝔰 (orb (wild p K) G m y)) = orb (wild p K) G m y ∧
        Kron.IsTest (dom p 𝔰.j K (a + b)) (pieceSlice m (wild p K) y) ∧ Kron.IsTest (dom p 𝔰.j K (a + b)) (orb (wild p K) G m y) ∧
        (∀ v, Kron.IsTest .univ (localImageAbovePrime 𝔰 (orb (wild p K) G m y) v)) ∧
        ∀ z ∈ pieceSlice m (wild p K) y, ∃ z' ∈ orb (wild p K) G m y, idem (wild p K)ᶜ • z = idem (wild p K)ᶜ • z' := by
  obtain ⟨S, hSY, hdis, hcov⟩ := exists_finset_disjoint_orb_cover hG hY.compact hm hYH hYG
  refine ⟨S, hSY, hdis, hcov, fun y hy => ?_⟩
  have hOY : orb (wild p K) G m y ⊆ Y := orb_sub hYH hYG (hSY y hy)
  have hOd : orb (wild p K) G m y ⊆ dom p 𝔰.j K (a + b) := hOY.trans hY.sub
  have hOc : IsCompact (orb (wild p K) G m y) := hY.compact.of_isClosed_subset (isClosed_orb hm y) hOY
  refine ⟨box_orb hG hglue hOd, pieceSlice_test hm hV hOd, ⟨hOc, isOpen_orb hm y, hOd⟩, fun v => isTest_ubox_orb hm hOd hOc v,
    fun z hz => ⟨_, (transfer (G := G) hz).1, (transfer (G := G) hz).2⟩⟩

theorem cut_plain (𝔰 : Stage Q K F) {N : ℕ} {Y : Set (Mat K N N)} (hY : Kron.IsTest (dom p 𝔰.j K N) Y) {ι' : Type}
    (c : ι' → Set (Mat K N N)) (hc : ∀ i, IsOpen (c i)) (hYc : Y ⊆ ⋃ i, c i) :
    ∃ (ι : Type) (_ : Fintype ι) (Yb : ι → Set (Mat K N N)) (Ub : ι → ∀ v, Set (GL (Fin N) (𝒦 v))),
      (Pairwise fun i i' => Disjoint (𝔰.box (Yb i) (Ub i)) (𝔰.box (Yb i') (Ub i'))) ∧ (⋃ i, 𝔰.box (Yb i) (Ub i)) = Y ∧
      ∀ i, Kron.IsTest (dom p 𝔰.j K N) (Yb i) ∧ Kron.IsTest (dom p 𝔰.j K N) (𝔰.box (Yb i) (Ub i)) ∧
        (∀ v, Kron.IsTest .univ (Ub i v)) ∧ (∃ j, 𝔰.box (Yb i) (Ub i) ⊆ c j) ∧
        ∀ y ∈ Yb i, ∃ y' ∈ 𝔰.box (Yb i) (Ub i), idem (wild p K)ᶜ • y = idem (wild p K)ᶜ • y' := by
  obtain ⟨m, hm, hV, hYH, hYc'⟩ := exists_m (wild_finite (Fact.out : p.Prime).ne_zero) hY.compact hY.isOpen c hc hYc
  let G : AddSubgroup (Matrix (Fin N) (Fin 0) (Af K)) := ⊥
  have hG : ∀ μ ∈ G, ∀ r c, idem (wild p K) * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun μ hμ r c => by
    rw [AddSubgroup.mem_bot.1 hμ]; simp [zero_mem]
  have hglue : ∀ μs : P → Matrix (Fin N) (Fin 0) (Af K), (∀ v, μs v ∈ G) → ∑ v, idem {𝔰.X.pl v} • μs v ∈ G :=
    fun μs h => by simp [G, AddSubgroup.mem_bot.1 (h _)]
  have hYG : ∀ μ ∈ G, ∀ y ∈ Y, mv (wild p K) μ * y ∈ Y := fun μ hμ y hy => by
    rw [AddSubgroup.mem_bot.1 hμ, mv_zero, one_mul]; exact hy
  obtain ⟨S, hSY, hdis, hcov, hS⟩ := pieces (a := N) (b := 0) 𝔰 G hG hglue hY hYG hm hV hYH
  refine ⟨S, inferInstance, fun y => pieceSlice m (wild p K) y.1, fun y => localImageAbovePrime 𝔰 (orb (wild p K) G m y.1), ?_, ?_, fun y => ?_⟩
  · intro y y' ne
    rw [(hS y.1 y.2).1, (hS y'.1 y'.2).1]
    exact hdis y.2 y'.2 (fun e => ne (Subtype.ext e))
  · simp only [fun y : S => (hS y.1 y.2).1]
    rw [← hcov]; ext z; simp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS y.1 y.2
    refine ⟨h2, h1 ▸ h3, h4, ?_, fun z hz => by rw [h1]; exact h5 z hz⟩
    obtain ⟨j, hj⟩ := hYc' y.1 (hSY y.1 y.2)
    refine ⟨j, ?_⟩
    rw [h1]
    rintro z ⟨μ, hμ, e⟩
    rw [AddSubgroup.mem_bot.1 hμ, mv_zero, one_mul] at e
    have := hj _ e
    simpa using this
end Final

end ArtinAllFieldsProofs.BoxDecompositionLift
