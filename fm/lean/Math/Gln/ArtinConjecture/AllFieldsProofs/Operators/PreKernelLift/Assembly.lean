import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.BoxCycleVanishing
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.BoxDecomposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
set_option linter.unusedSectionVars false

theorem isTest_empty {X : Type} [TopologicalSpace X] (O : Set X) : Kron.IsTest O ∅ :=
  ⟨isCompact_empty, isOpen_empty, Set.empty_subset _⟩

theorem dist_biUnion {X B ι : Type} [TopologicalSpace X] [AddCommGroup B] {O : Set X} {m : Set X → B} (h : Kron.IsDist O m)
    (s : Finset ι) {U : ι → Set X} (hU : ∀ i, Kron.IsTest O (U i)) (hd : Pairwise fun i i' => Disjoint (U i) (U i')) :
    m (⋃ i ∈ s, U i) = ∑ i ∈ s, m (U i) ∧ Kron.IsTest O (⋃ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := h ∅ ∅ (isTest_empty O) (isTest_empty O) (Set.disjoint_empty _)
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    exact ⟨by simpa using this, isTest_empty O⟩
  | insert j s hj ih =>
    have hdis : Disjoint (U j) (⋃ i ∈ s, U i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi => hd (fun e => hj (e ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj, h _ _ (hU j) ih.2 hdis, ih.1]
    exact ⟨rfl, ⟨(hU j).compact.union ih.2.compact, (hU j).isOpen.union ih.2.isOpen, Set.union_subset (hU j).sub ih.2.sub⟩⟩

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}

def CutProp (𝔰 : Stage Q K F) (a b : ℕ) : Prop :=
  ∀ Y : Set (Mat K (a + b) (a + b)), Kron.IsTest (dom p 𝔰.j K (a + b)) Y →
    (∀ m ∈ divOn a b (wild p K) 1, ∀ y ∈ Y, tri 1 (idem (wild p K) • m) * y ∈ Y) →
    ∃ (ι : Type) (_ : Fintype ι) (Yb : ι → Set (Mat K (a + b) (a + b))) (Ub : ι → ∀ v, Set (GL (Fin (a + b)) (𝒦 v))),
      (Pairwise fun i i' => Disjoint (𝔰.box (Yb i) (Ub i)) (𝔰.box (Yb i') (Ub i'))) ∧ (⋃ i, 𝔰.box (Yb i) (Ub i)) = Y ∧
      ∀ i, Kron.IsTest (dom p 𝔰.j K (a + b)) (Yb i) ∧ Kron.IsTest (dom p 𝔰.j K (a + b)) (𝔰.box (Yb i) (Ub i)) ∧
        (∀ v, Kron.IsTest .univ (Ub i v)) ∧ (∀ (B : Type) [Zero B] [One B] v, RadInv ((Ub i v).indicator fun _ => (1 : B))) ∧
        ∀ y ∈ Yb i, ∃ y' ∈ 𝔰.box (Yb i) (Ub i), idem (wild p K)ᶜ • y = idem (wild p K)ᶜ • y'

theorem has_congr {j N : ℕ} {U : Submodule k (SquareMatrix₁₃ N K)} {y y' : Mat K N N}
    (e : idem (wild p K)ᶜ • y = idem (wild p K)ᶜ • y') : Has p j U y ↔ Has p j U y' := by
  unfold Has Near
  rw [idem_smul_eq (Set.compl_subset_compl.2 (wild_sub_mul_right p j)) y y' e]

theorem kills_congr {j N : ℕ} (hj : j.Prime) (ne : ¬ p ∣ j) {U : Submodule k (SquareMatrix₁₃ N K)} {y y' : Mat K N N}
    (e : idem (wild p K)ᶜ • y = idem (wild p K)ᶜ • y') : Kills j U y ↔ Kills j U y' := by
  have hWJ : wild j K ⊆ (wild p K)ᶜ := fun w hw hp => Set.disjoint_left.1 (wild_disjoint hj ne) hp hw
  unfold Kills
  rw [smul_sub, smul_sub, idem_smul_eq hWJ y y' e]

variable [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] {𝔰 : Stage Q K F}

theorem liftable_of_cut (τ : 𝔰.Twist Λ A) {N : ℕ} [NeZero N] {c₀ : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} (hc : τ.IsPre c₀)
    (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p) (cut : ∀ a b : ℕ, CutProp 𝔰 a b) : Liftable p 𝔰.j c₀ := by
  intro a b _ _ h L _ e Y hfit notri
  subst h
  show ∀ᶠ n in big p, cycle (fun t => c₀ t Y) n e = 0
  obtain ⟨ι, _, Yb, Ub, hdis, hcov, hpc⟩ := cut a b Y hfit.test hfit.inv
  have hsub : ∀ i, 𝔰.box (Yb i) (Ub i) ⊆ Y := fun i => hcov ▸ Set.subset_iUnion (fun i => 𝔰.box (Yb i) (Ub i)) i
  have hzero : ∀ i, ∀ᶠ n in big p, cycle (fun t => c₀ t (𝔰.box (Yb i) (Ub i))) n e = 0 := by
    intro i
    obtain ⟨hYb, hB, hUb, hinv, htr⟩ := hpc i
    rcases box_dichotomy 𝔰 (hsub i) notri with h1 | ⟨v0, hv0⟩
    · refine Eventually.of_forall fun n => ?_
      simp only [cycle, cube, Kron.kuhn]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [hc.supp _ _ trivial hB ?_, smul_zero]
      refine Set.disjoint_left.2 fun y hy hys => h1 y hy (blockTriangular_of_support 𝔰.prime.ne_zero ?_ hys (hfit.test.sub (hsub i hy)))
      intro x hx
      simp only [List.mem_ofFn] at hx
      obtain ⟨_, rfl⟩ := hx
      exact ⟨_, rfl⟩
    · refine cycle_box_eq_zero τ hc root e hYb (fun U hU y hy => ?_) hUb (fun v => hinv A v) hv0
      obtain ⟨y', hy'B, hyy'⟩ := htr y hy
      have := hfit.good U hU y' (hsub i hy'B)
      rw [has_congr hyy', kills_congr 𝔰.prime 𝔰.coprime hyy']
      exact this
  have hsum : ∀ n, cycle (fun t => c₀ t Y) n e = ∑ i, cycle (fun t => c₀ t (𝔰.box (Yb i) (Ub i))) n e := by
    intro n
    have ht : ∀ t, c₀ t Y = ∑ i, c₀ t (𝔰.box (Yb i) (Ub i)) := by
      intro t
      have := (dist_biUnion (hc.dist t trivial) Finset.univ (fun i => (hpc i).2.1) hdis).1
      simpa [hcov] using this
    simp only [cycle, ht]
    exact Tm.cube_sum _ _ _
  filter_upwards [Filter.eventually_all.2 hzero] with n hn
  rw [hsum, Finset.sum_eq_zero fun i _ => hn i]

theorem cutProp (𝔰 : Stage Q K F) (a b : ℕ) : CutProp 𝔰 a b := by
  intro Y hY hinv
  let G : AddSubgroup (Matrix (Fin a) (Fin b) (Af K)) :=
    { carrier := divOn a b (wild p K) 1
      add_mem' := fun {μ μ'} h h' r c => by
        obtain ⟨x, hx, e⟩ := h r c
        obtain ⟨x', hx', e'⟩ := h' r c
        exact ⟨x + x', add_mem hx hx', by simp only [Matrix.add_apply, mul_add, e, e', Nat.cast_one, one_mul]⟩
      zero_mem' := fun r c => ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun {μ} h r c => by
        obtain ⟨x, hx, e⟩ := h r c
        exact ⟨-x, neg_mem hx, by simp only [Matrix.neg_apply, mul_neg, e, Nat.cast_one, one_mul]⟩ }
  have hG : ∀ μ ∈ G, ∀ r c, idem (wild p K) * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun μ hμ r c => by
    obtain ⟨x, hx, e⟩ := hμ r c
    rw [e, Nat.cast_one, one_mul]; exact hx
  have hmem : ∀ μ : Matrix (Fin a) (Fin b) (Af K), (∀ r c, idem (wild p K) * μ r c ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) → μ ∈ G :=
    fun μ h r c => ⟨_, h r c, by rw [Nat.cast_one, one_mul]⟩
  have hglue : ∀ μs : P → Matrix (Fin a) (Fin b) (Af K), (∀ v, μs v ∈ G) → ∑ v, idem {𝔰.X.pl v} • μs v ∈ G := by
    intro μs h
    refine hmem _ fun r c => ?_
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine sum_mem fun v _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_mem (idempotent_mem_integralAdeles _) (hG _ (h v) r c)
  have hlift : ∀ v (m' : Matrix (Fin a) (Fin b) (𝒦 v)), m' ∈ radInt (𝒦 v) a b → lift 𝔰.X v m' ∈ G := by
    intro v m' hm'
    refine hmem _ fun r c w => ?_
    rw [ArtinSoluble.Z.K.Ad.val_eq, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, lift, Matrix.of_apply, eval_single_place]
    by_cases hw : w = 𝔰.X.pl v
    · subst hw
      rw [Pi.single_eq_same, if_pos (by rw [wild_eq_range 𝔰.X]; exact ⟨v, rfl⟩), one_mul]
      exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (iso_symm_integral 𝔰.X v (hm' r c))
    · rw [Pi.single_eq_of_ne hw, mul_zero, map_zero]; exact zero_le
  have hYG : ∀ μ ∈ G, ∀ y ∈ Y, mv (wild p K) μ * y ∈ Y := fun μ hμ y hy => hinv μ hμ y hy
  obtain ⟨m, hm, hV, hYH, -⟩ := exists_m (wild_finite (Fact.out : p.Prime).ne_zero) hY.compact hY.isOpen
    (fun _ : Unit => Y) (fun _ => hY.isOpen) (fun y hy => Set.mem_iUnion.2 ⟨(), hy⟩)
  obtain ⟨S, hSY, hdis, hcov, hS⟩ := pieces 𝔰 G hG hglue hY hYG hm hV hYH
  refine ⟨S, inferInstance, fun y => pieceSlice m (wild p K) y.1, fun y => localImageAbovePrime 𝔰 (orb (wild p K) G m y.1), ?_, ?_, fun y => ?_⟩
  · intro y y' ne
    rw [(hS y.1 y.2).1, (hS y'.1 y'.2).1]
    exact hdis y.2 y'.2 (fun e => ne (Subtype.ext e))
  · simp only [fun y : S => (hS y.1 y.2).1]
    rw [← hcov]; ext z; simp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hS y.1 y.2
    exact ⟨h2, h1 ▸ h3, h4, fun B _ _ v => radInv_indicator_ubox_orb hG v (hlift v) y.1 B, fun z hz => by rw [h1]; exact h5 z hz⟩

end ArtinAllFieldsProofs.BoxDecompositionLift
