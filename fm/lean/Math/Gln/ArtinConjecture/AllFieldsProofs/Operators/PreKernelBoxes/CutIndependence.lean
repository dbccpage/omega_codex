import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.BoxValue
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.BoxDecomposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFieldsProofs.TestSetAtoms
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A) (N : ℕ) [NeZero N]

structure IsCut (W : Set (Mat K N N)) {ι : Type} (Yb : ι → Set (Mat K N N)) (Ub : ι → ∀ v, Set (GL (Fin N) (𝒦 v))) : Prop where
  disj : Pairwise fun i i' => Disjoint (𝔰.box (Yb i) (Ub i)) (𝔰.box (Yb i') (Ub i'))
  cover : (⋃ i, 𝔰.box (Yb i) (Ub i)) = W
  testY : ∀ i, ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (Yb i)
  testU : ∀ i v, ArtinAllFields.Kron.IsTest .univ (Ub i v)

variable {N} in
theorem sum_cut_eq (t : List (MatrixSiteVertex k K N)) {W : Set (Mat K N N)} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {Yb : ι → Set (Mat K N N)} {Ub : ι → ∀ v, Set (GL (Fin N) (𝒦 v))}
    {Yb' : ι' → Set (Mat K N N)} {Ub' : ι' → ∀ v, Set (GL (Fin N) (𝒦 v))}
    (h : IsCut (𝔰 := 𝔰) N W Yb Ub) (h' : IsCut (𝔰 := 𝔰) N W Yb' Ub') :
    ∑ i, bv τ N t (Yb i) (Ub i) = ∑ i', bv τ N t (Yb' i') (Ub' i') := by
  have tY : ∀ i i', ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (Yb i ∩ Yb' i') := fun i i' =>
    ⟨(h.testY i).compact.inter_right (h'.testY i').compact.isClosed, (h.testY i).isOpen.inter (h'.testY i').isOpen,
      Set.inter_subset_left.trans (h.testY i).sub⟩
  have tU : ∀ i i' v, ArtinAllFields.Kron.IsTest .univ (Ub i v ∩ Ub' i' v) := fun i i' v => isTest_inter_univ (h.testU i v) (h'.testU i' v)
  have split : ∀ i, bv τ N t (Yb i) (Ub i) = ∑ i', bv τ N t (Yb i ∩ Yb' i') (fun v => Ub i v ∩ Ub' i' v) := by
    intro i
    refine boxValue_eq_sum_of_disjoint_boxes τ N t (fun i' => Yb i ∩ Yb' i') (fun i' v => Ub i v ∩ Ub' i' v) (h.testY i) (h.testU i) (tY i)
      (fun i' v => tU i i' v) (fun a b hab => ?_) ?_
    · simp only [← box_inter]
      exact (h'.disj hab).mono Set.inter_subset_right Set.inter_subset_right
    · simp only [← box_inter]
      rw [← Set.inter_iUnion, h'.cover, ← h.cover]
      exact Set.inter_eq_left.2 (Set.subset_iUnion (fun i => 𝔰.box (Yb i) (Ub i)) i)
  have split' : ∀ i', bv τ N t (Yb' i') (Ub' i') = ∑ i, bv τ N t (Yb i ∩ Yb' i') (fun v => Ub i v ∩ Ub' i' v) := by
    intro i'
    refine boxValue_eq_sum_of_disjoint_boxes τ N t (fun i => Yb i ∩ Yb' i') (fun i v => Ub i v ∩ Ub' i' v) (h'.testY i') (h'.testU i') (fun i => tY i i')
      (fun i v => tU i i' v) (fun a b hab => ?_) ?_
    · simp only [← box_inter]
      exact (h.disj hab).mono Set.inter_subset_left Set.inter_subset_left
    · simp only [← box_inter]
      rw [← Set.iUnion_inter, h.cover, ← h'.cover]
      exact Set.inter_eq_right.2 (Set.subset_iUnion (fun i => 𝔰.box (Yb' i) (Ub' i)) i')
  rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => (split' i').symm

variable {N} in
theorem IsCut.reindex {W : Set (Mat K N N)} {ι ι' : Type} (e : ι' ≃ ι) {Yb : ι → Set (Mat K N N)}
    {Ub : ι → ∀ v, Set (GL (Fin N) (𝒦 v))} (h : IsCut (𝔰 := 𝔰) N W Yb Ub) : IsCut (𝔰 := 𝔰) N W (Yb ∘ e) (Ub ∘ e) where
  disj a b hab := h.disj (e.injective.ne hab)
  cover := by rw [← h.cover]; exact e.surjective.iUnion_comp (fun i => 𝔰.box (Yb i) (Ub i))
  testY i := h.testY (e i)
  testU i := h.testU (e i)

def ker (t : List (MatrixSiteVertex k K N)) (W : Set (Mat K N N)) : A :=
  if ∃ (n : ℕ) (Yb : Fin n → Set (Mat K N N)) (Ub : Fin n → ∀ v, Set (GL (Fin N) (𝒦 v))), IsCut (𝔰 := 𝔰) N W Yb Ub then
    Classical.epsilon fun x : A => ∃ (n : ℕ) (Yb : Fin n → Set (Mat K N N)) (Ub : Fin n → ∀ v, Set (GL (Fin N) (𝒦 v))),
      IsCut (𝔰 := 𝔰) N W Yb Ub ∧ x = ∑ i, bv τ N t (Yb i) (Ub i)
  else 0

theorem exists_cut {W : Set (Mat K N N)} (hW : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) W) :
    ∃ (n : ℕ) (Yb : Fin n → Set (Mat K N N)) (Ub : Fin n → ∀ v, Set (GL (Fin N) (𝒦 v))), IsCut (𝔰 := 𝔰) N W Yb Ub := by
  obtain ⟨ι, hι, Yb, Ub, hd, hU', hi⟩ := ArtinAllFieldsProofs.BoxDecompositionLift.cut_plain 𝔰 hW (fun _ : Unit => Set.univ)
    (fun _ => isOpen_univ) (fun y _ => Set.mem_iUnion.2 ⟨(), trivial⟩)
  have h : IsCut (𝔰 := 𝔰) N W Yb Ub := ⟨hd, hU', fun i => (hi i).1, fun i => (hi i).2.2.1⟩
  exact ⟨_, _, _, h.reindex (Fintype.equivFin ι).symm⟩

theorem ker_eq (t : List (MatrixSiteVertex k K N)) {W : Set (Mat K N N)} {ι : Type} [Fintype ι]
    {Yb : ι → Set (Mat K N N)} {Ub : ι → ∀ v, Set (GL (Fin N) (𝒦 v))} (h : IsCut (𝔰 := 𝔰) N W Yb Ub) :
    ker τ N t W = ∑ i, bv τ N t (Yb i) (Ub i) := by
  have hc : ∃ (n : ℕ) (Yb : Fin n → Set (Mat K N N)) (Ub : Fin n → ∀ v, Set (GL (Fin N) (𝒦 v))), IsCut (𝔰 := 𝔰) N W Yb Ub :=
    ⟨_, _, _, h.reindex (Fintype.equivFin ι).symm⟩
  obtain ⟨n, Yb₀, Ub₀, h₀⟩ := hc
  have hex : ∃ x : A, ∃ (n : ℕ) (Yb : Fin n → Set (Mat K N N)) (Ub : Fin n → ∀ v, Set (GL (Fin N) (𝒦 v))),
      IsCut (𝔰 := 𝔰) N W Yb Ub ∧ x = ∑ i, bv τ N t (Yb i) (Ub i) := ⟨_, n, Yb₀, Ub₀, h₀, rfl⟩
  obtain ⟨m, Yb₁, Ub₁, h₁, e⟩ := Classical.epsilon_spec hex
  rw [ker, if_pos ⟨n, Yb₀, Ub₀, h₀⟩, e]
  exact sum_cut_eq τ t h₁ h

variable {N} in
theorem IsCut.sub {W : Set (Mat K N N)} {ι : Type} {Yb : ι → Set (Mat K N N)} {Ub : ι → ∀ v, Set (GL (Fin N) (𝒦 v))}
    (h : IsCut (𝔰 := 𝔰) N W Yb Ub) (i : ι) : 𝔰.box (Yb i) (Ub i) ⊆ W :=
  (Set.subset_iUnion (fun i => 𝔰.box (Yb i) (Ub i)) i).trans h.cover.le

theorem ker_dist (t : List (MatrixSiteVertex k K N)) : ArtinAllFields.Kron.IsDist (dom p 𝔰.j K N) (ker τ N t) := by
  intro W W' hW hW' d
  obtain ⟨n, Yb, Ub, h⟩ := exists_cut (𝔰 := 𝔰) N hW
  obtain ⟨n', Yb', Ub', h'⟩ := exists_cut (𝔰 := 𝔰) N hW'
  have hu : IsCut (𝔰 := 𝔰) N (W ∪ W') (Sum.elim Yb Yb') (Sum.elim Ub Ub') :=
    { disj := by
        rintro (a | a) (b | b) hab
        · exact h.disj fun e => hab (congrArg Sum.inl e)
        · exact d.mono (h.sub a) (h'.sub b)
        · exact d.symm.mono (h'.sub a) (h.sub b)
        · exact h'.disj fun e => hab (congrArg Sum.inr e)
      cover := by
        rw [Set.iUnion_sum]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [h.cover, h'.cover]
      testY := by
        rintro (a | a)
        exacts [h.testY a, h'.testY a]
      testU := by
        rintro (a | a)
        exacts [h.testU a, h'.testU a] }
  have hWW : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (W ∪ W') :=
    ⟨hW.compact.union hW'.compact, hW.isOpen.union hW'.isOpen, Set.union_subset hW.sub hW'.sub⟩
  rw [ker_eq τ N t hu, ker_eq τ N t h, ker_eq τ N t h', Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

theorem boxValue_eq_zero_of_J_eq_zero (t : List (MatrixSiteVertex k K N)) {Y : Set (Mat K N N)} (hJ : 𝔰.J N t Y = 0) {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) : bv τ N t Y U = 0 := by
  refine boxValue_eq_of_formalSum τ N hU ?_
  convert (formalSum_zero (Λ := Λ) (M := A) (ι := Pole p (Idx F N))) using 1
  ext α
  simp [fam, hJ]

theorem ker_deg (t : List (MatrixSiteVertex k K N)) (ht : t.length ≠ dimX K N + 1) : ker τ N t = 0 := by
  funext W
  by_cases hc : ∃ (n : ℕ) (Yb : Fin n → Set (Mat K N N)) (Ub : Fin n → ∀ v, Set (GL (Fin N) (𝒦 v))), IsCut (𝔰 := 𝔰) N W Yb Ub
  · obtain ⟨n, Yb, Ub, h⟩ := hc
    rw [ker_eq τ N t h]
    refine Finset.sum_eq_zero fun i _ => boxValue_eq_zero_of_J_eq_zero τ N t ?_ (h.testU i)
    rw [(𝔰.isJ N).deg t ht]; rfl
  · simp [ker, hc]

theorem coboundary_boxValue_eq_zero (t : List (MatrixSiteVertex k K N)) {Y : Set (Mat K N N)} (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y)
    {U : ∀ v, Set (GL (Fin N) (𝒦 v))} (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) :
    ArtinSoluble.Z.K.cob (fun s => bv τ N s Y U) t = 0 := by
  have h := formalSum_coboundary t (x := fun s => fam τ N s Y U) (y := fun s => bv τ N s Y U) (fun s => formalSum_fam_boxValue τ N s Y hU)
  have e : (fun α => ArtinSoluble.Z.K.cob (fun s => fam τ N s Y U α) t) = fun _ => (0 : A) := by
    funext α
    have hJ : ArtinSoluble.Z.K.cob (fun s => 𝔰.J N s Y) t = 0 := (𝔰.isJ N).closed t Y hY
    let φ : Dual F N →+ A :=
      { toFun := fun D => algebraMap _ Λ (D α) •
          ∏ v, (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((U v).indicator fun _ => (1 : A)) (poleAt v α)
        map_zero' := by simp
        map_add' := fun D D' => by simp [add_smul] }
    have e1 : (fun s => fam τ N s Y U α) = fun s => φ (𝔰.J N s Y) := rfl
    rw [e1, ← ArtinSoluble.Z.K.map_cob φ, hJ, map_zero]
  rw [e] at h
  exact formalSum_unique h formalSum_zero

theorem ker_closed (t : List (MatrixSiteVertex k K N)) {W : Set (Mat K N N)} (hW : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) W) :
    ArtinSoluble.Z.K.cob (fun s => ker τ N s W) t = 0 := by
  obtain ⟨n, Yb, Ub, h⟩ := exists_cut (𝔰 := 𝔰) N hW
  have e : (fun s => ker τ N s W) = fun s => ∑ i, bv τ N s (Yb i) (Ub i) := funext fun s => ker_eq τ N s h
  rw [e, ArtinSoluble.Z.K.cob_sum Finset.univ (fun i s => bv τ N s (Yb i) (Ub i))]
  exact Finset.sum_eq_zero fun i _ => coboundary_boxValue_eq_zero τ N t (h.testY i) (h.testU i)

variable {N} in
theorem mem_supp_congr (s : List (MatrixSiteVertex k K N)) {y y' : Mat K N N} (h : idem (wild p K)ᶜ • y = idem (wild p K)ᶜ • y') :
    y ∈ supp p 𝔰.j ∅ s ↔ y' ∈ supp p 𝔰.j ∅ s := by
  have h1 : idem (wild (p * 𝔰.j) K)ᶜ • y = idem (wild (p * 𝔰.j) K)ᶜ • y' :=
    ArtinAllFieldsProofs.BoxDecompositionLift.idem_smul_eq (Set.compl_subset_compl.2 (ArtinAllFieldsProofs.BoxDecompositionLift.wild_sub_mul_right (K := K) p 𝔰.j)) y y' h
  have h2 : idem (wild 𝔰.j K) • y = idem (wild 𝔰.j K) • y' :=
    ArtinAllFieldsProofs.BoxDecompositionLift.idem_smul_eq (ArtinAllFieldsProofs.BoxDecompositionLift.wild_disjoint (K := K) 𝔰.prime 𝔰.coprime).subset_compl_left y y' h
  simp only [supp, Has, Kills, Near, Set.mem_setOf_eq, smul_sub, h1, h2, idem_empty, zero_smul]

theorem ker_supp (s : List (MatrixSiteVertex k K N)) {W : Set (Mat K N N)} (hW : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) W)
    (d : Disjoint W (supp p 𝔰.j ∅ s)) : ker τ N s W = 0 := by
  obtain ⟨n, Yb, Ub, h⟩ := exists_cut (𝔰 := 𝔰) N hW
  rw [ker_eq τ N s h]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hne : ∃ w, Ub i w = ∅
  · obtain ⟨w, hw⟩ := hne
    exact boxValue_eq_zero_of_factor_empty τ N s _ w hw (h.testU i)
  simp only [not_exists, ← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hne
  refine boxValue_eq_zero_of_J_eq_zero τ N s ((𝔰.isJ N).supp s (Yb i) (h.testY i) fun y hy h0 => ?_) (h.testU i)
  choose g hg using hne
  obtain ⟨y', hyW, hyv⟩ := ArtinAllFieldsProofs.BoxDecompositionLift.exists_realize 𝔰.X y (fun v => (g v).val)
  have hproj : idem (wild p K)ᶜ • (y' - 1) + 1 = y := by
    rw [smul_sub, hyW, ← smul_sub]; exact proj_eq_self N h0
  have hyB : y' ∈ 𝔰.box (Yb i) (Ub i) := ⟨by rw [hproj]; exact hy.1, fun v => ⟨g v, hg v, hyv v⟩⟩
  have hyS : y' ∈ supp p 𝔰.j ∅ s := (mem_supp_congr s hyW.symm).1 hy.2
  exact Set.disjoint_left.1 d (h.sub i hyB) hyS

theorem ker_box (t : List (MatrixSiteVertex k K N)) {Y : Set (Mat K N N)} (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y)
    {U : ∀ v, Set (GL (Fin N) (𝒦 v))} (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) :
    ker τ N t (𝔰.box Y U) = bv τ N t Y U := by
  have h : IsCut (𝔰 := 𝔰) N (𝔰.box Y U) (fun _ : Unit => Y) (fun _ => U) :=
    ⟨fun a b hab => absurd (Subsingleton.elim a b) hab, Set.iUnion_const _, fun _ => hY, fun _ => hU⟩
  rw [ker_eq τ N t h]
  simp

end ArtinAllFieldsProofs.TestSetAtoms
