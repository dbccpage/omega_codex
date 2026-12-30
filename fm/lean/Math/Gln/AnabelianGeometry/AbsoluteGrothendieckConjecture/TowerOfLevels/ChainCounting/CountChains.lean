import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.CountPoints

namespace AbsoluteGrothendieck.W77.ChainCounting
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix
noncomputable section
open Classical Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem chainCount_closed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (V W : Subgroup G)
    (hV : IsClosed (V : Set G)) (hW : IsOpen (W : Set G)) (S : Set G) (hS : S ⊆ V)
    (h : ∀ v ∈ V, ∀ w ∈ W, (v * w ∈ S ↔ v ∈ S)) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro u hu
  by_cases huV : u ∈ V
  · refine ⟨u • (W : Set G), ?_, hW.smul u, ⟨1, W.one_mem, by simp⟩⟩
    rintro _ ⟨w, hw, rfl⟩ hS'
    exact hu ((h u huV w hw).mp (by simpa [smul_eq_mul] using hS'))
  · exact ⟨(V : Set G)ᶜ, fun x hx hxS => hx (hS hxS), hV.isOpen_compl, huV⟩

variable {X : Ctx p} {A : Arith X} (Φ : Fam A)

theorem nF_succ_apply_iota₂ (hNL : LevelMatricesCocycle p) (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y : Φ.J (m + 1) → Φ.C 0) (j : Φ.J m) :
    Φ.nF (m + 1) v y ((Φ.s m).ι j) = Φ.nF m v (fun j' => y ((Φ.s m).ι j')) j := by
  have he : SemidirectProduct.inl v ∈ Φ.E0 := ((hNL X A Φ.toSc m).2.2.2.2.1 v).mpr hv
  exact ((hNL X A Φ.toSc m).2.2.1 _ he).2.2.2 y j

theorem eventually_ne_nF_of_chains_inequivalent (hNL : LevelMatricesCocycle p) (a : Φ.J 0) (l : ℕ) (y y' : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y)
    (hy' : Φ.Chain a y') (h : ∀ v ∈ Φ.V l, (∀ m, y' m = Φ.nF m v (y m)) → False) :
    ∃ M, ∀ m, M ≤ m → ∀ v ∈ Φ.V l, y' m = Φ.nF m v (y m) → False := by
  let S : ℕ → Set X.F := fun m => {v | v ∈ Φ.V l ∧ y' m = Φ.nF m v (y m)}
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelSubgroup_le_zero₆ Φ hNL l hr
  have hdec : ∀ m, S (m + 1) ⊆ S m := by
    intro m v hv
    refine ⟨hv.1, funext fun j => ?_⟩
    rw [← (hy' m).2 j, hv.2, nF_succ_apply_iota₂ Φ hNL m v (hV0 v hv.1)]
    congr 1
    funext j'
    exact (hy m).2 j'
  have hdec' : ∀ M d, S (M + d) ⊆ S M := by
    intro M d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hdec (M + d)).trans ih
  have hVl : IsClosed (Φ.V l : Set X.F) :=
    Subgroup.isClosed_of_isOpen _ (hNL X A Φ.toSc l).2.2.2.2.2.2.2.1
  have hcl : ∀ k, IsClosed (S (l + k)) := by
    intro k
    refine chainCount_closed (Φ.V l) (Φ.V (l + k)) hVl (hNL X A Φ.toSc (l + k)).2.2.2.2.2.2.2.1 (S (l + k))
      (fun v hv => hv.1) ?_
    intro v hv w hw
    have hw0 : w ∈ Φ.V 0 := levelSubgroup_le_zero₆ Φ hNL (l + k) hw
    have hwl : w ∈ Φ.V l := levelSubgroup_add_le₄ Φ hNL k l hw
    simp only [S, Set.mem_ofPred_eq]
    rw [nF_mul₂ Φ hNL (l + k) v w (hV0 v hv) hw0, nF_eq_self_of_mem Φ hNL (l + k) w hw]
    exact ⟨fun h => ⟨hv, h.2⟩, fun h => ⟨mul_mem hv hwl, h.2⟩⟩
  by_contra hne
  have hne2 : ∀ M, ∃ m, M ≤ m ∧ ∃ v ∈ Φ.V l, y' m = Φ.nF m v (y m) := by
    intro M
    by_contra h2
    exact hne ⟨M, fun m hm v hv he => h2 ⟨m, hm, v, hv, he⟩⟩
  have hne' : ∀ m, (S m).Nonempty := by
    intro m
    obtain ⟨m', hm', v, hv, he⟩ := hne2 m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    exact ⟨v, hdec' m d ⟨hv, he⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => S (l + k))
    (fun k => hdec (l + k)) (fun k => hne' (l + k)) ((hcl 0).isCompact) hcl
  rw [Set.mem_iInter] at hv
  refine h v (hv 0).1 fun m => ?_
  have h1 := hv m
  rw [add_comm] at h1
  exact (hdec' m l h1).2

theorem card_inequivalent_chains_lt (hI : In p) (hNL : LevelMatricesCocycle p) (hPR : PairsPermuteClasses p) (hB0 : AncestorLimitsBaseLevel p) (a : Φ.J 0) (l n : ℕ)
    (f : Fin n → ∀ m, Φ.J m → Φ.C 0) (hf : ∀ i, Φ.Chain a (f i))
    (hd : ∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) : n < (Φ.M l).R := by
  have hM : ∀ i j, i ≠ j → ∃ M, ∀ m, M ≤ m → ∀ v ∈ Φ.V l, f j m = Φ.nF m v (f i m) → False :=
    fun i j hij => eventually_ne_nF_of_chains_inequivalent Φ hNL a l (f i) (f j) (hf i) (hf j) fun v hv hall => hij (hd i j v hv hall)
  let M : Fin n → Fin n → ℕ := fun i j => if h : i = j then 0 else (hM i j h).choose
  let m := l + ∑ i, ∑ j, M i j
  have hle : ∀ i j, M i j ≤ m := fun i j =>
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (M i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Nat.zero_le (∑ j, M i j)) (Finset.mem_univ i))).trans (Nat.le_add_left _ _)
  refine card_inequivalent_limit_points_lt Φ hI hNL hPR hB0 a l m (Nat.le_add_right _ _) n (fun i => f i m) (fun i => ((hf i) m).1) ?_
  intro i j v hv he
  by_contra hij
  have h1 := (hM i j hij).choose_spec m (by have := hle i j; simp only [M, dif_neg hij] at this; exact this) v hv he
  exact h1

end
end AbsoluteGrothendieck.W77.ChainCounting
