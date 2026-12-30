import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
noncomputable section
open scoped Classical
open Matrix Module Finset Topology
namespace ArtinAllFields.Cx.EndAndLeviPositions
open Ch
variable {N : ℕ} {K k : Type} [Field K] [Field k] [Algebra K k] {I T : Finset ℕ} {i : ℕ}

def lo (I : Finset ℕ) (i : ℕ) : ℕ := #(I ∩ range i)
theorem lo_succ (I i) : lo I (i + 1) = lo I i + if i ∈ I then 1 else 0 := by
  by_cases h : i ∈ I <;> simp [lo, range_add_one, h]
theorem lo_of_subset (h : I ⊆ range N) (l : N ≤ i) : lo I i = #I := by rw [lo, inter_eq_left.2 (h.trans (range_mono l))]
theorem lo_congr (h : I ∩ range N = T ∩ range N) (l : i ≤ N) : lo I i = lo T i := by
  rw [lo, lo, ← inter_eq_right.2 (range_mono l), ← inter_assoc, h, inter_assoc]
theorem lo_ext (h : ∀ i, lo I i = lo T i) : I = T := by
  ext i
  have := h (i + 1)
  rw [lo_succ, lo_succ, h] at this
  split_ifs at this <;> simp_all
theorem lo_compl (h : I ⊆ range N) (i) : lo (range N \ I) i + lo I i = lo (range N) i := by
  rw [lo, lo, ← card_union_of_disjoint (sdiff_disjoint.mono inter_subset_left inter_subset_left), ← union_inter_distrib_right,
    sdiff_union_of_subset h, lo]

variable (k N) in
def stp (i : ℕ) : CoordSubspace k N := .pi {j | i ≤ j.1} fun _ => ⊥
theorem mem_stp_iff_apply_eq_zero {x : Fin N → k} : x ∈ stp N k i ↔ ∀ j : Fin N, i ≤ j.1 → x j = 0 := .rfl

def Jump (U : CoordSubspace k N) (i : Fin N) : Prop := ∃ x ∈ U, x i ≠ 0 ∧ ∀ j > i, x j = 0
def jumps (U : CoordSubspace k N) : Finset ℕ := .map Fin.valEmbedding {i | Jump U i}
variable (U : CoordSubspace k N)
theorem mem_jumps : i ∈ jumps U ↔ ∃ h, Jump U ⟨i, h⟩ := by simp [jumps, Fin.exists_iff]
theorem jumps_subset : jumps U ⊆ range N := fun _ h => mem_range.2 ((mem_jumps U).1 h).1

theorem lo_jumps (i) : lo (jumps U) i = finrank k ↥(U ⊓ stp N k i) := by
  induction i with
  | zero => rw [show stp N k 0 = ⊥ from eq_bot_iff.2 fun x h => funext fun j => h j j.1.zero_le, inf_bot_eq]; simp [lo]
  | succ i ih =>
    have le : U ⊓ stp N k i ≤ U ⊓ stp N k (i + 1) := inf_le_inf_left _ fun x h j l => h j (Nat.le_of_succ_le l)
    rw [lo_succ, ih]
    split_ifs with h
    · obtain ⟨h, x, m, a, c⟩ := (mem_jumps U).1 h
      have : U ⊓ stp N k (i + 1) = U ⊓ stp N k i ⊔ k ∙ x := by
        refine le_antisymm (fun y hy => ?_) (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨m, c⟩))
        refine Submodule.mem_sup.2 ⟨y - (y ⟨i, h⟩ / x ⟨i, h⟩) • x, ⟨U.sub_mem hy.1 (U.smul_mem _ m), mem_stp_iff_apply_eq_zero.2 fun j l => ?_⟩, _,
          Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), sub_add_cancel _ _⟩
        rcases l.eq_or_lt with rfl | l
        · simp [div_mul_cancel₀ _ a]
        · simp [c j l, mem_stp_iff_apply_eq_zero.1 hy.2 j l]
      rw [this, Submodule.finrank_sup_span_singleton fun q : x ∈ U ⊓ stp N k i => a (mem_stp_iff_apply_eq_zero.1 q.2 _ le_rfl)]
    · rw [le.antisymm fun x m => ⟨m.1, mem_stp_iff_apply_eq_zero.2 fun j l => ?_⟩, add_zero]
      rcases l.eq_or_lt with rfl | l
      · exact by_contra fun a => h ((mem_jumps U).2 ⟨j.2, x, m.1, a, m.2⟩)
      · exact m.2 j l

theorem card_jumps : #(jumps U) = finrank k U := by
  rw [← lo_of_subset (jumps_subset U) le_rfl, lo_jumps, inf_eq_left.2 fun x _ => mem_stp_iff_apply_eq_zero.2 fun j l => by omega]

theorem finrank_pre (g : GL (Fin N) k) : finrank k (U.comap g.val.mulVecLin) = finrank k U :=
  ((GeneralLinearGroup.toLin g).toLinearEquiv.ofSubmodule' U).finrank_eq

theorem eventually_le [TopologicalSpace k] [IsTopologicalRing k] [T1Space k] (V : CoordSubspace k N) (A : Matrix (Fin N) (Fin N) k) :
    ∀ᶠ A' : Matrix (Fin N) (Fin N) k in 𝓝 A, finrank k ↥(U.comap A'.mulVecLin ⊓ V) ≤ finrank k ↥(U.comap A.mulVecLin ⊓ V) := by
  let φ := (U.mkQ ∘ₗ A.mulVecLin).prod V.mkQ
  obtain ⟨ψ, e⟩ : ∃ ψ : _ →ₗ[k] Fin N → k, ∀ x, φ (ψ (φ x)) = φ x := by
    obtain ⟨f, e⟩ := φ.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    obtain ⟨g, e'⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
    exact ⟨g ∘ₗ f, fun x => congrArg Subtype.val ((LinearMap.congr_fun e' _).trans (LinearMap.congr_fun e ⟨φ x, x, rfl⟩))⟩
  let B := LinearMap.toMatrix' (ψ ∘ₗ U.mkQ.prod 0)
  have c : Continuous fun A' : Matrix (Fin N) (Fin N) k => (1 - B * (A - A')).det := by fun_prop
  filter_upwards [c.continuousAt.eventually_ne (y := 0) (by simp)] with A' h
  have m : ∀ x ∈ U.comap A'.mulVecLin ⊓ V, (1 - B * (A - A')).mulVecLin x ∈ U.comap A.mulVecLin ⊓ V := fun x m => by
    have a : (1 - B * (A - A')).mulVecLin x = x - ψ (φ x) := by
      rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
      congr 2
      simpa [φ, sub_mulVec, @eq_comm (_ ⧸ V) 0] using m
    have : φ (x - ψ (φ x)) = 0 := by rw [map_sub, e, sub_self]
    rw [a]
    generalize x - ψ (φ x) = y at this
    simpa [φ] using this
  exact (LinearMap.restrict _ m).finrank_le_finrank_of_injective fun x y q =>
    Subtype.ext (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 h.isUnit) (congrArg Subtype.val q))

def ann : CoordSubspace k N := U.dualAnnihilator.comap (dotProductEquiv k (Fin N)).toLinearMap
variable {U} in
theorem mem_ann {ξ} : ξ ∈ ann U ↔ ∀ x ∈ U, ξ ⬝ᵥ x = 0 := by simp [ann]
theorem finrank_ann : finrank k U + finrank k (ann U) = N := by
  rw [ann, (LinearEquiv.ofSubmodule' _ _).finrank_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq]; simp

variable (k) in
def bc (F : CoordSubspace K N) : CoordSubspace k N := .span _ ((algebraMap K k ∘ ·) '' F)
variable {F : CoordSubspace K N} {x : Fin N → k}

theorem dual_alg (φ : k →ₗ[K] K) (a : K) (c : k) : φ (algebraMap K k a * c) = a * φ c := by rw [← Algebra.smul_def, map_smul]; rfl

theorem mem_baseChange_iff₂ : x ∈ bc k F ↔ ∀ φ : k →ₗ[K] K, φ ∘ x ∈ F := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with intro φ
    | mem _ h => obtain ⟨y, m, rfl⟩ := h; convert F.smul_mem (φ 1) m; ext i; simpa [mul_comm] using dual_alg φ (y i) 1
    | zero => simp
    | add _ _ _ _ a c => convert F.add_mem (a φ) (c φ); ext; simp
    | smul r _ _ a => exact a (φ ∘ₗ .mulLeft K r)
  let B := Basis.ofVectorSpace K k
  have : x = ∑ j ∈ univ.biUnion fun i => (B.repr (x i)).support, B j • algebraMap K k ∘ B.coord j ∘ x := by
    ext i
    conv_lhs => rw [← B.linearCombination_repr (x i), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (subset_biUnion_of_mem (fun i => (B.repr (x i)).support) (mem_univ i)) _ (by simp)]
    simp [Algebra.smul_def, mul_comm]
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

variable (k F)
theorem finrank_baseChange₂ : finrank k (bc k F) = finrank K F := by
  let B := finBasis K F
  have li := (linearIndependent_algebraMap_comp_iff (S := k)).2 (B.linearIndependent.map' F.subtype F.ker_subtype)
  rw [show bc k F = .span k (Set.range fun i => algebraMap K k ∘ (F.subtype ∘ B) i) from ?_, finrank_span_eq_card li, Fintype.card_fin]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨_, (B i).2, rfl⟩))
  rintro _ ⟨y, m, rfl⟩
  obtain ⟨c, e⟩ : ∃ c : _ → K, (∑ i, c i • B i).1 = y := ⟨_, congrArg Subtype.val (B.sum_repr ⟨y, m⟩)⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨algebraMap K k ∘ c, by ext; simp [← e, Algebra.smul_def]⟩

theorem bc_ann_comm : bc k (ann F) = ann (bc k F) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨ξ, m, rfl⟩
    refine mem_ann.2 (Submodule.span_le (p := LinearMap.ker (dotProductEquiv k _ _)) |>.2 ?_)
    rintro _ ⟨x, h, rfl⟩
    simp [← RingHom.map_dotProduct, mem_ann.1 m x h]
  · have := finrank_ann F; have := finrank_ann (bc k F); have := finrank_baseChange₂ k F; have := finrank_baseChange₂ k (ann F); omega

theorem mulVec_mem_baseChange_move (γ : GeneralLinearOver K N) : γ.val.map (algebraMap K k) *ᵥ x ∈ bc k (CoordSubspace.move γ F) ↔ x ∈ bc k F := by
  simp only [mem_baseChange_iff₂]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ (γ.val.map (algebraMap K k) *ᵥ x) = γ.val *ᵥ φ ∘ x by ext; simp [mulVec, dotProduct, dual_alg]]
  simp [(mulVec_injective_of_isUnit γ.isUnit).eq_iff]

end ArtinAllFields.Cx.EndAndLeviPositions
