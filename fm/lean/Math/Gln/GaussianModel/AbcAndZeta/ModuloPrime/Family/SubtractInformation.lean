import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Order

open Function Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] {Γ Δ : Type} [Finite Γ] [Finite Δ] [Nonempty Δ] {θ : ℝ≥0}

noncomputable def subSmulOne (θ : ℝ≥0) :
    CenteredFamily X Δ → CenteredFamily X Δ := invFun (· ∔ θ • 1)

variable [AddCommGroup Γ] {x : CenteredFamily X Γ} {y : CenteredFamily X Δ} {f : Δ → Γ}

theorem LeAlong.of_add_smul_one {δ : ℝ} (h : LeAlong f (x ∔ θ • 1) (y ∔ θ • 1) δ) :
    LeAlong f x y δ := by
  rwa [leAlong_iff_dist, ← prod_add_prod, prod_smul_one, comap_add, comap_smul,
    comap_one _ (bijective_shear f),
    dist_add_smul_one, ← leAlong_iff_dist] at h

variable (h : LeAlong f (θ • 1) y)
include h

theorem LeAlong.comap_perm_prod_eq {M : Type} [Finite M] [AddCommGroup M] {ψ : Δ → Equiv.Perm M}
    (known : ψ.FactorsThrough f) :
    (CenteredFamily.prod (θ • 1) y).comap _ (.of_bijective (Equiv.prodCongrLeft ψ).bijective) =
      .prod (θ • 1) y := by
  have reindex : Bijective fun p : (Γ → M) × Γ => (fun c => p.1 (c + p.2), p.2) :=
    (Equiv.prodCongrLeft fun a => (Equiv.addRight a).symm.arrowCongr (.refl M)).bijective
  let entry (p : (Γ → M) × Γ) := p.1 (0 + p.2)
  have entry_balanced : IsBalanced entry :=
    ((isBalanced_eval 0).comp isBalanced_fst).comp (.of_bijective reindex)
  let w := (θ • 1 : CenteredFamily X ((Γ → M) × Γ)).prod y
  let moveIndex (p : ((Γ → M) × Γ) × Δ) := (p.1 + (0, f p.2), p.2)
  have index_balanced : IsBalanced moveIndex := isBalanced_shear (0, f ·)
  have absorbs : LeAlong (0, f ·) (θ • 1 : CenteredFamily X ((Γ → M) × Γ)) y := by
    simpa only [prod_smul_one] using! (zero (Γ := Γ → M) (x := θ • 1)).prod_left h
  have index : w.comap moveIndex index_balanced = w := leAlong_iff_comap_shear_prod_eq.1 absorbs
  let read := Prod.map entry id ∘ moveIndex
  have read_balanced : IsBalanced read := (entry_balanced.prodMap isBalanced_id).comp index_balanced
  have pushed := calc w.map read read_balanced
    _ = (w.comap moveIndex index_balanced).map read read_balanced := by rw [index]
    _ = w.map (Prod.map entry id) (entry_balanced.prodMap isBalanced_id) := map_comp_comap ..
    _ = .prod (θ • 1) y := by rw [map_prod (hf := entry_balanced), map_smul, one_map]
  obtain ⟨κ, rfl⟩ := (factorsThrough_iff ψ).1 known
  let moveTable : Equiv.Perm ((Γ → M) × Γ) := .prodCongrLeft fun a => .piCongrRight (κ <| · - a)
  have table_balanced : IsBalanced (Prod.map moveTable (id : Δ → Δ)) :=
    .prodMap (.of_bijective moveTable.bijective) isBalanced_id
  have table := calc w.comap (Prod.map moveTable id) table_balanced
    _ = (θ • (1 : CenteredFamily X _).comap _ (.of_bijective moveTable.bijective)).prod y := by
      simp [w, CenteredFamily.prod, comap_comap, comp_def]
    _ = w := by rw [comap_one _ moveTable.bijective]
  have covers : read ∘ Prod.map moveTable id = Equiv.prodCongrLeft (κ ∘ f) ∘ read := by
    funext ((R, a), D)
    trans (κ (f D) (R (a + f D)), D) <;> simp [read, entry, moveIndex, moveTable]
  rw [← pushed]
  calc _ = (w.comap _ table_balanced).map read read_balanced :=
      (map_comap_comm_of_bijective _ table_balanced (Equiv.bijective _) covers).symm
    _ = w.map read read_balanced := by rw [table]

theorem LeAlong.of_factorsThrough {Γ' M : Type} [Finite Γ'] [AddCommGroup Γ'] [Finite M]
    [AddCommGroup M] {f' : Δ → Γ'} {ψ : Δ → M} (h' : LeAlong f' (θ • 1) y)
    (known : ψ.FactorsThrough fun d => (f d, f' d)) : LeAlong ψ (θ • 1) y :=
  have both : LeAlong (fun d => (f d, f' d)) (θ • 1) y := by
    simpa only [prod_smul_one] using! h.prod_left h'
  leAlong_iff_comap_shear_prod_eq.2
    (both.comap_perm_prod_eq fun _ _ eq => congrArg Equiv.addRight (known eq))

theorem LeAlong.subSmulOne_add (hf : Injective f) : y.subSmulOne θ ∔ θ • 1 = y := by
  obtain ⟨I, -, D, hD, word_eq⟩ := exists_uniform_ker_eq_ker_pattern Δ ∅
  let u := y D ∔ θ • oppositeInfo I
  have on_D := y.dependsOnVar hD
  have restored : u ∔ θ • info X D = y D := by
    rw [info_congr word_eq.ge word_eq.le]
    exact ((splits_oppositeInfo (on_D.mono word_eq.ge)).symm.smul_pair θ).coneAdd_coneAdd_eq_self
      ((isOpposite_oppositeInfo I).symm.smul θ)
  suffices DependsOnVar u D by
    obtain ⟨c, eq : c D = u⟩ := exists_apply_eq_of_dependsOnVar hD this
    have sum : c ∔ θ • 1 = y := eq_of_apply_eq D (by simpa [eq, hD] using restored)
    exact invFun_eq (f := (· ∔ θ • 1)) ⟨c, sum⟩
  intro g (fixes : g • D = D)
  obtain ⟨J, disjoint, hg⟩ : ∃ J, Disjoint J I ∧ g ∈ localPermsOn (J ∪ I) :=
    g.exists_mem_localPermsOn.elim fun T hg =>
      ⟨T \ I, Finset.sdiff_disjoint, localPermsOn_mono (by simp) hg⟩
  let A := pattern J
  have hA : Uniform (pair A D) := uniform_pair_iff.2
    ⟨uniform_pattern J, hD, (independent_pattern disjoint).mono .rfl word_eq.ge⟩
  have whole : Setoid.ker (pair A D) = Setoid.ker (pattern (J ∪ I)) := by
    simp [A, ker_pair, word_eq, ker_pattern, sitePartition_union]
  obtain ⟨σ, moved⟩ : ∃ σ : Δ → Equiv.Perm (Pattern J),
      g • pair A D = Equiv.prodCongrLeft σ ∘ pair A D := by
    obtain ⟨ψ, moves⟩ : ∃ ψ, g • A = ψ ∘ pair A D := (factorsThrough_iff _).1 fun _ _ eq =>
      dependsOn_smul hg ((dependsOn_pattern J).mono (by simp)) (sitePartition_iff.1 (whole.le eq))
    have moved : g • pair A D = (fun q => (ψ q, q.2)) ∘ pair A D := congrArg₂ pair moves fixes
    have injective : Injective fun q => (ψ q, q.2) := Finite.injective_iff_surjective.2
      (.of_comp (by simpa only [moved] using (hA.smul g).surjective))
    exact ⟨fun d => .ofBijective (ψ ⟨·, d⟩) <| Finite.injective_iff_bijective.1
      fun _ _ eq => by simpa using injective (Prod.ext eq rfl), moved⟩
  let z := CenteredFamily.prod (θ • 1) y (pair A D)
  have fixed : g • z = z := by
    rw [smul_apply_eq_apply_smul _ g hA, moved,
      ← comap_apply _ _ (.of_bijective (Equiv.bijective _)) hA,
      h.comap_perm_prod_eq (hf.factorsThrough σ)]
  have splits {v : X} [IsCentered v] (hv : DependsOnVar v (pair A D)) :=
    (splits_oppositeInfo (hv.mono whole.ge)).symm.smul_pair θ
  have on_A : DependsOnVar (θ • info X A) A := (dependsOnVar_info hA.fst.isLocal).nnreal_smul θ
  have split := calc u
    _ = y D ∔ (θ • info X A ∔ θ • oppositeInfo (J ∪ I)) := by
        simpa only [smul_coneAdd] using! congrArg (y D ∔ θ • ·)
          (EntropyCone.oppositeInfo_eq disjoint)
    _ = y D ∔ θ • info X A ∔ θ • oppositeInfo (J ∪ I) :=
        ((splits (on_D.pair_right A)).coneAdd_assoc ((isOpposite_oppositeInfo _).symm.smul θ)
          (splits (on_A.pair_left D))).symm
    _ = z ∔ θ • oppositeInfo (J ∪ I) := by simp [z, prod_pair hA, hA.fst, coneAdd_comm (y D)]
  rw [split, group_smul_coneAdd, fixed, smul_comm, EntropyCone.smul_point,
    PartitionProfile.smul_block hg]

end ModP.CenteredFamily
