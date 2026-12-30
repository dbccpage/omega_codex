import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedEnlargement.Basis
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedExtensionBasis
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def Rou : Set (PadicAlgCl p) := {ζ | ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1}

def ur (M : PField p) : PField p := IntermediateField.adjoin ℚ_[p] ((M : Set (PadicAlgCl p)) ∪ Rou p)

theorem mem_adj_of_mem (K : PField p) (ω : PadicAlgCl p) {c : PadicAlgCl p} (h : c ∈ K) : c ∈ K⟮ω⟯ :=
  IntermediateField.algebraMap_mem (K⟮ω⟯) (⟨c, h⟩ : K)

theorem exists_prim {N : ℕ} (hN : 0 < N) : ∃ ω : PadicAlgCl p, IsPrimitiveRoot ω N := by
  haveI : NeZero (N : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N

theorem adj_stable (K : PField p) {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) {ω : PadicAlgCl p}
    (hω : IsPrimitiveRoot ω N) {s : PadicAbsoluteGaloisGroup₂ p} (hs : s ∈ K.fixingSubgroup) {z : PadicAlgCl p} (hz : z ∈ K⟮ω⟯) :
    s z ∈ K⟮ω⟯ ∧ (s ω = ω → s z = z) := by
  obtain ⟨n, c, cK, hzc, -⟩ := repr_adj K hN hp hω.pow_eq_one hz
  have hsc : ∀ i, s (c i) = c i := fun i => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs _ (cK i)
  have hsz : s z = ∑ i, c i * s ω ^ (i : ℕ) := by
    rw [hzc, map_sum]
    simp only [map_mul, map_pow, hsc]
  refine ⟨?_, fun h => by rw [hsz, h, ← hzc]⟩
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one (ξ := s ω) (by rw [← map_pow, hω.pow_eq_one, map_one])
  rw [hsz, ← hj]
  exact sum_mem fun i _ => mul_mem (mem_adj_of_mem K ω (cK i))
    (pow_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _) _)

theorem exists_tower_primitiveRoot_mem_adjoin {𝒦 M : PField p}
    (towers : ∀ y ∈ M, ∃ 𝒦' : PField p, IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ 𝒦' ≤ M ∧ y ∈ 𝒦')
    {y : PadicAlgCl p} (hy : y ∈ ur M) :
    ∃ 𝒦₁ : PField p, IsGaloisTower₂ 𝒦 𝒦₁ ∧ Plain 𝒦₁ ∧ 𝒦₁ ≤ M ∧
      ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ ∃ ω : PadicAlgCl p, IsPrimitiveRoot ω N ∧ y ∈ 𝒦₁⟮ω⟯ := by
  classical
  obtain ⟨T, hT, hyT⟩ := IntermediateField.exists_finset_of_mem_adjoin hy
  set TM := T.filter (· ∈ M) with hTM
  set TR := T.filter (· ∉ M) with hTR
  have TRR : ∀ t ∈ TR, ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ t ^ m = 1 := fun t ht => by
    rw [hTR, Finset.mem_filter] at ht
    exact (hT ht.1).resolve_left ht.2
  set A := IntermediateField.adjoin ℚ_[p] (TM : Set (PadicAlgCl p)) with hA
  haveI : FiniteDimensional ℚ_[p] A :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] A
  have AM : A ≤ M := IntermediateField.adjoin_le_iff.2 fun t ht => (Finset.mem_filter.1 ht).2
  obtain ⟨𝒦₁, hT1, hP1, hle1, hα1⟩ := towers _ (AM α.2)
  have A1 : A ≤ 𝒦₁ := by
    intro a ha
    have h1 : (⟨a, ha⟩ : A) ∈ (ℚ_[p]⟮α⟯ : IntermediateField ℚ_[p] A) := by rw [hα]; trivial
    have h2 : a ∈ (ℚ_[p]⟮α⟯ : IntermediateField ℚ_[p] A).map A.val := ⟨⟨a, ha⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    exact (IntermediateField.adjoin_simple_le_iff.2 hα1) h2
  choose! m hm0 hmp hmt using TRR
  set N := ∏ t ∈ TR, m t with hN
  have N0 : 0 < N := Finset.prod_pos fun t ht => hm0 t ht
  have Np : ¬ p ∣ N := by
    rw [hN, (Nat.Prime.prime Fact.out).dvd_finset_prod_iff]
    rintro ⟨t, ht, h⟩
    exact hmp t ht h
  obtain ⟨ω, hω⟩ := exists_prim (p := p) N0
  haveI : NeZero N := ⟨N0.ne'⟩
  refine ⟨𝒦₁, hT1, hP1, hle1, N, N0, Np, ω, hω, ?_⟩
  refine (IntermediateField.mem_restrictScalars ℚ_[p]).1
    ((IntermediateField.adjoin_le_iff.2 fun t ht => ?_) hyT)
  rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
  by_cases htM : t ∈ M
  · exact mem_adj_of_mem 𝒦₁ ω (A1 (IntermediateField.subset_adjoin _ _ (by rw [hTM]; exact Finset.mem_filter.2 ⟨ht, htM⟩)))
  · have htR : t ∈ TR := by rw [hTR]; exact Finset.mem_filter.2 ⟨ht, htM⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m htR
    obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one (ξ := t) (by rw [hN, hk, pow_mul, hmt t htR, one_pow])
    rw [← hj]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

theorem le_unramifiedEnlargement {M : PField p} : M ≤ ur M := fun _ hy => IntermediateField.subset_adjoin _ _ (Or.inl hy)

theorem rootOfUnity_mem_unramifiedEnlargement {M : PField p} {ζ : PadicAlgCl p} (h : ζ ∈ Rou p) : ζ ∈ ur M :=
  IntermediateField.subset_adjoin _ _ (Or.inr h)

theorem fix_le {K L : PField p} (hKL : K ≤ L) {s : PadicAbsoluteGaloisGroup₂ p} (hs : s ∈ L.fixingSubgroup) : s ∈ K.fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs y (hKL hy)

theorem adj_tower {𝒦 K : PField p} (hT : IsGaloisTower₂ 𝒦 K) (hP : Plain K) {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N)
    {ω : PadicAlgCl p} (hω : IsPrimitiveRoot ω N) :
    IsGaloisTower₂ 𝒦 ((K⟮ω⟯).restrictScalars ℚ_[p]) ∧ Plain ((K⟮ω⟯).restrictScalars ℚ_[p]) ∧
      K ≤ (K⟮ω⟯).restrictScalars ℚ_[p] := by
  have hle : K ≤ (K⟮ω⟯).restrictScalars ℚ_[p] := fun c hc =>
    (IntermediateField.mem_restrictScalars ℚ_[p]).2 (mem_adj_of_mem K ω hc)
  refine ⟨?_, ⟨?_, fun s hs => hP.mu s (fix_le hle hs), ?_⟩, hle⟩
  · unfold IsGaloisTower₂ at hT ⊢
    refine hT.tail ⟨hle, fun s hs z hz => ?_⟩
    rw [IntermediateField.mem_restrictScalars] at hz ⊢
    exact (adj_stable K hN hp hω hs hz).1
  · rw [IntermediateField.restrictScalars_adjoin_eq_sup]
    haveI := hP.fd
    haveI : FiniteDimensional ℚ_[p] ℚ_[p]⟮ω⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ω)
    infer_instance
  · obtain ⟨s, hs, hd, he⟩ := hP.ex
    refine ⟨s, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_, hd, he⟩
    rw [IntermediateField.mem_restrictScalars] at hz
    exact (adj_stable K hN hp hω hs hz).2 (inertia_fix hd hN hp hω.pow_eq_one)

theorem main (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p)
    (hM : ∃ M : PField p, IsPlainTowerUnion 𝒦 π x M ∧ ExInt M) :
    ∃ M : PField p, IsPlainTowerUnion 𝒦 π x M ∧ ExInt M ∧
      ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → ζ ∈ M := by
  obtain ⟨M, hM, hE⟩ := hM
  have fixM : ∀ s ∈ (ur M).fixingSubgroup, s ∈ M.fixingSubgroup := fun s hs => fix_le le_unramifiedEnlargement hs
  refine ⟨ur M, ⟨hM.le.trans le_unramifiedEnlargement, ⟨fun s hs => hM.plain.mu s (fixM s hs), ?_⟩, ?_,
    fun s hs => hM.fix s (fixM s hs), ?_⟩, ?_, fun m hm hpm ζ hζ => rootOfUnity_mem_unramifiedEnlargement ⟨m, hm, hpm, hζ⟩⟩
  ·
    obtain ⟨s, hs, hd, he⟩ := hM.plain.ex
    refine ⟨s, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_, hd, he⟩
    obtain ⟨K, -, -, hKM, N, hN, hp, ω, hω, hyK⟩ := exists_tower_primitiveRoot_mem_adjoin hM.towers hy
    exact (adj_stable K hN hp hω (fix_le hKM hs) hyK).2 (inertia_fix hd hN hp hω.pow_eq_one)
  ·
    intro y hy
    obtain ⟨K, hT, hP, hKM, N, hN, hp, ω, hω, hyK⟩ := exists_tower_primitiveRoot_mem_adjoin hM.towers hy
    obtain ⟨hT', hP', -⟩ := adj_tower hT hP hN hp hω
    refine ⟨_, hT', hP', fun z hz => ?_, (IntermediateField.mem_restrictScalars ℚ_[p]).2 hyK⟩
    rw [IntermediateField.mem_restrictScalars] at hz
    obtain ⟨n, c, cK, hzc, -⟩ := repr_adj K hN hp hω.pow_eq_one hz
    rw [hzc]
    exact sum_mem fun i _ => mul_mem (le_unramifiedEnlargement (hKM (cK i)))
      (pow_mem (rootOfUnity_mem_unramifiedEnlargement ⟨N, hN, hp, hω.pow_eq_one⟩) _)
  · obtain ⟨r, h1, h2, h3⟩ := hM.roots
    exact ⟨r, h1, fun m hm => le_unramifiedEnlargement (h2 m hm), h3⟩
  ·
    intro κ α hα h1
    obtain ⟨K, -, -, hKM, N, hN, hp, ω, hω, hαK⟩ := exists_tower_primitiveRoot_mem_adjoin hM.towers hα
    obtain ⟨n, c, cK, hαc, hc1⟩ := repr_adj K hN hp hω.pow_eq_one hαK
    choose β hβM r d hβ1 hβ2 using fun i => hE κ (c i) (hKM (cK i)) (hc1 h1 i)
    obtain ⟨t, ht⟩ := exists_fD_rootOfUnity_eq_aD hN hp hω.pow_eq_one
    have nω : ‖ω‖ = 1 := norm_rootOfUnity₂ hN hω.pow_eq_one
    refine ⟨∑ i, β i * ω ^ (i : ℕ), sum_mem fun i _ => mul_mem (le_unramifiedEnlargement (hβM i))
        (pow_mem (rootOfUnity_mem_unramifiedEnlargement ⟨N, hN, hp, hω.pow_eq_one⟩) _),
      ∑ i, r i * t ^ (i : ℕ), ∑ i, d i * PadicHodge.aD p t ^ (i : ℕ), ?_, ?_⟩
    · rw [hαc, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
      rw [← sub_mul, norm_mul, norm_pow, nω, one_pow, mul_one]
      exact hβ1 i
    · rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, ht, hβ2 i, map_mul, map_pow]
      ring

end ArtinAllFieldsProofs.UnramifiedExtensionBasis
