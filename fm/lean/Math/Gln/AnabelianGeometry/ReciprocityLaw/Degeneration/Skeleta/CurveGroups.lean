import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Curve
open Filter Topology Function MulAction

variable {q : ℕ} {A B H G X L L' : Type} [Group A] [Group B] [Group H] [Group G]

theorem mem_of_coprime_pow {U : Subgroup A} {y : A} {m n : ℕ} (h : m.Coprime n) (hm : y ^ m ∈ U)
    (hn : y ^ n ∈ U) : y ∈ U := by
  have := U.mul_mem (U.zpow_mem hm (m.gcdA n)) (U.zpow_mem hn (m.gcdB n))
  rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab,
    h.gcd_eq_one, Nat.cast_one, zpow_one] at this

structure Represents [MulAction A X] (P : Subgroup A) (W : L → X) (S : Set X) : Prop where
  mem : ∀ l, W l ∈ S
  exists_smul : ∀ V ∈ S, ∃ l, ∃ g ∈ P, g • W l = V
  eq_of_smul : ∀ l l', ∀ g ∈ P, g • W l = W l' → l = l'

theorem Represents.eq [MulAction A X] {P : Subgroup A} {W : L → X} {S : Set X} (h : Represents P W S)
    {l l' : L} {g g' : A} (hg : g ∈ P) (hg' : g' ∈ P) (e : g • W l = g' • W l') : l = l' :=
  h.eq_of_smul l l' _ (mul_mem (inv_mem hg') hg) (by rw [mul_smul, e, inv_smul_smul])

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H] [TopologicalSpace G]

theorem exists_factor [CompactSpace A] [T2Space B] {φ : A →* B} {F : A →* G} (hφ : Continuous φ)
    (hs : Surjective φ) (hF : Continuous F) (h : φ.ker ≤ F.ker) :
    ∃ F' : B →* G, Continuous F' ∧ F'.comp φ = F := by
  obtain ⟨F', rfl⟩ : ∃ F' : B →* G, F'.comp φ = F :=
    ⟨φ.liftOfSurjective hs ⟨F, h⟩, φ.liftOfRightInverse_comp _ _ _⟩
  exact ⟨F', (hφ.isClosedMap.isQuotientMap hφ hs).continuous_iff.2 hF, rfl⟩

def IsProElement (q : ℕ) (y : A) : Prop := Tendsto (fun n => y ^ q ^ n) atTop (𝓝 1)

theorem IsProElement.map {y : A} (h : IsProElement q y) (φ : A →* B) (hφ : Continuous φ) :
    IsProElement q (φ y) := by
  simpa [IsProElement, comp_def] using (hφ.tendsto 1).comp h

theorem IsProElement.of_map {y : A} {φ : A →* B} (h : IsProElement q (φ y)) (hφ : IsInducing φ) :
    IsProElement q y :=
  hφ.tendsto_nhds_iff.2 (by simpa [IsProElement, comp_def] using h)

theorem IsProElement.mem [hq : Fact q.Prime] {y : A} (h : IsProElement q y) {U : Subgroup A}
    (hU : IsOpen (U : Set A)) {m : ℕ} (hm : ¬ q ∣ m) (hy : y ^ m ∈ U) : y ∈ U :=
  let ⟨n, hn⟩ := (h.eventually_mem (hU.mem_nhds U.one_mem)).exists
  mem_of_coprime_pow ((hq.1.coprime_iff_not_dvd.2 hm).pow_left n) hn hy

variable [IsTopologicalGroup A]

theorem IsProElement.conj {y : A} (h : IsProElement q y) (g : A) : IsProElement q (g * y * g⁻¹) :=
  h.map (MulAut.conj g).toMonoidHom (IsTopologicalGroup.continuous_conj g)

variable [CompactSpace A]

theorem finiteIndex_of_isOpen {U : Subgroup A} (hU : IsOpen (U : Set A)) : U.FiniteIndex :=
  have := U.quotient_finite_of_isOpen hU
  U.finiteIndex_of_finite_quotient

theorem isOpen_of_isOpen_map {π : A →* B} (hπ : Continuous π) {U : Subgroup A}
    (hU : IsClosed (U : Set A)) (ho : IsOpen (U.map π : Set B)) (hi : U.relIndex π.ker ≠ 0) :
    IsOpen (U : Set A) := by
  have := ((U.map π).comap π).quotient_finite_of_isOpen (ho.preimage hπ)
  have : (U.subgroupOf π.ker).FiniteIndex := ⟨hi⟩
  have : Finite (A ⧸ U) := .of_surjective (α := (A ⧸ (U.map π).comap π) × π.ker ⧸ U.subgroupOf π.ker)
      (fun p => (p.1.out * p.2.out : A)) <| QuotientGroup.forall_mk.2 fun g => by
    obtain ⟨⟨a, u, hu, e⟩, ha⟩ := QuotientGroup.mk_out_eq_mul ((U.map π).comap π) g
    let d : π.ker := ⟨a⁻¹ * u, by simp [e]⟩
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf π.ker) d
    refine ⟨(g, d), (QuotientGroup.eq.2 ?_).symm⟩
    simp only [ha, hb]
    simpa [d, mul_assoc] using U.mul_mem hu b.2
  have := U.finiteIndex_of_finite_quotient
  exact U.isOpen_of_isClosed_of_finiteIndex hU

variable [hq : Fact q.Prime]

theorem IsProElement.mem_of_relIndex_lt {y : A} (h : IsProElement q y) {U P : Subgroup A}
    (hU : IsOpen (U : Set A)) (hi : U.relIndex P < q) (hy : y ∈ P) : y ∈ U := by
  have := finiteIndex_of_isOpen hU
  obtain ⟨m, h0, hm, hy⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := U.subgroupOf P)) hy
  exact h.mem hU (Nat.not_dvd_of_pos_of_lt h0 (hm.trans_lt hi)) hy.1

variable [TotallyDisconnectedSpace A]

theorem IsProElement.eq_one {y : A} (h : IsProElement q y) {P : Subgroup A} (hP : IsPrimeTo q P)
    (hy : y ∈ P) : y = 1 := by
  by_contra hne
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := y)) (Ne.symm hne)
  have := hP (U.toSubgroup ⊓ P) ⟨inf_le_right, by
    rw [Subgroup.inf_subgroupOf_right]
    exact U.isOpen.preimage continuous_subtype_val⟩
  rw [Subgroup.inf_relIndex_right] at this
  exact hU (h.mem U.isOpen this (U.toSubgroup.pow_relIndex_mem hy)) rfl

theorem not_dvd_index {V : Subgroup A} (hV : IsOpen (V : Set A))
    (h : ∀ y, IsProElement q y → y ∈ V) : ¬ q ∣ V.index := fun hd => by
  have := finiteIndex_of_isOpen hV
  have hN := V.normalCore.isOpen_of_isClosed_of_finiteIndex
    (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  obtain ⟨y, hy⟩ := QuotientGroup.exists_mk.1 <| exists_prime_orderOf_dvd_card'
    (G := A ⧸ V.normalCore) q (hd.trans (Subgroup.index_dvd_of_le V.normalCore_le))
  obtain ⟨z, hz⟩ : ∃ z, MapClusterPt z atTop fun n : ℕ => y ^ ordCompl[q] n.factorial :=
    exists_clusterPt_of_compactSpace _
  have pro : IsProElement q z := tendsto_atTop_nhds.2 fun s h1 hs => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs h1
    have := QuotientGroup.discreteTopology U.isOpen
    have near : ∀ᶠ w : A in 𝓝 z, (w : A ⧸ U.toSubgroup) = z :=
      ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).eventually_eq z
    obtain ⟨n, hn, e⟩ := frequently_atTop.1 (hz.frequently near) (orderOf (y : A ⧸ U.toSubgroup))
    refine ⟨n.factorial.factorization q, fun a ha => hU ((QuotientGroup.eq_one_iff _).1 ?_)⟩
    rw [QuotientGroup.mk_pow, ← e, QuotientGroup.mk_pow, ← pow_mul', ← orderOf_dvd_iff_pow_eq_one]
    exact (Nat.dvd_factorial (orderOf_pos _) hn).trans <|
      (Nat.ordProj_mul_ordCompl_eq_self _ q).symm.dvd.trans (mul_dvd_mul_right (pow_dvd_pow q ha) _)
  obtain ⟨n, hn⟩ := (hz.frequently (hN.eventually_mem fun g => h _ (pro.conj g))).exists
  exact Nat.not_dvd_ordCompl hq.1 n.factorial_ne_zero
    (hy.symm.dvd.trans (orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff _).2 hn)))

theorem isPrimeTo_map {φ : A →* B} (hφ : Continuous φ) {P : Subgroup A} (hP : IsClosed (P : Set A))
    (h : ∀ y ∈ P, IsProElement q y → φ y = 1) : IsPrimeTo q (P.map φ) := fun U hU => by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have hc : Continuous (φ.subgroupMap P) := (hφ.comp continuous_subtype_val).subtype_mk _
  rw [← Subgroup.relIndex_comap]
  refine not_dvd_index (hU.isOpen.preimage hc) fun y hy => ?_
  change φ y ∈ U
  rw [h y y.2 (hy.map P.subtype continuous_subtype_val)]
  exact U.one_mem

omit [TotallyDisconnectedSpace A] in
theorem skeleton_of_orbits (cover : SkeletonCover) (image : SkeletonImage) [MulAction A X]
    [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace H]
    [Finite L] [Finite L'] {φ : A →* B} {j : H →* A} {F : H →* G} {π : B →* LocalGalois q}
    {π' : G →* LocalGalois q} (hφ : Continuous φ) (hs : Surjective φ) (hj : Continuous j)
    (ho : IsOpen (j.range : Set A)) (hF : Continuous F) (hπ : Continuous π) (hπ' : Continuous π')
    (comm : ∀ h, π' (F h) = π (φ (j h))) (hker : φ.ker ≤ j.range) (hφF : (φ.comp j).ker ≤ F.ker)
    {S : Set X} (hS : ∀ g : A, ∀ V ∈ S, g • V ∈ S) {W : L → X} {W' : L' → X}
    (hW : Represents (π.comp φ).ker W S) (hW' : Represents (j.range ⊓ (π.comp φ).ker) W' S) {m : ℤ}
    (T : Skeleton π π.ker (fun l => (stabilizer A (W l)).map φ) m) :
    Nonempty (Skeleton π' (((π.comp φ).ker.comap j).map F)
      (fun i => ((stabilizer A (W' i)).comap j).map F) (j.range.relIndex (π.comp φ).ker * m)) := by
  let U := j.range.map φ
  have hU : U.comap φ = j.range := Subgroup.comap_map_eq_self hker
  have hUo : IsOpen (U : Set B) :=
    (hφ.isClosedMap.isQuotientMap hφ hs).isOpen_preimage.1 (by rwa [← hU] at ho)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hUo).isCompact
  let ψ : H →* U := (φ.comp j).codRestrict U fun h => ⟨j h, ⟨h, rfl⟩, rfl⟩
  have hψ : Surjective ψ := by
    rintro ⟨_, _, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  obtain ⟨F, hF', rfl⟩ := exists_factor (φ := ψ) ((hφ.comp hj).subtype_mk _) hψ hF
    fun h e => hφF (congrArg Subtype.val e)
  have groups (C : Subgroup A) : ((C.map φ).comap U.subtype).map F = (C.comap j).map (F.comp ψ) := by
    rw [← Subgroup.map_map]
    refine congrArg _ (le_antisymm ?_ (Subgroup.map_le_iff_le_comap.2 fun h hh => ⟨j h, hh, rfl⟩))
    rintro ⟨_, hu⟩ ⟨c, hc, rfl⟩
    obtain ⟨h, rfl⟩ := hU.le hu
    exact ⟨h, hc, rfl⟩
  choose l x hx hxW using fun i => hW.exists_smul _ (hW'.mem i)
  obtain ⟨T⟩ := cover q B U L L' U.subtype π _ _ m l (fun i => ⟨φ (x i), hx i⟩)
    hUo.isOpenEmbedding_subtypeVal hπ (fun l₀ => hs.forall.2 fun g hg => by
      obtain ⟨i, u, hu, e⟩ := hW'.exists_smul _ (hS g _ (hW.mem l₀))
      have e' : (u * x i) • W (l i) = g • W l₀ := by rw [mul_smul, hxW, e]
      have hux := (π.comp φ).ker.mul_mem hu.2 (hx i)
      obtain rfl := hW.eq hux hg e'
      simp only [DoubleCoset.mem_doubleCoset, Subgroup.range_subtype]
      refine ⟨i, ⟨rfl, φ u, ⟨hU.ge hu.1, hu.2⟩, φ ((u * x i)⁻¹ * g),
        ⟨⟨_, ?_, rfl⟩, (π.comp φ).ker.mul_mem (inv_mem hux) hg⟩, by simp [mul_assoc]⟩, ?_⟩
      · exact (mul_smul _ _ _).trans (inv_smul_eq_iff.2 e'.symm)
      rintro i' ⟨hl, a, ha, _, ⟨⟨c, hc, rfl⟩, -⟩, hac⟩
      obtain rfl : φ (g * c⁻¹ * (x i')⁻¹) = a := by simp [hac]
      refine hW'.eq ⟨hU.le ha.1, ha.2⟩ hu ?_
      rw [e, ← hxW, mul_smul, inv_smul_smul, mul_smul, hl, mem_stabilizer_iff.1 (inv_mem hc)]) T
  have ker : π.ker = (π.comp φ).ker.map φ := (Subgroup.map_comap_eq_self_of_surjective hs π.ker).symm
  have cusp (i) : conjugate (φ (x i)) ((stabilizer A (W (l i))).map φ) =
      (stabilizer A (W' i)).map φ := by
    rw [← hxW, stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map]
    ext y
    refine mem_conjugate.trans (exists_congr fun c => and_congr_right fun _ => ?_)
    change _ ↔ φ (x i * c * (x i)⁻¹) = y
    rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
  simp only [cusp] at T
  rw [← show π'.comp F = π.comp U.subtype from MonoidHom.ext (hψ.forall.2 comm), ker,
    Subgroup.range_subtype, ← Subgroup.relIndex_comap, hU] at T
  simpa only [groups] using image q U G L' F π' _ _ _ hF' hπ' T

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Curve
