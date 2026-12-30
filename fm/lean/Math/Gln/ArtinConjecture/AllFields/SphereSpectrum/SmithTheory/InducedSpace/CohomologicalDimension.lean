import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.NeatLevels
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Function

theorem hDim_of_comap {A Γ : Type} [Group A] [Group Γ] [Countable Γ] {f : A →* Γ} (inj : Injective f) (fin : f.range.FiniteIndex)
    {H : Subgroup Γ} (J : Subgroup A) (idx : J.relIndex (H.comap f) ≠ 0) (free : ∀ g ∈ J, IsOfFinOrder g → g = 1) {b} (h : HasHomologicalDimensionLE (H.comap f) b) :
    HasHomologicalDimensionLE H b := by
  have : ((J.map f).subgroupOf H).FiniteIndex := ⟨Subgroup.relIndex_ne_zero_trans (K := (H.comap f).map f)
    (by rwa [Subgroup.relIndex_map_map_of_injective _ _ inj])
    (by rw [Subgroup.map_comap_eq, Subgroup.inf_relIndex_right]; exact Subgroup.FiniteIndex.index_ne_zero)⟩
  have ex (x : (J.map f).subgroupOf H) : ∃ a ∈ J, f a = x.1.1 := x.2
  choose s m e using ex
  let ι : (J.map f).subgroupOf H →* A := .mk' s fun x y => inj (by simp [e])
  have hι : Injective ι := fun x y k => Subtype.ext (Subtype.ext ((e x).symm.trans ((congrArg f k).trans (e y))))
  refine hDim_of_finiteIndex ((J.map f).subgroupOf H) fun M _ ρ =>
    h.of_injective (ι.codRestrict _ fun x => show f (s x) ∈ H from e x ▸ x.1.2) (fun x y k => hι (congrArg Subtype.val k)) M ρ fun F _ i hi => ?_
  have : Subsingleton F := subsingleton_of_forall_eq 1 fun x => Subtype.ext
    ((map_eq_one_iff ι hι).1 (free _ (m x) ((ι.comp F.subtype).isOfFinOrder (isOfFinOrder_of_finite x))))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact isZero_groupHomology_succ_of_subsingleton _ i

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem exists_place {S : Set (Pl K)} (h : S.Finite) : ∃ v, v ∉ S := by
  obtain ⟨l, hl : l.Prime, n⟩ := Nat.infinite_setOf_prime.exists_notMem_finite (h.image fun v => Ideal.absNorm (v.asIdeal.under ℤ))
  have := Fact.mk hl
  obtain ⟨P, m, o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers K) (Ideal.span {(l : ℤ)})
  exact ⟨⟨P, m.isPrime, NeZero.ne P⟩, fun k => n ⟨_, k, by simp [← o.over]⟩⟩

open Matrix in
theorem exists_embed (K : Type) [Field K] [CharZero K] (N r : ℕ) :
    ∃ ι : GL (Fin N) K × Multiplicative (Fin r → ℤ) →* GL (Fin (N + (r + r))) K, Injective ι ∧
      ∀ z i j, (∃ k l, (ι z).val i j = z.1.val k l) ∨ ∃ n : ℤ, (ι z).val i j = n := by
  obtain ⟨u, hu⟩ : ∃ u : Multiplicative (Fin r → ℤ) →* Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ, Injective u :=
    ⟨⟨⟨fun x => fromBlocks 1 0 (diagonal x.toAdd) 1, by simp⟩, fun x y => by simp [fromBlocks_multiply]⟩,
      fun x y h => diagonal_injective (α := ℤ) (congrArg toBlocks₂₁ h)⟩
  let w : GL (Fin N) K × Multiplicative (Fin r → ℤ) →* Matrix (Fin N ⊕ Fin r ⊕ Fin r) (Fin N ⊕ Fin r ⊕ Fin r) K :=
    ⟨⟨fun z => fromBlocks z.1.val 0 0 ((Int.castRingHom K).mapMatrix (u z.2)), by simp⟩, fun x y => by simp [fromBlocks_multiply, -RingHom.mapMatrix_apply]⟩
  have e : Fin N ⊕ Fin r ⊕ Fin r ≃ Fin (N + (r + r)) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨((reindexAlgEquiv K K e).toMonoidHom.comp w).toHomUnits, fun x y h => ?_, fun z i j => ?_⟩
  · have h : w x = w y := (reindexAlgEquiv K K e).injective (congrArg Units.val h)
    exact Prod.ext (Units.ext (congrArg toBlocks₁₁ h)) (hu (Matrix.map_injective (Int.cast_injective (α := K)) (congrArg toBlocks₂₂ h)))
  suffices ∀ i j, (∃ k l, w z i j = z.1.val k l) ∨ ∃ n : ℤ, w z i j = n from this (e.symm i) (e.symm j)
  rintro (i | i) (j | j)
  exacts [.inl ⟨i, j, rfl⟩, .inr ⟨0, Int.cast_zero.symm⟩, .inr ⟨0, Int.cast_zero.symm⟩, .inr ⟨u z.2 i j, rfl⟩]

theorem hDim_compact (N s D r : ℕ) : ∃ b, ∀ (K Λ Γ : Type) [Field K] [NumberField K] [Group Λ] [Group Γ] [Countable Γ] (S : Set (Pl K)),
    S.Finite → S.ncard ≤ s → deg K ≤ D → (∃ e : Λ →* Multiplicative (Fin r → ℤ), Injective e) →
    ∀ f : GeneralLinearOver K N × Λ →* Γ, Injective f → f.range.FiniteIndex → ∀ (U : Subgroup (GA K N)) (H : Subgroup Γ), IsCompact (U : Set (GA K N)) →
      (∀ z, f z ∈ H → part Sᶜ (rat z.1) ∈ U) → HasHomologicalDimensionLE H b := by
  obtain ⟨b, hb⟩ := hDim_arith (N + (r + r)) (2 * D) s
  refine ⟨b, fun K Λ Γ _ _ _ _ _ S fin hs hD ⟨e, he⟩ f inj idx U H c h => ?_⟩
  obtain ⟨v, hv⟩ := exists_place fin
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨J, o, free⟩ := ArtinSoluble.L.Op.Cl.exists_torsionFree (v.adicCompletion K) N
  let ψ : GeneralLinearOver K N × Λ →* GA K N := (part Sᶜ).comp (rat.comp (.fst _ _))
  have hψ {v} (hv : v ∉ S) (z) : evG v (ψ z) = z.1.map (algebraMap K _) := by simp [ψ, hv]
  refine hDim_of_comap inj idx ((J.comap (evG v)).comap ψ) ?_ (fun z m t => Prod.ext ?_ ((map_eq_one_iff e he).1 (e.isOfFinOrder t.snd).eq_one')) ?_
  · have : CompactSpace U := isCompact_iff_compactSpace.1 c
    have := ((J.comap (evG v)).subgroupOf U).quotient_finite_of_isOpen (o.preimage ((continuous_evalGL v).comp continuous_subtype_val))
    exact mt (Subgroup.relIndex_eq_zero_of_le_right (L := U.comap ψ) h) (Subgroup.relIndex_comap_ne_zero ψ Subgroup.index_ne_zero_of_finite)
  · have := free (evG v (ψ z)) m ((evG v).isOfFinOrder (ψ.isOfFinOrder t))
    rw [hψ hv] at this
    exact (map_eq_one_iff _ (Units.map_injective (Matrix.map_injective (algebraMap K _).injective))).1 this
  obtain ⟨ι, hι, ent⟩ := exists_embed K N r
  let φ := (ι.comp ((MonoidHom.id _).prodMap e)).comp (H.comap f).subtype
  obtain ⟨m, m0, bd⟩ := ArtinSoluble.Z.K.Ad.exists_subset_box (c.image (f := fun a (i : Fin N × Fin N) => a.val i.1 i.2)
    (continuous_pi fun i => Units.continuous_val.matrix_elem _ _))
  have m0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine (hb K ?_ fin.toFinset (by rwa [← Set.ncard_eq_toFinset_card S fin]) φ.range ⟨.mk0 _ m0, ?_⟩).of_injective φ.rangeRestrict
    (φ.rangeRestrict_injective_iff.2 ((hι.comp (injective_id.prodMap he)).comp Subtype.val_injective))
  · have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have : deg K = _ := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    omega
  rintro _ ⟨⟨z, hz⟩, rfl⟩ w hw i j
  show w.valuation K (m * (ι (z.1, e z.2)).val i j) ≤ 1
  obtain ⟨k, l, E⟩ | ⟨n, E⟩ := ent (z.1, e z.2) i j <;> rw [E]
  · have le := ArtinSoluble.Z.K.Ad.mem_box.1 (bd ⟨ψ z, h z hz, rfl⟩) (k, l) w trivial
    have eq : ev w ((ψ z).val k l) = algebraMap K _ (z.1.val k l) := congrArg (·.val k l) (hψ (fin.mem_toFinset.not.1 hw) z)
    simp only [Pi.zero_apply, sub_zero, ArtinSoluble.Z.K.Ad.val_eq, eq, ArtinSoluble.Z.K.Ad.v_alg] at le
    rw [← map_one (w.valuation K), ← mul_inv_cancel₀ m0, map_mul, map_mul]
    exact mul_le_mul' le_rfl le
  · simpa using w.valuation_le_one (K := K) (m * n)

theorem exists_compact {p : ℕ} [Fact p.Prime] (X : Side p K) {S : Set (Pl K)} (lev : IsLev p S) (x : GA K N ⧸ (cong p K N).comap (part Sᶜ)) :
    ∃ U : Subgroup (GA K N), IsCompact (U : Set (GA K N)) ∧ ∀ γ : GeneralLinearOver K N, X.emb γ • x = x → part Sᶜ (rat γ) ∈ U := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨(cong p K N).map (MulAut.conj (part Sᶜ x)).toMonoidHom, isCompact_cong.image (IsTopologicalGroup.continuous_conj (part Sᶜ x)),
    fun γ h => ⟨_, Subgroup.mem_comap.1 (QuotientGroup.eq (a := x) (b := X.emb γ * x).1 h.symm), ga_ext fun v => ?_⟩⟩
  by_cases m : v ∈ S
  · simp [m]
  obtain ⟨_, _, -, -, e⟩ := X.quad
  have : v ∉ X.P := fun k => m (lev.wild (e ▸ k).1)
  simp [m, this]

end ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
