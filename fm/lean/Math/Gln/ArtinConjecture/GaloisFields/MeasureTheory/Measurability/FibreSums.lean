import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClosedRelationFibreSums

theorem countable_finitePlaces₂ (F : Type) [Field F] [NumberField F] : Countable (RamanujanSelberg.Pl F) := by
  have : Countable (𝓞 F) := (Module.Free.chooseBasis ℤ (𝓞 F)).equivFun.toEquiv.injective.countable
  have : Countable (Ideal (𝓞 F)) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F)))
      fun I => (IsNoetherian.noetherian I)
  exact Function.Injective.countable (f := fun v : RamanujanSelberg.Pl F => v.asIdeal) fun _ _ h => HeightOneSpectrum.ext h

section gen
variable {X T : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace T] [SigmaCompactSpace T]

theorem proj_closed {Y : Type*} [TopologicalSpace Y] {C : Set (X × Y)} (hC : IsClosed C) {K : Set Y}
    (hK : IsCompact K) : IsClosed {x | ∃ y ∈ K, (x, y) ∈ C} := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h := isClosedMap_fst_of_compactSpace (X := X) (Y := K) _
    (hC.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  convert h using 1
  ext x
  simp

theorem proj_open {N : ℕ} {C : Set (X × (Fin N → T))} (hC : IsClosed C) {D : Set (Fin N → T)} (hD : IsOpen D) :
    MeasurableSet {x | ∃ y ∈ D, (x, y) ∈ C} := by
  obtain ⟨G, hG, -, hU, -⟩ := hD.exists_iUnion_isClosed
  have he : {x | ∃ y ∈ D, (x, y) ∈ C} = ⋃ i, ⋃ j, {x | ∃ y ∈ G i ∩ compactCovering (Fin N → T) j, (x, y) ∈ C} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [← hU, Set.mem_iUnion] at hy
      obtain ⟨i, hi⟩ := hy
      obtain ⟨j, hj⟩ := exists_mem_compactCovering y
      exact ⟨i, j, y, ⟨hi, hj⟩, hxy⟩
    · rintro ⟨i, j, y, ⟨hi, -⟩, hxy⟩
      exact ⟨y, hU ▸ Set.mem_iUnion.2 ⟨i, hi⟩, hxy⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (proj_closed hC ((isCompact_compactCovering _ j).inter_left (hG i))).measurableSet

def FibreSumPreimage (S : X → Set T) (F : T → ℂ) (N : ℕ) (U : Set ℂ) : Set X :=
  {x | ∃ y : Fin N → T, (Function.Injective y ∧ (∀ i, F (y i) ≠ 0) ∧ ∑ i, F (y i) ∈ U) ∧ ∀ i, y i ∈ S x}

theorem measurableSet_fibreSumPreimage {S : X → Set T} (hS : IsClosed {p : X × T | p.2 ∈ S p.1}) {F : T → ℂ} (hF : Continuous F)
    (N : ℕ) {U : Set ℂ} (hU : IsOpen U) : MeasurableSet (FibreSumPreimage S F N U) := by
  refine proj_open (C := {p : X × (Fin N → T) | ∀ i, p.2 i ∈ S p.1}) ?_
    (D := {y | Function.Injective y ∧ (∀ i, F (y i) ≠ 0) ∧ ∑ i, F (y i) ∈ U}) ?_
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun i => IsClosed.preimage (f := fun p : X × (Fin N → T) => (p.1, p.2 i)) (by fun_prop) hS
  · have h1 : IsOpen {y : Fin N → T | Function.Injective y} := by
      have : {y : Fin N → T | Function.Injective y} = ⋂ i, ⋂ j, {y | i ≠ j → y i ≠ y j} := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h i j hij e => hij (h e), fun h i j e => by_contra fun hij => h i j hij e⟩
      rw [this]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    have h2 : IsOpen {y : Fin N → T | ∀ i, F (y i) ≠ 0} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (hF.comp (continuous_apply i)) continuous_const
    exact h1.inter (h2.inter (hU.preimage (continuous_finsetSum _ fun i _ => hF.comp (continuous_apply i))))

theorem mem_fibreSumPreimage_univ_iff {S : X → Set T} {F : T → ℂ} {x : X} (N : ℕ) :
    x ∈ FibreSumPreimage S F N Set.univ ↔ ((S x ∩ Function.support F).Infinite ∨ N ≤ (S x ∩ Function.support F).ncard) := by
  constructor
  · rintro ⟨y, ⟨hy, h0, -⟩, hm⟩
    refine or_iff_not_imp_left.2 fun hi => ?_
    have hsub : Set.range y ⊆ S x ∩ Function.support F := Set.range_subset_iff.2 fun i => ⟨hm i, h0 i⟩
    have := Set.ncard_le_ncard hsub (Set.not_infinite.1 hi)
    rwa [Set.ncard_range_of_injective hy, Nat.card_fin] at this
  · intro h
    obtain ⟨t, ht, hc⟩ : ∃ t : Finset T, (t : Set T) ⊆ S x ∩ Function.support F ∧ t.card = N := by
      by_cases hi : (S x ∩ Function.support F).Infinite
      · exact hi.exists_subset_card_eq N
      · have hf := Set.not_infinite.1 hi
        obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (s := hf.toFinset) (n := N)
          (by rw [← Set.ncard_eq_toFinset_card _ hf]; exact h.resolve_left hi)
        exact ⟨t, fun a ha => hf.mem_toFinset.1 (ht ha), hc⟩
    refine ⟨fun i => ((Finset.equivFinOfCardEq hc).symm i).1, ⟨?_, fun i => ?_, trivial⟩, fun i => ?_⟩
    · exact Subtype.val_injective.comp (Equiv.injective _)
    · exact (ht ((Finset.equivFinOfCardEq hc).symm i).2).2
    · exact (ht ((Finset.equivFinOfCardEq hc).symm i).2).1

theorem fin_meas {S : X → Set T} (hS : IsClosed {p : X × T | p.2 ∈ S p.1}) {F : T → ℂ} (hF : Continuous F) :
    MeasurableSet {x | (S x ∩ Function.support F).Finite} := by
  have : {x | (S x ∩ Function.support F).Finite} = (⋂ N, FibreSumPreimage S F N Set.univ)ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, mem_fibreSumPreimage_univ_iff]
    refine ⟨fun h h' => ?_, fun h => by_contra fun hi => h fun N => Or.inl hi⟩
    rcases h' ((S x ∩ Function.support F).ncard + 1) with h1 | h1
    · exact h1 h
    · omega
  rw [this]
  exact (MeasurableSet.iInter fun N => measurableSet_fibreSumPreimage hS hF N isOpen_univ).compl

theorem sum_meas {S : X → Set T} (hS : IsClosed {p : X × T | p.2 ∈ S p.1}) {F : T → ℂ} (hF : Continuous F) :
    Measurable fun x => ∑ᶠ t ∈ S x, F t := by
  refine measurable_of_isOpen fun U hU => ?_
  have he : (fun x => ∑ᶠ t ∈ S x, F t) ⁻¹' U =
      ({x | (S x ∩ Function.support F).Finite}ᶜ ∩ {_x | (0 : ℂ) ∈ U}) ∪
        ({x | (S x ∩ Function.support F).Finite} ∩
          ⋃ N, FibreSumPreimage S F N U \ FibreSumPreimage S F (N + 1) Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
      Set.mem_iUnion, Set.mem_sdiff, mem_fibreSumPreimage_univ_iff]
    by_cases hf : (S x ∩ Function.support F).Finite
    · rw [← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hf]
      simp only [hf, not_true, false_and, false_or, true_and, Set.not_infinite.2 hf, not_le]
      constructor
      · intro hx
        refine ⟨hf.toFinset.card, ⟨fun i => (hf.toFinset.equivFin.symm i).1, ⟨?_, fun i => ?_, ?_⟩, fun i => ?_⟩, ?_⟩
        · exact Subtype.val_injective.comp (Equiv.injective _)
        · exact (hf.mem_toFinset.1 (hf.toFinset.equivFin.symm i).2).2
        · rw [Equiv.sum_comp hf.toFinset.equivFin.symm (fun a => F a.1), Finset.sum_coe_sort]
          exact hx
        · exact (hf.mem_toFinset.1 (hf.toFinset.equivFin.symm i).2).1
        · rw [← Set.ncard_eq_toFinset_card _ hf]; omega
      · rintro ⟨N, ⟨y, ⟨hy, h0, hu⟩, hm⟩, hlt⟩
        rw [Set.ncard_eq_toFinset_card _ hf] at hlt
        have hsub : Finset.univ.image y ⊆ hf.toFinset := fun a ha => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
          exact hf.mem_toFinset.2 ⟨hm i, h0 i⟩
        have := Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]; omega)
        rw [← this, Finset.sum_image fun a _ b _ h => hy h]
        exact hu
    · rw [finsum_mem_eq_zero_of_infinite hf]
      simp [hf]
  rw [he]
  exact (((fin_meas hS hF).compl).inter (MeasurableSet.const _)).union
    ((fin_meas hS hF).inter (MeasurableSet.iUnion fun N => (measurableSet_fibreSumPreimage hS hF N hU).diff (measurableSet_fibreSumPreimage hS hF _ isOpen_univ)))

theorem weight_meas {E : Type*} [Finite E] (L : E → Set T) (hL : ∀ e, IsClosed (L e)) (e₀ : E) (h₀ : ∀ t, t ∈ L e₀)
    {S : X → Set T} (hS : IsClosed {p : X × T | p.2 ∈ S p.1}) {F : T → ℂ} (hF : Continuous F) :
    Measurable fun x => ∑ᶠ t ∈ S x, (Nat.card {e // t ∈ L e} : ℂ) * F t := by
  haveI := Fintype.ofFinite E
  have hsupp : Function.support (fun t => (Nat.card {e // t ∈ L e} : ℂ) * F t) = Function.support F := by
    ext t
    haveI : Nonempty {e // t ∈ L e} := ⟨⟨e₀, h₀ t⟩⟩
    simp [Nat.card_pos.ne']
  have he : (fun x => ∑ᶠ t ∈ S x, (Nat.card {e // t ∈ L e} : ℂ) * F t) =
      {x | (S x ∩ Function.support F).Finite}.indicator fun x => ∑ e, ∑ᶠ t ∈ S x ∩ L e, F t := by
    funext x
    by_cases hf : (S x ∩ Function.support F).Finite
    · rw [Set.indicator_of_mem (show x ∈ {x | (S x ∩ Function.support F).Finite} from hf),
        ← finsum_mem_inter_support, hsupp, finsum_mem_eq_finite_toFinset_sum _ hf]
      have : ∀ e, ∑ᶠ t ∈ S x ∩ L e, F t = ∑ t ∈ hf.toFinset, if t ∈ L e then F t else 0 := fun e => by
        rw [← Finset.sum_filter]
        refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
        ext t
        simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_setOf_eq]
        tauto
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
    · rw [Set.indicator_of_notMem (show x ∉ {x | (S x ∩ Function.support F).Finite} from hf)]
      exact finsum_mem_eq_zero_of_infinite (by rw [hsupp]; exact hf)
  rw [he]
  exact (Finset.measurable_sum _ fun e _ =>
    sum_meas (S := fun x => S x ∩ L e) (hS.inter ((hL e).preimage continuous_snd)) hF).indicator (fin_meas hS hF)

end gen
end ArtinGaloisProofs.ClosedRelationFibreSums

open ArtinGalois.SliceCentralCharacter ArtinGalois.AsaiFamilyMasses ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.PW ArtinGalois.FieldTowers ArtinGalois.AW in
theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.liftM_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.LiftM
  intro k _ _ Sg m π F hF
  haveI := ArtinGaloisProofs.ClosedRelationFibreSums.countable_finitePlaces₂ k
  unfold ArtinGalois.SliceCentralCharacter.lift
  refine Eq.mp ?_ (ArtinGaloisProofs.ClosedRelationFibreSums.weight_meas (X := ArtinGalois.Pair.Dat k) (E := Equiv.Perm (Fin m))
    (fun e => {t : Fin m → ℝ | π ∘ e = π ∧ t ∘ e = t}) (fun e => ?_) 1 (fun t => ⟨rfl, rfl⟩)
    (S := fun x => {t : Fin m → ℝ | ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * Complex.I * j)) * ArtinGalois.Pair.ps (ArtinGalois.PW.roots (π a).out.1 v) j}) ?_ hF)
  · rfl
  · exact isClosed_const.inter (isClosed_eq (continuous_pi fun a => continuous_apply _) continuous_id)
  · have he : ∀ {α β : Type} [TopologicalSpace α] (P : β → α → Prop),
        (∀ b, IsClosed {a | P b a}) → IsClosed {a | ∀ b, P b a} := fun P h => by
      rw [Set.setOf_forall]
      exact isClosed_iInter h
    refine he (fun v (p : ArtinGalois.Pair.Dat k × (Fin m → ℝ)) => v ∉ Sg → _) fun v => ?_
    by_cases hv : v ∈ Sg
    · simp [hv]
    simp only [hv, not_false_iff, true_implies]
    refine IsClosed.inter isClosed_const (he _ fun j => ?_)
    by_cases hj : 0 < j
    swap
    · simp [hj]
    simp only [hj, true_implies]
    refine isClosed_eq ?_ ?_
    · exact (continuous_apply j).comp ((continuous_apply v).comp continuous_fst)
    · have hq : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by
        have : (RamanujanSelberg.q v : ℝ) ≠ 0 := by simp [RamanujanSelberg.q, Ideal.absNorm_eq_zero_iff, v.ne_bot]
        exact_mod_cast this
      refine continuous_finsetSum _ fun a _ => (Continuous.const_cpow ?_ (Or.inl hq)).mul continuous_const
      fun_prop
