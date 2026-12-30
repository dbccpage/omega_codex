import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.AlgebraicPoint
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem valuationSubring_comap_eq_of_dominates {L' K : Type} [Field L'] [Field K] (ι : L' →+* K)
    (U : ValuationSubring L') (V : ValuationSubring K) (hsub : ∀ u ∈ U, ι u ∈ V)
    (hmax : ∀ u ∈ U, U.valuation u < 1 → V.valuation (ι u) < 1) : V.comap ι = U := by
  ext a
  rw [ValuationSubring.mem_comap]
  constructor
  · intro ha
    by_contra hU
    have ha0 : a ≠ 0 := fun h => hU (h ▸ U.zero_mem)
    have h1 : 1 < U.valuation a := by rw [← not_le, U.valuation_le_one_iff]; exact hU
    have h2 : U.valuation a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    have h3 : a⁻¹ ∈ U := (U.valuation_le_one_iff _).1 (le_of_lt h2)
    have h4 := hmax _ h3 h2
    rw [map_inv₀, map_inv₀] at h4
    have h5 := (V.valuation_le_one_iff _).2 ha
    have hpos : 0 < V.valuation (ι a) := by
      rw [zero_lt_iff]; intro e; exact ha0 ((map_eq_zero_iff ι ι.injective).1 ((Valuation.zero_iff _).1 e))
    exact not_lt_of_ge h5 ((inv_lt_one₀ hpos).1 h4)
  · intro ha; exact hsub a ha

theorem existsRationalValuationOver : ExistsRationalValuationOver₂ := by
  intro k L' K _ _ _ _ _ hk hK hL ι X hX
  haveI := hk; haveI := hK
  letI : Algebra L' K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k L' K := IsScalarTower.of_algebraMap_eq (fun c => (ι.commutes c).symm)
  set Y : Finset K := X ∪ X.image (fun x => x⁻¹) with hYdef
  have hY0 : ∀ y ∈ Y, y ≠ 0 := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hX y h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; exact inv_ne_zero (hX x hx)
  have hUInvertiblePart : ∀ y ∈ Y, y⁻¹ ∈ Y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h; rw [inv_inv]; exact Finset.mem_union_left _ hx
  set B := Algebra.adjoin L' (Y : Set K) with hBdef
  obtain ⟨ps, hps⟩ := exists_algHom_adjoin_isAlgebraic (L' := L') Y
  have hyB : ∀ y ∈ Y, y ∈ B := fun y hy => Algebra.subset_adjoin hy
  have hιB : ∀ a : L', ι a ∈ B := fun a => B.algebraMap_mem a
  have hpsι : ∀ a : L', ps ⟨ι a, hιB a⟩ = ι a := fun a => ps.commutes a
  have hps0 : ∀ y (hy : y ∈ Y), ps ⟨y, hyB y hy⟩ ≠ 0 := by
    intro y hy h
    have e : (⟨y, hyB y hy⟩ : B) * ⟨y⁻¹, hyB _ (hUInvertiblePart y hy)⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (hY0 y hy))
    have := congrArg ps e
    rw [map_mul, h, zero_mul, map_one] at this
    exact zero_ne_one this
  have hcof : ∀ᶠ U : HPlace k L' in Filter.cofinite, ∀ y ∈ Y, ∀ (hy : y ∈ Y) (V : ValuationSubring K),
      V.comap ι.toRingHom = U.1 → V.valuation (ps ⟨y, hyB y hy⟩) = 1 := by
    refine (Filter.eventually_all_finset Y).2 fun y hy => ?_
    obtain ⟨p, hp, hpe⟩ := hps ⟨y, hyB y hy⟩
    rw [Polynomial.aeval_def] at hpe
    have h := eventually_cofinite_valuation_root_eq_one hL ι.toRingHom (hps0 y hy) hp hpe
    exact h.mono fun U hU _ V hV => hU V hV
  refine hcof.mono fun U hU => ?_
  have hkU : ∀ c : k, algebraMap k L' c ∈ U.1 := U.2.1
  have hresU : ∀ a ∈ U.1, ∃ c : k, U.1.valuation (a - algebraMap k L' c) < 1 := fun a ha => exists_constant_valuation_sub_lt_one₂ hL U ha
  let SU : Subalgebra k L' := { U.1.toSubring with algebraMap_mem' := hkU }
  obtain ⟨φU, hφU⟩ := exists_algHom_valuation_sub_lt_one U.1 hkU hresU SU.val (fun z => z.2)
  let A1 : Subalgebra k K := SU.map ι
  let e1 : SU ≃ₐ[k] A1 := Subalgebra.equivMapOfInjective SU ι ι.toRingHom.injective
  obtain ⟨V1, hV1a, hV1r⟩ := PadicSections.K.ChevalleyPlaceExtension.chevalleyExtensionOfPlaces_holds k K A1 (φU.comp e1.symm.toAlgHom)
  have hV1u : ∀ u (hu : u ∈ U.1), ι u ∈ V1 ∧ V1.valuation (ι u - algebraMap k K (φU ⟨u, hu⟩)) < 1 := by
    intro u hu
    have h := hV1a (e1 ⟨u, hu⟩)
    have he : e1.symm (e1 ⟨u, hu⟩) = ⟨u, hu⟩ := e1.symm_apply_apply _
    have hc : ((e1 ⟨u, hu⟩ : A1) : K) = ι u := rfl
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_algHom, he, hc] at h
    exact h
  have hvalLtOneMap : ∀ u ∈ U.1, U.1.valuation u < 1 → V1.valuation (ι u) < 1 := by
    intro u hu hlt
    have h0 : φU ⟨u, hu⟩ = 0 := residue_constant_unique U.1 hkU (hφU ⟨u, hu⟩) (by rw [map_zero, sub_zero]; exact hlt)
    have := (hV1u u hu).2
    rw [h0, map_zero, sub_zero] at this; exact this
  have hV1U : V1.comap ι.toRingHom = U.1 :=
    valuationSubring_comap_eq_of_dominates ι.toRingHom U.1 V1 (fun u hu => (hV1u u hu).1) hvalLtOneMap
  have hspecialisationMem : ∀ y (hy : y ∈ Y), ps ⟨y, hyB y hy⟩ ∈ V1 := fun y hy =>
    (V1.valuation_le_one_iff _).1 (le_of_eq (hU y hy hy V1 hV1U))
  have hkV1 : ∀ c : k, algebraMap k K c ∈ V1 := fun c => by
    have := (hV1u (algebraMap k L' c) (hkU c)).1; rwa [AlgHom.commutes] at this
  have hkB : ∀ c : k, algebraMap k K c ∈ B := fun c => by rw [← ι.commutes c]; exact hιB _
  have hpsk : ∀ c : k, ps ⟨algebraMap k K c, hkB c⟩ = algebraMap k K c := fun c => by
    have e : (⟨algebraMap k K c, hkB c⟩ : B) = ⟨ι (algebraMap k L' c), hιB _⟩ := Subtype.ext (ι.commutes c).symm
    rw [e, hpsι, ι.commutes]
  let T : Subalgebra k K :=
    { carrier := {z | ∃ h : z ∈ B, ps ⟨z, h⟩ ∈ V1}
      mul_mem' := fun {a b} ha hb => ⟨B.mul_mem ha.1 hb.1, by
        have e : ps ⟨a * b, B.mul_mem ha.1 hb.1⟩ = ps ⟨a, ha.1⟩ * ps ⟨b, hb.1⟩ := by rw [← map_mul]; rfl
        rw [e]; exact V1.mul_mem _ _ ha.2 hb.2⟩
      add_mem' := fun {a b} ha hb => ⟨B.add_mem ha.1 hb.1, by
        have e : ps ⟨a + b, B.add_mem ha.1 hb.1⟩ = ps ⟨a, ha.1⟩ + ps ⟨b, hb.1⟩ := by rw [← map_add]; rfl
        rw [e]; exact V1.add_mem _ _ ha.2 hb.2⟩
      algebraMap_mem' := fun c => ⟨hkB c, by rw [hpsk]; exact hkV1 c⟩ }
  have hST : (ι.toRingHom '' (U.1 : Set L') ∪ (Y : Set K)) ⊆ T := by
    rintro z (⟨u, hu, rfl⟩ | hz)
    · exact ⟨hιB u, by rw [show ps ⟨ι.toRingHom u, hιB u⟩ = ι u from hpsι u]; exact (hV1u u hu).1⟩
    · exact ⟨hyB z hz, hspecialisationMem z hz⟩
  set BU := Algebra.adjoin k (ι.toRingHom '' (U.1 : Set L') ∪ (Y : Set K)) with hBUdef
  have hBT : BU ≤ T := Algebra.adjoin_le hST
  let ψ : BU →ₐ[k] K :=
    { toFun := fun z => ps ⟨z.1, (hBT z.2).1⟩
      map_one' := ps.map_one
      map_mul' := fun a b => ps.map_mul ⟨a.1, (hBT a.2).1⟩ ⟨b.1, (hBT b.2).1⟩
      map_zero' := ps.map_zero
      map_add' := fun a b => ps.map_add ⟨a.1, (hBT a.2).1⟩ ⟨b.1, (hBT b.2).1⟩
      commutes' := fun c => hpsk c }
  obtain ⟨φ, hφ⟩ := exists_algHom_valuation_sub_lt_one V1 hkV1 hV1r ψ (fun z => (hBT z.2).2)
  obtain ⟨V, hVa, hVr⟩ := PadicSections.K.ChevalleyPlaceExtension.chevalleyExtensionOfPlaces_holds k K BU φ
  have hBUV : ∀ z ∈ BU, z ∈ V := fun z hz => (hVa ⟨z, hz⟩).1
  have hιBU : ∀ u ∈ U.1, ι u ∈ BU := fun u hu => Algebra.subset_adjoin (Or.inl ⟨u, hu, rfl⟩)
  have hYBU : ∀ y ∈ Y, y ∈ BU := fun y hy => Algebra.subset_adjoin (Or.inr hy)
  have hVU : V.comap ι.toRingHom = U.1 := by
    refine valuationSubring_comap_eq_of_dominates ι.toRingHom U.1 V (fun u hu => hBUV _ (hιBU u hu)) (fun u hu hlt => ?_)
    have hψu : ψ ⟨ι u, hιBU u hu⟩ = ι u := hpsι u
    have h0 : φ ⟨ι u, hιBU u hu⟩ = 0 := by
      refine residue_constant_unique V1 hkV1 (hφ ⟨ι u, hιBU u hu⟩) ?_
      rw [hψu, map_zero, sub_zero]; exact hvalLtOneMap u hu hlt
    have := (hVa ⟨ι u, hιBU u hu⟩).2
    rw [h0, map_zero, sub_zero] at this; exact this
  refine ⟨V, ⟨?_, fun c => hBUV _ (BU.algebraMap_mem c), hVr⟩, hVU, ?_⟩
  · intro h
    apply U.2.2
    rw [← hVU, h]
    ext z; simp [ValuationSubring.mem_comap, ValuationSubring.mem_top]
  · intro x hx
    have hxY : x ∈ Y := Finset.mem_union_left _ hx
    have h1 := (V.valuation_le_one_iff _).2 (hBUV _ (hYBU x hxY))
    have h2 := (V.valuation_le_one_iff _).2 (hBUV _ (hYBU _ (hUInvertiblePart x hxY)))
    rw [map_inv₀] at h2
    have hpos : 0 < V.valuation x := by
      rw [zero_lt_iff]; intro e; exact hX x hx ((Valuation.zero_iff _).1 e)
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)
end PadicSections.G.LocalCurveModels
