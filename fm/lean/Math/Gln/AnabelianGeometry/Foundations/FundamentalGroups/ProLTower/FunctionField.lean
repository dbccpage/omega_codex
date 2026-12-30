import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.Injective

noncomputable section

namespace PadicSections
namespace G
namespace CompositumFunctionField

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat CompositumOrbitFinite Polynomial

set_option linter.unusedSectionVars false

theorem alg_transfer {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra S B] (f : R →+* S) (g : A →+* B) (hf : Function.Injective f)
    (h : (algebraMap S B).comp f = g.comp (algebraMap R A)) {a : A} (ha : IsAlgebraic R a) :
    IsAlgebraic S (g a) := by
  obtain ⟨P, hP0, hPa⟩ := ha
  refine ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP0, ?_⟩
  rw [aeval_def, eval₂_map, h, ← hom_eval₂, ← aeval_def, hPa, map_zero]

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem algebraMap_finiteField_mem_kSet {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (a : ka) :
    algebraMap K (HE.Cl K) (algebraMap ka K a) ∈ HE.kSet (K := K) p := by
  have : CharP ka p := ⟨fun x => by
    rw [← (algebraMap ka K).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff K p]⟩
  have := Fintype.ofFinite ka
  obtain ⟨n, -, hn⟩ := FiniteField.card ka p
  exact ⟨n, n.pos, by rw [← map_pow, ← map_pow, ← hn, FiniteField.pow_card]⟩

theorem mem_of_mem_constants (X : Cv K) {z : HE.Cl K} (hz : z ∈ HE.kSet (K := K) p) (hz' : z ∈ kF (K := K) p) :
    ((algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) ⟨z, hz'⟩ : CompositumWithConstants₂ p X.F) : HE.Cl K) = z := by
  have := compat p X.F ⟨z, hz'⟩
  rwa [Subfield.algebraMap_ofSubfield, Subfield.coe_subtype] at this

theorem incl_val (X : Cv K) (x : X.F) : ((incl p X.F x : CompositumWithConstants₂ p X.F) : HE.Cl K) = (x : HE.Cl K) := rfl

theorem fg {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : IsFunField ka K) (X : Cv K)
    (hX : FiniteDimensional K X.F) : (⊤ : IntermediateField (kF (K := K) p) (CompositumWithConstants₂ p X.F)).FG := by
  classical
  obtain ⟨t, ht⟩ := hK.1
  let b := Module.finBasis K X.F
  let s : Finset (CompositumWithConstants₂ p X.F) := t.image (fun k => incl p X.F (algebraMap K X.F k)) ∪
    Finset.univ.image (fun i => incl p X.F (b i))
  refine ⟨s, ?_⟩
  rw [eq_top_iff]
  intro y _
  set A := IntermediateField.adjoin (kF (K := K) p) (s : Set (CompositumWithConstants₂ p X.F))
  let A' : Subfield (HE.Cl K) := A.toSubfield.map (CompositumWithConstants₂ p X.F).subtype
  have hkA : ∀ z ∈ HE.kSet (K := K) p, z ∈ A' := by
    intro z hz
    have hz' : z ∈ kF (K := K) p := Subfield.subset_closure hz
    exact Subfield.mem_map.2 ⟨_, A.algebraMap_mem ⟨z, hz'⟩, mem_of_mem_constants X hz hz'⟩
  have hsA : ∀ x : X.F, incl p X.F x ∈ s → (x : HE.Cl K) ∈ A' := fun x hx =>
    Subfield.mem_map.2 ⟨_, IntermediateField.subset_adjoin _ _ hx, incl_val X x⟩
  have hKA : ∀ k : K, algebraMap K (HE.Cl K) k ∈ A' := by
    intro k
    have hk : k ∈ (IntermediateField.adjoin ka (t : Set K)).toSubfield := by rw [ht]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hk
    have hle : Subfield.closure (Set.range (algebraMap ka K) ∪ (t : Set K)) ≤ A'.comap (algebraMap K (HE.Cl K)) := by
      rw [Subfield.closure_le]
      rintro z (⟨a, rfl⟩ | hz)
      · exact hkA _ (algebraMap_finiteField_mem_kSet a)
      · have := hsA (algebraMap K X.F z) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
        rwa [IntermediateField.coe_algebraMap_apply] at this
    exact hle hk
  have hle : CompositumWithConstants₂ p X.F ≤ A' := by
    rw [CompositumWithConstants₂, Subfield.closure_le]
    rintro z (hz | hz)
    · have hz' : (⟨z, hz⟩ : X.F) = ∑ i, (b.repr ⟨z, hz⟩ i) • b i := (b.sum_repr _).symm
      have hz'' : z = ∑ i, algebraMap K (HE.Cl K) (b.repr ⟨z, hz⟩ i) * (b i : HE.Cl K) := by
        conv_lhs => rw [show z = ((⟨z, hz⟩ : X.F) : HE.Cl K) from rfl, hz']
        rw [IntermediateField.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [IntermediateField.coe_smul, Algebra.smul_def]
      rw [SetLike.mem_coe, hz'']
      exact sum_mem fun i _ => mul_mem (hKA _)
        (hsA (b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    · exact hkA z hz
  obtain ⟨y', hy', hyy⟩ := Subfield.mem_map.1 (hle y.2)
  have : y' = y := Subtype.ext hyy
  rw [← this]; exact hy'

end CompositumFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace CompositumFunctionField

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat CompositumOrbitFinite Polynomial

theorem pFun : PFun := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX
  have := charCl (K := K) (p := p)
  have hkF := closureConstants_kF (K := K) p
  have : IsAlgClosed (kF (K := K) p) := by rw [hkF]; infer_instance
  have hrange : ∀ a : CompositumWithConstants₂ p X.F, IsAlgebraic (kF (K := K) p) a →
      a ∈ Set.range (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F)) := by
    intro a ha
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one (kF (K := K) p) a
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral)))
    exact ⟨c, hc⟩
  obtain ⟨x0, htr0, halg0⟩ := hK.2.1
  set x : CompositumWithConstants₂ p X.F := incl p X.F (algebraMap K X.F x0) with hxdef
  refine ⟨fg hK X hX, ⟨x, ?_, ?_⟩, hrange⟩
  · intro hxa
    obtain ⟨c, hc⟩ := hrange x hxa
    have hcv : (c : HE.Cl K) = algebraMap K (HE.Cl K) x0 := by
      have h1 := compat p X.F c
      rw [Subfield.algebraMap_ofSubfield, Subfield.coe_subtype, hc, hxdef, incl_val,
        IntermediateField.coe_algebraMap_apply] at h1
      exact h1.symm
    have hck : (c : HE.Cl K) ∈ HE.kSet (K := K) p := by
      have h2 : (c : HE.Cl K) ∈ ConstantSubfieldAlgClosed.kSub (F := K) p := (SetLike.ext_iff.1 hkF _).1 c.2
      exact h2
    obtain ⟨m, hm, hcm⟩ := hck
    rw [hcv, ← map_pow] at hcm
    have hx0 : x0 ^ p ^ m = x0 := (algebraMap K (HE.Cl K)).injective hcm
    apply htr0
    refine ⟨Polynomial.X ^ p ^ m - Polynomial.X,
      FiniteField.X_pow_card_pow_sub_X_ne_zero ka (by omega) (Fact.out : p.Prime).one_lt, ?_⟩
    simp [hx0]
  · set A := IntermediateField.adjoin (kF (K := K) p) {x}
    set C := algebraicClosure A (CompositumWithConstants₂ p X.F)
    have hQ : ∀ c ∈ IntermediateField.adjoin ka ({x0} : Set K), incl p X.F (algebraMap K X.F c) ∈ A := by
      let Q : IntermediateField ka K :=
        { (A.toSubfield).comap ((incl p X.F).comp (algebraMap K X.F)) with
          algebraMap_mem' := fun a => by
            change incl p X.F (algebraMap K X.F (algebraMap ka K a)) ∈ A
            have hz := algebraMap_finiteField_mem_kSet (K := K) (p := p) a
            have hz' : algebraMap K (HE.Cl K) (algebraMap ka K a) ∈ kF (K := K) p := Subfield.subset_closure hz
            have e : incl p X.F (algebraMap K X.F (algebraMap ka K a)) =
                algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) ⟨_, hz'⟩ := by
              apply Subtype.ext
              rw [mem_of_mem_constants X hz hz', incl_val, IntermediateField.coe_algebraMap_apply]
            rw [e]; exact A.algebraMap_mem _ }
      have hle : IntermediateField.adjoin ka ({x0} : Set K) ≤ Q := by
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact IntermediateField.mem_adjoin_simple_self (kF (K := K) p) x
      exact fun c hc => hle hc
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin ka ({x0} : Set K)) X.F :=
      Algebra.IsAlgebraic.trans (IntermediateField.adjoin ka ({x0} : Set K)) K X.F
    let f : IntermediateField.adjoin ka ({x0} : Set K) →+* A :=
      (((incl p X.F).comp (algebraMap K X.F)).comp (algebraMap (IntermediateField.adjoin ka ({x0} : Set K)) K)).codRestrict A
        (fun c => hQ c c.2)
    have hfg : (algebraMap A (CompositumWithConstants₂ p X.F)).comp f = (incl p X.F).comp (algebraMap (IntermediateField.adjoin ka ({x0} : Set K)) X.F) :=
      RingHom.ext fun c => rfl
    have hC : ∀ y : CompositumWithConstants₂ p X.F, y ∈ C := by
      let C' : Subfield (HE.Cl K) := C.toSubfield.map (CompositumWithConstants₂ p X.F).subtype
      have hle : CompositumWithConstants₂ p X.F ≤ C' := by
        rw [CompositumWithConstants₂, Subfield.closure_le]
        rintro z (hz | hz)
        · have h1 := alg_transfer f (incl p X.F) f.injective hfg
            (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin ka ({x0} : Set K)) (⟨z, hz⟩ : X.F))
          exact Subfield.mem_map.2 ⟨_, (mem_algebraicClosure_iff).2 h1, incl_val X ⟨z, hz⟩⟩
        · have hz' : z ∈ kF (K := K) p := Subfield.subset_closure hz
          let a : A := ⟨algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) ⟨z, hz'⟩, A.algebraMap_mem _⟩
          exact Subfield.mem_map.2 ⟨_, (mem_algebraicClosure_iff).2
            (isAlgebraic_algebraMap (R := A) (A := CompositumWithConstants₂ p X.F) a), mem_of_mem_constants X hz hz'⟩
      intro y
      obtain ⟨y', hy', hyy⟩ := Subfield.mem_map.1 (hle y.2)
      have : y' = y := Subtype.ext hyy
      rw [← this]; exact hy'
    exact ⟨fun y => (mem_algebraicClosure_iff).1 (hC y)⟩

end CompositumFunctionField
end G
end PadicSections
