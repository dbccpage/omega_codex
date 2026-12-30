import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.LocalResidueStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main

open MvPolynomial
open scoped nonZeroDivisors

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem ge_der_alg {L : Type*} [Field L] [CharZero L] (k0 : Subfield L)
    (δ : Derivation ℤ L L) (hk : ∀ c ∈ k0, δ c = 0) (t : L) (ht : IsAlgebraic k0 t) : δ t = 0 := by
  have : CharZero k0 := (RingHom.charZero_iff (algebraMap k0 L).injective).mpr inferInstance
  have hint := ht.isIntegral
  have hsep : (minpoly k0 t).Separable := (minpoly.irreducible hint).separable
  have hm := minpoly.aeval k0 t
  have hm' := hsep.aeval_derivative_ne_zero hm
  have e := derivation_aeval_of_kills_subfield k0 δ hk t (minpoly k0 t)
  rw [hm, map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hm'

theorem ge_transc {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
    {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (b : Fin (d + 1)) (hb : D' 0 (u y b) ≠ 0) :
    ∀ p : Polynomial K, p ≠ 0 → p.eval₂ (extensionConstHom K d HH) (u y b) ≠ 0 := by
  intro p hp h0
  have : CharZero (GaussCompletion K d) :=
    (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  have : CharZero HH :=
    charZero_of_injective_algebraMap (algebraMap (GaussCompletion K d) HH).injective
  let k0 : Subfield HH := (extensionConstHom K d HH).fieldRange
  apply hb
  refine ge_der_alg k0 (D' 0) ?_ (u y b) ?_
  · rintro _ ⟨c, rfl⟩
    exact extended_derivation_const_eq_zero D' h.1 0 c
  · let ρ : K →+* k0 := (extensionConstHom K d HH).rangeRestrictField
    refine ⟨p.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).mpr hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h0

theorem geometricComponentExists_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (y : Y) :
    ∃ (b : Fin (d + 1)) (i : Fin (d + 1)) (G : Type) (_ : Field G) (_ : Algebra k G)
      (_ : Algebra (RatFunc k) G) (_ : FiniteDimensional (RatFunc k) G)
      (_ : IsScalarTower k (RatFunc k) G) (ι : G →ₐ[k] Ω),
      D' i (u y b) ≠ 0 ∧ presentsGeometricComponent k (fun j => algebraMap HH Ω (u y j)) b G ι := by
  classical
  have := hk
  obtain ⟨b, hb⟩ := D'0_ne h y
  set v : Fin (d + 1) → Ω := fun j => algebraMap HH Ω (u y j) with hv
  set F := IntermediateField.adjoin k (Set.range v) with hF
  have hvF : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  set vb : F := ⟨v b, hvF b⟩ with hvb
  have htrK := ge_transc h y b hb
  have hKΩ' : ∀ p : Polynomial K,
      Polynomial.aeval (v b) p = algebraMap HH Ω (p.eval₂ (extensionConstHom K d HH) (u y b)) := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext c
    simp only [RingHom.coe_comp, Function.comp_apply, hKΩ, hKH]
  have htrk : Transcendental k (v b) := by
    have hK' : Transcendental K (v b) := by
      rintro ⟨p, hp, h0⟩
      rw [hKΩ'] at h0
      exact htrK p hp ((map_eq_zero_iff _ (algebraMap HH Ω).injective).mp h0)
    exact (Algebra.IsAlgebraic.transcendental_iff K k).mp hK'
  have htrF : Transcendental k vb := by
    rintro ⟨p, hp, h0⟩
    apply htrk
    refine ⟨p, hp, ?_⟩
    have e := congrArg F.val h0
    rwa [map_zero, ← Polynomial.aeval_algHom_apply] at e
  let φ0 : Polynomial k →ₐ[k] F := Polynomial.aeval vb
  have hφ0 : (Polynomial k)⁰ ≤ F⁰.comap φ0 := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact htrF ⟨p, nonZeroDivisors.ne_zero hp, h0⟩
  let φ : RatFunc k →ₐ[k] F := RatFunc.liftAlgHom φ0 hφ0
  letI : Algebra (RatFunc k) F := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have hφp : ∀ p : Polynomial k, algebraMap (RatFunc k) F (algebraMap _ _ p) = φ0 p := by
    intro p
    show φ (algebraMap _ _ p) = φ0 p
    have e := RatFunc.liftAlgHom_apply_div φ0 hφ0 p 1
    rw [map_one, div_one, map_one, div_one] at e
    exact e
  have hφX : algebraMap (RatFunc k) F RatFunc.X = vb := by
    rw [← RatFunc.algebraMap_X, hφp]
    simp [φ0]
  have hint : ∀ j, IsIntegral (RatFunc k) (⟨v j, hvF j⟩ : F) := by
    intro j
    obtain ⟨R, hR0, hR⟩ := curveAndResidues_lemma4 hK h y (u y b) (u_mem_F y b) htrK (u y j)
      (u_mem_F y j)
    let ψ : Polynomial K →+* RatFunc k :=
      (algebraMap (Polynomial k) (RatFunc k)).comp (Polynomial.mapRingHom (algebraMap K k))
    have hψ : Function.Injective ψ :=
      (IsFractionRing.injective (Polynomial k) (RatFunc k)).comp
        (Polynomial.map_injective _ (algebraMap K k).injective)
    refine IsAlgebraic.isIntegral ⟨R.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hR0, ?_⟩
    apply F.val.injective
    have key : (F.val : F →+* Ω).comp ((algebraMap (RatFunc k) F).comp ψ) =
        (algebraMap HH Ω).comp (Polynomial.eval₂RingHom (extensionConstHom K d HH) (u y b)) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.coe_comp, Function.comp_apply, ψ, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [hφp]
        simp only [φ0, Polynomial.aeval_C]
        rw [show (F.val : F →+* Ω) (algebraMap k F (algebraMap K k a)) =
          algebraMap k Ω (algebraMap K k a) from F.val.commutes _,
          ← IsScalarTower.algebraMap_apply, hKΩ, hKH]
      · simp only [RingHom.coe_comp, Function.comp_apply, ψ, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [RatFunc.algebraMap_X, hφX]
        rfl
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    erw [key]
    have e := congrArg (algebraMap HH Ω) hR
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at e
    exact e
  obtain ⟨S, hS⟩ : ∃ S : IntermediateField (RatFunc k) F,
      S = IntermediateField.adjoin (RatFunc k) (Set.range (fun j => (⟨v j, hvF j⟩ : F))) :=
    ⟨_, rfl⟩
  have hvS : ∀ j, (⟨v j, hvF j⟩ : F) ∈ S := fun j => by
    rw [hS]; exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have hle : F ≤ (S.restrictScalars k).map F.val := by
    show IntermediateField.adjoin k (Set.range v) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact (IntermediateField.mem_map _).mpr ⟨⟨v j, hvF j⟩, hvS j, rfl⟩
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).mp (hle z.2)
    have hwz' : w = z := Subtype.ext hwz
    subst hwz'
    exact hw
  have hfdS : FiniteDimensional (RatFunc k) S := by
    rw [hS]
    exact IntermediateField.finiteDimensional_adjoin (fun _ hz => by
      obtain ⟨j, rfl⟩ := hz
      exact hint j)
  have hfdT : FiniteDimensional (RatFunc k) (⊤ : IntermediateField (RatFunc k) F) := by
    rw [← htop]; exact hfdS
  have hfd : FiniteDimensional (RatFunc k) F :=
    (IntermediateField.topEquiv (F := RatFunc k) (E := F)).toLinearEquiv.finiteDimensional
  refine ⟨b, 0, F, inferInstance, inferInstance, inferInstance, hfd, inferInstance, F.val, hb,
    ?_, ?_⟩
  · ext z
    simp [hF]
  · rw [hφX]
    rfl

theorem geometricComponentExists_check : geometricComponentExists = type_of% @geometricComponentExists_thm := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
