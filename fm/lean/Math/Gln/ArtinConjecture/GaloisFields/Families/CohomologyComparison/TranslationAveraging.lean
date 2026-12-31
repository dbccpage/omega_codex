import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticeCohomologyEigenspace
open ArtinGalois.Fam

section gen
variable {k G : Type} [CommRing k] [Group G]

def hmap {A B : Rep.{0} k G} (φ : A ⟶ B) (i : ℕ) :
    (groupCohomology A i : ModuleCat k) →ₗ[k] (groupCohomology B i : ModuleCat k) :=
  (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k G).map φ) i).hom

theorem cohomologyMap_comp_apply {A B C : Rep.{0} k G} (φ : A ⟶ B) (ψ : B ⟶ C) (i : ℕ) (x) :
    hmap (φ ≫ ψ) i x = hmap ψ i (hmap φ i x) := by
  unfold hmap
  rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem cohomologyMap_id_apply₂ (A : Rep.{0} k G) (i : ℕ) (x) : hmap (𝟙 A) i x = x := by
  unfold hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rfl

theorem cohomologyMap_sum_smul {A B : Rep.{0} k G} {ι : Type} (φ : A ⟶ B) (s : Finset ι) (a : ι → k) (ψ : ι → (A ⟶ B))
    (h : ∀ v, φ.hom v = ∑ q ∈ s, a q • (ψ q).hom v) (i : ℕ) (x) :
    hmap φ i x = ∑ q ∈ s, a q • hmap (ψ q) i x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((groupCohomology.inhomogeneousCochains A).homologyπ i)).1 inferInstance x
  have nat : ∀ χ : A ⟶ B, hmap χ i ((groupCohomology.inhomogeneousCochains A).homologyπ i z) =
      (groupCohomology.inhomogeneousCochains B).homologyπ i
        (HomologicalComplex.cyclesMap (groupCohomology.cochainsMap (MonoidHom.id G) χ) i z) := fun χ =>
    ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (groupCohomology.cochainsMap (MonoidHom.id G) χ) i) z
  have icyc : ∀ χ : A ⟶ B, (groupCohomology.inhomogeneousCochains B).iCycles i
        (HomologicalComplex.cyclesMap (groupCohomology.cochainsMap (MonoidHom.id G) χ) i z) =
      fun g : Fin i → G => χ.hom ((groupCohomology.inhomogeneousCochains A).iCycles i z g) := fun χ =>
    ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (MonoidHom.id G) χ) i) z
  have e : HomologicalComplex.cyclesMap (groupCohomology.cochainsMap (MonoidHom.id G) φ) i z =
      ∑ q ∈ s, a q • HomologicalComplex.cyclesMap (groupCohomology.cochainsMap (MonoidHom.id G) (ψ q)) i z := by
    apply (ModuleCat.mono_iff_injective ((groupCohomology.inhomogeneousCochains B).iCycles i)).1 inferInstance
    rw [map_sum, icyc]
    funext g
    rw [Finset.sum_apply, h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, icyc]
    rfl
  rw [nat, e, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, nat]
  rfl

theorem exists_comb {A B : Rep.{0} k G} {ι : Type} (s : Finset ι) (a : ι → k) (ψ : ι → (A ⟶ B)) :
    ∃ φ : A ⟶ B, ∀ v, φ.hom v = ∑ q ∈ s, a q • (ψ q).hom v := by
  refine ⟨Rep.ofHom ⟨∑ q ∈ s, a q • (ψ q).hom.toLinearMap, fun g => LinearMap.ext fun v => ?_⟩, fun v => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun q _ =>
      congrArg (a q • ·) (LinearMap.congr_fun ((ψ q).hom.isIntertwining' g) v)
  · show (∑ q ∈ s, a q • (ψ q).hom.toLinearMap) v = _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rfl

theorem exists_lift {A B : Rep.{0} k G} (Φ : A ⟶ B) (hΦ : Function.Injective Φ.hom) (P : B ⟶ B)
    (h : ∀ b, ∃ a, Φ.hom a = P.hom b) : ∃ Ψ : B ⟶ A, ∀ b, Φ.hom (Ψ.hom b) = P.hom b := by
  choose f hf using h
  let l : B →ₗ[k] A :=
    { toFun := f
      map_add' := fun b b' => hΦ (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun r b => hΦ (by rw [map_smul, hf, hf, map_smul]; rfl) }
  refine ⟨Rep.ofHom ⟨l, fun g => LinearMap.ext fun b => hΦ ?_⟩, hf⟩
  show Φ.hom (f (B.ρ g b)) = Φ.hom (A.ρ g (f b))
  rw [hf, Rep.hom_comm_apply, Rep.hom_comm_apply, hf]

end gen

section rt
open ArtinGalois.CohomologicalHeckeSystems
variable {B : Base} {D : Datum B} {R M : Type} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  {U0 U : Subgroup (FiniteAdelicGL₁₁ D)} {σ : Representation R (GL (Fin D.N) D.K) M}

def NormaliserRightTranslation (σ : Representation R (GL (Fin D.N) D.K) M) (u : FiniteAdelicGL₁₁ D) (hu : ∀ v ∈ U0, u⁻¹ * v * u ∈ U0) :
    Rep.of (DiagonalInvariantFunctionsRep D U0 σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U0 σ) :=
  Rep.ofHom ⟨
    { toFun := fun F => ⟨fun g => F.1 (g * u), fun v hv g => by
        show F.1 (g * v * u) = F.1 (g * u)
        have h := F.2 _ (hu v hv) (g * u)
        rw [← h]; congr 1; group⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl },
    fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => by
      show σ γ (F.1 ((iK D γ)⁻¹ * (g * u))) = σ γ (F.1 ((iK D γ)⁻¹ * g * u))
      rw [mul_assoc])⟩

theorem rightTranslation_apply₉ (u : FiniteAdelicGL₁₁ D) (hu : ∀ v ∈ U0, u⁻¹ * v * u ∈ U0) (F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) (g : FiniteAdelicGL₁₁ D) :
    (((NormaliserRightTranslation σ u hu).hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) g = (F : FiniteAdelicGL₁₁ D → M) (g * u) := rfl

theorem FvRep_hom_ext {φ ψ : Rep.of (DiagonalInvariantFunctionsRep D U0 σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U0 σ)}
    (h : ∀ (F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) (g : FiniteAdelicGL₁₁ D), ((φ.hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) g =
      ((ψ.hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) g) : φ = ψ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext (h F))))

theorem eps_of_fun {V : Type} [AddCommGroup V] [Module R V] {ε : FiniteAdelicGL₁₁ D → R} {F : FiniteAdelicGL₁₁ D → V} (hF : F ≠ 0)
    (h0 : ∀ v ∈ U0, ∀ g, F (g * v) = F g) (hU : ∀ u ∈ U, ∀ g, F (g * u) = ε u • F g) (hle : U0 ≤ U) :
    (∀ u ∈ U, ∀ v ∈ U, ε (u * v) = ε u * ε v) ∧ ∀ v ∈ U0, ε v = 1 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hF
  refine ⟨fun u hu v hv => smul_left_injective R hg ?_, fun v hv => smul_left_injective R hg ?_⟩
  · show ε (u * v) • F g = (ε u * ε v) • F g
    rw [← hU _ (mul_mem hu hv), ← mul_assoc, hU v hv, hU u hu, smul_smul, mul_comm]
  · show ε v • F g = (1 : R) • F g
    rw [← hU v (hle hv), h0 v hv, one_smul]

theorem main {A : Rep.{0} R (GL (Fin D.N) D.K)} (Φ : A ⟶ Rep.of (DiagonalInvariantFunctionsRep D U0 σ)) (hΦ : Function.Injective Φ.hom)
    (hle : U0 ≤ U) (hn : ∀ u ∈ U, ∀ x ∈ U0, u * x * u⁻¹ ∈ U0) (ε : FiniteAdelicGL₁₁ D → R) (hne : ∀ u, ε u ≠ 0)
    (himg : ∀ F : LevelInvariantFunctions₂ D (R := R) (M := M) U0, (∃ x, Φ.hom x = F) ↔
      ∀ u ∈ U, ∀ g, (F : FiniteAdelicGL₁₁ D → M) (g * u) = ε u • (F : FiniteAdelicGL₁₁ D → M) g)
    (hfin : (∀ u ∈ U, ∀ v ∈ U, ε (u * v) = ε u * ε v) → Finite (U ⧸ U0.subgroupOf U)) (i : ℕ) :
    Function.Injective (hmap Φ i) ∧ LinearMap.range (hmap Φ i) = TranslationEigenspaceOverRing D U0 U σ ε i := by
  have hu : ∀ u ∈ U, ∀ v ∈ U0, u⁻¹ * v * u ∈ U0 := fun u h v hv => by simpa using hn u⁻¹ (inv_mem h) v hv
  have eig : ∀ (x : A) (u : FiniteAdelicGL₁₁ D), u ∈ U → ∀ g, ((Φ.hom x : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) (g * u) =
      ε u • ((Φ.hom x : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) g := fun x => (himg _).1 ⟨x, rfl⟩
  have avg : (∀ u ∈ U, ∀ v ∈ U, ε (u * v) = ε u * ε v) → (∀ v ∈ U0, ε v = 1) →
      ∃ Ψ : Rep.of (DiagonalInvariantFunctionsRep D U0 σ) ⟶ A, (∀ a, Ψ.hom (Φ.hom a) = a) ∧
        ∀ x : HcV D U0 σ i, x ∈ TranslationEigenspaceOverRing D U0 U σ ε i → hmap (Ψ ≫ Φ) i x = x := by
    intro hm h1
    haveI : Finite (U ⧸ U0.subgroupOf U) := hfin hm
    haveI := Fintype.ofFinite (U ⧸ U0.subgroupOf U)
    let Q := U ⧸ U0.subgroupOf U
    let r : Q → FiniteAdelicGL₁₁ D := fun q => ((Quotient.out q : U) : FiniteAdelicGL₁₁ D)
    have hr : ∀ q, r q ∈ U := fun q => (Quotient.out q : U).2
    have hc : (Fintype.card Q : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    obtain ⟨P, hP⟩ := exists_comb (Finset.univ : Finset Q) (fun q => (Fintype.card Q : R)⁻¹ * (ε (r q))⁻¹)
      (fun q => NormaliserRightTranslation σ (r q) (hu _ (hr q)))
    have hP' : ∀ (F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) g, ((P.hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) g =
        ∑ q : Q, ((Fintype.card Q : R)⁻¹ * (ε (r q))⁻¹) • (F : FiniteAdelicGL₁₁ D → M) (g * r q) := fun F g => by
      rw [hP F]
      simp only [Submodule.coe_sum, Finset.sum_apply]
      rfl
    have hPe : ∀ F : LevelInvariantFunctions₂ D (R := R) (M := M) U0, ∀ u ∈ U, ∀ g, ((P.hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) (g * u) =
        ε u • ((P.hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) g := by
      intro F u huU g
      rw [hP', hP', Finset.smul_sum]
      refine Fintype.sum_equiv (MulAction.toPerm (⟨u, huU⟩ : U)) _ _ fun q => ?_
      rw [MulAction.toPerm_apply]
      set q' := (⟨u, huU⟩ : U) • q
      have hmem : (r q')⁻¹ * (u * r q) ∈ U0 := by
        have : (Quotient.out q' : U)⁻¹ * (⟨u, huU⟩ * Quotient.out q) ∈ U0.subgroupOf U := by
          rw [← QuotientGroup.eq]
          simp only [QuotientGroup.out_eq']
          show q' = _
          conv_lhs => rw [show q' = (⟨u, huU⟩ : U) • q from rfl, ← QuotientGroup.out_eq' q]
          rfl
        exact this
      have hF : (F : FiniteAdelicGL₁₁ D → M) (g * u * r q) = (F : FiniteAdelicGL₁₁ D → M) (g * r q') := by
        rw [← F.2 _ hmem (g * r q')]; congr 1; group
      have he : ε u * ε (r q) = ε (r q') := by
        have h := hm _ (hr q') _ (hle hmem)
        rw [h1 _ hmem, mul_inv_cancel_left, mul_one] at h
        rw [← h, hm _ huU _ (hr q)]
      rw [hF, smul_smul]
      congr 1
      have := hne u
      have := hne (r q)
      rw [← he]; field_simp
    obtain ⟨Ψ, hΨ⟩ := exists_lift Φ hΦ P fun F => (himg _).2 (hPe F)
    refine ⟨Ψ, fun a => hΦ ?_, fun x hx => ?_⟩
    · rw [hΨ]
      refine Subtype.ext (funext fun g => ?_)
      rw [hP']
      rw [Finset.sum_congr rfl (fun q _ => show _ = (Fintype.card Q : R)⁻¹ •
          ((Φ.hom a : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M) g by
        rw [eig a _ (hr q), smul_smul]; congr 1; have := hne (r q); field_simp)]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · have hΨP : Ψ ≫ Φ = P := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext hΨ))
      rw [hΨP, cohomologyMap_sum_smul P _ _ _ hP i x]
      simp only [TranslationEigenspaceOverRing, Submodule.mem_iInf] at hx
      have hx' : ∀ q : Q, hmap (NormaliserRightTranslation σ (r q) (hu _ (hr q))) i x = ε (r q) • x := fun q =>
        sub_eq_zero.1 (hx (r q) (hr q) _ (fun F g => rfl))
      rw [Finset.sum_congr rfl (fun q _ => show _ = (Fintype.card Q : R)⁻¹ • x by
        rw [hx' q, smul_smul]; congr 1; have := hne (r q); field_simp)]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_inv_cancel₀ hc, one_smul]
  constructor
  · by_cases hA : ∀ a : A, a = 0
    · intro x y _
      have h0 : ∀ z, z = (0 : (groupCohomology A i : ModuleCat R)) := fun z => by
        have := cohomologyMap_sum_smul (𝟙 A) (∅ : Finset Unit) (fun _ => 0) (fun _ => 𝟙 A) (fun v => by simpa using hA v) i z
        rw [cohomologyMap_id_apply₂] at this
        simpa using this
      rw [h0 x, h0 y]
    · push_neg at hA
      obtain ⟨a, ha⟩ := hA
      obtain ⟨hm, h1⟩ := eps_of_fun (U0 := U0) (U := U) (F := ((Φ.hom a : LevelInvariantFunctions₂ D (R := R) (M := M) U0) : FiniteAdelicGL₁₁ D → M))
        (fun h => ha (hΦ (by rw [map_zero]; exact Subtype.ext h))) (Φ.hom a : LevelInvariantFunctions₂ D (R := R) (M := M) U0).2 (eig a) hle
      obtain ⟨Ψ, h2, -⟩ := avg hm h1
      have hid : Φ ≫ Ψ = 𝟙 A := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h2))
      intro x y h
      have := congrArg (hmap Ψ i) h
      rwa [← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply, hid, cohomologyMap_id_apply₂, cohomologyMap_id_apply₂] at this
  · refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩
      simp only [TranslationEigenspaceOverRing, Submodule.mem_iInf]
      intro u huU ψ hψ
      have hv : ∀ v : A, (Φ ≫ ψ).hom v = ∑ _q ∈ ({()} : Finset Unit), ε u • Φ.hom v := fun v => by
        rw [Finset.sum_singleton]
        exact Subtype.ext (funext fun g => (hψ _ g).trans (eig v u huU g))
      have := cohomologyMap_sum_smul (Φ ≫ ψ) {()} (fun _ => ε u) (fun _ => Φ) hv i y
      rw [cohomologyMap_comp_apply, Finset.sum_singleton] at this
      exact sub_eq_zero.2 this
    · by_cases h0 : x = 0
      · exact h0 ▸ zero_mem _
      have hx' := hx
      simp only [TranslationEigenspaceOverRing, Submodule.mem_iInf] at hx'
      have E : ∀ u (h : u ∈ U), hmap (NormaliserRightTranslation σ u (hu u h)) i x = ε u • x := fun u h =>
        sub_eq_zero.1 (hx' u h _ (fun F g => rfl))
      have hm : ∀ u ∈ U, ∀ v ∈ U, ε (u * v) = ε u * ε v := fun u h v h' => smul_left_injective R h0 (by
        show ε (u * v) • x = (ε u * ε v) • x
        rw [← E _ (mul_mem h h'), show NormaliserRightTranslation σ (u * v) (hu _ (mul_mem h h')) = NormaliserRightTranslation σ v (hu v h') ≫ NormaliserRightTranslation σ u (hu u h) from
          FvRep_hom_ext fun F g => congrArg (F : FiniteAdelicGL₁₁ D → M) (mul_assoc g u v).symm, cohomologyMap_comp_apply, E v h', map_smul, E u h,
          smul_smul, mul_comm])
      have h1 : ∀ v ∈ U0, ε v = 1 := fun v h => smul_left_injective R h0 (by
        show ε v • x = (1 : R) • x
        rw [← E v (hle h), show NormaliserRightTranslation σ v (hu v (hle h)) = 𝟙 _ from FvRep_hom_ext fun F g => F.2 v h g, cohomologyMap_id_apply₂, one_smul])
      obtain ⟨Ψ, -, h3⟩ := avg hm h1
      exact ⟨hmap Ψ i x, by rw [← cohomologyMap_comp_apply]; exact h3 x hx⟩

end rt
end ArtinGaloisProofs.LatticeCohomologyEigenspace
