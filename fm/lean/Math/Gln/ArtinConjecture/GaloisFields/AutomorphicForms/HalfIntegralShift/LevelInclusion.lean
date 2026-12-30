import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.HeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M]

abbrev LevelFunctionRep₃ (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ : Representation ℂ (GL (Fin L.N) L.K) M) := Rep.of (LevelFunctionsRep L U σ)

section hm
variable {σ σ' σ'' : Representation ℂ (GL (Fin L.N) L.K) M} {U U' U'' : Subgroup (FiniteAdelicGL₁₂ L)}

def InducedCohomologyMap (φ : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U' σ') (i : ℕ) : HcV L U σ i →ₗ[ℂ] HcV L U' σ' i :=
  ((groupCohomology.functor ℂ (GL (Fin L.N) L.K) i).map φ).hom

theorem cohomologyEnd_eq_inducedCohomologyMap (φ : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U σ) (i : ℕ) : CohomologyEndomorphism₃ L U σ φ i = InducedCohomologyMap φ i := rfl

theorem inducedCohomologyMap_comp (a : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U' σ') (b : LevelFunctionRep₃ U' σ' ⟶ LevelFunctionRep₃ U'' σ'') (i : ℕ) (x : HcV L U σ i) :
    InducedCohomologyMap (a ≫ b) i x = InducedCohomologyMap b i (InducedCohomologyMap a i x) := by
  unfold InducedCohomologyMap
  rw [Functor.map_comp, ModuleCat.hom_comp]
  rfl

theorem cohomologyMap_id_apply (i : ℕ) (x : HcV L U σ i) : InducedCohomologyMap (𝟙 (LevelFunctionRep₃ U σ)) i x = x := by
  unfold InducedCohomologyMap
  rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  rfl

theorem inducedCohomologyMap_smul (r : ℂ) (a : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U' σ') (i : ℕ) (x : HcV L U σ i) : InducedCohomologyMap (r • a) i x = r • InducedCohomologyMap a i x := by
  have h1 : (groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map (r • a) =
      r • (groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a := by
    ext n v
    rfl
  change (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map (r • a)) i).hom x =
    r • (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a) i).hom x
  rw [h1]
  have h2 : HomologicalComplex.homologyMap (r • (groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a) i =
      r • HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a) i := by
    have h3 : (HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) i).map
        (r • (groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a) =
        r • (HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) i).map
          ((groupCohomology.cochainsFunctor ℂ (GL (Fin L.N) L.K)).map a) := by ext <;> rfl
    show ShortComplex.homologyMap _ = r • ShortComplex.homologyMap _
    rw [h3, ShortComplex.homologyMap_smul]
    rfl
  rw [h2]; rfl

theorem levelFunctionRep_hom_ext {φ ψ : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U' σ'}
    (h : ∀ (f : LevelFunctions₂ L (R := ℂ) (M := M) U) g, (φ.hom f).1 g = (ψ.hom f).1 g) : φ = ψ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext (h f))))

end hm

variable (σ : Representation ℂ (GL (Fin L.N) L.K) M) {U U' : Subgroup (FiniteAdelicGL₁₂ L)}

def levelFunctionInclusion (le : U' ≤ U) : LevelFunctions₂ L (R := ℂ) (M := M) U →ₗ[ℂ] LevelFunctions₂ L (R := ℂ) (M := M) U' where
  toFun f := ⟨f.1, fun u hu g => f.2 u (le hu) g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def incl (le : U' ≤ U) : LevelFunctionRep₃ U σ ⟶ LevelFunctionRep₃ U' σ :=
  Rep.ofHom ⟨levelFunctionInclusion le, fun _ => LinearMap.ext fun _ => Subtype.ext rfl⟩

theorem incl_apply (le : U' ≤ U) (f : LevelFunctions₂ L (R := ℂ) (M := M) U) : ((incl σ le).hom f).1 = f.1 := rfl

variable {Uw Uw' : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S S' : Set (RamanujanSelberg.Pl L.K)}

theorem quo_fin (hL : Lev L U Uw S) (hL' : Lev L U' Uw' S') :
    (MulAction.orbit U ((1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U')).Finite := by
  obtain ⟨hP, -, -, hoc, -⟩ := hL
  obtain ⟨hP', -, -, hoc', -⟩ := hL'
  obtain ⟨T, hT⟩ : ∃ T : Finset (RamanujanSelberg.Pl L.K), ∀ w ∉ T, Uw w = Uw' w := by
    have h : ∀ᶠ w in cofinite, Uw w = Uw' w := by
      filter_upwards [hP.2, hP'.2] with w h1 h2
      rw [h1, h2]
    exact ⟨(eventually_cofinite.1 h).toFinset, fun w hw => by simpa using hw⟩
  let O : ∀ w, Set (GL' L w ⧸ Uw' w) := fun w => (fun x : GL' L w => (x : GL' L w ⧸ Uw' w)) '' (Uw w : Set (GL' L w))
  have hO : ∀ w, (O w).Finite := fun w => by
    have : DiscreteTopology (GL' L w ⧸ Uw' w) := QuotientGroup.discreteTopology (hoc' w).1
    exact ((hoc w).2.image continuous_quotient_mk').finite_of_discrete
  let F : FiniteAdelicGL₁₂ L ⧸ U' → ∀ w : T, GL' L w.1 ⧸ Uw' w.1 := fun c w => ((at' w.1 c.out : GL' L w.1) : _ ⧸ Uw' w.1)
  have key : ∀ c ∈ MulAction.orbit U ((1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U'), ∃ u ∈ U, ∀ w,
      ((at' w c.out : GL' L w) : _ ⧸ Uw' w) = ((at' w u : GL' L w) : _ ⧸ Uw' w) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U' (u.1 * 1)
    refine ⟨u, u.2, fun w => ?_⟩
    show ((at' w ((u.1 * 1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U').out : GL' L w) : _ ⧸ Uw' w) = _
    rw [hk, mul_one, map_mul, QuotientGroup.mk_mul_of_mem _ ((mem_U hP' k.1).1 k.2 w)]
  refine Set.Finite.of_finite_image (f := F) ((Set.Finite.pi fun w : T => hO w.1).subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩ w -
    obtain ⟨u, hu, h⟩ := key c hc
    exact ⟨_, (mem_U hP u).1 hu w.1, (h w.1).symm⟩
  · intro a ha b hb e
    obtain ⟨u, hu, h⟩ := key a ha
    obtain ⟨u', hu', h'⟩ := key b hb
    rw [← a.out_eq', ← b.out_eq', QuotientGroup.eq, mem_U hP']
    intro w
    rw [map_mul, map_inv, ← QuotientGroup.eq]
    by_cases hw : w ∈ T
    · exact congrFun e ⟨w, hw⟩
    · rw [h w, h' w, QuotientGroup.eq, ← hT w hw]
      exact (Uw w).mul_mem ((Uw w).inv_mem ((mem_U hP u).1 hu w)) ((mem_U hP u').1 hu' w)

variable (hL : Lev L U Uw S) (hL' : Lev L U' Uw' S')

def LevelCosetFinset : Finset (FiniteAdelicGL₁₂ L ⧸ U') := (quo_fin hL hL').toFinset

theorem card_Qs_ne_zero : ((LevelCosetFinset hL hL').card : ℂ) ≠ 0 := by
  have : ((1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U') ∈ LevelCosetFinset hL hL' := (quo_fin hL hL').mem_toFinset.2 (MulAction.mem_orbit_self _)
  exact_mod_cast Finset.card_ne_zero.2 ⟨_, this⟩

theorem out_mem (le : U' ≤ U) {c : FiniteAdelicGL₁₂ L ⧸ U'} (hc : c ∈ LevelCosetFinset hL hL') : c.out ∈ U := by
  obtain ⟨u, rfl⟩ := (quo_fin hL hL').mem_toFinset.1 hc
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U' (u.1 * 1)
  show ((u.1 * 1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U').out ∈ U
  rw [hk, mul_one]; exact U.mul_mem u.2 (le k.2)

theorem sum_left (f : LevelFunctions₂ L (R := ℂ) (M := M) U') {u : FiniteAdelicGL₁₂ L} (hu : u ∈ U) (g : FiniteAdelicGL₁₂ L) :
    ∑ c ∈ LevelCosetFinset hL hL', f.1 (g * u * c.out) = ∑ c ∈ LevelCosetFinset hL hL', f.1 (g * c.out) := by
  have hs : ∀ u : U, ∀ c, c ∈ LevelCosetFinset hL hL' → u • c ∈ LevelCosetFinset hL hL' := fun u c hc => by
    rw [LevelCosetFinset, Set.Finite.mem_toFinset] at hc ⊢
    exact (MulAction.mapsTo_smul_orbit u _) hc
  refine Finset.sum_nbij' (fun c => (⟨u, hu⟩ : U) • c) (fun c => (⟨u, hu⟩ : U)⁻¹ • c) (fun c hc => hs _ c hc)
    (fun c hc => hs _ c hc) (fun c _ => inv_smul_smul _ c) (fun c _ => smul_inv_smul _ c) fun c _ => ?_
  have e : (⟨u, hu⟩ : U) • c = ((u * c.out : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U') := by
    conv_lhs => rw [← c.out_eq']
    rfl
  rw [e, levelFunction_apply_out, ← mul_assoc]

def avL : LevelFunctions₂ L (R := ℂ) (M := M) U' →ₗ[ℂ] LevelFunctions₂ L (R := ℂ) (M := M) U where
  toFun f := ⟨fun g => ((LevelCosetFinset hL hL').card : ℂ)⁻¹ • ∑ c ∈ LevelCosetFinset hL hL', f.1 (g * c.out), fun u hu g => by
    show _ • _ = _ • _
    rw [sum_left hL hL' f hu]⟩
  map_add' f f' := Subtype.ext (funext fun g => by
    simp [Finset.sum_add_distrib, smul_add])
  map_smul' r f := Subtype.ext (funext fun g => by
    simp [← Finset.smul_sum, smul_comm r])

theorem levelAveraging_equivariant (γ : GL (Fin L.N) L.K) (f : LevelFunctions₂ L (R := ℂ) (M := M) U') :
    avL hL hL' (LevelFunctionsRep L U' σ γ f) = LevelFunctionsRep L U σ γ (avL hL hL' f) :=
  Subtype.ext (funext fun g => by
    show ((LevelCosetFinset hL hL').card : ℂ)⁻¹ • ∑ c ∈ LevelCosetFinset hL hL', σ γ (f.1 ((iK L γ)⁻¹ * (g * c.out))) =
      σ γ (((LevelCosetFinset hL hL').card : ℂ)⁻¹ • ∑ c ∈ LevelCosetFinset hL hL', f.1 ((iK L γ)⁻¹ * g * c.out))
    rw [map_smul, map_sum]
    simp only [mul_assoc])

def av : LevelFunctionRep₃ U' σ ⟶ LevelFunctionRep₃ U σ :=
  Rep.ofHom ⟨avL hL hL', fun γ => LinearMap.ext fun f => levelAveraging_equivariant σ hL hL' γ f⟩

theorem levelAveraging_apply (f : LevelFunctions₂ L (R := ℂ) (M := M) U') (g : FiniteAdelicGL₁₂ L) :
    ((av σ hL hL').hom f).1 g = ((LevelCosetFinset hL hL').card : ℂ)⁻¹ • ∑ c ∈ LevelCosetFinset hL hL', f.1 (g * c.out) := rfl

theorem levelInclusion_comp_averaging (le : U' ≤ U) : incl σ le ≫ av σ hL hL' = 𝟙 _ := levelFunctionRep_hom_ext fun f g => by
  show ((av σ hL hL').hom ((incl σ le).hom f)).1 g = f.1 g
  rw [levelAveraging_apply]
  have e : ∑ c ∈ LevelCosetFinset hL hL', ((incl σ le).hom f).1 (g * c.out) = ∑ _c ∈ LevelCosetFinset hL hL', f.1 g := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [incl_apply σ le f]
    exact f.2 _ (out_mem hL hL' le hc) g
  rw [e, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (card_Qs_ne_zero hL hL'), one_smul]

theorem cohomologyMap_average_inclusion (le : U' ≤ U) (i : ℕ) (x : HcV L U σ i) : InducedCohomologyMap (av σ hL hL') i (InducedCohomologyMap (incl σ le) i x) = x := by
  rw [← inducedCohomologyMap_comp, levelInclusion_comp_averaging σ hL hL' le, cohomologyMap_id_apply]

include hL hL' in
theorem cohomologyMap_inclusion_injective (le : U' ≤ U) (i : ℕ) : Function.Injective (InducedCohomologyMap (incl σ le) i) :=
  Function.LeftInverse.injective (cohomologyMap_average_inclusion σ hL hL' le i)

def Nice (U U' : Subgroup (FiniteAdelicGL₁₂ L)) : Prop :=
  U' ≤ U ∧ (∀ u ∈ U, ∀ x ∈ U', u * x * u⁻¹ ∈ U') ∧ ∀ t : FiniteAdelicGL₁₂ L, ∀ u ∈ U, ∃ a ∈ U', ∃ b ∈ U', u * t * u⁻¹ = a * t * b

end ArtinGaloisProofs.HalfIntegralShiftReduction
