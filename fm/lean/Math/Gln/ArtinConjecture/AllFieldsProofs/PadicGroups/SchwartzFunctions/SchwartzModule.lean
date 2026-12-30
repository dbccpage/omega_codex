import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.LimitLemma
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.WeightedDefs
set_option autoImplicit false
open scoped Pointwise NumberField
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ]
  {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

variable (M) in
def SchwartzModule.sub (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) : Submodule R (G → M) where
  carrier := {f | Lim.IsSch N T₀ lam f}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => (smul_zero _).symm, IsLocallyConstant.const 0,
    ⟨∅, isCompact_empty, fun _ h => absurd rfl h⟩⟩
  add_mem' {f g} hf hg := by
    obtain ⟨hf1, hf2, hf3, C, hC, hCf⟩ := hf
    obtain ⟨hg1, hg2, hg3, C', hC', hCg⟩ := hg
    refine ⟨fun x n hn => ?_, fun x τ => ?_, hf3.add hg3, C ∪ C', hC.union hC', fun x hx => ?_⟩
    · simp only [Pi.add_apply, hf1 x n hn, hg1 x n hn]
    · simp only [Pi.add_apply, hf2 x τ, hg2 x τ, smul_add]
    · by_cases h : f x = 0
      · have hgx : g x ≠ 0 := fun h' => hx (by simp [h, h'])
        exact Set.mul_subset_mul_right Set.subset_union_right (hCg x hgx)
      · exact Set.mul_subset_mul_right Set.subset_union_left (hCf x h)
  smul_mem' c f hf := by
    obtain ⟨hf1, hf2, hf3, C, hC, hCf⟩ := hf
    refine ⟨fun x n hn => ?_, fun x τ => ?_, hf3.comp (c • ·), C, hC, fun x hx => ?_⟩
    · simp only [Pi.smul_apply, hf1 x n hn]
    · simp only [Pi.smul_apply, hf2 x τ]; exact smul_comm _ _ _
    · exact hCf x fun h => hx (by simp [h])

theorem SchwartzModule.stable (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) (ι : Γ →* G) (γ : Γ) :
    ∀ f ∈ SchwartzModule.sub M N T₀ lam, LinearMap.funLeft R M (fun x => (ι γ)⁻¹ * x) f ∈ SchwartzModule.sub M N T₀ lam := by
  rintro f ⟨hf1, hf2, hf3, C, hC, hCf⟩
  refine ⟨fun x n hn => ?_, fun x τ => ?_, hf3.comp_continuous (continuous_const.mul continuous_id),
    (fun y => ι γ * y) '' C, hC.image (continuous_const.mul continuous_id), fun x hx => ?_⟩
  · simp only [LinearMap.funLeft_apply, ← mul_assoc]; exact hf1 _ n hn
  · simp only [LinearMap.funLeft_apply, ← mul_assoc]; exact hf2 _ τ
  · obtain ⟨c, hc, n, hn, hcn⟩ := Set.mem_mul.1 (hCf _ hx)
    refine Set.mem_mul.2 ⟨ι γ * c, Set.mem_image_of_mem _ hc, n, hn, ?_⟩
    rw [mul_assoc, hcn, mul_inv_cancel_left]

variable (M) in
def SchwartzModule.rho (N T₀ : Subgroup G) (lam : T₀ →* Rˣ) (ι : Γ →* G) : Representation R Γ (SchwartzModule.sub M N T₀ lam) where
  toFun γ := (LinearMap.funLeft R M (fun x => (ι γ)⁻¹ * x)).restrict (SchwartzModule.stable N T₀ lam ι γ)
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply])
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply, mul_assoc])

namespace BorelWeilSchwartzMatch
open NumberField

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

def IsUnipotentAboveP (p : ℕ) (g : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → (ArithmeticGroupCohomology.localComponentGL w g).val.BlockTriangular id ∧ ∀ j, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1)

def IsLevelDiagonalTorus (p b : ℕ) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) (g : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → (ArithmeticGroupCohomology.localComponentGL w g).val.IsDiag ∧
      ∀ j, ∃ y ∈ w.adicCompletionIntegers E, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1 + (p : AdelicSymplecticBasics.Fv E w) ^ b * y) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w)

def BorelWeilMatch {O : Type} [CommRing O] (ι : O →+* ℂ) {T₁ : Subgroup (ArithmeticGroupCohomology.GLa E N)} (lam : T₁ →* Oˣ)
    (wt : (E →+* ℂ) → Fin N → ℤ) (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)) : Prop :=
  ∀ t : T₁, ι ((lam t : Oˣ) : O) =
    ∏ τ, ∏ j : Fin N, ((ext τ).2 ((ArithmeticGroupCohomology.localComponentGL (ext τ).1 (t : ArithmeticGroupCohomology.GLa E N)).val (Fin.rev j) (Fin.rev j))) ^ (-(j : ℤ) - wt τ j)

end BorelWeilSchwartzMatch

def B2Kill : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N →
  ∀ (p b : ℕ) [Fact p.Prime], 0 < b → ∀ (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (Np T₁ : Subgroup (ArithmeticGroupCohomology.GLa E N)), (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] (ι : O →+* ℂ), Function.Injective ι →
  ∀ (lam : T₁ →* Oˣ) (wt : (E →+* ℂ) → Fin N → ℤ)
    (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)),
    (∀ τ, (p : 𝓞 E) ∈ (ext τ).1.asIdeal) → (∀ τ x, (ext τ).2 (algebraMap E (AdelicSymplecticBasics.Fv E (ext τ).1) x) = τ x) →
    (∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers E, ∃ o : O, ι o = (ext τ).2 y) →
    BorelWeilSchwartzMatch.BorelWeilMatch ι lam wt ext →
  ∀ (T : Type) [CommRing T] [Algebra O T] (opO : T → MonoidAlgebra O (ArithmeticGroupCohomology.GLa E N))
    (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)) (S : Finset (AdelicSymplecticBasics.Pl E)) (Tc : Type) [CommRing Tc] [Algebra ℂ Tc] (a : L.Act Tc)
    (β : T →+* Tc), (∀ t, a.op (β t) - MonoidAlgebra.mapRingHom (ArithmeticGroupCohomology.GLa E N) ι (opO t) ∈ L.ideal) →
    ArtinGalois.RCt.IsLevelOutsideGL L S →
  ∀ (θ : Tc →ₐ[ℂ] ℂ) (s : AdelicSymplecticBasics.Pl E → ℕ → Tc) (sO : AdelicSymplecticBasics.Pl E → ℕ → T), (∀ v j, β (sO v j) = s v j) →
    (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) →
    (∃ w : ℝ, IsBalancedOfWeight w N (fun v j => θ (s v j))) →
    (¬ ∃ Pi : AutomorphicRepresentationsGL.Cusp E (Fin N), Pi.Wt wt ∧ ArtinGalois.RCt.LocEig a θ Pi) →
  ∀ k : ℕ, AutomorphicCohomology.cohomologyBottomDegree E N + AutomorphicCohomology.lz E N ≤ k →
    ∃ t : T, θ (β t) ≠ 0 ∧ ∀ (M : Type) [AddCommGroup M] [Module O M] [Finite M]
      (f : Rep.of (SchwartzModule.rho M Np T₁ lam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)) ⟶ Rep.of (SchwartzModule.rho M Np T₁ lam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))),
      (∀ φ x, (f.hom φ).1 x = ArithmeticGroupCohomology.transl M (opO t) φ.1 x) → (groupHomology.functor O (ArithmeticGroupCohomology.GLq E N) k).map f = 0

def SchwartzHomologyFiniteness : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N →
  ∀ (p b : ℕ) [Fact p.Prime], 0 < b → ∀ (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (Np T₁ : Subgroup (ArithmeticGroupCohomology.GLa E N)), (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) →
  ∀ (O : Type) [CommRing O] (lam : T₁ →* Oˣ) (M : Type) [AddCommGroup M] [Module O M] [Finite M] (k : ℕ),
    Finite (groupHomology (Rep.of (SchwartzModule.rho M Np T₁ lam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))) k)

end ArtinAllFieldsProofs.P3_11
