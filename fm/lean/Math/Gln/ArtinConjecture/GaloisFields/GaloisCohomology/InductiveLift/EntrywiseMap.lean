import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstructions.NewtonMethod
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section coch
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (H : Subgroup G) {a : G → X → X} {b : G → Y → Y}
  (φ : X →+ Y)

theorem z1_map (he : ∀ g ∈ H, ∀ x, φ (a g x) = b g (φ x)) {z : G → X} (hz : Z1 H a z) :
    Z1 H b (fun g => φ (z g)) := by
  intro g hg h hh
  simp only [hz g hg h hh, map_add, he g hg]

theorem d1_map (he : ∀ g ∈ H, ∀ x, φ (a g x) = b g (φ x)) (z : G → X) (g : G) (hg : g ∈ H) (h : G) :
    φ (d1 a z g h) = d1 b (fun g => φ (z g)) g h := by
  simp only [d1, map_add, map_sub, he g hg]

theorem z2_map (he : ∀ g ∈ H, ∀ x, φ (a g x) = b g (φ x)) {c : G → G → X} (hc : Z2 H a c) :
    Z2 H b (fun g h => φ (c g h)) := by
  intro g hg h hh k hk
  have := congrArg φ (hc g hg h hh k hk)
  simpa only [map_add, he g hg] using this

theorem oneCochain_factorsThrough_map {Z W : Type} (f : Z → W) {N : Fld} {z : G → Z} (hz : FactorsThroughGalQuotient H N z) :
    FactorsThroughGalQuotient H N (fun g => f (z g)) := fun g hg u hu => by simp only [hz g hg u hu]

theorem twoCochain_factorsThrough_map {N : Fld} {c : G → G → X} (hc : FactorsThroughGalQuotientTwo H N c) : FactorsThroughGalQuotientTwo H N (fun g h => φ (c g h)) :=
  fun g hg h hh u hu u' hu' => by simp only [hc g hg h hh u hu u' hu']

theorem smooth_oneCochain_map {Z W : Type} (f : Z → W) {z : G → Z} (hz : IsLocallyConstantOnSubgroup H z) : IsLocallyConstantOnSubgroup H (fun g => f (z g)) :=
  hz.elim fun N hN => ⟨N, hN.1, oneCochain_factorsThrough_map H f hN.2⟩

theorem unramifiedOutside_oneCochain_map {Z W : Type} (f : Z → W) {F : Fld} {S : Ideal Zb → Prop} {z : G → Z} (hz : C1S F S z) :
    C1S F S (fun g => f (z g)) :=
  hz.elim fun N hN => ⟨N, hN.1, oneCochain_factorsThrough_map _ f hN.2⟩

theorem unramifiedOutside_twoCocycle_map {F : Fld} {S : Ideal Zb → Prop} (he : ∀ g ∈ Gal F, ∀ x, φ (a g x) = b g (φ x))
    {c : G → G → X} (hc : Z2S F S a c) : Z2S F S b (fun g h => φ (c g h)) :=
  ⟨z2_map _ φ he hc.1, hc.2.elim fun N hN => ⟨N, hN.1, twoCochain_factorsThrough_map _ φ hN.2⟩⟩

theorem b2_map (he : ∀ g ∈ H, ∀ x, φ (a g x) = b g (φ x)) {c : G → G → X} (hc : B2 H a c) :
    B2 H b (fun g h => φ (c g h)) := by
  obtain ⟨z, hz, hcz⟩ := hc
  refine ⟨fun g => φ (z g), smooth_oneCochain_map H φ hz, fun g hg h hh => ?_⟩
  show φ (c g h) = _
  rw [hcz g hg h hh, d1_map H φ he z g hg h]

theorem symm_eq (e : X ≃+ Y) (he : ∀ g ∈ H, ∀ x, e (a g x) = b g (e x)) :
    ∀ g ∈ H, ∀ y, e.symm (b g y) = a g (e.symm y) := by
  intro g hg y
  apply e.injective
  rw [he g hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end coch

section mat
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N]

def mapM (f : M →+ N) : Matrix (Fin n) (Fin n) M →+ Matrix (Fin n) (Fin n) N := f.mapMatrix

def entrywiseAddEquiv (f : M ≃+ N) : Matrix (Fin n) (Fin n) M ≃+ Matrix (Fin n) (Fin n) N := f.mapMatrix

theorem entrywiseAddEquiv_apply (f : M ≃+ N) (X : Matrix (Fin n) (Fin n) M) : entrywiseAddEquiv f X = X.map f := rfl
theorem entrywiseAddEquiv_symm_apply (f : M ≃+ N) (X : Matrix (Fin n) (Fin n) N) : (entrywiseAddEquiv f).symm X = X.map f.symm := rfl
end mat
end ArtinGaloisProofs.LiftingIterationStep
