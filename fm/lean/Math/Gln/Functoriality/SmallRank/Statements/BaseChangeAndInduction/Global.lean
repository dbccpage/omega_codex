import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
def pull {x y : Pt} (f : y.K →+* x.K) (a : Cl x) : Cl y :=
  cl (⟨a.out.2.Y, a.out.2.π.comp (Matrix.GeneralLinearGroup.map f)⟩ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a.out.1) y.v))
def UnrS {x : Pt} (S : Multiset (Cl x)) : Prop := ∀ a ∈ S, ∃ z, a = ch (nu x z)
variable {k k' : Fld} [NumberField k] [NumberField k']
def lch (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : Chr (ptV k v) := χ.loc v
def UH (χ : Hecke k) : Prop := ∀ a, ‖(χ.χ a : ℂ)‖ = 1
def cjI (σ : k ≃+* k) (A : Isob k) : Isob k := A.map fun π => cf (π.f.cj σ) π.2
def ipI (A B : Isob k) : ℕ := (A.map fun a => B.count a).sum
def pE (A : Isob k) (φ : k →+* ℂ) : Multiset (ℤ × ℂ) := A.bind fun π => π.f.parameterAtEmbedding φ
def ov (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : Finset (AutomorphicTensorProduct.Pl k') := letI := (incl h).toAlgebra; placesOver₃ k' v
def cN (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} (w : AutomorphicTensorProduct.Pl k') (χ : Chr (ptV k v)) : Chr (ptV k' w) :=
  χ.comp (LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h)
def IsLocalCharacterBaseChange (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (S : Multiset (Cl (ptV k v))) (S' : Multiset (Cl (ptV k' w))) : Prop :=
  ∃ X : Multiset (Chr (ptV k v)), (∀ χ ∈ X, Continuous χ) ∧ S = X.map ch ∧ S' = X.map fun χ => ch (cN h w χ)
def orb (σ : k ≃+* k) (d : ℕ) (B : Isob k) : Isob k := ∑ j ∈ Finset.range d, cjI (σ ^ j) B
def twistOrbitSum (η : Hecke k) (d : ℕ) (A : Isob k) : Isob k := ∑ j ∈ Finset.range d, twI (η.pow j) A
def IsSplitCompletionIso (f : k →+* k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') (e : (ptV k v).K ≃+* (ptV k' w).K) : Prop :=
  WeilDeligneTheory.F.Ex f (v := v) (w := w) e.toRingHom
def IsExactAtSplitPlaces (h : k ≤ k') (A : Isob k) (A' : Isob k') : Prop := ∀ v w e, IsSplitCompletionIso (incl h) v w e →
  isobaricSupport A' w = (isobaricSupport A v).map (pull e.symm.toRingHom)
def ExactInductionAtSplit (h : k ≤ k') (B : Isob k') (A : Isob k) : Prop := ∀ v (p : ∀ w, Cl (ptV k' w) → Cl (ptV k v)),
  (∀ w ∈ ov h v, ∃ e, IsSplitCompletionIso (incl h) v w e ∧ p w = pull e.toRingHom) → isobaricSupport A v = ∑ w ∈ ov h v, (isobaricSupport B w).map (p w)
structure UnitaryCuspFormPair (k : Fld) where
  K : Fld
  [nf : NumberField K]
  le : k ≤ K
  a : CF K
  b : CF K
  ua : a.f.Unitary
  ub : b.f.Unitary
attribute [instance] UnitaryCuspFormPair.nf
def UnitaryCuspFormPair.eul (p : UnitaryCuspFormPair k) (v : AutomorphicTensorProduct.Pl k) : Polynomial ℂ :=
  ∏ w ∈ ov p.le v, Polynomial.expand ℂ (fd p.le w) (eulerPolynomial₂ (tens (sat (p.a.f.loc w)) (sat (p.b.f.loc w))))
def UnitaryCuspFormPair.gam (p : UnitaryCuspFormPair k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (s : ℂ) : ℂ :=
  ∏ w ∈ ov p.le v, BaseChangeAndInduction.gam (localComponentClass p.a.f w) (tw (cN p.le w χ) (localComponentClass p.b.f w)) (ψv w) s
def UnitaryCuspFormPair.Inf (p : UnitaryCuspFormPair k) (χ : Hecke k) (x y : ℂ → ℂ) : Prop := RankinSelbergTheory.Gam p.a.f (p.b.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm p.le χ)) x y
def UnitaryCuspFormPair.Pole (p : UnitaryCuspFormPair k) : Prop := dualI {p.a} = {p.b}
def ForallCuspPairFamilies (P : ∀ (k : Fld) [NumberField k] (I J : Type) [Fintype I] [Fintype J], (I → UnitaryCuspFormPair k) → (J → UnitaryCuspFormPair k) → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] (I J : Type) [Fintype I] [Fintype J] (p : I → UnitaryCuspFormPair k) (q : J → UnitaryCuspFormPair k),
    (∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v) → P k I J p q
def GammaComparisonOverExtensions : Prop := ForallCuspPairFamilies fun k _ I J _ _ p q => ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧
  (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (fun s => ∏ i, (p i).gam v χ s) fun s => c v * ∏ j, (q j).gam v χ s) ∧
  ∀ (χ : Hecke k) (x y : I → ℂ → ℂ) (x' y' : J → ℂ → ℂ), UH χ → (∀ i, (p i).Inf χ (x i) (y i)) → (∀ j, (q j).Inf χ (x' j) (y' j)) →
    ∀ s, (∏ᶠ v, c v) * (∏ i, x i s) * ∏ j, y' j s = (∏ j, x' j s) * ∏ i, y i s
def PoleOrderAtOneComparison : Prop := ForallCuspPairFamilies fun _ _ _ _ _ _ p q =>
  (Finset.univ.filter fun i => (p i).Pole).card = (Finset.univ.filter fun j => (q j).Pole).card
def IsobaricUnitarityCriterion : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k) (J : Type) [Fintype J] (q : J → UnitaryCuspFormPair k),
  (∀ᶠ v in cofinite, eulerPolynomial₂ (tens (satI A v) ((satI A v).map (starRingEnd ℂ))) = ∏ j, (q j).eul v) →
  (∀ᶠ v in cofinite, ‖(satI A v).prod‖ = 1) → AutomorphicTensorProduct.Unit A
def UnitaryIsobaricStrongMultiplicityOne : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B →
  (∀ᶠ v in cofinite, satI A v = satI B v) → A = B
def Glob : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k), 0 < n →
  (π.loc v).Good ∧ Generic (π.loc v) (ψv v) ∧ GoodPsi (ptV k v) (ψv v) ∧ dm (localComponentClass π v) = n ∧ IsGenericClass (ψv v) (localComponentClass π v) ∧
  localComponentClass π.dual v = mirrorClass (localComponentClass π v) ∧ (∀ z : ℂ, localComponentClass (π.twAbs z) v = tw (nu _ z) (localComponentClass π v)) ∧
  (∀ η : Hecke k, localComponentClass (π.tw η) v = tw (lch η v) (localComponentClass π v) ∧ (UH η → π.Unitary → (π.tw η).Unitary)) ∧
  (∀ (σ : k ≃+* k), (∃ e, IsSplitCompletionIso σ.toRingHom (below σ.toRingHom v) v e) ∧ ∀ u e, IsSplitCompletionIso σ.toRingHom u v e →
    localComponentClass (π.cj σ) u = pull e.toRingHom (localComponentClass π v)) ∧
  ((π.loc v).Sph → (∃ α, HeckeM (π.loc v) α ∧ sat (π.loc v) = ms α) ∧ ∃ Z : Multiset ℂ,
    sat (π.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ supp (localComponentClass π v) = Z.map fun z => ch (nu _ z)) ∧
  (∀ Z : Multiset ℂ, supp (localComponentClass π v) = (Z.map fun z => ch (nu _ z)) → (∀ z ∈ Z, ∀ z' ∈ Z, |(z - z').re| < 1) →
    (π.loc v).Sph ∧ sat (π.loc v) = Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧
  (UnrS (supp (localComponentClass π v)) ↔ Fixes (π.loc v) (Iw v n)) ∧ ∀ᶠ u in cofinite, (π.loc u).Sph
def LocalExponentBounds : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k), 0 < n → π.Unitary →
  ((π.loc v).Sph → (∀ α ∈ sat (π.loc v), ‖α‖ ^ 2 < SymplecticTransfer.qv v ∧ ‖α⁻¹‖ ^ 2 < SymplecticTransfer.qv v) ∧
    (sat (π.loc v)).map (starRingEnd ℂ) = (sat (π.loc v)).map (·⁻¹)) ∧
  (∀ (m : ℕ) (π' : Cusp k (Fin m)) P Pd ε, 0 < m → π'.Unitary → HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (ψv v) P Pd ε →
    ∀ s : ℂ, 1 ≤ s.re → evq v P s ≠ 0 ∧ evq v Pd s ≠ 0) ∧
  ∀ (χ : Chr (ptV k v)) P Pd ε, Continuous χ → (∀ a, ‖(χ a : ℂ)‖ = 1) → HasPairLAndEpsilonFactors (π.loc v) (LocalCoefficients.chr (ptV k v) χ) (ψv v) P Pd ε →
    ∀ s : ℂ, 1 / 2 ≤ s.re → evq v P s ≠ 0 ∧ evq v Pd s ≠ 0
def WeakLiftFormalProperties : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (A B : Isob k) (A' B' : Isob k'),
  (IsWeakAutomorphicInduction h A' A → (IsWeakAutomorphicInduction h B' B → IsWeakAutomorphicInduction h (A' + B') (A + B)) ∧ rank A = rank A' * k.relfinrank k' ∧ IsWeakAutomorphicInduction h (dualI A') (dualI A) ∧
    (∀ η : Hecke k, IsWeakAutomorphicInduction h (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) A') (twI η A)) ∧
    ∀ (c : k ≃+* k) (c' : k' ≃+* k'), (∀ a, c' (incl h a) = incl h (c a)) → IsWeakAutomorphicInduction h (cjI c' A') (cjI c A)) ∧
  (WBC h A A' → (WBC h B B' → WBC h (A + B) (A' + B')) ∧ rank A' = rank A ∧ WBC h (dualI A) (dualI A') ∧
    (∀ η : Hecke k, WBC h (twI η A) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) A')) ∧
    (∀ (c : k ≃+* k) (c' : k' ≃+* k'), (∀ a, c' (incl h a) = incl h (c a)) → WBC h (cjI c A) (cjI c' A')) ∧
    ∀ (k'' : Fld) [NumberField k''] (h' : k' ≤ k'') (A'' : Isob k''), WBC h' A' A'' → WBC (h.trans h') A A'')
def Cyc (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → Prop) : Prop :=
  ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η (C : CycExt k k' d s σ η), d.Prime → P k k' d s σ η C
def P1 : Prop := Cyc fun k k' _ _ d _ σ η C => ∀ (A B : Isob k) (A' B' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A' →
  AutomorphicTensorProduct.Unit B' → (WBC C.le A A' → cjI σ A' = A' ∧ WBC C.le (twI η A) A' ∧
    (WBC C.le B B' → ipI A' B' = ipI A (twistOrbitSum η d B)) ∧ (WBC C.le B A' → twistOrbitSum η d A = twistOrbitSum η d B) ∧ IsWeakAutomorphicInduction C.le A' (twistOrbitSum η d A)) ∧
  (IsWeakAutomorphicInduction C.le A' A ↔ WBC C.le A (orb σ d A') ∧ twI η A = A) ∧
  (IsWeakAutomorphicInduction C.le A' A → (WBC C.le B B' → ipI A B = ipI A' B') ∧ (IsWeakAutomorphicInduction C.le B' B → ipI A B = ipI A' (orb σ d B')))
def WeakLiftNonSplitProperties : Prop := Cyc fun k k' _ _ d _ σ η C => ∀ (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), ov C.le v = {w} →
  (∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' →
    (PS (isobaricSupport A v) → IsLocalCharacterBaseChange C.le (isobaricSupport A v) (isobaricSupport A' w)) ∧
    ((∀ a ∈ isobaricSupport A' w, ∃ χ : Chr (ptV k v), Continuous χ ∧ a = ch (cN C.le w χ)) → PS (isobaricSupport A v)) ∧
    ∀ (B : Isob k) (B' : Isob k') (χ : Chr (ptV k v)), AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit B' → Continuous χ → WBC C.le B B' →
      ip (isobaricSupport A' w) ((isobaricSupport B' w).map (tw (cN C.le w χ))) =
        ∑ j ∈ Finset.range d, ip (isobaricSupport A v) ((isobaricSupport B v).map (tw (χ * lch η v ^ j))) ∧
      (isobaricSupport B v = (isobaricSupport A v).map (tw χ) → isobaricSupport B' w = (isobaricSupport A' w).map (tw (cN C.le w χ))) ∧
      (isobaricSupport B' w = (isobaricSupport A' w).map (tw (cN C.le w χ)) → isobaricSupport (twistOrbitSum η d B) v = (isobaricSupport (twistOrbitSum η d A) v).map (tw χ))) ∧
  ∀ (B : Isob k') (A : Isob k), AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction C.le B A →
    (∀ X : Multiset (Chr (ptV k v)), (∀ χ ∈ X, Continuous χ) → isobaricSupport B w = X.map (fun χ => ch (cN C.le w χ)) →
      isobaricSupport A v = X.bind fun χ => (Finset.range d).val.map fun j => ch (χ * lch η v ^ j)) ∧
    (∀ (T : Isob k) (T' : Isob k') (χ : Chr (ptV k v)), AutomorphicTensorProduct.Unit T → AutomorphicTensorProduct.Unit T' → Continuous χ → WBC C.le T T' →
      ip (isobaricSupport A v) ((isobaricSupport T v).map (tw χ)) = ip (isobaricSupport B w) ((isobaricSupport T' w).map (tw (cN C.le w χ)))) ∧
    (∀ (B₁ : Isob k') (A₁ : Isob k) (χ : Chr (ptV k v)), AutomorphicTensorProduct.Unit B₁ → AutomorphicTensorProduct.Unit A₁ → Continuous χ → IsWeakAutomorphicInduction C.le B₁ A₁ →
      isobaricSupport B₁ w = (isobaricSupport B w).map (tw (cN C.le w χ)) → isobaricSupport A₁ v = (isobaricSupport A v).map (tw χ)) ∧
    ∀ b, isobaricSupport B w = {b} → isobaricSupport (cjI σ B) w ≠ {b} → ∃ a, isobaricSupport A v = {a} ∧ tw (lch η v) a = a
def Arch : Prop := (∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (π π' : Cusp k (Fin n)), 0 < n → π.Unitary →
    π'.Unitary → ((∀ φ, π.parameterAtEmbedding φ = π'.parameterAtEmbedding φ) ↔ RankinSelbergTheory.SameInf π π') ∧ ((∀ φ, π.inf φ = π'.inf φ) → RankinSelbergTheory.SameInf π π') ∧
    ∀ φ, π.inf φ = pz (π.parameterAtEmbedding φ)) ∧
  Cyc fun k k' _ _ _ _ _ _ C => IsCMField k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' →
    ∀ φ, pE A' φ = pE A (φ.comp (incl C.le))
end BaseChangeAndInduction
end
end
section
open Polynomial
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicTensorProduct
theorem eulerPoly_add_eq_mul (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by
  simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
theorem eulerPoly_zero_eq_one : eulerPolynomial₂ 0 = 1 := by simp [eulerPolynomial₂]
theorem eulerPoly_bind₃ {ι : Type*} (A : Multiset ι) (F : ι → Multiset ℂ) : eulerPolynomial₂ (A.bind F) = (A.map fun i => eulerPolynomial₂ (F i)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [eulerPoly_zero_eq_one]
  | cons a A ih => simp [Multiset.cons_bind, eulerPoly_add_eq_mul, ih]
theorem eulerPoly_map_mul₂ (s : Multiset ℂ) (b : ℂ) : eulerPolynomial₂ (s.map (· * b)) = (eulerPolynomial₂ s).comp (C b * X) := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih =>
    simp only [eulerPolynomial₂, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map] at ih ⊢
    rw [mul_comp, ih]; congr 1; simp [C_mul]; ring
theorem tens_comm (s β : Multiset ℂ) : tens s β = β.bind fun b => s.map (· * b) := by
  unfold tens
  rw [Multiset.bind_map_comm]  
theorem eulerPoly_tensor_eq_prod_comp₂ (s β : Multiset ℂ) : eulerPolynomial₂ (tens s β) = (β.map fun b => (eulerPolynomial₂ s).comp (C b * X)).prod := by
  rw [tens_comm, eulerPoly_bind₃]; simp [eulerPoly_map_mul₂]
theorem expand_comp (f : ℕ) (q : ℂ[X]) (b : ℂ) :
    (expand ℂ f q).comp (C b * X) = expand ℂ f (q.comp (C (b ^ f) * X)) := by
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc, comp_assoc]
  congr 1; simp [mul_pow, C_pow]
theorem prod_comp_expand_eulerPoly (f : ℕ) (t β : Multiset ℂ) : (β.map fun b => (expand ℂ f (eulerPolynomial₂ t)).comp (C b * X)).prod =
    expand ℂ f (eulerPolynomial₂ (tens t (β.map (· ^ f)))) := by
  rw [eulerPoly_tensor_eq_prod_comp₂, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro b _; simp [expand_comp]
theorem eulerPoly_tensor_eq_prod_expand {ι : Type*} (F : Finset ι) (f : ι → ℕ) (s : Multiset ℂ) (t : ι → Multiset ℂ) (β : Multiset ℂ)
    (e : eulerPolynomial₂ s = ∏ w ∈ F, expand ℂ (f w) (eulerPolynomial₂ (t w))) :
    eulerPolynomial₂ (tens s β) = ∏ w ∈ F, expand ℂ (f w) (eulerPolynomial₂ (tens (t w) (β.map (· ^ f w)))) := by
  rw [eulerPoly_tensor_eq_prod_comp₂, e]
  have h1 : ∀ b : ℂ, (∏ w ∈ F, expand ℂ (f w) (eulerPolynomial₂ (t w))).comp (C b * X) =
      ∏ w ∈ F, (expand ℂ (f w) (eulerPolynomial₂ (t w))).comp (C b * X) := fun b => Polynomial.prod_comp _ _ _
  simp_rw [h1, ← prod_comp_expand_eulerPoly]
  simp_rw [Finset.prod_eq_multiset_prod]
  rw [Multiset.prod_map_prod_map]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def G1I [Fact AutomorphicRepresentationsGL.CharCusp] : Prop := Cyc fun k k' _ _ _ _ _ _ C => ∀ (τ : CF k') (A : Isob k), τ.f.Unitary → AutomorphicTensorProduct.Unit A →
  IsWeakAutomorphicInduction C.le {τ} A → ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧
  (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov C.le v, gam (localComponentClass τ.f w) (ch (cN C.le w χ)) (ψv w) s)
     fun s => c v * (A.map fun π => gam (localComponentClass π.f v) (ch χ) (ψv v) s).prod) ∧
  ∀ (χ : Hecke k) (x y : ℂ → ℂ) (x' y' : CF k → ℂ → ℂ), UH χ →
    RankinSelbergTheory.Gam τ.f ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ)) x y →
    (∀ π ∈ A, RankinSelbergTheory.Gam π.f ((Hecke.one k).cusp.tw χ) (x' π) (y' π)) →
    ∀ s, (∏ᶠ v, c v) * x s * (A.map fun π => y' π s).prod = (A.map fun π => x' π s).prod * y s
def G1B [Fact AutomorphicRepresentationsGL.CharCusp] : Prop := Cyc fun k k' _ _ d _ _ η C => ∀ (a : CF k) (T : CF k'), a.f.Unitary → T.f.Unitary →
  WBC C.le {a} {T} → ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧
  (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov C.le v, gam (localComponentClass T.f w) (ch (cN C.le w χ)) (ψv w) s)
     fun s => c v * ∏ j ∈ Finset.range d, gam (localComponentClass a.f v) (ch (χ * lch η v ^ j)) (ψv v) s) ∧
  ∀ (χ : Hecke k) (x y : ℂ → ℂ) (x' y' : ℕ → ℂ → ℂ), UH χ →
    RankinSelbergTheory.Gam T.f ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le χ)) x y →
    (∀ j < d, RankinSelbergTheory.Gam (a.f.tw (η.pow j)) ((Hecke.one k).cusp.tw χ) (x' j) (y' j)) →
    ∀ s, (∏ᶠ v, c v) * x s * ∏ j ∈ Finset.range d, y' j s = (∏ j ∈ Finset.range d, x' j s) * y s
def G1L : Prop := Cyc fun k k' _ _ _ _ _ _ C => ∀ (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), ov C.le v = {w} → ∀ (τ : CF k') (A : Isob k) (c : ℂ),
  τ.f.Unitary → AutomorphicTensorProduct.Unit A → (∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (fun s => gam (localComponentClass τ.f w) (ch (cN C.le w χ)) (ψv w) s)
     fun s => c * (A.map fun π => gam (localComponentClass π.f v) (ch χ) (ψv v) s).prod) →
  ∀ (χ : Chr (ptV k v)) (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) (Q Qd : CF k → Polynomial ℂ) (ε' : CF k → ℂ → ℂ), Continuous χ →
    HasPairLAndEpsilonFactors (τ.f.loc w) (LocalCoefficients.chr (ptV k' w) (cN C.le w χ)) (ψv w) P Pd ε →
    (∀ π ∈ A, HasPairLAndEpsilonFactors (π.f.loc v) (LocalCoefficients.chr (ptV k v) χ) (ψv v) (Q π) (Qd π) (ε' π)) →
    (∀ s, evq w P s = (A.map fun π => evq v (Q π) s).prod) ∧ (∀ s, evq w Pd s = (A.map fun π => evq v (Qd π) s).prod) ∧
    ∀ s, ε s = c * (A.map fun π => ε' π s).prod
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem cont_of_ker {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {A : Type*} [Group A]
    [TopologicalSpace A] (f : H →* A) (ho : IsOpen {g | f g = 1}) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hn : {h | f (g⁻¹ * h) = 1} ∈ 𝓝 g :=
    (ho.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)
  have : ∀ᶠ h in 𝓝 g, f g = f h := by
    filter_upwards [hn] with h hh
    rw [map_mul, map_inv] at hh; exact inv_mul_eq_one.1 hh
  exact (tendsto_const_nhds (x := f g)).congr' this
theorem isUnitaryHeckeCharacter_of_cyclic {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s σ η} (C : CycExt k k' d s σ η) (d0 : d ≠ 0) :
    UH η := by
  obtain ⟨χ, hk, ha⟩ := C.eta
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have o : IsOpen (Gal k' : Set G) := IntermediateField.fixingSubgroup_isOpen k'
  have hc : Continuous χ := cont_of_ker χ (by
    have : {g : Gal k | χ g = 1} = Subtype.val ⁻¹' (Gal k' : Set G) := by ext g; simp [hk]
    rw [this]; exact o.preimage continuous_subtype_val)
  have hd : ∀ g : Gal k, χ g ^ d = 1 := fun g => by
    rw [← map_pow, hk, ← hξ, map_pow]
    obtain ⟨x, hx⟩ : ∃ x : ZMod d, ξ g = Multiplicative.ofAdd x := ⟨Multiplicative.toAdd (ξ g), rfl⟩
    rw [hx, ← ofAdd_nsmul, nsmul_eq_mul]; simp
  intro a
  obtain ⟨g, e⟩ := WeilDeligneTheory.F.toAb_surj (globalArtinMap₂ k a)
  rw [ha a, WeilDeligneTheory.F.hecke_spec hc a g e]
  refine Complex.norm_eq_one_of_pow_eq_one (n := d) ?_ d0
  rw [← Units.val_pow_eq_pow_val, inv_pow, hd g, inv_one, Units.val_one]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem below_ex (f : k →+* k') (w : AutomorphicTensorProduct.Pl k') : ∃ v : AutomorphicTensorProduct.Pl k,
    ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := by
  have hp : (w.asIdeal.comap (RingOfIntegers.mapRingHom f)).IsPrime := Ideal.comap_isPrime _ _
  have hN : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have hb : w.asIdeal.comap (RingOfIntegers.mapRingHom f) ≠ ⊥ := by
    intro e
    have : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) ∈ w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem _
    rw [e, Ideal.mem_bot] at this
    exact hN (by exact_mod_cast this)
  exact ⟨⟨_, hp, hb⟩, fun x => Iff.rfl⟩
theorem below_spec (f : k →+* k') (w : AutomorphicTensorProduct.Pl k') :
    (below f w).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
  have := Classical.epsilon_spec (below_ex f w)
  ext x; exact this x
theorem placeUnder_eq_iff_asIdeal_eq_comap {h : k ≤ k'} {w : AutomorphicTensorProduct.Pl k'} {v : AutomorphicTensorProduct.Pl k} :
    und h w = v ↔ v.asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom (incl h)) := by
  show below (incl h) w = v ↔ _
  rw [← below_spec]; exact ⟨fun e => by subst e; rfl, fun e => HeightOneSpectrum.ext e.symm⟩
theorem mem_placesOver₇ {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} : w ∈ ov h v ↔ und h w = v := by
  let _ := (incl h).toAlgebra
  rw [ov, AutomorphicRepresentationsGL.mem_placesOver_iff₃, placeUnder_eq_iff_asIdeal_eq_comap, eq_comm]
  exact Iff.rfl
theorem absNorm_gt (v : AutomorphicTensorProduct.Pl k) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun e => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega
theorem absNorm_fd (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (und h w).asIdeal ^ fd h w := by
  let _ := (incl h).toAlgebra
  have hu : (und h w).asIdeal = w.asIdeal.under (𝓞 k) := (placeUnder_eq_iff_asIdeal_eq_comap (h := h)).1 rfl
  have : w.asIdeal.LiesOver (und h w).asIdeal := ⟨hu⟩
  have e := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (und h w).asIdeal (und h w).isPrime (und h w).ne_bot
  rw [fd, e, Nat.log_pow (absNorm_gt _)]
theorem residueCard_eq_pow_inertiaDeg₂ (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') : SymplecticTransfer.qv w = SymplecticTransfer.qv (und h w) ^ fd h w := by
  simp only [SymplecticTransfer.qv]; rw [absNorm_fd h w]; push_cast; rfl
theorem one_lt_residueCard₁₁ (v : AutomorphicTensorProduct.Pl k) : (1 : ℝ) < SymplecticTransfer.qv v := by
  simp only [SymplecticTransfer.qv]; exact_mod_cast absNorm_gt v
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K]
def od {n m : ℕ} (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (c : ℂ) : ℕ := if c.re = 1 ∧ RankinSelbergTheory.Du π π' c.im then 1 else 0
theorem partOrd (hP : RankinSelbergTheory.Part) {n m : ℕ} (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) S α β (hn : 0 < n) (hm : 0 < m)
    (hu : π.Unitary) (hu' : π'.Unitary) (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat π' S β) (c : ℂ) (hc : 1 ≤ c.re) :
    ∃ h : ℂ → ℂ, ContinuousAt h c ∧ h c ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : {v // v ∉ S} => (RankinSelbergTheory.eul (α v) (β v) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (h s / (s - c) ^ od π π' c) := by
  have P := hP K n m π π' S α β hn hm hu hu' hα hβ
  by_cases hD : c.re = 1 ∧ RankinSelbergTheory.Du π π' c.im
  · obtain ⟨f, L, hf, -, hL, hf0, hfL⟩ := P.2 c.im hD.2
    have hc1 : (1 : ℂ) + c.im * Complex.I = c := Complex.ext (by simp [hD.1]) (by simp)
    refine ⟨f, hf.continuous.continuousAt, hf0 c hc, fun s hs => ?_⟩
    have hsc : s - c ≠ 0 := fun e => by
      have := congrArg Complex.re e; simp at this; linarith
    rw [od, if_pos hD, pow_one]
    convert hL s hs using 1
    have e : s - 1 - (c.im : ℂ) * Complex.I = s - c := by linear_combination (-1 : ℂ) * hc1
    rw [hfL s hs, e]; field_simp
  · simp only [od, if_neg hD, pow_zero]
    by_cases hE : ∃ t, RankinSelbergTheory.Du π π' t
    · obtain ⟨t, ht⟩ := hE
      obtain ⟨f, L, hf, -, hL, hf0, hfL⟩ := P.2 t ht
      have hct : c - 1 - t * Complex.I ≠ 0 := fun e => by
        have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e
        simp at e1 e2
        exact hD ⟨by linarith, by rw [show c.im = t by linarith]; exact ht⟩
      refine ⟨fun s => f s / (s - 1 - t * Complex.I),
        hf.continuous.continuousAt.div (by fun_prop) hct, div_ne_zero (hf0 c hc) hct, fun s hs => ?_⟩
      have hs0 : s - 1 - t * Complex.I ≠ 0 := fun e => by
        have := congrArg Complex.re e; simp at this; linarith
      rw [div_one]; convert hL s hs using 1
      show f s / (s - 1 - t * Complex.I) = L s
      rw [hfL s hs]; field_simp
    · push Not at hE
      obtain ⟨L, hL, -, hLS, hL0⟩ := P.1 hE
      exact ⟨L, hL.continuous.continuousAt, hL0 c hc, fun s hs => by rw [div_one]; exact hLS s hs⟩
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL AutomorphicTensorProduct
theorem eval_eulerPoly (s : Multiset ℂ) (x : ℂ) : (eulerPolynomial₂ s).eval x = (s.map fun a => 1 - a * x).prod := by
  simp [eulerPolynomial₂, Polynomial.eval_multiset_prod, Multiset.map_map]
theorem eulerPoly_multiset_add (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by
  simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
theorem eval_tens {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) :
    (eulerPolynomial₂ (tens (ms α) (ms β))).eval x = RankinSelbergTheory.eul α β x := by
  rw [eval_eulerPoly, tens, Multiset.map_bind, Multiset.prod_bind]
  simp [RankinSelbergTheory.eul, ms, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def, mul_assoc]
theorem cpow_pow (q : ℝ) (hq : 0 < q) (f : ℕ) (s : ℂ) : ((q ^ f : ℝ) : ℂ) ^ (-s) = ((q : ℂ) ^ (-s)) ^ f := by
  rw [show ((q ^ f : ℝ) : ℂ) = (q : ℂ) ^ (f : ℂ) by push_cast; exact (Complex.cpow_natCast _ _).symm]
  have him : (Complex.log q * f).im = 0 := by rw [← Complex.ofReal_log hq.le]; simp
  rw [← Complex.cpow_mul _ (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]),
    Complex.cpow_nat_mul]
theorem hasProd_fib {ι κ : Type*} (g : ι → κ) (T : κ → Finset ι) (hT : ∀ i k, i ∈ T k ↔ g i = k) (P : κ → Prop)
    (F : ι → ℂ) (a : ℂ) (h : HasProd (fun i : {i // P (g i)} => F i) a) :
    HasProd (fun k : {k // P k} => ∏ i ∈ T k, F i) a := by
  let e : (Σ k : {k // P k}, {i // i ∈ T k.1}) ≃ {i // P (g i)} :=
    { toFun := fun x => ⟨x.2.1, by rw [(hT _ _).1 x.2.2]; exact x.1.2⟩
      invFun := fun i => ⟨⟨g i.1, i.2⟩, ⟨i.1, (hT _ _).2 rfl⟩⟩
      left_inv := by
        rintro ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
        obtain rfl := (hT _ _).1 hi
        rfl
      right_inv := fun i => rfl }
  have h2 : HasProd ((fun i : {i // P (g i)} => F i) ∘ e) a := (e.hasProd_iff).2 h
  refine h2.sigma fun b => ?_
  have := hasProd_fintype (fun c : {i // i ∈ T b.1} => F c.1)
  rw [Finset.prod_coe_sort (T b.1) F] at this
  exact this
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem glob_sat (hG : Glob) {K : Fld} [NumberField K] (π : CF K) (w : AutomorphicTensorProduct.Pl K) (h : (π.f.loc w).Sph) :
    ∃ α, HeckeM (π.f.loc w) α ∧ sat (π.f.loc w) = ms α := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := hG K π.rk π.f w π.2
  exact (hs h).1
theorem glob_sph (hG : Glob) {K : Fld} [NumberField K] (π : CF K) : ∀ᶠ w in cofinite, (π.f.loc w).Sph := by
  have : Nonempty (AutomorphicTensorProduct.Pl K) := inferInstance
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := hG K π.rk π.f (Classical.arbitrary _) π.2
  exact hs
def sa (hG : Glob) {K : Fld} [NumberField K] (π : CF K) (w : AutomorphicTensorProduct.Pl K) : Fin π.rk → ℂ :=
  if h : (π.f.loc w).Sph then (glob_sat hG π w h).choose else 0
theorem sa_spec (hG : Glob) {K : Fld} [NumberField K] (π : CF K) (w : AutomorphicTensorProduct.Pl K) (h : (π.f.loc w).Sph) :
    HeckeM (π.f.loc w) (sa hG π w) ∧ sat (π.f.loc w) = ms (sa hG π w) := by
  rw [sa, dif_pos h]; exact (glob_sat hG π w h).choose_spec
theorem partial_euler_product_pole_order (hP : RankinSelbergTheory.Part) (hG : Glob) (p : UnitaryCuspFormPair k) (S : Finset (AutomorphicTensorProduct.Pl k))
    (hS : ∀ w, und p.le w ∉ S → (p.a.f.loc w).Sph ∧ (p.b.f.loc w).Sph) (c : ℂ) (hc : 1 ≤ c.re) :
    ∃ h : ℂ → ℂ, ContinuousAt h c ∧ h c ≠ 0 ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : {v // v ∉ S} => ((p.eul v).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (h s / (s - c) ^ od p.a.f p.b.f c) := by
  let S' : Finset (AutomorphicTensorProduct.Pl p.K) := S.biUnion (ov p.le)
  have hmem : ∀ w, w ∉ S' ↔ und p.le w ∉ S := fun w => by
    simp only [S', Finset.mem_biUnion, mem_placesOver₇, not_exists, not_and]
    exact ⟨fun h e => h _ e rfl, fun h v hv e => h (e ▸ hv)⟩
  have sA : RankinSelbergTheory.Sat p.a.f S' (sa hG p.a) := fun w hw => (sa_spec hG p.a w (hS w ((hmem w).1 hw)).1).1
  have sB : RankinSelbergTheory.Sat p.b.f S' (sa hG p.b) := fun w hw => (sa_spec hG p.b w (hS w ((hmem w).1 hw)).2).1
  obtain ⟨h, h1, h2, h3⟩ := partOrd hP p.a.f p.b.f S' _ _ p.a.2 p.b.2 p.ua p.ub sA sB c hc
  refine ⟨h, h1, h2, fun s hs => ?_⟩
  have H := (Equiv.subtypeEquivRight hmem).symm.hasProd_iff.2 (h3 s hs)
  have H2 := hasProd_fib (und p.le) (ov p.le) (fun w v => mem_placesOver₇) (· ∉ S)
    (fun w => (RankinSelbergTheory.eul (sa hG p.a w) (sa hG p.b w) ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) _ H
  convert H2 using 1
  funext ⟨v, hv⟩
  simp only [UnitaryCuspFormPair.eul, Polynomial.eval_prod, Polynomial.expand_eval]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hu : und p.le w = v := mem_placesOver₇.1 hw
  have hw' : und p.le w ∉ S := hu ▸ hv
  rw [(sa_spec hG p.a w (hS w hw').1).2, (sa_spec hG p.b w (hS w hw').2).2, eval_tens, residueCard_eq_pow_inertiaDeg₂ p.le w, hu,
    cpow_pow _ (by linarith [one_lt_residueCard₁₁ v]) _ _]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem ord_lt (x0 : ℝ) (A B : ℂ → ℂ) (cA : ContinuousAt A x0) (cB : ContinuousAt B x0) (nB : B x0 ≠ 0) (a b : ℕ)
    (hab : a < b) (h : ∀ s : ℝ, x0 < s → A s / ((s : ℂ) - x0) ^ a = B s / ((s : ℂ) - x0) ^ b) : False := by
  have hι : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] x0) (𝓝 (x0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T1 : Tendsto (fun s : ℝ => A s * ((s : ℂ) - x0) ^ (b - a)) (𝓝[>] x0) (𝓝 (A x0 * ((x0 : ℂ) - x0) ^ (b - a))) :=
    ((cA.tendsto.comp hι).mul (((continuous_id.sub continuous_const).pow _).continuousAt.tendsto.comp hι))
  have T2 : Tendsto (fun s : ℝ => B s) (𝓝[>] x0) (𝓝 (B x0)) := cB.tendsto.comp hι
  have E : (fun s : ℝ => A s * ((s : ℂ) - x0) ^ (b - a)) =ᶠ[𝓝[>] x0] fun s : ℝ => B s := by
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hd : (s : ℂ) - x0 ≠ 0 := sub_ne_zero.2 (fun e => by
      have := congrArg Complex.re e; simp at this; exact absurd this (ne_of_gt hs))
    have := h s hs
    rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd)] at this
    have e2 : ((s : ℂ) - x0) ^ b = ((s : ℂ) - x0) ^ (b - a) * ((s : ℂ) - x0) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hab.le]
    rw [e2, ← mul_assoc] at this
    exact mul_right_cancel₀ (pow_ne_zero _ hd) this
  have := tendsto_nhds_unique (T1.congr' E) T2
  rw [sub_self, zero_pow (by omega), mul_zero] at this
  exact nB this.symm
theorem ord_eq (x0 : ℝ) (A B : ℂ → ℂ) (cA : ContinuousAt A x0) (cB : ContinuousAt B x0) (nA : A x0 ≠ 0)
    (nB : B x0 ≠ 0) (a b : ℕ)
    (h : ∀ s : ℝ, x0 < s → A s / ((s : ℂ) - x0) ^ a = B s / ((s : ℂ) - x0) ^ b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (ord_lt x0 A B cA cB nB a b hab h).elim
  · exact hab
  · exact (ord_lt x0 B A cB cA nA b a hab fun s hs => (h s hs).symm).elim
theorem sig_eq {K : Fld} [NumberField K] {n m : ℕ} (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) :
    (⟨n, π⟩ : Σ n : ℕ, Cusp K (Fin n)) = ⟨m, π'⟩ ↔ ∃ h : n = m, π' = h ▸ π := by
  constructor
  · intro e; obtain ⟨rfl, he⟩ := Sigma.mk.inj e; exact ⟨rfl, (eq_of_heq he).symm⟩
  · rintro ⟨rfl, rfl⟩; rfl
theorem cf_dual_eq_iff {K : Fld} [NumberField K] (a b : CF K) :
    cf a.f.dual a.2 = b ↔ ∃ h : a.rk = b.rk, b.f = h ▸ a.f.dual :=
  Subtype.ext_iff.trans (sig_eq _ _)
theorem dual_shift_zero_iff_isobaricDual_eq {K : Fld} [NumberField K] (a b : CF K) : RankinSelbergTheory.Du a.f b.f 0 ↔ dualI {a} = {b} := by
  rw [dualI, Multiset.map_singleton, Multiset.singleton_inj, cf_dual_eq_iff, RankinSelbergTheory.Du]
  simp only [Complex.ofReal_zero, zero_mul, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]
theorem poleOrder_one {K : Fld} [NumberField K] (a b : CF K) :
    od a.f b.f ((1 : ℝ) : ℂ) = if dualI {a} = {b} then 1 else 0 := by
  simp only [od, Complex.ofReal_one, Complex.one_re, Complex.one_im, true_and, dual_shift_zero_iff_isobaricDual_eq]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem bad_fin (hG : Glob) {k : Fld} [NumberField k] (r : UnitaryCuspFormPair k) :
    {w | ¬((r.a.f.loc w).Sph ∧ (r.b.f.loc w).Sph)}.Finite :=
  Filter.eventually_cofinite.1 ((glob_sph hG r.a).and (glob_sph hG r.b))
theorem sum_poleOrder_eq_card_pole {k : Fld} [NumberField k] {I : Type} [Fintype I] (p : I → UnitaryCuspFormPair k) :
    ∑ i, od (p i).a.f (p i).b.f ((1 : ℝ) : ℂ) = (Finset.univ.filter fun i => (p i).Pole).card := by
  rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ => (poleOrder_one _ _).trans (if_congr Iff.rfl rfl rfl)
theorem poleOrderAtOneComparison_holds (hP : RankinSelbergTheory.Part) (hG : Glob) : PoleOrderAtOneComparison := by
  intro k _ I J _ _ p q hpq
  let Bd : Set (AutomorphicTensorProduct.Pl k) := ({v | ¬ (∏ i, (p i).eul v = ∏ j, (q j).eul v)} ∪
    ⋃ i, und (p i).le '' {w | ¬(((p i).a.f.loc w).Sph ∧ ((p i).b.f.loc w).Sph)}) ∪
    ⋃ j, und (q j).le '' {w | ¬(((q j).a.f.loc w).Sph ∧ ((q j).b.f.loc w).Sph)}
  have hBd : Bd.Finite := ((Filter.eventually_cofinite.1 hpq).union
    (Set.finite_iUnion fun i => (bad_fin hG (p i)).image _)).union (Set.finite_iUnion fun j => (bad_fin hG (q j)).image _)
  let S := hBd.toFinset
  have hSp : ∀ i w, und (p i).le w ∉ S → ((p i).a.f.loc w).Sph ∧ ((p i).b.f.loc w).Sph := fun i w hw => by
    by_contra hc; exact hw (hBd.mem_toFinset.2 (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, w, hc, rfl⟩))))
  have hSq : ∀ j w, und (q j).le w ∉ S → ((q j).a.f.loc w).Sph ∧ ((q j).b.f.loc w).Sph := fun j w hw => by
    by_contra hc; exact hw (hBd.mem_toFinset.2 (Or.inr (Set.mem_iUnion.2 ⟨j, w, hc, rfl⟩)))
  have hSe : ∀ v ∉ S, ∏ i, (p i).eul v = ∏ j, (q j).eul v := fun v hv => by
    by_contra hc; exact hv (hBd.mem_toFinset.2 (Or.inl (Or.inl hc)))
  choose hp c1p n1p Hp using fun i => partial_euler_product_pole_order hP hG (p i) S (hSp i) ((1 : ℝ) : ℂ) (by simp)
  choose hq c1q n1q Hq using fun j => partial_euler_product_pole_order hP hG (q j) S (hSq j) ((1 : ℝ) : ℂ) (by simp)
  rw [← sum_poleOrder_eq_card_pole, ← sum_poleOrder_eq_card_pole]
  refine ord_eq 1 (fun s => ∏ i, hp i s) (fun s => ∏ j, hq j s)
    (tendsto_finsetProd _ fun i _ => c1p i) (tendsto_finsetProd _ fun j _ => c1q j)
    (Finset.prod_ne_zero_iff.2 fun i _ => n1p i) (Finset.prod_ne_zero_iff.2 fun j _ => n1q j) _ _ fun s hs => ?_
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have H1 := hasProd_prod (s := Finset.univ) fun i _ => Hp i s hs'
  have H2 := hasProd_prod (s := Finset.univ) fun j _ => Hq j s hs'
  have E : (fun v : {v // v ∉ S} => ∏ i, (((p i).eul v).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) =
      fun v : {v // v ∉ S} => ∏ j, (((q j).eul v).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹ := by
    funext v
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← Polynomial.eval_prod, ← Polynomial.eval_prod, hSe v.1 v.2]
  rw [E] at H1
  have := H1.unique H2
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at this
  exact this
end BaseChangeAndInduction.UnitarityOfLifts
namespace BaseChangeAndInduction
theorem poleOrderAtOneComparison_of_partial (hP : RankinSelbergTheory.Part) (hG : Glob) : PoleOrderAtOneComparison := UnitarityOfLifts.poleOrderAtOneComparison_holds hP hG
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
def D (a : CF k) : CF k := cf a.f.dual a.2
theorem D_D (a : CF k) : D (D a) = a := by
  simp only [D, CF.f, Cusp.dual_dual]; rfl
theorem D_inj {a b : CF k} : D a = D b ↔ a = b :=
  ⟨fun e => by rw [← D_D a, e, D_D], fun e => e ▸ rfl⟩
theorem isobaricDual_singleton_iff (a b : CF k) : dualI {a} = {b} ↔ D a = b := by
  rw [dualI, Multiset.map_singleton, Multiset.singleton_inj]; rfl
theorem count_eq_sum (a : CF k) (s : Isob k) : s.count a = (s.map fun c => if a = c then 1 else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ih, add_comm]
def N (X Y : Isob k) : ℕ := (X.map fun x => (Y.map fun y => if dualI {x} = {y} then 1 else 0).sum).sum
theorem N_dual (X C : Isob k) : N X (C.map D) = ipI X C := by
  rw [N, ipI]; congr 1; refine Multiset.map_congr rfl fun x _ => ?_
  rw [count_eq_sum, Multiset.map_map]; congr 1; refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp, isobaricDual_singleton_iff, D_inj]
theorem isobaricInner_eq_sum_count (X Y : Isob k) (S : Finset (CF k)) (hX : X.toFinset ⊆ S) :
    ipI X Y = ∑ c ∈ S, X.count c * Y.count c := by
  rw [ipI, Finset.sum_multiset_map_count]; simp only [smul_eq_mul]
  exact Finset.sum_subset hX fun c _ hc => by
    rw [Multiset.count_eq_zero.2 (by simpa using hc), zero_mul]
theorem isobaricInner_symm (X Y : Isob k) : ipI X Y = ipI Y X := by
  rw [isobaricInner_eq_sum_count X Y (X + Y).toFinset (by intro c; simp; tauto), isobaricInner_eq_sum_count Y X (X + Y).toFinset (by intro c; simp; tauto)]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _
theorem eq_of_isobaricInner (A B : Isob k) (h1 : ipI A A = ipI A B) (h2 : ipI B B = ipI A B) : A = B := by
  let S := (A + B).toFinset
  have hA : A.toFinset ⊆ S := by intro c; simp [S]; tauto
  have hB : B.toFinset ⊆ S := by intro c; simp [S]; tauto
  rw [isobaricInner_eq_sum_count A A S hA, isobaricInner_eq_sum_count A B S hA] at h1
  rw [isobaricInner_eq_sum_count B B S hB, isobaricInner_eq_sum_count A B S hA] at h2
  have h1' : (∑ c ∈ S, (A.count c : ℤ) * A.count c) = ∑ c ∈ S, (A.count c : ℤ) * B.count c := by exact_mod_cast h1
  have h2' : (∑ c ∈ S, (B.count c : ℤ) * B.count c) = ∑ c ∈ S, (A.count c : ℤ) * B.count c := by exact_mod_cast h2
  have hz : ∑ c ∈ S, ((A.count c : ℤ) - B.count c) ^ 2 = 0 := by
    have e : ∀ c, ((A.count c : ℤ) - B.count c) ^ 2 =
        (A.count c : ℤ) * A.count c - 2 * ((A.count c : ℤ) * B.count c) + (B.count c : ℤ) * B.count c := fun c => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1', h2']; ring
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).1 hz
  ext c
  by_cases hc : c ∈ S
  · have := hz' c hc
    exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · have hA' : c ∉ A := fun h => hc (by simp [S, h])
    have hB' : c ∉ B := fun h => hc (by simp [S, h])
    rw [Multiset.count_eq_zero.2 hA', Multiset.count_eq_zero.2 hB']
theorem eulerPoly_tensor (s t : Multiset ℂ) :
    eulerPolynomial₂ (tens s t) = (s.map fun a => (t.map fun b => 1 - Polynomial.C (a * b) * Polynomial.X).prod).prod := by
  rw [eulerPolynomial₂, tens, Multiset.map_bind, Multiset.prod_bind]; simp [Multiset.map_map, Function.comp_def]
theorem eulerPoly_tensor_bind {α β : Type*} (X : Multiset α) (Y : Multiset β) (f : α → Multiset ℂ) (g : β → Multiset ℂ) :
    eulerPolynomial₂ (tens (X.bind f) (Y.bind g)) = (X.map fun x => (Y.map fun y => eulerPolynomial₂ (tens (f x) (g y))).prod).prod := by
  simp only [eulerPoly_tensor, Multiset.map_bind, Multiset.prod_bind]
  congr 1; refine Multiset.map_congr rfl fun x _ => ?_
  exact Multiset.prod_map_prod_map _ _
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem placeUnder_refl₆ (w : AutomorphicTensorProduct.Pl k) : und (le_refl k) w = w := placeUnder_eq_iff_asIdeal_eq_comap.2 rfl
theorem placesOver_refl_eq_singleton (v : AutomorphicTensorProduct.Pl k) : ov (le_refl k) v = {v} := by
  ext w; rw [mem_placesOver₇, placeUnder_refl₆, Finset.mem_singleton]
theorem fd_rfl (w : AutomorphicTensorProduct.Pl k) : fd (le_refl k) w = 1 := by
  rw [fd, placeUnder_refl₆]; have := Nat.log_pow (absNorm_gt w) 1; rwa [pow_one] at this
def prr (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary) : UnitaryCuspFormPair k := @UnitaryCuspFormPair.mk k k _ (le_refl k) a b ua ub
theorem eulerFactor_pair_eq_eulerPoly_tensor (a b : CF k) ua ub (v : AutomorphicTensorProduct.Pl k) :
    (prr a b ua ub).eul v = eulerPolynomial₂ (tens (sat (a.f.loc v)) (sat (b.f.loc v))) := by
  show ∏ w ∈ ov (le_refl k) v, Polynomial.expand ℂ (fd (le_refl k) w) (eulerPolynomial₂ (tens (sat (a.f.loc w)) (sat (b.f.loc w)))) = _
  rw [placesOver_refl_eq_singleton, Finset.prod_singleton, fd_rfl, Polynomial.expand_one]
theorem enum_prod {α M : Type*} [DecidableEq α] [CommMonoid M] (X : Multiset α) (f : α → M) :
    ∏ x : X.toEnumFinset, f x.1.1 = (X.map f).prod := by
  rw [Finset.prod_coe_sort X.toEnumFinset (fun x => f x.1), Finset.prod_eq_multiset_prod]
  conv_rhs => rw [← Multiset.map_toEnumFinset_fst X]
  rw [Multiset.map_map]; rfl
theorem enum_sum {α : Type*} [DecidableEq α] (X : Multiset α) (f : α → ℕ) :
    ∑ x : X.toEnumFinset, f x.1.1 = (X.map f).sum := by
  rw [Finset.sum_coe_sort X.toEnumFinset (fun x => f x.1), Finset.sum_eq_multiset_sum]
  conv_rhs => rw [← Multiset.map_toEnumFinset_fst X]
  rw [Multiset.map_map]; rfl
def fam (X Y : Isob k) (hX : AutomorphicTensorProduct.Unit X) (hY : AutomorphicTensorProduct.Unit Y) : X.toEnumFinset × Y.toEnumFinset → UnitaryCuspFormPair k := fun i =>
  prr i.1.1.1 i.2.1.1 (hX _ (Multiset.mem_of_mem_toEnumFinset i.1.2)) (hY _ (Multiset.mem_of_mem_toEnumFinset i.2.2))
theorem fam_eul (X Y : Isob k) hX hY (v : AutomorphicTensorProduct.Pl k) :
    ∏ i, (fam X Y hX hY i).eul v = eulerPolynomial₂ (tens (satI X v) (satI Y v)) := by
  rw [Fintype.prod_prod_type]
  simp only [fam, eulerFactor_pair_eq_eulerPoly_tensor]
  rw [satI, satI, eulerPoly_tensor_bind]
  rw [← enum_prod X (fun x => (Y.map fun y => eulerPolynomial₂ (tens (sat (x.f.loc v)) (sat (y.f.loc v)))).prod)]
  refine Finset.prod_congr rfl fun x _ => ?_
  exact enum_prod Y (fun y => eulerPolynomial₂ (tens (sat (x.1.1.f.loc v)) (sat (y.f.loc v))))
theorem fam_card (X Y : Isob k) hX hY :
    (Finset.univ.filter fun i => (fam X Y hX hY i).Pole).card = N X Y := by
  rw [Finset.card_filter, Fintype.sum_prod_type, N]
  rw [← enum_sum X (fun x => (Y.map fun y => if dualI {x} = {y} then 1 else 0).sum)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← enum_sum Y (fun y => if dualI {x.1.1} = {y} then 1 else 0)]
  exact Finset.sum_congr rfl fun y _ => if_congr Iff.rfl rfl rfl
theorem unit_D (C : Isob k) (hC : AutomorphicTensorProduct.Unit C) : AutomorphicTensorProduct.Unit (C.map D) := by
  intro π hπ
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hπ
  exact (hC c hc).dual
theorem isobaricStrongMultiplicityOne_of_partialL (hP : RankinSelbergTheory.Part) (hG : Glob) : UnitaryIsobaricStrongMultiplicityOne := by
  intro k _ A B uA uB h
  have key : ∀ X X' C : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit X' → AutomorphicTensorProduct.Unit C → (∀ᶠ v in cofinite, satI X v = satI X' v) →
      ipI X C = ipI X' C := by
    intro X X' C hX hX' hC hs
    rw [← N_dual, ← N_dual, ← fam_card X _ hX (unit_D C hC), ← fam_card X' _ hX' (unit_D C hC)]
    exact poleOrderAtOneComparison_holds hP hG k _ _ (fam X _ hX (unit_D C hC)) (fam X' _ hX' (unit_D C hC))
      (hs.mono fun v hv => by rw [fam_eul, fam_eul, hv])
  have e1 := key A B A uA uB uA h
  have e2 := key A B B uA uB uB h
  exact eq_of_isobaricInner A B (by rw [e1, isobaricInner_symm]) (by rw [← e2])
end BaseChangeAndInduction.UnitarityOfLifts
namespace BaseChangeAndInduction
theorem isobaricStrongMultiplicityOne_of_partialL_global (hP : RankinSelbergTheory.Part) (hG : Glob) : UnitaryIsobaricStrongMultiplicityOne := UnitarityOfLifts.isobaricStrongMultiplicityOne_of_partialL hP hG
end BaseChangeAndInduction
end
end
