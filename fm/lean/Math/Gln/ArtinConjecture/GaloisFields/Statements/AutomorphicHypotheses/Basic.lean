import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

section
variable {K K' : Fld} [NumberField K] [NumberField K'] {n m : ℕ}
def IsAlmostSphericalCuspForm (φ : RamanujanSelberg.G K n → ℂ) : Prop := RamanujanSelberg.IsCuspForm φ ∧ ArtinGalois.Aut.Sph φ
def Tw (η : Gal K →* ℂˣ) (φ φ' : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ P (f : Gal K) a, Lies P w → IsFrob K P f → RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' (a.map (· * (η f⁻¹ : ℂ)))
def IsGaloisConjugateForm (g : AbsGaloisRat) (φ φ' : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ (P : Ideal Zb) w' a, Lies P w → Lies (g • P) w' → RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w' φ' a
def IsContragredientForm (φ φ' : RamanujanSelberg.G K n → ℂ) : Prop := ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' (a.map (·⁻¹))
def IsWeakAutomorphicInduction₃ (φ' : RamanujanSelberg.G K' m → ℂ) (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∀ᶠ w in cofinite, ∀ (b : RamanujanSelberg.Pl K' → Multiset ℂ) (f : RamanujanSelberg.Pl K' → ℕ) a, (∀ w', PlaceLiesAbove w' w → LiesOverWithResidueDegree w' w (f w') ∧ RamanujanSelberg.Sat w' φ' (b w')) →
    RamanujanSelberg.Sat w φ a → a = ∑ᶠ w' ∈ {w' | PlaceLiesAbove w' w}, (b w').bind (nthRoots (f w'))
def HasEmbeddingParameter (e : K →+* ℂ) (φ : RamanujanSelberg.G K n → ℂ) (P : Multiset (ℤ × ℂ)) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsComplex), (e = w.embedding → ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) ∧
    (e = ComplexEmbedding.conjugate w.embedding → ArtinGalois.Aut.HasComplexLocalParameter w hw φ (P.map fun x => (-x.1, x.2)))
end
def AllStep (P : ∀ (K K' : Fld) [NumberField K] [NumberField K'] (_ : K ≤ K') (_ : ℕ) (_ : AbsGaloisRat) (_ : Gal K →* ℂˣ), Prop) : Prop :=
  ∀ (K K' : Fld) [NumberField K] [NumberField K'] [IsTotallyComplex K] (h : K ≤ K') (l : ℕ) (σ : AbsGaloisRat) (η : Gal K →* ℂˣ),
    l.Prime → ArtinGalois.Data.CycExt l K K' → σ ∈ Gal K → σ ∉ Gal K' → (∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K') → P K K' h l σ η
def CyclicBaseChangeHypothesis : Prop := AllStep fun K K' _ _ _ l σ η => ∀ n, 0 < n →
  (∀ φ : RamanujanSelberg.G K n → ℂ, IsAlmostSphericalCuspForm φ → ((∃ φ' : RamanujanSelberg.G K' n → ℂ, IsCuspidalBaseChange₃ φ φ') ↔ ¬ Tw η φ φ)) ∧
  (∀ φ' : RamanujanSelberg.G K' n → ℂ, IsAlmostSphericalCuspForm φ' → IsGaloisConjugateForm σ φ' φ' → ∃ φ : RamanujanSelberg.G K n → ℂ, IsCuspidalBaseChange₃ φ φ') ∧
  (∀ (φ₁ φ₂ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ), IsCuspidalBaseChange₃ φ₁ φ' → IsCuspidalBaseChange₃ φ₂ φ' → ∃ i : ℕ, Tw (η ^ i) φ₁ φ₂) ∧
  ∀ φ' : RamanujanSelberg.G K' n → ℂ, IsAlmostSphericalCuspForm φ' → ¬ IsGaloisConjugateForm σ φ' φ' → ∃ φ : RamanujanSelberg.G K (l * n) → ℂ, IsAlmostSphericalCuspForm φ ∧ IsWeakAutomorphicInduction₃ φ' φ
def BaseChangeIsobaricSum : Prop := AllStep fun K K' _ _ _ _ _ _ => ∀ n, 0 < n → ∀ φ : RamanujanSelberg.G K n → ℂ, IsAlmostSphericalCuspForm φ →
  ∃ S : RamanujanSelberg.RealIsobaricSum K', S.Unitary ∧ S.rank = n ∧ (∀ i, ArtinGalois.Aut.Sph (S.f i).φ) ∧
    ∀ᶠ w' in cofinite, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w φ a → S.HasIsobaricSatakeParameters w' (a.map (· ^ f))
def BaseChangeLocallyExact : Prop := AllStep fun K K' _ _ h _ _ _ => ∀ n,
  (∀ (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ), IsCuspidalBaseChange₃ φ φ' →
    (∀ w' w f a, LiesOverWithResidueDegree w' w f → SatAt w φ a → SatAt w' φ' (a.map (· ^ f))) ∧
    (∀ e' : K' →+* ℂ, ∀ P, HasEmbeddingParameter (rs h e') φ P ↔ HasEmbeddingParameter e' φ' P)) ∧
  ∀ (m : ℕ) (φ' : RamanujanSelberg.G K' m → ℂ) (φ : RamanujanSelberg.G K n → ℂ), IsAlmostSphericalCuspForm φ' → IsAlmostSphericalCuspForm φ → IsWeakAutomorphicInduction₃ φ' φ → ∀ (e : K →+* ℂ) (P : (K' →+* ℂ) → Multiset (ℤ × ℂ)),
    (∀ e', rs h e' = e → HasEmbeddingParameter e' φ' (P e')) → HasEmbeddingParameter e φ (∑ e' with rs h e' = e, P e')
def InTw : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), IsAlmostSphericalCuspForm φ →
  (∀ η : Gal K →* ℂˣ, IsOpen (η.ker : Set (Gal K)) → ∃ φ', IsAlmostSphericalCuspForm φ' ∧ Tw η φ φ') ∧
  (∀ g : AbsGaloisRat, (∀ x ∈ K, g x ∈ K) → ∃ φ', IsAlmostSphericalCuspForm φ' ∧ IsGaloisConjugateForm g φ φ') ∧ (∃ φ', IsAlmostSphericalCuspForm φ' ∧ IsContragredientForm φ φ') ∧
  (∀ (η : Gal K →* ℂˣ) φ', IsOpen (η.ker : Set (Gal K)) → IsAlmostSphericalCuspForm φ' → Tw η φ φ' →
    (∀ e P, HasEmbeddingParameter e φ P → HasEmbeddingParameter e φ' P) ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V' ∧
      V'.N = V.N ∧ ∀ (i : Qb →+* (lf w).Kb) u (g : Gal K), RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilGroupImage i u g → V'.ρ u = (η g : ℂ) • V.ρ u) ∧
  (∀ φ', IsAlmostSphericalCuspForm φ' → IsContragredientForm φ φ' → (∀ e P, HasEmbeddingParameter e φ P → HasEmbeddingParameter e φ' (P.map fun x => (-x.1, -x.2))) ∧
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V' ∧ LocalCorrespondence.WD.IsDual V V') ∧
  ∀ (g : AbsGaloisRat) (s : K ≃+* K) φ', (∀ x : K, (s x : Qb) = g x) → IsAlmostSphericalCuspForm φ' → IsGaloisConjugateForm g φ φ' →
    (∀ e P, HasEmbeddingParameter (e.comp s.toRingHom) φ P → HasEmbeddingParameter e φ' P) ∧
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w w' (P : Ideal Zb) V, Lies P w → Lies (g • P) w' → ArtinGalois.Aut.HasFiniteLocalParameter r w φ V →
      ∃ (e : LocalCorrespondence.Ext (lf w) (lf w')) (V' : LocalCorrespondence.WD (lf w') n), e.deg = 1 ∧
        (∀ x : K, e.f (algebraMap K _ x) = algebraMap K _ (s x)) ∧ ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' V' ∧ LocalCorrespondence.WD.IsRes e V V'
def StrongMultiplicityOneHypothesis : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ →
  (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w, (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) ∧
    (∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ArtinGalois.Aut.HasFiniteLocalParameter r w φ V' → LocalCorrespondence.WD.Iso V V') ∧
    ∀ V a, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → (SatAt w φ a ↔ V.Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a)) ∧
  (∀ (w : InfinitePlace K) (hw : w.IsComplex), ∃! P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) ∧
  ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, IsAlmostSphericalCuspForm ψ ∧ ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψ a
def InHecke : Prop := ∀ (B : Base) (K : Fld) [NumberField K] [IsTotallyComplex K],
  (∀ (ψ : Rep B.p 1) (k : (Qb →+* Ql B.p) → ℤ), DworkFamily.St.IsRep K ψ →
    (∀ P, ArtinGalois.Data.Over B.p P → ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ψ) ∧ ∀ γ : DworkFamily.St.Γ B.p,
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ψ) γ {-(k ((γ : Ql B.p →+* Ql B.p).comp j))}) →
    (∀ (σ : Qb →+* Ql B.p) c, RegularReciprocity.St.IsComplexConjugationElement c → (∀ z, B.iC (σ (c z)) = star (B.iC (σ z))) → k σ + k (σ.comp (c : Qb →+* Qb)) = 0) →
    ∃ (χ : RamanujanSelberg.G K 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ), ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ ψ ∧
      ∀ σ : Qb →+* Ql B.p, HasEmbeddingParameter ((B.iC.toRingHom.comp σ).comp (algebraMap K Qb)) χ {(2 * k σ, 0)}) ∧
  ∀ (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ →
    (∀ e, ∃ a : Multiset ℤ, HasEmbeddingParameter e φ (a.map fun x => (2 * x, 0))) → ∃ ρ, IsCentralCharacterAvatar B φ ρ ∧
      ∀ w a P f, (B.p : 𝓞 K) ∉ w.asIdeal → SatAt w φ a → Lies P w → IsFrob K P f → B.iC ((ρ f⁻¹).val 0 0) = a.prod
end ArtinGalois.Fam
