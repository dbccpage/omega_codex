import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.Statements.CMFields.BaseChange
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.RepresentationTheory.BrauerInduction.NilpotentSubgroups
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)
section defs
variable {k K : Fld} [NumberField k] [NumberField K]
def Unr (k L : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal k ≤ Gal L
inductive Chain : Fld → Fld → Prop
  | refl (E : Fld) : Chain E E
  | step (E E' E'' : Fld) [NumberField E'] [NumberField E''] (d : ℕ) (s σ η) (C : CycExt E' E'' d s σ η) :
      Chain E E' → d.Prime → Chain E E''
def IsDec (k L E : Fld) (P : Ideal Zb) : Prop := k ≤ E ∧ E ≤ L ∧ Gal E = (Dec P ⊓ Gal k) ⊔ Gal L
def inducedEulerFactor (h : k ≤ K) (B : Isob K) (v : AutomorphicTensorProduct.Pl k) : Polynomial ℂ := ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI B w))
def heckeCharIsobaric (χ : Hecke k) : Isob k := {cf χ.cusp one_pos}
def AIx (h : k ≤ K) (R : Finset (AutomorphicTensorProduct.Pl k)) : Prop := ∀ B : Isob K, Unit B → (∀ w, und h w ∉ R → SphI B w) →
  ∃ A, Unit A ∧ ∀ v ∉ R, SphI A v ∧ eulerPolynomial₂ (satI A v) = inducedEulerFactor h B v
def BCx (h : k ≤ K) (R : Finset (AutomorphicTensorProduct.Pl k)) : Prop := ∀ A : Isob k, Unit A → (∀ v ∉ R, SphI A v) →
  ∃ A', Unit A' ∧ ∀ w, und h w ∉ R → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def sh (v : AutomorphicTensorProduct.Pl k) (f j : ℕ) : ℂ := 2 * Real.pi * Complex.I * j / (f * Real.log (SymplecticTransfer.qv v))
def NRc (h : k ≤ K) (A B : Isob k) (A' B' : Isob K) (w : AutomorphicTensorProduct.Pl K) (c : ℂ) : Prop := c ≠ 0 ∧
  ∀ χ : Chr (ptV k (und h w)), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A' B' w (cN h w χ))
    fun s => c * ∏ j ∈ Finset.range (fd h w), isobaricTwistedLocalGamma A B (und h w) χ (s + sh (und h w) (fd h w) j)
def LocalBaseChangeRelation (h : k ≤ K) (A B : Isob k) (A' B' : Isob K) (w : AutomorphicTensorProduct.Pl K) : Prop := ∃ c, NRc h A B A' B' w c
def Sys (L : Fld) (A : Isob k) : Prop := Unit A ∧ ∀ (E : Fld) [NumberField E] (h : k ≤ E), E ≤ L → ∃ A', Unit A' ∧ WBC h A A'
end defs
structure CyclicPrimeStepSquare (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) where
  k' : Fld
  K' : Fld
  [nf : NumberField k']
  [nf' : NumberField K']
  [cm : IsCMField k']
  [cm' : IsCMField K']
  d : ℕ
  s : G
  σ : k' ≃+* k'
  η : Hecke k
  C : CycExt k k' d s σ η
  t : G
  τ : K' ≃+* K'
  D : CycExt K K' d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)
  h' : k' ≤ K'
  pr : d.Prime
  cp : ∀ a, τ (incl h' a) = incl h' (σ a)
  pl : ∀ w' : AutomorphicTensorProduct.Pl k', SplitIn C.le (und C.le w') → ∀ w, und h w = und C.le w' →
    SplitIn D.le w ∧ ∃! x, und h' x = w' ∧ und D.le x = w
attribute [instance] CyclicPrimeStepSquare.nf CyclicPrimeStepSquare.nf' CyclicPrimeStepSquare.cm CyclicPrimeStepSquare.cm'
def F0 : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K], k ≤ K → Base K ∧
  (∀ (E : Fld) [NumberField E], k ≤ E → E ≤ K → IsCMField E) ∧
  (∃ (L : Fld) (_ : NumberField L) (_ : IsCMField L), K ≤ L ∧ GalOver k L) ∧
  ∀ (K' : Fld) [NumberField K'] [IsCMField K'], k ≤ K' → ∃ _ : NumberField (K ⊔ K' : Fld), IsCMField (K ⊔ K' : Fld)
def F1 : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (g : GalOver k L),
  (∀ P hP, SplitIn g.1 (PolarisedDeformation.pt k P hP).v ↔ Dec P ⊓ Gal k ≤ Gal L) ∧
  (∀ P hP, UnrIn g.1 (PolarisedDeformation.pt k P hP).v ↔ Ine P ⊓ Gal k ≤ Gal L) ∧ (∀ᶠ v in cofinite, UnrIn g.1 v) ∧
  (∀ (E E' : Fld) [NumberField E] [NumberField E'] (h : E ≤ E') P hP, und h (PolarisedDeformation.pt E' P hP).v = (PolarisedDeformation.pt E P hP).v ∧
    (Dec P ⊓ Gal E ≤ Gal E' → fd h (PolarisedDeformation.pt E' P hP).v = 1) ∧
    (k ≤ E → E' ≤ L → SplitIn g.1 (PolarisedDeformation.pt k P hP).v → SplitIn h (PolarisedDeformation.pt E P hP).v)) ∧
  (∀ P hP P' hP', (PolarisedDeformation.pt k P hP).v = (PolarisedDeformation.pt k P' hP').v → ∃ s ∈ Gal k, P' = s • P) ∧
  (∀ v : AutomorphicTensorProduct.Pl k, ∃ P hP, (PolarisedDeformation.pt k P hP).v = v) ∧
  ∀ P : Ideal Zb, P.IsMaximal → ∃ E, IsDec k L E P ∧ (Ine P ⊓ Gal k ≤ Gal L → ∀ E', E ≤ E' → E' ≤ L → Chain E E')
def CyclicStepTranslation : Prop := ∀ (k K L k' : Fld) [NumberField k] [NumberField K] [NumberField L] [NumberField k'] [IsCMField k']
  [NumberField (K ⊔ k' : Fld)] [IsCMField (K ⊔ k' : Fld)] (h : k ≤ K) d s σ η (_ : CycExt k k' d s σ η), d.Prime → K ≤ L →
  GalOver k L → LinearlyDisjointFromGalois k k' L → ∃ Q : CyclicPrimeStepSquare k K h, Q.k' = k' ∧ Q.K' = K ⊔ k'
def CyclicStepLowersDecomposition : Prop := ∀ (k₀ L : Fld) [NumberField k₀] [IsCMField k₀] [NumberField L] [IsCMField L], GalOver k₀ L →
  ∃ μ : Fld → Set (Ideal Zb) → ℕ, ∀ (k : Fld) [NumberField k] [IsCMField k] (R : Finset (AutomorphicTensorProduct.Pl k)), k₀ ≤ k → IsUnramifiedCMField k →
    (∀ v ∈ R, Split v ∧ cv v ∈ R) → (∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl k)), Dec P ⊓ Gal k ≤ Gal L) ∨
    ∀ U : Finset (AutomorphicTensorProduct.Pl k), ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (d : ℕ) (s σ η : _) (C : CycExt k k' d s σ η),
      d.Prime ∧ IsUnramifiedCMField k' ∧ LinearlyDisjointFromGalois k k' (L ⊔ k) ∧ (∀ v ∈ U, v ∉ R → SplitIn C.le v) ∧
      μ k' (ovr (↑R : Set (AutomorphicTensorProduct.Pl k))) < μ k (ovr (↑R : Set (AutomorphicTensorProduct.Pl k)))
abbrev Phi : Type := ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → Finset (AutomorphicTensorProduct.Pl k) → Prop
def Good (Φ : Phi) : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K L : Fld) [NumberField K] [IsCMField K] [NumberField L] [IsCMField L]
  (h : k ≤ K) (g : GalOver k L) (R : Finset (AutomorphicTensorProduct.Pl k)), K ≤ L → Unr k L → (∀ v ∈ R, Split v ∧ cv v ∈ R ∧ SplitIn g.1 v) → Φ k K h R
def Down (Φ : Phi) : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K) (R : Finset (AutomorphicTensorProduct.Pl k)),
  (∀ U : Finset (AutomorphicTensorProduct.Pl k), ∃ Q : CyclicPrimeStepSquare k K h, (∀ v ∈ U, v ∉ R → SplitIn Q.C.le v) ∧ Φ Q.k' Q.K' Q.h' (R.biUnion (ov Q.C.le))) →
  Φ k K h R
def All (Φ : Phi) : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K) (R₀ : Finset (AutomorphicTensorProduct.Pl k)),
  ∃ R, R₀ ⊆ R ∧ Φ k K h R
def FieldInductionPrinciple : Prop := ∀ Φ : Phi, Good Φ → Down Φ → All Φ
def BrG : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L], GalOver k L → Unr k L → ∃ Fp Fm : Multiset (UnitaryHeckeCharacterOver k),
  (∀ c ∈ Fp + Fm, c.K ≤ L ∧ (∀ E, c.K ≤ E → E ≤ L → Chain c.K E) ∧
    ∀ w, ∃ z, lch c.χ w = nu _ z ∧ satI (heckeCharIsobaric c.χ) w = {(SymplecticTransfer.qv w : ℂ) ^ (-z)}) ∧
  ∀ v, (Fp.map fun c => inducedEulerFactor c.le (heckeCharIsobaric c.χ) v).prod = (1 - Polynomial.X) * (Fm.map fun c => inducedEulerFactor c.le (heckeCharIsobaric c.χ) v).prod
def PatchH : Prop := ∀ (k : Fld) [NumberField k] (Gd : Set (AutomorphicTensorProduct.Pl k)) (Q : AutomorphicTensorProduct.Pl k → Multiset ℂ → Prop)
  (𝓕 : Set (Hecke k × ℕ × Isob k)), (∀ p ∈ 𝓕, 0 < p.2.1 ∧ p.1.pow p.2.1 = Hecke.one k ∧ UH p.1 ∧ Unit p.2.2 ∧
    ∀ q ∈ 𝓕, twistOrbitSum q.1 q.2.1 (twistOrbitSum p.1 p.2.1 p.2.2) = twistOrbitSum p.1 p.2.1 (twistOrbitSum q.1 q.2.1 q.2.2)) →
  (∀ U : Finset (AutomorphicTensorProduct.Pl k), ∃ p ∈ 𝓕, ∀ v ∈ U, v ∈ Gd → p.1.loc v = 1 ∧ SphI p.2.2 v ∧ Q v (satI p.2.2 v)) →
  ∃ X, Unit X ∧ ∀ v ∈ Gd, SphI X v ∧ Q v (satI X v)
def InductionDescent₃ : Prop := Down fun _ _ _ _ h R => AIx h R
def BaseChangeDescent₂ : Prop := Down fun _ _ _ _ h R => BCx h R
def TrC : Prop := ∀ (E E' : Fld) [NumberField E] [NumberField E'] (e : E ≃+* E') (A : Isob E), Unit A → ∃ A' : Isob E', Unit A' ∧
  ∀ w', (∃ ε, IsSplitCompletionIso e.toRingHom (below e.toRingHom w') w' ε) ∧ satI A' w' = satI A (below e.toRingHom w') ∧
    ∀ ε, IsSplitCompletionIso e.toRingHom (below e.toRingHom w') w' ε →
      isobaricSupport A' w' = (isobaricSupport A (below e.toRingHom w')).map (pull ε.symm.toRingHom)
def NRs : Prop := ∀ (k E E' : Fld) [NumberField k] [NumberField E] [NumberField E'] (h : k ≤ E) (h' : k ≤ E') (s : G) P hP hP'
  (A B : Isob k) (A₁ B₁ : Isob E) (A₂ B₂ : Isob E'), s ∈ Gal k → (∀ g, g ∈ Gal E ↔ s * g * s⁻¹ ∈ Gal E') → Unit A₁ → Unit B₁ →
  Unit A₂ → Unit B₂ → WBC h A A₁ → WBC h B B₁ → WBC h' A A₂ → WBC h' B B₂ →
  ∀ (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)), und h (PolarisedDeformation.pt E P hP).v = v → Continuous χ →
    MeromorphicEq (isobaricTwistedLocalGamma A₂ B₂ (PolarisedDeformation.pt E' (s • P) hP').v (cN h' _ χ)) (isobaricTwistedLocalGamma A₁ B₁ (PolarisedDeformation.pt E P hP).v (cN h _ χ))
def NRt : Prop := ∀ (k E E' : Fld) [NumberField k] [NumberField E] [NumberField E'] (h : k ≤ E) (h' : E ≤ E')
  (A B : Isob k) (A₁ B₁ : Isob E) (A₂ B₂ : Isob E') (x : AutomorphicTensorProduct.Pl E'), LocalBaseChangeRelation (le_refl k) A B A B (und (h.trans h') x) ∧
  (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicOn (isobaricTwistedLocalGamma A B v χ) Set.univ ∧ (∀ s, meromorphicOrderAt (isobaricTwistedLocalGamma A B v χ) s ≠ ⊤) ∧
    (∀ z, MeromorphicEq (isobaricTwistedLocalGamma A B v (χ * nu _ z)) fun s => isobaricTwistedLocalGamma A B v χ (s + z)) ∧
    ∀ z z' : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-z) = (SymplecticTransfer.qv v : ℂ) ^ (-z') →
      MeromorphicEq (fun s => isobaricTwistedLocalGamma A B v χ (s + z)) fun s => isobaricTwistedLocalGamma A B v χ (s + z')) ∧
  (LocalBaseChangeRelation h' A₁ B₁ A₂ B₂ x → (LocalBaseChangeRelation h A B A₁ B₁ (und h' x) → LocalBaseChangeRelation (h.trans h') A B A₂ B₂ x) ∧
    (fd h' x = 1 → LocalBaseChangeRelation (h.trans h') A B A₂ B₂ x → LocalBaseChangeRelation h A B A₁ B₁ (und h' x)))
def UnramifiedCyclicStep : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ _ _ _ _ C => ∀ (A B : Isob k) (A' B' : Isob k') (w : AutomorphicTensorProduct.Pl k'), Unit A → Unit B →
  Unit A' → Unit B' → WBC C.le A A' → WBC C.le B B' → UnrIn C.le (und C.le w) → LocalBaseChangeRelation C.le A B A' B' w
def ForallGaloisCMConfigurations (P : ∀ (k L : Fld) [NumberField k] [IsCMField k] [NumberField L] [IsCMField L], GalOver k L → Prop) : Prop :=
  TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (L : Fld) [NumberField L] [IsCMField L] (g : GalOver k L), Unr k L → P k L g
def SubextensionChains : Prop := ForallGaloisCMConfigurations fun k L _ _ _ _ _ => ∀ (E E' : Fld) [NumberField E] [NumberField E'] (h₀ : k ≤ E) (h : E ≤ E')
  (A B : Isob k) (A₁ B₁ : Isob E) (A₂ B₂ : Isob E') (x : AutomorphicTensorProduct.Pl E'), E' ≤ L → Chain E E' → Sys L A → Sys L B → Unit A₁ → Unit B₁ →
  Unit A₂ → Unit B₂ → WBC h₀ A A₁ → WBC h₀ B B₁ → WBC (h₀.trans h) A A₂ → WBC (h₀.trans h) B B₂ → LocalBaseChangeRelation h A₁ B₁ A₂ B₂ x
def DecompositionFieldRelation : Prop := ForallGaloisCMConfigurations fun k L _ _ _ _ _ => ∀ (E : Fld) [NumberField E] P hP (D : IsDec k L E P) (A B : Isob k) (A' B' : Isob E),
  Sys L A → Sys L B → Unit A' → Unit B' → WBC D.1 A A' → WBC D.1 B B' → LocalBaseChangeRelation D.1 A B A' B' (PolarisedDeformation.pt E P hP).v
def SystemGammaFactors : Prop := ForallGaloisCMConfigurations fun k L _ _ _ _ _ => ∀ (K : Fld) [NumberField K] (h : k ≤ K) (A B : Isob k) (A' B' : Isob K) (w : AutomorphicTensorProduct.Pl K),
  K ≤ L → Sys L A → Sys L B → Unit A' → Unit B' → WBC h A A' → WBC h B B' → LocalBaseChangeRelation h A B A' B' w
def NBc : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), Unr k K → ∀ lam : AutomorphicTensorProduct.Pl K → ℂ,
  (∀ w, NRc h (oneI k) (oneI k) (oneI K) (oneI K) w (lam w)) → (∀ᶠ w in cofinite, lam w = 1) ∧
  ∀ (A : Isob k) (A' : Isob K) w c, Unit A → Unit A' → WBC h A A' → NRc h A (oneI k) A' (oneI K) w c → c = lam w ^ rank A
end CMBaseChange
end
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct

theorem finiteDimensional_rat_of_le {a b : Fld} [FiniteDimensional ℚ b] (h : a ≤ b) : FiniteDimensional ℚ a :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective

theorem field_le_of_gal_le {a b : Fld} [FiniteDimensional ℚ b] (l : Gal b ≤ Gal a) : a ≤ b :=
  fun x hx => CharactersWithLocalConditions.mem_of_fixed fun g hg => mem_Gal.1 (l hg) x hx

theorem exists_cycExt_of_relIndex_prime {E F : Fld} [NumberField E] [NumberField F] (le : E ≤ F)
    (nm : ∀ g ∈ Gal E, ∀ h ∈ Gal F, g * h * g⁻¹ ∈ Gal F) {d : ℕ} (hd : d.Prime) (hi : (Gal F).relIndex (Gal E) = d) :
    ∃ s σ η, CycExt E F d s σ η := by
  subst hi
  let N := (Gal F).subgroupOf (Gal E)
  have : N.Normal := ⟨fun a ha g => nm g g.2 a ha⟩
  have : Fact (Nat.card (Gal E ⧸ N)).Prime := ⟨hd⟩
  have cy : IsCyclic (Gal E ⧸ N) := isCyclic_of_prime_card rfl
  let e := zmodCyclicMulEquiv cy
  obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective N (e (Multiplicative.ofAdd 1))
  let ξ : Gal E →* Multiplicative (ZMod (Nat.card (Gal E ⧸ N))) := e.symm.toMonoidHom.comp (QuotientGroup.mk' N)
  let ξ' : G → Multiplicative (ZMod (Nat.card (Gal E ⧸ N))) := fun g => if h : g ∈ Gal E then ξ ⟨g, h⟩ else 1
  have v : ∀ g (h : g ∈ Gal E), ξ' g = ξ ⟨g, h⟩ := fun g h => dif_pos h
  obtain ⟨σ, η, C⟩ := AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity E F _ ξ' (s : G) hd le (fun a ha b hb => by
      rw [v a ha, v b hb, v _ (mul_mem ha hb), ← map_mul]; rfl)
    (fun g hg => by
      rw [v g hg]
      show e.symm (QuotientGroup.mk' N ⟨g, hg⟩) = 1 ↔ _
      rw [map_eq_one_iff _ e.symm.injective]
      exact QuotientGroup.eq_one_iff (N := N) _) s.2 (by
      rw [v _ s.2]
      show e.symm (QuotientGroup.mk' N s) = _
      rw [hs]; simp)
  exact ⟨s, σ, η, C⟩

theorem chain_of_nilpotent_galois_group {E L : Fld} [NumberField E] [FiniteDimensional ℚ L] (hL : E ≤ L) {H : Type} [Group H] [Finite H]
    [Group.IsNilpotent H] (π : Gal E →* H) (ps : Function.Surjective π) (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L)
    (F : Fld) (h1 : E ≤ F) (h2 : F ≤ L) : Chain E F := by
  let J : Subgroup H := ((Gal F).subgroupOf (Gal E)).map π
  have hJ : ∀ g : Gal E, (g : G) ∈ Gal F ↔ π g ∈ J := fun g => ⟨fun h => ⟨g, h, rfl⟩, fun ⟨g', a, b⟩ => by
    have : (π (g'⁻¹ * g)) = 1 := by rw [map_mul, map_inv, b, inv_mul_cancel]
    have m := Gal_anti h2 ((hπ _).1 this)
    have := mul_mem (show (g' : G) ∈ Gal F from a) m
    simpa using this⟩
  suffices T : ∀ F' : Fld, E ≤ F' → F' ≤ L → (∀ g : Gal E, (g : G) ∈ Gal F' ↔ π g ∈ J) → Chain E F' from T F h1 h2 hJ
  refine nil_chain_down J (fun K => ∀ F' : Fld, E ≤ F' → F' ≤ L → (∀ g : Gal E, (g : G) ∈ Gal F' ↔ π g ∈ K) → Chain E F')
    ?_ ?_
  · intro F' a b c
    have : FiniteDimensional ℚ F' := finiteDimensional_rat_of_le b
    obtain rfl : E = F' := le_antisymm a (field_le_of_gal_le fun g hg => (c ⟨g, hg⟩).2 (Subgroup.mem_top _))
    exact .refl _
  · intro K K' _ lt nr pr ih F' a b c
    obtain ⟨F'', fd, l1, l2, hE⟩ := _root_.ClassFieldsTheory.A.ex_E hL π hπ K'
    have fd' : FiniteDimensional ℚ F' := finiteDimensional_rat_of_le b
    have := nf F''
    have := nf F'
    have ll : F'' ≤ F' := field_le_of_gal_le fun g hg => by
      have gE := Gal_anti a hg
      exact (hE ⟨g, gE⟩).2 (lt.le ((c ⟨g, gE⟩).1 hg))
    let f : Gal F'' →* K' := (π.comp (Subgroup.inclusion (Gal_anti l1))).codRestrict _ fun g => (hE _).1 g.2
    have fs : Function.Surjective f := fun y => by
      obtain ⟨g, hg⟩ := ps y
      exact ⟨⟨g, (hE g).2 (hg ▸ y.2)⟩, Subtype.ext hg⟩
    have ci : (Gal F').relIndex (Gal F'') = K.relIndex K' := by
      have e : (Gal F').subgroupOf (Gal F'') = (K.subgroupOf K').comap f := by
        ext g
        exact c ⟨g, Gal_anti l1 g.2⟩
      rw [Subgroup.relIndex, e, Subgroup.index_comap_of_surjective _ fs]; rfl
    obtain ⟨s, σ, η, C⟩ := exists_cycExt_of_relIndex_prime ll (fun g hg h hh => by
      have gE := Gal_anti l1 hg
      have hE' := Gal_anti a hh
      have m := (Subgroup.normal_subgroupOf_iff_le_normalizer lt.le).1 nr ((hE ⟨g, gE⟩).1 hg)
      refine (c ⟨_, mul_mem (mul_mem gE hE') (inv_mem gE)⟩).2 ?_
      have := (Subgroup.mem_normalizer_iff.1 m (π ⟨h, hE'⟩)).1 ((c ⟨h, hE'⟩).1 hh)
      have e : π ⟨g * h * g⁻¹, mul_mem (mul_mem gE hE') (inv_mem gE)⟩ = π ⟨g, gE⟩ * π ⟨h, hE'⟩ * (π ⟨g, gE⟩)⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul]; rfl
      rw [e]; exact this) pr ci
    exact .step E F'' F' _ s σ η C (ih F'' l1 l2 hE) pr
end CMBaseChange
end
end
