import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ConjugateFormPolarization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

def FamilyCountHypotheses : Prop := ArtinGalois.BaseChangeLemmaOfInputs.PolLoc ∧ ArtinGalois.BaseChangeLemmaOfInputs.CenInf ∧ ArtinGalois.BaseChangeLemmaOfInputs.EllPar ∧ ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate ∧ ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent ∧ ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc ∧ ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform ∧ ArtinGalois.BaseChangeIntermediate.NearPar ∧ WeilDeligneDictionary.Conductors ∧ ArtinGalois.LocalGlobalCompatibilityInputs.One ∧ ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm ∧ ArtinGalois.LocalGlobalCompatibilityInputs.CompOne ∧
  Tree ∧ BrumleyThornerZaman ∧ ArtinGalois.EllipticPrimeRank.E1 ∧ EllipticParameterPrimeRank

section acc
variable (pr : FamilyCountHypotheses)
include pr
theorem FamilyCountHypotheses.polLoc : ArtinGalois.BaseChangeLemmaOfInputs.PolLoc := pr.1
theorem FamilyCountHypotheses.cenInf : ArtinGalois.BaseChangeLemmaOfInputs.CenInf := pr.2.1
theorem FamilyCountHypotheses.ellPar : ArtinGalois.BaseChangeLemmaOfInputs.EllPar := pr.2.2.1
theorem FamilyCountHypotheses.sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate := pr.2.2.2.1
theorem FamilyCountHypotheses.awCond : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent := pr.2.2.2.2.1
theorem FamilyCountHypotheses.spanLoc : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc := pr.2.2.2.2.2.1
theorem FamilyCountHypotheses.scFin : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform := pr.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.nearPar : ArtinGalois.BaseChangeIntermediate.NearPar := pr.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.cond : WeilDeligneDictionary.Conductors := pr.2.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.one : ArtinGalois.LocalGlobalCompatibilityInputs.One := pr.2.2.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.hkForm : ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm := pr.2.2.2.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.compOne : ArtinGalois.LocalGlobalCompatibilityInputs.CompOne := pr.2.2.2.2.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.tree : Tree := pr.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.brumleyThornerZaman₂ : BrumleyThornerZaman := pr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.e1 : ArtinGalois.EllipticPrimeRank.E1 := pr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem FamilyCountHypotheses.e2 : EllipticParameterPrimeRank := pr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end acc

def DeepIso {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) (t t' : Tw.Dat) : Prop :=
  ∃ (f f' : RamanujanSelberg.Form k) (hf : f.n = Tw.N) (hf' : f'.n = Tw.N), Tw.Member e t f ∧ Tw.Member e t' f' ∧
    ∀ w ∈ Tw.Sd, ∃ σ σ', ArtinGalois.Aut.Loc w f.φ σ ∧ ArtinGalois.Aut.Loc w f'.φ σ' ∧
      LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)

def IsUnramifiedCharacter₂ {x : LocalCorrespondence.LF} (χ : x.Kˣ →* ℂˣ) : Prop := ∀ z : x.Kˣ, Valued.v (z : x.K) = 1 → χ z = 1

def UnrTw {x : LocalCorrespondence.LF} {n : ℕ} (σ τ : LocalCorrespondence.Irr x n) : Prop := ∃ χ : x.Kˣ →* ℂˣ, IsUnramifiedCharacter₂ χ ∧ σ.IsDetCharacterTwist χ τ

def TwAt {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (H : Finset (RamanujanSelberg.Pl k)) (e : ℕ) (t t' : Tw.Dat) : Prop :=
  ∃ (f f' : RamanujanSelberg.Form k) (hf : f.n = Tw.N) (hf' : f'.n = Tw.N), Tw.Member e t f ∧ Tw.Member e t' f' ∧
    ∀ w ∈ H, ∃ σ σ', ArtinGalois.Aut.Loc w f.φ σ ∧ ArtinGalois.Aut.Loc w f'.φ σ' ∧
      UnrTw (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)

def SameCC {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) (t t' : Tw.Dat) : Prop :=
  ∃ (f f' : RamanujanSelberg.Form k) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ), Tw.Member e t f ∧ Tw.Member e t' f' ∧ ArtinGalois.PW.HasCentralCharacter₂ f ω ∧ ArtinGalois.PW.HasCentralCharacter₂ f' ω

def FloorFinP : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k →
  ∀ (Tw : Tower2 k) (e : ℕ), (Tw.Floor e).Finite

def MembersShareCentralCharacter : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (Tw : Tower2 k) (e : ℕ)
  (t : Tw.Dat) (f f' : RamanujanSelberg.Form k) (ω ω' : (RamanujanSelberg.Ad k)ˣ → ℂ), Tw.Member e t f → Tw.Member e t f' →
    ArtinGalois.PW.HasCentralCharacter₂ f ω → ArtinGalois.PW.HasCentralCharacter₂ f' ω' → ω = ω'

def PolarizationHalfOfPlaces : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ Tw : Tower2 k,
  ∃ H ⊆ Tw.Sd, (∀ w ∈ Tw.Sd, w ∈ H ∨ ∃ w₀ ∈ H, UnitaryTraceFormula.IsConjugatePlace w₀ w) ∧ (∀ e, Tw.T e = (∏ w ∈ H, RamanujanSelberg.q w ^ e) ^ 2) ∧
    ∀ (e : ℕ) (t t' : Tw.Dat) (f f' : RamanujanSelberg.Form k) (hf : f.n = Tw.N) (hf' : f'.n = Tw.N),
      Tw.Member e t f → Tw.Member e t' f' →
      (∀ w ∈ H, ∃ σ σ', ArtinGalois.Aut.Loc w f.φ σ ∧ ArtinGalois.Aut.Loc w f'.φ σ' ∧
        LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)) → DeepIso Tw e t t'

def CompEllP : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (Tw : Tower2 k)
  (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) (hf : f.n = Tw.N), Tw.Member e t f → ∀ w ∈ Tw.Sd, ∀ σ, ArtinGalois.Aut.Loc w f.φ σ →
    ArtinGalois.EllipticPrimeRank.Ell e (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) ∧ ∃ ω, (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N).IsCentralCharacter ω

def LocCountP : Prop := ArtinGalois.EllipticPrimeRank.E1 → ∀ (x : LocalCorrespondence.LF) (n : ℕ), 1 ≤ n → ∃ C : ℝ, ∀ (e m : ℕ) (σ : Fin m → LocalCorrespondence.Irr x n),
  (∀ i, ArtinGalois.EllipticPrimeRank.Ell e (σ i) ∧ ∃ ω, (σ i).IsCentralCharacter ω) → (∀ i j, UnrTw (σ i) (σ j) → i = j) →
    (m : ℝ) ≤ C * (x.q : ℝ) ^ (e * n)

def TwFibreP : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (Tw : Tower2 k)
  (H : Finset (RamanujanSelberg.Pl k)), H ⊆ Tw.Sd → (∀ w ∈ Tw.Sd, w ∈ H ∨ ∃ w₀ ∈ H, UnitaryTraceFormula.IsConjugatePlace w₀ w) → ∃ M : ℝ, ∀ (e : ℕ) (s : Finset Tw.Dat), (↑s : Set Tw.Dat) ⊆ Tw.Floor e →
    (∀ t ∈ s, ∀ t' ∈ s, TwAt Tw H e t t') → (∀ t ∈ s, ∀ t' ∈ s, DeepIso Tw e t t' → t = t') → (s.card : ℝ) ≤ M

def CenBoundP : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ Tw : Tower2 k,
  ∃ M : ℝ, ∀ (e : ℕ) (s : Finset Tw.Dat), (↑s : Set Tw.Dat) ⊆ Tw.Floor e →
    (∀ t ∈ s, ∀ t' ∈ s, DeepIso Tw e t t') → (∀ t ∈ s, ∀ t' ∈ s, SameCC Tw e t t' → t = t') → (s.card : ℝ) ≤ M

def BoundedSupercuspidalFamilyCount : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ Tw : Tower2 k,
  ∃ M : ℝ, ∀ (e : ℕ) (s : Finset Tw.Dat), (↑s : Set Tw.Dat) ⊆ Tw.Floor e →
    (∀ t ∈ s, ∀ t' ∈ s, DeepIso Tw e t t' ∧ SameCC Tw e t t') →
    (∀ t ∈ s, ∀ t' ∈ s, ArtinGalois.PW.SameFam Tw e t t' → t = t') → (s.card : ℝ) ≤ M

def FamilyRelationsAreEquivalences : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (Tw : Tower2 k) (e : ℕ),
  ∀ t ∈ Tw.Floor e, ∀ t' ∈ Tw.Floor e, ∀ t'' ∈ Tw.Floor e,
    (ArtinGalois.PW.SameFam Tw e t t ∧ (ArtinGalois.PW.SameFam Tw e t t' → ArtinGalois.PW.SameFam Tw e t' t'' → ArtinGalois.PW.SameFam Tw e t t'') ∧
      (ArtinGalois.PW.SameFam Tw e t t' → ArtinGalois.PW.SameFam Tw e t' t)) ∧
    (DeepIso Tw e t t ∧ (DeepIso Tw e t t' → DeepIso Tw e t' t'' → DeepIso Tw e t t'') ∧
      (DeepIso Tw e t t' → DeepIso Tw e t' t))

def DeepClassesP : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k →
  ∀ Tw : Tower2 k, ∃ C : ℝ, ∀ (e : ℕ) (s : Finset Tw.Dat), (↑s : Set Tw.Dat) ⊆ Tw.Floor e →
    (∀ t ∈ s, ∀ t' ∈ s, DeepIso Tw e t t' → t = t') → (s.card : ℝ) ≤ C * Tw.T e ^ ((Tw.N : ℝ) / 2)

def DeepFibreP : Prop := FamilyCountHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k →
  ∀ Tw : Tower2 k, ∃ C : ℝ, ∀ (e : ℕ) (s : Finset Tw.Dat), (↑s : Set Tw.Dat) ⊆ Tw.Floor e →
    (∀ t ∈ s, ∀ t' ∈ s, DeepIso Tw e t t') → (∀ t ∈ s, ∀ t' ∈ s, ArtinGalois.PW.SameFam Tw e t t' → t = t') → (s.card : ℝ) ≤ C

end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.FamilyCount
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

theorem pigeon {α : Type*} (s : Finset α) (R : α → α → Prop)
    (hr : ∀ a ∈ s, R a a) (hs : ∀ a ∈ s, ∀ b ∈ s, R a b → R b a)
    (ht : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, R a b → R b c → R a c) (A B : ℝ)
    (hA : ∀ u ⊆ s, (∀ a ∈ u, ∀ b ∈ u, R a b → a = b) → (u.card : ℝ) ≤ A)
    (hB : ∀ u ⊆ s, (∀ a ∈ u, ∀ b ∈ u, R a b) → (u.card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ (⌈B⌉₊ : ℝ) * A := by
  set cls : α → Finset α := fun a => s.filter (R a ·) with hcls
  have key : ∀ a ∈ s, ∀ b ∈ s, R a b → cls a = cls b := by
    intro a ha b hb hab
    ext x
    simp only [hcls, Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, ht b hb a ha x hx (hs a ha b hb hab) h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, ht a ha b hb x hx hab h⟩
  have hmem : ∀ a ∈ s, a ∈ cls a := fun a ha => by simp [hcls, ha, hr a ha]
  have h1 : s.card ≤ ⌈B⌉₊ * (s.image cls).card := by
    apply Finset.card_le_mul_card_image
    intro c hc
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 hc
    have hsub : s.filter (fun a => cls a = cls a0) ⊆ s := Finset.filter_subset _ _
    have hpair : ∀ x ∈ s.filter (fun a => cls a = cls a0), ∀ y ∈ s.filter (fun a => cls a = cls a0), R x y := by
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      have hx' : x ∈ cls a0 := hx.2 ▸ hmem x hx.1
      have hy' : y ∈ cls a0 := hy.2 ▸ hmem y hy.1
      simp only [hcls, Finset.mem_filter] at hx' hy'
      exact ht x hx.1 a0 ha0 y hy.1 (hs a0 ha0 x hx.1 hx'.2) hy'.2
    have := hB _ hsub hpair
    exact_mod_cast (Nat.cast_le.1 (this.trans (Nat.le_ceil B)) : _)
  have h2 : ((s.image cls).card : ℝ) ≤ A := by
    set I := s.image cls
    let rep : I → α := fun c => (Finset.mem_image.1 c.2).choose
    have hrep : ∀ c : I, rep c ∈ s ∧ cls (rep c) = c.1 := fun c => (Finset.mem_image.1 c.2).choose_spec
    have hinj : Function.Injective rep := by
      intro c d h
      apply Subtype.ext
      rw [← (hrep c).2, ← (hrep d).2, h]
    set u := I.attach.image rep
    have hu : u ⊆ s := by
      intro a ha
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
      exact (hrep c).1
    have hcard : u.card = I.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hp : ∀ a ∈ u, ∀ b ∈ u, R a b → a = b := by
      intro a ha b hb hab
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hb
      have := key _ (hrep c).1 _ (hrep d).1 hab
      rw [(hrep c).2, (hrep d).2] at this
      rw [Subtype.ext this]
    have := hA u hu hp
    rwa [hcard] at this
  calc (s.card : ℝ) ≤ ((⌈B⌉₊ * (s.image cls).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (⌈B⌉₊ : ℝ) * (s.image cls).card := by push_cast; ring
    _ ≤ (⌈B⌉₊ : ℝ) * A := by gcongr

end ArtinGaloisProofs.FamilyCount

namespace ArtinGaloisProofs.FamilyCount
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

theorem fam_eq {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} (i j : ArtinGalois.PW.Fam Tw)
    (h1 : i.1 = j.1) (h2 : i.2.1 = j.2.1) : i = j := by
  obtain ⟨e1, F1, hF1⟩ := i
  obtain ⟨e2, F2, hF2⟩ := j
  simp only at h1 h2
  subst h1 h2
  rfl

theorem famCount_of (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hF : ArtinGalois.AutomorphicHeckeAnalysis.FloorFinP) (hQ : ArtinGalois.AutomorphicHeckeAnalysis.FamilyRelationsAreEquivalences) (hD : ArtinGalois.AutomorphicHeckeAnalysis.DeepClassesP)
    (hB : ArtinGalois.AutomorphicHeckeAnalysis.DeepFibreP) : ArtinGalois.BaseChangeLemmaOfInputs.FamCount := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.FamCount
  intro k _ _ hk Tw
  obtain ⟨C3, hC3⟩ := hD pr k hk Tw
  obtain ⟨C4, hC4⟩ := hB pr k hk Tw
  refine ⟨(⌈C4⌉₊ : ℝ) * C3, fun e => ?_⟩
  have hfl : (Tw.Floor e).Finite := hF pr k hk Tw e
  have hEq := hQ pr k hk Tw e
  set S := {i : ArtinGalois.PW.Fam Tw | i.1 = e} with hS
  let rep : ArtinGalois.PW.Fam Tw → Tw.Dat := fun i => i.2.2.choose
  have hrep : ∀ i ∈ S, rep i ∈ Tw.Floor e ∧ i.2.1 = {t' ∈ Tw.Floor e | ArtinGalois.PW.SameFam Tw e (rep i) t'} := by
    intro i hi
    obtain ⟨e', F, hF'⟩ := i
    simp only [hS, Set.mem_setOf_eq] at hi
    subst hi
    exact hF'.choose_spec
  have hcls : ∀ t ∈ Tw.Floor e, ∀ t' ∈ Tw.Floor e, ArtinGalois.PW.SameFam Tw e t t' →
      {x ∈ Tw.Floor e | ArtinGalois.PW.SameFam Tw e t x} = {x ∈ Tw.Floor e | ArtinGalois.PW.SameFam Tw e t' x} := by
    intro t ht t' ht' h
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx, hh⟩
      exact ⟨hx, (hEq t' ht' t ht x hx).1.2.1 ((hEq t ht t' ht' t' ht').1.2.2 h) hh⟩
    · rintro ⟨hx, hh⟩
      exact ⟨hx, (hEq t ht t' ht' x hx).1.2.1 h hh⟩
  have hinj : Set.InjOn rep S := by
    intro i hi j hj h
    apply fam_eq i j (hi.trans hj.symm)
    rw [(hrep i hi).2, (hrep j hj).2, h]
  have himg : rep '' S ⊆ Tw.Floor e := by
    rintro _ ⟨i, hi, rfl⟩; exact (hrep i hi).1
  have hfin : (rep '' S).Finite := hfl.subset himg
  have hSfin : S.Finite := Set.Finite.of_finite_image hfin hinj
  refine ⟨hfl, hSfin, ?_⟩
  rw [← Set.ncard_image_of_injOn hinj, Set.ncard_eq_toFinset_card _ hfin]
  set s := hfin.toFinset
  have hs : (↑s : Set Tw.Dat) ⊆ Tw.Floor e := by
    intro x hx; exact himg (hfin.mem_toFinset.1 hx)
  have hsep : ∀ t ∈ s, ∀ t' ∈ s, ArtinGalois.PW.SameFam Tw e t t' → t = t' := by
    intro t ht t' ht' h
    obtain ⟨i, hi, rfl⟩ := hfin.mem_toFinset.1 ht
    obtain ⟨j, hj, rfl⟩ := hfin.mem_toFinset.1 ht'
    have : i = j := fam_eq i j (hi.trans hj.symm) (by
      rw [(hrep i hi).2, (hrep j hj).2]
      exact hcls _ (hrep i hi).1 _ (hrep j hj).1 h)
    rw [this]
  have := pigeon s (ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e)
    (fun a ha => ((hEq a (hs ha) a (hs ha) a (hs ha)).2.1))
    (fun a ha b hb h => (hEq a (hs ha) b (hs hb) a (hs ha)).2.2.2 h)
    (fun a ha b hb c hc h h' => (hEq a (hs ha) b (hs hb) c (hs hc)).2.2.1 h h')
    (C3 * Tw.T e ^ ((Tw.N : ℝ) / 2)) C4
    (fun u hu hp => hC3 e u ((Finset.coe_subset.2 hu).trans hs) hp)
    (fun u hu hp => hC4 e u ((Finset.coe_subset.2 hu).trans hs) hp
      (fun a ha b hb h => hsep a (hu ha) b (hu hb) h))
  calc (s.card : ℝ) ≤ (⌈C4⌉₊ : ℝ) * (C3 * Tw.T e ^ ((Tw.N : ℝ) / 2)) := this
    _ = (⌈C4⌉₊ : ℝ) * C3 * Tw.T e ^ ((Tw.N : ℝ) / 2) := by ring

end ArtinGaloisProofs.FamilyCount

namespace ArtinGaloisProofs.FamilyCount
theorem head_of (hF : ArtinGalois.AutomorphicHeckeAnalysis.FloorFinP) (hQ : ArtinGalois.AutomorphicHeckeAnalysis.FamilyRelationsAreEquivalences) (hD : ArtinGalois.AutomorphicHeckeAnalysis.DeepClassesP)
    (hB : ArtinGalois.AutomorphicHeckeAnalysis.DeepFibreP) : ArtinGalois.BaseChangeLemmaOfInputs.AFamCount := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.AFamCount ArtinGalois.BaseChangeLemmaOfInputs.NFamCount2 ArtinGalois.BaseChangeLemmaOfInputs.MFamCount ArtinGalois.BaseChangeLemmaOfInputs.JFamCount ArtinGalois.BaseChangeLemmaOfInputs.HFamCount ArtinGalois.BaseChangeLemmaOfInputs.GFamCount
    ArtinGalois.BaseChangeLemmaOfInputs.FFamCount ArtinGalois.BaseChangeLemmaOfInputs.NFamCount
  intro pl ci ep st aw sl sc a b c d g tr brumleyThornerZaman₂ e1 e2
  exact famCount_of ⟨pl, ci, ep, st, aw, sl, sc, a, b, c, d, g, tr, brumleyThornerZaman₂, e1, e2⟩ hF hQ hD hB
end ArtinGaloisProofs.FamilyCount
