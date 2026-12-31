import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CountDefs
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def adjoinPthRootsOfUnity (p : ℕ) (k : DworkFamily.St.Fld) : DworkFamily.St.Fld := k ⊔ IntermediateField.adjoin ℚ {z : DworkFamily.St.Qb | z ^ p = 1}

abbrev localGaloisGroupAt (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (g : 𝔾 p) : Subgroup (PadicHodge.Γ p) :=
  (C.B.fld (LimitField.ofField p k) g).fixingSubgroup

def IsWeilDeligneIrreducible {n : ℕ} (H : Subgroup (PadicHodge.Γ p)) (rW : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) : Prop :=
  Submodule.span (PadicHodge.Qp p) {M | ∃ γ ∈ H, ∃ a b : ℕ, PadicHodge.Deg γ a b ∧ rW γ = M} = ⊤

structure LocalEligibilityConditions (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (w : ℕ) (V : PadicHodge.LRep p C.N) (g : 𝔾 p) : Prop where
  pcrys : ∃ 𝒦 : PField p, IsGaloisTower₂ (C.B.fld (LimitField.ofField p k) g) 𝒦 ∧ IsCrys 𝒦 (hodge C w) V
  wd : ∃ rW, PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g) V rW 0 ∧ IsWeilDeligneIrreducible (localGaloisGroupAt C k g) rW

def DetUnr (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (V : PadicHodge.LRep p C.N) (g : 𝔾 p) : Prop :=
  ∃ rW, PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g) V rW 0 ∧ ∀ γ ∈ localGaloisGroupAt C k g, PadicHodge.Deg γ 0 0 → (rW γ).det = 1

structure Linked (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (f : RamanujanSelberg.Form k) (r : DworkFamily.St.Rep p C.N) : Prop where
  pol : ArtinGalois.Aut.Polarised f
  rank : f.n = C.N
  bel : ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension rank r)
  red : ArtinGalois.Data.RedIs (adjoinPthRootsOfUnity p k) r fun _ => (Polynomial.X - 1) ^ C.N
  det : ∀ g ∈ DworkFamily.St.Gal k, ‖(↑(r g) : Matrix (Fin C.N) (Fin C.N) (DworkFamily.St.Ql p)).det - 1‖ < 1
  unr : ∀ v : RamanujanSelberg.Pl k, (p : 𝓞 k) ∉ v.asIdeal → ArtinGalois.Aut.Unr v f.φ
  ord : ∀ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 → DworkFamily.St.IsCrystallineRep (localGaloisGroupAt C k g) (at' C r g) ∧
    (∀ τ, DworkFamily.St.HasHodgeTateWeightMultiset (localGaloisGroupAt C k g) (at' C r g) τ (ArtinGalois.Data.stepWeights C.b C.κ)) ∧
    ∀ i, 0 < i → i < C.N → ArtinGalois.Data.Break (localGaloisGroupAt C k g) (at' C r g) C.κ i
  v1 : ∃ g ∈ C.B.LimitFieldOfE, C.Moves g ∧ LocalEligibilityConditions C k w (at' C r g) g

structure IsPreEligible (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (r : DworkFamily.St.Rep p C.N) : Prop where
  rep : DworkFamily.St.IsRep k r
  unr : ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (p : AlgebraicIntegers₃) ∉ P → RegularReciprocity.St.UnrAt k P r
  dual : Conj (fun g : k.fixingSubgroup => (r (Qb.conj * g * Qb.conj)).val) fun g => (r g.1⁻¹).val.transpose
  res : ∀ g ∈ LimitField.ofField p k, (p : ℤ_[p]) ∣ eps p g - 1 → ∀ i j, ‖((r (toAbsoluteGalois p g)).val - 1) i j‖ < 1
  irr : Submodule.span (PadicAlgCl p) (Set.range fun g : k.fixingSubgroup => (r g).val) = ⊤
  ord : ∀ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 → ∃ T : (C.B.fld (.ofField p k) g).fixingSubgroup → Gal.Mat (2 * C.b) (PadicAlgCl p),
    Conj (fun s => (at' C r g s.1).val) T ∧ (∀ s i j, j < i → T s i j = 0) ∧ ∀ s, HasDeg s.1 0 → ∀ i, T s i i = toQ (epsL s.1) ^ C.h i
  v1 : ∃ g ∈ C.B.LimitFieldOfE, C.Moves g ∧ LocalEligibilityConditions C k w (at' C r g) g ∧ DetUnr C k (at' C r g) g


def twist {n : ℕ} (r : DworkFamily.St.Rep p n) (χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ) : DworkFamily.St.Rep p n := fun g =>
  Units.map (algebraMap (DworkFamily.St.Ql p) (Matrix (Fin n) (Fin n) (DworkFamily.St.Ql p))).toMonoidHom (χ g) * r g

structure TwChar (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (r : DworkFamily.St.Rep p C.N) (χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ) : Prop where
  mul : ∀ a ∈ DworkFamily.St.Gal k, ∀ b ∈ DworkFamily.St.Gal k, χ (a * b) = χ a * χ b
  cont : ContinuousOn (fun g => (χ g : DworkFamily.St.Ql p)) (DworkFamily.St.Gal k)
  fin : ∃ m : ℕ, 0 < m ∧ ∀ g ∈ DworkFamily.St.Gal k, χ g ^ m = 1
  prop : ∀ g ∈ DworkFamily.St.Gal k, ‖(χ g : DworkFamily.St.Ql p) - 1‖ < 1
  unr : ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (p : AlgebraicIntegers₃) ∉ P → ∀ g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal k, χ g = 1
  seven : ∀ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 → ∀ s ∈ localGaloisGroupAt C k g, PadicHodge.Deg s 0 0 → χ (toAbsoluteGalois p (C.B.dec g s)) = 1
  cdual : ∀ g ∈ DworkFamily.St.Gal k, χ (Qb.conj * g * Qb.conj) = (χ g)⁻¹
  det : ∀ g ∈ C.B.LimitFieldOfE, C.Moves g → DetUnr C k (at' C (twist r χ) g) g

structure Twisted (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (r r₁ : DworkFamily.St.Rep p C.N) : Prop where
  rep : DworkFamily.St.IsRep k r₁
  unr : ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (p : AlgebraicIntegers₃) ∉ P → RegularReciprocity.St.UnrAt k P r₁
  dual : Conj (fun g : k.fixingSubgroup => (r₁ (Qb.conj * g * Qb.conj)).val) fun g => (r₁ g.1⁻¹).val.transpose
  red : ArtinGalois.Data.RedIs (adjoinPthRootsOfUnity p k) r₁ fun _ => (Polynomial.X - 1) ^ C.N
  ord : ∀ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 → DworkFamily.St.IsCrystallineRep (localGaloisGroupAt C k g) (at' C r₁ g) ∧
    (∀ τ, DworkFamily.St.HasHodgeTateWeightMultiset (localGaloisGroupAt C k g) (at' C r₁ g) τ (ArtinGalois.Data.stepWeights C.b C.κ)) ∧
    ∀ i, 0 < i → i < C.N → ArtinGalois.Data.Break (localGaloisGroupAt C k g) (at' C r₁ g) C.κ i
  v1 : ∃ g ∈ C.B.LimitFieldOfE, C.Moves g ∧ LocalEligibilityConditions C k w (at' C r₁ g) g ∧ DetUnr C k (at' C r₁ g) g
  tw : ∃ (χ : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql p)ˣ) (A : GL (Fin C.N) (DworkFamily.St.Ql p)) (m : ℕ), 0 < m ∧
    (∀ g ∈ DworkFamily.St.Gal k, χ g ^ m = 1) ∧
    ∀ g ∈ DworkFamily.St.Gal k, (↑(r₁ g) : Matrix (Fin C.N) (Fin C.N) (DworkFamily.St.Ql p)) =
      (↑A : Matrix (Fin C.N) (Fin C.N) (DworkFamily.St.Ql p)) * ((χ g : DworkFamily.St.Ql p) • (↑(r g) : Matrix (Fin C.N) (Fin C.N) (DworkFamily.St.Ql p))) *
        (↑A⁻¹ : Matrix (Fin C.N) (Fin C.N) (DworkFamily.St.Ql p))

def PCount (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ) : Prop :=
  ∃ Tw : ArtinGalois.FieldTowers.Tower2 k, Tw.N = C.N ∧ C.κ ≤ Tw.Gap + 1 ∧ ∃ δ > (0 : ℝ), ∀ᶠ e in Filter.atTop,
    (Tw.Floor e).Finite ∧ δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤
      {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r, Linked C k w ι f r}.ncard

def EligibleTwistExists (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ) : Prop :=
  ∀ (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) (r : DworkFamily.St.Rep p C.N), Tw.Member e t f →
    Linked C k w ι f r → ∃ r' : DworkFamily.St.Rep p C.N, IsPreEligible C k w r' ∧ Pure ι k r' ∧
      ∀ (K : DworkFamily.St.Fld) [NumberField K] (h : k ≤ K), Matched ι K r' → ArtinGalois.FieldTowers.WeakBCDat h t

def PLemma4 (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (w : ℕ) : Prop :=
  ∀ (V : PadicHodge.LRep p C.N) (g : 𝔾 p), g ∈ C.B.LimitFieldOfE → C.Moves g → LocalEligibilityConditions C k w V g → DetUnr C k V g →
    ∃ 𝒦, IsGaloisTower₂ (C.B.fld (.ofField p k) g) 𝒦 ∧ KPlain 𝒦 ∧ Unbroken C w 𝒦 V

theorem count_of_parts {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (ι : PadicAlgCl p ≃+* ℂ)
    (h1 : PCount C k w ι) (h2 : EligibleTwistExists C k w ι) (h3 : PLemma4 C k w) : Count C k w ι := by
  obtain ⟨Tw, hN, hg, δ, hδ, hev⟩ := h1
  refine ⟨Tw, hN, hg, δ, hδ, hev.mono ?_⟩
  intro e he
  refine ⟨he.1, he.2.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (he.1.subset fun _ h => h.1)))⟩
  intro t ht'
  obtain ⟨ht, f, hf, r, hr⟩ := ht'
  obtain ⟨r', hE, hP, hM⟩ := h2 Tw e t f r hf hr
  obtain ⟨g, hg1, hg2, hv, hd⟩ := hE.v1
  obtain ⟨𝒦, h𝒦⟩ := h3 _ g hg1 hg2 hv hd
  exact ⟨ht, r', ⟨hE.rep, hE.unr, hE.dual, hE.res, hE.irr, hE.ord, ⟨g, hg1, hg2, 𝒦, h𝒦⟩⟩, hP, hM⟩

end ArtinAllFieldsProofs.EligibleFormCount
