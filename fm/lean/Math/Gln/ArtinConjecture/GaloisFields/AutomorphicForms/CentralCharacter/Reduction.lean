import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis

theorem sgn_sq {k : Type} [Field k] [NumberField k] (T : Finset (InfinitePlace k)) (w : InfinitePlace k) :
    (if w ∈ T then (-1 : w.Completion) else 1) * (if w ∈ T then -1 else 1) = 1 := by
  split_ifs <;> simp

def signIdele {k : Type} [Field k] [NumberField k] (T : Finset (InfinitePlace k)) : (RamanujanSelberg.Ad k)ˣ where
  val := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (fun w => if w ∈ T then -1 else 1, 1))
  inv := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (fun w => if w ∈ T then -1 else 1, 1))
  val_inv := Prod.ext (funext fun w => sgn_sq T w) (mul_one _)
  inv_val := Prod.ext (funext fun w => sgn_sq T w) (mul_one _)

def ClassFieldTheoryConjFixedIdeleIndex : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ z : (RamanujanSelberg.Ad k)ˣ, c z.val = z.val → ∃ (γ : kˣ) (y : (RamanujanSelberg.Ad k)ˣ) (T : Finset (InfinitePlace k)),
    z = Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom γ * (y * Units.map c.toMonoidHom y) * signIdele T

def CentralCharConjNormTrivial : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k),
  ArtinGalois.AutomorphicAnalyticInputs.IsConj c → ∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Polarised f → ∀ (y : (RamanujanSelberg.Ad k)ˣ) g,
    f.φ (RamanujanSelberg.blockScalarDiagonal f.n (y * Units.map c.toMonoidHom y) * g) = f.φ g

def CentralCharTrivialOnSigns : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k]
  (f : RamanujanSelberg.Form k), ArtinGalois.Aut.Polarised f → Odd f.n → ∀ (T : Finset (InfinitePlace k)) g,
    f.φ (RamanujanSelberg.blockScalarDiagonal f.n (signIdele T) * g) = f.φ g

theorem centralChar_totallyReal_of_index_norm_sign (hI : ClassFieldTheoryConjFixedIdeleIndex) (hN : CentralCharConjNormTrivial) (hS : CentralCharTrivialOnSigns) : ArtinGalois.BaseChangeLemmaOfInputs.FiniteCentralCharacterOfInputs := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.FiniteCentralCharacterOfInputs
  intro _ hT _ _ _ _ hC hInf
  unfold ArtinGalois.BaseChangeLemmaOfInputs.FiniteCentralCharacterProperty
  intro k _ _ c f hc hp hodd z hz g
  obtain ⟨γ, y, T, rfl⟩ := hI k c hc z hz
  obtain ⟨g0, h0⟩ : ∃ g0, f.φ g0 ≠ 0 := Function.ne_iff.1 f.cusp.ne
  rw [ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, ArtinGaloisProofs.F8B_cen.scalarGL_mul₃, mul_assoc, mul_assoc,
    ArtinGaloisProofs.F8B_cen.cc_spec f.cusp h0, show ArtinGaloisProofs.F8B_cen.cc f.φ g0 (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom γ) = 1 from
      ArtinGaloisProofs.F8B_cen.centralCharacter_principal_eq_one f.cusp h0 γ, one_mul, hN hC k c hc f hp y, hS hT hInf k f hp hodd T g]

end ArtinGalois.AutomorphicHeckeAnalysis
