import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ProductFormula
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

def inc [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (r S) (l : (𝔷.zetaAlphabet true S).L) : (𝔷.zetaAlphabet r S).L := ⟨l.1, l.2.le, fun _ => l.2.reg rfl, l.2.letter⟩

theorem exists_cancel [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (C : Cut n) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, ∀ r (u : 𝔷.Units n S) (R k V : Type) [CommRing R] [IsCNL R] [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] (φ : R →+* k)
      (s : 𝒰 (OO W) D.K n →+* ResidueField R) (g : C.𝕋₃ (OO W) D.K →+* R) val (ρ₁ ρ : (𝔷.zetaAlphabet r S).L → V), (𝔷.zetaAlphabet true S).Edge A 𝔶 b C (RingHom.ker s) →
    ZetaOperatorFamily.IsUnits u C 𝔶 b → Injective φ → (∀ r, residue R (g r) = s (C.data₃ _ _ r)) → C.prod ⊥ (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) ≤ RingHom.ker g →
    (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) val → ZetaOperatorFamily.IsProd u (φ.comp g) ρ₁ (fun l => φ (val ((𝔷.zetaAlphabet r S).op _ l))) ρ →
    ∃ d, subst d φ (ρ ∘ inc 𝔷 r S) = ρ₁ ∘ inc 𝔷 r S ∧
      subst d (residue R) ((𝔷.zetaAlphabet true S).val 𝔶 s) = (𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap _ _).toRingHom) := by
  have le : C.c' + C.k' ≤ n := by rcases C with ⟨_, _, _ | _, _⟩ <;> simp [Cut.c'] <;> omega
  filter_upwards [reg_sheet 𝔷 y le] with S reg r u R k V _ _ _ _ _ _ φ s g val ρ₁ ρ E
  exact CancellationLemmas₂.cancel_edge E (CancellationLemmas₂.frac E.other reg)

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
