import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TwistedChains.Twist
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FreeOrbitBasis.Basis
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.WittDivisibility.Main
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Counting
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.ExactSequences
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Degeneracy
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Decomposition
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.PrimePowerOrder
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.WittVectors
namespace ArtinAllFields.Tr
open CategoryTheory Opposite IsLocalRing

variable {A R R' : Type} [CommGroup A] [CommRing R] [CommRing R'] {χ : A →* R} {X : Space A}

def Faithful (χ : A →* R) : Prop := ∀ a, a ≠ 1 → IsUnit (χ a - 1)

theorem Faithful.of_eq_zero (hχ : Faithful χ) {S : Type} [MulAction A S] {a : A} {s : S} (ha : a ≠ 1) (h : a • s = s) :
    TwistedCoefficientModule.of χ s = 0 := by
  refine (hχ a ha).smul_eq_zero.1 ?_
  rw [sub_smul, ← TwistedCoefficientModule.of_smul, h, one_smul, sub_self]

theorem Faithful.exists_basis (hχ : Faithful χ) {S ι : Type} [MulAction A S] (x : ι → S)
    (hi : Function.Injective fun y : A × ι => y.1 • x y.2) (hs : ∀ s : S, (∀ a : A, a • s = s → a = 1) → ∃ (a : A) (i : ι), a • x i = s) :
    ∃ b : Module.Basis ι R (TwistedCoefficientModule χ S), ∀ i, b i = TwistedCoefficientModule.of χ (x i) :=
  ⟨Module.Basis.mk (ArtinAllFieldsProofs.FreeOrbitRepresentatives.tw_indep (χ := χ) x hi) (ArtinAllFieldsProofs.FreeOrbitRepresentatives.tw_span hχ x hs),
    fun _ => Module.Basis.mk_apply _ _ _⟩

theorem Faithful.free (hχ : Faithful χ) (S : Type) [MulAction A S] : Module.Free R (TwistedCoefficientModule χ S) := by
  obtain ⟨ι, x, hi, hs⟩ := ArtinAllFieldsProofs.FreeOrbitRepresentatives.exists_free_reps A S
  obtain ⟨b, -⟩ := hχ.exists_basis x hi hs
  exact Module.Free.of_basis b

theorem chains_red (χ : A →* R) (r : R →+* R') : Nonempty (chains χ ⋙ red r ≅ chains ((r : R →* R').comp χ)) :=
  ArtinAllFieldsProofs.TwistedChainsLefschetz.chains_red χ r

theorem FinDim.coh_bounded (h : FinDim X) (χ : A →* R) : ∃ d, ∀ i, d ≤ i → Subsingleton ((coh R i).obj (op ((chains χ).obj X))) :=
  ArtinAllFieldsProofs.TwistedChainsLefschetz.coh_bounded χ h

theorem finiteCoh_twist (e : R ≃+* R') : FiniteCoh ((chains ((e : R →* R').comp χ)).obj X) ↔ FiniteCoh ((chains χ).obj X) :=
  ArtinAllFieldsProofs.TwistedChainsLefschetz.finiteCoh_twist e χ X

theorem lefschetzNumber_chains_ringEquiv_comp (e : R ≃+* R') (f : X ⟶ X) : lefschetzNumber ((chains ((e : R →* R').comp χ)).map f) = e (lefschetzNumber ((chains χ).map f)) :=
  ArtinAllFieldsProofs.TwistedChainsLefschetz.lefschetz_twist e χ f

theorem FinDim.fix (h : FinDim X) (g : Aut X) : FinDim (fix g) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, inferInstanceAs ((fixSub g : SSet).HasDimensionLT d)⟩

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {X : Space κˣ} {g : Aut X} {k : ℕ}

theorem faithful_teich : Faithful (teich p κ) := fun a ha => by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff (WittVector.teichmuller p (a : κ) - 1) ≠ 0
  rw [map_sub, map_one, sub_ne_zero]
  simpa [WittVector.constantCoeff, WittVector.teichmuller_coeff_zero] using ha

theorem FiniteCoh.fix (h : FiniteCoh ((chains (teich p κ)).obj X)) (hX : FinDim X) (hg : g ^ p ^ k = 1) :
    FiniteCoh ((chains (teich p κ)).obj (fix g)) := by
  classical
  have : IsAdicComplete (maximalIdeal (WittVector p κ)) (WittVector p κ) :=
    ArtinAllFieldsProofs.SmithTheoryCounting.isAdicComplete_maximalIdeal
  have hT : ∀ Y : Space κˣ, FiniteCoh ((chains (teich p κ)).obj Y) ↔
      ArtinAllFieldsProofs.SmithTheoryCounting.ModFin ((ArtinAllFieldsProofs.SmithTheoryCounting.chainsP κ).obj Y) := by
    intro Y
    have : ∀ i, Module.Free (WittVector p κ) (((chains (teich p κ)).obj Y).X i) := fun i =>
      Faithful.free faithful_teich (Y.V.obj (op (SimplexCategory.mk i)))
    rw [finiteCoh_iff (C := (chains (teich p κ)).obj Y)
      (ArtinAllFieldsProofs.SmithTheoryCounting.constantCoeff_surjective (p := p) (κ := κ))]
    obtain ⟨e⟩ := chains_red (teich p κ) (WittVector.constantCoeff : WittVector p κ →+* κ)
    rw [ArtinAllFieldsProofs.SmithTheoryCounting.constantCoeff_comp_teich] at e
    exact ⟨fun h' => ArtinAllFieldsProofs.SmithTheoryCounting.ModFin.of_iso (e.app Y) h',
      fun h' => ArtinAllFieldsProofs.SmithTheoryCounting.ModFin.of_iso (e.app Y).symm h'⟩
  rw [hT] at h ⊢
  exact ArtinAllFieldsProofs.SmithTheoryCounting.fix_induct (fun Y => ArtinAllFieldsProofs.SmithTheoryCounting.ModFin ((ArtinAllFieldsProofs.SmithTheoryCounting.chainsP κ).obj Y))
    (fun e h' => ArtinAllFieldsProofs.SmithTheoryCounting.ModFin.of_iso ((ArtinAllFieldsProofs.SmithTheoryCounting.chainsP κ).mapIso e) h')
    (fun g' h' => FinDim.fix h' g')
    (fun g' hg' hX' hQ => ArtinAllFieldsProofs.SmithTheoryCounting.SmithPair.modFin
      (ArtinAllFieldsProofs.SmithTheoryCounting.smithPair_of_decomp (ArtinAllFieldsProofs.SmithTheoryCounting.decomp_fix g' hg')
        (ArtinAllFieldsProofs.SmithTheoryCounting.degAbove_linearize _ hX')) hQ) k g hg hX h

theorem acyclic_fix (h : ∀ i, Subsingleton ((coh _ i).obj (op ((chains (teich p κ)).obj X)))) (hX : FinDim X) (hg : g ^ p ^ k = 1)
    (i : ℕ) : Subsingleton ((coh _ i).obj (op ((chains (teich p κ)).obj (fix g)))) := by
  classical
  have : IsAdicComplete (maximalIdeal (WittVector p κ)) (WittVector p κ) :=
    ArtinAllFieldsProofs.SmithTheoryCounting.isAdicComplete_maximalIdeal
  have hT : ∀ Y : Space κˣ, (∀ j, Subsingleton ((coh (WittVector p κ) j).obj (op ((chains (teich p κ)).obj Y)))) ↔
      ((ArtinAllFieldsProofs.SmithTheoryCounting.chainsP κ).obj Y).Acyclic := by
    intro Y
    have : ∀ i, Module.Free (WittVector p κ) (((chains (teich p κ)).obj Y).X i) := fun i =>
      Faithful.free faithful_teich (Y.V.obj (op (SimplexCategory.mk i)))
    rw [coh_zero_iff (C := (chains (teich p κ)).obj Y)
      (ArtinAllFieldsProofs.SmithTheoryCounting.constantCoeff_surjective (p := p) (κ := κ))]
    obtain ⟨e⟩ := chains_red (teich p κ) (WittVector.constantCoeff : WittVector p κ →+* κ)
    rw [ArtinAllFieldsProofs.SmithTheoryCounting.constantCoeff_comp_teich] at e
    exact ⟨fun h' => ArtinAllFieldsProofs.SmithTheoryCounting.acyclic_of_iso (e.app Y) h',
      fun h' => ArtinAllFieldsProofs.SmithTheoryCounting.acyclic_of_iso (e.app Y).symm h'⟩
  have h2 := (hT X).1 h
  exact (hT (fix g)).2 (ArtinAllFieldsProofs.SmithTheoryCounting.fix_induct (fun Y => ((ArtinAllFieldsProofs.SmithTheoryCounting.chainsP κ).obj Y).Acyclic)
    (fun e h' => ArtinAllFieldsProofs.SmithTheoryCounting.acyclic_of_iso ((ArtinAllFieldsProofs.SmithTheoryCounting.chainsP κ).mapIso e) h')
    (fun g' h' => FinDim.fix h' g')
    (fun g' hg' hX' hQ => ArtinAllFieldsProofs.SmithTheoryCounting.SmithPair.acyclic
      (ArtinAllFieldsProofs.SmithTheoryCounting.smithPair_of_decomp (ArtinAllFieldsProofs.SmithTheoryCounting.decomp_fix g' hg')
        (ArtinAllFieldsProofs.SmithTheoryCounting.degAbove_linearize _ hX')) hQ) k g hg hX h2) i

theorem dvd_of_forall_functional (w : WittVector p κ) (h : ∀ ℓ : WittVector p κ →+ ℤ_[p], (p : ℤ_[p]) ^ k ∣ ℓ w) :
    (p : WittVector p κ) ^ k ∣ w := ArtinAllFieldsProofs.PadicFunctionalLift.dvd_of_forall_functional w h

end ArtinAllFields.Tr
