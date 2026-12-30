import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergIntegrals.FunctionalEquation
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.a5_cc

theorem irred_of {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (h : π.IsIrreducible) : SymplecticTransfer.Irred π := by
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    apply (bot_ne_top : (⊥ : Subrepresentation π) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact Subsingleton.elim _ _
  · let S : Subrepresentation π := ⟨W, fun g v hv => hW g v hv⟩
    rcases h.eq_bot_or_eq_top S with e | e
    · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule e)

theorem scalarMatrix_coe_eq_diagonal {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) :
    ((RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = diagonal fun _ => (z : A) := by
  show diagonal _ = _
  congr 1
  funext a
  exact if_pos a.2

theorem scalarMatrixGL_mul {A : Type} [CommRing A] (n : ℕ) (z w : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal n (z * w) : GL (Fin n) A) = RamanujanSelberg.blockScalarDiagonal n z * RamanujanSelberg.blockScalarDiagonal n w := by
  apply Units.ext
  rw [Units.val_mul, scalarMatrix_coe_eq_diagonal, scalarMatrix_coe_eq_diagonal, scalarMatrix_coe_eq_diagonal, diagonal_mul_diagonal]
  rfl

theorem scalarMatrixGL_one {A : Type} [CommRing A] (n : ℕ) : (RamanujanSelberg.blockScalarDiagonal n (1 : Aˣ) : GL (Fin n) A) = 1 := by
  apply Units.ext
  rw [scalarMatrix_coe_eq_diagonal, Units.val_one, Units.val_one]
  exact diagonal_one

theorem scalarMatrix_mul_comm₅ {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) (g : GL (Fin n) A) :
    RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalarMatrix_coe_eq_diagonal]
  ext i j
  simp [diagonal_mul, mul_diagonal, mul_comm]

theorem scal {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (z : x.Kˣ) :
    ∃ c : ℂ, σ.π (RamanujanSelberg.blockScalarDiagonal n z) = c • 1 :=
  WhittakerFunctionals.schur_gen σ.π σ.smooth (irred_of σ.π σ.irr) _ fun g => by
    rw [← map_mul, ← map_mul, scalarMatrix_mul_comm₅]

theorem cc_of {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : ∃ ω : x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω := by
  classical
  have hnt : Nontrivial σ.V := (irred_of σ.π σ.irr).1
  obtain ⟨a, ha⟩ := exists_ne (0 : σ.V)
  choose c hc using scal σ
  have hca : ∀ z (b : σ.V), σ.π (RamanujanSelberg.blockScalarDiagonal n z) b = c z • b := fun z b => by
    rw [hc z]; rfl
  have uniq : ∀ d e : ℂ, d • a = e • a → d = e := fun d e h => smul_left_injective ℂ ha h
  let f : x.Kˣ →* ℂ :=
    { toFun := c
      map_one' := uniq _ _ (by rw [← hca, scalarMatrixGL_one, map_one, one_smul]; rfl)
      map_mul' := fun z w => uniq _ _ (by
        rw [← hca, scalarMatrixGL_mul, map_mul, Module.End.mul_apply, hca, hca, smul_smul]) }
  refine ⟨f.toHomUnits, fun z b => ?_⟩
  rw [hca]
  rfl

end ArtinGaloisProofs.a5_cc

theorem ArtinGalois.EllipticWhittakerLocal.cC_holds : ArtinGalois.EllipticWhittakerLocal.CentralCharacterExistence := by
  unfold ArtinGalois.EllipticWhittakerLocal.CentralCharacterExistence ArtinGalois.EllipticWhittakerLocal.CentralCharacterExists
  intro x n σ
  exact ArtinGaloisProofs.a5_cc.cc_of σ
