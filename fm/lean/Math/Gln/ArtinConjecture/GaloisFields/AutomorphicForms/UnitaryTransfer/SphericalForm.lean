import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.SmoothVectorsInSpan
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CuspidalIsomorphismTransfer
theorem irred_of {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (h : ρ.IsIrreducible) : SymplecticTransfer.Irred ρ := by
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    apply h.bot_ne_top
    ext x
    simp [Subsingleton.elim x 0]
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · left
      have := congrArg Subrepresentation.toSubmodule e
      refine this.trans ?_
      ext x; rfl
    · right
      have := congrArg Subrepresentation.toSubmodule e
      refine this.trans ?_
      ext x; rfl
def stab {k : Type} [Field k] [NumberField k] {n : ℕ} (v : RamanujanSelberg.Pl k) (ψ : RamanujanSelberg.GK k n → ℂ) :
    Subgroup (AutomorphicComparison.GLv (Fin n) v) where
  carrier := {x | SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) ψ = ψ}
  one_mem' := by
    show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v 1) ψ = ψ
    funext g; simp [SymplecticTransfer.rt]
  mul_mem' := fun {a b} ha hb => by
    show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (a * b)) ψ = ψ
    have ha' : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v a) ψ = ψ := ha
    have hb' : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v b) ψ = ψ := hb
    funext g
    have e1 := congrFun hb' (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v a)
    have e2 := congrFun ha' g
    simp only [SymplecticTransfer.rt] at e1 e2 ⊢
    rw [map_mul, ← mul_assoc, e1, e2]
  inv_mem' := fun {a} ha => by
    show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v a⁻¹) ψ = ψ
    have ha' : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v a) ψ = ψ := ha
    funext g
    have e1 := congrFun ha' (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v a⁻¹)
    simp only [SymplecticTransfer.rt] at e1 ⊢
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at e1
    exact e1.symm

theorem stab_open {k : Type} [Field k] [NumberField k] {n : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) {ψ : RamanujanSelberg.GK k n → ℂ}
    (hψ : ψ ∈ Pi.fin) (v : RamanujanSelberg.Pl k) : IsOpen ((stab v ψ : Subgroup _) : Set (AutomorphicComparison.GLv (Fin n) v)) := by
  obtain ⟨ρ, hg, -, hsp⟩ := (LocalHarmonicAnalysis.flathAll k n Pi).fin v
  have key : ∀ φ ∈ Submodule.span ℂ {φ | ∃ j : ρ.Y →ₗ[ℂ] (AutomorphicRepresentationsGL.GA k (Fin n) → ℂ), (∀ y, j y ∈ Pi.fin) ∧
      (∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) (j y)) ∧ φ ∈ LinearMap.range j},
      IsOpen ((stab v φ : Subgroup _) : Set (AutomorphicComparison.GLv (Fin n) v)) := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, -, hji, y, rfl⟩ := h
      let T : Subgroup (AutomorphicComparison.GLv (Fin n) v) :=
        { carrier := {g | ρ.π g y = y}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_setOf_eq] at *
            rw [map_mul, Module.End.mul_apply, hb, ha]
          inv_mem' := fun {a} ha => by
            simp only [Set.mem_setOf_eq] at *
            conv_lhs => rw [← ha]
            rw [← Module.End.mul_apply, ← map_mul]; simp }
      refine Subgroup.isOpen_mono (H₁ := T) (fun g hg' => ?_) (hg.1 y)
      show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) (j y) = j y
      rw [← hji]; congr 1
    | zero =>
      have : stab v (0 : AutomorphicRepresentationsGL.GA k (Fin n) → ℂ) = ⊤ := by
        ext g; simp only [Subgroup.mem_top, iff_true]; show SymplecticTransfer.rt _ _ = _; funext x; rfl
      rw [this]; exact isOpen_univ
    | add a b _ _ ha hb =>
      refine Subgroup.isOpen_mono (H₁ := stab v a ⊓ stab v b) (fun g hg' => ?_) (ha.inter hb)
      have h1 : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) a = a := hg'.1
      have h2 : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) b = b := hg'.2
      show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) (a + b) = a + b
      funext x
      have e1 := congrFun h1 x
      have e2 := congrFun h2 x
      simp only [SymplecticTransfer.rt, _root_.Pi.add_apply] at e1 e2 ⊢
      rw [e1, e2]
    | smul c a _ ha =>
      refine Subgroup.isOpen_mono (H₁ := stab v a) (fun g hg' => ?_) ha
      have h1 : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) a = a := hg'
      show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) (c • a) = c • a
      funext x
      have e1 := congrFun h1 x
      simp only [SymplecticTransfer.rt, _root_.Pi.smul_apply] at e1 ⊢
      rw [e1]
  exact key ψ (hsp hψ)

theorem formOf (hTC : ArtinGalois.AutomorphyLiftingGlobalData.ToCusp) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (hn : 0 < n)
    (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hU : Pi.Unitary) :
    ∃ (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n) (φ : RamanujanSelberg.G k n → ℂ), RamanujanSelberg.IsAdelicModelComparison e ∧ RamanujanSelberg.IsCuspForm φ ∧ ArtinGalois.Aut.Sph φ ∧
      ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ Pi ∧ (∀ v : RamanujanSelberg.Pl k, (Pi.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (Pi.loc v))) ∧
      (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (Pi.inf τ)) ∧ ∀ v : RamanujanSelberg.Pl k, IsOpen {x | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g} := by
  obtain ⟨ψ, hψ, h0, hk⟩ := RamanujanSelberg.upV k n Pi
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k n
  obtain ⟨-, hjF, -, -, -, -⟩ := RamanujanSelberg.isoB k n e he
  obtain ⟨c1, c2, c3⟩ := (hTC k n e hn he).2 Pi hU ψ hψ h0
  refine ⟨e, fun g => ψ (e g), he, c1, c2, c3, ?_, ?_, ?_⟩
  · intro v hs
    obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL k n v
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n Pi v
    obtain ⟨α, hα⟩ := hsph.1 hs
    have es : AutomorphicTensorProduct.sat (Pi.loc v) = RamanujanSelberg.satR Pi v := rfl
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [es, hsat α hα]; simp
    · intro k' hk' g
      show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k')) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hk v hs k' (hK ▸ hk')) (e g)
    · intro ϖ hϖ i hi g
      have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n Pi v α hα ψ hψ (hk v hs) ϖ hϖ i hi (e g)
      rw [es, hsat α hα]
      simp only [RamanujanSelberg.hecke, map_mul, hjF]
      exact h
  · intro τ
    exact (RamanujanSelberg.infE RamanujanSelberg.isoB k n e ψ τ _ he).2 (RamanujanSelberg.fin_inf k n Pi ψ hψ τ)
  · intro v
    have hset : {x | ∀ g, ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v x)) = ψ (e g)} = ((stab v ψ : Subgroup _) : Set _) := by
      ext x
      simp only [Set.mem_setOf_eq, SetLike.mem_coe]
      constructor
      · intro h
        show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) ψ = ψ
        funext y
        have := h (e.symm y)
        rw [map_mul, hjF, e.apply_symm_apply] at this
        exact this
      · intro h g
        have h' : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) ψ = ψ := h
        rw [map_mul, hjF]
        exact congrFun h' (e g)
    exact hset ▸ stab_open Pi hψ v
end ArtinGaloisProofs.CuspidalIsomorphismTransfer
