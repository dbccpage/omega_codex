import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Global
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Local
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import Gln.ArtinConjecture.GaloisFields.Adeles.SymmetricSpace.SplitSurjectivity
noncomputable section
set_option maxHeartbeats 1000000
namespace ArtinSoluble.X.Kir
open ArtinGalois.AutomorphicAnalyticInputs (cpt)

theorem generic_and_ok_of_loc {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K (n + 1) → ℂ} {σ} (h : ArtinGalois.Aut.Loc v φ σ) :
    σ.Generic ∧ ∀ D : LocalCorrespondence.Ms (LocalCorrespondence.lf v), Ok (v := v) (σ.Wh D.ψ) := by
  obtain ⟨-, T, T0, eq, cu⟩ := h
  obtain ⟨y₀, ne⟩ := DFunLike.ne_iff.1 T0
  obtain ⟨π, u, l⟩ := RamanujanSelberg.down K ⟨n + 1, n.succ_pos, T y₀, (cu y₀ ne).1⟩
  obtain ⟨y, y0, ann⟩ := l.1 v (ArtinGaloisProofs.LocalComponentUniqueness.open_fix T eq y₀)
  obtain ⟨e, he⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π (π.loc v).π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) (RamanujanSelberg.satakeLocalComponentProperties_holds K _ π v).1.2 y₀ y y0
    fun ι _ c g z => ann ι c g fun x => by simpa [map_sum, Finset.sum_apply, eq] using congrArg (T · x) z
  have he' (g y) : e.symm ((π.loc v).π g y) = σ.π g (e.symm y) := e.injective (by simp [he])
  have wh (ψ) : σ.Wh ψ = AutomorphicRepresentationsGL.Wh (π.loc v) ψ := by
    ext W; constructor
    · rintro ⟨Λ, y, h, rfl⟩
      exact ⟨Λ ∘ₗ e.symm.toLinearMap, fun u k y => (congrArg Λ (he' u y)).trans (Schur.isWhittakerFunctional_transfer h u k _), e y, by simp [he']⟩
    · rintro ⟨Λ, h, y, rfl⟩
      exact ⟨Λ ∘ₗ e.toLinearMap, e.symm y, fun u a b y => by rw [← ArtinGaloisProofs.SupercuspidalFixedPlace.sup_eq]; exact (congrArg Λ (he u y)).trans (h u (fun i j l =>
        l.eq_or_lt.elim (fun e => by rw [e, Matrix.one_apply_eq]; exact b i) fun l => (a l).trans (Matrix.one_apply_ne l.ne').symm) _), by simp [he]⟩
  exact ⟨fun ψ c ne => by rw [wh]; exact (RankinSelbergTheory.Main.sha K _ π v ψ n.succ_pos c ne).2, fun D => by rw [wh]; exact kirillovProduct_invariant_local u v D.cont D.ne⟩

theorem kirillovFormInvariant_of_loc {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K (n + 1) → ℂ} {σ} (h : ArtinGalois.Aut.Loc v φ σ) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf v)) :
    ∀ W ∈ σ.Wh D.ψ, ∀ W' ∈ σ.Wh D.ψ, ∀ g, ArtinGalois.EllipticWhittakerLocal.kirD D (fun a => W (a * g)) (fun a => W' (a * g)) = ArtinGalois.EllipticWhittakerLocal.kirD D W W' := fun W a W' b g => by
  obtain ⟨κ, -, e⟩ := kirillovProduct_eq_mul_innerProduct D n
  rw [e, e]; exact congrArg _ (((generic_and_ok_of_loc h).2 D).inv W a W' b g)

open scoped Classical in
open ArtinGalois.AutomorphicHeckeAnalysis.L12 in
theorem rieszLocalDistributionExistsSplit_holds : ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.RieszLocalDistributionExistsSplit := by
  intro _ k _ _ k' L K _ _ hS T gc _ g n O _ κ Tw _ S sy i τ v _ off h φ σ σ' _ loc du
  have ok : EOk S (E0 S, T0 S) := by rw [E0, T0, dif_pos sy.2, dif_pos sy.2]; exact sy.2.choose_spec
  obtain ⟨-, bar : g.bar (T0 S) = T0 S, -, -, -, -, std⟩ := ok
  obtain ⟨f, -, -, -, -, un⟩ : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (E0 S) (T0 S) i 0 (DsW S i 0) := by
    have e : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (E0 S) (T0 S) i 0 D := (std i 0 fun _ m => (Finset.notMem_empty _ m).elim).imp fun _ => And.left
    rw [DsW, dif_pos e]; exact e.choose_spec
  obtain ⟨c, -, -, un⟩ := un v off fun _ m => (Finset.notMem_empty _ m).elim
  obtain ⟨a, ha⟩ := bv (g.Qs v h) (cpt _ (T0 S))
  obtain ⟨W, -, -, hW⟩ := ha σ ((generic_and_ok_of_loc loc).2 _) (generic_and_ok_of_loc loc).1
  refine ⟨_, hW _ c (Fr.SplitTestFunction.shell _ _ _ c fun y => ?_) σ' du⟩
  have hw := (g.hs v h).1
  have := ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.surjS_holds k g (2 * n + 1) v h
  rw [← hw] at this
  obtain ⟨s, hs, rfl⟩ := this y
  have := un s hs
  simp only [dif_pos h] at this
  rw [ArtinGalois.SliceCentralCharacter.GlobalChoices.act, show g.bar (T0 S)⁻¹ = (g.bar (T0 S))⁻¹ from rfl, bar, inv_inv, map_mul, map_mul, map_inv, ← hw] at this
  exact ⟨this.1, fun ne => let ⟨z, _, m, _⟩ := this.2 ne; (Fr.SplitTestFunction.component_scalar_mul _ z s).imp fun _ e => ⟨_, m, e⟩⟩

end ArtinSoluble.X.Kir
