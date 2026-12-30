import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.DualWeilDeligne
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

def DualRootsConjugateOfSmall : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (U : WD x n), ArtinGalois.Par.SmallF U → ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 →
  InertiaInvariantFrobeniusRoots (dualWeilDeligne₃ U) Φ = (InertiaInvariantFrobeniusRoots U Φ).map star

section
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem isCusp_conj {n : ℕ} {ψ : RamanujanSelberg.G k n → ℂ} (hc : RamanujanSelberg.IsCuspForm ψ) : RamanujanSelberg.IsCuspForm (fun g => conj (ψ g)) :=
  { cont := Complex.continuous_conj.comp hc.cont
    inv := fun γ g => by simp only [hc.inv]
    cen := fun z => by
      obtain ⟨c, h⟩ := hc.cen z
      exact ⟨conj c, fun g => by simp only [h, map_mul]⟩
    bdd := by
      obtain ⟨C, h⟩ := hc.bdd
      exact ⟨C, fun g => by simpa using h g⟩
    cusp := fun i i0 i1 μ _ D hD g => by
      rw [integral_conj, hc.cusp i i0 i1 μ D hD g, map_zero]
    ne := fun e => hc.ne (funext fun g => by simpa using congrFun e g) }

theorem sat_cc {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {v : RamanujanSelberg.Pl k} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v (fun g => conj (φ g)) a) :
    RamanujanSelberg.Sat v φ (a.map conj) := by
  have := CyclicBaseChange.ConjugateCuspForm.sat_conj h
  simpa using this

theorem conj_mem_space {n : ℕ} {φ φ' : RamanujanSelberg.G k n → ℂ} (hS : ArtinGalois.Aut.Sph φ')
    (hsat : ∀ u a, RamanujanSelberg.Sat u φ' a → RamanujanSelberg.Sat u φ (a.map conj)) {ψ : RamanujanSelberg.G k n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) :
    (fun x => conj (ψ x)) ∈ ArtinGalois.Aut.SatakeSpan φ' := by
  unfold ArtinGalois.Aut.SatakeSpan at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem ψ0 h0 =>
    obtain ⟨-, hc, hae⟩ := h0
    refine Submodule.subset_span ⟨hS, isCusp_conj hc, hae.mono fun u hu a ha => ?_⟩
    have := CyclicBaseChange.ConjugateCuspForm.sat_conj (hu _ (hsat u a ha))
    simpa using this
  | zero =>
    have e : (fun x : RamanujanSelberg.G k n => conj ((0 : RamanujanSelberg.G k n → ℂ) x)) = 0 := by funext x; simp
    rw [e]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have e : (fun x => conj ((a + b) x)) = (fun x => conj (a x)) + (fun x => conj (b x)) := by
      funext x; simp
    rw [e]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : (fun x => conj ((c • a) x)) = conj c • (fun x => conj (a x)) := by
      funext x; simp
    rw [e]; exact Submodule.smul_mem _ (conj c) ha

end
end ArtinGaloisProofs.a12_b41
