import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.IwasawaCompatibility
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.ChainBaseChange
import Gln.ArtinConjecture.GaloisFields.Families.Approximants.LevelForms
noncomputable section
namespace ArtinSoluble.X.ZV.Hida
open NumberField Filter ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.ZW (Reached)
open scoped TensorProduct
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}

variable (D) in
theorem complex : IsTotallyComplex D.K := @ArtinGaloisProofs.F8T_tower.isTotallyComplex_of_le₉ _ _ J.nE _ J.tcE D.hEK

theorem cusp_open (tw : BaseChangeTowerProperties) {K : DworkFamily.St.Fld} [NumberField K] (r : Reach D.K K) {n : ℕ} {χ₀ : Arith D}
    {φ₀ : RamanujanSelberg.G D.K D.N → ℂ} {ψ₀ : RamanujanSelberg.G K D.N → ℂ} {f₀ : AbstractLevelHeckeAlgebra D c n →+* Ql J.p} (bc : ArtinGalois.Fam.IsCuspidalBaseChange₃ φ₀ ψ₀) (ev : EvF n χ₀ φ₀ f₀) :
    ∃ t : AbstractLevelHeckeAlgebra D c n, f₀ t ≠ 0 ∧ ∀ (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p), IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → f t ≠ 0 →
      ∃ ψ : RamanujanSelberg.G K D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ φ ψ := by
  classical
  have := complex D
  obtain ⟨l, h1, h2⟩ := (tw J D.K K D.N J.fp.out.pos r φ₀ ψ₀ bc).2.2.2 _ (eventually_cofinite.1 (ArtinGaloisProofs.f7_71.eventually_not_in_badPlaces (D := D) n))
  have off : ∀ e ∈ l, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) e.1 := fun e m => not_not.1 (h1 e m).1
  have key : ∀ e ∈ l, ∃ t : AbstractLevelHeckeAlgebra D c n, ∀ (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p) a, EvF n χ φ f → SatAt e.1 φ a →
      f t = MvPolynomial.aeval (fun i => (hp J a).coeff i) e.2 := fun e m => by
    refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => (LevelHeckePolynomial D c n ⟨e.1, off e m⟩).coeff i) e.2, fun χ φ f a ev s => ?_⟩
    rw [← ArtinGaloisProofs.F9_one.map_heckePolynomial_eq_eulerFactor ev ⟨e.1, off e m⟩ s, MvPolynomial.map_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
    exact MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) (funext fun i => (Polynomial.coeff_map _ _).symm) rfl
  choose! t ht using key
  refine ⟨∏ e ∈ l.toFinset, t e, ?_, fun χ φ f fm sp e ne => h2 φ ⟨fm.1, sp⟩ fun x m => ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro x m
    rw [List.mem_toFinset] at m
    obtain ⟨a, s, ne⟩ := (h1 x m).2
    rwa [ht x m _ _ _ a ev s]
  · obtain ⟨-, ψ, a1, a2, a, s⟩ := fm.2.2.2.1 _ (off x m)
    refine ⟨a, ⟨ψ, a1, a2, s⟩, ?_⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at ne
    rw [← ht x m _ _ _ a e ⟨ψ, a1, a2, s⟩]
    exact ne x (List.mem_toFinset.2 m)

theorem eventually_baseChange_form {A : F0 D} (R : Reached D A) : ∀ᶠ n in ArtinSoluble.NatHyperfilter, letI := R.inst n; ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (ψ : RamanujanSelberg.G (R.F R.m n) D.N → ℂ), IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Fam.IsCuspidalBaseChange₃ φ ψ → ∃ π, ArtinGalois.ZW.IsOf π ψ := by
  filter_upwards [R.chain] with n ⟨h0, st, _⟩ χ φ ψ fo fm bc
  have := R.inst n
  have := complex D
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.ZApU_f.exists_isOf fo fm
  have le : D.K ≤ R.F R.m n := h0 ▸ ArtinGaloisProofs.CyclicTowerBaseChangeForm.chain_le (F := fun i => R.F i n) st
  exact (ArtinGaloisProofs.CyclicTowerBaseChangeForm.exists_form_baseChange_tower le (ArtinGaloisProofs.CyclicTowerBaseChangeForm.tower_chain (F := fun i => R.F i n) le h0 rfl st) bc π hπ).imp fun _ h => h.1

theorem reach {A : F0 D} (R : Reached D A) : ∀ᶠ n in ArtinSoluble.NatHyperfilter, Reach D.K (R.F R.m n) := by
  refine R.chain.mono ?_
  rintro n ⟨e, c, -⟩
  have r (i) (le : i ≤ R.m) : Reach D.K (R.F i n) := by
    induction i with
    | zero => rw [e]; exact .refl
    | succ i ih => exact .tail (ih (by omega)) ⟨_, c i le⟩
  exact r _ le_rfl

end ArtinSoluble.X.ZV.Hida
