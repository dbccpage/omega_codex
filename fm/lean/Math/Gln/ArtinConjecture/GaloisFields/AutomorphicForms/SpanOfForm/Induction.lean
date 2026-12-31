import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.EigenvectorLift
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
set_option autoImplicit false
open NumberField

namespace ArtinGaloisProofs.B3span

section sp
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem spanOfForm_induction {φ : RamanujanSelberg.G K n → ℂ} (P : (RamanujanSelberg.G K n → ℂ) → Prop) (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsm : ∀ (c : ℂ) f, P f → P (c • f))
    (hgen : ∀ f, RamanujanSelberg.IsCuspForm f → (∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u f a) → P f)
    {ψ : RamanujanSelberg.G K n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) : P ψ := by
  refine Submodule.span_induction (p := fun f _ => P f) ?_ h0 (fun f g _ _ hf hg => hadd f g hf hg)
    (fun c f _ hf => hsm c f hf) hψ
  rintro f ⟨_, hc, hs⟩
  exact hgen f hc hs

theorem continuous_of_mem_spanOfForm {φ ψ : RamanujanSelberg.G K n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) : Continuous ψ :=
  spanOfForm_induction (φ := φ) Continuous continuous_const (fun _ _ hf hg => hf.add hg) (fun c _ hf => hf.const_smul c)
    (fun _ hc _ => hc.cont) hψ

theorem left_invariant_of_mem_spanOfForm {φ ψ : RamanujanSelberg.G K n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) :
    ∀ (γ : GL (Fin n) K) g, ψ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = ψ g :=
  spanOfForm_induction (φ := φ) (fun f => ∀ (γ : GL (Fin n) K) g, f (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = f g)
    (fun _ _ => rfl) (fun f g hf hg γ x => by simp only [Pi.add_apply, hf, hg])
    (fun c f hf γ x => by simp only [Pi.smul_apply, hf]) (fun _ hc _ => hc.inv) hψ

theorem bounded_of_mem_spanOfForm {φ ψ : RamanujanSelberg.G K n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) : ∃ C, ∀ g, ‖ψ g‖ ≤ C :=
  spanOfForm_induction (φ := φ) (fun f => ∃ C, ∀ g, ‖f g‖ ≤ C) ⟨0, fun _ => by simp⟩
    (fun f g ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩)
    (fun c f ⟨C, hC⟩ => ⟨‖c‖ * C, fun x => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩)
    (fun _ hc _ => hc.bdd) hψ

theorem hecke_lin (u : RamanujanSelberg.Pl K) (t : GL (Fin n) (u.adicCompletion K))
    (hfin : (MulAction.orbit (RamanujanSelberg.KO u n) (t : _ ⧸ RamanujanSelberg.KO u n)).Finite) (c : ℂ) (f g : RamanujanSelberg.G K n → ℂ) (x : RamanujanSelberg.G K n) :
    RamanujanSelberg.hecke u t (fun y => c * f y + g y) x = c * RamanujanSelberg.hecke u t f x + RamanujanSelberg.hecke u t g x := by
  unfold RamanujanSelberg.hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib, Finset.mul_sum]

theorem sat_lin (u : RamanujanSelberg.Pl K) (a : Multiset ℂ) (c : ℂ) (f g : RamanujanSelberg.G K n → ℂ) (hf : RamanujanSelberg.Sat u f a) (hg : RamanujanSelberg.Sat u g a) :
    RamanujanSelberg.Sat u (fun y => c * f y + g y) a := by
  refine ⟨hf.1, fun k hk x => by simp only [hf.2.1 k hk, hg.2.1 k hk], fun ϖ hϖ i hi x => ?_⟩
  have hfin := ((RamanujanSelberg.hkL K n u).2.2.2 ϖ hϖ i hi).1
  rw [hecke_lin u _ hfin, hf.2.2 ϖ hϖ i hi x, hg.2.2 ϖ hϖ i hi x]
  ring

theorem eventually_satake_of_mem_spanOfForm {φ ψ : RamanujanSelberg.G K n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) :
    ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a := by
  refine spanOfForm_induction (φ := φ) (fun f => ∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u f a)
    (Filter.Eventually.of_forall fun u a ha => ?_) (fun f g hf hg => ?_) (fun c f hf => ?_) (fun _ _ hs => hs) hψ
  · have := sat_lin u a 0 φ 0 ha (by
      refine ⟨ha.1, fun _ _ _ => rfl, fun ϖ hϖ i hi x => ?_⟩
      simp [RamanujanSelberg.hecke])
    convert this using 1; funext y; simp
  · filter_upwards [hf, hg] with u hfu hgu a ha
    convert sat_lin u a 1 f g (hfu a ha) (hgu a ha) using 1; funext y; simp
  · filter_upwards [hf] with u hfu a ha
    have h0 : RamanujanSelberg.Sat u (0 : RamanujanSelberg.G K n → ℂ) a := by
      have := sat_lin u a 0 φ 0 ha (by
        refine ⟨ha.1, fun _ _ _ => rfl, fun ϖ hϖ i hi x => ?_⟩
        simp [RamanujanSelberg.hecke])
      convert this using 1; funext y; simp
    convert sat_lin u a c f 0 (hfu a ha) h0 using 1; funext y; simp

end sp
end ArtinGaloisProofs.B3span
