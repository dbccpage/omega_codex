import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.LocalDoubleCosetFixed
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.c3
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section stab
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)

theorem chi_triv {G : Type} [Group G] (L : ArithmeticGroupCohomology.Level ℂ G) (K0 : Subgroup G) (h : L = ArithmeticGroupCohomology.Level.triv ℂ K0) (x : L.K) :
    ((L.χ x : ℂˣ) : ℂ) = 1 := by
  subst h; rfl

theorem K_triv {G : Type} [Group G] (L : ArithmeticGroupCohomology.Level ℂ G) (K0 : Subgroup G) (h : L = ArithmeticGroupCohomology.Level.triv ℂ K0) : L.K = K0 := by
  subst h; rfl

theorem lev_chi (k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) : (((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂˣ) : ℂ) = 1 :=
  chi_triv M.L _ M.hL _

theorem lev_fix {i : ℕ} {y : M.u.M.Y} (hy : y ∈ X3 M i) (k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) : M.u.M.π k.1 y = y := by
  have h := hy.2
  rw [SetLike.mem_coe, Submodule.mem_iInf] at h
  have h' := LinearMap.mem_ker.1 (h k)
  rw [LinearMap.sub_apply, lev_chi M k, one_smul, LinearMap.id_apply, sub_eq_zero] at h'
  exact h'

theorem mem_X3 {i : ℕ} {z : M.u.M.Y} (h1 : ∀ p, M.u.i z p ∈ M.Zs) (h2 : ∀ p, p.1.card ≠ i → M.u.i z p = 0)
    (h3 : ∀ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, M.u.M.π k.1 z = z) : z ∈ X3 M i := by
  refine ⟨⟨Submodule.mem_comap.2 (Submodule.mem_pi.2 fun p _ => h1 p), ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro p
    rw [Submodule.mem_iInf]
    intro hp
    exact LinearMap.mem_ker.2 (h2 p hp)
  · rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro k
    rw [LinearMap.mem_ker, LinearMap.sub_apply, lev_chi M k, one_smul, LinearMap.id_apply, h3 k, sub_self]

theorem stab (w : RamanujanSelberg.Pl D.K) (tw : GL (Fin D.N) (w.adicCompletion D.K)) {i : ℕ} {y : M.u.M.Y} (hy : y ∈ X3 M i) :
    M.u.M.π.asAlgebraHom (hkG M w tw) y ∈ X3 M i := by
  refine mem_X3 M (component_mem_subspace_groupAlgebra_action M (component_mem_subspace_of_mem_degreePiece M hy) _) (ent_deg M (mem_deg M hy) _) ?_
  have hK : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K = (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (cG M.hN (w.adicCompletion D.K))).comap (AutomorphicCohomology.eN D.K M.n) := by
    show M.L.K.comap _ = _
    rw [K_triv M.L _ M.hL]
  intro k
  have hk : (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv k.1 ∈ ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (cG M.hN (w.adicCompletion D.K)) := by
    have h0 : k.1 ∈ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K := k.2
    have h1 : k.1 ∈ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (cG M.hN (w.adicCompletion D.K))).comap (AutomorphicCohomology.eN D.K M.n) := hK ▸ h0
    exact h1
  exact dbl_fix_loc M.u.M.π (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv (fun w => (Uw w).map (cG M.hN (w.adicCompletion D.K))) w
    (cG M.hN _ tw) (fun k' hk' => lev_fix M hy ⟨k', hK ▸ (show k' ∈ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (cG M.hN (w.adicCompletion D.K))).comap (AutomorphicCohomology.eN D.K M.n) from hk')⟩) k.1 hk
end stab
end ArtinGaloisProofs.c3
