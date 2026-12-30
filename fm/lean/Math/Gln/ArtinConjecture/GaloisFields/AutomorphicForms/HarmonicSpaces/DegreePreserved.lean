import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.LowDegreeVanishing
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.c3
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section gen
variable {G Y P E H : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup E] [Module ℂ E] (π : Representation ℂ G Y)
  (ρ : H → E →ₗ[ℂ] E) (j : G → H) (i : Y →ₗ[ℂ] (P → E)) (eqv : ∀ x y p, i (π x y) p = ρ (j x) (i y p))

include eqv in
theorem gen_Z (Z : Submodule ℂ E) (hinv : ∀ g, ∀ x ∈ Z, ρ g x ∈ Z) {y : Y} (hy : ∀ p, i y p ∈ Z) (r : MonoidAlgebra ℂ G) :
    ∀ p, i (π.asAlgebraHom r y) p ∈ Z := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => intro p; simp
  | add r s hr hs =>
    intro p
    have e : i (π.asAlgebraHom (r + s) y) p = i (π.asAlgebraHom r y) p + i (π.asAlgebraHom s y) p := by
      simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    rw [e]; exact Z.add_mem (hr p) (hs p)
  | single g c =>
    intro p
    have e : i (π.asAlgebraHom (MonoidAlgebra.single g c) y) p = c • ρ (j g) (i y p) := by
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, Pi.smul_apply, eqv]
    rw [e]; exact Z.smul_mem _ (hinv _ _ (hy p))

include eqv in
theorem gen_deg (Q : P → Prop) {y : Y} (hy : ∀ p, Q p → i y p = 0) (r : MonoidAlgebra ℂ G) :
    ∀ p, Q p → i (π.asAlgebraHom r y) p = 0 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => intro p _; simp
  | add r s hr hs =>
    intro p hp
    have e : i (π.asAlgebraHom (r + s) y) p = i (π.asAlgebraHom r y) p + i (π.asAlgebraHom s y) p := by
      simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    rw [e, hr p hp, hs p hp, add_zero]
  | single g c =>
    intro p hp
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, Pi.smul_apply, eqv, hy p hp, map_zero, smul_zero]
end gen

section ent
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)

theorem component_mem_subspace_groupAlgebra_action {y : M.u.M.Y} (hy : ∀ p, M.u.i y p ∈ M.Zs) (r : MonoidAlgebra ℂ (AutomorphicCohomology.GfN D.K M.n)) :
    ∀ p, M.u.i (M.u.M.π.asAlgebraHom r y) p ∈ M.Zs :=
  gen_Z M.u.M.π (fun g => M.u.d.g.π.ρ g) M.u.d.g.j2 M.u.i M.u.harm.eqv M.Zs (M.u.spectralCorrespondence₂.irr _ _ M.cor).1.1.2 hy r

theorem ent_deg {y : M.u.M.Y} {k : ℕ} (hy : ∀ p, p.1.card ≠ k → M.u.i y p = 0) (r : MonoidAlgebra ℂ (AutomorphicCohomology.GfN D.K M.n)) :
    ∀ p, p.1.card ≠ k → M.u.i (M.u.M.π.asAlgebraHom r y) p = 0 :=
  gen_deg M.u.M.π (fun g => M.u.d.g.π.ρ g) M.u.d.g.j2 M.u.i M.u.harm.eqv _ hy r
end ent
end ArtinGaloisProofs.c3
