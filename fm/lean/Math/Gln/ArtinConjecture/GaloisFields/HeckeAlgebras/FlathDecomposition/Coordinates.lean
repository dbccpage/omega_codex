import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalHeckeOperator
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.FlathFixedSpaces
open ArtinGalois.HarmonicCochainModel ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem cG_rfl {n : ℕ} (R : Type) [CommRing R] (g : GL (Fin (n + 1)) R) : cG (rfl : n + 1 = n + 1) R g = g := by
  ext i j
  simp [cG]

theorem isOpen_and_isCompact_map_cG {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] [TopologicalSpace R] (K : Subgroup (GL (Fin N) R))
    (ho : IsOpen (K : Set (GL (Fin N) R))) (hc : IsCompact (K : Set (GL (Fin N) R))) :
    IsOpen ((K.map (cG h R) : Subgroup _) : Set (GL (Fin (n + 1)) R)) ∧
      IsCompact ((K.map (cG h R) : Subgroup _) : Set (GL (Fin (n + 1)) R)) := by
  subst h
  have : K.map (cG rfl R) = K := by
    ext g
    simp [Subgroup.mem_map, cG_rfl]
  rw [this]
  exact ⟨ho, hc⟩

theorem comm_finsum_left {R : Type} {ι : Sort*} [Semiring R] (f : ι → R) (b : R) (h : ∀ i, Commute (f i) b) :
    Commute (∑ᶠ i, f i) b :=
  finsum_induction (fun a => Commute a b) (Commute.zero_left b) (fun _ _ hx hy => hx.add_left hy) h

theorem comm_finsum_right {R : Type} {ι : Sort*} [Semiring R] (a : R) (f : ι → R) (h : ∀ i, Commute a (f i)) :
    Commute a (∑ᶠ i, f i) :=
  (comm_finsum_left f a fun i => (h i).symm).symm


section md
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)

theorem crd_equivariant (p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (x : AutomorphicCohomology.GfN D.K M.n) (y : M.u.M.Y) :
    cochainEntry M p0 (M.u.M.π x y) = actF M x (cochainEntry M p0 y) :=
  M.u.harm.eqv x y p0

set_option maxHeartbeats 800000 in
theorem crd_asAlgebraHom (p0 : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (r : MonoidAlgebra ℂ (AutomorphicCohomology.GfN D.K M.n))
    (y : M.u.M.Y) : cochainEntry M p0 (M.u.M.π.asAlgebraHom r y) = finiteAdelicHeckeAction M r (cochainEntry M p0 y) := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    have h1 : M.u.M.π.asAlgebraHom (MonoidAlgebra.of ℂ _ g) y = M.u.M.π g y := by
      rw [Representation.asAlgebraHom_of]
    have h2 : finiteAdelicHeckeAction M (MonoidAlgebra.of ℂ _ g) = actF M g := by
      unfold finiteAdelicHeckeAction actF; rw [Representation.asAlgebraHom_of]
    rw [h1, h2]
    exact crd_equivariant M p0 g y
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
    simp only [finiteAdelicHeckeAction, map_add, LinearMap.add_apply]
  | smul c a ha =>
    simp only [map_smul, LinearMap.smul_apply, ha]
    simp only [finiteAdelicHeckeAction, map_smul, LinearMap.smul_apply]

end md
end ArtinGaloisProofs.FlathFixedSpaces
