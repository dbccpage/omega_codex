import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.JacquetAdmissibility
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem smooth' (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Smooth (H := GL (Fin n) (Fv x.F x.v)) σ.π := σ.smooth

theorem irred' (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Irred (H := GL (Fin n) (Fv x.F x.v)) σ.π := by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ =>
      e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)

theorem admis' (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Admis (H := GL (Fin n) (Fv x.F x.v)) σ.π :=
  LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π (smooth' σ) (irred' σ)

def wt (n i : ℕ) : Fin n → ℤ := fun a => if a.val < i then 1 else 0

abbrev D (x : LocalCorrespondence.LF) (n : ℕ) : LocalHarmonicAnalysis.Jac.JD x.v (Fin n) (GL (Fin n) (Fv x.F x.v)) := LocalHarmonicAnalysis.Jac.glD x.v (Fin n)

theorem mem_U {i : ℕ} {g : GL (Fin n) (Fv x.F x.v)} :
    g ∈ (D x n).U (wt n i) ↔ ∃ u : RamanujanSelberg.Blk n i → Fv x.F x.v, g = RamanujanSelberg.uni u := by
  change g ∈ unipotentRadicalGL (wt n i) (Fv x.F x.v) ↔ _
  rw [mem_unipotentRadicalGL]
  constructor
  · intro h
    refine ⟨fun p => g.val p.1.1 p.1.2, Units.ext (Matrix.ext fun a b => ?_)⟩
    simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply]
    split_ifs with hab
    · have : a ≠ b := by rintro rfl; omega
      simp [Matrix.one_apply_ne this]
    · rw [add_zero]
      refine h a b ?_
      unfold wt; split_ifs <;> omega
  · rintro ⟨u, rfl⟩ a b hab
    simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply]
    split_ifs with h
    · simp [wt, h.1, not_lt.2 h.2] at hab
    · simp

theorem blockWeight_value_eq (σ : LocalCorrespondence.Irr x n) (i : ℕ) :
    cv (H := GL (Fin n) (Fv x.F x.v)) σ.π ((D x n).U (wt n i)) = ArtinGalois.CyclicBaseChangeInputs.JacquetKernel σ i := by
  refine le_antisymm (coinvariantsKer_le₂ fun a ha ξ => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨u, rfl⟩ := mem_U.1 ha
    exact Submodule.subset_span ⟨u, ξ, rfl⟩
  · rintro _ ⟨u, a, rfl⟩
    exact action_sub_mem_coinvariantsKer (mem_U.2 ⟨u, rfl⟩) a

theorem mem_L {i : ℕ} {g : GL (Fin n) (Fv x.F x.v)} (h : g ∈ (D x n).L (wt n i)) :
    ArtinGalois.CyclicBaseChangeInputs.IsLev (x := x) i g := by
  intro a b hab
  refine mem_weightLeviGL.1 h a b ?_
  unfold wt; split_ifs <;> simp_all

def stab (σ : LocalCorrespondence.Irr x n) (a : σ.V) : Subgroup (GL (Fin n) (Fv x.F x.v)) where
  carrier := {g | σ.π g a = a}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    show σ.π (g * h) a = a
    rw [map_mul, Module.End.mul_apply, hh, hg]
  inv_mem' := fun {g} hg => by
    show σ.π g⁻¹ a = a
    conv_lhs => rw [← (show σ.π g a = a from hg)]
    simp

end ArtinGaloisProofs.JacquetAdmissibility
