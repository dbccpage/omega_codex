import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CongruenceSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDescent.FiniteGroupAveraging
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1c
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n)

def Fix (m : ℕ) : Submodule ℂ σ.V where
  carrier := {v | ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, σ.π g v = v}
  add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => map_zero _
  smul_mem' := fun c v hv g hg => by rw [map_smul, hv g hg]

theorem mem_Fix (m : ℕ) (v : σ.V) : v ∈ Fix σ m ↔ ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, σ.π g v = v := Iff.rfl

theorem admis : SymplecticTransfer.Admis σ.π := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π σ.smooth (RegularReciprocity.WeilDeligneComparison₂.irred_of σ)

theorem fix_fd (m : ℕ) : FiniteDimensional ℂ (Fix σ m) := by
  obtain ⟨W, hW, h⟩ := (admis σ).2 (SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) (SymplecticTransfer.principalCongruenceSubgroupGL_open m)
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun v hv => h v hv

theorem fix_integralGLSubgroup {m : ℕ} {k : x.G n} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) {v : σ.V} (hv : v ∈ Fix σ m) :
    σ.π k v ∈ Fix σ m := (mem_Fix σ m _).2 fun g hg => by
  have h1 : k⁻¹ * g * k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m := by
    simpa using SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem hk) hg
  have : g * k = k * (k⁻¹ * g * k) := by group
  rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply, hv _ h1]

theorem exists_fix (v : σ.V) : ∃ m, v ∈ Fix σ m := by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := x.v) (ι := Fin n) ((σ.smooth v).mem_nhds (by simp))
  exact ⟨m, fun g hg => hm g hg⟩

theorem central (z : x.Kˣ) : ∃ c : ℂ, ∀ v, σ.π (RamanujanSelberg.blockScalarDiagonal n z) v = c • v := by
  have hirr := RegularReciprocity.WeilDeligneComparison₂.irred_of σ
  haveI := hirr.1
  obtain ⟨v0, hv0⟩ := exists_ne (0 : σ.V)
  obtain ⟨m, hm⟩ := exists_fix σ v0
  haveI := fix_fd σ m
  haveI : Nontrivial (Fix σ m) := ⟨⟨⟨v0, hm⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  have hc : ∀ g : x.G n, ∀ v, σ.π (RamanujanSelberg.blockScalarDiagonal n z) (σ.π g v) = σ.π g (σ.π (RamanujanSelberg.blockScalarDiagonal n z) v) := fun g v => by
    rw [← Module.End.mul_apply, ← map_mul, scalarMatrix_central₂, map_mul, Module.End.mul_apply]
  have hst : ∀ v ∈ Fix σ m, σ.π (RamanujanSelberg.blockScalarDiagonal n z) v ∈ Fix σ m := fun v hv => (mem_Fix σ m _).2 fun g hg => by
    rw [← hc, hv g hg]
  let f : Module.End ℂ (Fix σ m) := (σ.π (RamanujanSelberg.blockScalarDiagonal n z)).restrict hst
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue f
  obtain ⟨w, hw⟩ := hc'.exists_hasEigenvector
  let W : Submodule ℂ σ.V := LinearMap.ker (σ.π (RamanujanSelberg.blockScalarDiagonal n z) - c • LinearMap.id)
  have memW : ∀ ξ, ξ ∈ W ↔ σ.π (RamanujanSelberg.blockScalarDiagonal n z) ξ = c • ξ := fun ξ => by
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hW : ∀ g, ∀ ξ ∈ W, σ.π g ξ ∈ W := fun g ξ hξ => by
    rw [memW] at hξ ⊢; rw [hc, hξ, map_smul]
  have hwW : w.1 ∈ W := by
    rw [memW]; exact congrArg Subtype.val hw.apply_eq_smul
  rcases hirr.2 W hW with h | h
  · exfalso; rw [h] at hwW
    exact hw.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 hwW))
  · exact ⟨c, fun v => (memW v).1 (h ▸ Submodule.mem_top)⟩

theorem ZK_stable_of_integralGL_stable {W : Submodule ℂ σ.V} (hW : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), ∀ v ∈ W, σ.π k v ∈ W) :
    ∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ W, σ.π g v ∈ W := by
  rintro _ ⟨z, k, hk, rfl⟩ v hv
  obtain ⟨c, hc⟩ := central σ z
  rw [map_mul, Module.End.mul_apply, hc]
  exact W.smul_mem c (hW k (mem_maximalCompact_iff_integralGL.1 hk) v hv)

def fixedVectorsAction (m : ℕ) : ↥(SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) →* Module.End ℂ (Fix σ m) where
  toFun k := (σ.π k).restrict (fun v hv => fix_integralGLSubgroup σ k.2 hv)
  map_one' := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.restrict_coe_apply]; simp)
  map_mul' k k' := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.restrict_coe_apply, Module.End.mul_apply, LinearMap.restrict_coe_apply,
      LinearMap.restrict_coe_apply, Subgroup.coe_mul, map_mul, Module.End.mul_apply])

def fixedVectorsQuotientAction (m : ℕ) : (↥(SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) ⧸ (SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m).subgroupOf (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n))) →*
    Module.End ℂ (Fix σ m) :=
  QuotientGroup.lift _ (fixedVectorsAction σ m) (by
    intro k hk
    rw [MonoidHom.mem_ker]
    refine LinearMap.ext fun v => Subtype.ext ?_
    show σ.π k v.1 = v.1
    exact v.2 k (Subgroup.mem_subgroupOf.1 hk))

theorem proj (m : ℕ) (U : Submodule ℂ σ.V) (hU : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), ∀ v ∈ U, σ.π k v ∈ U) :
    ∃ P : Fix σ m →ₗ[ℂ] Fix σ m, (∀ v, (P v).1 ∈ U) ∧ (∀ v : Fix σ m, v.1 ∈ U → P v = v) ∧
      ∀ k (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) (v : Fix σ m), (P ⟨σ.π k v.1, fix_integralGLSubgroup σ hk v.2⟩).1 = σ.π k (P v).1 := by
  haveI : Finite (↥(SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) ⧸ (SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m).subgroupOf (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n))) :=
    Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨P, h1, h2, h3⟩ := AutomorphicTensorProduct.avg_proj (fixedVectorsQuotientAction σ m) (U.comap (Fix σ m).subtype) (by
    intro q
    induction q using QuotientGroup.induction_on with
    | H k =>
      intro v hv
      exact hU k.1 k.2 v.1 hv)
  refine ⟨P, fun v => h1 v, fun v hv => h2 v hv, fun k hk v => ?_⟩
  have := h3 (QuotientGroup.mk ⟨k, hk⟩) v
  exact congrArg Subtype.val this

end ArtinGaloisProofs.a5_e1c
