import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.IntegralFiniteAdeles
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def IntegralAdelicPeriods (ψ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) : AddSubgroup (Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) where
  carrier := {v | v ∈ OhM K N ∧ ∀ y, ψ (y + v) = ψ y}
  zero_mem' := ⟨zero_mem _, fun y => by rw [add_zero]⟩
  add_mem' := fun {v w} hv hw => ⟨add_mem hv.1 hw.1, fun y => by rw [← add_assoc, hw.2, hv.2]⟩
  neg_mem' := fun {v} hv => ⟨neg_mem hv.1, fun y => by
    have := hv.2 (y + -v)
    rw [neg_add_cancel_right] at this
    exact this.symm⟩

theorem isOpen_integralAdelicPeriods (ψ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) (h1 : IsLocallyConstant ψ) (h2 : HasCompactSupport ψ) :
    IsOpen (IntegralAdelicPeriods ψ : Set (Matrix (Fin N) (Fin N) (FiniteAdeles₈ K))) := by
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  refine Filter.mem_of_superset (Filter.inter_mem ((isOpen_and_isCompact_ohM N).1.mem_nhds (zero_mem (OhM K N)))
    (per_nhds ψ h1 h2)) fun v hv => ?_
  exact ⟨hv.1, hv.2⟩

theorem exists_D (ψ : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) → ℂ) (h1 : IsLocallyConstant ψ) (h2 : HasCompactSupport ψ) :
    ∃ D : ℕ, 0 < D ∧ ∀ z : Matrix (Fin N) (Fin N) (𝓞 K), (D • z).map (algebraMap (𝓞 K) (FiniteAdeles₈ K)) ∈ IntegralAdelicPeriods ψ := by
  set ι₀ : Matrix (Fin N) (Fin N) (𝓞 K) →+ OhM K N :=
    AddMonoidHom.codRestrict ((algebraMap (𝓞 K) (FiniteAdeles₈ K)).toAddMonoidHom.mapMatrix) (OhM K N)
      (fun z i j => alg_int (z i j))
  set Q' := (IntegralAdelicPeriods ψ).addSubgroupOf (OhM K N)
  have : CompactSpace (OhM K N) := isCompact_iff_compactSpace.mp (isOpen_and_isCompact_ohM N).2
  have hQ' : IsOpen (Q' : Set (OhM K N)) := (isOpen_integralAdelicPeriods ψ h1 h2).preimage continuous_subtype_val
  have : Finite ((OhM K N) ⧸ Q') := AddSubgroup.quotient_finite_of_isOpen Q' hQ'
  set φq := (QuotientAddGroup.mk' Q').comp ι₀
  have : Finite (Matrix (Fin N) (Fin N) (𝓞 K) ⧸ φq.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange φq).toEquiv.symm
  refine ⟨φq.ker.index, Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite), fun z => ?_⟩
  have hm := AddSubgroup.nsmul_index_mem φq.ker z
  rw [AddMonoidHom.mem_ker] at hm
  have h3 : ι₀ (φq.ker.index • z) ∈ Q' := (QuotientAddGroup.eq_zero_iff _).mp hm
  exact h3

def ScaledIntegralMatrixLattice (D : ℕ) : AddSubgroup (Matrix (Fin N) (Fin N) K) where
  carrier := {w | ∃ z : Matrix (Fin N) (Fin N) (𝓞 K), w = (D : K) • z.map (algebraMap (𝓞 K) K)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
    exact ⟨z + z', by rw [Matrix.map_add _ (map_add _), smul_add]⟩
  neg_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨-z, by rw [Matrix.map_neg _ (map_neg _), smul_neg]⟩

theorem map_smul_map_algebraMap_finiteAdele (D : ℕ) (z : Matrix (Fin N) (Fin N) (𝓞 K)) :
    ((D : K) • z.map (algebraMap (𝓞 K) K)).map (algebraMap K (FiniteAdeles₈ K)) = (D • z).map (algebraMap (𝓞 K) (FiniteAdeles₈ K)) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [nsmul_eq_mul, map_mul, map_mul, map_natCast, map_natCast]
  rfl

end ArtinGaloisProofs.z6pull
