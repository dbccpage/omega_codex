import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.BlockTriangularGroup
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.CongruenceSubgroupHomology
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber

open Matrix ArtinAllFields.Cx ArtinAllFields.Ch

section top
variable {m α R : Type} [Fintype m] [DecidableEq m] [LinearOrder α] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_blockUnipotentOf (b : m → α) : Continuous fun x : m → m → R => blockUnipotentOf b x := by
  unfold blockUnipotentOf
  refine continuous_const.add ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [of_apply]
  split_ifs
  · exact (continuous_apply j).comp (continuous_apply i)
  · exact continuous_const

theorem continuous_uni (b : m → α) : Continuous (uni b : (m → m → R) → GL m R) := by
  refine Units.continuous_iff.2 ⟨continuous_blockUnipotentOf b, ?_⟩
  show Continuous fun x => (blockUnipotentOf b x).adjugate
  exact Continuous.matrix_adjugate (continuous_blockUnipotentOf b)

theorem continuous_blockDiagonalUnit (b : m → α) : Continuous (bdU b R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun d : (∀ c : α, GL {i // b i = c} R) => bdiag b (fun c => ((d c : GL _ R) : Matrix _ _ R))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases h : b j = b i
    · have : (fun d : (∀ c : α, GL {i // b i = c} R) => bdiag b (fun c => ((d c : GL _ R) : Matrix _ _ R)) i j) =
          fun d => ((d (b i) : GL {k // b k = b i} R) : Matrix {k // b k = b i} {k // b k = b i} R) ⟨i, rfl⟩ ⟨j, h⟩ := funext fun d => bdiag_apply_of b _ rfl h
      rw [this]
      exact (continuous_apply _).comp ((continuous_apply _).comp
        ((Units.continuous_val (M := Matrix {k // b k = b i} {k // b k = b i} R)).comp (continuous_apply (b i))))
    · have : (fun d : (∀ c : α, GL {i // b i = c} R) => bdiag b (fun c => ((d c : GL _ R) : Matrix _ _ R)) i j) =
          fun _ => 0 := funext fun d => bdiag_apply_ne b _ (Ne.symm h)
      rw [this]
      exact continuous_const
  · show Continuous fun d : (∀ c : α, GL {i // b i = c} R) => bdiag b (fun c => (((d c)⁻¹ : GL _ R) : Matrix _ _ R))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases h : b j = b i
    · have : (fun d : (∀ c : α, GL {i // b i = c} R) => bdiag b (fun c => (((d c)⁻¹ : GL _ R) : Matrix _ _ R)) i j) =
          fun d => (((d (b i))⁻¹ : GL {k // b k = b i} R) : Matrix {k // b k = b i} {k // b k = b i} R) ⟨i, rfl⟩ ⟨j, h⟩ := funext fun d => bdiag_apply_of b _ rfl h
      rw [this]
      exact (continuous_apply _).comp ((continuous_apply _).comp
        ((Units.continuous_coe_inv (M := Matrix {k // b k = b i} {k // b k = b i} R)).comp (continuous_apply (b i))))
    · have : (fun d : (∀ c : α, GL {i // b i = c} R) => bdiag b (fun c => (((d c)⁻¹ : GL _ R) : Matrix _ _ R)) i j) =
          fun _ => 0 := funext fun d => bdiag_apply_ne b _ (Ne.symm h)
      rw [this]
      exact continuous_const

end top

variable {K : Type} [Field K] [NumberField K]

theorem classesι {ι : Type} [Fintype ι] [DecidableEq ι] {U : Subgroup (GL ι (ArtinSoluble.Z.K.Af K))}
    (o : IsOpen (U : Set (GL ι (ArtinSoluble.Z.K.Af K)))) :
    ∃ F : Finset (GL ι (ArtinSoluble.Z.K.Af K)), ∀ g, ∃ γ : GL ι K, ∃ f ∈ F, ∃ j ∈ U,
      g = Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) γ * f * j := by
  let e := Fintype.equivFin ι
  let E : ∀ (R : Type) [CommRing R], GL ι R ≃* GL (Fin (Fintype.card ι)) R :=
    fun R _ => Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv
  have hE : ∀ (R : Type) [CommRing R] (g : GL (Fin (Fintype.card ι)) R),
      (((E R).symm g : GL ι R) : Matrix ι ι R) = (g : Matrix _ _ R).submatrix e e := fun R _ g => rfl
  have cont : Continuous ((E (ArtinSoluble.Z.K.Af K)).symm) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · have : (Units.val ∘ (E (ArtinSoluble.Z.K.Af K)).symm) = fun g : GL (Fin (Fintype.card ι)) (ArtinSoluble.Z.K.Af K) => (g : Matrix _ _ (ArtinSoluble.Z.K.Af K)).submatrix e e :=
        funext fun g => hE _ g
      rw [this]
      exact Units.continuous_val.matrix_submatrix e e
    · have : (fun g => (((E (ArtinSoluble.Z.K.Af K)).symm g)⁻¹ : GL ι (ArtinSoluble.Z.K.Af K)).val) =
          fun g : GL (Fin (Fintype.card ι)) (ArtinSoluble.Z.K.Af K) => ((g⁻¹ : GL _ (ArtinSoluble.Z.K.Af K)) : Matrix _ _ (ArtinSoluble.Z.K.Af K)).submatrix e e :=
        funext fun g => by rw [← map_inv]; exact hE _ _
      rw [this]
      exact Units.continuous_coe_inv.matrix_submatrix e e
  obtain ⟨F, hF⟩ := ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.CongruenceSubgroupHomology.classes (K := K) (N := Fintype.card ι)
    (U := U.comap (E (ArtinSoluble.Z.K.Af K)).symm.toMonoidHom) (o.preimage cont)
  refine ⟨F.image (E (ArtinSoluble.Z.K.Af K)).symm, fun g => ?_⟩
  obtain ⟨γ, f, hf, j, hj, eq⟩ := hF (E _ g)
  refine ⟨(E K).symm γ, (E _).symm f, Finset.mem_image_of_mem _ hf, (E _).symm j, hj, ?_⟩
  have h1 : g = (E _).symm (E _ g) := by simp
  rw [h1, eq, map_mul, map_mul]
  congr 2

theorem dense_entries (m : Type) : DenseRange (fun y : m → m → K => fun i j => algebraMap K (ArtinSoluble.Z.K.Af K) (y i j)) :=
  .piMap fun _ => .piMap fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap

theorem blockUnipotent_strong_approximation {m α : Type} [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α)
    {L : Subgroup (GL m (ArtinSoluble.Z.K.Af K))} (o : IsOpen (L : Set (GL m (ArtinSoluble.Z.K.Af K)))) {u : GL m (ArtinSoluble.Z.K.Af K)}
    (hu : u ∈ blockUnipotentMatrices b (ArtinSoluble.Z.K.Af K)) :
    ∃ υ ∈ blockUnipotentMatrices b K, ∃ l ∈ L, u = Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) υ * l := by
  have hc := continuous_uni (R := ArtinSoluble.Z.K.Af K) b
  have ex : u = uni b (fun i j => (u : Matrix m m (ArtinSoluble.Z.K.Af K)) i j) := eq_uni b hu
  obtain ⟨y, hy⟩ := (dense_entries (K := K) m).exists_mem_open (s := {z | u⁻¹ * uni b z ∈ L})
    (o.preimage (continuous_const.mul hc)) ⟨fun i j => (u : Matrix m m (ArtinSoluble.Z.K.Af K)) i j, by
      simp only [Set.mem_setOf_eq, ← ex, inv_mul_cancel]; exact one_mem L⟩
  refine ⟨uni b y, uni_mem b y, (u⁻¹ * uni b (fun i j => algebraMap K (ArtinSoluble.Z.K.Af K) (y i j)))⁻¹, inv_mem hy, ?_⟩
  rw [map_uni]
  group

theorem core {m α : Type} [Fintype m] [DecidableEq m] [LinearOrder α] [Fintype α] (b : m → α)
    {L : Subgroup (GL m (ArtinSoluble.Z.K.Af K))} (o : IsOpen (L : Set (GL m (ArtinSoluble.Z.K.Af K)))) :
    ∃ T : Finset (GL m (ArtinSoluble.Z.K.Af K)), ∀ q ∈ blockTriangularUnitsSubgroup b (ArtinSoluble.Z.K.Af K), ∃ γ ∈ blockTriangularUnitsSubgroup b K, ∃ t ∈ T, ∃ l ∈ L,
      q = Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) γ * t * l := by
  have hΦ : Continuous (bdU b (ArtinSoluble.Z.K.Af K)) := continuous_blockDiagonalUnit b
  let Uc : ∀ c : α, Subgroup (GL {i // b i = c} (ArtinSoluble.Z.K.Af K)) :=
    fun c => (L.comap (bdU b (ArtinSoluble.Z.K.Af K))).comap (MonoidHom.mulSingle (fun c => GL {i // b i = c} (ArtinSoluble.Z.K.Af K)) c)
  have oc : ∀ c, IsOpen (Uc c : Set (GL {i // b i = c} (ArtinSoluble.Z.K.Af K))) :=
    fun c => (o.preimage hΦ).preimage (continuous_mulSingle c)
  choose F hF using fun c => classesι (K := K) (oc c)
  refine ⟨(Fintype.piFinset F).image (bdU b (ArtinSoluble.Z.K.Af K)), fun q hq => ?_⟩
  choose γ f hf j hj e using fun c => hF c (lev b hq c)
  have hd : lev b hq = (fun c => Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) (γ c)) * f * j := funext e
  have hjL : bdU b (ArtinSoluble.Z.K.Af K) j ∈ L := by
    have : j ∈ Subgroup.pi Set.univ Uc := fun c _ => hj c
    exact (Subgroup.pi_le_iff.2 fun c => Subgroup.map_comap_le _ _) this
  have hu'm := inv_levi_mul_mem_blockUnipotentMatrices b hq
  have hp : bdU b (ArtinSoluble.Z.K.Af K) f * bdU b (ArtinSoluble.Z.K.Af K) j ∈ blockTriangularUnitsSubgroup b (ArtinSoluble.Z.K.Af K) :=
    mul_mem (blockDiagonalUnit_mem_blockTriangularSubgroup b _) (blockDiagonalUnit_mem_blockTriangularSubgroup b _)
  have hw := conj_mem_blockUnipotentMatrices b hp hu'm
  let L'' := L.comap (MulAut.conj (bdU b (ArtinSoluble.Z.K.Af K) f)⁻¹).toMonoidHom
  have o'' : IsOpen (L'' : Set (GL m (ArtinSoluble.Z.K.Af K))) :=
    o.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨υ, hυ, z, hz, ez⟩ := blockUnipotent_strong_approximation b o'' hw
  refine ⟨bdU b K γ * υ, mul_mem (blockDiagonalUnit_mem_blockTriangularSubgroup b γ) hυ.1, bdU b (ArtinSoluble.Z.K.Af K) f,
    Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hf),
    (bdU b (ArtinSoluble.Z.K.Af K) f)⁻¹ * z * bdU b (ArtinSoluble.Z.K.Af K) f * bdU b (ArtinSoluble.Z.K.Af K) j, ?_, ?_⟩
  · refine mul_mem ?_ hjL
    have : (MulAut.conj (bdU b (ArtinSoluble.Z.K.Af K) f)⁻¹) z ∈ L := hz
    simpa using this
  · rw [map_mul, map_blockDiagonalUnit]
    have h2 : bdU b (ArtinSoluble.Z.K.Af K) (lev b hq) =
        bdU b (ArtinSoluble.Z.K.Af K) (fun c => Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) (γ c)) *
          (bdU b (ArtinSoluble.Z.K.Af K) f * bdU b (ArtinSoluble.Z.K.Af K) j) := by
      rw [hd, map_mul, map_mul, mul_assoc]
    calc q = bdU b (ArtinSoluble.Z.K.Af K) (fun c => Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) (γ c)) *
          ((bdU b (ArtinSoluble.Z.K.Af K) f * bdU b (ArtinSoluble.Z.K.Af K) j) * ((bdU b (ArtinSoluble.Z.K.Af K) (lev b hq))⁻¹ * q) *
            (bdU b (ArtinSoluble.Z.K.Af K) f * bdU b (ArtinSoluble.Z.K.Af K) j)⁻¹) * (bdU b (ArtinSoluble.Z.K.Af K) f * bdU b (ArtinSoluble.Z.K.Af K) j) := by
          rw [h2]; group
      _ = bdU b (ArtinSoluble.Z.K.Af K) (fun c => Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) (γ c)) *
          (Matrix.GeneralLinearGroup.map (algebraMap K (ArtinSoluble.Z.K.Af K)) υ * z) *
            (bdU b (ArtinSoluble.Z.K.Af K) f * bdU b (ArtinSoluble.Z.K.Af K) j) := by rw [ez]
      _ = _ := by group

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber
