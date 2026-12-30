import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open ArithmeticGroupCohomology (prodGL prodSubgroupPGL localComponentGL)

noncomputable section
namespace DerivedPatching
namespace FiniteDetectionOfClasses
open PermutationModuleMap
variable {F : Fld} [NumberField F]

theorem card_complexPlaces_eq_finrank_realSubfield [IsCMField F] : Fintype.card (AutomorphicRepresentationsGL.CP F) = Module.finrank ℚ (PolarisedDeformation.kp F) := by
  have h1 := AutomorphyLifting.U.UnitaryFieldDictionary.two_mul_card_complexPlaces₂ (K := F)
  have h2 : Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp F) = Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR F) :=
    (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.realSubfieldEquivImage F).toLinearEquiv.finrank_eq.symm
  have h3 := Module.finrank_mul_finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR F) F
  have h4 : Module.finrank (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR F) F = 2 := Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield F) F
  rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal F, h2]
  rw [h4] at h3
  omega

theorem Jw_empty_eq_integralGL2 (u : TameTaylorWilesSystems.Pl F) : IwahoriLevelOn (∅ : Finset (TameTaylorWilesSystems.Pl F)) u = SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by
  rw [IwahoriLevelOn, if_neg (Finset.notMem_empty u), TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]

theorem conj_gl {D : Finset (TameTaylorWilesSystems.Pl F)} {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) {h g} (hh : h ∈ prodGL (IwahoriLevelOn D))
    (hg : g ∈ prodGL (IwahoriCongruenceLevel₂ D w)) : h * g * h⁻¹ ∈ prodGL (IwahoriCongruenceLevel₂ D w) := mem_prodGL_iff₂.2 fun u => by
  have a := mem_prodGL_iff₂.1 hh u
  have b := mem_prodGL_iff₂.1 hg u
  rw [map_mul, map_mul, map_inv]
  obtain rfl | e := eq_or_ne u w
  · rw [Jc_self_eq_Cw] at b ⊢
    rw [IwahoriLevelOn, if_neg hw] at a
    obtain ⟨y, hy, ey⟩ := Subgroup.mem_map.1 b
    let h' : TameTaylorWilesSystems.Kx u 2 := ⟨_, a⟩
    refine Subgroup.mem_map.2 ⟨h' * y * h'⁻¹, (residueGLHom u).normal_ker.conj_mem y hy h', ?_⟩
    rw [map_mul, map_mul, map_inv, ey]
    rfl
  · rw [Jc_eq_Jw_of_ne e] at b ⊢
    exact mul_mem (mul_mem a b) (inv_mem a)

theorem conj_mem_auxiliaryLevel {D : Finset (TameTaylorWilesSystems.Pl F)} {w : TameTaylorWilesSystems.Pl F} (hw : w ∉ D) {k x} (hk : k ∈ prodSubgroupPGL (IwahoriLevelOn D))
    (hx : x ∈ prodSubgroupPGL (IwahoriCongruenceLevel₂ D w)) : k * x * k⁻¹ ∈ prodSubgroupPGL (IwahoriCongruenceLevel₂ D w) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hk
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hx
  exact Subgroup.mem_map.2 ⟨_, conj_gl hw hh hg, by simp⟩

theorem rel_dvd' {A : Type} [Group A] {C K G : Subgroup A} (hKG : K ≤ G) (hn : (C.subgroupOf G).Normal) :
    C.relIndex K ∣ C.relIndex G := by
  have h1 := Subgroup.relIndex_dvd_index_of_normal (C.subgroupOf G) (Subgroup.inclusion hKG).range
  rw [← Subgroup.index_comap] at h1
  have e : (C.subgroupOf G).comap (Subgroup.inclusion hKG) = C.subgroupOf K := by
    ext x; simp [Subgroup.mem_subgroupOf]
  rwa [e] at h1

def InfCongruenceLevel (J : ∀ u : TameTaylorWilesSystems.Pl F, Subgroup (TameTaylorWilesSystems.Gv u 2)) (w u : TameTaylorWilesSystems.Pl F) : Subgroup (TameTaylorWilesSystems.Gv u 2) :=
  J u ⊓ IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w u

theorem isLev_Jm {J : ∀ u : TameTaylorWilesSystems.Pl F, Subgroup (TameTaylorWilesSystems.Gv u 2)} (hJ : ArithmeticGroupCohomology.IsLev J) (w : TameTaylorWilesSystems.Pl F) : ArithmeticGroupCohomology.IsLev (InfCongruenceLevel J w) := by
  have h0 := lev (∅ : Finset (TameTaylorWilesSystems.Pl F)) (Finset.notMem_empty w)
  refine ⟨fun u => ⟨(hJ.1 u).1.inter (h0.1 u).1, inf_le_left.trans (hJ.1 u).2⟩,
    (hJ.2.union (Set.finite_singleton w)).subset fun u hu => ?_⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at c
  apply hu
  rw [InfCongruenceLevel, Jc_eq_Jw_of_ne c.2, Jw_empty_eq_integralGL2, c.1, inf_idem]

theorem lev_aux {K : Subgroup (ArithmeticGroupCohomology.PGa F)} {J : ∀ u : TameTaylorWilesSystems.Pl F, Subgroup (TameTaylorWilesSystems.Gv u 2)} (hK : K ≤ prodSubgroupPGL fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 2))
    (hJ : ArithmeticGroupCohomology.IsLev J) (hJK : prodSubgroupPGL J ≤ K) (w : TameTaylorWilesSystems.Pl F) :
    ArithmeticGroupCohomology.IsLevelPGL (prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w) ⊓ K) := by
  refine ⟨inf_le_right.trans hK, InfCongruenceLevel J w, isLev_Jm hJ w, le_inf ?_ ?_⟩
  · exact Subgroup.map_mono fun g hg => mem_prodGL_iff₂.2 fun u => (Subgroup.mem_inf.1 ((mem_prodGL_iff₂ (J := InfCongruenceLevel J w)).1 hg u)).2
  · exact (Subgroup.map_mono fun g hg => mem_prodGL_iff₂.2 fun u => (Subgroup.mem_inf.1 ((mem_prodGL_iff₂ (J := InfCongruenceLevel J w)).1 hg u)).1).trans hJK

theorem normal_aux {K : Subgroup (ArithmeticGroupCohomology.PGa F)} (hK : K ≤ prodSubgroupPGL fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 2)) (w : TameTaylorWilesSystems.Pl F) :
    ((prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w) ⊓ K).subgroupOf K).Normal := by
  have hK' : K ≤ prodSubgroupPGL (IwahoriLevelOn (∅ : Finset (TameTaylorWilesSystems.Pl F))) := by simpa only [funext Jw_empty_eq_integralGL2] using hK
  refine ⟨fun n hn k => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  exact ⟨conj_mem_auxiliaryLevel (Finset.notMem_empty w) (hK' k.2) hn.1, (k * n * k⁻¹).2⟩

theorem idx_aux {l : ℕ} (hl : l.Prime) {K : Subgroup (ArithmeticGroupCohomology.PGa F)} (hK : K ≤ prodSubgroupPGL fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 2)) {w : TameTaylorWilesSystems.Pl F}
    (hq : ¬ l ∣ Ideal.absNorm w.asIdeal * (Ideal.absNorm w.asIdeal ^ 2 - 1)) :
    ¬ l ∣ (prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w) ⊓ K).relIndex K := by
  have hK' : K ≤ prodSubgroupPGL (IwahoriLevelOn (∅ : Finset (TameTaylorWilesSystems.Pl F))) := by simpa only [funext Jw_empty_eq_integralGL2] using hK
  have hw := Finset.notMem_empty w
  have hn : ((prodSubgroupPGL (IwahoriCongruenceLevel₂ (∅ : Finset (TameTaylorWilesSystems.Pl F)) w)).subgroupOf (prodSubgroupPGL (IwahoriLevelOn (∅ : Finset (TameTaylorWilesSystems.Pl F))))).Normal :=
    ⟨fun n hn k => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact conj_mem_auxiliaryLevel hw k.2 hn⟩
  rw [Subgroup.inf_relIndex_right]
  exact idx_cop hl hq ((rel_dvd' hK' hn).trans (idx_dvd ∅ hw))
end FiniteDetectionOfClasses
end DerivedPatching
