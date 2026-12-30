import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.CongruenceSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open Module Module.End Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.BlockTraceLinearAlgebra
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem trOn_zero_of_disj {X Y : Submodule ℂ W} (hd : Disjoint X Y) {f : Module.End ℂ W}
    (hf : MapsTo f X Y) : trOn X f = 0 := by
  unfold trOn; split_ifs with hm
  · have : f.restrict hm = 0 := by
      ext y
      simpa using (Submodule.disjoint_def.1 hd) _ (hm y y.2) (hf y.2)
    rw [this, map_zero]
  · rfl

theorem trace_blk [FiniteDimensional ℂ W] {ι : Type} [DecidableEq ι] {N : ι → Submodule ℂ W}
    (h : DirectSum.IsInternal N) (hN : {i | N i ≠ ⊥}.Finite) (σ : ι → ι) {f : Module.End ℂ W}
    (hf : ∀ i, MapsTo f (N i) (N (σ i))) :
    LinearMap.trace ℂ W f = ∑ i ∈ hN.toFinset, trOn (N i) f := by
  set s := hN.toFinset
  have h' : DirectSum.IsInternal fun i : s => N i := by
    convert! DirectSum.isInternal_ne_bot_iff.mpr h <;> simp [s]
  let b : (i : s) → Basis (Module.Free.ChooseBasisIndex ℂ (N i)) ℂ (N i) := fun i => Module.Free.chooseBasis ℂ (N i)
  rw [LinearMap.trace_eq_matrix_trace ℂ (h'.collectedBasis b), Matrix.trace, Fintype.sum_sigma, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, DirectSum.IsInternal.collectedBasis_coe]
  by_cases hs : σ i = i
  · have hm : ∀ y ∈ N i, f y ∈ N i := fun y hy => hs ▸ hf i hy
    rw [trOn, dif_pos hm, LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    exact h'.collectedBasis_repr_of_mem b (hm _ (b i k).2)
  · have hd : Disjoint (N i) (N (σ i)) := h.submodule_iSupIndep.pairwiseDisjoint (Ne.symm hs)
    rw [trOn_zero_of_disj hd (hf i)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hσs : σ i ∈ s
    · exact h'.collectedBasis_repr_of_mem_ne b (i := ⟨σ i, hσs⟩) (fun e => hs (congrArg Subtype.val e)) (hf i (b i k).2)
    · have h0 : N (σ i) = ⊥ := by simpa [s] using hσs
      have : f (b i k) = 0 := by simpa [h0] using hf i (b i k).2
      simp [this]

theorem trace_twist [FiniteDimensional ℂ W] (B N N' : Module.End ℂ W) (c : ℂ) (hN : IsNilpotent N)
    (hc : Commute N N') (h1 : N * B = B * N') (h2 : N' * B = B * N) :
    LinearMap.trace ℂ W (B * (algebraMap ℂ _ c + N)) = c * LinearMap.trace ℂ W B := by
  have hM : IsNilpotent (N' * N) := hc.symm.isNilpotent_mul_left hN
  have hcm : Commute (B * B) (N' * N) := by
    show B * B * (N' * N) = N' * N * (B * B)
    symm
    calc N' * N * (B * B) = N' * (N * B) * B := by noncomm_ring
      _ = N' * (B * N') * B := by rw [h1]
      _ = (N' * B) * (N' * B) := by noncomm_ring
      _ = (B * N) * (B * N) := by rw [h2]
      _ = B * (N * B) * N := by noncomm_ring
      _ = B * (B * N') * N := by rw [h1]
      _ = B * B * (N' * N) := by noncomm_ring
  have hsq : (B * N) ^ 2 = B * B * (N' * N) := by
    calc (B * N) ^ 2 = B * (N * B) * N := by noncomm_ring
      _ = B * (B * N') * N := by rw [h1]
      _ = B * B * (N' * N) := by noncomm_ring
  have hBN : IsNilpotent (B * N) := IsNilpotent.of_pow (m := 2) (by rw [hsq]; exact hcm.isNilpotent_mul_left hM)
  have h0 : LinearMap.trace ℂ W (B * N) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hBN).eq_zero
  rw [mul_add, map_add, h0, add_zero, ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul]

end UnitaryBaseChange.BlockTraceLinearAlgebra
end
end
section
open Module Module.End Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.BlockTraceLinearAlgebra
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {ι : Type} (T : ι → Module.End ℂ W)

def SimultaneousGenEigenspace (ψ : ι → ℂ) : Submodule ℂ W := ⨅ i, (T i).maxGenEigenspace (ψ i)

theorem isInternal_simultaneousGenEigenspace (hc : ∀ i j, Commute (T i) (T j)) : DirectSum.IsInternal (SimultaneousGenEigenspace T) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (independent_iInf_maxGenEigenspace_of_forall_mapsTo T fun i j φ => mapsTo_maxGenEigenspace_of_comm (hc j i) φ)
    (iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo T (fun i j φ => mapsTo_maxGenEigenspace_of_comm (hc j i) φ)
      fun i => iSup_maxGenEigenspace_eq_top (T i))

theorem finite_simultaneousGenEigenspace_ne_bot (hc : ∀ i j, Commute (T i) (T j)) : {ψ | SimultaneousGenEigenspace T ψ ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (isInternal_simultaneousGenEigenspace T hc).submodule_iSupIndep

theorem mapsTo_simultaneousGenEigenspace {B : Module.End ℂ W} (κ : ι → ι) {ψ ψ' : ι → ℂ} (h : ∀ j, B * T (κ j) = T j * B)
    (hψ : ∀ j, ψ' j = ψ (κ j)) : MapsTo B (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T ψ') := by
  intro v hv
  rw [SetLike.mem_coe, SimultaneousGenEigenspace, mem_iInf_maxGenEigenspace_iff] at hv ⊢
  intro j
  obtain ⟨k, hk⟩ := hv (κ j)
  refine ⟨k, ?_⟩
  have hs : SemiconjBy B (T (κ j) - ψ (κ j) • 1) (T j - ψ' j • 1) := by
    unfold SemiconjBy; rw [hψ, mul_sub, sub_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have := congrArg (fun F : Module.End ℂ W => F v) (hs.pow_right k).eq
  simp only [Module.End.mul_apply] at this
  rw [← this]
  convert map_zero B using 2

theorem trace_main (hc : ∀ i j, Commute (T i) (T j)) (θ : ι → ι) (hθ : ∀ i, θ (θ i) = i)
    (I A : Module.End ℂ W) (hI : ∀ i, I * T i = T (θ i) * I) (hA : ∀ i, A * T i = T i * A) (x : ι) :
    LinearMap.trace ℂ W (I * T x * A) = ∑ ψ ∈ (finite_simultaneousGenEigenspace_ne_bot T hc).toFinset, ψ x * trOn (SimultaneousGenEigenspace T ψ) (I * A) := by
  have mA : ∀ ψ, MapsTo A (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T ψ) := fun ψ => mapsTo_simultaneousGenEigenspace T id (fun j => hA j) (fun j => rfl)
  have mT : ∀ y ψ, MapsTo (T y) (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T ψ) := fun y ψ => mapsTo_simultaneousGenEigenspace T id (fun j => (hc y j).eq) (fun j => rfl)
  have e1 : ∀ y, I * T (θ y) = T y * I := fun y => by rw [hI, hθ]
  have mI : ∀ ψ, MapsTo I (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T (ψ ∘ θ)) := fun ψ => mapsTo_simultaneousGenEigenspace T θ (fun j => e1 j) (fun j => rfl)
  have mf : ∀ ψ, MapsTo (I * T x * A) (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T (ψ ∘ θ)) := fun ψ v hv => mI ψ (mT x ψ (mA ψ hv))
  rw [trace_blk (isInternal_simultaneousGenEigenspace T hc) (finite_simultaneousGenEigenspace_ne_bot T hc) (fun ψ => ψ ∘ θ) mf]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  by_cases hs : ψ ∘ θ = ψ
  · have m1 : ∀ y ∈ SimultaneousGenEigenspace T ψ, (I * T x * A) y ∈ SimultaneousGenEigenspace T ψ := fun y hy => hs ▸ mf ψ hy
    have m2 : ∀ y ∈ SimultaneousGenEigenspace T ψ, (I * A) y ∈ SimultaneousGenEigenspace T ψ := fun y hy => hs ▸ (mI ψ (mA ψ hy))
    rw [trOn, trOn, dif_pos m1, dif_pos m2]
    have hψθ : ψ (θ x) = ψ x := congrFun hs x
    obtain ⟨a, ha⟩ : ∃ a, a = algebraMap ℂ (Module.End ℂ W) (ψ x) := ⟨_, rfl⟩
    have ms : ∀ y, MapsTo (T y - a) (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T ψ) := fun y v hv => by
      rw [ha]; exact (SimultaneousGenEigenspace T ψ).sub_mem (mT y ψ hv) ((SimultaneousGenEigenspace T ψ).smul_mem _ hv)
    have hN : IsNilpotent ((T x - a).restrict (ms x)) := by
      subst ha
      exact isNilpotent_restrict_of_le (iInf_le _ x) (isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (T x) (ψ x))
    have hca : ∀ F : Module.End ℂ W, a * F = F * a := fun F => by rw [ha]; exact Algebra.commutes _ _
    have E1 : (T x - a) * (I * A) = (I * A) * (T (θ x) - a) := by
      rw [sub_mul, mul_sub, hca (I * A)]
      congr 1
      symm
      rw [mul_assoc I A, hA, ← mul_assoc I (T (θ x)) A, e1, mul_assoc]
    have E2 : (T (θ x) - a) * (I * A) = (I * A) * (T x - a) := by
      rw [sub_mul, mul_sub, hca (I * A)]
      congr 1
      symm
      rw [mul_assoc I A, hA, ← mul_assoc I (T x) A, hI, mul_assoc]
    have E3 : I * T x * A = (I * A) * (a + (T x - a)) := by
      rw [add_sub_cancel, mul_assoc, mul_assoc, hA]
    have hcm : Commute (T x - a) (T (θ x) - a) :=
      ((hc x (θ x)).sub_right (hca _).symm).sub_left (hca _)
    have key := trace_twist ((I * A).restrict m2) ((T x - a).restrict (ms x)) ((T (θ x) - a).restrict (ms (θ x))) (ψ x) hN
      (LinearMap.restrict_commute hcm _ _)
      (by ext v; exact congrArg (fun F : Module.End ℂ W => F v) E1)
      (by ext v; exact congrArg (fun F : Module.End ℂ W => F v) E2)
    rw [← key]
    congr 1
    ext v
    have h3 := congrArg (fun F : Module.End ℂ W => F v) E3
    have h4 : a v = ψ x • (v : W) := by rw [ha]; rfl
    simp only [Module.End.mul_apply, LinearMap.add_apply, h4] at h3
    simp only [LinearMap.coe_restrict_apply, Module.End.mul_apply, LinearMap.add_apply, Module.algebraMap_end_apply,
      Submodule.coe_add, Submodule.coe_smul]
    exact h3
  · have hd : Disjoint (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T (ψ ∘ θ)) := (isInternal_simultaneousGenEigenspace T hc).submodule_iSupIndep.pairwiseDisjoint (Ne.symm hs)
    rw [trOn_zero_of_disj hd (mf ψ), trOn_zero_of_disj hd (fun v hv => show I (A v) ∈ _ from mI ψ (mA ψ hv)), mul_zero]

end UnitaryBaseChange.BlockTraceLinearAlgebra
end
end
section
open Module Module.End Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.BlockTraceLinearAlgebra
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {κ : Type} [Mul κ]

theorem trace_mul_restrict_simultaneousGenEigenspace (T : κ → Module.End ℂ W) (hc : ∀ i j, Commute (T i) (T j)) (ψ : κ → ℂ) (B : Module.End ℂ W)
    (hB : MapsTo B (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T ψ)) (hBc : ∀ i, Commute B (T i)) (x : κ) :
    LinearMap.trace ℂ _ ((B * T x).restrict (fun v hv => hB (mapsTo_simultaneousGenEigenspace T id (fun j => (hc x j).eq) (fun j => rfl) hv))) =
      ψ x * LinearMap.trace ℂ _ (B.restrict hB) := by
  have mT : MapsTo (T x) (SimultaneousGenEigenspace T ψ) (SimultaneousGenEigenspace T ψ) := mapsTo_simultaneousGenEigenspace T id (fun j => (hc x j).eq) (fun j => rfl)
  have hN : IsNilpotent ((T x - algebraMap ℂ _ (ψ x)).restrict (fun v hv => (SimultaneousGenEigenspace T ψ).sub_mem (mT hv) ((SimultaneousGenEigenspace T ψ).smul_mem _ hv))) :=
    isNilpotent_restrict_of_le (iInf_le _ x) (isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (T x) (ψ x))
  have e : (B * T x).restrict (fun v hv => hB (mT hv)) = B.restrict hB ∘ₗ (T x).restrict mT := by ext; rfl
  rw [e]
  refine LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (ψ x) (LinearMap.restrict_commute (hBc x) _ _) ?_
  convert hN using 1
  ext v; simp; rfl

theorem character_mul_of_simultaneousGenEigenspace_ne_bot (T : κ → Module.End ℂ W) (hc : ∀ i j, Commute (T i) (T j)) (hm : ∀ x y, T (x * y) = T x * T y)
    (ψ : κ → ℂ) (hne : SimultaneousGenEigenspace T ψ ≠ ⊥) (x y : κ) : ψ (x * y) = ψ x * ψ y := by
  have h1 := trace_mul_restrict_simultaneousGenEigenspace T hc ψ 1 (fun v hv => hv) (fun i => Commute.one_left _) (x * y)
  have h2 := trace_mul_restrict_simultaneousGenEigenspace T hc ψ (T y) (mapsTo_simultaneousGenEigenspace T id (fun j => (hc y j).eq) (fun j => rfl)) (fun i => hc y i) x
  have h3 := trace_mul_restrict_simultaneousGenEigenspace T hc ψ 1 (fun v hv => hv) (fun i => Commute.one_left _) y
  have hd : (Module.finrank ℂ (SimultaneousGenEigenspace T ψ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hne (Submodule.finrank_eq_zero.1 h)
  have e1 : LinearMap.trace ℂ _ ((1 : Module.End ℂ W).restrict (fun v hv => hv) : Module.End ℂ (SimultaneousGenEigenspace T ψ)) =
      Module.finrank ℂ (SimultaneousGenEigenspace T ψ) := by
    rw [← LinearMap.trace_one]; congr 1
  simp only [one_mul] at h1 h3
  rw [e1] at h1 h3
  have e2 : T (x * y) = T y * T x := by rw [hm, (hc x y).eq]
  simp only [e2] at h1
  rw [h2, h3] at h1
  exact mul_right_cancel₀ hd (by rw [← h1]; ring)

theorem dedekind_independence_magma (s : Finset (κ → ℂ)) (hm : ∀ ψ ∈ s, ∀ x y, ψ (x * y) = ψ x * ψ y) (c : (κ → ℂ) → ℂ)
    (h : ∀ x, ∑ ψ ∈ s, c ψ * ψ x = 0) : ∀ ψ ∈ s, ∀ y, c ψ * ψ y = 0 := by
  intro ψ₀ hψ₀ y
  let F : s → (WithOne κ →* ℂ) := fun ψ => WithOne.lift ⟨ψ.1, hm ψ.1 ψ.2⟩
  have hF : Function.Injective F := by
    intro a b hab
    apply Subtype.ext; funext z
    have := congrArg (fun f : WithOne κ →* ℂ => f (z : WithOne κ)) hab
    simpa [F] using this
  have li := (linearIndependent_monoidHom (WithOne κ) ℂ).comp F hF
  refine Fintype.linearIndependent_iff.1 li (fun ψ => c ψ.1 * ψ.1 y) ?_ ⟨ψ₀, hψ₀⟩
  funext z
  induction z using WithOne.cases_on
  · simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, map_one, smul_eq_mul, mul_one, Pi.zero_apply]
    exact (Finset.sum_coe_sort s (fun ψ => c ψ * ψ y)).trans (h y)
  · intro x
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply, F, WithOne.lift_coe,
      MulHom.coe_mk]
    rw [Finset.sum_coe_sort s (fun ψ => c ψ * ψ y * ψ x)]
    rw [← h (y * x)]
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    rw [hm ψ hψ, mul_assoc]

end UnitaryBaseChange.BlockTraceLinearAlgebra
end
end
section
open scoped Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace LocA
open AutomorphicComparison (Rp)
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1]
structure Spl (j1 : G1 →* H) (p : H →* G1) : Prop where
  c1 : Continuous j1
  cp : Continuous p
  pj : ∀ a, p (j1 a) = a
  comm : ∀ a b, p b = 1 → j1 a * b = b * j1 a
  lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis H
variable {j1 : G1 →* H} {p : H →* G1}
theorem Spl.ker_closed (hs : Spl j1 p) : IsClosed (p.ker : Set H) := by
  have : (p.ker : Set H) = (fun h => j1 (p h)) ⁻¹' {1} := Set.ext fun h => by
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun e => by rw [e, map_one], fun e => by rw [← hs.pj (p h), e, map_one]⟩
  rw [this]; exact isClosed_singleton.preimage (hs.c1.comp hs.cp)
theorem Spl.lg1 (hs : Spl j1 p) : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G1 := fun U hU => by
  have h1 : p ⁻¹' U ∈ 𝓝 (1 : H) := hs.cp.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hU)
  obtain ⟨J, jo, jc, js⟩ := hs.lg _ h1
  refine ⟨J.comap j1, jo.preimage hs.c1, ?_, fun x hx => by simpa [hs.pj] using js hx⟩
  refine (jc.image hs.cp).of_isClosed_subset (jc.isClosed.preimage hs.c1) fun x hx => ⟨j1 x, hx, hs.pj x⟩
theorem Spl.lg2 (hs : Spl j1 p) : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis p.ker := fun U hU => by
  obtain ⟨U', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨J, a, b, c⟩ := hs.lg U' h1
  exact ⟨J.subgroupOf _, a.preimage continuous_subtype_val,
    hs.ker_closed.isClosedEmbedding_subtypeVal.isCompact_preimage b, fun k hk => h2 (c hk)⟩
def q (j1 : G1 →* H) (p : H →* G1) (hs : Spl j1 p) (h : H) : p.ker := ⟨(j1 (p h))⁻¹ * h, by simp [hs.pj]⟩
theorem Spl.fl2 (hs : Spl j1 p) : LocalHarmonicAnalysis.IsLocalProductBoth j1 p.ker.subtype where
  c1 := hs.c1
  c2 := continuous_subtype_val
  comm a b := hs.comm a b.1 b.2
  surj h := ⟨p h, q j1 p hs h, by simp [q]⟩
  lg1 := hs.lg1
  lg2 := hs.lg2
  nb J1 J2 h1 h2 := by
    have pc : Continuous (q j1 p hs) := (((hs.c1.comp hs.cp).inv).mul continuous_id).subtype_mk _
    have q1 : q j1 p hs 1 = 1 := Subtype.ext (by simp [q])
    refine Filter.mem_of_superset (((h1.preimage hs.cp).inter (h2.preimage pc)).mem_nhds ⟨by simp, ?_⟩)
      fun h hh => ⟨_, hh.1, _, hh.2, by simp [q]⟩
    simp [q1]
def invariantSubrepresentation₂ (M : Rp H) (N : Submodule ℂ M.Y) (h : ∀ g, ∀ y ∈ N, M.π g y ∈ N) : Representation ℂ H N where
  toFun g := (M.π g).restrict (h g)
  map_one' := by ext y; simp
  map_mul' a b := by ext y; simp [Module.End.mul_apply]
def OccursAlong (j1 : G1 →* H) (M : Rp H) (N : Submodule ℂ M.Y) (ρ : Rp G1) : Prop := SymplecticTransfer.Smooth ρ.π ∧ SymplecticTransfer.Irred ρ.π ∧
  ∃ j : ρ.Y →ₗ[ℂ] M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧ ∀ a y, j (ρ.π a y) = M.π (j1 a) (j y)
variable (M : Rp H) (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N)
include hN in
theorem sub_adm (hM : IsSmoothAdmissibleUnitarisable M) : SymplecticTransfer.Admis (invariantSubrepresentation₂ M N hN.2.1) := by
  refine ⟨fun ξ => ?_, fun J hJ => ?_⟩
  · have : {h | invariantSubrepresentation₂ M N hN.2.1 h ξ = ξ} = {h | M.π h ξ.1 = ξ.1} := Set.ext fun h => by
      simp only [Set.mem_ofPred_eq, Subtype.ext_iff]; rfl
    rw [this]; exact hM.1 ξ.1
  · obtain ⟨W, wf, wh⟩ := hM.2.1.2 J hJ
    refine ⟨W.comap N.subtype, ?_, fun ξ hξ => wh ξ.1 fun j hj => congrArg Subtype.val (hξ j hj)⟩
    exact Module.Finite.of_injective ((N.subtype.restrict (p := W.comap N.subtype) (q := W) fun x hx => hx))
      fun x y e => Subtype.ext (Subtype.ext (by have := congrArg Subtype.val e; simpa using this))
include hN in
theorem sub_irr : SymplecticTransfer.Irred (invariantSubrepresentation₂ M N hN.2.1) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 hN.1, fun W hW => ?_⟩
  rcases hN.2.2 (W.map N.subtype) (Submodule.map_subtype_le N W) (fun g y hy => by
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨_, hW g z hz, rfl⟩) with e | e
  · refine .inl (eq_bot_iff.2 fun z hz => ?_)
    have : z.1 ∈ W.map N.subtype := ⟨z, hz, rfl⟩
    rw [e, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 (Subtype.ext this)
  · refine .inr (eq_top_iff.2 fun z _ => ?_)
    have : z.1 ∈ W.map N.subtype := by rw [e]; exact z.2
    obtain ⟨z', hz', e'⟩ := this
    exact (Subtype.ext e' : z' = z) ▸ hz'
include hN in
theorem occ (hs : Spl j1 p) (hM : IsSmoothAdmissibleUnitarisable M) : (∃ ρ : Rp G1, OccursAlong j1 M N ρ ∧ SymplecticTransfer.Admis ρ.π) ∧
    ∀ ρ ρ' : Rp G1, OccursAlong j1 M N ρ → OccursAlong j1 M N ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  let τ := invariantSubrepresentation₂ M N hN.2.1
  let ipN : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ := (ip.comp N.subtype).compl₂ N.subtype
  have pd : LocalHarmonicAnalysis.PD ipN := ⟨fun x hx => i1 x.1 (by simpa using hx), fun x y => i2 x.1 y.1⟩
  have inv : ∀ g x y, ipN (τ g x) (τ g y) = ipN x y := fun g x y => i3 g x.1 y.1
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := LocalHarmonicAnalysis.smoothFlathProperty_holds _ _ _ _ hs.fl2 N τ ipN (sub_adm M N hN hM) (sub_irr M N hN) pd inv
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  have hom : ∀ ρ : Rp G1, OccursAlong j1 M N ρ → LocalHarmonicAnalysis.AreIsomorphicRepresentations ρ.π υ := fun ρ ⟨_, ir, j, j0, jN, jh⟩ => by
    refine pk.iso ρ.Y ρ.π ir fun e => j0 ?_
    have hT : (LinearMap.codRestrict N j jN) ∈ LocalHarmonicAnalysis.AlgebraicIntertwiners ρ.π τ j1 := fun g u => Subtype.ext (jh g u)
    rw [e, Submodule.mem_bot] at hT
    ext y; simpa using congrArg Subtype.val (LinearMap.congr_fun hT y)
  refine ⟨?_, fun ρ ρ' h h' => ?_⟩
  · obtain ⟨T, hT, T0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u2
    refine ⟨⟨U, υ⟩, ⟨pk.admU.1, u1, N.subtype ∘ₗ T, fun e => T0 ?_, fun y => (T y).2, fun a y => ?_⟩, pk.admU⟩
    · exact LinearMap.ext fun y => Subtype.ext (by simpa using LinearMap.congr_fun e y)
    · show (T (υ a y)).1 = _; rw [hT a y]; rfl
  · obtain ⟨e, he⟩ := hom ρ h
    obtain ⟨e', he'⟩ := hom ρ' h'
    refine ⟨e.trans e'.symm, fun g y => ?_⟩
    simp only [LinearEquiv.trans_apply]
    rw [he, LinearEquiv.symm_apply_eq, he', LinearEquiv.apply_symm_apply]
end LocA
end UnitaryBaseChange
end
end
section
open scoped Topology
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace LocB
open AutomorphicComparison (Rp)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
theorem continuous_star_finiteAdelicUnits : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Sf.cont_star).comp Units.continuous_val
  · have : (fun x : FiniteAdelicUnits₃ E 𝔅 => ((star x)⁻¹ : FiniteAdelicUnits₃ E 𝔅).val) = fun x => star (x⁻¹).val := funext fun x => by
      rw [← star_inv]; rfl
    rw [this]; exact (Sf.cont_star).comp Units.continuous_coe_inv
theorem conjPlace_conjPlace_eq_self (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem uni_inv {g : FiniteAdelicUnits₃ E 𝔅} (h : star g * g = 1) : star g⁻¹ = g := by
  rw [star_inv, eq_inv_of_mul_eq_one_left h, inv_inv]
include Z in
theorem localProj_conjPlace_eq_of_unitary {w : Pl E} {g h : FiniteAdelicUnits₃ E 𝔅} (hg : star g * g = 1) (hh : star h * h = 1) (e : prW w g = prW w h) :
    prW (cP w) g = prW (cP w) h := by
  have := Z.star_loc w g⁻¹ h⁻¹ (by rw [map_inv, map_inv, e])
  rwa [uni_inv hg, uni_inv hh] at this
theorem star_inc (w : Pl E) (a) (u : Pl E) (hu : u ≠ cP w) : prW u (star (Z.inc w a)) = 1 := by
  have h1 : cP u ≠ w := fun e => hu (by rw [← e, conjPlace_conjPlace_eq_self])
  have := Z.star_loc (cP u) (Z.inc w a) 1 (by rw [Z.inc_ne w a _ h1, map_one])
  rwa [conjPlace_conjPlace_eq_self, star_one, map_one] at this
theorem localSplitting_finiteAdelicUnits (w : Pl E) : LocA.Spl (Z.inc w) (prW (𝔅 := 𝔅) w) where
  c1 := Z.inc_cont w
  cp := Z.cont w
  pj := Z.inc_self w
  comm a b hb := Z.ext _ _ fun u => by
    by_cases e : u = w
    · subst e; simp [hb, Z.inc_self]
    · simp [Z.inc_ne _ _ _ e]
  lg := Sf.locallyProfinite_finAdelicUnits
theorem localInclusion_localProj {w : Pl E} {x : FiniteAdelicUnits₃ E 𝔅} (hx : ∀ u, u ≠ w → prW u x = 1) : Z.inc w (prW w x) = x :=
  Z.ext _ _ fun u => by
    by_cases e : u = w
    · subst e; rw [Z.inc_self]
    · rw [Z.inc_ne _ _ _ e, hx u e]
theorem localComponent_units_iff_occurs (M : Rp (FiniteAdelicUnits₃ E 𝔅)) (N : Submodule ℂ M.Y) (w : Pl E) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) :
    IsUnitsLocalComponent M N w ρ ↔ LocA.OccursAlong (Z.inc w) M N ρ := by
  refine ⟨fun ⟨s, i, j, j0, jN, jh⟩ => ⟨s, i, j, j0, jN, fun a y => ?_⟩,
    fun ⟨s, i, j, j0, jN, jh⟩ => ⟨s, i, j, j0, jN, fun x hx y => ?_⟩⟩
  · have := jh (Z.inc w a) (fun u hu => Z.inc_ne w a u hu) y
    rwa [Z.inc_self] at this
  · rw [jh, localInclusion_localProj Z hx]
variable {Z} in
theorem comm_inc_star {w : Pl E} (hw : cP w ≠ w) (a b : (LocalisedAlgebra 𝔅 w)ˣ) : Commute (Z.inc w a) (star (Z.inc w b)) :=
  Z.ext _ _ fun u => by
    by_cases e : u = w
    · subst e; rw [map_mul, map_mul, star_inc Z u b u (Ne.symm hw), mul_one, one_mul]
    · rw [map_mul, map_mul, Z.inc_ne _ _ _ e, mul_one, one_mul]
theorem localInclusion_mul_star_inv_mem_unitary {w : Pl E} (hw : cP w ≠ w) (a : (LocalisedAlgebra 𝔅 w)ˣ) :
    Z.inc w a * (star (Z.inc w a))⁻¹ ∈ UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) := by
  show star (Z.inc w a * (star (Z.inc w a))⁻¹) * (Z.inc w a * (star (Z.inc w a))⁻¹) = 1
  have c : star (Z.inc w a) * Z.inc w a = Z.inc w a * star (Z.inc w a) := (comm_inc_star hw a a).eq.symm
  calc _ = (Z.inc w a)⁻¹ * (star (Z.inc w a) * Z.inc w a) * (star (Z.inc w a))⁻¹ := by
        rw [star_mul, star_inv, star_star]; group
    _ = 1 := by rw [c]; group
def jG (w : Pl E) (hw : cP w ≠ w) : (LocalisedAlgebra 𝔅 w)ˣ →* FiniteAdelicUnitaryGroup₃ E 𝔅 where
  toFun a := ⟨Z.inc w a * (star (Z.inc w a))⁻¹, localInclusion_mul_star_inv_mem_unitary Z hw a⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    have c := (comm_inc_star (Z := Z) hw b a).inv_right
    show Z.inc w (a * b) * (star (Z.inc w (a * b)))⁻¹ = Z.inc w a * (star (Z.inc w a))⁻¹ * (Z.inc w b * (star (Z.inc w b))⁻¹)
    simp only [map_mul, star_mul, mul_inv_rev, mul_assoc]
    rw [← mul_assoc (Z.inc w b), c.eq, mul_assoc])
theorem splitEmbedding_val {w : Pl E} (hw : cP w ≠ w) (a) : (jG Z w hw a).1 = Z.inc w a * (star (Z.inc w a))⁻¹ := rfl
theorem localProj_splitEmbedding {w : Pl E} (hw : cP w ≠ w) (a) : prW w (jG Z w hw a).1 = a := by
  rw [splitEmbedding_val, map_mul, map_inv, Z.inc_self, star_inc Z w a w (Ne.symm hw), inv_one, mul_one]
theorem localProj_splitEmbedding_of_ne {w : Pl E} (hw : cP w ≠ w) (a) (u : Pl E) (h1 : u ≠ w) (h2 : u ≠ cP w) : prW u (jG Z w hw a).1 = 1 := by
  rw [splitEmbedding_val, map_mul, map_inv, Z.inc_ne _ _ _ h1, star_inc Z w a u h2, inv_one, mul_one]
def pG (w : Pl E) : FiniteAdelicUnitaryGroup₃ E 𝔅 →* (LocalisedAlgebra 𝔅 w)ˣ := (prW w).comp (UnitarySubgroupOfUnits _).subtype
include Z in
theorem localProj_conjPlace_eq_one {w : Pl E} (b : FiniteAdelicUnitaryGroup₃ E 𝔅) (hb : prW w b.1 = 1) : prW (cP w) b.1 = 1 := by
  have := localProj_conjPlace_eq_of_unitary Z (g := b.1) (h := 1) b.2 (by simp) (by rw [hb, map_one])
  rwa [map_one] at this
theorem localSplitting_unitary_split {w : Pl E} (hw : cP w ≠ w) : LocA.Spl (jG Z w hw) (pG (𝔅 := 𝔅) w) where
  c1 := ((Z.inc_cont w).mul ((continuous_star_finiteAdelicUnits.comp (Z.inc_cont w)).inv)).subtype_mk _
  cp := (Z.cont w).comp continuous_subtype_val
  pj := localProj_splitEmbedding Z hw
  comm a b hb := Subtype.ext (Z.ext _ _ fun u => by
    have h1 : prW w b.1 = 1 := hb
    have h2 := localProj_conjPlace_eq_one Z b h1
    show prW u ((jG Z w hw a).1 * b.1) = prW u (b.1 * (jG Z w hw a).1)
    rw [map_mul, map_mul]
    by_cases e1 : u = w
    · subst e1; rw [h1, mul_one, one_mul]
    by_cases e2 : u = cP w
    · subst e2; rw [h2, mul_one, one_mul]
    · rw [localProj_splitEmbedding_of_ne Z hw a u e1 e2, mul_one, one_mul])
  lg := Sf.locallyProfinite_finAdelicUnitary
theorem jG_prW_eq_self_of_trivial_away {w : Pl E} (hw : cP w ≠ w) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) (hg : ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1) :
    jG Z w hw (prW w g.1) = g := Subtype.ext (Z.ext _ _ fun u => by
  by_cases e1 : u = w
  · subst e1; rw [localProj_splitEmbedding]
  by_cases e2 : u = cP w
  · subst e2; exact localProj_conjPlace_eq_of_unitary Z (jG Z w hw _).2 g.2 (localProj_splitEmbedding Z hw _)
  · rw [localProj_splitEmbedding_of_ne Z hw _ u e1 e2, hg u e1 e2])
theorem localComponent_unitary_iff_occurs (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) {w : Pl E} (hw : cP w ≠ w) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) :
    IsSplitLocalComponent₂ M N w ρ ↔ LocA.OccursAlong (jG Z w hw) M N ρ := by
  refine ⟨fun ⟨s, i, j, j0, jN, jh⟩ => ⟨s, i, j, j0, jN, fun a y => ?_⟩,
    fun ⟨s, i, j, j0, jN, jh⟩ => ⟨s, i, j, j0, jN, fun g hg y => ?_⟩⟩
  · have := jh (jG Z w hw a) (fun u h1 h2 => localProj_splitEmbedding_of_ne Z hw a u h1 h2) y
    rwa [localProj_splitEmbedding] at this
  · have := jh (prW w g.1) y
    rwa [jG_prW_eq_self_of_trivial_away Z hw g hg] at this
end LocB
end UnitaryBaseChange
end
end
section
open scoped Topology
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary chosenPlaceAbove₂ ixE evO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace LocC
open AutomorphicComparison (Rp)
open InertHeckeOperators AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
instance isModuleTopology_localisedAlgebra₂ (w : Pl E) : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
instance caB (w : Pl E) : ContinuousAdd (LocalisedAlgebra 𝔅 w) := IsModuleTopology.toContinuousAdd (Fv E w) _
theorem psi_cont (w : Pl E) (hw : w ∉ Z.SB) : Continuous (Z.ψ w hw) :=
  IsModuleTopology.continuous_of_linearMap (Z.ψ w hw).toLinearMap
theorem psi_symm_cont (w : Pl E) (hw : w ∉ Z.SB) : Continuous (Z.ψ w hw).symm := by
  have : IsModuleTopology (Fv E w) (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w)) :=
    inferInstanceAs (IsModuleTopology _ (Fin _ → Fin _ → Fv E w))
  exact IsModuleTopology.continuous_of_linearMap (Z.ψ w hw).symm.toLinearMap
theorem ev'_cont {v : V E} (w : Ov v) : Continuous (ev' (n := n) w) := by
  have key : ∀ f : LocalInvolutionMatrixUnits n v → LocalInvolutionMatrixUnits n v, Continuous (fun z => (f z).val) →
      Continuous fun z => ((ev' w (f z) : GL _ _) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w.1)) := by
    intro f hf
    simp only [ev'_val]
    exact continuous_pi fun a => continuous_pi fun b => (continuous_apply (A := fun w : Ov v => Fv E w.1) w).comp
      ((continuous_apply _).comp ((continuous_apply _).comp hf))
  refine Units.continuous_iff.2 ⟨key id Units.continuous_val, ?_⟩
  have := key (fun z => z⁻¹) Units.continuous_coe_inv
  simpa only [map_inv] using this
theorem continuous_localProjection₂ {v : V E} (hv : ∀ w ∈ v.1, w ∉ Z.SB) : Continuous (Z.pr v hv) := by
  have key : ∀ f : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅, Continuous f →
      Continuous fun x => ((Z.pr v hv (f x)).val.m : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) := by
    intro f hf
    refine continuous_pi fun a => continuous_pi fun b => continuous_pi fun u => ?_
    have e : ∀ x, (Z.ψ u.1 (hv u.1 u.2) (prW u.1 (f x)).val) (ixE n a) (ixE n b) =
        evO u ((Z.pr v hv (f x)).val.m a b) := fun x => by
      rw [← Z.pr_eq v hv u (f x)]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.map_apply]
    refine Continuous.congr ?_ e
    exact (continuous_apply _).comp ((continuous_apply _).comp
      ((psi_cont Z _ _).comp (Units.continuous_val.comp ((Z.cont u.1).comp hf))))
  refine Units.continuous_iff.2 ⟨key id continuous_id, ?_⟩
  have := key (fun x => x⁻¹) continuous_inv
  simp only [map_inv] at this
  exact this
variable {v : V E} (hv : ¬ Split v)
theorem iH_cont : Continuous (iH Z hv) :=
  (Z.inc_cont _).comp ((Continuous.units_map _ (psi_symm_cont Z _ _)).comp (ev'_cont _))
theorem continuous_inertInclusion : Continuous (iG Z hv) := ((iH_cont Z hv).comp continuous_subtype_val).subtype_mk _
theorem continuous_inertProjection : Continuous (pG Z hv) := ((continuous_localProjection₂ Z _).comp continuous_subtype_val).subtype_mk _
theorem localSplitting_unitary_inert : LocA.Spl (iG Z hv) (pG Z hv) where
  c1 := continuous_inertInclusion Z hv
  cp := continuous_inertProjection Z hv
  pj s := inG_injective (prI_iH_eq_self Z hv _)
  comm s c hc := Subtype.ext (ext_at Z hv (by
      have h : Z.prI hv c.1 = 1 := congrArg inG hc
      simp only [Subgroup.coe_mul, map_mul, h, coe_iG_eq_iH_inG, prI_iH_eq_self, mul_one, one_mul])
    fun u hu => by
      simp only [Subgroup.coe_mul, map_mul, coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ hu, mul_one, one_mul])
  lg := Sf.locallyProfinite_finAdelicUnitary
theorem iG_eq_of_prI_eq_inG (g : FiniteAdelicUnitaryGroup₃ E 𝔅) (hg : ∀ u ∉ v.1, prW u g.1 = 1) (s : LocalOddUnitary n v) (hs : Z.prI hv g.1 = inG s) : iG Z hv s = g :=
  Subtype.ext (ext_at Z hv (by rw [coe_iG_eq_iH_inG, prI_iH_eq_self, hs]) fun u hu => by rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ hu, hg u hu])
theorem localComponent_inert_iff_occurs (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (N : Submodule ℂ M.Y) (σ : Rp (LocalOddUnitary n v)) :
    IsInertLocalComponent Z M N hv σ ↔ LocA.OccursAlong (iG Z hv) M N σ := by
  refine ⟨fun ⟨s, i, j, j0, jN, jh⟩ => ⟨s, i, j, j0, jN, fun a y => ?_⟩,
    fun ⟨s, i, j, j0, jN, jh⟩ => ⟨s, i, j, j0, jN, fun g a hg ha y => ?_⟩⟩
  · exact jh (iG Z hv a) a (fun u hu => by rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ hu]) (by rw [coe_iG_eq_iH_inG, prI_iH_eq_self]) y
  · rw [jh, iG_eq_of_prI_eq_inG Z hv g hg a ha]
end LocC
end UnitaryBaseChange
end
end
section
open scoped NumberField Classical
open NumberField
open UnitaryLift (V Split LocalOddUnitary uEig)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.InertSatakeSeparation
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
abbrev PS (v : V E) (z : Fin n → ℂˣ) : Submodule ℂ (LocalOddUnitary n v → ℂ) := Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z)
abbrev Gen (σ : Rp (LocalOddUnitary n v)) (z : Fin n → ℂˣ) : Submodule ℂ σ.Y :=
  gen σ (UnitaryLevelPullback (IwH n v)) (ΛI n v) nG (chT (uEig z))
def KGa : Prop := ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Irred σ.π → SymplecticTransfer.Admis σ.π →
  AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → ∃ z, AutomorphicComparison.IsSubquotientRep (PS v z) σ
def KGb : Prop := ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Irred σ.π → SymplecticTransfer.Admis σ.π →
  AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → ∀ z, AutomorphicComparison.IsSubquotientRep (PS v z) σ → Module.finrank ℂ (fx σ (UnitaryLift.OddUnitaryIntegralPoints n v)) = 1
def SatakeWeylConjugateInNegativeChamber : Prop := ∀ (n : ℕ) (z : Fin n → ℂˣ), ∃ z' : Fin n → ℂˣ, Neg z' ∧ AutomorphicRepresentationsGL.ms (uEig z') = AutomorphicRepresentationsGL.ms (uEig z)
def KGc : Prop := ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Irred σ.π → SymplecticTransfer.Admis σ.π →
  AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → ∀ z, Neg z → AutomorphicComparison.IsSubquotientRep (PS v z) σ → Module.finrank ℂ (Gen σ z) = mz z
def KGd : Prop := ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Irred σ.π → SymplecticTransfer.Admis σ.π →
  ∀ z, Neg z → Gen σ z ≠ ⊥ → AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) ∧ AutomorphicComparison.IsSubquotientRep (PS v z) σ
def KGw : Prop := ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Irred σ.π → SymplecticTransfer.Admis σ.π →
  AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v) → ∀ z z', AutomorphicComparison.IsSubquotientRep (PS v z) σ →
    (AutomorphicComparison.IsSubquotientRep (PS v z') σ ↔ AutomorphicRepresentationsGL.ms (uEig z') = AutomorphicRepresentationsGL.ms (uEig z))
theorem unitarySphericalHecke_of_negativeChamber (ha : KGa) (hb : KGb) (hneg : SatakeWeylConjugateInNegativeChamber) (hc : KGc) (hd : KGd) (hw : KGw) : UnitaryBaseChange.UnitarySphericalHeckeStatement := by
  intro E _ _ n v hU hs hn σ h1 h2 h3
  refine ⟨fun hK => ?_, hd E n v hU hs hn σ h1 h2 h3⟩
  obtain ⟨z0, h0⟩ := ha E n v hU hs hn σ h1 h2 h3 hK
  obtain ⟨z, hz, hm⟩ := hneg n z0
  have hz0 : AutomorphicComparison.IsSubquotientRep (PS v z) σ := (hw E n v hU hs hn σ h1 h2 h3 hK z0 z h0).2 hm
  exact ⟨hb E n v hU hs hn σ h1 h2 h3 hK z hz0, z, hz, hz0, hc E n v hU hs hn σ h1 h2 h3 hK z hz hz0,
    fun z' h' => (hw E n v hU hs hn σ h1 h2 h3 hK z z' hz0).1 h'⟩
end UnitaryBaseChange.InertSatakeSeparation
end
end
section
open scoped NumberField Classical
open NumberField
open UnitaryLift (V Split LocalOddUnitary uEig chosenPlaceAbove₂)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open UnitaryBaseChange.InertSatakeSeparation
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def RR (n : ℕ) (v : V E) : Rp (LocalOddUnitary n v) where
  Y := LocalOddUnitary n v → ℂ
  π := ⟨⟨fun h => LinearMap.funLeft ℂ ℂ fun g => g * h, by ext f g; simp⟩, fun a b => by ext f g; simp [mul_assoc]⟩
abbrev UnitaryIwahoriSubgroup₂ (n : ℕ) (v : V E) : Subgroup (LocalOddUnitary n v) := UnitaryLevelPullback (IwH n v)
def IsUnramifiedEigenfunctional (σ : Rp (LocalOddUnitary n v)) (z : Fin n → ℂˣ) (L : σ.Y →ₗ[ℂ] ℂ) : Prop := ∀ u ∈ UnitaryLift.OddUnitaryBorelRadical n (UnitaryLift.SemilocalCompletion v), ∀ (μ : UnitaryLift.LocalCocharacter n v),
  ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, (UnitaryLift.mat k).IsDiag → ∀ y,
    L (σ.π (UnitaryLift.mG (UnitaryLift.tA μ) * k * u) y) = (∏ i, (z i : ℂ) ^ μ (chosenPlaceAbove₂ v) i) * (UnitaryLift.δG μ : ℂ) * L y
abbrev UnitaryWeylGroup (n : ℕ) := {σ : Equiv.Perm (Fin (2 * n + 1)) // ∀ i, σ i.rev = (σ i).rev}
def UnramifiedSeriesIwahoriFixed (v : V E) (z : Fin n → ℂˣ) : Submodule ℂ (LocalOddUnitary n v → ℂ) := Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z) ⊓ fx (RR n v) (UnitaryIwahoriSubgroup₂ n v)
end
def IwahoriOperatorEigenvalues : Prop := ForallInertPlace fun _ _ _ n v =>
  (∀ g : LocalOddUnitary n v, g ∈ UnitaryIwahoriSubgroup₂ n v ↔ g ∈ UnitaryLift.OddUnitaryIntegralPoints n v ∧ ∀ a b, UnitaryLift.ixE n b < UnitaryLift.ixE n a → ‖UnitaryLift.mat g a b‖ < 1) ∧
  ∀ t ∈ ΛI n v, (UnitaryTraceComparison.dc (UnitaryIwahoriSubgroup₂ n v) (nG t)).Finite ∧ ∀ σ : Rp (LocalOddUnitary n v), ∀ y ∈ fx σ (UnitaryIwahoriSubgroup₂ n v),
    hk σ (UnitaryIwahoriSubgroup₂ n v) (nG t) y ∈ fx σ (UnitaryIwahoriSubgroup₂ n v) ∧
    ∀ z L, IsUnramifiedEigenfunctional σ z L → L (hk σ (UnitaryIwahoriSubgroup₂ n v) (nG t) y) = chT (uEig z) t * L y
def IwahoriSemigroupProperties : Prop := ForallInertPlace fun _ _ _ n v =>
  (∀ t ∈ ΛI n v, ∀ t' ∈ ΛI n v, t * t' ∈ ΛI n v ∧ t * t' = t' * t ∧ ∀ α, (∀ i, α i ≠ 0) → chT α (t * t') = chT α t * chT α t') ∧
  ∃ t₀ ∈ ΛI n v, ∀ i : Fin (2 * n + 1), ∃ t ∈ ΛI n v, ∃ c : ℂ, c ≠ 0 ∧ ∀ α, (∀ i, α i ≠ 0) →
    chT α t = c * α i * chT α t₀
def FrobeniusEigenfunctional : Prop := ForallInertPlace fun _ _ _ n v => ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → SymplecticTransfer.Admis σ.π → ∀ z, Gen σ z ≠ ⊥ →
  ∃ L, IsUnramifiedEigenfunctional σ z L ∧ ∃ y ∈ fx σ (UnitaryIwahoriSubgroup₂ n v), L y ≠ 0
def C1 : Prop := ForallInertPlace fun _ _ _ n v => ∀ z : Fin n → ℂˣ, FiniteDimensional ℂ (UnramifiedSeriesIwahoriFixed v z) ∧
  ∀ t ∈ ΛI n v, ∀ U : Module.End ℂ (UnramifiedSeriesIwahoriFixed v z), (∀ f, (U f).1 = hk (RR n v) (UnitaryIwahoriSubgroup₂ n v) (nG t) f.1) →
    LinearMap.trace ℂ _ U = ∑ w : UnitaryWeylGroup n, chT (uEig z ∘ w.1) t
def C2 : Prop := ForallInertPlace fun _ _ _ n v => ∀ z : Fin n → ℂˣ, Neg z → ∀ A ≤ PS v z, SymplecticTransfer.IsRightInvariantSpace A → ∀ f ∈ A, f ∈ UnramifiedSeriesIwahoriFixed v z → f 1 ≠ 0 →
  ∃ e ∈ A, e 1 ≠ 0 ∧ ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, SymplecticTransfer.rt k e = e
def SatakeConjugacyReduction : Prop := InertHeckeMultiplicativity → IwahoriOperatorEigenvalues → IwahoriSemigroupProperties → FrobeniusEigenfunctional → C1 → C2 → SatakeWeylConjugateInNegativeChamber → KGc ∧ KGd ∧ KGw
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open UnitaryLift (uEig symplecticEigenvalues ixE)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.NegativeChamberSatake
theorem multiset_comp_perm {m : ℕ} (β : Fin m → ℂ) (e : Equiv.Perm (Fin m)) : AutomorphicRepresentationsGL.ms (β ∘ e) = AutomorphicRepresentationsGL.ms β := by
  unfold AutomorphicRepresentationsGL.ms
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
def conditionalSumSwap {n : ℕ} (b : Fin n → Bool) (x : Fin n ⊕ Fin n) : Fin n ⊕ Fin n :=
  match x with
  | .inl j => if b j then .inl j else .inr j
  | .inr j => if b j then .inr j else .inl j
theorem flip_involutive₂ {n : ℕ} (b : Fin n → Bool) : Function.Involutive (conditionalSumSwap b) := by
  rintro (j | j) <;> by_cases h : b j <;> simp [conditionalSumSwap, h]
def wz {n : ℕ} (z : Fin n → ℂˣ) (b : Fin n → Bool) : Fin n → ℂˣ := fun j => if b j then z j else (z j)⁻¹
theorem symplecticEigenvalues_wz_comp {n : ℕ} (z : Fin n → ℂˣ) (b : Fin n → Bool) (s : Equiv.Perm (Fin n)) :
    symplecticEigenvalues (wz z b ∘ s) = symplecticEigenvalues z ∘ conditionalSumSwap b ∘ Sum.map s s := by
  funext x; rcases x with j | j <;> by_cases h : b (s j) <;> simp [symplecticEigenvalues, wz, conditionalSumSwap, h]
theorem ms_uEig_wz_comp {n : ℕ} (z : Fin n → ℂˣ) (b : Fin n → Bool) (s : Equiv.Perm (Fin n)) :
    AutomorphicRepresentationsGL.ms (uEig (wz z b ∘ s)) = AutomorphicRepresentationsGL.ms (uEig z) := by
  let ρ : Equiv.Perm (Fin n ⊕ Fin n) := (Equiv.sumCongr s s).trans (flip_involutive₂ b).toPerm
  have : uEig (wz z b ∘ s) = uEig z ∘ ((ixE n).symm.trans ((Equiv.sumCongr ρ (Equiv.refl _)).trans (ixE n))) := by
    funext a
    simp only [uEig, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases (ixE n).symm a with x | u
    · simp [symplecticEigenvalues_wz_comp, ρ, Equiv.sumCongr_apply]
    · simp
  rw [this, multiset_comp_perm]
theorem norm_uEig {n : ℕ} (z : Fin n → ℂˣ) (a : Fin (2 * n + 1)) : ‖uEig z a‖ =
    if h : (a : ℕ) < n then ‖((z ⟨a, h⟩ : ℂˣ) : ℂ)‖ else if h' : (a : ℕ) = n then 1
    else ‖((z ⟨2 * n - a, by omega⟩ : ℂˣ) : ℂ)‖⁻¹ := by
  unfold uEig ixE
  simp only [Function.comp_apply, Equiv.coe_fn_symm_mk]
  split_ifs <;> simp [symplecticEigenvalues]
theorem anti {n : ℕ} (R : Fin n → ℝ) (hR : Antitone R) (h1 : ∀ j, 1 ≤ R j) :
    Antitone fun a : Fin (2 * n + 1) => if h : (a : ℕ) < n then R ⟨a, h⟩ else if h' : (a : ℕ) = n then 1
      else (R ⟨2 * n - a, by omega⟩)⁻¹ := by
  intro a a' hle
  have hle' : (a : ℕ) ≤ a' := hle
  have p : ∀ j, 0 < R j := fun j => lt_of_lt_of_le one_pos (h1 j)
  have i1 : ∀ j, (R j)⁻¹ ≤ 1 := fun j => inv_le_one_of_one_le₀ (h1 j)
  simp only
  split_ifs <;> first | omega | exact le_rfl | exact h1 _ | exact i1 _ | exact (i1 _).trans (h1 _) | exact hR (Fin.mk_le_mk.2 (by omega)) | exact inv_anti₀ (p _) (hR (Fin.mk_le_mk.2 (by omega)))
theorem exists_satake_conjugate_negativeChamber : UnitaryBaseChange.InertSatakeSeparation.SatakeWeylConjugateInNegativeChamber := by
  intro n z
  let b : Fin n → Bool := fun j => decide (1 ≤ ‖((z j : ℂˣ) : ℂ)‖)
  let f : Fin n → ℝ := fun j => -‖((wz z b j : ℂˣ) : ℂ)‖
  refine ⟨wz z b ∘ Tuple.sort f, ?_, ms_uEig_wz_comp z b _⟩
  have hm := Tuple.monotone_sort f
  have h1 : ∀ j, 1 ≤ ‖((wz z b j : ℂˣ) : ℂ)‖ := by
    intro j
    by_cases h : 1 ≤ ‖((z j : ℂˣ) : ℂ)‖
    · simp [wz, b, h]
    · have h0 : 0 < ‖((z j : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (z j).ne_zero
      simp only [wz, b, h, decide_false, Bool.false_eq_true, if_false, Units.val_inv_eq_inv_val, norm_inv]
      exact one_le_inv₀ h0 |>.2 (le_of_lt (not_le.1 h))
  have := anti (fun j => ‖(((wz z b ∘ Tuple.sort f) j : ℂˣ) : ℂ)‖)
    (fun j j' h => by have := hm h; simp only [Function.comp_apply, f] at this ⊢; linarith)
    (fun j => h1 _)
  unfold Neg
  convert this using 2 with a
  rw [norm_uEig]
end UnitaryBaseChange.NegativeChamberSatake
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CommonEigenvectorCharacter₂
open Module SymplecticTransfer Matrix
theorem common_eig {M ι : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Nontrivial M]
    (f : ι → End ℂ M) (hc : ∀ i j, Commute (f i) (f j)) : ∃ x : M, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i x = c • x := by
  classical
  let P : ℕ → Prop := fun d => ∃ W : Submodule ℂ M, W ≠ ⊥ ∧ (∀ i, ∀ x ∈ W, f i x ∈ W) ∧ finrank ℂ W = d
  have hP : ∃ d, P d := ⟨_, ⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top, rfl⟩
  obtain ⟨W, hW0, hWi, hWd⟩ := Nat.find_spec hP
  have key : ∀ i, ∃ c : ℂ, ∀ x ∈ W, f i x = c • x := by
    intro i
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
    obtain ⟨c, hc'⟩ := End.exists_eigenvalue ((f i).restrict (hWi i))
    obtain ⟨⟨y, hyW⟩, hy⟩ := hc'.exists_hasEigenvector
    let W' : Submodule ℂ M := W ⊓ LinearMap.ker (f i - c • 1)
    have hy' : y ∈ W' := ⟨hyW, by
      have := congrArg Subtype.val hy.apply_eq_smul
      show (f i - c • 1) y = 0
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      exact this⟩
    have hy0 : y ≠ 0 := fun h => hy.2 (Subtype.ext h)
    have hW'0 : W' ≠ ⊥ := fun h => hy0 ((Submodule.mem_bot ℂ).1 (h ▸ hy'))
    have hW'i : ∀ j, ∀ x ∈ W', f j x ∈ W' := fun j x hx => ⟨hWi j x hx.1, by
      have h2 : (f i - c • 1) x = 0 := hx.2
      show (f i - c • 1) (f j x) = 0
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, ← Module.End.mul_apply,
        (hc i j).eq, Module.End.mul_apply, ← map_smul, ← map_sub]
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h2
      rw [h2, map_zero]⟩
    have hle : W' ≤ W := inf_le_left
    have hd : Nat.find hP ≤ finrank ℂ W' := Nat.find_min' hP ⟨W', hW'0, hW'i, rfl⟩
    have heq : W' = W := Submodule.eq_of_le_of_finrank_le hle (hWd ▸ hd)
    refine ⟨c, fun x hx => ?_⟩
    have : x ∈ W' := heq ▸ hx
    have h2 : (f i - c • 1) x = 0 := this.2
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h2
    exact h2
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  exact ⟨x, hx0, fun i => let ⟨c, h⟩ := key i; ⟨c, h x hx⟩⟩
def IsInDominantCone {n : ℕ} (μ : Fin n → ℤ) : Prop := Antitone μ ∧ 0 ≤ lastZ μ
def ρ (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - i
def Kb {n : ℕ} (μ : Fin n → ℤ) : ℕ := 2 * ∑ i, (μ i).natAbs
theorem lastCoord_add {n : ℕ} (μ ν : Fin n → ℤ) : lastZ (μ + ν) = lastZ μ + lastZ ν := by
  simp [lastZ, dotProduct_add]
theorem lastCoord_nsmul {n : ℕ} (k : ℕ) (μ : Fin n → ℤ) : lastZ (k • μ) = k * lastZ μ := by
  unfold lastZ dotProduct; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul]; ring
theorem neg_sum_natAbs_le_lastCoord {n : ℕ} (μ : Fin n → ℤ) : -(∑ i, ((μ i).natAbs : ℤ)) ≤ lastZ μ := by
  simp only [lastZ, dotProduct, eA]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · simp only [one_mul]; have := Int.le_natAbs (a := -μ i); rw [Int.natAbs_neg] at this; omega
  · simp only [zero_mul, neg_nonpos]; positivity
theorem lastCoord_rho_nonneg {n : ℕ} : 0 ≤ lastZ (ρ n) := by
  simp only [lastZ, dotProduct, eA, ρ]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs <;> simp <;> omega
theorem isInDominantCone_rho {n : ℕ} : IsInDominantCone (ρ n) := ⟨fun i j h => by simp only [ρ]; have : (i : ℕ) ≤ j := h; omega, lastCoord_rho_nonneg⟩
theorem isInDominantCone_add {n : ℕ} {μ ν : Fin n → ℤ} (h : IsInDominantCone μ) (h' : IsInDominantCone ν) : IsInDominantCone (μ + ν) :=
  ⟨h.1.add h'.1, by rw [lastCoord_add]; linarith [h.2, h'.2]⟩
theorem Cn_nsmul {n : ℕ} (k : ℕ) {μ : Fin n → ℤ} (h : IsInDominantCone μ) : IsInDominantCone (k • μ) :=
  ⟨fun i j hij => by simp only [Pi.smul_apply, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.1 hij) (by positivity),
   by rw [lastCoord_nsmul]; exact mul_nonneg (by positivity) h.2⟩
theorem Cn_add_Kb_smul_rho {n : ℕ} (μ : Fin n → ℤ) : IsInDominantCone (μ + Kb μ • ρ n) := by
  have hs : ∀ i, ((μ i).natAbs : ℤ) ≤ ∑ j, ((μ j).natAbs : ℤ) := fun i =>
    Finset.single_le_sum (f := fun j => ((μ j).natAbs : ℤ)) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hK : ((Kb μ : ℕ) : ℤ) = 2 * ∑ j, ((μ j).natAbs : ℤ) := by simp [Kb]
  refine ⟨fun i j hij => ?_, ?_⟩
  · show μ j + (Kb μ • ρ n) j ≤ μ i + (Kb μ • ρ n) i
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]; simp only [ρ]
    have hij' : (i : ℕ) ≤ j := hij
    have a1 := hs i; have a2 := hs j
    have b1 := Int.le_natAbs (a := μ j); have b2 := Int.le_natAbs (a := -μ i); rw [Int.natAbs_neg] at b2
    rcases Nat.eq_or_lt_of_le hij' with e | e
    · rw [show i = j from Fin.ext e]
    · have : (1 : ℤ) ≤ (j : ℤ) - i := by omega
      nlinarith
  · rw [lastCoord_add, lastCoord_nsmul]
    have := neg_sum_natAbs_le_lastCoord μ
    have h1 : (1 : ℤ) ≤ lastZ (ρ n) ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact .inr h
      · left; simp only [lastZ, dotProduct, eA, ρ]
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun b _ hb => by
          rw [if_neg (fun e => hb (Fin.ext (by simp; omega))), zero_mul]) (by simp)]
        simp; omega
    rcases h1 with h1 | h1
    · nlinarith [show (0 : ℤ) ≤ ∑ j, ((μ j).natAbs : ℤ) from by positivity]
    · subst h1; simp [lastZ]
section ext
variable {n : ℕ} (χ : (Fin n → ℤ) → ℂ)
def ext (μ : Fin n → ℤ) : ℂ := χ (μ + Kb μ • ρ n) / χ (ρ n) ^ Kb μ
variable {χ} (hm : ∀ μ ν, IsInDominantCone μ → IsInDominantCone ν → χ (μ + ν) = χ μ * χ ν) (h0 : ∀ μ, IsInDominantCone μ → χ μ ≠ 0)
omit hm h0 in
theorem isInDominantCone_zero : IsInDominantCone (0 : Fin n → ℤ) := ⟨fun _ _ _ => le_rfl, by simp [lastZ]⟩
include hm h0
theorem χ_zero : χ 0 = 1 := by
  have e := hm 0 0 isInDominantCone_zero isInDominantCone_zero
  rw [add_zero] at e
  exact mul_left_cancel₀ (h0 0 isInDominantCone_zero) (by rw [mul_one]; exact e.symm)
theorem χ_pow (k : ℕ) : χ (k • ρ n) = χ (ρ n) ^ k := by
  induction k with
  | zero => simp [χ_zero hm h0]
  | succ k ih => rw [succ_nsmul, hm _ _ (Cn_nsmul k isInDominantCone_rho) isInDominantCone_rho, ih, pow_succ]
theorem indep_le (μ : Fin n → ℤ) (k d : ℕ) (h : IsInDominantCone (μ + k • ρ n)) :
    χ (μ + (k + d) • ρ n) = χ (μ + k • ρ n) * χ (ρ n) ^ d := by
  rw [add_nsmul, ← add_assoc, hm _ _ h (Cn_nsmul d isInDominantCone_rho), χ_pow hm h0]
theorem indep (μ : Fin n → ℤ) (k k' : ℕ) (h : IsInDominantCone (μ + k • ρ n)) (h' : IsInDominantCone (μ + k' • ρ n)) :
    χ (μ + k • ρ n) * χ (ρ n) ^ k' = χ (μ + k' • ρ n) * χ (ρ n) ^ k := by
  rcases le_total k k' with l | l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [indep_le hm h0 μ k d h, pow_add]; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [indep_le hm h0 μ k' d h', pow_add]; ring
theorem ext_eq {μ : Fin n → ℤ} (hμ : IsInDominantCone μ) : ext χ μ = χ μ := by
  have e := indep hm h0 μ 0 (Kb μ) (by simpa using hμ) (Cn_add_Kb_smul_rho μ)
  simp only [zero_smul, add_zero, pow_zero, mul_one] at e
  have := pow_ne_zero (Kb μ) (h0 _ isInDominantCone_rho)
  rw [ext, div_eq_iff this, e]
theorem ext_ne (μ : Fin n → ℤ) : ext χ μ ≠ 0 :=
  div_ne_zero (h0 _ (Cn_add_Kb_smul_rho μ)) (pow_ne_zero _ (h0 _ isInDominantCone_rho))
theorem ext_mul (μ ν : Fin n → ℤ) : ext χ (μ + ν) = ext χ μ * ext χ ν := by
  have ha := Cn_add_Kb_smul_rho μ; have hb := Cn_add_Kb_smul_rho ν
  have hab := hm _ _ ha hb
  have e1 : μ + Kb μ • ρ n + (ν + Kb ν • ρ n) = μ + ν + (Kb μ + Kb ν) • ρ n := by rw [add_nsmul]; abel
  rw [e1] at hab
  have e := indep hm h0 (μ + ν) (Kb (μ + ν)) (Kb μ + Kb ν) (Cn_add_Kb_smul_rho _) (e1 ▸ isInDominantCone_add ha hb)
  have p := h0 _ isInDominantCone_rho
  simp only [ext]
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ p) (mul_ne_zero (pow_ne_zero _ p) (pow_ne_zero _ p)),
    ← pow_add, e, hab]
end ext
theorem prod_form {n : ℕ} (c : (Fin n → ℤ) → ℂ) (hm : ∀ μ ν, c (μ + ν) = c μ * c ν) (h0 : ∀ μ, c μ ≠ 0)
    (μ : Fin n → ℤ) : c μ = ∏ i, c (Pi.single i 1) ^ μ i := by
  have c0 : c 0 = 1 := by
    have := hm 0 0; rw [add_zero] at this
    exact mul_left_cancel₀ (h0 0) (by rw [mul_one]; exact this.symm)
  let ψ : Multiplicative (Fin n → ℤ) →* ℂˣ :=
    { toFun := fun x => Units.mk0 (c x.toAdd) (h0 _), map_one' := Units.ext (by simpa using c0),
      map_mul' := fun a b => Units.ext (by simp [hm]) }
  have hψ : ∀ x, (ψ x : ℂ) = c x.toAdd := fun _ => rfl
  have e : Multiplicative.ofAdd μ = ∏ i, Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ^ μ i := by
    simp only [← ofAdd_zsmul, ← ofAdd_sum]
    congr 1
    conv_lhs => rw [← Finset.univ_sum_single μ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have := congrArg (fun x => (ψ x : ℂ)) e
  simp only [map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val, hψ] at this
  simpa using this
end UnitaryBaseChange.CommonEigenvectorCharacter₂
end
end
section
open Module Module.End Set
open UnitaryLift (uEig ixE)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriExponentSpaces
open UnitaryBaseChange.BlockTraceLinearAlgebra
section la
variable {W W' κ : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup W'] [Module ℂ W']
  [FiniteDimensional ℂ W']
theorem indep_eq {ι L : Type} [CompleteLattice L] [IsModularLattice L] {a b : ι → L} (hb : iSupIndep b)
    (hab : ∀ i, a i ≤ b i) (ht : ⨆ i, a i = ⊤) (i : ι) : a i = b i := by
  refine le_antisymm (hab i) ?_
  have h1 : (⨆ j, a j) = a i ⊔ ⨆ (j) (_ : j ≠ i), a j := by
    refine le_antisymm (iSup_le fun j => ?_) (sup_le (le_iSup a i) (iSup₂_le fun j _ => le_iSup a j))
    by_cases h : j = i
    · subst h; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)
  have h2 : b i ⊓ ⨆ (j) (_ : j ≠ i), a j = ⊥ :=
    disjoint_iff.1 ((hb i).mono_right (iSup₂_mono fun j _ => hab j))
  calc b i = (a i ⊔ ⨆ (j) (_ : j ≠ i), a j) ⊓ b i := by rw [← h1, ht, top_inf_eq]
    _ = a i ⊔ (⨆ (j) (_ : j ≠ i), a j) ⊓ b i := sup_inf_assoc_of_le _ (hab i)
    _ = a i := by rw [inf_comm, h2, sup_bot_eq]
    _ ≤ a i := le_rfl
theorem pow_int (A : End ℂ W) (B : End ℂ W') (q : W →ₗ[ℂ] W') (c : ℂ) (hq : ∀ y, q (A y) = B (q y)) (m : ℕ) (y : W) :
    q (((A - c • 1) ^ m) y) = ((B - c • 1) ^ m) (q y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    congr 1
    simp [hq]
theorem map_genEigenspace_of_surjective (T : κ → End ℂ W) (T' : κ → End ℂ W') (hc : ∀ i j, Commute (T i) (T j)) (hc' : ∀ i j, Commute (T' i) (T' j))
    (q : W →ₗ[ℂ] W') (hq : ∀ k y, q (T k y) = T' k (q y)) (hs : Function.Surjective q) (ψ : κ → ℂ) :
    (SimultaneousGenEigenspace T ψ).map q = SimultaneousGenEigenspace T' ψ := by
  have hle : ∀ ψ, (SimultaneousGenEigenspace T ψ).map q ≤ SimultaneousGenEigenspace T' ψ := by
    rintro ψ _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, SimultaneousGenEigenspace, mem_iInf_maxGenEigenspace_iff] at hy
    rw [SimultaneousGenEigenspace, mem_iInf_maxGenEigenspace_iff]
    intro k
    obtain ⟨m, hm⟩ := hy k
    exact ⟨m, by rw [← pow_int _ _ q _ (hq k), hm, map_zero]⟩
  refine indep_eq (isInternal_simultaneousGenEigenspace T' hc').submodule_iSupIndep hle ?_ ψ
  rw [← Submodule.map_iSup, (isInternal_simultaneousGenEigenspace T hc).submodule_iSup_eq_top, Submodule.map_top, LinearMap.range_eq_top]
  exact hs
end la
section orb
variable {N : ℕ}
theorem ex_w (i j : Fin N) (hi : i.rev ≠ i) (hj : j.rev ≠ j) : ∃ ρ : Equiv.Perm (Fin N), (∀ a, ρ a.rev = (ρ a).rev) ∧ ρ i = j ∧
    ∀ a, a ≠ i → a ≠ i.rev → a ≠ j → a ≠ j.rev → ρ a = a := by
  have rr : ∀ a b : Fin N, Equiv.swap a.rev b.rev = Fin.revPerm * Equiv.swap a b * Fin.revPerm⁻¹ := fun a b => by
    exact Equiv.swap_apply_apply Fin.revPerm a b
  have cm : ∀ (ρ : Equiv.Perm (Fin N)), Fin.revPerm * ρ * Fin.revPerm⁻¹ = ρ → ∀ a, ρ a.rev = (ρ a).rev := fun ρ h a => by
    have h2 : Fin.revPerm * ρ = ρ * Fin.revPerm := by
      conv_rhs => rw [← h]
      simp [mul_assoc]
    have := congrArg (fun f : Equiv.Perm (Fin N) => f a) h2
    simpa using this.symm
  by_cases h1 : j = i
  · subst h1; exact ⟨1, by simp, rfl, fun _ _ _ _ _ => rfl⟩
  by_cases h2 : j = i.rev
  · subst h2
    refine ⟨Equiv.swap i i.rev, cm _ ?_, by simp, fun a a1 a2 _ _ => Equiv.swap_apply_of_ne_of_ne a1 a2⟩
    rw [← rr, Fin.rev_rev, Equiv.swap_comm]
  have h3 : i ≠ j.rev := fun h => h2 (by rw [h, Fin.rev_rev])
  have d1 : Equiv.Perm.Disjoint (Equiv.swap i j) (Equiv.swap i.rev j.rev) := by
    intro a
    by_cases a1 : a = i
    · right; rw [a1]; exact Equiv.swap_apply_of_ne_of_ne hi.symm h3
    by_cases a2 : a = j
    · right; rw [a2]; exact Equiv.swap_apply_of_ne_of_ne h2 hj.symm
    left; exact Equiv.swap_apply_of_ne_of_ne a1 a2
  refine ⟨Equiv.swap i j * Equiv.swap i.rev j.rev, cm _ ?_, ?_, fun a a1 a2 a3 a4 => ?_⟩
  · have e : Fin.revPerm * (Equiv.swap i j * Equiv.swap i.rev j.rev) * Fin.revPerm⁻¹ =
        (Fin.revPerm * Equiv.swap i j * Fin.revPerm⁻¹) * (Fin.revPerm * Equiv.swap i.rev j.rev * Fin.revPerm⁻¹) := by group
    rw [e, ← rr, ← rr, Fin.rev_rev, Fin.rev_rev]
    exact d1.commute.eq.symm
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi.symm h3]
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a2 a4, Equiv.swap_apply_of_ne_of_ne a1 a3]
theorem card_filter_eq_multiset_count (f : Fin N → ℂ) (c : ℂ) : (Finset.univ.filter fun j => c = f j).card = (AutomorphicRepresentationsGL.ms f).count c := by
  unfold AutomorphicRepresentationsGL.ms
  rw [Multiset.count_map]; rfl
theorem orb_all (α β : Fin N → ℂ) (hα : ∀ i, α i.rev = (α i)⁻¹) (hβ : ∀ i, β i.rev = (β i)⁻¹) (h : AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms β)
    (m : Fin N) (hm : ∀ i, i.rev = i → i = m) (hmr : m.rev = m) (hm' : α m = β m) :
    ∃ w : Equiv.Perm (Fin N), (∀ a, w a.rev = (w a).rev) ∧ ∀ i, α (w i) = β i := by
  suffices H : ∀ k, ∀ S : Finset (Fin N), Sᶜ.card ≤ k → (∀ a ∈ S, a.rev ∈ S) → m ∈ S → ∀ w : Equiv.Perm (Fin N),
      (∀ a, w a.rev = (w a).rev) → (∀ i ∈ S, α (w i) = β i) →
      ∃ w : Equiv.Perm (Fin N), (∀ a, w a.rev = (w a).rev) ∧ ∀ i, α (w i) = β i by
    exact H _ {m} le_rfl (by simp [hmr]) (by simp) 1 (by simp) (by simpa using hm')
  intro k
  induction k with
  | zero =>
    intro S hc hst hmS w hw hag
    have : Sᶜ = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    exact ⟨w, hw, fun i => hag i (by simpa using (Finset.compl_eq_empty_iff S).1 this ▸ Finset.mem_univ i)⟩
  | succ k ih =>
    intro S hc hst hmS w hw hag
    by_cases hS : ∀ i, i ∈ S
    · exact ⟨w, hw, fun i => hag i (hS i)⟩
    push Not at hS
    obtain ⟨i, hi⟩ := hS
    obtain ⟨j, hjS, hj⟩ : ∃ j, j ∉ S ∧ α (w j) = β i := by
      by_contra hno
      push Not at hno
      have hA : (Finset.univ.filter fun j => β i = (α ∘ w) j).card = (Finset.univ.filter fun j => β i = β j).card := by
        rw [card_filter_eq_multiset_count, card_filter_eq_multiset_count, NegativeChamberSatake.multiset_comp_perm α w, h]
      have hsub : (Finset.univ.filter fun j => β i = (α ∘ w) j) ⊆ (Finset.univ.filter fun j => β i = β j).erase i := by
        intro a ha
        have ha' : β i = α (w a) := (Finset.mem_filter.1 ha).2
        have haS : a ∈ S := by
          by_contra h'
          exact hno a h' ha'.symm
        refine Finset.mem_erase.2 ⟨fun e => hi (e ▸ haS), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        rw [ha', hag a haS]
      have h1 := Finset.card_le_card hsub
      have h2 : i ∈ Finset.univ.filter fun j => β i = β j := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem h2] at h1
      have h3 := Finset.card_pos.2 ⟨i, h2⟩
      omega
    have him : i ≠ m := fun e => hi (e ▸ hmS)
    have hjm : j ≠ m := fun e => hjS (e ▸ hmS)
    have hir : i.rev ∉ S := fun h' => hi (by simpa using hst _ h')
    have hjr : j.rev ∉ S := fun h' => hjS (by simpa using hst _ h')
    obtain ⟨ρ, r1, r2, r3⟩ := ex_w i j (fun e => him (hm _ e)) (fun e => hjm (hm _ e))
    refine ih (insert i (insert i.rev S)) ?_ ?_ ?_ (w * ρ) ?_ ?_
    · have : (insert i (insert i.rev S))ᶜ ⊆ Sᶜ.erase i := by
        intro a ha
        simp only [Finset.mem_compl, Finset.mem_insert, not_or] at ha
        exact Finset.mem_erase.2 ⟨ha.1, Finset.mem_compl.2 ha.2.2⟩
      have h1 := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hi)] at h1
      omega
    · intro a ha
      simp only [Finset.mem_insert] at ha ⊢
      rcases ha with rfl | rfl | ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Fin.rev_rev _)
      · exact Or.inr (Or.inr (hst a ha))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmS)
    · intro a; simp only [Equiv.Perm.mul_apply, r1, hw]
    · intro a ha
      simp only [Finset.mem_insert] at ha
      simp only [Equiv.Perm.mul_apply]
      rcases ha with rfl | rfl | ha
      · rw [r2, hj]
      · rw [r1, r2, hw, hα, hj, hβ]
      · rw [r3 a (fun e => hi (e ▸ ha)) (fun e => hir (e ▸ ha)) (fun e => hjS (e ▸ ha)) (fun e => hjr (e ▸ ha))]
        exact hag a ha
theorem unitaryEigenvalues_indexEquiv {n : ℕ} (z : Fin n → ℂˣ) (x) : uEig z (ixE n x) = Sum.elim (UnitaryLift.symplecticEigenvalues z) (fun _ => 1) x := by
  simp [uEig]
theorem uEig_rev {n : ℕ} (z : Fin n → ℂˣ) (a : Fin (2 * n + 1)) : uEig z a.rev = (uEig z a)⁻¹ := by
  obtain ⟨x, rfl⟩ := (ixE n).surjective a
  rcases x with (i | i) | u
  · have : (ixE n (.inl (.inl i))).rev = ixE n (.inl (.inr i)) := by
      apply Fin.ext; simp [ixE, Fin.val_rev]
    rw [this, unitaryEigenvalues_indexEquiv, unitaryEigenvalues_indexEquiv]; simp [UnitaryLift.symplecticEigenvalues]
  · have : (ixE n (.inl (.inr i))).rev = ixE n (.inl (.inl i)) := by
      apply Fin.ext; simp [ixE, Fin.val_rev]; omega
    rw [this, unitaryEigenvalues_indexEquiv, unitaryEigenvalues_indexEquiv]; simp [UnitaryLift.symplecticEigenvalues]
  · have : (ixE n (.inr u)).rev = ixE n (.inr u) := by
      apply Fin.ext; simp [ixE, Fin.val_rev]; omega
    rw [this, unitaryEigenvalues_indexEquiv]; simp
theorem uEig_ne {n : ℕ} (z : Fin n → ℂˣ) (a : Fin (2 * n + 1)) : uEig z a ≠ 0 := by
  obtain ⟨x, rfl⟩ := (ixE n).surjective a
  rw [unitaryEigenvalues_indexEquiv]
  rcases x with (i | i) | u <;> simp [UnitaryLift.symplecticEigenvalues]
theorem orbit {n : ℕ} (z z' : Fin n → ℂˣ) (h : AutomorphicRepresentationsGL.ms (uEig z) = AutomorphicRepresentationsGL.ms (uEig z')) : ∃ w : SphericalIntertwinerFunctionals.UnitaryWeylGroup n, uEig z ∘ w.1 = uEig z' := by
  have mid : ∀ z : Fin n → ℂˣ, uEig z (ixE n (.inr ())) = 1 := fun z => by rw [unitaryEigenvalues_indexEquiv]; rfl
  obtain ⟨w, h1, h2⟩ := orb_all (uEig z) (uEig z') (uEig_rev z) (uEig_rev z') h (ixE n (.inr ()))
    (fun i hi => by
      apply Fin.ext
      have := congrArg Fin.val hi
      simp only [Fin.val_rev] at this
      simp [ixE]; omega)
    (by apply Fin.ext; simp [ixE, Fin.val_rev]; omega) (by rw [mid, mid])
  exact ⟨⟨w, h1⟩, funext h2⟩
end orb
end UnitaryBaseChange.IwahoriExponentSpaces
end
end
section
open Module Module.End Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.BlockTraceLinearAlgebra
variable {V : Type} [AddCommGroup V] [Module ℂ V] (X : Submodule ℂ V) {κ : Type} [Mul κ] (Tf : κ → V → V)

structure Fam : Prop where
  mem : ∀ k, ∀ y ∈ X, Tf k y ∈ X
  add : ∀ k, ∀ y ∈ X, ∀ z ∈ X, Tf k (y + z) = Tf k y + Tf k z
  smul : ∀ k (c : ℂ), ∀ y ∈ X, Tf k (c • y) = c • Tf k y
  mul : ∀ k l, ∀ y ∈ X, Tf k (Tf l y) = Tf (k * l) y
  comm : ∀ k l : κ, k * l = l * k

variable {X Tf}
def FamilyEndomorphism (h : Fam X Tf) (k : κ) : Module.End ℂ X where
  toFun y := ⟨Tf k y, h.mem k y y.2⟩
  map_add' y z := Subtype.ext (h.add k y y.2 z z.2)
  map_smul' c y := Subtype.ext (h.smul k c y y.2)

theorem coe_TX_apply (h : Fam X Tf) (k : κ) (y : X) : (FamilyEndomorphism h k y : V) = Tf k y := rfl

variable (X Tf) in
def genEigenvectorSpan (ψ : κ → ℂ) : Submodule ℂ V :=
  Submodule.span ℂ {y | y ∈ X ∧ ∀ k, ∃ m : ℕ, (fun y => Tf k y - ψ k • y)^[m] y = 0}

theorem iter (h : Fam X Tf) (k : κ) (c : ℂ) (m : ℕ) (y : X) :
    (fun y => Tf k y - c • y)^[m] (y : V) = ((((FamilyEndomorphism h k - c • 1) ^ m) y : X) : V) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
    rfl

theorem genEigenvectorSpan_eq_map (h : Fam X Tf) (ψ : κ → ℂ) : genEigenvectorSpan X Tf ψ = (SimultaneousGenEigenspace (FamilyEndomorphism h) ψ).map X.subtype := by
  have e : {y | y ∈ X ∧ ∀ k, ∃ m : ℕ, (fun y => Tf k y - ψ k • y)^[m] y = 0} =
      ((SimultaneousGenEigenspace (FamilyEndomorphism h) ψ).map X.subtype : Set V) := by
    ext y
    show _ ↔ y ∈ (SimultaneousGenEigenspace (FamilyEndomorphism h) ψ).map X.subtype
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨hy, hk⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [SimultaneousGenEigenspace, mem_iInf_maxGenEigenspace_iff]
      intro k
      obtain ⟨m, hm⟩ := hk k
      refine ⟨m, Subtype.ext ?_⟩
      exact (iter h k (ψ k) m ⟨y, hy⟩).symm.trans hm
    · rintro ⟨z, hz, rfl⟩
      rw [SimultaneousGenEigenspace, mem_iInf_maxGenEigenspace_iff] at hz
      refine ⟨z.2, fun k => ?_⟩
      obtain ⟨m, hm⟩ := hz k
      refine ⟨m, ?_⟩
      have := iter h k (ψ k) m z
      simp only [Submodule.coe_subtype]
      rw [this]
      have := congrArg Subtype.val hm
      simpa using this
  rw [genEigenvectorSpan, e, Submodule.span_eq]

theorem trOn_map (A : Module.End ℂ V) (hA : ∀ y ∈ X, A y ∈ X) (Y : Submodule ℂ X) :
    trOn (Y.map X.subtype) A = trOn Y (A.restrict hA) := by
  have iff : (∀ y ∈ Y.map X.subtype, A y ∈ Y.map X.subtype) ↔ (∀ y ∈ Y, A.restrict hA y ∈ Y) := by
    constructor
    · intro h1 y hy
      obtain ⟨z, hz, e⟩ := h1 y ⟨y, hy, rfl⟩
      have : z = A.restrict hA y := Subtype.ext e
      rwa [← this]
    · rintro h1 _ ⟨z, hz, rfl⟩
      exact ⟨_, h1 z hz, rfl⟩
  unfold trOn
  by_cases h1 : ∀ y ∈ Y, A.restrict hA y ∈ Y
  · rw [dif_pos (iff.2 h1), dif_pos h1]
    let e := Submodule.equivMapOfInjective X.subtype X.injective_subtype Y
    rw [← LinearMap.trace_conj' ((A.restrict hA).restrict h1) e]
    congr 1
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    simp [e, LinearEquiv.conj_apply, LinearMap.coe_restrict_apply]
  · rw [dif_neg (mt iff.1 h1), dif_neg h1]

end UnitaryBaseChange.BlockTraceLinearAlgebra
end
end
section
open Module Module.End Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.BlockTraceLinearAlgebra
variable {V : Type} [AddCommGroup V] [Module ℂ V] {X : Submodule ℂ V} {κ : Type} [Mul κ] {Tf : κ → V → V}

theorem side [FiniteDimensional ℂ X] (h : Fam X Tf) (θ : κ → κ) (hθ : ∀ k, θ (θ k) = k) (I A : Module.End ℂ V)
    (hIX : ∀ y ∈ X, I y ∈ X) (hIT : ∀ k, ∀ y ∈ X, I (Tf k y) = Tf (θ k) (I y)) (hAX : ∀ y, A y ∈ X)
    (hAT : ∀ k, ∀ y ∈ X, A (Tf k y) = Tf k (A y)) :
    ∃ s : Finset (κ → ℂ), (∀ ψ ∈ s, ∀ k l, ψ (k * l) = ψ k * ψ l) ∧ (∀ ψ ∉ s, genEigenvectorSpan X Tf ψ = ⊥) ∧
      ∀ k (B : Module.End ℂ V), (∀ y, B y = Tf k (A y)) →
        SimpleTraceFormula.finiteRankTrace₃ (I * B) = ∑ ψ ∈ s, ψ k * trOn (genEigenvectorSpan X Tf ψ) (I * A) := by
  set T := FamilyEndomorphism h
  have hc : ∀ i j, Commute (T i) (T j) := fun i j => by
    ext y
    show Tf i (Tf j y) = Tf j (Tf i y)
    rw [h.mul _ _ _ y.2, h.mul _ _ _ y.2, h.comm]
  have hm : ∀ k l, T (k * l) = T k * T l := fun k l => by
    ext y
    show Tf (k * l) y = Tf k (Tf l y)
    rw [h.mul _ _ _ y.2]
  refine ⟨(finite_simultaneousGenEigenspace_ne_bot T hc).toFinset, fun ψ hψ => character_mul_of_simultaneousGenEigenspace_ne_bot T hc hm ψ (by simpa using hψ), fun ψ hψ => ?_, fun k B hB => ?_⟩
  · have : SimultaneousGenEigenspace T ψ = ⊥ := by simpa using hψ
    rw [genEigenvectorSpan_eq_map h, this, Submodule.map_bot]
  · have hAX' : ∀ y ∈ X, A y ∈ X := fun y _ => hAX y
    have hIA : ∀ y ∈ X, (I * A) y ∈ X := fun y _ => hIX _ (hAX y)
    have hIB : ∀ y, (I * B) y ∈ X := fun y => by
      show I (B y) ∈ X
      rw [hB]; exact hIX _ (h.mem _ _ (hAX y))
    rw [SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ (I * B) X hIB]
    have e : (I * B).restrict (fun y _ => hIB y) = I.restrict hIX * T k * A.restrict hAX' := by
      ext y
      show I (B y) = I (Tf k (A y))
      rw [hB]
    rw [e, trace_main T hc θ hθ (I.restrict hIX) (A.restrict hAX') ?_ ?_ k]
    · refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [genEigenvectorSpan_eq_map h, trOn_map (I * A) hIA]
      congr 2
    · intro i; ext y
      show I (Tf i y) = Tf (θ i) (I y)
      exact hIT i y y.2
    · intro i; ext y
      show A (Tf i y) = Tf i (A y)
      exact hAT i y y.2

end UnitaryBaseChange.BlockTraceLinearAlgebra
end
end
