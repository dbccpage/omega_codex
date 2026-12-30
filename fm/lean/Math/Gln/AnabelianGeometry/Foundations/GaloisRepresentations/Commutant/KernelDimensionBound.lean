import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.StableSubspaceDimension
noncomputable section
open Classical Matrix
set_option linter.style.haveILetI false
namespace PadicSections.G.RankBoundBaseChange

theorem bc {K L ι κ : Type} [Field K] [Field L] [Algebra K L] [Fintype ι] [Fintype κ]
    (x : ι → κ → K) (hx : LinearIndependent K x) : LinearIndependent L (fun i t => algebraMap K L (x i t)) := by
  let f : (ι → K) →ₗ[K] (κ → K) := Fintype.linearCombination K x
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    rw [Fintype.linearCombination_apply] at hm
    funext i
    exact Fintype.linearIndependent_iff.1 hx m hm i
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let Mx := LinearMap.toMatrix' G
  have hMx : ∀ i, Mx *ᵥ x i = Pi.single i 1 := by
    intro i
    have h1 : f (Pi.single i 1) = x i := by
      simp [f, Fintype.linearCombination_apply, Pi.single_apply]
    rw [LinearMap.toMatrix'_mulVec, ← h1, ← LinearMap.comp_apply, hG, LinearMap.id_apply]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h2 : (Mx.map (algebraMap K L)) *ᵥ (∑ j, c j • fun t => algebraMap K L (x j t)) = c := by
    rw [Matrix.mulVec_sum]
    funext i'
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : ∀ j, ((Mx.map (algebraMap K L)) *ᵥ fun t => algebraMap K L (x j t)) i' = algebraMap K L ((Pi.single j 1 : ι → K) i') := by
      intro j
      rw [← hMx j, RingHom.map_mulVec]
      rfl
    simp only [h3, Pi.single_apply]
    simp
  rw [hc, Matrix.mulVec_zero] at h2
  exact (congrFun h2 i).symm

set_option maxHeartbeats 1600000 in
theorem up_gen {K L : Type} [Field K] [Field L] [Algebra K L] {w : ℕ} (N : Matrix (Fin w) (Fin w) K) (p : Polynomial K)
    (hp : Irreducible p) (θ : L) (hθ : Polynomial.aeval θ p = 0) :
    Module.finrank K (LinearMap.ker (Polynomial.aeval (Matrix.toLin' N) p)) ≤
      p.natDegree * Module.finrank L (Module.End.eigenspace (Matrix.toLin' (N.map (algebraMap K L))) θ) := by
  set V := LinearMap.ker (Polynomial.aeval (Matrix.toLin' N) p) with hVdef
  have hst : ∀ v ∈ V, Matrix.toLin' N v ∈ V := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hc := (PadicSections.G.AdjoinRootFinrank.comm_aeval (Matrix.toLin' N) (Matrix.toLin' N) (Commute.refl _) p).eq
    show (Polynomial.aeval (Matrix.toLin' N) p * Matrix.toLin' N) v = 0
    rw [← hc, Module.End.mul_apply, hv, map_zero]
  let a : Module.End K V := (Matrix.toLin' N).restrict hst
  have ha : Polynomial.aeval a p = 0 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [PadicSections.G.StableSpanCommutant.restrict_aeval (Matrix.toLin' N) V hst p v]
    simpa using LinearMap.mem_ker.1 v.2
  haveI : Fact (Irreducible p) := ⟨hp⟩
  letI : Module (AdjoinRoot p) V := Module.compHom V (PadicSections.G.AdjoinRootFinrank.psi p a ha).toRingHom
  have hsm : ∀ (c : AdjoinRoot p) (v : V), c • v = PadicSections.G.AdjoinRootFinrank.psi p a ha c v := fun _ _ => rfl
  haveI : IsScalarTower K (AdjoinRoot p) V := ⟨fun c x v => by rw [hsm, hsm, map_smul]; rfl⟩
  haveI : Module.Finite (AdjoinRoot p) V := Module.Finite.of_restrictScalars_finite K _ V
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank (AdjoinRoot p) V = m := ⟨_, rfl⟩
  let u := Module.finBasisOfFinrankEq (AdjoinRoot p) V hm
  let bb := pb.basis.smulTower u
  have hdim : pb.dim = p.natDegree := AdjoinRoot.powerBasis_dim hp.ne_zero
  have hfr : Module.finrank K V = pb.dim * m := by
    rw [Module.finrank_eq_card_basis bb]; simp
  have hpowv : ∀ (j : ℕ) (v : V), ((a ^ j) v : Fin w → K) = (N ^ j) *ᵥ (v : Fin w → K) := by
    intro j
    induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, ← Matrix.mulVec_mulVec]
      rfl
  have hbb : ∀ (j : Fin pb.dim) (i : Fin m),
      ((bb (j, i) : V) : Fin w → K) = (N ^ (j : ℕ)) *ᵥ ((u i : V) : Fin w → K) := by
    intro j i
    simp only [bb, Module.Basis.smulTower_apply, PowerBasis.coe_basis]
    rw [hsm, map_pow, AdjoinRoot.powerBasis_gen, PadicSections.G.AdjoinRootFinrank.psi_root, hpowv]
  let x : Fin pb.dim × Fin m → (Fin w → K) := fun ji => ((bb ji : V) : Fin w → K)
  have hx : LinearIndependent K x := bb.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hy := bc (L := L) x hx
  have hdpos : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hp)
  set pL := p.map (algebraMap K L) with hpLdef
  set Q := pL /ₘ (Polynomial.X - Polynomial.C θ) with hQdef
  have hroot : pL.IsRoot θ := by
    rw [Polynomial.IsRoot, hpLdef, Polynomial.eval_map_algebraMap]; exact hθ
  have hXQ : (Polynomial.X - Polynomial.C θ) * Q = pL := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot
  have hpL : pL.natDegree = p.natDegree := Polynomial.natDegree_map _
  have hQdeg : Q.natDegree + 1 = pb.dim := by
    rw [hQdef, Polynomial.natDegree_divByMonic pL (Polynomial.monic_X_sub_C θ), Polynomial.natDegree_X_sub_C, hpL, hdim]
    omega
  have hpL0 : pL ≠ 0 := Polynomial.map_ne_zero hp.ne_zero
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hXQ; exact hpL0 hXQ.symm
  have hc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ0
  let NL := N.map (algebraMap K L)
  let ut : Fin m → (Fin w → L) := fun i t => algebraMap K L (((u i : V) : Fin w → K) t)
  let z : Fin m → (Fin w → L) := fun i => (Polynomial.aeval NL Q) *ᵥ ut i
  have hyz : ∀ (j : Fin pb.dim) i, (fun t => algebraMap K L (x (j, i) t)) = (NL ^ (j : ℕ)) *ᵥ ut i := by
    intro j i
    funext t
    simp only [x]
    rw [hbb, RingHom.map_mulVec, Matrix.map_pow]
    rfl
  have hzsum : ∀ i, z i = ∑ j : Fin pb.dim, Q.coeff j • (fun t => algebraMap K L (x (j, i) t)) := by
    intro i
    simp only [z, hyz]
    rw [Polynomial.aeval_eq_sum_range, hQdeg]
    have e := map_sum (Matrix.mulVec.addMonoidHomLeft (ut i)) (fun k => Q.coeff k • NL ^ k) (Finset.range pb.dim)
    refine e.trans ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (Q.coeff j • NL ^ (j : ℕ)) *ᵥ ut i = _
    rw [Matrix.smul_mulVec]
  have hzli : LinearIndependent L z := by
    rw [Fintype.linearIndependent_iff]
    intro α hα i
    have key : ∑ ji : Fin pb.dim × Fin m, (α ji.2 * Q.coeff ji.1) • (fun t => algebraMap K L (x ji t)) = 0 := by
      rw [← hα, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hzsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
    have h0 := Fintype.linearIndependent_iff.1 hy _ key (⟨Q.natDegree, by omega⟩, i)
    exact (mul_eq_zero.1 h0).resolve_right hc
  have hmat : ∀ v : Fin w → K, (Polynomial.aeval N p) *ᵥ v = Polynomial.aeval (Matrix.toLin' N) p v := by
    intro v
    have e := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin w) (Fin w) K ≃ₐ[K] _).toAlgHom N p
    have e2 := LinearMap.congr_fun e v
    rw [← Matrix.toLin'_apply]
    exact e2.symm
  have hNL : Polynomial.aeval NL p = (Polynomial.aeval N p).map (algebraMap K L) := by
    have e := Polynomial.aeval_algHom_apply (Algebra.ofId K L).mapMatrix N p
    exact e
  have h2 : ∀ i, Polynomial.aeval NL pL *ᵥ ut i = 0 := by
    intro i
    rw [hpLdef, Polynomial.aeval_map_algebraMap, hNL]
    funext t
    have e := RingHom.map_mulVec (algebraMap K L) (Polynomial.aeval N p) ((u i : V) : Fin w → K) t
    rw [hmat, LinearMap.mem_ker.1 (u i).2] at e
    simp only [Pi.zero_apply, map_zero] at e
    exact e.symm
  have h1 : NL * Polynomial.aeval NL Q = θ • Polynomial.aeval NL Q + Polynomial.aeval NL pL := by
    rw [← hXQ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    abel
  have hz : ∀ i, z i ∈ Module.End.eigenspace (Matrix.toLin' NL) θ := by
    intro i
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    show NL *ᵥ (Polynomial.aeval NL Q *ᵥ ut i) = θ • (Polynomial.aeval NL Q *ᵥ ut i)
    rw [Matrix.mulVec_mulVec, h1, Matrix.add_mulVec, h2 i, add_zero, Matrix.smul_mulVec]
  let zE : Fin m → Module.End.eigenspace (Matrix.toLin' NL) θ := fun i => ⟨z i, hz i⟩
  have hzE : LinearIndependent L zE := LinearIndependent.of_comp (Submodule.subtype _) hzli
  have hmle : m ≤ Module.finrank L (Module.End.eigenspace (Matrix.toLin' NL) θ) := by
    simpa using hzE.fintype_card_le_finrank
  rw [hfr, hdim]
  exact Nat.mul_le_mul_left _ hmle
end PadicSections.G.RankBoundBaseChange
