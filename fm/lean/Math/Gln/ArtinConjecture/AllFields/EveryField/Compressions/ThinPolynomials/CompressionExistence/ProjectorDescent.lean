import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOneElements
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.EigenlineSplitting
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ResolvingSummand
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.Tr
open CategoryTheory Polynomial TensorProduct
open ArtinAllFields.OperatorCalculus (tens RankAt)
open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand
open RankInduction₂ (Vec)
open Sh.AutomorphicLocus (Ext)
variable {A k K M N : Type} [CommRing A] [Field k] [Field K] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

def Cut {Y : ArtinAllFields.OperatorCalculus.Cx A} (j : ℤ) (f : End Y) : Prop := RankAt (.id A) f j 1 ∧ ∀ i, j < i → RankAt (.id A) f i 0

theorem exists_line [CharZero k] [FiniteDimensional k M] (f : Module.End k M) (h : ∀ Q : k[X], LinearMap.trace k M (f * aeval f Q) = Q.eval 1) :
    ∃ (Q : k[X]) (σ : M →ₗ[k] k) (τ : M), Q.eval 1 = 1 ∧ ∀ x, aeval f Q x = σ x • τ := by
  obtain ⟨q, e, nd⟩ := f.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 f.charpoly = n at e
  rw [C_0, sub_zero] at e nd
  have ch := f.aeval_self_charpoly
  rw [e] at ch
  have q1 := (h (X ^ n * q)).symm
  rw [ch] at q1
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, mul_zero, map_zero] at q1
  obtain ⟨a, b, ab⟩ := (irreducible_X.coprime_iff_not_dvd.2 nd).pow_left (m := n + 1)
  have a1 : a.eval 1 = 1 := by simpa [q1] using congrArg (Polynomial.eval 1) ab
  have tr : LinearMap.trace k M (aeval f (X * (a * X ^ n))) = 1 := by rw [map_mul, aeval_X, h]; simp [a1]
  have id : IsIdempotentElem (aeval f (X * (a * X ^ n))) := by
    rw [IsIdempotentElem, ← map_mul, show X * (a * X ^ n) * (X * (a * X ^ n)) = X * (a * X ^ n) - X * a * b * (X ^ n * q) by linear_combination X * (a * X ^ n) * ab,
      map_sub, map_mul _ _ (X ^ n * q), ch, mul_zero, sub_zero]
  refine ⟨X * (a * X ^ n), ?_⟩
  generalize aeval f (X * (a * X ^ n)) = g at tr id
  rw [(LinearMap.IsIdempotentElem.isProj_range g id).trace, Nat.cast_eq_one] at tr
  have i := LinearEquiv.ofFinrankEq (R := k) (LinearMap.range g) k (by rw [tr, Module.finrank_self])
  refine ⟨i ∘ₗ g.rangeRestrict, i.symm 1, by simp [a1], fun x => ?_⟩
  rw [← Submodule.coe_smul, ← map_smul]; simp

section
variable [Algebra k K] (r : K →ₗ[k] k)

def con : K ⊗[k] M →ₗ[k] M := TensorProduct.lid k M ∘ₗ r.rTensor M
@[simp] theorem con_tmul (a : K) (x : M) : con r (a ⊗ₜ x) = r a • x := rfl
theorem con_base (f : M →ₗ[k] N) (x) : con r (f.baseChange K x) = f (con r x) := by induction x <;> simp [*]

theorem exists_one [CharZero k] (ℓ : K ⊗[k] M →ₗ[K] K) (v : K ⊗[k] M) (Z : Module.End k M) (hZ : ∀ x, Z x = con r (ℓ (1 ⊗ₜ x) • v))
    (h : ∀ Q : k[X], r (ℓ ((aeval Z Q).baseChange K v)) = Q.eval 1) : ∃ (Q : k[X]) (σ : M →ₗ[k] k) (τ : M), Q.eval 1 = 1 ∧ aeval Z (Q * X) = σ.smulRight τ := by
  obtain ⟨n, a, w, rfl⟩ := exists_sum_tmul_eq v
  obtain ⟨s, hs⟩ : ∃ s : M →ₗ[k] Fin n → k, ∀ x i, s x i = r (ℓ (a i ⊗ₜ x)) :=
    ⟨.pi fun i => r ∘ₗ ℓ.restrictScalars k ∘ₗ TensorProduct.mk k K M (a i), fun _ _ => rfl⟩
  have l (x : M) (c : K) : ℓ (1 ⊗ₜ x) * c = ℓ (c ⊗ₜ x) := by rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  obtain ⟨t, ht, ts⟩ : ∃ t : (Fin n → k) →ₗ[k] M, (∀ i, t (Pi.single i 1) = w i) ∧ ∀ x, Z x = t (s x) :=
    ⟨Fintype.linearCombination k w, by simp, fun x => by simp [hZ, Fintype.linearCombination_apply, hs, Finset.smul_sum, smul_tmul', l]⟩
  have ev (Q : k[X]) (y) : aeval Z Q (t y) = t (aeval (s ∘ₗ t) Q y) := by
    induction Q using Polynomial.induction_on generalizing y with
    | C a => simp
    | add _ _ a b => simp [a, b]
    | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval (s ∘ₗ t)), aeval_X, aeval_X, Module.End.mul_apply, ts, i]; rfl
  obtain ⟨Q, σ, τ, o, e⟩ := exists_line (s ∘ₗ t) fun Q => by
    rw [← h, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k _)]
    simp [Matrix.trace, ← ev, ht, hs]
  exact ⟨Q, σ ∘ₗ s, t τ, o, by ext; simp [ts, ev, e]⟩
end

theorem descend [CharZero k] {P : Type*} [Monoid P] {φ : k →+* K} {Y : ArtinAllFields.OperatorCalculus.Cx k} {Y' : ArtinAllFields.OperatorCalculus.Cx K} {j} {Φ : MonoidAlgebra k P →ₐ[k] End Y} {Φ' : MonoidAlgebra K P →ₐ[K] End Y'}
    (ex : Ext (fun F => Φ F) (fun F => Φ' (mp φ F)) φ) (θ : MonoidAlgebra k P →ₐ[k] k) {c : Vec Y' j} {E} (pr : c.IsProj (Φ' E))
    (va : ∀ F, c.ℓ (deg j (Φ' (mp φ F)) c.v) = φ (θ F)) : ∃ z, θ z = 1 ∧ Cut j (Φ z) := by
  let := φ.toAlgebra
  obtain ⟨e, d, o⟩ := ex.equiv
  replace o : ∀ F i x, deg i (Φ' (mp φ F)) (e i x) = e i ((deg i (Φ F)).baseChange K x) := o
  obtain ⟨r, r1⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero' K)
  have rm (a b) : r (a * φ b) = r a * b := by rw [mul_comm, mul_comm _ b]; exact r.map_smul b a
  obtain ⟨dn, hd⟩ : ∃ dn : ∀ i l, (Y'.X i →ₗ[K] Y'.X l) → Y.X i →ₗ[k] Y.X l, ∀ i l f x, dn i l f x = con r ((e l).symm (f (e i (1 ⊗ₜ x)))) :=
    ⟨fun i l f => con r ∘ₗ ((e l).symm.toLinearMap ∘ₗ f ∘ₗ (e i).toLinearMap).restrictScalars k ∘ₗ TensorProduct.mk k K _ 1, fun _ _ _ _ => rfl⟩
  have d' (i l x) : (e l).symm ((Y'.d i l).hom x) = (Y.d i l).hom.baseChange K ((e i).symm x) := by rw [LinearEquiv.symm_apply_eq, ← d, LinearEquiv.apply_symm_apply]
  have tv {i F} (m : F ∈ triv (.id K) Y' i) : dn i i F ∈ triv (.id k) Y i := by
    obtain ⟨α, β, rfl⟩ := ParallelLoci.RegularCompressions.mem_triv.1 m
    refine ParallelLoci.RegularCompressions.mem_triv.2 ⟨dn _ _ α, dn _ _ β, LinearMap.ext fun x => ?_⟩
    simp only [hd, LinearMap.add_apply, LinearMap.comp_apply, map_add, d', d, con_base, LinearMap.baseChange_tmul]
  obtain ⟨z, z1, hz⟩ : ∃ z, θ z = r (c.ℓ (deg j (Φ' E) c.v)) ∧ ∀ i, deg i (Φ z) = dn i i (deg i (Φ' E)) := by
    clear pr
    induction E using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp, fun i => by ext; simp [hd]⟩
    | add _ _ a b =>
      obtain ⟨⟨x, a, a'⟩, y, b, b'⟩ := And.intro a b
      exact ⟨x + y, by simp [a, b], fun i => by ext; simp [a', b', hd]⟩
    | single T a =>
      rw [show MonoidAlgebra.single T a = a • mp φ (.single T 1) by simp]
      generalize MonoidAlgebra.single T (1 : k) = F
      refine ⟨r a • F, by simp [va, rm], fun i => ?_⟩
      ext; simp [hd, o, smul_tmul']
  rw [show c.ℓ (deg j (Φ' E) c.v) = _ from RankInduction₂.InductionComplexes.proj_pair pr c.cyc c.cocyc, c.one, mul_one, r1] at z1
  have m : deg j (Φ z) - dn j j (c.ℓ.smulRight c.v) ∈ triv (.id k) Y j := by
    obtain ⟨α, β, eq⟩ := pr.eq
    replace eq : deg j (Φ' E) = _ := congrArg ModuleCat.Hom.hom eq
    convert tv (ParallelLoci.RegularCompressions.mem_triv.2 ⟨α.hom, β.hom, rfl⟩) using 1
    ext; simp [hz, hd, eq, add_assoc]
  obtain ⟨Q, σ, τ, q1, eq⟩ := exists_one r (c.ℓ ∘ₗ (e j).toLinearMap) ((e j).symm c.v) (dn j j (c.ℓ.smulRight c.v)) (fun x => by simp [hd]) fun Q => by
    obtain ⟨α, β, eq⟩ := ParallelLoci.RegularCompressions.mem_triv.1 (key_aeval m Q)
    have co (x) : c.ℓ ((Y'.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun c.cocyc x
    have := congrArg r (va (aeval z Q))
    rw [← (e j).apply_symm_apply c.v, o, ← aeval_algHom_apply Φ, ← aeval_algHom_apply θ, eq_add_of_sub_eq eq, z1, ← one_mul (φ _), rm, r1] at this
    simpa [LinearMap.baseChange_comp, ← d', ← d, co, c.cyc] using this
  refine ⟨aeval z (Q * X), by rw [← aeval_algHom_apply, z1]; simpa using q1, ?_, fun i l => ?_⟩
  · refine ParallelLoci.RegularCompressions.rank_iff.2 ⟨fun _ => σ, fun _ => τ, ?_⟩
    rw [Fin.sum_univ_one, ← eq, ← aeval_algHom_apply Φ]; exact key_aeval m _
  · rw [map_mul, map_mul, aeval_X]
    refine RankAt.postcomp (f := Φ z) (ParallelLoci.RegularCompressions.rank_iff.2 ⟨0, 0, ?_⟩) _
    rw [Fin.sum_univ_zero, sub_zero, hz]
    exact tv (ParallelLoci.RegularCompressions.mem_triv.2 (ParallelLoci.RegularCompressions.exists_null (pr.above i l) _ rfl))

theorem Cut.cuts {Y : ArtinAllFields.OperatorCalculus.Cx A} {j u} {x : A →+* k} {w : End Y} (h : Cut j ((tens x).cx.map w)) (pf : Sh.Perf u Y) (hu : IsUnit u) : ArtinAllFields.OperatorCalculus.Cuts x w j := by
  obtain ⟨r, fin⟩ := ParallelLoci.RegularCompressions.of_perf pf hu
  have rz : ArtinAllFields.OperatorCalculus.Riesz x w := ArtinAllFields.OperatorCalculus.riesz_of_rank fun i => ⟨0, _, (fin _ i).of_ker (by simp) fun _ u => u.map x⟩
  have le {Z : ArtinAllFields.OperatorCalculus.Cx k} {f : End Z} {i r r'} (h : RankAt (.id k) f i r) (c : (Fin r' → k) →ₗ[k] Z.homology i) (inj : ∀ u, H f i (c u) = 0 → u = 0) : r' ≤ r := by
    obtain ⟨s, t, m⟩ := ParallelLoci.RegularCompressions.rank_iff.1 h
    obtain ⟨α, β, e⟩ := ParallelLoci.RegularCompressions.mem_triv.1 m
    choose y hy using fun l : Fin r' => exists_cls (c fun j => if l = j then 1 else 0)
    have cl (u) : Cls Z (Fintype.linearCombination k y u) (c u) := c.pi_apply_eq_sum_univ u ▸ Cls.sum fun l => (hy l).smul (u l)
    generalize Fintype.linearCombination k y = g at cl
    simpa using LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi s ∘ₗ g) <| (injective_iff_map_eq_zero _).2 fun u z =>
      inj u <| ((cl u).map f).unique (cls_d Z i (α (g u))) <| by
        have z' (l) : s l (g u) = 0 := congrFun z l
        rw [show (f.f i).hom = _ from eq_add_of_sub_eq e]; simp [z', (cl u).d]
  have this {i r} (h : RankAt (.id k) ((tens x).cx.map w) i r) : ∃ n : ℕ, RankAt x (w ^ n : End Y) i r := by
    obtain ⟨r, ⟨n, rk⟩, c, inj⟩ := exists_classes rz (tens x) i
    exact ⟨n, rk.mono (le h c fun u z => inj 1 u (by rwa [pow_one]))⟩
  exact ⟨rz, fun i l => this (h.2 i l), this h.1⟩

end ArtinAllFields.EF.Rat.ThinPolynomials.Tr
