import Gln.AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinear
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Commutant
import Gln.AbelianVarieties.ThetaFunctions.Galois.FiniteOrbits
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.LinearCoordinates
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.MorphismStabilizer
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.AlgebraicHomomorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.ExistencePart03
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.FullLattice

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}

def ComplexLinearEndomorphisms (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (RationalVectorPair (Fin g))) :=
  Subalgebra.centralizer ℚ {y | Cmt Ω y}

theorem mem_complexLinearEndomorphisms_iff {Ω : Matrix (Fin g) (Fin g) ℂ} (h : InSiegelHalfSpace₂ Ω) {u} : u ∈ ComplexLinearEndomorphisms Ω ↔ Lin Ω u := by
  exact ⟨fun k => lin_of_commute_commutant h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem QuotientThetaModel.lt (h : QuotientThetaModel A X π) {G : AddSubgroup (ThetaGeometricPoints.Geo A)} [Finite G] : FullLattice₂.IsFullLattice₂ (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := exists_compatible_real_rat_bases (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := WAll.exists_den a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def GaloisIntertwines (π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A) (σ : Gal K) (u u' : End ℚ (RationalVectorPair (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : Gal K} {u u' u'' v v' : End ℚ (RationalVectorPair (Fin g))} {N N' : ℕ}

theorem GaloisIntertwines.left (h : GaloisIntertwines π σ u u' N) (n : ℕ) : GaloisIntertwines π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem GaloisIntertwines.right (h : GaloisIntertwines π σ u u' N) (n : ℕ) : GaloisIntertwines π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem GaloisIntertwines.add (h : GaloisIntertwines π σ u u' N) (k : GaloisIntertwines π σ v v' N) : GaloisIntertwines π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem GaloisIntertwines.mul (h : GaloisIntertwines π σ u u' N) (k : GaloisIntertwines π σ v v' N') : GaloisIntertwines π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem QuotientThetaModel.exists_gal_smul_eq_of_bg (h : QuotientThetaModel A X π) (σ : Gal K) (a : RationalVectorPair (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.lt (G := ⊥)).full a
  refine (h.onto _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem QuotientThetaModel.sbR_mul (h : QuotientThetaModel A X π) (p : GaloisIntertwines π σ u u' N) (q : GaloisIntertwines π τ u' u'' N) : GaloisIntertwines π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.exists_gal_smul_eq_of_bg σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem QuotientThetaModel.galoisIntertwines_unique (h : QuotientThetaModel A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : GaloisIntertwines π σ u u' N) (q : GaloisIntertwines π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ IntegralVectors₂ (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.exists_gal_smul_eq_of_bg σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := exists_compatible_real_rat_bases (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem QuotientThetaModel.exists_nsmul_endomorphism_mapsTo_ker (h : QuotientThetaModel A X π) (u : End ℚ (RationalVectorPair (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := exists_den u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem QuotientThetaModel.exists_sbR_and_sbR_self_of_fix_finset (h : QuotientThetaModel A X π) (l : u ∈ ComplexLinearEndomorphisms X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ ComplexLinearEndomorphisms X.Ω, GaloisIntertwines π σ u u' N) ∧ ∃ S : Finset Qb, ∀ σ : Gal K, (∀ z ∈ S, σ.1 z = z) →
      GaloisIntertwines π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.alg h (ψ := N • u) ((mem_complexLinearEndomorphisms_iff X.md.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (MorphismStabilizer.open_stab p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.lin h (MorphismStabilizer.isAlg_conj p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (ComplexLinearEndomorphisms X.Ω).smul_mem ((mem_complexLinearEndomorphisms_iff X.md.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem QuotientThetaModel.act (h : QuotientThetaModel A X π) : ∃ α : Gal K →* (ComplexLinearEndomorphisms X.Ω ≃ₐ[ℚ] ComplexLinearEndomorphisms X.Ω), Finite α.range ∧
    ∀ σ (u : ComplexLinearEndomorphisms X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : ComplexLinearEndomorphisms X.Ω => h.exists_nsmul_endomorphism_mapsTo_ker u.1
  choose f m r using fun σ (u : ComplexLinearEndomorphisms X.Ω) => (h.exists_sbR_and_sbR_self_of_fix_finset u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : ComplexLinearEndomorphisms X.Ω} {N'} (n' : N' ≠ 0) (p : GaloisIntertwines π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : ComplexLinearEndomorphisms X.Ω) = u' :=
    Subtype.ext (h.galoisIntertwines_unique (n u) n' (r σ u) p)
  let F (σ) : ComplexLinearEndomorphisms X.Ω →+* ComplexLinearEndomorphisms X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : Gal K →* ComplexLinearEndomorphisms X.Ω →ₐ[ℚ] ComplexLinearEndomorphisms X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (Gal K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.sbR_mul ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (ComplexLinearEndomorphisms X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (ComplexLinearEndomorphisms X.Ω)
    choose S hS using fun i => (h.exists_sbR_and_sbR_self_of_fix_finset (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : Gal K) (z : T) : Qb := σ.1 z
    have ft : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => FiniteGaloisOrbits.W.FiniteGaloisOrbits₂.orbit_finite (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, ft.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.exists_sbR_and_sbR_self_of_fix_finset (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end ThetaUniformization.UniformizationLemmas

end
