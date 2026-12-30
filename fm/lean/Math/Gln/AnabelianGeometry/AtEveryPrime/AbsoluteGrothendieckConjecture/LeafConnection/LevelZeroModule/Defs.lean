import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def iwasawaAlgebraRelationDataAtEveryPrime (M : DatAtEveryPrime p) (r0 : Fin M.R) : vectorRelationData (padicIntMvPowerSeries p M.h) M.R M.f where
  d := fun r => th p (M.δ r) - 1
  ρ := Matrix.of M.ρ
  u := Matrix.of fun i k => (M.ρ_uni r0 k).choose i
  r0 := r0
  hd := funext fun k => M.d_ρ k
  hu := by
    ext1 l k
    have := (M.ρ_uni r0 k).choose_spec l
    rw [mul_apply, Finset.sum_congr rfl fun i _ => mul_comm _ _]
    refine this.trans ?_
    by_cases h : l = k <;> simp [h, Matrix.one_apply]
variable (Z : LeafData₂AtEveryPrime p m)

theorem m0_hT_atEveryPrime : Z.M.Tan Z.G.io Z.β Z.B.wt := by rw [LatticeWithFormBasis.wt, Z.hw]; exact Z.tan

theorem m0_lin_atEveryPrime : ∀ i a, Z.β i a = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (a l)) * Z.β i (Pi.single l 1) :=
  fun i => ((m0_hT_atEveryPrime Z).2.2 i).2.1

theorem m0_add_atEveryPrime : ∀ i a b, Z.β i (a + b) = Z.β i a + Z.β i b := beta_add_of_lin _ (m0_lin_atEveryPrime Z)

def m0_Φ_atEveryPrime : padicIntMvPowerSeries p Z.M.h →+* PS m Z.G.CC := (leafRestrictionRingHom Z.G.io Z.β).comp (zA p)

theorem m0_Φ_apply_atEveryPrime (g : padicIntMvPowerSeries p Z.M.h) : m0_Φ_atEveryPrime Z g = onL Z.G.io Z.β (zA p g) := leafRestrictionRingHom_apply _ _ _

def m0_S_atEveryPrime : Subring (PS m Z.G.CC) := genericCharacterSumSubring Z.β Set.univ (m0_add_atEveryPrime Z) (Set.mem_univ _) fun _ _ _ _ => Set.mem_univ _

theorem m0_Φ_mem_atEveryPrime (g : padicIntMvPowerSeries p Z.M.h) : m0_Φ_atEveryPrime Z g ∈ m0_S_atEveryPrime Z := by
  rw [m0_Φ_apply_atEveryPrime]; exact leafRestriction_mem_genericCharacterSums Z.G.io_norm (m0_lin_atEveryPrime Z) (zA_mem_H g)

def m0_X_atEveryPrime : vectorRelationData (PS m Z.G.CC) Z.M.R Z.M.f := (iwasawaAlgebraRelationDataAtEveryPrime Z.M Z.r0).map (m0_Φ_atEveryPrime Z)

def m0_G_atEveryPrime : PS m Z.G.CC := ∑ k ∈ Finset.range (p ^ Z.j), br Z.β (Z.M.δ Z.r0) ^ k

def m0_c_atEveryPrime : PS m Z.G.CC := MvPowerSeries.X 0 * m0_G_atEveryPrime Z

def m0_τ_atEveryPrime (σ : Z.Y.Γ) : PS m Z.G.CC →+* PS m Z.G.CC :=
  seriesTwistRingHom (MulSemiringAction.toRingHom Z.Y.Γ Z.G.CC σ) fun i => Z.Y.ch σ (Z.B.wt i)

theorem m0_τ_apply_atEveryPrime (σ : Z.Y.Γ) (f : PS m Z.G.CC) : m0_τ_atEveryPrime Z σ f = Z.Y.act Z.B.wt σ f := rfl

theorem leafRestriction_galoisAction_atEveryPrime (σ : Z.Y.Γ) (f : padicComplexPowerSeries p Z.M.h) :
    onL Z.G.io Z.β (semilinearSeriesAction₂ p Z.M.act (Z.Y.res σ) f) = m0_τ_atEveryPrime Z σ (onL Z.G.io Z.β f) :=
  leafRestriction_inertiaAction (m0_lin_atEveryPrime Z) _ _ _ _ (Z.Y.galoisEmbeddingEquivariant σ) (Z.eqv σ) f

theorem m0_τ_mem_atEveryPrime (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ∈ m0_S_atEveryPrime Z) : m0_τ_atEveryPrime Z σ f ∈ m0_S_atEveryPrime Z :=
  twist_mem_genericCharacterSums (m0_add_atEveryPrime Z) (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _) _ (Z.Y.isom σ) _
    (fun i => by rw [Gal.ch, norm_zpow, Z.G.io_norm, W71.Ch.norm_chi_eq_one, _root_.one_zpow])
    (fun a _ => ⟨_, Set.mem_univ _, fun i => (Z.eqv σ i a).symm⟩) hf

theorem m0_τ_ne_atEveryPrime (σ : Z.Y.Γ) {f : PS m Z.G.CC} (hf : f ≠ 0) : m0_τ_atEveryPrime Z σ f ≠ 0 := fun h0 => by
  have := Z.fieldAction_embedding σ f
  rw [← m0_τ_apply_atEveryPrime, h0, map_zero, map_eq_zero_iff _ (Z.τK σ).injective] at this
  exact toFraction_ne_zero hf this

theorem m0_res_mem_atEveryPrime (σ : Z.Y.Γ) : Z.Y.res σ ∈ Z.M.act.G := Z.H0_le (Z.Y.res_mem σ)

theorem m0_d_eq_atEveryPrime (r : Fin Z.M.R) : (m0_X_atEveryPrime Z).d r = br Z.β (Z.M.δ r) - 1 :=
  (m0_Φ_apply_atEveryPrime Z _).trans (leafModule_d_eq_exp_sub_one_atEveryPrime Z.M (m0_hT_atEveryPrime Z) r)

theorem m0_q_eq_atEveryPrime : Z.q = m0_c_atEveryPrime Z * (m0_X_atEveryPrime Z).D := by
  have e : ∀ n : ℕ, br Z.β (n • Z.M.δ Z.r0) = br Z.β (Z.M.δ Z.r0) ^ n := fun n => by
    induction n with
    | zero => simpa using character_zero₂ (m0_add_atEveryPrime Z)
    | succ k ih => rw [succ_nsmul, character_add₂ (m0_add_atEveryPrime Z), ih, pow_succ]
  have e2 : (m0_X_atEveryPrime Z).D = br Z.β (Z.M.δ Z.r0) - 1 := m0_d_eq_atEveryPrime Z _
  rw [e2, m0_c_atEveryPrime, mul_assoc, m0_G_atEveryPrime, geom_sum_mul, ← e, LeafData₂AtEveryPrime.q, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem m0_q_ne_atEveryPrime (a : Fin m → ℕ∞) : sp a Z.q ≠ 0 := by
  rw [LeafData₂AtEveryPrime.q, specialize_mul, specialize_X_zero₂, ← specializeRingHom_apply, map_sub, map_one, specializeRingHom_apply, specialize_character]
  refine mul_ne_zero (mvPowerSeries_X_ne_zero₂ 0) fun h0 => ?_
  have h1 : Z.β 0 ((p : ℤ_[p]) ^ Z.j • Z.M.δ Z.r0) = 0 := congrFun (eq_zero_of_expSeries_eq_one (sub_eq_zero.mp h0)) 0
  rw [tan_smul_atEveryPrime Z.M (m0_hT_atEveryPrime Z), map_pow, map_pow, map_natCast, map_natCast] at h1
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) Z.r0_ne h1

theorem m0_G_mem_atEveryPrime : m0_G_atEveryPrime Z ∈ m0_S_atEveryPrime Z := sum_mem fun _ _ => pow_mem (character_mem_genericCharacterSums (Set.mem_univ _)) _

theorem m0_c_mem_atEveryPrime : m0_c_atEveryPrime Z ∈ m0_S_atEveryPrime Z := mul_mem (X_mem_genericCharacterSums (m0_add_atEveryPrime Z) (Set.mem_univ _) 0) (m0_G_mem_atEveryPrime Z)

theorem m0_D_mem_atEveryPrime : (m0_X_atEveryPrime Z).D ∈ m0_S_atEveryPrime Z := m0_Φ_mem_atEveryPrime Z _

theorem m0_q_mem_atEveryPrime : Z.q ∈ m0_S_atEveryPrime Z := m0_q_eq_atEveryPrime Z ▸ mul_mem (m0_c_mem_atEveryPrime Z) (m0_D_mem_atEveryPrime Z)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
