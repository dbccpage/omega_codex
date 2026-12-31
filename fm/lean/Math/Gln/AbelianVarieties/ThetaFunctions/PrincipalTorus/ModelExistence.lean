import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.PadicMaximum
import Gln.AbelianVarieties.ThetaFunctions.ThetaModel.Reindexing
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.UnramifiedTwoTorsion
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.PrincipalTorus.ModelLemmas

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L] {A : AbVar K} {e : Qb →+* ℂ}
  {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

theorem PrincipalTorusUnderPower.model (z : PrincipalTorusUnderPower X π W φ l) (le : K ≤ L) (f : ∀ γ : Gal L, IsIdentityModEight ε π φ (Five.res le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ (∀ γ (a a' : RationalVectorPair n),
      (∀ i, Five.res le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, InertiaFixesPrimeTorsion (fun (γ : Gal K) (P : ThetaGeometricPoints.Geo A) => γ • P) m → InertiaFixesPrimeTorsion (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, md, law⟩ := z.law
  let w : Gal L →* AddMonoid.End (ThetaGeometricPoints.Geo A) :=
    (DistribMulAction.toAddMonoidEnd (Gal K) (ThetaGeometricPoints.Geo A)).comp (Five.res le)
  let ρ : ι → RationalVectorPair n →+ ThetaGeometricPoints.Geo A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, N0, hN⟩ := WAll.exists_den a
    obtain ⟨U, -, u⟩ := law _ (f γ) N N0
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ ThetaAlgebraization.IntegralVectors₂ n := z.low
  have up : ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := exists_descended_action_on_quotient w ρ (ThetaAlgebraization.IntegralVectors₂ n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, dv⟩ := TorusPolarisation.T.CoprimePart.part (r := 2) l z.iso.ne
  have fx : ∀ γ : Gal L, (∀ (j : ℕ) (P : ThetaGeometricPoints.Geo A), 2 ^ j • P = 0 → Five.res le γ • P = P) →
      ∀ j, fixesTorsion Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_two_pow_smul (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := dv
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have av : AlgebraicThetaWithGaloisLaw ε θ Φ := by
    refine av_of_galois_law_of_inert md ⟨fun γ N N0 => ?_, fun N N0 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N N0
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : ThetaIndex n N × ι => ThetaUniformization.OpenStabilizer₃.exists_finset_gal_smul_eq_self (ρ x.2 (pq x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := ThetaAlgebraization.CharacterLemmas.exists_sub_pq_mem_integralVectors2 N0 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (Five.res le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.bg.unr.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, av, md⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n) = x • (p ^ s • a : RationalVectorPair n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (Five.res le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ThetaUniformization.UniformizationLemmas

end
