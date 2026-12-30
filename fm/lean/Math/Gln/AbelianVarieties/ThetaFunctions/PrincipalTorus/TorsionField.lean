import Gln.AbelianVarieties.ThetaFunctions.Assembly.All

namespace ThetaHeight

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module ThetaUniformization ThetaUniformization.UniformizationLemmas IntermediateField

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L]

open ArithmeticLemmas in
theorem exists_torsionField {C : Type} [AddCommGroup C] (w : Gal K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset Qb, ∀ γ : Gal K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : Fld) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : Gal K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ Qb := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb
  obtain ⟨G, -, h2, h3, h4⟩ := fix_quot w hf hc
  have h1 : IsOpenIn G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (toAlg K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixing_fixed h1,
      Subgroup.index_map_of_injective _ (toAlg_injective K), toAlg_range, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (toAlg K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (toAlg K γ)).symm.trans ?_
  rw [fixing_fixed h1, Subgroup.mem_map_iff_mem (toAlg_injective K)]

theorem exists_rootField {ζ : Qb} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : Fld) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : Gal K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : Qb →+* Qb).eqLocusField (RingHom.id Qb)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

theorem exists_model (z : PrincipalTorusUnderPower X π W φ l) (le : K ≤ L) (f : ∀ γ : Gal L, IsIdentityModEight ε π φ (Five.res le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : Gal L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : ThetaGeometricPoints.Geo A), ¬ p ∣ N → N • P = 0 → Five.res le γ • P = P) → ∀ N, ¬ p ∣ N → fixesTorsion Y.Φ γ N := by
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
  refine ⟨⟨θ, Φ, W, c, av, md⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n) = x • (p ^ s • a : RationalVectorPair n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ThetaHeight
