import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open Z.K (cob)
open C.Rec (Pole M)
open Loc
open Fam (Source Coef)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Source B} {K : IntermediateField ℚ Qb} [NumberField K] {f : Z.Form} {W : Basic}

variable [Algebra B.F₀ K] [IsScalarTower B.F₀ K Qb] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {X : Frame 𝔰.Q K 𝒦} {g : P → GQ} {χ : GQ → ℂ_[p]} {k : GQ → ℤ} {s : Bool}

theorem Frame.Along.isCrit (hX : X.Along g) (hW : 0 < W.κ) (hf : Fam.IsBasic B W f) (hG : f.G = K.fixingSubgroup) (h : Fam.HasWt B f.G χ k)
    (hk : Fam.Crit B W s k) : X.IsCrit s (𝔰.𝒱 W) (idelic K χ) f (Fam.twist B f χ) := by
  have h' : Fam.HasWt B K.fixingSubgroup χ k := hG ▸ h
  choose a ha using fun v σ => (CentralCharacterReciprocity.exists_aut K Qb.toC (X.emb ⟨v, σ⟩) (Subsingleton.elim ..)).imp fun _ e => hX.wt_eq h' e
  have tw := Fam.Aut.isTwist h
  have w := hasWts_of_isBasic (𝔰 := 𝔰) hW hf hG
  have := X.totallyComplex
  refine ⟨fun v => (isAlg_of_wt fun σ => (ha v σ).1).1, fun v σ i => ?_, w, ⟨tw.field.trans hG, (Fam.twist_N hf.le_E h).trans hf.rank, fun b => ?_⟩, ?_⟩
  · rw [integerWeights_eq_of_wt_eq (ha v σ).1, ← (ha v σ).2]
    exact Fam.Aut.critical hf h hk (a v σ) _ (by rw [Fam.twist_wt hf.le_E h, w.2.2]; exact Finset.mem_image_of_mem _ (by simp))
  · rw [Fam.twist_wt hf.le_E h, w.2.2, Finset.image_image]
    exact Finset.image_congr fun i _ => congrArg (_ + ·) (integerWeights_eq_of_wt_eq (hX.wt_eq h' (a := b) fun x => by rw [Sigma.eta, Equiv.apply_symm_apply]; rfl).1).symm
  obtain ⟨α, e, av, -⟩ := id h'
  refine (CentralCharacterReciprocity.of_ae K (tw.frob.and (Z.PartialLFunctionIdentity.ae_unr av))).mono fun w ⟨v, u, a, b⟩ ϖ hϖ => ?_
  obtain ⟨φ, fr⟩ := Z.PartialLFunctionIdentity.exists_frob f v
  rw [eulerAt_eq hG u, eulerAt_eq (tw.field.trans hG) u, 𝔰.ι_eq, (idelic_spec h'.isChar).1.frob v w u (e ▸ b) φ ϖ (hG ▸ fr) hϖ]
  exact a φ fr

theorem value_eq (hX : X.Along g) (hf : Fam.IsBasic B W f) (hG : f.G = K.fixingSubgroup) (h : Fam.HasWt B f.G χ k) (hk : Fam.Crit B W s k)
    {A : Aux p K} (unr : Z.IsChar f.G (above p A.S) χ) {q} (u : Under K q A.q') (hq : f.Unr q) {z : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} (hz : IsCentral B.ι f z) {ϖ} (hϖ : RamanujanSelberg.Unif A.q' ϖ) :
    𝔰.𝔭.value s A (Fam.twist B f χ) =
      -((z * idelic K χ ^ W.N) (up K (𝔰.𝔭.b s) / idele A.q' ϖ) : ℂ_[p]) / (Ideal.absNorm A.q'.asIdeal : ℂ_[p]) ^ (W.N + 1).choose 2 *
        (f.H B.ι q).eval ((Ideal.absNorm A.q'.asIdeal : ℂ_[p]) * idelic K χ (idele A.q' ϖ)) *
          Fam.NormalizedLValue B (𝔰.per s) (Fam.twist B f χ) (above p A.S) := by
  have h' : Fam.HasWt B K.fixingSubgroup χ k := hG ▸ h
  have tw := Fam.Aut.isTwist h
  have := X.totallyComplex
  have i := (idelic_spec h'.isChar).1
  have cen : IsCentral B.ι (Fam.twist B f χ) (z * idelic K χ ^ W.N) := by
    obtain ⟨α, e, av, -⟩ := h'
    refine ⟨fun x => by rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, hz.1, i.global, one_pow, one_mul], ?_⟩
    filter_upwards [CentralCharacterReciprocity.of_ae K (tw.frob.and (Z.PartialLFunctionIdentity.ae_unr av)), hz.2] with w ⟨v, u, a, b⟩ c ϖ hϖ
    obtain ⟨φ, fr⟩ := Z.PartialLFunctionIdentity.exists_frob f v
    have := congrArg (·.coeff W.N) (a φ fr)
    simp [Z.Form.H] at this
    simp [c ϖ hϖ, i.frob v w u (e ▸ b) φ ϖ (hG ▸ fr) hϖ, eulerAt_eq hG u, eulerAt_eq (tw.field.trans hG) u, eigen, Fam.twist_N hf.le_E h, hf.rank, this]; ring
  have np : q.char ≠ p := (mem_tame u).1 fun m => A.q'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 <| by
    obtain ⟨a, b, e⟩ := ((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => A.cut.coprime (d.trans A.cut.dvd)).cast (R := 𝓞 K)
    rw [← e]; exact add_mem (Ideal.mul_mem_left _ _ m) (Ideal.mul_mem_left _ _ A.freq))
  have un := unr.unr q (·.elim np fun ⟨w, m, e⟩ => A.notMem (HeightOneSpectrum.ext (e.trans u.symm) ▸ m))
  obtain ⟨φ, fr⟩ := Z.PartialLFunctionIdentity.exists_frob f q
  obtain ⟨ω, cc, al⟩ := hf.exists_cc
  have N0 : (Ideal.absNorm A.q'.asIdeal : ℂ_[p]) ≠ 0 := by simp [Ideal.absNorm_eq_zero_iff, A.q'.ne_bot]
  have c := central_at hf hG cc.1 u np (CentralCharacterReciprocity.cc_unr cc al np hq) hϖ
  rw [(isCentral_of_isCentralCharacter hf hG cc).unique hz, eq_div_iff (pow_ne_zero _ N0), eq_comm, neg_eq_iff_eq_neg] at c
  have t := Fam.twist_H hf.le_E h np un fr
  rw [← i.frob q _ u (hG ▸ un) φ ϖ (hG ▸ fr) hϖ] at t
  rw [Periods.value, 𝔰.ι_eq, (Classical.epsilon_spec ⟨_, cen⟩).unique cen, val_eq_normalizedLValue_of_critical (tw.field.trans_le hf.le_E₀) (Fam.Aut.critical hf h hk),
    eulerAt_eq (tw.field.trans hG) u, CentralCharacterReciprocity.hstar_eq B.ι _ t (Units.ne_zero _) (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hf.natDegree_le q)
      (c.trans_ne (neg_ne_zero.2 (mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ N0))))), c, map_div,
    show (W.N + 1).choose 2 = W.N + W.N.choose 2 by rw [Nat.choose_succ_succ, Nat.choose_one_right]]
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]; ring

end ArtinSoluble.L.Op
