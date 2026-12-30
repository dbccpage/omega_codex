import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.EmbeddingNonzero

noncomputable section

namespace PadicSections
namespace G

open HE

theorem kummerCharacter_constant_eq_div (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) :
    ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ c ∈ LevelCompositumField l D m b, c ∈ algebraicConstants p D → c ≠ 0 →
    ∀ f : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b c f →
      ∀ g ∈ GLa l D m b, ∀ w : Cl K, w ^ (Qb l D b - 1) = io c → f g = g w / w := by
  intro io hio m b _ c hc hck h0 f hf g hg w hw
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  obtain ⟨N0, hN0, hN0f⟩ := exists_pow_eq_self_on_rootsField p l hp hl hpl b (F := D.Om)
  obtain ⟨M, hM, hMc⟩ := hck
  set T : Subfield D.Om := (iterateFrobenius D.Om p (N0 * M)).eqLocusField (RingHom.id D.Om)
    with hT
  have hTmem : ∀ x : D.Om, x ^ (p ^ (N0 * M)) = x → x ∈ T := fun x hx => by
    show iterateFrobenius D.Om p _ x = x
    rw [iterateFrobenius_def]; exact hx
  have hTpow : ∀ x ∈ T, x ^ (p ^ (N0 * M)) = x := fun x hx => by
    have : iterateFrobenius D.Om p _ x = x := hx
    rwa [iterateFrobenius_def] at this
  have hL : 1 ≤ N0 * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hFbT : ∀ z ∈ rootsField D.Om l b, z ∈ T := fun z hz => hTmem z (pow_pow_mul_eq_self_of_pow_pow_eq_self (hN0f z hz) M)
  have hcT : c ∈ T := hTmem c (by rw [mul_comm]; exact pow_pow_mul_eq_self_of_pow_pow_eq_self hMc N0)
  have hTk : ∀ x ∈ T, x ∈ algebraicConstants p D := fun x hx => ⟨_, hL, hTpow x hx⟩
  obtain ⟨i, -, hi⟩ := exists_level_ring_containing_finite hR.2.2.1 (finite_eqLocusField_iterateFrobenius p hL (F := D.Om)) 0
  have hci : c ∈ D.R i := hi c hcT
  have hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i := fun z hz => hi z (hFbT z hz)
  obtain ⟨N1, hN1, hf1⟩ := hf.2.1
  have hSt : IsOpen ((MulAction.stabilizer (GK K) w : Subgroup (GK K)) : Set (GK K)) :=
    stabilizer_isOpen_of_isIntegral w
  have hopen : IsOpen ((N1 ⊓ MulAction.stabilizer (GK K) w : Subgroup (GK K)) : Set (GK K)) := by
    rw [Subgroup.coe_inf]; exact hN1.2.1.inter hSt
  have hA := almostAll_and (hf.2.2.2 i hci hFb) (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b c hc i hci hFb)
  obtain ⟨u, -, ⟨hu1, G, hz1⟩, ph, n, hF, hgp⟩ := exists_frobenius_mem_coset_open_subgroup p hR.1 hA _ hopen g
  have hph : ph ∈ GLa l D m b := mem_of_inv_mul_mem_of_le hN1.1 hg (Subgroup.mem_inf.mp hgp).1
  obtain ⟨hd, z, ⟨hz, hze⟩, -⟩ := hz1 ph hph n hF
  have hzc : z = c ^ ((p ^ n - 1) / (Qb l D b - 1)) :=
    evaluationClauseAt_ev_injOn G T hi (hFbT z hz) (T.pow_mem hcT _) (by rw [hze, evaluationClauseAt_ev_pow G hci])
  have hgw : g w = ph w := by
    have hs : (g⁻¹ * ph) • w = w := (Subgroup.mem_inf.mp hgp).2
    have h2 : g⁻¹ (ph w) = w := hs
    conv_lhs => rw [← h2]
    show (g * g⁻¹) (ph w) = ph w
    rw [mul_inv_cancel]; rfl
  rw [← eq_of_inv_mul_mem_of_multiplicative hN1.1 hf.1 hf1 hg (Subgroup.mem_inf.mp hgp).1, hu1 ph hph n hF z hz hze, hzc,
    constEmbedding_pow hio hTk hcT, ← hw, hgw]
  have hn : 1 ≤ n := hF.1
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have hck : c ∈ algebraicConstants p D := hTk c hcT
  have hio0 := constEmbedding_ne_zero hio hp hck h0
  have hq : 0 < Qb l D b - 1 := by
    have : Finite (rootsField D.Om l b) := (rootsField_finite p l hp hl hpl b (F := D.Om)).to_subtype
    have : 1 < Qb l D b := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne'] at hw
    exact hio0 hw.symm
  have hwe : (w ^ (Qb l D b - 1)) ^ ((p ^ n - 1) / (Qb l D b - 1)) = w ^ (p ^ n - 1) := by
    rw [← pow_mul, Nat.mul_div_cancel' hd]
  obtain ⟨Nc, hNc, hioc⟩ := hio.2.1 hck
  have hioc1 : io c ^ (p ^ Nc - 1) = 1 := by
    have hpc : 1 ≤ p ^ Nc := Nat.one_le_pow _ _ hp.pos
    have : io c ^ (p ^ Nc - 1) * io c = 1 * io c := by
      rw [← pow_succ, Nat.sub_add_cancel hpc, hioc, one_mul]
    exact mul_right_cancel₀ hio0 this
  have hwk : w ^ ((p ^ n - 1) * (p ^ Nc - 1)) = 1 := by
    rw [pow_mul, ← hwe, hw, ← pow_mul, mul_comm, pow_mul, hioc1, one_pow]
  have hk1 : 1 ≤ (p ^ n - 1) * (p ^ Nc - 1) := by
    have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
    have h2 : 1 < p ^ Nc := Nat.one_lt_pow (by omega) hp.one_lt
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨Nw, hNw, hwN⟩ := exists_pow_pow_eq_self_of_rootOfUnity hk1
    (Nat.Coprime.mul_right (coprime_prime_pow_sub_one hp hn) (coprime_prime_pow_sub_one hp hNc)) hwk
  rw [frobenius_eq_pow_on_kSet p hF ⟨Nw, hNw, hwN⟩, hwe, eq_div_iff hw0, ← pow_succ, Nat.sub_add_cancel hpn]

end G
end PadicSections
