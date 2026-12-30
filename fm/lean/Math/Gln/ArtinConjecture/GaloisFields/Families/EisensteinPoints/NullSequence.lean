import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.EisensteinLocus
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_null
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt IsFrob Rep)

lemma part1 (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (ρ : Rep p 1) (w : ℕ → RamanujanSelberg.Pl K)
    (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat) (hρ : DworkFamily.St.IsRep K ρ) (hw : NullSeq w)
    (hf : ∀ m, Lies (P m) (w m) ∧ IsFrob K (P m) (f m)) :
    Tendsto (fun m => (ρ (f m)⁻¹).val 0 0) atTop (𝓝 1) := by
  let χ : AbsGaloisRat → Ql p := fun g => (ρ g).val 0 0
  have hm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, χ (a * b) = χ a * χ b := fun a ha b hb => by
    simp [χ, hρ.1 a ha b hb, Matrix.mul_apply]
  have h1 : χ 1 = 1 := by
    have h := hρ.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h
    simp [χ, left_eq_mul.1 h]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ < 1 :=
    ⟨min ε (1 / 2), lt_min hε one_half_pos, min_le_left _ _, (min_le_right _ _).trans_lt one_half_lt_one⟩
  have n1 : ∀ z : Ql p, ‖z - 1‖ < δ → ‖z‖ = 1 := fun z hz => by
    refine le_antisymm ?_ ?_
    · have := IsUltrametricDist.norm_add_le_max (z - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le (hz.trans hδ1).le le_rfl)
    · have := IsUltrametricDist.norm_add_le_max (1 - z) z
      rw [sub_add_cancel, norm_one, norm_sub_rev] at this
      exact (le_max_iff.1 this).resolve_left (not_le.2 (hz.trans hδ1))
  have inv1 : ∀ a ∈ Gal K, χ a * χ a⁻¹ = 1 := fun a ha => by
    rw [← hm a ha _ (inv_mem ha), mul_inv_cancel, h1]
  let H : Subgroup AbsGaloisRat :=
    { carrier := {g | g ∈ Gal K ∧ ‖χ g - 1‖ < δ}
      one_mem' := ⟨one_mem _, by simpa [h1] using hδ⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [hm a ha.1 b hb.1, show χ a * χ b - 1 = χ a * (χ b - 1) + (χ a - 1) by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha.2)
        rw [norm_mul, n1 _ ha.2, one_mul]
        exact hb.2⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have e : χ a * (χ a⁻¹ - 1) = 1 - χ a := by rw [mul_sub, inv1 a ha.1, mul_one]
        have e' := congrArg norm e
        rw [norm_mul, n1 _ ha.2, one_mul, norm_sub_rev 1] at e'
        rw [e']; exact ha.2⟩ }
  have hc : ContinuousOn χ (Gal K) :=
    (continuous_id.matrix_elem 0 0).comp_continuousOn hρ.2
  have ho : IsOpen (H : Set AbsGaloisRat) := by
    refine H.isOpen_of_mem_nhds (g := 1) ?_
    have hK : (Gal K : Set AbsGaloisRat) ∈ 𝓝 (1 : AbsGaloisRat) := (CharactersWithLocalConditions.isOpen_Gal K).mem_nhds (one_mem _)
    have hball : χ ⁻¹' Metric.ball 1 δ ∈ 𝓝 (1 : AbsGaloisRat) :=
      ((hc 1 (one_mem _)).continuousAt hK).preimage_mem_nhds (by rw [h1]; exact Metric.ball_mem_nhds _ hδ)
    filter_upwards [hK, hball] with g a b
    exact ⟨a, by simpa [dist_eq_norm] using b⟩
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (ho.mem_nhds (one_mem H))
  obtain ⟨L, hL, eL⟩ := AutomorphyLiftingStatement.fld_of_sub H hN hs
  have hKL : K ≤ L := fun x hx => CharactersWithLocalConditions.mem_of_fixed fun g hg => by
    rw [eL] at hg
    exact CharactersWithLocalConditions.mem_Gal.1 hg.1 x hx
  have hab : ∀ a ∈ Gal K, ∀ b ∈ Gal K, a * b * a⁻¹ * b⁻¹ ∈ Gal L := fun a ha b hb => by
    refine (eL.symm.le : H ≤ CharactersWithLocalConditions.Gal L) ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), ?_⟩
    rw [hm _ (mul_mem (mul_mem ha hb) (inv_mem ha)) _ (inv_mem hb),
      hm _ (mul_mem ha hb) _ (inv_mem ha), hm a ha b hb,
      show χ a * χ b * χ a⁻¹ * χ b⁻¹ = (χ a * χ a⁻¹) * (χ b * χ b⁻¹) by ring, inv1 a ha, inv1 b hb]
    simpa using hδ
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hw.2.2 L hKL hL hab)
  refine ⟨M, fun m hm => ?_⟩
  have := (hf m).1.1
  have hD : f m ∈ DecompositionGroupAt (P m) := CharactersWithLocalConditions.frob_Dec (hf m).2
  have hg := hM m hm (P m) (hf m).1 ⟨hD, (hf m).2.1⟩
  have := (eL.le : CharactersWithLocalConditions.Gal L ≤ H) (inv_mem hg)
  rw [dist_eq_norm]
  exact this.2.trans_le hδε

lemma frob_deg_one {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime)
    (hpP : (p : Zb) ∈ P) {φ : AbsGaloisRat} (hφ : IsFrob ⊥ P φ) (hK : φ ∈ Gal K) :
    IsFrob K P φ ∧ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = p := by
  have h2 : ∀ x : Zb, φ • x - x ^ p ∈ P := fun x => by
    have := hφ.2 x
    rwa [DworkFamily.St.qN, AutomorphyLiftingStatement.card_bot hp hP hpP] at this
  have := hP
  let F := 𝓞 K ⧸ P.under (𝓞 K)
  let _ : Field F := Ideal.Quotient.field _
  have : Finite F := Ideal.finiteQuotientOfFreeOfNeBot _ (CharactersWithLocalConditions.under_ne_bot K P)
  let _ := Fintype.ofFinite F
  have hx : ∀ x : F, x ^ p = x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq]
    have := h2 (algebraMap (𝓞 K) Zb a)
    rw [CharactersWithLocalConditions.smul_alg hK] at this
    rw [Ideal.mem_comap, map_sub, map_pow]
    have := P.neg_mem this
    rwa [neg_sub] at this
  have hle : Nat.card F ≤ p := by
    rw [Nat.card_eq_fintype_card]
    have hd := Polynomial.card_le_degree_of_subset_roots (p := (Polynomial.X ^ p - Polynomial.X : Polynomial F))
      (Z := Finset.univ) (fun x _ => by
        rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F hp.one_lt)]
        simp [hx x])
    rwa [FiniteField.X_pow_card_sub_X_natDegree_eq F hp.one_lt, Finset.card_univ] at hd
  have hge : p ≤ Nat.card F := by
    have h0 : (p : F) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact (CharactersWithLocalConditions.nat_mem_under K P p).2 hpP
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.card_eq_fintype_card]
    exact Nat.le_of_dvd Fintype.card_pos
      ((prime_dvd_char_iff_dvd_card p).1 (by rw [CharP.ringChar_of_prime_eq_zero hp h0]))
  have e : Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = p := le_antisymm hle hge
  exact ⟨⟨hK, fun x => by rw [DworkFamily.St.qN, e]; exact h2 x⟩, e⟩

lemma exists_chain (K : Fld) [NumberField K] : ∃ M : ℕ → Fld, Monotone M ∧ (∀ m, K ≤ M m) ∧
    (∀ m, FiniteDimensional ℚ (M m)) ∧ (∀ m, CharactersWithLocalConditions.GalOver ⊥ (M m)) ∧
    ∀ L : Fld, FiniteDimensional ℚ L → ∀ᶠ m in atTop, L ≤ M m := by
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨e, he⟩ := exists_surjective_nat Qb
  let A : ℕ → Fld := fun m => IntermediateField.adjoin ℚ (e '' Set.Iic m) ⊔ K
  have hfd : ∀ m, FiniteDimensional ℚ (A m) := fun m => by
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (e '' Set.Iic m)) := by
      have : Finite (e '' Set.Iic m) := ((Set.finite_Iic m).image e).to_subtype
      exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact IntermediateField.finiteDimensional_sup _ _
  have hA : Monotone A := fun a b h =>
    sup_le_sup_right (IntermediateField.adjoin.mono ℚ _ _ (Set.image_mono (Set.Iic_subset_Iic.2 h))) _
  let M : ℕ → Fld := fun m => IntermediateField.normalClosure ℚ (A m) Qb
  have le : ∀ m, A m ≤ M m := fun m => IntermediateField.le_normalClosure _
  refine ⟨M, fun a b h => IntermediateField.normalClosure_mono _ _ (hA h),
    fun m => le_sup_right.trans (le m), fun m => ?_, fun m => ⟨bot_le, fun g _ h hh => ?_⟩, fun L hL => ?_⟩
  · have := hfd m
    infer_instance
  · have : IsGalois ℚ (M m) :=
      { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
        to_normal := normalClosure.normal ℚ (A m) Qb }
    exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem h hh g
  · obtain ⟨s, hs⟩ := IntermediateField.fg_of_fg_toSubalgebra L (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_top _).1 hL.fg_top))
    choose i hi using he
    refine eventually_atTop.2 ⟨s.sup i, fun m hm => ?_⟩
    rw [← hs]
    refine le_trans ?_ (le_sup_left.trans (le m))
    exact IntermediateField.adjoin.mono ℚ _ _ fun x hx =>
      ⟨i x, (Finset.le_sup (f := i) hx).trans hm, hi x⟩

lemma part2 (K : Fld) [NumberField K] (a : AbsGaloisRat) (ha : a ∈ Gal K) (b : AbsGaloisRat) (hb : b ∈ Gal K) :
    ∃ (w : ℕ → RamanujanSelberg.Pl K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat), NullSeq w ∧
    (∀ m, Lies (P m) (w m) ∧ IsFrob K (P m) (f m)) ∧
      Tendsto (fun m => (f m)⁻¹) atTop (𝓝 (a * b * a⁻¹ * b⁻¹)) := by
  have hg : a * b * a⁻¹ * b⁻¹ ∈ Gal K := mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  obtain ⟨M, mono, hKM, fdM, gM, exh⟩ := exists_chain K
  generalize eg : a * b * a⁻¹ * b⁻¹ = g at hg ⊢
  have step : ∀ m : ℕ, ∃ (p : ℕ) (P : Ideal Zb) (φ : AbsGaloisRat), p.Prime ∧ m < p ∧ P.IsMaximal ∧
      Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = p ∧ IsFrob K P φ ∧ φ * g ∈ Gal (M m) ∧ CharactersWithLocalConditions.Ine P ≤ Gal (M m) ∧
      IsFrob ⊥ P φ := fun m => by
    have := fdM m
    obtain ⟨P, hP, hoff, hI, φ, hφ, hg'⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ (M m) (fdM m) (gM m) g⁻¹
      (AutomorphyLiftingStatement.Gal_bot _) ((Finset.range (m + 1)).filter Nat.Prime) (by simp)
    obtain ⟨p, hp, hpP⟩ := DworkFamily.CyclotomicCyclicStep.prime_in hP
    have hmp : m < p := by
      by_contra h
      exact hoff p (by simp [hp]; omega) hpP
    have h2 : φ * g ∈ Gal (M m) := by
      have h3 := (gM m).2 φ (AutomorphyLiftingStatement.Gal_bot _) _ (inv_mem hg')
      simp [mul_assoc] at h3
      exact h3
    have hφK : φ ∈ Gal K := by
      have := mul_mem (CharactersWithLocalConditions.Gal_anti (hKM m) h2 : φ * g ∈ Gal K) (inv_mem hg)
      simp at this
      exact this
    obtain ⟨f1, f2⟩ := frob_deg_one hP hp hpP hφ hφK
    exact ⟨p, P, φ, hp, hmp, hP, f2, f1, h2, fun i hi => hI ⟨hi, AutomorphyLiftingStatement.Gal_bot i⟩, hφ⟩
  choose p P φ hp hmp hP hcard hF hg2 hI hF0 using step
  obtain ⟨s, hs, hsp⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_atTop_mono (fun m => (hmp m).le) tendsto_id : Tendsto p atTop atTop)
  have hmax : ∀ m, (P m).IsMaximal := hP
  let w : ℕ → RamanujanSelberg.Pl K := fun m => haveI := hP (s m); CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P (s m))
  have hn : ∀ m, Ideal.absNorm (w m).asIdeal = p (s m) := fun m => by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hcard (s m)
  refine ⟨w, fun m => P (s m), fun m => φ (s m), ⟨fun i j h => ?_, fun m => ?_, fun L hKL hL hab => ?_⟩,
    fun m => ⟨⟨hP _, rfl⟩, hF _⟩, ?_⟩
  · apply hsp.injective
    simp only [Function.comp_apply, ← hn, h]
  · rw [hn]; exact hp _
  · filter_upwards [hs.tendsto_atTop.eventually (exh L hL)] with m hLM P' hP' g' hg'
    have := hP (s m); have := hP'.1
    have := fdM (s m)
    obtain ⟨h, hh, rfl⟩ := CharactersWithLocalConditions.trans_primes K (P (s m)) P' hP'.2.symm
    have hd : h⁻¹ * g' * h ∈ DecompositionGroupAt (P (s m)) := by
      have e : g' • h • P (s m) = h • P (s m) := hg'.1
      show (h⁻¹ * g' * h) • P (s m) = P (s m)
      rw [mul_smul, mul_smul, e, inv_smul_smul]
    have hφL : φ (s m) ∈ Gal L := by
      have h0 : g ∈ Gal L := eg ▸ hab a ha b hb
      have := mul_mem (CharactersWithLocalConditions.Gal_anti hLM (hg2 (s m)) : φ (s m) * g ∈ Gal L) (inv_mem h0)
      simp only [mul_inv_cancel_right] at this
      exact this
    have hL' : h⁻¹ * g' * h ∈ Gal L := by
      have := CharactersWithLocalConditions.nf (⊥ : Fld)
      obtain ⟨j, i, hi, n, hn, e⟩ := CharactersWithLocalConditions.cyc (M (s m)) bot_le (hF0 (s m)) (AutomorphyLiftingStatement.Gal_bot _) hd
      rw [e]
      exact mul_mem (mul_mem (pow_mem hφL j) (CharactersWithLocalConditions.Gal_anti hLM (hI _ hi.1))) (CharactersWithLocalConditions.Gal_anti hLM hn)
    have hd' : h⁻¹ * g' * h ∈ Gal K := mul_mem (mul_mem (inv_mem hh) hg'.2) hh
    have := mul_mem (hab h hh _ hd') hL'
    simpa [mul_assoc] using this
  · rw [tendsto_def]
    intro U hU
    have c : ContinuousAt (fun x : AbsGaloisRat => x * g) 1 := by fun_prop
    have := c.tendsto (by rwa [one_mul])
    obtain ⟨N, hN, hNU⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
    filter_upwards [hs.tendsto_atTop.eventually (exh N hN)] with m hm
    have h2 : (φ (s m))⁻¹ * g⁻¹ ∈ Gal N := by
      have h3 := (gM (s m)).2 (φ (s m))⁻¹ (AutomorphyLiftingStatement.Gal_bot _) _ (inv_mem (hg2 (s m)))
      refine CharactersWithLocalConditions.Gal_anti hm ?_
      simpa [mul_assoc] using h3
    have := hNU h2
    simpa using this

end ArtinGaloisProofs.F8E_null

namespace ArtinGalois.Fam
theorem null_ex_holds : Null_ex := fun p _ K _ =>
  ⟨fun ρ w P f hρ hw hf => ArtinGaloisProofs.F8E_null.part1 p K ρ w P f hρ hw hf,
    fun a ha b hb => ArtinGaloisProofs.F8E_null.part2 K a ha b hb⟩
end ArtinGalois.Fam
