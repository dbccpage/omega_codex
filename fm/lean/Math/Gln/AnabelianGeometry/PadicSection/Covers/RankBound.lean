import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.PadicSection.Covers.Canonical

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms AbsoluteGrothendieck.ClassGroupPTorsion.C Multiplicative

namespace RankBound
variable {p : ℕ} [Fact p.Prime] {κ R : Type} [Field κ] [IsAlgClosed κ] [Field R] [Algebra κ R]

section FreeAction
variable {Q : Type} [Group Q] [Fintype Q] {act : Q →* R ≃ₐ[κ] R} {P : ValuationSubring R}
  (hR : IsCurve κ R) (hact : ActsFreely act) (hP : IsPlace κ P)
include hR hact hP

theorem exists_trace_unit : ∃ θ, (∀ q, act q θ ∈ P) ∧ P.valuation (∑ q, act q θ) = 1 := by
  classical
  obtain ⟨_, _, _, -⟩ := coordinateStep κ R hR
  let V (q : Q) : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ R := ⟨P.comap (act q : R →+* R),
    fun c => by simpa using hP.mem c, fun h => hP.ne (eq_top_iff.2 fun a _ => by
      simpa using h.ge (ValuationSubring.mem_top ((act q).symm a)))⟩
  have hV (q : Q) : (V q).1 = P ↔ q = 1 :=
    ⟨fun h => hact q P hP (SetLike.ext_iff.1 h), by rintro rfl; ext; simp [V]⟩
  obtain ⟨θ, hθ⟩ := approx (Finset.univ.image V) (fun W => if W.1 = P then 1 else 0) fun _ => 1
  have hnear (q : Q) : (act q θ - if q = 1 then 1 else 0) ∈ P.nonunits := by
    have h := (val_lt_one_iff _ _).2 (.inr (hθ (V q) (by simp)).2.ge)
    simp only [hV] at h
    rw [show (act q θ - if q = 1 then 1 else 0) = act q (θ - if q = 1 then 1 else 0) by simp,
      P.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀]
    exact (V q).1.mem_nonunits_iff_or.1 h
  refine ⟨θ, fun q => ?_, ?_⟩
  · simpa using add_mem (P.nonunits_subset (hnear q))
      (show (if q = 1 then 1 else 0) ∈ P by split_ifs <;> simp)
  · simpa using P.valuation.map_one_add_of_lt
      (P.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun q _ => hnear q)

theorem exists_apply_eq_add (c : Q → ℕ) (hc : ∀ q r, (c (q * r) : R) = c q + c r) :
    ∃ y ∈ P, ∀ q, act q y = y + c q := by
  obtain ⟨θ, hθ, hT⟩ := exists_trace_unit hR hact hP
  have hT0 : ∑ q, act q θ ≠ 0 := fun h => by simp [h] at hT
  refine ⟨-(∑ q, c q * act q θ) * (∑ q, act q θ)⁻¹,
    mul_mem (neg_mem (sum_mem fun q _ => mul_mem (natCast_mem P _) (hθ q)))
      (P.mem_of_valuation_le_one _ (by simp [hT])), fun q => ?_⟩
  have h₁ : ∑ r, act q (act r θ) = ∑ r, act r θ := by
    simpa using Equiv.sum_comp (Equiv.mulLeft q) (act · θ)
  have h₂ : c q * ∑ r, act r θ + ∑ r, c r * act q (act r θ) = ∑ r, c r * act r θ := by
    simpa [hc, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h₁] using
      Equiv.sum_comp (Equiv.mulLeft q) fun r => c r * act r θ
  simp only [map_mul, map_neg, map_inv₀, map_sum, map_natCast, h₁]
  rw [← h₂]
  field_simp
  ring

end FreeAction

theorem pRankAtLeast_of_actsFreely [CharP κ p] {n : ℕ} (κ₀ : Type) {R₀ : Type} [Field κ₀] [Field R₀]
    [Algebra κ₀ R₀] {act : Multiplicative (Fin n → ZMod p) →* R ≃ₐ[κ] R} (hR : IsCurve κ R)
    (hact : ActsFreely act) (hκ : ∀ (P : ValuationSubring R) c, algebraMap κ R c ∈ P) (ψ : R₀ →+* R)
    (hfix : ∀ q a, act q (ψ a) = ψ a) (hψ : ∀ a, (∀ q, act q a = a) → ∃ b, ψ b = a) :
    PRankAtLeast p κ₀ R₀ n := by
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  have hpow (m : ℕ) : (m : R) ^ p = m := map_natCast (frobenius R p) m
  have solve {P : ValuationSubring R} (hP : P ≠ ⊤) (i : Fin n) :=
    exists_apply_eq_add hR hact ⟨hP, hκ P⟩ (fun q => (q.toAdd i).val) fun q r => by simp
  obtain ⟨V⟩ : Nonempty (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ R) := by
    obtain ⟨_, _, _, -⟩ := coordinateStep κ R hR
    exact exists_place
  choose y _ hy using solve V.2.2
  choose a ha using fun i => hψ (y i ^ p - y i) fun q => by
    rw [map_sub, map_pow, hy, add_pow_char, hpow, add_sub_add_right_eq_sub]
  refine ⟨a, fun i P₀ hP₀ => ?_, fun c ⟨h, hh⟩ i => ?_⟩
  · obtain ⟨P, hle, hloc⟩ := exists_factor_valuationRing (ψ.comp P₀.subtype)
    have hP (b : R₀) (hb : ψ b ∈ P) : b ∈ P₀ := by
      obtain rfl | h0 := eq_or_ne b 0
      · exact zero_mem _
      refine (P₀.mem_or_inv_mem b).elim id fun hinv => P₀.mem_of_valuation_le_one _ (le_of_eq ?_)
      simpa using (P₀.valuation_eq_one_iff _).1 (hloc.1 ⟨_, hinv⟩
        (isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext
          (show ψ b⁻¹ * ψ b = 1 by rw [← map_mul, inv_mul_cancel₀ h0, map_one])⟩))
    obtain ⟨z, hzP, hz⟩ := solve (P := P)
      (fun h => hP₀.ne (eq_top_iff.2 fun b _ => hP b (h.ge trivial))) i
    obtain ⟨h, hh⟩ := hψ (y i - z) fun q => by rw [map_sub, hy, hz, add_sub_add_right_eq_sub]
    refine ⟨h, hP _ ?_⟩
    convert sub_mem (pow_mem hzP p) hzP using 1
    rw [map_sub, map_sub, map_pow, ha, hh, sub_pow_char]
    ring
  · have hprime : (∑ j, c j * y j - ψ h) ^ p = ∑ j, c j * y j - ψ h := by
      have := congrArg ψ hh
      simp only [map_sum, map_mul, map_natCast, ha, map_sub, map_pow, mul_sub,
        Finset.sum_sub_distrib] at this
      simp only [sub_pow_char, sum_pow_char, mul_pow, hpow]
      linear_combination this
    obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p R).1 ((Subfield.mem_bot_iff_pow_eq_self R p).2 hprime)
    have := map_intCast (act (ofAdd (Pi.single i 1))) m
    rw [← CharP.cast_eq_zero_iff R p]
    simpa [hm, hy, hfix, mul_add, Finset.sum_add_distrib, Pi.single_apply, apply_ite ZMod.val,
      ZMod.val_one] using this

variable (p) in
theorem primeClosure_mem [CharP (primeClosure R) p] (P : ValuationSubring R) (c : primeClosure R) :
    c.1 ∈ P := by
  have : CharP R p := charP_of_injective_algebraMap (algebraMap (primeClosure R) R).injective p
  have hbot (a : (⊥ : Subfield R)) : algebraMap _ R a ∈ P := by
    obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p R).1 a.2
    exact Set.mem_of_eq_of_mem hm.symm (intCast_mem P m)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((mem_algebraicClosure_iff'.1 c.2).map_of_comp_eq
    ((algebraMap _ R).codRestrict P hbot) (.id R) rfl)
  exact Set.mem_of_eq_of_mem ha.symm a.2

theorem exists_ringHom_reduce {X : Curve p} {B Y : X.Cover} (h : B ≤ Y) (v : ValuationSubring X.Ω) :
    ∃ ψ : SpecialFibre X B v →+* SpecialFibre X Y v,
      ∀ f ∈ B ⊔ X.geometric, f ∈ v → ψ (reduce X B v f) = reduce X Y v f := by
  have hle := sup_le_sup_right h X.geometric
  let ι : integers X B v →+* integers X Y v :=
    (IntermediateField.inclusion hle).toRingHom.restrict _ _ fun _ => id
  refine ⟨Ideal.Quotient.lift _ ((residue _).comp ι) fun f hf => ?_, fun f hf hv => ?_⟩
  · rw [← residue_eq_zero_iff, ← reduce_coe, reduce_eq_zero_iff f.1.2 f.2] at hf
    exact (reduce_coe (ι f)).symm.trans ((reduce_eq_zero_iff (hle f.1.2) f.2).2 hf)
  · rw [reduce_eq hf hv, reduce_eq (hle hf) hv]
    rfl

theorem exists_surjective_succ {G : Type} [Group G] {n : ℕ} {ρ : G →* Multiplicative (Fin n → ZMod p)}
    (hρ : Function.Surjective ρ) {χ : G →* Multiplicative (ZMod p)} {σ : G} (h : ρ σ = 1)
    (hχ : χ σ ≠ 1) : ∃ ρ' : G →* Multiplicative (Fin (n + 1) → ZMod p),
      Function.Surjective ρ' ∧ ∀ τ, χ.prod ρ τ = 1 → ρ' τ = 1 := by
  let e := (MulEquiv.prodMultiplicative _ _).symm.trans
    (Fin.consLinearEquiv (ZMod p) fun _ : Fin (n + 1) => ZMod p).toAddEquiv.toMultiplicative
  refine ⟨e.toMonoidHom.comp (χ.prod ρ), e.surjective.comp fun ⟨a, b⟩ => ?_,
    fun τ hτ => by rw [MonoidHom.comp_apply, hτ, map_one]⟩
  obtain ⟨τ, rfl⟩ := hρ b
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (mem_zpowers_of_prime_card (p := p) (g' := a / χ τ) (by simp) hχ)
  exact ⟨σ ^ m * τ, by simp [h, hm]⟩

end RankBound
open RankBound

theorem rankBoundStep_of (good : GoodAtStep) (deck : DeckActionStep) (hasseWitt : HasseWittStep) :
    RankBoundStep := by
  intro p _ X v B n χ hB hsurj hχ
  obtain ⟨_, _, g, -, hg⟩ := good p X v B hB
  obtain ⟨Y, hY⟩ := hχ.exists_isCoverOf hg.isEtale
  obtain ⟨hsmooth, act, hfree, hact, hfix⟩ := deck p X v B Y _ χ hB hχ hY hsurj
  obtain ⟨_, _, g', -, hg'⟩ := good p X v Y hsmooth
  obtain ⟨ψ, hψ⟩ := exists_ringHom_reduce hY.le v
  rw [hg.genus_eq, ← hg.genusAt_eq]
  refine hasseWitt p _ _ n hg.isCurve
    (pRankAtLeast_of_actsFreely _ hg'.isCurve hfree (primeClosure_mem p) ψ (fun q a => ?_) fun a ha => ?_)
  · obtain ⟨σ, rfl⟩ := hsurj q
    obtain ⟨f, hf, hv, rfl⟩ := reduce_surjective a
    rw [hψ f hf hv, hact, Curve.mem_iff_forall_fixed.1 hf _ σ.2]
  · obtain ⟨f, hf, hv, rfl⟩ := hfix a ha
    exact ⟨_, hψ f hf hv⟩

theorem finitenessStep_of (good : GoodAtStep) (rank : RankBoundStep) : FinitenessStep := by
  intro p _ X v B hB
  by_contra! h
  have hall (n : ℕ) : ∃ ρ : geometricGroup X B →* Multiplicative (Fin n → ZMod p),
      Function.Surjective ρ ∧ IsUnramified v ρ := by
    induction n with
    | zero =>
      exact ⟨1, Function.surjective_to_subsingleton _, ⟨⊥, X.isEtale_bot, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨ρ, hsurj, hρ⟩ := ih
      obtain ⟨Z, hZ, hker⟩ := hρ.etale
      obtain ⟨χ, hχ, σ, hσ, hne⟩ := h Z hZ
      obtain ⟨ρ', hsurj', hρ'⟩ := exists_surjective_succ hsurj (hker σ hσ) hne
      exact ⟨ρ', hsurj', (hχ.prod hρ).mono hρ'⟩
  obtain ⟨-, -, g, -, hg⟩ := good p X v B hB
  obtain ⟨ρ, hsurj, hρ⟩ := hall (g + 1)
  exact g.not_succ_le_self (Nat.cast_le.1 ((rank p X v B _ ρ hB hsurj hρ).trans hg.genus_eq.le))

end MainClauses.AnabelianReciprocity.PadicSection.Covers
