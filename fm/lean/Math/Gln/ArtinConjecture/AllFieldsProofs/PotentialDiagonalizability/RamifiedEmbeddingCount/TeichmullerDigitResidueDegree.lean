import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DegreesDigitsReciprocityWeil
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RamifiedEmbeddingCount
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem digit_mem {X : PadicCoeffField p} [FiniteDimensional ℚ_[p] X] (U : ArtinSoluble.C.Rec.Unif p X) {t : X} (ht : t ^ p ^ U.f = t) :
    (t : Qp p) ∈ ArtinSoluble.L.Blk.digits p :=
  ⟨U.f, U.f_pos, by
    have h := congrArg (fun x : X => (x : Qp p)) ht
    simpa using h⟩

theorem fix_digit {X : PadicCoeffField p} [FiniteDimensional ℚ_[p] X] (U : ArtinSoluble.C.Rec.Unif p X) {x : Qp p} (hx : x ∈ X)
    (hd : x ∈ ArtinSoluble.L.Blk.digits p) : x ^ p ^ U.f = x := by
  obtain ⟨t, ⟨ht, hl⟩, -⟩ := U.existsUnique_digit (a := ⟨x, hx⟩) (ArtinSoluble.L.Blk.WeilDegreesDigits.digit_le hd)
  have e : (t : Qp p) = x := by
    refine ArtinSoluble.L.Blk.WeilDegreesDigits.digit_eq (digit_mem U ht) hd ?_
    rw [norm_sub_rev]
    exact hl
  have h := congrArg (fun y : X => (y : Qp p)) ht
  simp only [IntermediateField.coe_pow] at h
  rw [← e]
  exact h

theorem dvd_f_of_le {X Y : PadicCoeffField p} [FiniteDimensional ℚ_[p] X] [FiniteDimensional ℚ_[p] Y] (h : X ≤ Y)
    (U : ArtinSoluble.C.Rec.Unif p X) (V : ArtinSoluble.C.Rec.Unif p Y) : U.f ∣ V.f := by
  have hm := ArtinSoluble.C.Rec.Leg.CoverConjugation.modEq_of_digits U (a := V.f) (b := 0) (fun t ht => by
    apply Subtype.ext
    have := fix_digit V (h t.2) (digit_mem U ht)
    simpa using this)
  exact Nat.modEq_zero_iff_dvd.1 hm

theorem dvd_f_of_res {X Y : PadicCoeffField p} [FiniteDimensional ℚ_[p] X] [FiniteDimensional ℚ_[p] Y]
    (hres : ∀ a : OE Y, ∃ b ∈ X, ‖b‖ ≤ 1 ∧ ‖(a : Qp p) - b‖ < 1)
    (U : ArtinSoluble.C.Rec.Unif p X) (V : ArtinSoluble.C.Rec.Unif p Y) : V.f ∣ U.f := by
  have hm := ArtinSoluble.C.Rec.Leg.CoverConjugation.modEq_of_digits V (a := U.f) (b := 0) (fun t ht => by
    have hdt := digit_mem V ht
    obtain ⟨b, hbX, hb1, hbl⟩ := hres ⟨(t : Qp p), t.2, ArtinSoluble.L.Blk.WeilDegreesDigits.digit_le hdt⟩
    obtain ⟨s, ⟨hs, hsl⟩, -⟩ := U.existsUnique_digit (a := ⟨b, hbX⟩) hb1
    have e : (t : Qp p) = s := by
      refine ArtinSoluble.L.Blk.WeilDegreesDigits.digit_eq hdt (digit_mem U hs) ?_
      have h1 : ‖(b : Qp p) - (s : Qp p)‖ < 1 := hsl
      have h2 : ‖(t : Qp p) - b‖ < 1 := hbl
      rw [← sub_add_sub_cancel (t : Qp p) b (s : Qp p)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h1)
    apply Subtype.ext
    have := congrArg (fun y : X => (y : Qp p)) hs
    simp only [IntermediateField.coe_pow] at this
    simp only [IntermediateField.coe_pow, pow_zero, pow_one]
    rw [e]
    exact this)
  exact Nat.modEq_zero_iff_dvd.1 hm

theorem f_eq_of_res {X Y : PadicCoeffField p} [FiniteDimensional ℚ_[p] X] [FiniteDimensional ℚ_[p] Y] (h : X ≤ Y)
    (hres : ∀ a : OE Y, ∃ b ∈ X, ‖b‖ ≤ 1 ∧ ‖(a : Qp p) - b‖ < 1)
    (U : ArtinSoluble.C.Rec.Unif p X) (V : ArtinSoluble.C.Rec.Unif p Y) : U.f = V.f :=
  Nat.dvd_antisymm (dvd_f_of_le h U V) (dvd_f_of_res hres U V)

theorem dvd_of_hasDeg {X : PadicCoeffField p} [FiniteDimensional ℚ_[p] X] (U : ArtinSoluble.C.Rec.Unif p X) {s : Γ p}
    (hs : s ∈ X.fixingSubgroup) {n : ℕ} (hd : ArtinSoluble.L.HasDeg s n) : U.f ∣ n := by
  have hm := ArtinSoluble.C.Rec.Leg.CoverConjugation.modEq_of_digits U (a := n) (b := 0) (fun t ht => by
    have hdt := digit_mem U ht
    have hst : s (t : Qp p) = t := (IntermediateField.mem_fixingSubgroup_iff X s).1 hs _ t.2
    have hl := hd (t : Qp p) (ArtinSoluble.L.Blk.WeilDegreesDigits.digit_le hdt)
    rw [hst] at hl
    have e := ArtinSoluble.L.Blk.WeilDegreesDigits.digit_eq (ArtinSoluble.L.Blk.WeilDegreesDigits.digit_pow hdt (p ^ n)) hdt hl
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, pow_zero, pow_one]
    exact e)
  exact Nat.modEq_zero_iff_dvd.1 hm

theorem resDeg_eq (X : PadicCoeffField p) [FiniteDimensional ℚ_[p] X] (U : ArtinSoluble.C.Rec.Unif p X) :
    ArtinAllFields.EF.EveryFieldAutomorphy.resDeg X = U.f := by
  have hnorm : ‖((Units.mk0 U.π U.ne : Xˣ) : X)‖ ^ Module.finrank ℚ_[p] X = ‖(p : ℚ_[p])‖ ^ U.f := by
    have h := U.norm_pow
    rw [Padic.norm_p, inv_pow, Units.val_mk0]
    exact eq_inv_of_mul_eq_one_left h
  have hdeg := ArtinSoluble.L.hasDeg_artinMap (K := X) hnorm
  have hmem : U.f ∈ {f | 0 < f ∧ ∃ s ∈ IntermediateField.fixingSubgroup X, ArtinSoluble.L.HasDeg s f} :=
    ⟨U.f_pos, _, (ArtinSoluble.L.art X (Units.mk0 U.π U.ne)).2, hdeg⟩
  unfold ArtinAllFields.EF.EveryFieldAutomorphy.resDeg
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro n ⟨hn, s, hs, hd⟩
  exact Nat.le_of_dvd hn (dvd_of_hasDeg U hs hd)

theorem card_quot {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ϖ : OE E} (hϖ : IsUnif E (ϖ : Qp p))
    (U : ArtinSoluble.C.Rec.Unif p E) : Nat.card (OE E ⧸ Ideal.span {ϖ}) = p ^ U.f := by
  rw [← U.card_digits]
  symm
  let g : {t : E // t ^ p ^ U.f = t} → OE E ⧸ Ideal.span {ϖ} := fun t =>
    Ideal.Quotient.mk _ ⟨(t.1 : Qp p), t.1.2, ArtinSoluble.L.Blk.WeilDegreesDigits.digit_le (digit_mem U t.2)⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨fun t₁ t₂ h => ?_, fun a => ?_⟩)
  · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PadicHodge.O.u_dvd hϖ] at h
    apply Subtype.ext
    apply Subtype.ext
    exact ArtinSoluble.L.Blk.WeilDegreesDigits.digit_eq (digit_mem U t₁.2) (digit_mem U t₂.2) h
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ha : (a : Qp p) ∈ E ∧ ‖(a : Qp p)‖ ≤ 1 := a.2
    obtain ⟨t, ⟨ht, hl⟩, -⟩ := U.existsUnique_digit (a := ⟨(a : Qp p), ha.1⟩) ha.2
    refine ⟨⟨t, ht⟩, ?_⟩
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ a
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PadicHodge.O.u_dvd hϖ]
    show ‖(t : Qp p) - (a : Qp p)‖ < 1
    rw [norm_sub_rev]
    exact hl

theorem card_mod (f d r : ℕ) (hf : 0 < f) (hr : r < f) :
    Nat.card {i : Fin (f * d) // (i : ℕ) % f = r} = d := by
  have e : {i : Fin (f * d) // (i : ℕ) % f = r} ≃ Fin d :=
    { toFun := fun i => ⟨(i.1 : ℕ) / f, Nat.div_lt_of_lt_mul i.1.2⟩
      invFun := fun k => ⟨⟨r + f * (k : ℕ), by
          have h2 : f * (k : ℕ) + f ≤ f * d := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left f k.2
          omega⟩, by
          show (r + f * (k : ℕ)) % f = r
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply Fin.ext
        show r + f * ((i.1 : ℕ) / f) = i.1
        have := Nat.mod_add_div (i.1 : ℕ) f
        rw [i.2] at this
        exact this
      right_inv := fun k => by
        apply Fin.ext
        show (r + f * (k : ℕ)) / f = k
        rw [Nat.add_mul_div_left r (k : ℕ) hf, Nat.div_eq_of_lt hr, zero_add] }
  exact (Nat.card_congr e).trans (Nat.card_fin d)

theorem card_components_fibre {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hEE : E ≤ E')
    {ϖ : OE E} {ϖ' : OE E'} (hϖ : IsUnif E (ϖ : Qp p)) (hϖ' : IsUnif E' (ϖ' : Qp p)) {f d : ℕ} (hf : 0 < f)
    (hc : Nat.card (OE E ⧸ Ideal.span {ϖ}) = p ^ f) (hc' : Nat.card (OE E' ⧸ Ideal.span {ϖ'}) = p ^ (f * d))
    (ψ : SpecialFibreComponents E) : Nat.card {ψ' : SpecialFibreComponents E' // ψ'.comp (inc hEE) = ψ} = d := by
  let j' : SpecialFibreComponents E' := PadicHodge.O.jS E'.val
  let j : SpecialFibreComponents E := j'.comp (inc hEE)
  have Jq : ∀ (χ : SpecialFibreComponents E) a, χ a ^ p ^ f = χ a := fun χ a => (LocalCoefficients.Gal.J_q hϖ hc χ a).symm
  have Jq' : ∀ (χ : SpecialFibreComponents E') a, χ a ^ p ^ (f * d) = χ a := fun χ a => (LocalCoefficients.Gal.J_q hϖ' hc' χ a).symm
  obtain ⟨r, hr, hru⟩ := LocalCoefficients.Gal.orbit hϖ hc j ψ
  have hidx : ∀ ψ' : SpecialFibreComponents E', ∃ i : Fin (f * d), ∀ a, ψ' a = j' a ^ p ^ (i : ℕ) := fun ψ' =>
    (LocalCoefficients.Gal.orbit hϖ' hc' j' ψ').exists
  let idx : SpecialFibreComponents E' → Fin (f * d) := fun ψ' => (hidx ψ').choose
  have hidx' : ∀ ψ' a, ψ' a = j' a ^ p ^ (idx ψ' : ℕ) := fun ψ' => (hidx ψ').choose_spec
  have hres : ∀ (i : ℕ) (a : OE E), j' (inc hEE a) ^ p ^ i = j a ^ p ^ (i % f) := fun i a => by
    rw [ArtinSoluble.C.Rec.Leg.CoverConjugation.pow_mod_digit (Jq j a) i]
    rfl
  have hmod : ∀ ψ' : SpecialFibreComponents E', ψ'.comp (inc hEE) = ψ → (idx ψ' : ℕ) % f = r := fun ψ' h => by
    have hu := hru ⟨(idx ψ' : ℕ) % f, Nat.mod_lt _ hf⟩ (fun a => by
      rw [← h, AlgHom.comp_apply, hidx' ψ' (inc hEE a), hres])
    rw [← hu]
  have hshift : ∀ i : ℕ, i ≤ f * d → ∃ χ : SpecialFibreComponents E', ∀ a, χ a = j' a ^ p ^ i := fun i hi => by
    obtain ⟨χ, hχ⟩ := LocalCoefficients.Gal.ex_prev j' (f * d - i)
    refine ⟨χ, fun a => ?_⟩
    rw [hχ a, ← pow_mul, ← pow_add, Nat.sub_add_cancel hi, Jq' χ a]
  rw [← card_mod f d r hf r.2]
  refine Nat.card_congr (Equiv.ofBijective (fun ψ' => ⟨idx ψ'.1, hmod ψ'.1 ψ'.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ h
    have e : idx ψ₁ = idx ψ₂ := congrArg Subtype.val h
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    rw [hidx' ψ₁ a, hidx' ψ₂ a, e]
  · rintro ⟨i, hi⟩
    obtain ⟨χ, hχ⟩ := hshift i i.2.le
    have hχψ : χ.comp (inc hEE) = ψ := by
      apply AlgHom.ext
      intro a
      rw [AlgHom.comp_apply, hχ, hres, hi, hr a]
    refine ⟨⟨χ, hχψ⟩, ?_⟩
    apply Subtype.ext
    exact (LocalCoefficients.Gal.orbit hϖ' hc' j' χ).unique (hidx' χ) hχ

end ArtinAllFieldsProofs.RamifiedEmbeddingCount
