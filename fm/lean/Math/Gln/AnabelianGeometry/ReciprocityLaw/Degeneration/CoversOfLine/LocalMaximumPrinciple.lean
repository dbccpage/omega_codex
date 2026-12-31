import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.MaximumPrinciple

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Connected
open Polynomial IntermediateField Domination

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t z : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω]

theorem isAlgebraic (ht : Transcendental K t) (hz : Transcendental K z) :
    Algebra.IsAlgebraic K⟮z⟯ Ω := by
  have h (y : Ω) := IntermediateField.isAlgebraic_adjoin_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) y)
  refine ⟨fun y => IntermediateField.isAlgebraic_adjoin_iff.2 ((h y).adjoin_of_forall_isAlgebraic ?_)⟩
  rintro _ ⟨rfl, -⟩
  exact (h z).adjoin_singleton ht hz

theorem exists_residue [IsAlgClosed K] (ht : Transcendental K t) {W : ValuationSubring Ω}
    (hW : IsPlace K W) (hz : z ∈ W) : ∃ c, W.valuation (z - algebraMap K Ω c) < 1 := by
  by_cases h : ∃ c, z = algebraMap K Ω c
  · exact h.imp fun c e => by simp [e]
  · exact exists_value (isAlgebraic ht (transcendental_iff_ne.2 (not_exists.1 h))) hW hz

end

variable {q : ℕ} [Fact q.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl q) Ω] {t z f : Ω}
  {V V' R W : ValuationSubring Ω}

theorem lt_one_iff_of_value (hV : Extends q V) (h : V ≤ W) {c : PadicAlgCl q}
    (hc : W.valuation (f - algebraMap _ Ω c) < 1) : V.valuation f < 1 ↔ ‖c‖ < 1 := by
  have small := valuation_lt_one_of_le h hc
  rw [← hV.lt_one]
  exact ⟨fun k => by simpa using V.valuation.map_sub_lt k small,
    fun k => by simpa using V.valuation.map_add_lt small k⟩

theorem extends_or (hV : Extends q V) (h : V ≤ R) :
    Extends q R ∨ ∀ c : PadicAlgCl q, algebraMap _ Ω c ∈ R := by
  refine or_iff_not_imp_right.2 fun H c => ⟨fun hc => le_of_not_gt fun k => H fun d => ?_,
    fun hc => h ((hV c).2 hc)⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖d‖ k
  refine R.mem_of_valuation_le_one _
    ((valuation_le_of_le h (hV.le_iff.2 (hn.le.trans (norm_pow c n).ge))).trans ?_)
  rw [R.valuation_le_one_iff, map_pow]
  exact pow_mem hc n

theorem isGauss_isEnd (hV : Extends q V) (hR : Extends q R) (h : V ≤ R) (hVz : V.valuation z < 1)
    (hRz : 1 ≤ R.valuation z) : IsGauss q z R ∧ IsEnd q z V := by
  have hz := ((R.valuation_le_one_iff z).2 (h (V.nonunits_subset hVz))).antisymm hRz
  have lt (c : PadicAlgCl q) (hc : ‖c‖ < 1) := (hR.lt_one.2 hc).trans_le hRz
  refine ⟨⟨hR, fun c hc => ?_⟩, hV, hVz, fun c hc => valuation_lt_of_le h (lt c hc)⟩
  refine (R.valuation.map_sub_le hz.le ((R.valuation_le_one_iff _).2 ((hR c).2 hc))).eq_of_not_lt
    fun k => k.ne ?_
  rw [R.valuation.map_sub_eq_of_lt_left (lt c ((lt_one_iff_of_value hV h k).1 hVz)), hz]

variable (q) in
def bounded (z : Ω) : Subring Ω where
  carrier := {f | IsBounded q z f}
  zero_mem' V _ _ := V.zero_mem
  one_mem' V _ _ := V.one_mem
  add_mem' hf hg V h k := add_mem (hf V h k) (hg V h k)
  mul_mem' hf hg V h k := mul_mem (hf V h k) (hg V h k)
  neg_mem' hf V h k := neg_mem (hf V h k)

theorem lt_one_of_sameCentre (h : SameCentre q z V V') (hz : V.valuation z < 1) : V'.valuation z < 1 :=
  (h z fun X _ k => X.nonunits_subset k).1 hz

theorem local_maximum [Algebra.IsAlgebraic (PadicAlgCl q)⟮z⟯ Ω] (hz : Transcendental (PadicAlgCl q) z)
    (hV : Extends q V) (hVz : V.valuation z < 1)
    (ends : ∀ V' R, IsEnd q z V' → SameCentre q z V V' → IsGauss q z R → V' ≤ R → f ∈ R)
    (points : ∀ V' W, Extends q V' → SameCentre q z V V' → IsPlace (PadicAlgCl q) W → V' ≤ W → f ∈ W) :
    f ∈ V ∧ ∀ V', Extends q V' → SameCentre q z V V' → (V.valuation f < 1 ↔ V'.valuation f < 1) := by
  have centre {V' : ValuationSubring Ω}
      (h : ∀ a ∈ bounded q z, a ∈ V' ∧ (V.valuation a < 1 ↔ V'.valuation a < 1)) :
      Extends q V' ∧ SameCentre q z V V' :=
    ⟨.of_mem (fun c hc => (h _ fun X hX _ => (hX c).2 hc).1)
      fun c hc => (h _ fun X hX _ => (hX c).2 hc.le).2.1 (hV.lt_one.2 hc), fun a ha => (h a ha).2⟩
  have generic {X V' : ValuationSubring Ω} (h : Extends q V' ∧ SameCentre q z V V') (le : V' ≤ X)
      (hX : ∀ c : PadicAlgCl q, algebraMap _ Ω c ∈ X) : f ∈ X :=
    (em (X = ⊤)).elim (fun e => e ▸ trivial) fun e => points V' X h.1 h.2 ⟨e, hX⟩ le
  obtain ⟨a, ha, hVa, Ha⟩ := exists_denominator (bounded q z) (Set.range (algebraMap (PadicAlgCl q) Ω))
    (fun _ h => h V hV hVz) fun X V' le hX h => generic (centre h) le fun c => hX ⟨c, rfl⟩
  obtain ⟨b, hb, hVb, Hb⟩ := exists_denominator (bounded q z) {z⁻¹} (f := f) (fun _ h => h V hV hVz)
    fun X V' le hX h => by
      obtain ⟨hV', same⟩ := centre h
      refine (extends_or hV' le).elim (fun hR => ?_) (generic (centre h) le)
      obtain ⟨hR, hE⟩ := isGauss_isEnd hV' hR le (lt_one_of_sameCentre same hVz) <| le_of_not_gt fun k =>
        ((lt_one_iff X).1 k).resolve_left (fun e => hz (e ▸ isAlgebraic_zero)) (hX rfl)
      exact ends V' X hE same hR le
  have key : IsBounded q z (a * b * f) := by
    refine maximumPrinciple q Ω z _ hz ‹_› (fun R hR => ?_) fun c W hc hW => ?_
    · obtain ⟨V', le, hV'⟩ := hR.exists_isEnd
      have mem (x) (hx : x ∈ bounded q z) : x ∈ R := le (hx V' hV'.constants hV'.lt_one)
      rw [mul_assoc]
      exact mul_mem (mem a ha) (Hb R mem
        (Set.singleton_subset_iff.2 (inv_mem_of_unit hR.eq_one)))
    · obtain ⟨V', le, hV'⟩ := exists_extends_le hW.isPlace
      have mem (x) (hx : x ∈ bounded q z) : x ∈ W :=
        le (hx V' hV' ((lt_one_iff_of_value hV' le hW.lt_one).2 hc))
      rw [mul_right_comm]
      exact mul_mem (Ha W mem (Set.range_subset_iff.2 hW.isPlace.2)) (mem b hb)
  have hab : IsBounded q z (a * b) := mul_mem ha hb
  have unit : V.valuation (a * b) = 1 := by simp [hVa, hVb]
  generalize a * b = d at key hab unit
  refine ⟨by simpa [ne_zero_of_unit unit] using mul_mem (inv_mem_of_unit unit) (key V hV hVz),
    fun V' hV' same => ?_⟩
  have unit' := ((V'.valuation_le_one_iff d).2 (hab V' hV' (lt_one_of_sameCentre same hVz))).eq_of_not_lt
    fun k => ((same d hab).2 k).ne unit
  simpa [unit, unit'] using same _ key

theorem exists_zero [Algebra.IsAlgebraic (PadicAlgCl q)⟮t⟯ Ω] (ht : Transcendental (PadicAlgCl q) t)
    (hV : Extends q V) (hVt : V.valuation t < 1) :
    ∃ W V₀, HasValue q t 0 W ∧ V₀ ≤ W ∧ Extends q V₀ ∧ SameCentre q t V V₀ := by
  by_contra H
  refine ((lt_one_iff V).1 hVt).resolve_left (fun e => ht (e ▸ isAlgebraic_zero)) (local_maximum ht hV hVt
    (fun _ R _ _ hR _ => inv_mem_of_unit hR.eq_one)
    fun V₀ W h₀ same hW le => by_contra fun k => H ⟨W, V₀, ⟨hW, ?_⟩, le, h₀, same⟩).1
  simpa using (lt_one_iff W).2 (.inr k)

theorem lt_one_of_no_pole (hR : Extends q R) (hf : ∀ V < R, Extends q V → f ∈ V) (hV : Extends q V)
    (le : V ≤ R) (h : V.valuation f < 1) : R.valuation f < 1 := by
  by_contra! H
  have hG := (isGauss_isEnd hV hR le h H).1
  obtain ⟨V', le', hV'⟩ := hG.inv.exists_isEnd
  have pole := (V'.inv_mem_nonunits_iff.1 hV'.lt_one).resolve_left hG.ne_zero
  exact pole (hf V' (le'.lt_of_ne fun e => pole (e ▸ le (V.nonunits_subset h))) hV'.constants)

theorem isGauss_of_isEnd [Algebra.IsAlgebraic (PadicAlgCl q)⟮t⟯ Ω] (hR : IsGauss q t R)
    (hV : IsEnd q z V) (le : V ≤ R) : IsGauss q z R := by
  refine (isGauss_isEnd hV.constants hR.constants le hV.lt_one (le_of_not_gt fun h => ?_)).1
  obtain ⟨c, hc⟩ := hR.exists_valuation_eq (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  have hd : ‖d‖ < 1 := by
    have := hR.constants.lt_one.1 (hc ▸ h)
    rw [norm_mul] at this
    nlinarith
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 (by rintro rfl; simp [hV.ne_zero] at hc)
  have := hR.constants.le_iff.1 (hc ▸ valuation_le_of_le le (hV.lt d hd).le)
  rw [norm_mul] at this
  nlinarith

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Connected
