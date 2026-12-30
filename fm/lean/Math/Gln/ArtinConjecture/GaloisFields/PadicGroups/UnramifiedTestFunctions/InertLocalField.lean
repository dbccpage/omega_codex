import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnramifiedVector
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem galois (G : Glob F k) : IsGalois F k ∧ Module.finrank F k = 2 := by
  have h2 : orderOf G.c.σ = 2 := by
    refine orderOf_eq_prime ?_ G.c.ne
    rw [pow_two]; exact AlgEquiv.ext G.c.inv
  have hb : IntermediateField.fixedField (Subgroup.zpowers G.c.σ) = ⊥ := by
    refine le_antisymm (fun a ha => ?_) bot_le
    exact IntermediateField.mem_bot.2 ((G.c.fix a).1 (ha ⟨G.c.σ, Subgroup.mem_zpowers _⟩))
  have := IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers G.c.σ)
  rw [hb, IntermediateField.finrank_bot', Nat.card_zpowers, h2] at this
  refine ⟨?_, this⟩
  refine IsGalois.of_fixedField_eq_bot F k (le_antisymm (fun a ha => ?_) bot_le)
  exact IntermediateField.mem_bot.2 ((G.c.fix a).1 (ha ⟨G.c.σ, trivial⟩))

theorem residueCard_eq_sq : SymplecticTransfer.qv Q.x.v = SymplecticTransfer.qv Q.y.v ^ 2 := by
  have := Q.inert
  show ((Q.x.q : ℕ) : ℝ) = ((Q.y.q : ℕ) : ℝ) ^ 2
  exact_mod_cast this

theorem norm_e (b : Q.y.K) : ‖Q.e.f b‖ = ‖b‖ ^ 2 := by
  obtain ⟨hg, hr⟩ := galois G
  have h : SimpleTraceFormula.IsExt (F := F) (L := k) Q.e.f := ⟨Q.e.cont, Q.hover⟩
  have hd := SimpleTraceFormula.CompletionExtension₄.IsExt.dn_eq h
  have h1 := SimpleTraceFormula.CompletionExtension₄.residueCard_eq_pow_inertiaDeg₃ (F := F) Q.w
  rw [hd] at h1
  have hf : SimpleTraceFormula.CompletionExtension₄.fX F Q.w = 2 := by
    have h2 : SymplecticTransfer.qv Q.v ^ 2 = SymplecticTransfer.qv Q.v ^ SimpleTraceFormula.CompletionExtension₄.fX F Q.w := (residueCard_eq_sq Q).symm.trans h1
    exact ((pow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 h2).symm
  have h3 := SimpleTraceFormula.CompletionExtension₄.fund (F := F) Q.w
  rw [hr, hf] at h3
  have he : SimpleTraceFormula.CompletionExtension₄.eX F Q.w = 1 := by
    have hle : SimpleTraceFormula.CompletionExtension₄.eX F Q.w * 2 ∣ 2 := Dvd.intro_left _ h3
    have := Nat.le_of_dvd two_pos hle
    have := SimpleTraceFormula.CompletionExtension₄.eX_pos (F := F) Q.w
    omega
  have := SimpleTraceFormula.CompletionExtension₄.norm_ext h b
  rwa [he, hf, one_mul] at this

theorem norm_σ (a : Q.x.K) : ‖Q.σ a‖ = ‖a‖ := (LocalCorrespondence.model_aux_statement_holds Q.x Q.x Q.σ Q.cont).1 a

theorem σσ (a : Q.x.K) : Q.σ (Q.σ a) = a :=
  WeilDeligneTheory.F.dense_ext (f := fun a => Q.σ (Q.σ a)) (g := id) (Q.cont.comp Q.cont) continuous_id
    (fun a => by simp only [Q.ext, G.c.inv, id_eq]) a

theorem σe (b : Q.y.K) : Q.σ (Q.e.f b) = Q.e.f b := (Q.fix _).2 ⟨b, rfl⟩

theorem σδ : Q.σ Q.δv = -Q.δv := by rw [QL.δv, Q.ext, G.δσ, map_neg]

theorem δv_ne : Q.δv ≠ 0 := (map_ne_zero _).2 G.δne

theorem two_δ_ne : (2 : Q.x.K) * Q.δv ≠ 0 := by
  have := LocalCorrespondence.KrasnerRootRange.charZero Q.x
  exact mul_ne_zero two_ne_zero (δv_ne Q)

theorem anti (z : Q.x.K) (h : Q.σ z = -z) : ∃ b, Q.e.f b = z / (2 * Q.δv) :=
  (Q.fix _).1 (by rw [map_div₀, map_mul, map_ofNat, h, σδ, mul_neg, neg_div_neg_eq])

theorem exists_trace : ∃ θ : Q.x.K, ‖θ‖ ≤ 1 ∧ θ + Q.σ θ = 1 := by
  suffices H : ∃ z : Q.x.K, ‖z‖ ≤ 1 ∧ ‖z + Q.σ z‖ = 1 by
    obtain ⟨z, h1, h2⟩ := H
    refine ⟨z / (z + Q.σ z), by rw [norm_div, h2, div_one]; exact h1, ?_⟩
    rw [map_div₀, map_add, σσ, add_comm (Q.σ z) z, ← add_div, div_self]
    intro e; simp [e] at h2
  by_contra H
  push Not at H
  have lt : ∀ z : Q.x.K, ‖z‖ ≤ 1 → ‖z + Q.σ z‖ < 1 := fun z hz =>
    lt_of_le_of_ne (SymplecticTransfer.norm_add_le_of_le_local hz (by rwa [norm_σ])) (H z hz)
  have h2 : ‖(2 : Q.x.K)‖ < 1 := by
    have := lt 1 (by simp)
    rwa [map_one, one_add_one_eq_two] at this
  obtain ⟨R, hR, h1, h2', h3⟩ := SymplecticTransfer.exists_reps Q.x.v
  obtain ⟨S, hS, s1, s2, s3⟩ := SymplecticTransfer.exists_reps Q.y.v
  have sq : ∀ z : Q.x.K, ‖z‖ ≤ 1 → ∃ r ∈ S, ‖z * z - Q.e.f r‖ < 1 := by
    intro z hz
    obtain ⟨N, hN⟩ := (Q.fix (z * Q.σ z)).1 (by rw [map_mul, σσ, mul_comm])
    have hN1 : ‖N‖ ≤ 1 := by
      have : ‖N‖ ^ 2 ≤ 1 := by
        rw [← norm_e, hN, norm_mul, norm_σ]
        exact mul_le_one₀ hz (norm_nonneg _) hz
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    obtain ⟨r, hr, hr'⟩ := s3 N hN1
    refine ⟨r, hr, ?_⟩
    have e : z * z - Q.e.f r = z * (z + Q.σ z) + (Q.e.f (N - r) - 2 * (z * Q.σ z)) := by
      rw [map_sub, hN]; ring
    rw [e]
    refine SymplecticTransfer.norm_add_lt_of_lt_local ?_ ?_
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) (lt z hz)
    · rw [sub_eq_add_neg]
      refine SymplecticTransfer.norm_add_lt_of_lt_local ?_ ?_
      · rw [norm_e]; exact pow_lt_one₀ (norm_nonneg _) hr' two_ne_zero
      · rw [norm_neg, norm_mul]
        refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) h2
        rw [norm_mul, norm_σ]; exact mul_le_one₀ hz (norm_nonneg _) hz
  choose f hf1 hf2 using sq
  have inj : Set.InjOn (fun z => if h : ‖z‖ ≤ 1 then f z h else 0) R := by
    intro a ha b hb e
    simp only [dif_pos (h1 a ha), dif_pos (h1 b hb)] at e
    have d : ‖a * a - b * b‖ < 1 := by
      have := SymplecticTransfer.norm_add_lt_of_lt_local (hf2 a (h1 a ha)) (show ‖-(b * b - Q.e.f (f b (h1 b hb)))‖ < 1 by
        rw [norm_neg]; exact hf2 b (h1 b hb))
      rw [e] at this
      convert this using 2; ring
    refine h2' a ha b hb ?_
    have d2 : ‖(a - b) * (a - b)‖ < 1 := by
      have e2 : (a - b) * (a - b) = (a * a - b * b) + 2 * (b * (b - a)) := by ring
      rw [e2]
      refine SymplecticTransfer.norm_add_lt_of_lt_local d ?_
      rw [norm_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) h2
      rw [norm_mul]
      exact mul_le_one₀ (h1 b hb) (norm_nonneg _) (SymplecticTransfer.norm_sub_le_of_le_local (h1 b hb) (h1 a ha))
    by_contra l
    exact absurd d2 (not_lt.2 (by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le (not_lt.1 l) (not_lt.1 l)))
  have hc : R.card ≤ S.card := Finset.card_le_card_of_injOn _ (fun z hz => by
    simp only [dif_pos (h1 z hz)]; exact hf1 z _) inj
  have hc' : (R.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hc
  rw [hR, hS, residueCard_eq_sq] at hc'
  have := SymplecticTransfer.one_lt_residueCard₇ Q.y.v
  nlinarith

theorem norm_two_δ (hU : Unr G Q) : ‖(2 : Q.x.K) * Q.δv‖ = 1 := by
  obtain ⟨⟨hK, z, hz, hz'⟩, hF, a, ha, ha'⟩ := hU
  change ‖z‖ ≤ SymplecticTransfer.qv Q.x.v at hz
  change ‖a‖ ≤ SymplecticTransfer.qv Q.y.v at ha
  have d0 : 0 < ‖(2 : Q.x.K) * Q.δv‖ := norm_pos_iff.2 (two_δ_ne Q)
  apply le_antisymm
  · by_contra l
    have l' := (SymplecticTransfer.one_lt_norm_iff _).1 (not_le.1 l)
    obtain ⟨b, hb⟩ := anti Q (z - Q.σ z) (by rw [map_sub, σσ, neg_sub])
    obtain ⟨c, hc⟩ := (Q.fix ((z + Q.σ z) / 2)).1 (by
      rw [map_div₀, map_add, σσ, map_ofNat, add_comm])
    refine hz' ?_
    have e : z = Q.e.f c + Q.δv * Q.e.f b := by
      rw [hc, hb]
      have := LocalCorrespondence.KrasnerRootRange.charZero Q.x
      have := δv_ne Q
      field_simp
      ring
    rw [e, AddChar.map_add_eq_mul, Q.triv, one_mul]
    rw [show Q.δv * Q.e.f b = algebraMap k Q.x.K G.δ * Q.e.f b from rfl, ← Q.psiF]
    refine hF b ?_
    have : ‖b‖ ^ 2 ≤ 1 := by
      rw [← norm_e, hb, norm_div, div_le_one d0]
      exact (SymplecticTransfer.norm_sub_le_of_le_local hz (by rwa [norm_σ])).trans l'
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · by_contra l
    have l' := (SymplecticTransfer.norm_lt_one_iff _).1 (not_le.1 l)
    obtain ⟨θ, h1, h2⟩ := exists_trace Q
    refine ha' ?_
    rw [Q.psiF]
    have h3 : Q.Dx.ψ (θ * (2 * Q.δv * Q.e.f a)) = 1 := by
      refine hK _ ?_
      rw [norm_mul, norm_mul, norm_e]
      refine mul_le_one₀ h1 (by positivity) ?_
      have := SymplecticTransfer.residueCard_pos₃ Q.x.v
      calc ‖(2 : Q.x.K) * Q.δv‖ * ‖a‖ ^ 2 ≤ (SymplecticTransfer.qv Q.x.v)⁻¹ * SymplecticTransfer.qv Q.y.v ^ 2 := by gcongr
        _ = 1 := by rw [residueCard_eq_sq, inv_mul_cancel₀]; exact pow_ne_zero _ (SymplecticTransfer.residueCard_pos₃ _).ne'
    obtain ⟨c, hc⟩ := (Q.fix ((θ - Q.σ θ) * (Q.δv * Q.e.f a))).1 (by
      rw [map_mul, map_mul, map_sub, σσ, σδ, σe]; ring)
    have e : θ * (2 * Q.δv * Q.e.f a) = Q.e.f c + algebraMap k Q.x.K G.δ * Q.e.f a := by
      rw [hc]
      show _ = _ + Q.δv * _
      linear_combination (Q.δv * Q.e.f a) * h2
    rw [e, AddChar.map_add_eq_mul, Q.triv, one_mul] at h3
    exact h3

theorem additiveMeasure_eq_normalized_of_conductor_zero {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)
    (h : (∀ a : x.K, ‖a‖ ≤ 1 → D.ψ a = 1) ∧ ∃ a : x.K, ‖a‖ ≤ x.q ∧ D.ψ a ≠ 1) : D.dx = SymplecticTransfer.localFieldHaar x.v := by
  have hc : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) D.ψ 0 := by
    refine ⟨by simpa using h.1, ?_⟩
    obtain ⟨a, ha, ha'⟩ := h.2
    exact ⟨a, by rw [zero_add, zpow_one]; exact ha, ha'⟩
  have _ : D.dx.IsAddHaarMeasure := D.haar
  have _ : BorelSpace x.K := ⟨rfl⟩
  obtain ⟨c, -, e⟩ := SymplecticTransfer.addHaar_eq_smul D.dx (SymplecticTransfer.localFieldHaar x.v)
  have s := D.self
  rw [e, LocalCorrespondence.SelfDualMeasureBoxes.smul_self hc, zpow_zero, mul_one, ENNReal.ofReal_eq_one,
    ] at s
  have s := (pow_eq_one_iff_of_nonneg c.2 two_ne_zero).1 s
  rw [e, show c = 1 from NNReal.coe_eq_one.1 s, one_smul]

theorem ball_int {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)
    (h : (∀ a : x.K, ‖a‖ ≤ 1 → D.ψ a = 1) ∧ ∃ a : x.K, ‖a‖ ≤ x.q ∧ D.ψ a ≠ 1) (n : ℤ) (adj : Prop) :
    (∫ a : x.K, (if ‖a‖ ≤ (x.q : ℝ) ^ n then if adj then conj (D.ψ a : ℂ) else 1 else 0) ∂D.dx) =
      if adj ∧ 0 < n then 0 else ((x.q : ℂ)) ^ n := by
  have _ : BorelSpace x.K := ⟨rfl⟩
  have _ : D.dx.IsAddHaarMeasure := D.haar
  by_cases ha : adj ∧ 0 < n
  · rw [if_pos ha]
    simp only [if_pos ha.1]
    obtain ⟨a, h1, h2⟩ := h.2
    set f : x.K → ℂ := fun b => if ‖b‖ ≤ (x.q : ℝ) ^ n then conj (D.ψ b : ℂ) else 0
    have han : ‖a‖ ≤ (x.q : ℝ) ^ n := h1.trans (by
      have := zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ x.v).le (show (1 : ℤ) ≤ n by omega)
      rwa [zpow_one] at this)
    have he : ∀ b, f (a + b) = conj (D.ψ a : ℂ) * f b := fun b => by
      have : ‖a + b‖ ≤ (x.q : ℝ) ^ n ↔ ‖b‖ ≤ (x.q : ℝ) ^ n :=
        ⟨fun l => by simpa using SymplecticTransfer.norm_sub_le_of_le_local l han, fun l => SymplecticTransfer.norm_add_le_of_le_local han l⟩
      simp only [f, this, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul, mul_ite, mul_zero]
    have t := integral_add_left_eq_self (μ := D.dx) f a
    simp only [he] at t
    rw [integral_const_mul] at t
    change ∫ b, f b ∂D.dx = 0
    have ne : conj (D.ψ a : ℂ) ≠ 1 := by
      rw [Ne, map_eq_one_iff _ (starRingEnd ℂ).injective]
      exact fun e => h2 (Circle.ext e)
    have : (conj (D.ψ a : ℂ) - 1) * ∫ b, f b ∂D.dx = 0 := by rw [sub_mul, t, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)
  · rw [if_neg ha]
    have hm : MeasurableSet {b : x.K | ‖b‖ ≤ (x.q : ℝ) ^ n} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have e : (fun b : x.K => if ‖b‖ ≤ (x.q : ℝ) ^ n then if adj then conj (D.ψ b : ℂ) else 1 else 0) =
        {b : x.K | ‖b‖ ≤ (x.q : ℝ) ^ n}.indicator fun _ => (1 : ℂ) := by
      funext b
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases l : ‖b‖ ≤ (x.q : ℝ) ^ n
      · rw [if_pos l, if_pos l]
        by_cases adj' : adj
        · have n0 : n ≤ 0 := not_lt.1 fun l => ha ⟨adj', l⟩
          rw [if_pos adj', h.1 b (l.trans (zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ x.v).le n0))]
          simp
        · rw [if_neg adj']
      · rw [if_neg l, if_neg l]
    have q0 : (0 : ℝ) < (x.q : ℝ) ^ n := zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) n
    rw [e, integral_indicator_const _ hm, additiveMeasure_eq_normalized_of_conductor_zero D h, Measure.real,
      show (x.q : ℝ) = SymplecticTransfer.qv x.v from rfl, SymplecticTransfer.localVolume_ball, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    simp [SymplecticTransfer.qv, LocalCorrespondence.LF.q]

end ArtinGaloisProofs.InertUnramifiedVector
