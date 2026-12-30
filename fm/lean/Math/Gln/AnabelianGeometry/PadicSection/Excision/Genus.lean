import Gln.AnabelianGeometry.PadicSection.Excision.Residue
import Gln.AnabelianGeometry.PadicSection.Excision.KummerCoversPositiveCharacteristic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal
open IsLocalRing ResidueDegree
open TypeTwo (residue_eq_iff residue_ne_zero_iff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W Z : X.Cover} [FiniteDimensional X.F Z]
  {v : ValuationSubring X.Ω} {n : ℕ} {s : X.Ω}

namespace Genus

theorem not_dvd (hn : n.Prime) (hp : n ≠ p) : ¬ p ∣ n :=
  fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out hn).1 h).symm

theorem exists_mul_pow_lt_one (hv : X.IsTypeTwo v) (c : v.ValueGroup) {δ : X.Ω}
    (hδ : v.valuation δ < 1) : ∃ N : ℕ, c * v.valuation δ ^ N < 1 := by
  obtain ⟨c, rfl⟩ := v.valuation_surjective c
  by_cases h0 : c = 0 ∨ δ = 0
  · exact ⟨1, by rcases h0 with rfl | rfl <;> simp⟩
  have p0 : 0 < v.valuation (p : X.Ω) := v.valuation.pos_iff.2 (NeZero.ne _)
  have p1 : v.valuation (p : X.Ω) < 1 := hv.isPadic.natCast_mem_nonunits.2 dvd_rfl
  obtain ⟨a, m, ha, e⟩ := exists_pow_valuation_eq hv (not_or.1 h0).2
  obtain ⟨b, m', hb, e'⟩ := exists_pow_valuation_eq hv (not_or.1 h0).1
  have hm : 0 < m := (zpow_lt_one_iff_right_of_lt_one₀ p0 p1).1 (e ▸ pow_lt_one₀ zero_le hδ ha)
  refine ⟨a * (m'.natAbs + 1), (pow_lt_one_iff hb).1 ?_⟩
  rw [mul_pow, pow_mul, e, e', ← pow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ p0.ne',
    zpow_lt_one_iff_right_of_lt_one₀ p0 p1]
  have : 0 < m * b := by positivity
  push_cast
  nlinarith [neg_abs_le m', abs_nonneg m']

theorem sup_adjoin_div {h : X.Ω} (hh : h ∈ W) (h0 : h ≠ 0) : W ⊔ X.F⟮s / h⟯ = W ⊔ X.F⟮s⟯ := by
  refine eq_of_forall_ge_iff fun K => ?_
  simp only [sup_le_iff, IntermediateField.adjoin_simple_le_iff, and_congr_right_iff]
  exact fun hK => ⟨fun H => div_mul_cancel₀ s h0 ▸ mul_mem H (hK hh), fun H => div_mem H (hK hh)⟩

theorem exists_aeval_eq {f : X.Ω} (hf : f ∈ W ⊔ X.F⟮s⟯) : ∃ P : Polynomial W, P.aeval s = f := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup] at hf
  have h : f ∈ W⟮s⟯.toSubalgebra := hf
  rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic s),
    Algebra.adjoin_singleton_eq_range_aeval] at h

theorem exists_unit (hs : IsUnramifiedAt W v n s) : ∃ t : v, v.valuation t = 1 ∧
    IsUnramifiedAt W v n t ∧ W ⊔ X.F⟮t.1⟯ = W ⊔ X.F⟮s⟯ ∧ ∀ σ ∈ W.fixingSubgroup, σ t / t = σ s / s := by
  obtain ⟨h, hh, e⟩ := hs.valuation v le_rfl
  have h0 : h ≠ 0 := v.valuation.ne_zero_iff.1 (e ▸ v.valuation.ne_zero_iff.2 hs.ne_zero)
  refine ⟨⟨s / h, (div_mem_iff h0).2 e.le⟩, by simp [e, h0],
    ⟨div_ne_zero hs.ne_zero h0, div_pow s h n ▸ div_mem hs.pow_mem (pow_mem hh n), fun w hw => ?_⟩,
    sup_adjoin_div hh h0, fun σ hσ => ?_⟩
  · obtain ⟨g, hg, e⟩ := hs.valuation w hw
    exact ⟨g / h, div_mem hg hh, by simp [e]⟩
  · rw [map_div₀, mem_iff_forall_fixed.1 hh σ hσ, div_div_div_cancel_right₀ h0]

variable [Algebra (AlgebraicClosure (ZMod p)) (ResidueField v)]

theorem residueCurve_mono {W' : X.Cover} (h : W ≤ W') : residueCurve W v ≤ residueCurve W' v :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun _ hf => h hf)

theorem split_iff (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hn : ¬ p ∣ n) {t : v}
    (h0 : residue v t ≠ 0) (ht : t.1 ^ n ∈ W) {u : residueCurve W v} (hu : u.1 = residue v t ^ n) :
    (∀ σ ∈ decomposition W v, σ t = t) ↔ ∃ b, b ^ n = u := by
  rw [forall_apply_eq_iff hv hW hn (coe_ne_zero h0) ht, residue_ne_zero_iff.1 h0]
  constructor
  · rintro ⟨h, hh, e⟩
    obtain ⟨hv, e⟩ := exists_residue_eq e
    exact ⟨⟨_, Residue.residue_mem (f := ⟨h, hv⟩) hh⟩, Subtype.ext (by simp [hu, e])⟩
  · rintro ⟨b, rfl⟩
    replace hu : b.1 ^ n = residue v t ^ n := hu
    have n0 : n ≠ 0 := fun e => hn (by simp [e])
    have b0 : b.1 ≠ 0 := ne_zero_pow n0 (hu ▸ pow_ne_zero n h0)
    obtain ⟨c, hc⟩ := (Residue.isIntegral_iff (p := p) (a := residue v t / b)).1
      (.of_pow n0.bot_lt (by rw [div_pow, hu, div_self (pow_ne_zero n h0)]; exact isIntegral_one))
    obtain ⟨h, hh, e⟩ := (mem_residueCurve hW).1 (mul_mem ((residueCurve W v).algebraMap_mem c) b.2)
    exact ⟨h, hh, residue_eq_iff.1 (by rw [e, hc, div_mul_cancel₀ _ b0])⟩

theorem card_eq (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hn : ¬ p ∣ n) :
    Nat.card (unramifiedCharacters W v n) =
      Nat.card (QuotientGroup.mk (s := (powMonoidHom n : (residueCurve W v)ˣ →* _).range) ''
        {u : (residueCurve W v)ˣ | ∀ O : ValuationSubring (residueCurve W v),
          IsPlace (AlgebraicClosure (ZMod p)) O → ∃ h, O.valuation u = O.valuation h ^ n}) := by
  have n0 : n ≠ 0 := fun e => hn (by simp [e])
  let U := {t : v // residue v t ≠ 0 ∧ IsUnramifiedAt W v n t}
  have (t : U) : ∃ u : (residueCurve W v)ˣ, u.1.1 = residue v t.1 ^ n :=
    ⟨.mk0 ⟨residue v t.1 ^ n, Residue.residue_mem (f := t.1 ^ n) t.2.2.pow_mem⟩
      fun e => pow_ne_zero n t.2.1 (congrArg Subtype.val e), rfl⟩
  choose u hu using this
  let χ (t : U) (σ : decomposition W v) : X.Ω := σ.1 t.1 / t.1
  let c (t : U) := QuotientGroup.mk (s := (powMonoidHom n : (residueCurve W v)ˣ →* _).range) (u t)
  have hker (t t' : U) : χ t = χ t' ↔ c t = c t' := by
    obtain ⟨q, hq, hr⟩ := exists_div t.1 t'.2.1
    have t0 := t.2.2.ne_zero
    have t0' := t'.2.2.ne_zero
    refine Iff.trans ?_ ((split_iff hv hW hn (t := q) (hr ▸ div_ne_zero t.2.1 t'.2.1)
      (by rw [hq, div_pow]; exact div_mem t.2.2.pow_mem t'.2.2.pow_mem) (u := (u t / u t').1)
      (by simp [hu, hr, div_pow])).trans ?_)
    · rw [funext_iff, Subtype.forall, hq]
      refine forall₂_congr fun σ _ => ?_
      rw [map_div₀, div_eq_div_iff t0 t0', div_eq_div_iff ((map_ne_zero σ).2 t0') t0', mul_comm t.1.1]
    · rw [QuotientGroup.eq_iff_div_mem]
      exact ⟨fun ⟨b, e⟩ => ⟨.mk0 b (ne_zero_pow n0 (e ▸ Units.ne_zero _)), Units.ext e⟩,
        fun ⟨b, e⟩ => ⟨b, congrArg Units.val e⟩⟩
  have hcard : (Set.range χ).ncard = (Set.range c).ncard :=
    Nat.card_congr <| (Setoid.quotientKerEquivRange χ).symm.trans <|
      (Quotient.congrRight hker).trans (Setoid.quotientKerEquivRange c)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  refine (congrArg Set.ncard ?_).trans (hcard.trans (congrArg Set.ncard ?_))
  · refine subset_antisymm ?_ (Set.range_subset_iff.2 fun t => ⟨_, t.2.2, fun _ => rfl⟩)
    rintro ψ ⟨s, hs, hψ⟩
    obtain ⟨t, h1, ht, -, e⟩ := exists_unit hs
    exact ⟨⟨t, residue_ne_zero_iff.2 h1, ht⟩, funext fun σ => (e σ σ.2.1).trans (hψ σ).symm⟩
  · refine subset_antisymm (Set.range_subset_iff.2 fun t => ⟨u t,
      (isUnramifiedAt_iff hW n0 (residue_ne_zero_iff.1 t.2.1) t.2.2.pow_mem (hu t)).1 t.2.2, rfl⟩) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨f, hf, e⟩ := (mem_residueCurve hW).1 a.1.2
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq f.1 n0.bot_lt
    have h1 : v.valuation t = 1 := (pow_eq_one_iff_of_nonneg zero_le n0).1 (by
      rw [← map_pow, ht, ← residue_ne_zero_iff, e]
      exact fun z => a.ne_zero (Subtype.ext z))
    lift t to v using v.mem_of_valuation_le_one t h1.le
    obtain rfl : t ^ n = f := Subtype.ext ht
    exact ⟨⟨t, residue_ne_zero_iff.2 h1, (isUnramifiedAt_iff hW n0 h1 hf e.symm).2 ha⟩,
      congrArg QuotientGroup.mk (Units.ext (Subtype.ext ((hu _).trans e)))⟩

theorem residueCurve_of_split (hv : X.IsTypeTwo v) (hn : ¬ p ∣ n) (hs : s ^ n ∈ W)
    (h1 : v.valuation (s - 1) < 1) : residueCurve (W ⊔ X.F⟮s⟯) v = residueCurve W v := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (residueCurve_mono le_sup_left)
  rintro _ ⟨f, hf, rfl⟩
  lift s to v using by simpa using add_mem (v.mem_of_valuation_le_one _ h1.le) v.one_mem
  have := hv.isPadic.charP
  obtain ⟨P, hP⟩ := exists_aeval_eq hf
  obtain ⟨c, hc⟩ := exists_lipschitz (v := v) P
  obtain ⟨N, hN⟩ := exists_mul_pow_lt_one hv c h1
  obtain ⟨h, hh, hd⟩ := exists_approximation W.toSubfield
    (by rwa [map_natCast, Ne, CharP.cast_eq_zero_iff _ p]) hs N
  obtain ⟨q, hq⟩ := (pow_dvd_pow _ N.le_succ).trans hd
  obtain ⟨_, e⟩ := exists_residue_eq (f := f) (g := P.aeval h.1) (by
    refine hP ▸ (hc s h).trans_lt (lt_of_le_of_lt ?_ hN)
    rw [← map_pow]
    gcongr
    exact (v.valuation_le_iff _ _).2 ⟨q, congrArg Subtype.val ((mul_comm _ _).trans hq.symm)⟩)
  refine e ▸ Residue.residue_mem (?_ : P.aeval (algebraMap W X.Ω ⟨h, hh⟩) ∈ W)
  rw [Polynomial.aeval_algebraMap_apply]
  exact Subtype.property _

theorem genus_of_inert (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hn : n.Prime) (hp : n ≠ p) {t : v}
    (h1 : v.valuation t = 1) (ht : IsUnramifiedAt W v n t) (h : ¬ ∀ σ ∈ decomposition W v, σ t = t)
    (hR : IsCurve (AlgebraicClosure (ZMod p)) (residueCurve W v))
    (hR' : IsCurve (AlgebraicClosure (ZMod p)) (residueCurve (W ⊔ X.F⟮t.1⟯) v)) :
    X.genusAt (W ⊔ X.F⟮t.1⟯) v + n = n * X.genusAt W v + 1 := by
  rw [genusAt_eq hW, genusAt_eq (hW.trans le_sup_left)]
  let u : residueCurve W v := ⟨residue v t ^ n, Residue.residue_mem (f := t ^ n) ht.pow_mem⟩
  rw [split_iff hv hW (not_dvd hn hp) (residue_ne_zero_iff.2 h1) ht.pow_mem (u := u) rfl, not_exists] at h
  let i := IntermediateField.inclusion (residueCurve_mono (v := v) (le_sup_left : W ≤ W ⊔ X.F⟮t.1⟯))
  let := i.toAlgebra
  have := IsScalarTower.of_algHom i
  let j : residueCurve (W ⊔ X.F⟮t.1⟯) v →ₐ[residueCurve W v] ResidueField v :=
    ⟨algebraMap _ _, fun _ => rfl⟩
  let r : residueCurve (W ⊔ X.F⟮t.1⟯) v := ⟨residue v t, Residue.residue_mem
    ((le_sup_right : _ ≤ W ⊔ X.F⟮t.1⟯) (IntermediateField.mem_adjoin_simple_self _ _))⟩
  refine genus_kummer (u := u) (s := r) hR hR' hn hp rfl (eq_top_iff.2 fun a _ => ?_) h
    ((isUnramifiedAt_iff hW hn.ne_zero h1 ht.pow_mem rfl).1 ht)
  obtain ⟨f, hf, e : _ = j a⟩ := (mem_residueCurve (hW.trans le_sup_left)).1 a.2
  obtain ⟨P, hP⟩ := exists_aeval_eq hf
  rw [← IntermediateField.map_mem_map _ j, IntermediateField.adjoin_map, Set.image_singleton, ← e]
  exact (Residue.reducesInto W v).mem_adjoin_of_inert hn (a := ⟨_, ht.pow_mem⟩) rfl rfl h hP

end Genus

open Genus

variable (Z) in
theorem card_unramifiedCharacters (hv : X.IsTypeTwo v) (hn : n.Prime) (hp : n ≠ p) :
    ∃ g : ℕ, X.genusAt (Z ⊔ X.geometric) v = g ∧
      Nat.card (unramifiedCharacters (Z ⊔ X.geometric) v n) = n ^ (2 * g) := by
  obtain ⟨_⟩ := nonempty_algebra_residueField hv.isPadic
  rw [genusAt_eq le_sup_right, card_eq hv le_sup_right (not_dvd hn hp)]
  exact card_unramified_classes (isCurve_residueCurve Z hv) hn hp

omit [FiniteDimensional X.F Z] in
theorem genusAt_of_split (hv : X.IsTypeTwo v) (hn : n.Prime) (hp : n ≠ p)
    (hs : IsUnramifiedAt (Z ⊔ X.geometric) v n s) (h : ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, σ s = s) :
    X.genusAt (Z ⊔ X.F⟮s⟯ ⊔ X.geometric) v = X.genusAt (Z ⊔ X.geometric) v := by
  obtain ⟨_⟩ := nonempty_algebra_residueField hv.isPadic
  obtain ⟨g, hg, e⟩ := (forall_apply_eq_iff hv le_sup_right (not_dvd hn hp) hs.ne_zero hs.pow_mem).1 h
  have g0 : g ≠ 0 := fun z => by simp [z] at e
  rw [genusAt_eq le_sup_right, genusAt_eq le_sup_right, sup_right_comm, ← sup_adjoin_div hg g0,
    residueCurve_of_split hv (not_dvd hn hp) (div_pow s g n ▸ div_mem hs.pow_mem (pow_mem hg n))]
  rwa [div_sub_one g0, map_div₀, div_lt_one₀ (v.valuation.pos_iff.2 g0),
    v.valuation.map_eq_of_sub_lt ((v.valuation.map_sub_swap g s).trans_lt e)]

theorem genusAt_of_inert (hv : X.IsTypeTwo v) (hn : n.Prime) (hp : n ≠ p)
    (hs : IsUnramifiedAt (Z ⊔ X.geometric) v n s) (h : ∃ σ ∈ decomposition (Z ⊔ X.geometric) v, σ s ≠ s) :
    X.genusAt (Z ⊔ X.F⟮s⟯ ⊔ X.geometric) v + n = n * X.genusAt (Z ⊔ X.geometric) v + 1 := by
  obtain ⟨_⟩ := nonempty_algebra_residueField hv.isPadic
  obtain ⟨t, h1, ht, hsup, e⟩ := exists_unit hs
  obtain ⟨σ, hσ, hne⟩ := h
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := X.F) s)
  have hR' := isCurve_residueCurve (Z ⊔ X.F⟮s⟯) hv
  rw [sup_right_comm, ← hsup] at hR' ⊢
  refine genus_of_inert hv le_sup_right hn hp h1 ht (fun H => hne ?_) (isCurve_residueCurve Z hv) hR'
  rw [← div_eq_one_iff_eq hs.ne_zero, ← e σ hσ.1, H σ hσ, div_self ht.ne_zero]

end MainClauses.AnabelianReciprocity.PadicSection.Excision
