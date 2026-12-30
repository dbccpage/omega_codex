import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_markers
variable {F : Type} [Field F] [NumberField F]
abbrev PlaceCompletion₂ (v : RamanujanSelberg.Pl F) : Type := v.adicCompletion F

theorem isOpen_lt (v : RamanujanSelberg.Pl F) (δ : WithZero (Multiplicative ℤ)) :
    IsOpen {x : v.adicCompletion F | Valued.v x < δ} := by
  by_cases h0 : δ = 0
  · subst h0; simp
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, δ = WithZero.exp z := ⟨_, (WithZero.exp_log h0).symm⟩
  have e : Valued.v ((π ^ (-z) : (v.adicCompletion F)ˣ) : v.adicCompletion F) = WithZero.exp z := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  rw [← e]
  have := Valued.isOpen_ball (v.adicCompletion F)
    ((Valued.v (R := v.adicCompletion F)).restrict ((π ^ (-z) : (v.adicCompletion F)ˣ) : v.adicCompletion F))
  simpa only [Valuation.restrict_lt_iff] using this

theorem val_one_of_sub {v : RamanujanSelberg.Pl F} {a : v.adicCompletion F} (h : Valued.v (a - 1) < 1) :
    Valued.v a = 1 := by
  have := Valuation.map_add_eq_of_lt_left Valued.v (x := (1 : v.adicCompletion F)) (y := a - 1) (by rw [map_one]; exact h)
  simpa using this

def UnitsCongruentToOne (v : RamanujanSelberg.Pl F) (δ : WithZero (Multiplicative ℤ)) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Subgroup (v.adicCompletion F)ˣ where
  carrier := {y | Valued.v ((y : v.adicCompletion F) - 1) < δ}
  one_mem' := by simpa using h0
  mul_mem' := by
    intro a b ha hb
    have hb1 := val_one_of_sub (lt_of_lt_of_le hb h1)
    simp only [Set.mem_setOf_eq] at *
    rw [Units.val_mul, show (a : v.adicCompletion F) * b - 1 = (a - 1) * b + (b - 1) by ring]
    refine Valuation.map_add_lt _ ?_ hb
    rw [map_mul, hb1, mul_one]; exact ha
  inv_mem' := by
    intro a ha
    have ha1 := val_one_of_sub (lt_of_lt_of_le ha h1)
    simp only [Set.mem_setOf_eq] at *
    rw [Units.val_inv_eq_inv_val, show (a : v.adicCompletion F)⁻¹ - 1 = -(((a : v.adicCompletion F) - 1) * (a : v.adicCompletion F)⁻¹) by
      field_simp; ring]
    rw [Valuation.map_neg, map_mul, map_inv₀, ha1, inv_one, mul_one]; exact ha

theorem vc (v : RamanujanSelberg.Pl F) (x : F) :
    Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

theorem nonsq_two (v : RamanujanSelberg.Pl F) (h2 : Valued.v (2 : v.adicCompletion F) < 1) :
    ∃ u : v.adicCompletion F, Valued.v u = 1 ∧ ∀ x z : v.adicCompletion F,
      Valued.v (z - 1) < WithZero.exp (-1 : ℤ) → u ≠ x ^ 2 * z := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  have hlt : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hu : Valued.v (1 + (π : v.adicCompletion F)) = 1 :=
    val_one_of_sub (by rw [add_sub_cancel_left, hπ]; exact hlt)
  refine ⟨_, hu, fun x z hz e => ?_⟩
  have hz1 := val_one_of_sub (hz.trans hlt)
  have hx2 : Valued.v x ^ 2 = 1 := by
    rw [e, map_mul, hz1, mul_one, map_pow] at hu; exact hu
  have h3 : Valued.v (x ^ 2 - 1) = WithZero.exp (-1 : ℤ) := by
    rw [show x ^ 2 - 1 = (π : v.adicCompletion F) + -(x ^ 2 * (z - 1)) by linear_combination -e]
    rw [Valuation.map_add_eq_of_lt_left, hπ]
    rw [Valuation.map_neg, map_mul, map_pow, hx2, one_mul, hπ]; exact hz
  have key : ∀ a b : v.adicCompletion F, Valued.v (a - b) < 1 → Valued.v a < 1 → Valued.v b < 1 := by
    intro a b h ha
    rw [show b = a - (a - b) by ring]
    exact Valuation.map_sub_lt _ ha h
  have h2' : Valued.v ((x + 1) - (x - 1)) < 1 := by
    rw [show (x + 1) - (x - 1) = 2 by ring]; exact h2
  have h2'' : Valued.v ((x - 1) - (x + 1)) < 1 := by rw [Valuation.map_sub_swap]; exact h2'
  have hp : Valued.v (x + 1) * Valued.v (x - 1) = WithZero.exp (-1 : ℤ) := by
    rw [← map_mul, show (x + 1) * (x - 1) = x ^ 2 - 1 by ring, h3]
  have both : Valued.v (x + 1) < 1 ∧ Valued.v (x - 1) < 1 := by
    rcases lt_or_ge (Valued.v (x + 1)) 1 with h | h
    · exact ⟨h, key _ _ h2' h⟩
    · have : Valued.v (x - 1) < 1 := by
        by_contra hc
        exact (not_lt.2 (one_le_mul h (not_lt.1 hc))) (hp ▸ hlt)
      exact absurd (key _ _ h2'' this) (not_lt.2 h)
  have le1 : ∀ a : WithZero (Multiplicative ℤ), a < 1 → a ≤ WithZero.exp (-1 : ℤ) := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · rw [← WithZero.exp_log h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
      rw [← WithZero.exp_log h, WithZero.exp_le_exp]; omega
  have h := mul_le_mul' (le1 _ both.1) (le1 _ both.2)
  rw [hp, ← WithZero.exp_add, WithZero.exp_le_exp] at h
  norm_num at h

theorem nonsq_odd (v : RamanujanSelberg.Pl F) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    ∃ u : v.adicCompletion F, Valued.v u = 1 ∧ ∀ x z : v.adicCompletion F,
      Valued.v (z - 1) < 1 → u ≠ x ^ 2 * z := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have hch : ringChar (𝓞 F ⧸ v.asIdeal) ≠ 2 := fun h => h2 (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    have := ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ v.asIdeal)
    rw [h] at this; exact_mod_cast this)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hch
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hf : f ∉ v.asIdeal := fun h => ha (by rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact IsSquare.zero)
  have hu : Valued.v (algebraMap F (v.adicCompletion F) (f : F)) = 1 := by
    rw [vc]; exact (v.valuation_eq_one_iff_notMem (K := F)).2 hf
  refine ⟨_, hu, fun w z hz e => ha ?_⟩
  have hz1 := val_one_of_sub hz
  have hw2 : Valued.v w ^ 2 = 1 := by
    rw [e, map_mul, hz1, mul_one, map_pow] at hu; exact hu
  have hw : Valued.v w ≤ 1 := by
    by_contra hc
    exact (one_lt_pow₀ (not_le.1 hc) two_ne_zero).ne' hw2
  obtain ⟨x, hx⟩ : ∃ x : F, algebraMap F (v.adicCompletion F) x ∈ {y | Valued.v (y - w) < 1} :=
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) (K := F) v).exists_mem_open
      ((isOpen_lt v 1).preimage (continuous_id.sub continuous_const)) ⟨w, by simp⟩
  have le : ∀ a b : v.adicCompletion F, Valued.v (a - b) < 1 → Valued.v b ≤ 1 → Valued.v a ≤ 1 := by
    intro a b h hb
    rw [show a = (a - b) + b by ring]
    exact (Valuation.map_add _ _ _).trans (max_le h.le hb)
  have hx1 : v.valuation F x ≤ 1 := by rw [← vc]; exact le _ _ hx hw
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer hx1 1
  set A : v.adicCompletion F := algebraMap F (v.adicCompletion F) (r : F)
  have hAx : Valued.v (A - algebraMap F (v.adicCompletion F) x) < 1 := by
    rw [← map_sub, vc]; simpa using hr
  have hAw : Valued.v (A - w) < 1 := by
    rw [show A - w = (A - algebraMap F (v.adicCompletion F) x) + (algebraMap F (v.adicCompletion F) x - w) by ring]
    exact Valuation.map_add_lt _ hAx hx
  have hA : Valued.v A ≤ 1 := le _ _ hAw hw
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  rw [← map_mul, Ideal.Quotient.eq, ← v.valuation_lt_one_iff_mem (K := F), ← vc]
  show Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (f - r * r))) < 1
  rw [map_sub, map_mul, map_sub, map_mul, e]
  show Valued.v (w ^ 2 * z - A * A) < 1
  rw [show w ^ 2 * z - A * A = (w + A) * (w - A) + w ^ 2 * (z - 1) by ring]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    calc _ ≤ 1 * Valued.v (w - A) := by
          gcongr; exact (Valuation.map_add _ _ _).trans (max_le hw hA)
      _ < 1 := by rw [one_mul, Valuation.map_sub_swap]; exact hAw
  · rw [map_mul, map_pow, hw2, one_mul]; exact hz

theorem loc_char (v : RamanujanSelberg.Pl F) : ∃ ξ : (v.adicCompletion F)ˣ →* Circle, Continuous ξ ∧ (∀ y, ξ y ^ 2 = 1) ∧
    ∃ k : (v.adicCompletion F)ˣ, Valued.v (k : v.adicCompletion F) = 1 ∧ ξ k ≠ 1 := by
  obtain ⟨δ, h0, h1, u, hu, hns⟩ : ∃ δ : WithZero (Multiplicative ℤ), 0 < δ ∧ δ ≤ 1 ∧
      ∃ u : v.adicCompletion F, Valued.v u = 1 ∧ ∀ x z : v.adicCompletion F, Valued.v (z - 1) < δ → u ≠ x ^ 2 * z := by
    by_cases h : (2 : 𝓞 F) ∈ v.asIdeal
    · refine ⟨WithZero.exp (-1 : ℤ), by simp, ?_, nonsq_two v ?_⟩
      · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
      · have := (v.valuation_lt_one_iff_mem (K := F) 2).2 h
        rw [← vc] at this
        simpa only [map_ofNat] using this
    · exact ⟨1, by simp, le_rfl, nonsq_odd v h⟩
  set H : Subgroup (v.adicCompletion F)ˣ := (powMonoidHom 2).range ⊔ UnitsCongruentToOne v δ h0 h1 with hH
  let k : (v.adicCompletion F)ˣ := Units.mk0 u fun h => by simp [h] at hu
  have hk : k ∉ H := by
    intro h
    obtain ⟨_, ⟨x, rfl⟩, z, hz, e⟩ := Subgroup.mem_sup.1 h
    exact hns x z hz (congrArg Units.val e).symm
  have hQ : ∀ q : (v.adicCompletion F)ˣ ⧸ H, q ^ 2 = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left ⟨g, rfl⟩
  letI iQ : Module (ZMod 2) (Additive ((v.adicCompletion F)ˣ ⧸ H)) :=
    AddCommGroup.zmodModule fun x => hQ (Additive.toMul x)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) (Additive ((v.adicCompletion F)ˣ ⧸ H)),
      f (Additive.ofMul (QuotientGroup.mk' H k)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hk ((QuotientGroup.eq_one_iff k).1 ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 hc))
  let ξ : (v.adicCompletion F)ˣ →* Circle :=
    { toFun := fun y => ZMod.toCircle (f (Additive.ofMul (QuotientGroup.mk' H y)))
      map_one' := by rw [map_one, ofMul_one, map_zero, AddChar.map_zero_eq_one]
      map_mul' := fun a b => by rw [map_mul, ofMul_mul, map_add, AddChar.map_add_eq_mul] }
  have hker : ∀ y ∈ H, ξ y = 1 := fun y hy => by
    show ZMod.toCircle (f (Additive.ofMul (QuotientGroup.mk' H y))) = 1
    rw [show QuotientGroup.mk' H y = 1 from (QuotientGroup.eq_one_iff y).2 hy, ofMul_one, map_zero,
      AddChar.map_zero_eq_one]
  refine ⟨ξ, ?_, fun y => ?_, k, hu, fun e => hf (ZMod.injective_toCircle (e.trans (AddChar.map_zero_eq_one _).symm))⟩
  · refine continuous_of_continuousAt_one _ ?_
    refine ContinuousAt.congr (f := fun _ => (1 : Circle)) continuousAt_const ?_
    have hop : IsOpen (UnitsCongruentToOne v δ h0 h1 : Set (v.adicCompletion F)ˣ) :=
      (isOpen_lt v δ).preimage (Units.continuous_val.sub continuous_const)
    filter_upwards [hop.mem_nhds (one_mem _)] with y hy
    exact (hker y (Subgroup.mem_sup_right hy)).symm
  · rw [← map_pow]; exact hker _ (Subgroup.mem_sup_left ⟨y, rfl⟩)

def absValuesAtInfinityAndT (T : Finset (RamanujanSelberg.Pl F)) : InfinitePlace F ⊕ T → AbsoluteValue F ℝ :=
  Sum.elim (fun w => w.1) (fun v => NumberField.HeightOneSpectrum.adicAbv F v.1)

theorem adic_lt {v : RamanujanSelberg.Pl F} {a : 𝓞 F} : NumberField.HeightOneSpectrum.adicAbv F v (a : F) < 1 ↔ a ∈ v.asIdeal :=
  v.adicAbv_coe_lt_one_iff _ a

theorem absValuesAtInfinityAndT_nontriv (T : Finset (RamanujanSelberg.Pl F)) (i : InfinitePlace F ⊕ T) : (absValuesAtInfinityAndT T i).IsNontrivial := by
  rcases i with w | v
  · exact w.isNontrivial
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.1.ne_bot
    exact ⟨(a : F), by exact_mod_cast ha0, (adic_lt.2 ha).ne⟩

theorem absValuesAtInfinityAndT_pairwise_inequivalent (T : Finset (RamanujanSelberg.Pl F)) : Pairwise fun i j => ¬(absValuesAtInfinityAndT T i).IsEquiv (absValuesAtInfinityAndT T j) := by
  have two : ∀ (w : InfinitePlace F) (v : T), ¬(absValuesAtInfinityAndT T (.inl w)).IsEquiv (absValuesAtInfinityAndT T (.inr v)) := by
    intro w v h
    have h1 : (1 : ℝ) < absValuesAtInfinityAndT T (.inl w) ((2 : ℕ) : F) := by
      show 1 < w ((2 : ℕ) : F)
      rw [← w.norm_embedding_eq, map_natCast]; norm_num
    exact absurd ((h.one_lt_iff).1 h1) (not_lt.2 (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F v.1 2))
  intro i j hij h
  rcases i with w | v <;> rcases j with w' | v'
  · exact hij (congrArg Sum.inl ((InfinitePlace.eq_iff_isEquiv (K := F)).2 h))
  · exact two w v' h
  · exact two w' v h.symm
  · refine hij (congrArg Sum.inr (Subtype.ext (HeightOneSpectrum.ext ?_)))
    refine (v.1.isMaximal.eq_of_le v'.1.isPrime.ne_top fun a ha => ?_)
    exact adic_lt.1 ((h.lt_one_iff).1 (adic_lt.2 ha))

theorem approx (T : Finset (RamanujanSelberg.Pl F)) (t : (v : T) → v.1.adicCompletion F) : ∃ x : ℕ → F,
    (∀ v : T, Tendsto (fun i => algebraMap F (v.1.adicCompletion F) (x i)) atTop (𝓝 (t v))) ∧
    ∀ w : InfinitePlace F, Tendsto (fun i => algebraMap F w.Completion (x i)) atTop (𝓝 1) := by
  have h : ∀ i : ℕ, ∃ x : F, (∀ v : T, dist (algebraMap F (v.1.adicCompletion F) x) (t v) ≤ 2 * ((1 : ℝ) / (i + 1))) ∧
      ∀ w : InfinitePlace F, w (x - 1) ≤ (1 : ℝ) / (i + 1) := by
    intro i
    have hε : (0 : ℝ) < 1 / (i + 1) := by positivity
    choose c hc using fun v : T =>
      (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) (K := F) v.1).exists_dist_lt (t v) hε
    obtain ⟨x, hx⟩ := (AbsoluteValue.denseRange_algebraMap_pi (absValuesAtInfinityAndT_nontriv T) (absValuesAtInfinityAndT_pairwise_inequivalent T)).exists_dist_lt
      (fun j => (WithAbs.equiv (absValuesAtInfinityAndT T j)).symm (Sum.elim (fun _ => (1 : F)) c j)) hε
    have hj : ∀ j, absValuesAtInfinityAndT T j (Sum.elim (fun _ => (1 : F)) c j - x) ≤ 1 / (i + 1 : ℝ) := by
      intro j
      have := (dist_le_pi_dist _ _ j).trans hx.le
      rw [dist_eq_norm, Pi.algebraMap_apply, ← WithAbs.norm_toAbs_eq] at *
      exact this
    refine ⟨x, fun v => ?_, fun w => ?_⟩
    · refine (dist_triangle _ (algebraMap F _ (c v)) _).trans ?_
      rw [two_mul]
      refine add_le_add ?_ (by rw [dist_comm]; exact (hc v).le)
      rw [dist_comm, dist_eq_norm, ← map_sub]
      exact (FinitePlace.norm_embedding v.1 (c v - x)).trans_le (hj (.inr v))
    · have := hj (.inl w)
      rwa [AbsoluteValue.map_sub] at this
  choose x hx hx' using h
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨x, fun v => ?_, fun w => ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => hx i v) ?_)
    simpa using h0.const_mul 2
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h0)
    have e : ‖algebraMap F w.Completion (x i) - 1‖ = w (x i - 1) := by
      rw [← map_one (algebraMap F w.Completion), ← map_sub]
      exact InfinitePlace.Completion.norm_coe _ _
    rw [e]; exact hx' i w

end ArtinGaloisProofs.e_markers
