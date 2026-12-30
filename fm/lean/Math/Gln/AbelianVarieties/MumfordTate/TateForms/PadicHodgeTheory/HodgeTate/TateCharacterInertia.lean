import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.AxSenTate.AxLemma
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.TraceEstimate
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.ProductExpansion

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]


theorem char_inert_eq_one {h : Gp p →* (ℂ_[p] ≃+* ℂ_[p])} (hh : IsHat h) (Γ : Subgroup (Gp p))
    [Γ.FiniteIndex] (ψ : Gp p → ℚ_[p]) (h1 : ∀ s ∈ Γ, ‖ψ s - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) {x : ℂ_[p]}
    (hx : x ≠ 0) (e : ∀ s ∈ Γ, h s x = algebraMap ℚ_[p] ℂ_[p] (ψ s) * x) {γ : Gp p} (hγ : γ ∈ Γ)
    (hi : Ine γ) : ψ γ = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have halg : ∀ q : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] q
      = ((algebraMap ℚ_[p] (PadicAlgCl p) q : PadicAlgCl p) : ℂ_[p]) := fun q =>
    IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] q
  have hfix : ∀ s q, h s (algebraMap ℚ_[p] ℂ_[p] q) = algebraMap ℚ_[p] ℂ_[p] q := by
    intro s q; rw [halg, hh.2, AlgEquiv.commutes]
  have hnA : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] (PadicAlgCl p) q‖ = ‖q‖ := fun q =>
    PadicAlgCl.norm_extends (p := p) q
  have hnC : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] ℂ_[p] q‖ = ‖q‖ := by
    intro q; rw [halg, PadicComplex.norm_extends, hnA]
  have hiso : ∀ (s : Gp p) (a : PadicAlgCl p), ‖s a‖ = ‖a‖ := by
    intro s a
    have := hh.1 s (a : ℂ_[p])
    rw [hh.2] at this
    simpa only [PadicComplex.norm_extends] using this
  have hcancel : ∀ q q' : ℚ_[p],
      algebraMap ℚ_[p] ℂ_[p] q * x = algebraMap ℚ_[p] ℂ_[p] q' * x → q = q' := by
    intro q q' hq
    exact (algebraMap ℚ_[p] ℂ_[p]).injective (mul_right_cancel₀ hx hq)
  have hmul : ∀ s ∈ Γ, ∀ t ∈ Γ, ψ (s * t) = ψ s * ψ t := by
    intro s hs t ht
    apply hcancel
    rw [← e _ (Γ.mul_mem hs ht), map_mul]
    show h s (h t x) = _
    rw [e t ht]
    simp only [map_mul, hfix, e s hs]
    ring
  have hone : ψ 1 = 1 := by
    apply hcancel
    have h1x : h 1 x = x := by rw [map_one]; try rfl
    rw [← e 1 Γ.one_mem, h1x, map_one, one_mul]
  have hsmall : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by norm_num))
  have hn1 : ∀ s ∈ Γ, ‖ψ s‖ = 1 := by
    intro s hs
    have h2 : ‖ψ s - 1‖ < 1 := (h1 s hs).trans_lt hsmall
    have h3 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : ℚ_[p]))
      (y := ψ s - 1) (by rw [norm_one]; exact h2.ne')
    have h4 : (1 : ℚ_[p]) + (ψ s - 1) = ψ s := by ring
    rw [h4, norm_one, max_eq_left h2.le] at h3
    exact h3
  have hne0 : ∀ s ∈ Γ, ψ s ≠ 0 := by
    intro s hs h0; have := hn1 s hs; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hinv : ∀ s ∈ Γ, ψ s⁻¹ = (ψ s)⁻¹ := by
    intro s hs
    have := hmul s hs s⁻¹ (Γ.inv_mem hs)
    rw [mul_inv_cancel, hone] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  have hsubmul : ∀ s ∈ Γ, ∀ t ∈ Γ, ‖ψ (s * t) - 1‖ ≤ max ‖ψ s - 1‖ ‖ψ t - 1‖ := by
    intro s hs t ht
    rw [hmul s hs t ht, show ψ s * ψ t - 1 = (ψ s - 1) * ψ t + (ψ t - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ le_rfl)
    rw [norm_mul, hn1 t ht, mul_one]
  have hsubinv : ∀ s ∈ Γ, ‖ψ s⁻¹ - 1‖ = ‖ψ s - 1‖ := by
    intro s hs
    have e1 : (ψ s)⁻¹ - 1 = (ψ s)⁻¹ * (1 - ψ s) := by
      rw [mul_sub, inv_mul_cancel₀ (hne0 s hs), mul_one]
    rw [hinv s hs, e1, norm_mul, norm_inv, hn1 s hs, inv_one, one_mul, norm_sub_rev]
  have hψpow : ∀ k : ℕ, ψ (γ ^ k) = ψ γ ^ k := by
    intro k; induction k with
    | zero => simp [hone]
    | succ k ih => rw [pow_succ, hmul _ (Γ.pow_mem hγ k) _ hγ, ih, pow_succ]
  by_contra hc
  have hc0 : ψ γ - 1 ≠ 0 := sub_ne_zero.2 hc
  obtain ⟨a, ha2, ha⟩ : ∃ a : ℕ, 2 ≤ a ∧ ‖ψ γ - 1‖ = ((p : ℝ) ^ a)⁻¹ := by
    have hv := Padic.norm_eq_zpow_neg_valuation hc0
    have hle := h1 γ hγ
    have hv2 : 2 ≤ (ψ γ - 1).valuation := by
      have h5 : (p : ℝ) ^ (-(ψ γ - 1).valuation) ≤ (p : ℝ) ^ (-2 : ℤ) := by
        rw [← hv]; simpa [_root_.zpow_neg] using hle
      have := (zpow_le_zpow_iff_right₀ hp1).1 h5
      omega
    refine ⟨(ψ γ - 1).valuation.toNat, by omega, ?_⟩
    rw [hv, _root_.zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hlev : ∀ j : ℕ, ‖ψ γ ^ (p ^ j) - 1‖ = ((p : ℝ) ^ (a + j))⁻¹ := by
    intro j; induction j with
    | zero => simpa using ha
    | succ j ih =>
      have := padic_norm_one_add_pow_prime_sub_one (ψ γ ^ (p ^ j) - 1) (a + j) (by omega) ih
      have e1 : (1 : ℚ_[p]) + (ψ γ ^ p ^ j - 1) = ψ γ ^ p ^ j := by ring
      rw [e1, ← pow_mul, ← pow_succ] at this
      rw [← add_assoc]; exact this
  obtain ⟨G, hmemG⟩ : ∃ G : ℕ → Subgroup (Gp p),
      ∀ j s, s ∈ G j ↔ s ∈ Γ ∧ ‖ψ s - 1‖ ≤ ((p : ℝ) ^ (a + j))⁻¹ :=
    ⟨fun j =>
      { carrier := {s | s ∈ Γ ∧ ‖ψ s - 1‖ ≤ ((p : ℝ) ^ (a + j))⁻¹}
        mul_mem' := by
          rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
          exact ⟨Γ.mul_mem hs ht, (hsubmul s hs t ht).trans (max_le hs' ht')⟩
        one_mem' := ⟨Γ.one_mem, by rw [hone, sub_self, norm_zero]; positivity⟩
        inv_mem' := by
          rintro s ⟨hs, hs'⟩
          exact ⟨Γ.inv_mem hs, (hsubinv s hs).le.trans hs'⟩ }, fun _ _ => Iff.rfl⟩
  have hGΓ : ∀ j, G j ≤ Γ := fun j s hs => ((hmemG j s).1 hs).1
  have hrlt : ∀ j, ((p : ℝ) ^ (a + (j + 1)))⁻¹ < ((p : ℝ) ^ (a + j))⁻¹ := fun j =>
    (inv_lt_inv₀ (pow_pos hp0 _) (pow_pos hp0 _)).2 (pow_lt_pow_right₀ hp1 (by omega))
  have hmono : ∀ j, G (j + 1) ≤ G j := fun j s hs =>
    (hmemG j s).2 ⟨((hmemG _ s).1 hs).1, ((hmemG _ s).1 hs).2.trans (hrlt j).le⟩
  have hnrm : ∀ j, ∀ s ∈ G j, γ⁻¹ * s * γ ∈ G j := by
    intro j s hs
    obtain ⟨hs1, hs2⟩ := (hmemG j s).1 hs
    have hγi := Γ.inv_mem hγ
    refine (hmemG j _).2 ⟨Γ.mul_mem (Γ.mul_mem hγi hs1) hγ, ?_⟩
    rw [hmul _ (Γ.mul_mem hγi hs1) _ hγ, hmul _ hγi _ hs1, hinv γ hγ,
      mul_comm (ψ γ)⁻¹, mul_assoc, inv_mul_cancel₀ (hne0 γ hγ), mul_one]
    exact hs2
  have hpw : ∀ j, γ ^ p ^ j ∈ G j := fun j =>
    (hmemG j _).2 ⟨Γ.pow_mem hγ _, by rw [hψpow]; exact (hlev j).le⟩
  have hψg : ∀ j i : ℕ, ψ ((γ ^ p ^ j) ^ i) = (ψ γ ^ p ^ j) ^ i := by
    intro j i; rw [← pow_mul, hψpow, pow_mul]
  have hgen : ∀ j, ∀ s ∈ G j, ∃ i : ℕ, i < p ∧ ((γ ^ p ^ j) ^ i)⁻¹ * s ∈ G (j + 1) := by
    intro j s hs
    obtain ⟨hs1, hs2⟩ := (hmemG j s).1 hs
    obtain ⟨i, hip, hi'⟩ :=
      exists_lt_prime_norm_sub_one_add_pow_le (ψ s - 1) (ψ γ ^ p ^ j - 1) (a + j) (by omega) (hlev j) hs2
    have hgm : (γ ^ p ^ j) ^ i ∈ Γ := Γ.pow_mem (Γ.pow_mem hγ _) _
    refine ⟨i, hip, (hmemG _ _).2 ⟨Γ.mul_mem (Γ.inv_mem hgm) hs1, ?_⟩⟩
    rw [hmul _ (Γ.inv_mem hgm) _ hs1, hinv _ hgm, hψg]
    have e1 : (1 : ℚ_[p]) + (ψ γ ^ p ^ j - 1) = ψ γ ^ p ^ j := by ring
    rw [e1] at hi'
    have hw : ‖(ψ γ ^ p ^ j) ^ i‖ = 1 := by rw [norm_pow, norm_pow, hn1 γ hγ, one_pow, one_pow]
    have hw0 : (ψ γ ^ p ^ j) ^ i ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hw; exact zero_ne_one hw
    have e2 : ((ψ γ ^ p ^ j) ^ i)⁻¹ * ((ψ s - 1) - ((ψ γ ^ p ^ j) ^ i - 1))
        = ((ψ γ ^ p ^ j) ^ i)⁻¹ * ψ s - ((ψ γ ^ p ^ j) ^ i)⁻¹ * (ψ γ ^ p ^ j) ^ i := by ring
    rw [inv_mul_cancel₀ hw0] at e2
    rw [← e2, norm_mul, norm_inv, hw, inv_one, one_mul, ← add_assoc]
    exact hi'
  have hrel : ∀ j, (G (j + 1)).relIndex (G j) = p := by
    intro j
    have hgG : ∀ i : ℕ, (γ ^ p ^ j) ^ i ∈ G j := fun i => (G j).pow_mem (hpw j) i
    let f : Fin p → (G j) ⧸ (G (j + 1)).subgroupOf (G j) :=
      fun i => QuotientGroup.mk ⟨(γ ^ p ^ j) ^ (i : ℕ), hgG i⟩
    have key : ∀ i i' : Fin p, (i : ℕ) < i' → f i ≠ f i' := by
      intro i i' hlt heq
      have h6 := QuotientGroup.eq.1 heq
      rw [Subgroup.mem_subgroupOf] at h6
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h6
      have e2 : ((γ ^ p ^ j) ^ (i : ℕ))⁻¹ * (γ ^ p ^ j) ^ (i' : ℕ)
          = (γ ^ p ^ j) ^ ((i' : ℕ) - i) := by
        conv_lhs => rw [show (i' : ℕ) = i + ((i' : ℕ) - i) by omega, pow_add]
        rw [inv_mul_cancel_left]
      rw [e2] at h6
      have h7 := ((hmemG _ _).1 h6).2
      rw [hψg] at h7
      have hk := padic_norm_one_add_pow_sub_one_of_lt_prime (ψ γ ^ p ^ j - 1) (a + j) (by omega) (hlev j) ((i' : ℕ) - i)
        (by omega) (by have := i'.isLt; omega)
      have e1 : (1 : ℚ_[p]) + (ψ γ ^ p ^ j - 1) = ψ γ ^ p ^ j := by ring
      rw [e1] at hk
      rw [hk] at h7
      linarith [hrlt j]
    have hf : Function.Bijective f := by
      constructor
      · intro i i' hii
        rcases lt_trichotomy (i : ℕ) i' with h8 | h8 | h8
        · exact absurd hii (key i i' h8)
        · exact Fin.ext h8
        · exact absurd hii.symm (key i' i h8)
      · intro q
        induction q using QuotientGroup.induction_on with
        | H s =>
          obtain ⟨i, hip, hi'⟩ := hgen j s s.2
          refine ⟨⟨i, hip⟩, ?_⟩
          apply QuotientGroup.eq.2
          rw [Subgroup.mem_subgroupOf]
          simpa using hi'
    rw [Subgroup.relIndex, Subgroup.index_eq_card, ← Nat.card_eq_of_bijective f hf,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨eI, heI⟩ : ∃ eI : ℕ, eI = (G 0).index := ⟨_, rfl⟩
  have hind : ∀ j, (G j).index = eI * p ^ j := by
    intro j; induction j with
    | zero => simp [heI]
    | succ j ih => rw [← Subgroup.relIndex_mul_index (hmono j), hrel j, ih]; ring
  have heI0 : eI ≠ 0 := by
    rw [heI, ← Subgroup.relIndex_mul_index (hGΓ 0)]
    refine mul_ne_zero ?_ Subgroup.FiniteIndex.index_ne_zero
    haveI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hZ : ∀ s ∈ Γ, ‖ψ s‖ ≤ 1 := fun s hs => (hn1 s hs).le
    let u : Γ → ℤ_[p] := fun s => show ℤ_[p] from ⟨ψ s, hZ s s.2⟩
    have hu : ∀ s, ((u s : ℤ_[p]) : ℚ_[p]) = ψ s := fun s => rfl
    let φ : Γ →* ZMod (p ^ a) :=
      { toFun := fun s => PadicInt.toZModPow a (u s)
        map_one' := by
          have : u 1 = 1 := Subtype.ext (by rw [hu]; simp [hone])
          simp only [this, map_one]
        map_mul' := by
          intro s t
          have : u (s * t) = u s * u t := Subtype.ext (by
            rw [hu, PadicInt.coe_mul, hu, hu, Subgroup.coe_mul, hmul s s.2 t t.2])
          simp only [this, map_mul] }
    have hker : φ.ker ≤ (G 0).subgroupOf Γ := by
      intro s hs
      rw [MonoidHom.mem_ker] at hs
      rw [Subgroup.mem_subgroupOf]
      refine (hmemG 0 _).2 ⟨s.2, ?_⟩
      have h9 : u s - 1 ∈ RingHom.ker (PadicInt.toZModPow a : ℤ_[p] →+* ZMod (p ^ a)) := by
        rw [RingHom.mem_ker, map_sub, map_one]; exact sub_eq_zero.2 hs
      rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h9
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, hu] at h9
      simpa [_root_.zpow_neg] using h9
    haveI : Finite (ZMod (p ^ a))ˣ :=
      Finite.of_injective (fun v : (ZMod (p ^ a))ˣ => (v : ZMod (p ^ a))) (fun _ _ h => Units.ext h)
    haveI : φ.toHomUnits.ker.FiniteIndex := inferInstance
    haveI : φ.ker.FiniteIndex := by rw [← MonoidHom.ker_toHomUnits]; infer_instance
    haveI : ((G 0).subgroupOf Γ).FiniteIndex := Subgroup.finiteIndex_of_le hker
    rw [Subgroup.relIndex]
    exact Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 4 * eI + 1 := ⟨_, rfl⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((p : ℝ) ^ (a + m))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact inv_pos.2 (pow_pos hp0 _)
  obtain ⟨x', hx'⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt x
    (mul_pos hr0 hxpos)
  rw [dist_eq_norm] at hx'
  have hD : ∀ s ∈ G m, ‖s x' - x'‖ ≤ r * ‖x‖ := by
    intro s hs
    obtain ⟨hsΓ, hsn⟩ := (hmemG m s).1 hs
    rw [← hr] at hsn
    rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, ← hh.2]
    have e1 : h s (x' : ℂ_[p]) - (x' : ℂ_[p]) = h s ((x' : ℂ_[p]) - x)
        + algebraMap ℚ_[p] ℂ_[p] (ψ s - 1) * x + (x - (x' : ℂ_[p])) := by
      rw [map_sub, e s hsΓ, map_sub, map_one]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) hx'.le)
    · rw [hh.1, norm_sub_rev]; exact hx'.le
    · rw [norm_mul, hnC]; exact mul_le_mul_of_nonneg_right hsn (norm_nonneg _)
  obtain ⟨xm, hxmfix, hxm⟩ := ax_lemma (G m) x' hD
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (p : ℝ) ^ 2 * r := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact mul_pos (pow_pos hp0 2) hr0
  have hrδ : r ≤ δ := by rw [hδ]; exact le_mul_of_one_le_left hr0.le (one_le_pow₀ hp1.le)
  have hpr : (p : ℝ) ^ (a + m) * r = 1 := by rw [hr]; exact mul_inv_cancel₀ (pow_ne_zero _ hpne)
  have hδ1 : δ < 1 := by
    have h10 : (p : ℝ) ^ 2 < (p : ℝ) ^ (a + m) := pow_lt_pow_right₀ hp1 (by omega)
    rw [hδ]; linarith [mul_lt_mul_of_pos_right h10 hr0]
  have hxxm : ‖x - (xm : ℂ_[p])‖ ≤ δ * ‖x‖ := by
    have e1 : x - (xm : ℂ_[p]) = (x - (x' : ℂ_[p])) + ((x' - xm : PadicAlgCl p) : ℂ_[p]) := by
      rw [UniformSpace.Completion.coe_sub]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hx'.le.trans (mul_le_mul_of_nonneg_right hrδ hxpos.le)
    · rw [PadicComplex.norm_extends, hδ, mul_assoc]; exact hxm
  have hlt : ‖(xm : ℂ_[p]) - x‖ < ‖x‖ := by
    rw [norm_sub_rev]; exact hxxm.trans_lt (mul_lt_of_lt_one_left hxpos hδ1)
  have hxmn : ‖xm‖ = ‖x‖ := by
    rw [← PadicComplex.norm_extends]
    have e3 : (xm : ℂ_[p]) = x + ((xm : ℂ_[p]) - x) := by ring
    rw [e3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hxm0 : xm ≠ 0 := by intro h0; rw [h0, norm_zero] at hxmn; linarith
  have hA0 : algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ≠ 0 := by
    intro h0; have := hnA (ψ γ); rw [h0, norm_zero, hn1 γ hγ] at this; exact zero_ne_one this
  have hgx : ‖γ xm - algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * xm‖ ≤ δ * ‖xm‖ := by
    rw [hxmn, ← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.coe_mul, ← hh.2, ← halg]
    have e1 : h γ (xm : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] (ψ γ) * (xm : ℂ_[p])
        = h γ ((xm : ℂ_[p]) - x) + algebraMap ℚ_[p] ℂ_[p] (ψ γ) * (x - (xm : ℂ_[p])) := by
      rw [map_sub, e γ hγ]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hh.1, norm_sub_rev]; exact hxxm
    · rw [norm_mul, hnC, hn1 γ hγ, one_mul]; exact hxxm
  have hC0 : algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * xm ≠ 0 := mul_ne_zero hA0 hxm0
  obtain ⟨y, hy⟩ : ∃ y : PadicAlgCl p,
      y = γ xm / (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * xm) - 1 := ⟨_, rfl⟩
  have hyn : ‖y‖ ≤ δ := by
    have e4 : γ xm / (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * xm) - 1
        = (γ xm - algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * xm)
          / (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * xm) := by
      rw [sub_div, div_self hC0]
    rw [hy, e4, norm_div, norm_mul, hnA, hn1 γ hγ, one_mul, div_le_iff₀ (norm_pos_iff.2 hxm0)]
    exact hgx
  have hyfix : ∀ s ∈ G m, s y = y := by
    intro s hs
    have hs' : γ⁻¹ * s * γ ∈ G m := hnrm m s hs
    have h11 : s (γ xm) = γ xm := by
      rw [← AlgEquiv.mul_apply, show s * γ = γ * (γ⁻¹ * s * γ) by group, AlgEquiv.mul_apply,
        hxmfix _ hs']
    rw [hy, map_sub, map_div₀, map_mul, h11, AlgEquiv.commutes, hxmfix s hs, map_one]
  have hXne : ∀ N : ℕ, (γ ^ N) xm ≠ 0 := fun N h0 =>
    hxm0 ((γ ^ N).injective (by rw [h0, map_zero]))
  have h1y : 1 + y = γ xm / (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * xm) := by rw [hy]; ring
  have htel : ∀ N : ℕ, (∏ i ∈ Finset.range N, (γ ^ i) (1 + y))
      * algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ N * xm = (γ ^ N) xm := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have e5 : (γ ^ N) (1 + y) * (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * (γ ^ N) xm)
          = (γ ^ (N + 1)) xm := by
        rw [h1y, map_div₀, map_mul, AlgEquiv.commutes, ← AlgEquiv.mul_apply, ← pow_succ]
        exact div_mul_cancel₀ _ (mul_ne_zero hA0 (hXne N))
      rw [Finset.prod_range_succ, pow_succ]
      calc (∏ i ∈ Finset.range N, (γ ^ i) (1 + y)) * (γ ^ N) (1 + y)
            * (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ N
              * algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ)) * xm
          = ((∏ i ∈ Finset.range N, (γ ^ i) (1 + y))
              * algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ N * xm)
            * ((γ ^ N) (1 + y) * algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ)) := by ring
        _ = (γ ^ N) xm * ((γ ^ N) (1 + y) * algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ)) := by
          rw [ih]
        _ = (γ ^ N) (1 + y) * (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) * (γ ^ N) xm) := by ring
        _ = _ := e5
  have hPf : ∀ N, ∏ i ∈ Finset.range N, (γ ^ i) (1 + y)
      = ∏ i ∈ Finset.range N, (1 + (γ ^ i) y) :=
    fun N => Finset.prod_congr rfl (fun i _ => by rw [map_add, map_one])
  have hP : ∏ i ∈ Finset.range (p ^ m), (1 + (γ ^ i) y)
      = (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ (p ^ m))⁻¹ := by
    rw [← hPf]
    have h12 := htel (p ^ m)
    rw [hxmfix _ (hpw m)] at h12
    apply eq_inv_of_mul_eq_one_left
    apply mul_right_cancel₀ hxm0
    rw [h12, one_mul]
  have hT := trace_gain hi G heI0 hind hnrm hpw
    (fun j s hs => by
      obtain ⟨i, -, hi'⟩ := hgen j s hs
      exact ⟨i, _, hi', (mul_inv_cancel_left _ _).symm⟩) m hyfix
  obtain ⟨-, hE2⟩ := norm_prod_one_add_sub_one_sub_sum_le (fun i => (γ ^ i) y) δ hδ1.le
    (fun i => (hiso _ _).trans_le hyn) (p ^ m)
  rw [hP] at hE2
  have hρ : ((p : ℝ) ^ (-(1 / (2 * eI : ℝ)))) ^ m < ((p : ℝ) ^ 2)⁻¹ := by
    have he0 : (0 : ℝ) < eI := by exact_mod_cast Nat.pos_of_ne_zero heI0
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / (2 * eI : ℝ)))) m, ← Real.rpow_mul hp0.le,
      ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_neg hp0.le]
    apply Real.rpow_lt_rpow_of_exponent_lt hp1
    rw [hm]; push_cast
    rw [neg_mul, neg_lt_neg_iff, one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith
  have hkey : ‖(algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ (p ^ m))⁻¹ - 1‖ = r := by
    have e6 : (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ (p ^ m))⁻¹ - 1
        = algebraMap ℚ_[p] (PadicAlgCl p) ((ψ γ ^ p ^ m)⁻¹ * (1 - ψ γ ^ p ^ m)) := by
      rw [map_mul, map_inv₀, map_sub, map_one, map_pow, mul_sub, mul_one,
        inv_mul_cancel₀ (pow_ne_zero _ hA0)]
    rw [e6, hnA, norm_mul, norm_inv, norm_pow, hn1 γ hγ, one_pow, inv_one, one_mul, norm_sub_rev,
      hlev m, hr]
  have hmain : r ≤ max (δ ^ 2) (((p : ℝ) ^ (-(1 / (2 * eI : ℝ)))) ^ m * δ) := by
    rw [← hkey]
    have e7 : (algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ (p ^ m))⁻¹ - 1
        = ((algebraMap ℚ_[p] (PadicAlgCl p) (ψ γ) ^ (p ^ m))⁻¹ - 1
            - ∑ i ∈ Finset.range (p ^ m), (γ ^ i) y) + ∑ i ∈ Finset.range (p ^ m), (γ ^ i) y := by
      ring
    rw [e7]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hE2 ?_)
    exact hT.trans (mul_le_mul_of_nonneg_left hyn (by positivity))
  have hA1 : δ ^ 2 < r := by
    have h13 : (p : ℝ) ^ 4 < (p : ℝ) ^ (a + m) := pow_lt_pow_right₀ hp1 (by omega)
    have h14 := mul_lt_mul_of_pos_right h13 (pow_pos hr0 2)
    calc δ ^ 2 = (p : ℝ) ^ 4 * r ^ 2 := by rw [hδ]; ring
      _ < (p : ℝ) ^ (a + m) * r ^ 2 := h14
      _ = r := by rw [sq, ← mul_assoc, hpr, one_mul]
  have hA2 : ((p : ℝ) ^ (-(1 / (2 * eI : ℝ)))) ^ m * δ < r := by
    calc ((p : ℝ) ^ (-(1 / (2 * eI : ℝ)))) ^ m * δ < ((p : ℝ) ^ 2)⁻¹ * δ :=
          mul_lt_mul_of_pos_right hρ hδ0
      _ = r := by rw [hδ, inv_mul_cancel_left₀ (pow_ne_zero 2 hpne)]
  exact absurd hmain (not_le.2 (max_lt hA1 hA2))

end MumfordTateTateForms
