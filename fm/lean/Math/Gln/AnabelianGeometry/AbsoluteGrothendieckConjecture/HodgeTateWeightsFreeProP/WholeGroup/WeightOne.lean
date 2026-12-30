import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.WholeGroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.ConstantTerms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.W

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem mem_level_zero_subgroup {F : Type} [Group F] [TopologicalSpace F] (u : F) : u ∈ zmodPrimePowHomKernel p F 0 := by
  simp only [zmodPrimePowHomKernel]
  rw [Subgroup.mem_iInf]
  intro f
  rw [MonoidHom.mem_ker]
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim (α := ZMod (p ^ 0)) _ _

theorem dense_closure_pair_of_free_pro_p {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [TotallyDisconnectedSpace F] {x y : F} (hF : isFreeProPOnPair p F x y) :
    Dense (Subgroup.closure ({x, y} : Set F) : Set F) := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨u, hu⟩
  have hU' : IsOpen ((fun v => u * v) ⁻¹' U) := hU.preimage (continuous_const_mul u)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU'
    (by simpa using hu)
  set N' : Subgroup F := N.toOpenSubgroup.toSubgroup with hN'
  have : N'.Normal := N.isNormal'
  have hNo : IsOpen (N' : Set F) := N.toOpenSubgroup.isOpen'
  obtain ⟨n, hn⟩ := hF.1 N' hNo inferInstance
  have hcard : Nat.card (F ⧸ N') = p ^ n := hn
  have : Finite (F ⧸ N') :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hpg : IsPGroup p (F ⧸ N') := IsPGroup.of_card hcard
  set q : F →* F ⧸ N' := QuotientGroup.mk' N' with hqdef
  set K : Subgroup (F ⧸ N') := Subgroup.closure ({q x, q y} : Set (F ⧸ N')) with hK
  have hKp : IsPGroup p K := hpg.to_subgroup K
  have hxK : q x ∈ K := Subgroup.subset_closure (by simp)
  have hyK : q y ∈ K := Subgroup.subset_closure (by simp)
  obtain ⟨f, hf, hfx, hfy⟩ := (hF.2 K hKp ⟨q x, hxK⟩ ⟨q y, hyK⟩).exists
  have hq : IsLocallyConstant (q : F → F ⧸ N') := by
    rw [IsLocallyConstant.iff_exists_open]
    intro a
    refine ⟨(fun v => a⁻¹ * v) ⁻¹' N', hNo.preimage (continuous_const_mul _), ?_, fun v hv => ?_⟩
    · simp [N'.one_mem]
    · exact (QuotientGroup.eq.2 hv).symm
  have hg : IsLocallyConstant (K.subtype.comp f : F → F ⧸ N') := by
    rw [MonoidHom.coe_comp]; exact hf.comp _
  have hgx : K.subtype.comp f x = q x := by
    show ((f x : K) : F ⧸ N') = q x
    rw [hfx]
  have hgy : K.subtype.comp f y = q y := by
    show ((f y : K) : F ⧸ N') = q y
    rw [hfy]
  have huniq : q = K.subtype.comp f :=
    (hF.2 (F ⧸ N') hpg (q x) (q y)).unique ⟨hq, rfl, rfl⟩ ⟨hg, hgx, hgy⟩
  have hKu : q u ∈ K := by rw [huniq]; exact (f u).2
  have hqu : q u ∈ (Subgroup.closure ({x, y} : Set F)).map q := by
    rw [MonoidHom.map_closure, Set.image_pair]
    exact hKu
  obtain ⟨w, hw, hwq⟩ := hqu
  have hmem : u⁻¹ * w ∈ N' := QuotientGroup.eq.1 hwq.symm
  refine ⟨w, ?_, hw⟩
  have := hN hmem
  simpa using this

theorem additive_eq_zero_of_apply_generators_eq_zero {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [TotallyDisconnectedSpace F] {x y : F} (hF : isFreeProPOnPair p F x y)
    {ψ : F → ℂ_[p]} (hc : Continuous ψ) (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (hx : ψ x = 0) (hy : ψ y = 0) : ψ = 0 := by
  have h1 : ψ 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    linear_combination -this
  have hinv : ∀ u, ψ u⁻¹ = -ψ u := fun u => by
    have := ha u⁻¹ u
    rw [inv_mul_cancel, h1] at this
    linear_combination -this
  let K : Subgroup F :=
    { carrier := {u | ψ u = 0}
      mul_mem' := fun {a b} (ha' : ψ a = 0) (hb' : ψ b = 0) => by
        show ψ (a * b) = 0
        rw [ha, ha', hb', add_zero]
      one_mem' := h1
      inv_mem' := fun {a} (ha' : ψ a = 0) => by
        show ψ a⁻¹ = 0
        rw [hinv, ha', neg_zero] }
  have hle : Subgroup.closure ({x, y} : Set F) ≤ K := by
    rw [Subgroup.closure_le]
    intro u hu
    rcases hu with rfl | rfl
    · exact hx
    · exact hy
  have hcl : IsClosed {u : F | ψ u = 0} := isClosed_eq hc continuous_const
  funext u
  have hu : u ∈ closure (Subgroup.closure ({x, y} : Set F) : Set F) := by
    rw [(dense_closure_pair_of_free_pro_p hF).closure_eq]; trivial
  exact (closure_minimal (fun v hv => hle hv) hcl) hu

theorem additive_conj_eq {F : Type} [Group F] {ψ : F → ℂ_[p]} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (g z : F) : ψ (g * z * g⁻¹) = ψ z := by
  have h1 : ψ 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    linear_combination -this
  have hinv : ψ g⁻¹ = -ψ g := by
    have := ha g⁻¹ g
    rw [inv_mul_cancel, h1] at this
    linear_combination -this
  rw [ha, ha, hinv]
  ring

theorem map_ofAdd_eq_mul_map_ofAdd_one {F : Type} [Group F] [TopologicalSpace F] {ψ : F → ℂ_[p]} (hc : Continuous ψ)
    (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) (e : Multiplicative ℤ_[p] →* F) (he : Continuous e)
    (a : ℤ_[p]) :
    ψ (e (Multiplicative.ofAdd a)) = (rankOneBaseCp p).ι a * ψ (e (Multiplicative.ofAdd 1)) := by
  have h1 : ψ 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    linear_combination -this
  let g : ℤ_[p] → ℂ_[p] := fun a => ψ (e (Multiplicative.ofAdd a))
  have hg : Continuous g := hc.comp (he.comp continuous_ofAdd)
  have hadd : ∀ a b, g (a + b) = g a + g b := fun a b => by
    simp only [g, ofAdd_add, map_mul, ha]
  have heq : g = fun a => (rankOneBaseCp p).ι a * g 1 := by
    refine PadicInt.denseRange_natCast.equalizer hg
      ((rankOneBaseCp p).ι_cont.mul continuous_const) (funext fun n => ?_)
    induction n with
    | zero =>
      simp only [Function.comp_apply, Nat.cast_zero, map_zero, zero_mul, g, ofAdd_zero,
        map_one, h1]
    | succ n ih =>
      simp only [Function.comp_apply] at ih ⊢
      rw [Nat.cast_succ, hadd, ih, map_add, map_one, add_mul, one_mul]
  exact congrFun heq a

theorem rankOneBaseCp_iota_units_zpow (u : ℤ_[p]ˣ) (k : ℤ) :
    (rankOneBaseCp p).ι ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]) = ((rankOneBaseCp p).ι (u : ℤ_[p])) ^ k := by
  calc (rankOneBaseCp p).ι ((u ^ k : ℤ_[p]ˣ) : ℤ_[p])
        = ((Units.map (rankOneBaseCp p).ι.toMonoidHom (u ^ k) : ℂ_[p]ˣ) : ℂ_[p]) := rfl
    _ = (((Units.map (rankOneBaseCp p).ι.toMonoidHom u) ^ k : ℂ_[p]ˣ) : ℂ_[p]) := by rw [map_zpow]
    _ = ((Units.map (rankOneBaseCp p).ι.toMonoidHom u : ℂ_[p]ˣ) : ℂ_[p]) ^ k :=
      Units.val_zpow_eq_zpow_val _ _
    _ = ((rankOneBaseCp p).ι (u : ℤ_[p])) ^ k := rfl

theorem eq_zero_of_cyclotomic_pow_mul_smul_eq_tate (hp3 : 3 ≤ p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (m : ℂ_[p]) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ σ ∈ H, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n * σ • m = m) : m = 0 := by
  have hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
    AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le (p := p) hp3)
  have hfix : ∀ σ ∈ H, inertiaCyclotomicCharVal p σ = 1 → σ • m = m := by
    intro σ hσ h1
    have := h σ hσ
    rwa [h1, map_one, one_pow, one_mul] at this
  have hlim : Tendsto (fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n * σ • m - m))
      (𝓝[{σ | σ ∈ H ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [h σ hσ.1, sub_self, mul_zero]
  have := AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.d0_scalar hD0 H hH m 0 n hfix hlim
  have hn' : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn
  exact (mul_eq_zero.1 this.symm).resolve_left hn'

theorem wholeGroupWeightOne_holds (p : ℕ) [Fact p.Prime] : wholeGroupWeightOne p := by
  intro H0 F _ _ _ _ _ _ x y ρ hp2 hF hM H k φ hH hHH0 hφ hE
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨⟨hφc, hφa⟩, hEig⟩ := hE
  have hV : ∀ u : F, u ∈ zmodPrimePowHomKernel p F 0 := mem_level_zero_subgroup
  set ψ : F → ℂ_[p] := fun u => φ ⟨u, hV u⟩ with hψdef
  have hψc : Continuous ψ := hφc.comp (continuous_id.subtype_mk _)
  have hψa : ∀ u v, ψ (u * v) = ψ u + ψ v := fun u v => hφa ⟨u, hV u⟩ ⟨v, hV v⟩
  have ha0 : ∀ σ : padicInertiaSubgroup p, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := fun σ =>
    ((inertiaCyclotomicChar p σ).isUnit.map (rankOneBaseCp p).ι).ne_zero
  have hsi : ∀ (σ : padicInertiaSubgroup p) (c : ℂ_[p]), σ • c⁻¹ = (σ • c)⁻¹ := fun σ c => smul_inv'' σ c
  have hcusp : k ≠ 1 → ∀ i, ψ (threeCusps x y i) = 0 := by
    intro hk i
    obtain ⟨e, he, he1, hc⟩ := hM i
    have hrel : ∀ σ ∈ H, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * ψ (threeCusps x y i) =
        (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ k * σ • ψ (threeCusps x y i) := by
      intro σ hσ
      obtain ⟨g, hg⟩ := hc ⟨σ, hHH0 hσ⟩
      have h1 := hEig ⟨σ, hHH0 hσ⟩ hσ ⟨threeCusps x y i, hV _⟩ (hV _)
      have h2 : ψ (ρ ⟨σ, hHH0 hσ⟩ (threeCusps x y i)) =
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * ψ (threeCusps x y i) := by
        rw [hg, additive_conj_eq hψa, map_ofAdd_eq_mul_map_ofAdd_one hψc hψa e he, he1]
      rw [← h2, ← rankOneBaseCp_iota_units_zpow]
      exact h1
    by_contra hC
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rcases n with _ | _ | n
      · refine hC (inv_eq_zero.1 (eq_zero_of_cyclotomic_pow_mul_smul_eq_tate hp3 hH (ψ (threeCusps x y i))⁻¹ 1 one_ne_zero
          fun σ hσ => ?_))
        have h := hrel σ hσ
        rw [Nat.cast_zero, zpow_zero, one_mul] at h
        rw [hsi, ← h, pow_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ (ha0 σ), one_mul]
      · exact hk (by simp)
      · refine hC (eq_zero_of_cyclotomic_pow_mul_smul_eq_tate hp3 hH (ψ (threeCusps x y i)) (n + 1) (by omega) fun σ hσ => ?_)
        have h := hrel σ hσ
        rw [zpow_natCast, pow_succ' _ (n + 1), mul_assoc] at h
        exact (mul_left_cancel₀ (ha0 σ) h).symm
    · refine hC (inv_eq_zero.1 (eq_zero_of_cyclotomic_pow_mul_smul_eq_tate hp3 hH (ψ (threeCusps x y i))⁻¹ (n + 1) (by omega)
        fun σ hσ => ?_))
      have h := hrel σ hσ
      rw [zpow_neg, zpow_natCast] at h
      have h' := congrArg (fun t => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n * t) h
      rw [← mul_assoc ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n) ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n)⁻¹,
        mul_inv_cancel₀ (pow_ne_zero _ (ha0 σ)), one_mul] at h'
      have hσC : σ • ψ (threeCusps x y i) =
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (n + 1) * ψ (threeCusps x y i) := by
        rw [← h', pow_succ, mul_assoc]
      rw [hsi, hσC, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ha0 σ)),
        one_mul]
  by_contra hk
  apply hφ
  have hx : ψ x = 0 := hcusp hk 0
  have hy : ψ y = 0 := hcusp hk 1
  have hψ0 : ψ = 0 := additive_eq_zero_of_apply_generators_eq_zero hF hψc hψa hx hy
  funext w
  have := congrFun hψ0 w.1
  simpa [ψ] using this

theorem hodgeTate_weights_level_zero (p : ℕ) [Fact p.Prime] : hodgeTateWeightsLevelZero p := by
  intro H0 F _ _ _ _ _ _ x y ρ hp2 hHyp H k φ hH hHH0 hφ hE
  exact Or.inr (wholeGroupWeightOne_holds p H0 F x y ρ hp2 hHyp.2.1 hHyp.2.2.2.1 H k φ hH hHH0 hφ hE)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.W
