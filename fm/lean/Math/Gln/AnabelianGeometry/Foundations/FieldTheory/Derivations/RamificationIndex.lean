import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.SeparableExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.InertiaLift
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RamificationIndexFormula
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations SeparableExtension InertiaLift
variable {K : Type} [Field K] {p : ℕ} {H U N : Subgroup (GK K)} {s : ClosureValuationSubring K} {t τ w : Cl K}
theorem alt' (g : GK K) (a b : Cl K) : (act g s).valuation a < (act g s).valuation b ↔ s.valuation (g⁻¹ a) < s.valuation (g⁻¹ b) := by
  rw [← not_le, ale, not_le]
theorem mk_iff {s' : ClosureValuationSubring K} : mk U s = mk U s' ↔ ∃ g ∈ U, act g s = s' := by
  rw [← (eqv U).eqvGen_iff]; exact Quot.eq
section T
variable [Fintype (H ⧸ U.subgroupOf H)]
theorem trc {θ a ρ : Cl K} (hρ : ProductFormulaTraceTheory.IsSeparableFixedBy H ρ) (ρ0 : ρ ≠ 0)
    (h : ∀ g ∈ H, (act g s).valuation (θ - if mk U (act g s) = mk U s then a else 0) < (act g s).valuation ρ) :
    s.valuation (∑ q : H ⧸ U.subgroupOf H, ap q θ - ∑ q : H ⧸ U.subgroupOf H with mk U (act q.out.1⁻¹ s) = mk U s, ap q a) < s.valuation ρ := by
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine s.valuation.map_sum_lt (by simpa using ρ0) fun q _ => ?_
  have := h _ (H.inv_mem q.out.2)
  rw [alt', inv_inv, hρ.2 _ q.out.2, map_sub, apply_ite q.out.1, map_zero] at this
  exact this
theorem tr0 (E : LocalFrobeniusFacts p K) [Fact p.Prime] [CharP K p] (hU : IsOpenGaloisSubgroup₂ U) (hl : U ≤ H) (hs : s ≠ ⊤) (hp : ¬ p ∣ U.relIndex (H ⊓ InertiaGroupAt s)) (hw : ProductFormulaTraceTheory.IsSeparableFixedBy U w)
    (hw' : ProductFormulaTraceTheory.IsSeparableFixedBy (H ⊓ InertiaGroupAt s) w) (w0 : w ≠ 0) : ∃ b, ProductFormulaTraceTheory.IsSeparableFixedBy U b ∧ b ∈ s ∧
      s.valuation (∑ q : H ⧸ U.subgroupOf H with mk U (act q.out.1⁻¹ s) = mk U s, ap q (b * w)) = s.valuation w := by
  by_contra hc
  push Not at hc
  have hi := (E U hU s hs).2.2.2.1
  have : ∀ q : H ⧸ U.subgroupOf H, ∃ g : H, (∀ a, g.1 a ∈ s ↔ a ∈ s) ∧ (mk U (act q.out.1⁻¹ s) = mk U s → QuotientGroup.mk g = q) := fun q => by
    by_cases h : mk U (act q.out.1⁻¹ s) = mk U s
    · obtain ⟨u, hu, e⟩ := mk_iff.1 h
      refine ⟨q.out * (⟨u, hl hu⟩ : H)⁻¹, fun a => ?_, fun _ => by
        rw [QuotientGroup.mk_mul_of_mem _ (inv_mem (show (⟨u, hl hu⟩ : H) ∈ U.subgroupOf H from hu)), QuotientGroup.out_eq']⟩
      conv_rhs => rw [← e, mem_act, mem_act, inv_inv]
      rfl
    · exact ⟨1, fun _ => Iff.rfl, fun e => absurd e h⟩
  choose g g1 g2 using this
  let B : Submonoid (Cl K) := (LL U).toSubalgebra.toSubmonoid ⊓ s.toSubring.toSubmonoid
  let ψ : ∀ g : GK K, (∀ a, g a ∈ s ↔ a ∈ s) → B →* IsLocalRing.ResidueField s := fun g h => (IsLocalRing.residue s).toMonoidHom.comp
    { toFun := fun b => ⟨g b, (h _).2 b.2.2⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g a.1 b.1) }
  have hr : ∀ x : s, IsLocalRing.residue s x = 0 ↔ s.valuation x < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have v0 : 0 < s.valuation w := zero_lt_iff.2 (by simpa using w0)
  have cm : ∀ q, (g q).1 w / w ∈ s := fun q => by rw [← s.valuation_le_one_iff, map_div₀, iso (g1 q), div_self v0.ne']
  have hd := sum_coeff_character_fiber_eq_zero (Finset.univ.filter fun q : H ⧸ U.subgroupOf H => mk U (act q.out.1⁻¹ s) = mk U s) (fun q => ψ _ (g1 q))
    (fun q => IsLocalRing.residue s ⟨_, cm q⟩) (fun b => by
      have := hc b ((fx _).2 b.2.1) b.2.2
      let x : (H ⧸ U.subgroupOf H) → s := fun q => ⟨_, cm q⟩ * ⟨_, (g1 q _).2 b.2.2⟩
      refine (map_sum (IsLocalRing.residue s) x _).symm.trans ((hr _).2 (lt_of_le_of_ne (s.valuation_le_one _) fun e => this ?_))
      rw [← div_eq_one_iff_eq v0.ne', ← map_div₀, ← e, AddSubmonoidClass.coe_finsetSum, Finset.sum_div]
      refine congrArg _ (Finset.sum_congr rfl fun q hq => ?_)
      conv_lhs => rw [← g2 q (Finset.mem_filter.1 hq).2, ap_mk _ ((fx _).2 (mul_mem b.2.1 ((fx _).1 hw))), map_mul, mul_div_assoc, mul_comm]
      rfl) (ψ 1 fun _ => Iff.rfl)
  have := fi hU
  have := Fintype.ofFinite (↥(H ⊓ InertiaGroupAt s) ⧸ U.subgroupOf (H ⊓ InertiaGroupAt s))
  have k1 : ∀ q, ψ _ (g1 q) = ψ 1 (fun _ => Iff.rfl) ↔ ∀ b, ProductFormulaTraceTheory.IsSeparableFixedBy U b → b ∈ s → s.valuation ((g q).1 b - b) < 1 := fun q => by
    have : ∀ b : B, ψ _ (g1 q) b = ψ 1 (fun _ => Iff.rfl) b ↔ s.valuation ((g q).1 b - b) < 1 := fun b =>
      sub_eq_zero.symm.trans ((Eq.congr_left (map_sub (IsLocalRing.residue s) _ _).symm).trans (hr _))
    rw [MonoidHom.ext_iff]
    exact ⟨fun h b a c => (this ⟨b, (fx _).1 a, c⟩).1 (h _), fun h b => (this b).2 (h _ ((fx _).2 b.2.1) b.2.2)⟩
  let em := Subgroup.quotientSubgroupOfEmbeddingOfLE U (inf_le_left : H ⊓ InertiaGroupAt s ≤ H)
  have k2 : ∀ i : ↥(H ⊓ InertiaGroupAt s), mk U (act (em i).out.1⁻¹ s) = mk U s ∧ ∀ b, ProductFormulaTraceTheory.IsSeparableFixedBy U b → (g (em i)).1 b = i.1 b := fun i => by
    have e : mk U (act (em i).out.1⁻¹ s) = mk U s := by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) ⟨i.1, i.2.1⟩
      refine mk_iff.2 ⟨u.1.1, u.2, ?_⟩
      rw [show (em i).out = _ from hu, ← act_mul]
      ext a
      rw [mem_act, ← ((hi _).1 i.2.2).1 a]; simp
    exact ⟨e, fun b hb => by rw [← ap_mk _ hb, g2 _ e]; exact ap_mk ⟨i.1, i.2.1⟩ hb⟩
  rw [Finset.sum_congr (s₂ := Finset.univ.map em) (g := fun _ => 1), Finset.sum_const, Finset.card_map, nsmul_one] at hd
  · have : CharP s p := s.subtype.charP Subtype.val_injective p
    have : CharP (IsLocalRing.ResidueField s) p := CharP.of_ringHom_of_ne_zero (IsLocalRing.residue s) p (Fact.out : p.Prime).ne_zero
    rw [CharP.cast_eq_zero_iff _ p] at hd
    exact hp (by simpa [Subgroup.relIndex, Subgroup.index] using hd)
  · ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, k1, Finset.mem_map]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨u, hu, e⟩ := real (p := p) hU (g1 q) b
      exact ⟨QuotientGroup.mk ⟨_, H.mul_mem (g q).2 (hl hu), e⟩, (QuotientGroup.mk_mul_of_mem (g q) (show (⟨u, hl hu⟩ : H) ∈ U.subgroupOf H from hu)).trans (g2 q a)⟩
    · rintro ⟨⟨i⟩, rfl⟩
      exact ⟨(k2 i).1, fun b a c => ((k2 i).2 b a).symm ▸ ((hi _).1 i.2.2).2 b c⟩
  · intro q hq
    obtain ⟨⟨i⟩, -, rfl⟩ := Finset.mem_map.1 hq
    rw [← map_one (IsLocalRing.residue s)]
    exact congrArg _ (Subtype.ext ((div_eq_one_iff_eq w0).2 (((k2 i).2 w hw).trans (hw'.2 _ i.2))))
end T
theorem idx (L : GaloisDiscreteIntegralDerivations K) (A : UniformizersAndApproximation K) (E : LocalFrobeniusFacts p K) [Fact p.Prime] [CharP K p] (hN : IsOpenGaloisSubgroup₂ N) [hn : N.Normal] (hl : N ≤ H) (hs : s ≠ ⊤) (ht : IsUniformizerFixedBy H s t)
    (hτ : IsUniformizerFixedBy N s τ) : s.valuation t = s.valuation τ ^ N.relIndex (H ⊓ InertiaGroupAt s) := by
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hl hN
  obtain ⟨h0, hd, -⟩ := (L N hN).2 s hs τ hτ
  obtain ⟨h1, -⟩ := (L H hH).2 s hs t ht
  have t0 : t ≠ 0 := by simpa using h1.ne'
  have an := zpow_right_strictAnti₀ h0 hτ.2.1
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ := hd t (fixedBy_of_le hl ht.1) t0
    have c0 : 0 < c := an.lt_iff_gt.1 (by simpa [← hc] using ht.2.1)
    lift c to ℕ using c0.le
    rw [zpow_natCast] at hc
    exact hc.le.trans (pow_le_pow_right_of_le_one' hτ.2.1.le
      (lower L E hN hs inf_le_right (fixedBy_of_le inf_le_left ht.1) (fixedBy_of_le hl ht.1) hτ (by exact_mod_cast c0) hc))
  have := fi hN
  have := Fintype.ofFinite (↥(H ⊓ InertiaGroupAt s) ⧸ N.subgroupOf (H ⊓ InertiaGroupAt s))
  have w1 := fixedBy_prod_cosets (H := H ⊓ InertiaGroupAt s) hτ.1
  have w2 : ProductFormulaTraceTheory.IsSeparableFixedBy N (∏ q : ↥(H ⊓ InertiaGroupAt s) ⧸ N.subgroupOf (H ⊓ InertiaGroupAt s), ap q τ) :=
    (fx _).2 (prod_mem fun q _ => (fx _).1 (fixedBy_apply_of_normalizes (fun u hu => hn.conj_mem' u hu _) hτ.1))
  have w3 : s.valuation (∏ q : ↥(H ⊓ InertiaGroupAt s) ⧸ N.subgroupOf (H ⊓ InertiaGroupAt s), ap q τ) = s.valuation τ ^ N.relIndex (H ⊓ InertiaGroupAt s) := by
    rw [map_prod, Finset.prod_congr (f := fun q => s.valuation (ap q τ)) rfl fun (q : ↥(H ⊓ InertiaGroupAt s) ⧸ N.subgroupOf (H ⊓ InertiaGroupAt s)) _ => iso (((E N hN s hs).2.2.2.1 _).1 q.out.2.2).1 τ]
    simp [Subgroup.relIndex, Subgroup.index]
  have m0 : N.relIndex (H ⊓ InertiaGroupAt s) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  generalize N.relIndex (H ⊓ InertiaGroupAt s) = m at *
  generalize ∏ q : ↥(H ⊓ InertiaGroupAt s) ⧸ N.subgroupOf (H ⊓ InertiaGroupAt s), ap q τ = w at *
  let J := H ⊓ MulAction.stabilizer (GK K) w
  have hJ : IsOpenGaloisSubgroup₂ J := Subgroup.isOpen_mono (le_inf hl w2.2) hN
  have := fi hJ
  have := Fintype.ofFinite (H ⧸ J.subgroupOf H)
  have wJ : ProductFormulaTraceTheory.IsSeparableFixedBy J w := ⟨w1.1, fun g hg => hg.2⟩
  obtain ⟨b, b1, -, b3⟩ := tr0 (H := H) E hJ inf_le_left hs (by
    rw [Subgroup.relIndex_eq_one.2 (le_inf inf_le_left w1.2), Nat.dvd_one]; exact (Fact.out : p.Prime).ne_one) wJ w1
    fun e => (pow_pos h0 m).ne (by rw [← w3, e, map_zero])
  have fρ : ProductFormulaTraceTheory.IsSeparableFixedBy H (t ^ m) := (fx _).2 (pow_mem ((fx _).1 ht.1) m)
  obtain ⟨θ, h2, h3⟩ := (A J hJ).2 {below s} (Set.finite_singleton _) (fun o => if o = mk J s then b * w else 0) (fun _ => t ^ m) fun o =>
    ⟨(fx _).2 (by split_ifs; exacts [mul_mem ((fx _).1 b1) ((fx _).1 wJ), zero_mem _]), fixedBy_of_le inf_le_left fρ, pow_ne_zero _ t0⟩
  have := (trc fρ (pow_ne_zero _ t0) fun g _ => h3 _ (act_ne g hs) (below_act g s)).trans_le (b := s.valuation (t ^ m)) (c := s.valuation w) (by
    rw [w3, map_pow]; exact pow_le_pow_left' (hτ.2.2 _ (fixedBy_of_le hl ht.1) ht.2.1) _)
  rw [← b3] at this
  have e := (Valuation.map_eq_of_sub_lt _ this).trans (b3.trans w3)
  exact e ▸ ht.2.2 _ (fixedBy_sum_cosets h2) (e ▸ pow_lt_one₀ zero_le hτ.2.1 m0)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RamificationIndexFormula
