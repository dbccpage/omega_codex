import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open MeasureTheory Topology
open scoped ENNReal Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G G' Λ Λ' : Type} [Group G] [Group G'] [Group Λ] [Group Λ'] [MeasurableSpace G] [MeasurableSpace G']

def Dom (j : Λ →* G) (γ : Λ) (E : Set G) : Prop := MeasurableSet E ∧ ∀ g, ∃! c, Commute c γ ∧ j c * g ∈ E

lemma Exact.inj {j : Λ →* G} {D : Set G} (h : Exact j D) : Function.Injective j := fun a b e => by
  obtain ⟨c, hc, -⟩ := h.2 1
  exact (h.2 ((j a)⁻¹ * (j c * 1))).unique (by simpa using hc) (by simpa [e] using hc)

lemma commute_of_conj_eq {a b γ : Λ} (e : a⁻¹ * γ * a = b⁻¹ * γ * b) : Commute (a * b⁻¹) γ := by
  have : γ * (a * b⁻¹) = a * (a⁻¹ * γ * a) * b⁻¹ := by group
  rw [commute_iff_eq, this, e]; group

lemma conj_mul_of_commute {c γ : Λ} (h : Commute c γ) (a : Λ) : (c * a)⁻¹ * γ * (c * a) = a⁻¹ * γ * a := by
  have : (c * a)⁻¹ * γ * (c * a) = a⁻¹ * (c⁻¹ * (γ * c)) * a := by group
  rw [this, ← h.eq]; group

lemma Exact.dom [Countable Λ] [MeasurableMul G] {j : Λ →* G} {D : Set G} (h : Exact j D) (γ : Λ) : ∃ E, Dom j γ E := by
  let p : Λ → Λ := fun a => a⁻¹ * γ * a
  let r : Λ → Λ := fun a => Function.invFun p (p a)
  have hr : ∀ a, p (r a) = p a := fun a => Function.invFun_eq ⟨a, rfl⟩
  refine ⟨⋃ a, (fun x => j (r a)⁻¹ * x) ⁻¹' D, .iUnion fun a => measurable_const_mul _ h.1, fun g => ?_⟩
  obtain ⟨b, hb, hu⟩ := h.2 g
  refine ⟨r b⁻¹ * b⁻¹⁻¹, ⟨commute_of_conj_eq (hr _), Set.mem_iUnion.2 ⟨b⁻¹, by simpa [mul_assoc] using hb⟩⟩, ?_⟩
  rintro c ⟨hc, hm⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hm
  obtain rfl : (r a)⁻¹ * c = b := hu _ (by simpa [mul_assoc] using ha)
  have : p ((r a)⁻¹ * c)⁻¹ = p a := by
    rw [← hr a, mul_inv_rev, inv_inv]; exact conj_mul_of_commute hc.inv_left _
  have : r ((r a)⁻¹ * c)⁻¹ = r a := congrArg (Function.invFun p) this
  rw [this]; group

lemma Dom.tsum {j : Λ →* G} {γ : Λ} {E : Set G} (h : Dom j γ E) (y : G) (φ : Λ → ℝ≥0∞) :
    ∑' a, (if j a * y ∈ E then φ (a⁻¹ * γ * a) else 0) = ∑' δ, if IsConj γ δ then φ δ else 0 := by
  have : ∀ a, (if j a * y ∈ E then φ (a⁻¹ * γ * a) else 0) =
      ∑' δ, if δ = a⁻¹ * γ * a then (if j a * y ∈ E then φ δ else 0) else 0 := fun a => by
    rw [tsum_eq_single (a⁻¹ * γ * a) fun _ hb => ite_eq_right hb, ite_eq_left rfl]
  simp_rw [this]; rw [ENNReal.tsum_comm]
  refine tsum_congr fun δ => ?_
  split_ifs with hd
  · obtain ⟨b, rfl⟩ := isConj_iff.1 hd
    obtain ⟨c, ⟨hc, hm⟩, hu⟩ := h.2 (j b⁻¹ * y)
    rw [tsum_eq_single (c * b⁻¹), conj_mul_of_commute hc, inv_inv, ite_eq_left rfl, ite_eq_left (by simpa [mul_assoc] using hm)]
    intro a ha
    split_ifs with h1 h2 <;> try rfl
    refine absurd ?_ ha
    rw [← hu (a * b⁻¹⁻¹) ⟨commute_of_conj_eq (by rw [← h1, inv_inv]), by simpa [mul_assoc] using h2⟩]; group
  · refine ENNReal.tsum_eq_zero.2 fun a => ite_eq_right ?_
    rintro rfl; exact hd (isConj_iff.2 ⟨a⁻¹, by group⟩)

lemma unfold_class [Countable Λ] [MeasurableMul₂ G] [MeasurableInv G] {j : Λ →* G} {D E : Set G} {γ : Λ} (m : Measure G)
    [m.IsMulLeftInvariant] (hD : Exact j D) (hE : Dom j γ E) {F : G → ℝ≥0∞} (hF : Measurable F) :
    ∑' δ, (if IsConj γ δ then ∫⁻ x in D, F (x⁻¹ * j δ * x) ∂m else 0) = ∫⁻ x, (if x ∈ E then F (x⁻¹ * j γ * x) else 0) ∂m := by
  set φ : G → ℝ≥0∞ := fun x => if x ∈ E then F (x⁻¹ * j γ * x) else 0 with hφ
  have mφ : Measurable φ := .ite hE.1 (by fun_prop) measurable_const
  calc _ = ∫⁻ x in D, ∑' δ, (if IsConj γ δ then F (x⁻¹ * j δ * x) else 0) ∂m := by
        rw [lintegral_tsum fun δ => by split_ifs <;> fun_prop]
        exact tsum_congr fun δ => by split_ifs <;> simp
    _ = ∫⁻ x in D, ∑' a, φ (j a * x) ∂m := lintegral_congr fun x => by
        rw [← hE.tsum x fun δ => F (x⁻¹ * j δ * x)]; simp [hφ, mul_assoc]
    _ = ∑' a, ∫⁻ x, (if j a⁻¹ * x ∈ D then φ x else 0) ∂m := by
        rw [lintegral_tsum fun a => by fun_prop]
        refine tsum_congr fun a => ?_
        rw [← lintegral_indicator hD.1, ← lintegral_mul_left_eq_self _ (j a⁻¹)]
        simp [Set.indicator_apply]
    _ = _ := by
        rw [← lintegral_tsum fun a => (Measurable.ite (measurable_const_mul _ hD.1) mφ measurable_const).aemeasurable]
        refine lintegral_congr fun x => ?_
        obtain ⟨b, hb, hu⟩ := hD.2 x
        rw [tsum_eq_single b⁻¹ fun a ha => ite_eq_right fun e => ha (by rw [← hu _ e, inv_inv]), inv_inv, ite_eq_left hb]

lemma Dom.pull [MeasurableMul G'] {j : Λ →* G} {j' : Λ' →* G'} {ν : G →* G'} {G₁ : Subgroup G} {U E : Set G'} (hM : Match j j' ν G₁ U)
    (hν : Measurable ν) (hj : Function.Injective j') {γ : Λ} {δ : Λ'} {x : G'} (hγ : Ell j ν G₁ U γ) (e : x⁻¹ * ν (j γ) * x = j' δ)
    (h : Dom j' δ E) : Dom j γ {g | x⁻¹ * ν g ∈ E} := by
  let ψ : Λ →* G' := ((MulAut.conj x⁻¹).toMonoidHom.comp ν).comp j
  have hψ : ∀ c, x⁻¹ * ν (j c) * x = ψ c := fun c => by simp [ψ]
  have iψ : Function.Injective ψ := (injective_iff_map_eq_one ψ).2 fun c hc => hM.inj c (by simpa [ψ, mul_assoc, inv_mul_eq_one] using hc)
  have hm : ∀ c g, x⁻¹ * ν (j c * g) = ψ c * (x⁻¹ * ν g) := fun c g => by simp [ψ, mul_assoc]
  obtain ⟨h1, h2⟩ := hM.centraliserMatch γ δ x hγ e
  simp only [hψ] at h1 h2 e
  refine ⟨(hν.const_mul _) h.1, fun g => ?_⟩
  obtain ⟨d, ⟨hd, hE⟩, hu⟩ := h.2 (x⁻¹ * ν g)
  obtain ⟨c, hc⟩ := h2 d hd
  refine ⟨c, ⟨.of_map iψ (by rw [hc, e]; exact hd.map j'), by rwa [Set.mem_ofPred, hm, hc]⟩, ?_⟩
  rintro c₁ ⟨k1, k2⟩
  obtain ⟨d₁, hd₁⟩ := h1 c₁ k1
  rw [Set.mem_ofPred, hm, hd₁] at k2
  exact iψ (by rw [hd₁, hc, hu d₁ ⟨.of_map hj (by rw [← hd₁, ← e]; exact k1.map ψ), k2⟩])

lemma leftInv_map [MeasurableMul G] [MeasurableMul G'] (m : Measure G) [m.IsMulLeftInvariant] {ν : G →* G'} {G₁ : Subgroup G}
    (hν : Measurable ν) (h₁ : MeasurableSet (G₁ : Set G)) (on : ∀ y, ∃ x ∈ G₁, ν x = y) : ((m.restrict G₁).map ν).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun y A hA => ?_
  obtain ⟨x, hx, rfl⟩ := on y
  rw [Measure.map_apply hν hA, Measure.map_apply hν (measurable_const_mul _ hA), Measure.restrict_apply' h₁, Measure.restrict_apply' h₁,
    ← measure_preimage_mul m x (ν ⁻¹' A ∩ G₁)]
  congr 1; ext g; simp [G₁.mul_mem_cancel_left hx]

lemma tsum_fibre {A B : Type} [DecidableEq B] (p : A → B) (a : A → ℝ≥0∞) : ∑' x, a x = ∑' q, ∑' x, if q = p x then a x else 0 := by
  rw [ENNReal.tsum_comm]; simp

theorem s_geo : St_geo := by
  intro G G' Λ Λ' _ _ _ _ _ _ _ _ _ _ _ _ j j' m D ν G₁ U D' f _ hO hM hD hD' hf hU
  have hν : Measurable ν := hO.cont.measurable
  have h₁ := hO.opn.measurableSet
  have := leftInv_map m hν h₁ hO.onto
  set F : G → ℝ≥0∞ := fun u => if u ∈ G₁ then f (ν u) else 0 with hF
  have mF : Measurable F := .ite h₁ (hf.comp hν) measurable_const
  have back : ∀ u x, f (x⁻¹ * u * x) ≠ 0 → u ∈ U := fun u x h => by simpa [mul_assoc] using hM.conjugation₂ _ (hU _ h) x⁻¹
  have z : ∀ γ, ¬Ell j ν G₁ U γ → ∫⁻ x in D, F (x⁻¹ * j γ * x) ∂m = 0 := fun γ h => by
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact ite_eq_right_iff.2 fun hx => by_contra fun k => h ⟨back _ (ν x) (by simpa using k), x, hx⟩
  have z' : ∀ δ, j' δ ∉ U → ∫⁻ x in D', f (x⁻¹ * j' δ * x) ∂(m.restrict G₁).map ν = 0 := fun δ h =>
    (lintegral_congr fun x => by_contra fun k => h (back _ x k)).trans lintegral_zero
  change ∫⁻ x in D, ∑' γ, F (x⁻¹ * j γ * x) ∂m = _
  rw [lintegral_tsum fun _ => by fun_prop, lintegral_tsum fun _ => by fun_prop,
    tsum_fibre fun γ => ConjClasses.mk (ν (j γ)), tsum_fibre fun δ => ConjClasses.mk (j' δ)]
  refine tsum_congr fun q => ?_
  by_cases hq : ∃ γ, Ell j ν G₁ U γ ∧ q = ConjClasses.mk (ν (j γ))
  swap
  · refine (ENNReal.tsum_eq_zero.2 fun γ => ite_eq_right_iff.2 fun e => z γ fun k => hq ⟨γ, k, e⟩).trans
      (ENNReal.tsum_eq_zero.2 fun δ => ite_eq_right_iff.2 fun e => z' δ fun k => hq ?_).symm
    obtain ⟨γ, k1, k2⟩ := hM.bwd δ k
    exact ⟨γ, k1, e.trans (ConjClasses.mk_eq_mk_iff_isConj.2 k2).symm⟩
  obtain ⟨γ, hγ, rfl⟩ := hq
  obtain ⟨δ, hδ⟩ := hM.fwd γ hγ
  obtain ⟨x, e⟩ : ∃ x, x⁻¹ * ν (j γ) * x = j' δ := (isConj_iff.1 hδ).elim fun c hc => ⟨c⁻¹, by rwa [inv_inv]⟩
  obtain ⟨E, hE⟩ := hD'.dom δ
  obtain ⟨g, hg⟩ := hγ.2
  have hu : ν (g⁻¹ * j γ * g) ∈ U := by simpa using hM.conjugation₂ _ hγ.1 (ν g)
  simp only [ConjClasses.mk_eq_mk_iff_isConj]
  calc _ = _ := tsum_congr fun γ₁ => ?_
    _ = _ := unfold_class m hD (hE.pull hM hν hD'.inj hγ e) mF
    _ = _ := ?_
    _ = _ := (unfold_class ((m.restrict G₁).map ν) hD' hE hf).symm
    _ = _ := tsum_congr fun δ₁ => if_congr ⟨fun k => hδ.trans (j'.map_isConj k), fun k => hM.one' _ _ (e ▸ hM.conjugation₂ _ hγ.1 x) (hδ.symm.trans k)⟩ rfl rfl
  · by_cases k : Ell j ν G₁ U γ₁
    · exact if_congr ⟨hM.one _ _ hγ k, fun k => ν.map_isConj (j.map_isConj k)⟩ rfl rfl
    · simp [z γ₁ k]
  · rw [← lintegral_mul_left_eq_self _ g, ← lintegral_mul_left_eq_self _ (x⁻¹ * ν g),
      lintegral_map (.ite (measurable_const_mul _ hE.1) (by fun_prop) measurable_const) hν, ← lintegral_indicator h₁]
    refine lintegral_congr fun y => ?_
    have k : (g * y)⁻¹ * j γ * (g * y) ∈ G₁ ↔ y ∈ G₁ := by
      rw [show (g * y)⁻¹ * j γ * (g * y) = y⁻¹ * (g⁻¹ * j γ * g) * y by group]
      exact ⟨hM.rigid _ hg hu y, fun hy => mul_mem (mul_mem (inv_mem hy) hg) hy⟩
    simp only [hF, k, ← e, Set.indicator_apply, Set.mem_ofPred, SetLike.mem_coe]
    by_cases hy : y ∈ G₁ <;> simp [hy, mul_assoc]

end GeneralLinearForms.JacquetLanglandsSteinberg
