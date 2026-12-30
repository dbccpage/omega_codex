import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.QuotientSums
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.DifferentialNondegenerate
noncomputable section
open Classical
namespace PadicSections.G
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ DifferentialNondegenerate

theorem characterSum_lemma_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.G5 := by
  intro l p _ _ _ ka K _ _ _ _ _ g K0 om ψ pi ⟨_, hW, hψ, hpi⟩ M h f f₁ f₂ c χ μ hc hf hc0 hχ hd hμ hf₂ hM
  have hu := hW.2.2.1
  set F : B.HDiv ka K := f₁ - K0.filter (· ∈ M) with hF
  have z1 : ∀ v ∈ M, f₁ v = 0 := fun v hv => Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hd hv)
  have F1 : ∀ v ∈ M, F v = -K0 v := fun v hv => by simp [hF, hv, z1 v hv]
  have F2 : ∀ v ∉ M, F v = f₁ v := fun v hv => by simp [hF, hv]
  let Sm : (B.HPlace ka K → K) → Prop := fun a => ∀ v, (v ∈ M → Og v (a v) (h v)) ∧ (v ∉ M → a v = 0)
  let d : Ide ka K → B.HPlace ka K → K := fun u v => ideleComponentFamily u v - 1
  have hc1 : ∀ u, Sm (d u) → (c u : EllAdicAlgClosure l) = ψ (om (d u)) := fun u hs => hc0 u fun v => by
    split_ifs with hv
    exacts [(hs v).1 hv, sub_eq_zero.1 ((hs v).2 hv)]
  have s1 : ∀ a, Sm a → ∀ v, Og v (a v) 1 := fun a hs v => by
    by_cases hv : v ∈ M
    exacts [og_mono₂ ((hs v).1 hv) (hM v hv).1, (hs v).2 hv ▸ og_zero₂ _ _]
  have sU : ∀ u, Sm (d u) → IsUnitAtAllPlaces u := fun u hs v => by simpa [d, ideleComponentFamily] using val_one hu (s1 _ hs v)
  have mk : ∀ a, Sm a → ∃ w, d w = a := fun a hs => mkW hu (s1 a hs)
  have onM : ∀ u, IsUnitAtAllPlaces u → (∀ v ∉ M, ideleComponentFamily u v = 1) → χ u = 1 := fun u h1 h2 => hχ.1.2.2.2 u (mem_congruenceUnitIdeles_of_congr_one h1 fun v hv => by
    rw [h2 v fun e => hv (z1 v e), sub_self]; exact og_zero₂ _ _)
  have offM : ∀ u, IsUnitAtAllPlaces u → (∀ v ∈ M, ideleComponentFamily u v = 1) → c u = 1 ∧ μ u = 1 := fun u h1 h2 =>
    ⟨hc.2.2.2 u (mem_congruenceUnitIdeles_of_congr_one h1 fun v hv => by rw [h2 v (hf (Finsupp.mem_support_iff.2 hv)), sub_self]; exact og_zero₂ _ _),
     hμ.2.2.2 u (mem_congruenceUnitIdeles_of_congr_one h1 fun v hv => by rw [h2 v (hf₂ (Finsupp.mem_support_iff.2 hv)), sub_self]; exact og_zero₂ _ _)⟩
  have sχ : ∀ u, Sm (d u) → χ u = 1 := fun u hs => onM u (sU u hs) fun v hv => sub_eq_zero.1 ((hs v).2 hv)
  have sμ : ∀ u, Sm (d u) → μ u = 1 := fun u hs => hμ.2.2.2 u (mem_congruenceUnitIdeles_of_congr_one (sU u hs) fun v hv =>
    have := hf₂ (Finsupp.mem_support_iff.2 hv)
    og_mono₂ ((hs v).1 this) (hM v this).2.2.1)
  have le1 : f₁ ≤ F := fun v => by
    by_cases hv : v ∈ M
    · have := hM v hv
      rw [F1 v hv, z1 v hv]; omega
    · exact (F2 v hv).ge
  have nχ : ∀ u ∈ UnitIdelesOneModDivisor F, χ u = 1 := fun u hn => hχ.1.2.2.2 u (anti le1 hn)
  have nμ : ∀ u ∈ UnitIdelesOneModDivisor F, μ u = 1 := fun u hn => hμ.2.2.2 u (mem_congruenceUnitIdeles_of_congr_one (mem_UD_iff.1 hn).1 fun v hv => by
    have hv := hf₂ (Finsupp.mem_support_iff.2 hv)
    have := hM v hv
    exact og_mono₂ ((mem_UD_iff.1 hn).2 v) (by rw [F1 v hv]; omega))
  have nc : ∀ u ∈ UnitIdelesOneModDivisor F, c u = 1 := fun u hn => by
    obtain ⟨h1, h2⟩ := mem_UD_iff.1 hn
    obtain ⟨a, b, e, ha, hb, hab⟩ := split M h1
    have k : ∀ v, Og v (d a v) (-K0 v) := fun v => by
      by_cases hv : v ∈ M
      · simp only [d]; rw [((hab v).1 hv).1, ← F1 v hv]; exact h2 v
      · simp only [d]; rw [((hab v).2 hv).1, sub_self]; exact og_zero₂ _ _
    have := hc1 a fun v => ⟨fun hv => og_mono₂ (k v) (hM v hv).2.1.le, fun hv => sub_eq_zero.2 ((hab v).2 hv).1⟩
    rw [kill hW k, AddChar.map_zero_eq_one, Units.val_eq_one] at this
    rw [e, map_mul, this, (offM b hb fun v hv => ((hab v).1 hv).2).1, one_mul]
  have sg : ∀ v ∈ M, ∀ a, Og v a (h v) → Sm (Pi.single v a) := fun v hv a ha w => by
    by_cases e : w = v
    · subst e; exact ⟨fun _ => by simpa using ha, fun h' => absurd hv h'⟩
    · rw [Pi.single_eq_of_ne e]; exact ⟨fun _ => og_zero₂ _ _, fun _ => rfl⟩
  have ψ0 : ∀ x, ψ x ≠ 0 := fun x => (ψ.val_isUnit x).ne_zero
  refine ⟨⟨⟨hχ.1.1.trans le1, ?_, fun x hx => ?_, fun x hx => ?_⟩, fun f' hf' v => ?_⟩, ?_⟩
  · obtain ⟨n1, p1, q1⟩ := hc.2.1
    obtain ⟨n2, p2, q2⟩ := hχ.1.2.1
    obtain ⟨n3, p3, q3⟩ := hμ.2.1
    refine ⟨n1 * n2 * n3, by positivity, fun x => ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, mul_pow, mul_pow, pow_mul' (μ x), q3, pow_mul (χ x), pow_mul' (χ x), q2, mul_assoc n1, pow_mul, q1]
    simp
  · simp [hc.2.2.1 x hx, hχ.1.2.2.1 x hx, hμ.2.2.1 x hx]
  · simp [nc x hx, nχ x hx, nμ x hx]
  · by_cases hv : v ∈ M
    · by_contra hn
      rw [F1 v hv] at hn
      obtain ⟨a, ha, hne⟩ := nondeg hW hψ v
      have := hM v hv
      have hs := sg v hv a (og_mono₂ ha (by omega))
      obtain ⟨w, hw⟩ := mk _ hs
      rw [← hw] at hs hne
      have e := hf'.2.2.2 w (mem_congruenceUnitIdeles_of_congr_one (sU w hs) fun v' _ => by
        show Og v' (d w v') _
        rw [hw]
        by_cases e : v' = v
        · subst e; rw [Pi.single_eq_same]; exact og_mono₂ ha (by omega)
        · rw [Pi.single_eq_of_ne e]; exact og_zero₂ _ _)
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, sχ w hs, sμ w hs, mul_one, mul_one] at e
      exact hne (by rw [← hc1 w hs, e, Units.val_one])
    · rw [F2 v hv]
      refine hχ.2 f' ⟨hf'.1, hχ.1.2.1, hχ.1.2.2.1, fun u hn => ?_⟩ v
      obtain ⟨h1, h2⟩ := mem_UD_iff.1 hn
      obtain ⟨a, b, e, ha, hb, hab⟩ := split M h1
      have e2 := hf'.2.2.2 b (mem_congruenceUnitIdeles_of_congr_one hb fun v' _ => by
        by_cases hv : v' ∈ M
        · rw [((hab v').1 hv).2, sub_self]; exact og_zero₂ _ _
        · rw [((hab v').2 hv).2]; exact h2 v')
      obtain ⟨o1, o2⟩ := offM b hb fun v hv => ((hab v).1 hv).2
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, o1, o2, mul_one, one_mul] at e2
      rw [e, map_mul, e2, onM a ha fun v hv => ((hab v).2 hv).1, one_mul]
  have smul : ∀ a u, Sm a → IsUnitAtAllPlaces u → Sm (ideleComponentFamily u * a) := fun a u hs h1 v =>
    ⟨fun hv => og_mul_of_valuation_le_one ((hs v).1 hv) (h1 v).le, fun hv => by simp [(hs v).2 hv]⟩
  have sq : ∀ a b, Sm a → Sm b → ψ (om (a * b)) = 1 := fun a b ha hb => by
    obtain ⟨u, rfl⟩ := mk a ha
    obtain ⟨w, rfl⟩ := mk b hb
    have e : d (u * w) = d u + ideleComponentFamily u * d w := by funext v; simp only [d, fam_mul, Pi.add_apply, Pi.mul_apply]; ring
    have e' : d (u * w) = d u + d w + d u * d w := by funext v; simp only [d, fam_mul, Pi.add_apply, Pi.mul_apply]; ring
    have s2 := smul _ u hb (sU u ha)
    have := hc1 (u * w) (by
      rw [e]; exact fun v => ⟨fun hv => og_add₂ ((ha v).1 hv) ((s2 v).1 hv), fun hv => by rw [Pi.add_apply, (ha v).2 hv, (s2 v).2 hv, add_zero]⟩)
    rw [map_mul, Units.val_mul, hc1 u ha, hc1 w hb, e', map_add om, map_add om, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at this
    exact (mul_eq_left₀ (mul_ne_zero (ψ0 _) (ψ0 _))).1 this.symm
  set ξ := piE pi (-K0 - F) with hξ
  let T : Ide ka K → EllAdicAlgClosure l := fun u => ((c * χ)⁻¹ (ξ * u) : EllAdicAlgClosure l) * ψ (om (onF F.support (ξ * u)))
  have T0 : ∀ u, T u ≠ 0 := fun u => mul_ne_zero (Units.ne_zero _) (ψ0 _)
  have Tm : ∀ u w, T (u * w) * (c w * χ w) = T u * ψ (om (scaledSupportFamily pi K0 F (ideleComponentFamily u * d w))) := fun u w => by
    have e : onF F.support (ξ * (u * w)) = onF F.support (ξ * u) + scaledSupportFamily pi K0 F (ideleComponentFamily u * d w) := by
      funext v
      simp only [onF, scaledSupportFamily, Pi.add_apply, Pi.mul_apply, d, ideleComponentFamily, Subgroup.coe_mul, Units.val_mul, ← hξ]
      split_ifs <;> ring
    simp only [T, e, map_add om, AddChar.map_add_eq_mul, map_mul, MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  have Tw : ∀ u w, Sm (d w) → T (u * w) = T u * ψ (om (d u * d w)) := fun u w hs => by
    have e : scaledSupportFamily pi K0 F (ideleComponentFamily u * d w) = d u * d w + d w := by
      funext v
      by_cases hv : v ∈ M
      · have := hM v hv
        have h1 : v ∈ F.support := Finsupp.mem_support_iff.2 (by rw [F1 v hv]; omega)
        simp only [scaledSupportFamily, if_pos h1, piE_val, Finsupp.sub_apply, Finsupp.neg_apply, F1 v hv, sub_self, zpow_zero, Pi.add_apply, Pi.mul_apply, d]
        ring
      · simp [scaledSupportFamily, (hs v).2 hv]
    have := Tm u w
    rw [e, map_add, AddChar.map_add_eq_mul, sχ w hs, hc1 w hs, Units.val_one, mul_one, ← mul_assoc] at this
    exact mul_right_cancel₀ (ψ0 _) this
  have eξ : piE pi (f₁ + K0.filter (· ∉ M)) = ξ⁻¹ := by
    ext v
    by_cases hv : v ∈ M
    · simp [hξ, piE, hv, F1 v hv, z1 v hv]
    · simp only [hξ, piE, Subgroup.coe_inv, Pi.inv_apply, ← zpow_neg]
      simp [hv, F2 v hv]
  have key := QuotientSums.finsum_quotient_mul_eq_of_orthogonality ((UnitIdelesOneModDivisor F).subgroupOf (UnitIdelesOneModDivisor (0 : B.HDiv ka K))) (fun u => T u.1) (fun u => ((μ u.1)⁻¹ : (EllAdicAlgClosure l)ˣ)) {w | Sm (d w.1)}
    (fun _ => T0 _) (fun _ => Units.ne_zero _) (fun u n hn => ?_) (fun u n hn => ?_) (fun u w hw w' hw' => ?_) (fun u w hw => ?_) (fun u hn => ?_)
    (μ ξ⁻¹ : EllAdicAlgClosure l) (Units.ne_zero _)
  · rw [eξ]
    refine Eq.trans (finsum_congr fun u => ?_) key
    simp only [T, ← hξ, map_mul, map_inv, MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · have hn := Subgroup.mem_subgroupOf.1 hn
    have := Tm u.1 n.1
    have k := (hW.2.2.2.2.2.1 K0).2 le_rfl _ (M_memA hpi K0 F (a := ideleComponentFamily u.1 * d n.1) fun v _ =>
      og_mul_of_valuation_le_one ((mem_UD_iff.1 hn).2 v) ((mem_UD_iff.1 u.2).1 v).le)
    simpa [nc _ hn, nχ _ hn, k] using this
  · simp [nμ _ (Subgroup.mem_subgroupOf.1 hn)]
  · have e : d (u.1 * w.1) * d w'.1 = d u.1 * d w'.1 + ideleComponentFamily u.1 * d w.1 * d w'.1 := by
      funext v; simp only [d, fam_mul, Pi.add_apply, Pi.mul_apply]; ring
    simp only [Subgroup.coe_mul]
    rw [Tw _ _ hw', Tw _ _ hw', e, map_add, AddChar.map_add_eq_mul, sq _ _ (smul _ _ hw (mem_UD_iff.1 u.2).1) hw']
    ring
  · simp [sμ _ hw]
  · obtain ⟨v, hv, hn⟩ : ∃ v ∈ M, ¬ Og v (d u.1 v) (f₂ v) := by
      by_contra hh
      push Not at hh
      exact hn (by simp [hμ.2.2.2 _ (mem_congruenceUnitIdeles_of_congr_one (mem_UD_iff.1 u.2).1 fun v hv => hh v (hf₂ (Finsupp.mem_support_iff.2 hv)))])
    obtain ⟨x0, hx⟩ := orderGe_inv_of_not_orderGe hW hn
    obtain ⟨a, ha, hne⟩ := nondeg hW hψ v
    have := hM v hv
    have hs := sg v hv _ (og_mono₂ (orderGe_mul₂ hx ha) (by omega))
    obtain ⟨w, hw⟩ := mk _ hs
    have e : d u.1 * d w = Pi.single v a := by
      funext v'
      rw [hw, Pi.mul_apply]
      by_cases e : v' = v
      · subst e; rw [Pi.single_eq_same, Pi.single_eq_same, mul_inv_cancel_left₀ x0]
      · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, mul_zero]
    rw [← hw] at hs
    refine ⟨⟨w, mem_congruenceUnitIdeles_of_congr_one (sU w hs) fun v hv => absurd rfl hv⟩, hs, fun e2 => hne ?_⟩
    simp only [Subgroup.coe_mul] at e2
    rw [Tw _ _ hs, e] at e2
    exact (mul_eq_left₀ (T0 _)).1 e2
end PadicSections.G
