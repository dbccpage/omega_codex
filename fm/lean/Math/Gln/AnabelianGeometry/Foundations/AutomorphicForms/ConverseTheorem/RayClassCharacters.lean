import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CuspFormsGL1
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.IdeleRayGroup.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CharacterTwist
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.Cv
namespace RayClassCharacters
open B2 FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {pi : P ka K → Kˣ}
theorem piE_add (D E : B.HDiv ka K) : piE pi (D + E) = piE pi D * piE pi E := Subtype.ext (funext fun v => zpow_add _ _ _)
theorem piE_smul (n : ℤ) (D : B.HDiv ka K) : piE pi (n • D) = piE pi D ^ n := Subtype.ext (funext fun v => by simp [piE, ← zpow_mul, mul_comm])
theorem chr (S : Finset (P ka K)) (f : Ide ka K →* ℂˣ) {c : ℂ} (c0 : c ≠ 0) (h : ∀ V ∉ S, (f (piE pi (Finsupp.single V 1)) : ℂ) = c ^ V.deg) (D : B.HDiv ka K) :
    (∀ V ∈ S, D V = 0) → (f (piE pi D) : ℂ) = c ^ D.deg := by
  induction D using Finsupp.induction with
  | zero => intro _; simpa [ideleDivisor₂_deg0] using congrArg f (piE_smul (pi := pi) 0 0)
  | single_add a b D ha hb ih =>
    intro e
    have aS : a ∉ S := fun h => hb (by simpa [Finsupp.notMem_support_iff.1 ha] using e a h)
    rw [piE_add, map_mul, Units.val_mul, ih fun V hV => by simpa [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hV aS)] using e V hV,
      deg_add, deg_single, zpow_add₀ c0, ← Finsupp.smul_single_one, piE_smul, map_zpow, Units.val_zpow_eq_zpow_val, h a aS, mul_comm b, zpow_mul, zpow_natCast]
theorem isIdDiv_zero_iff_allU (hB : FunctionFieldBasicProperties ka K) {w : Ide ka K} : IsIdDiv w 0 ↔ IsUnitAtAllPlaces w :=
  ⟨fun h v => by obtain ⟨t, ht⟩ := hB.1 v; rw [h v t ht]; simp, fun h v t _ => by rw [h v]; simp⟩
theorem exists_divisor_avoiding_same_rayClass (hB : FunctionFieldBasicProperties ka K) (hp : ∀ V, B.IsUnif V (pi V : K)) {S : Finset (P ka K)} (hS : S.Nonempty) {M : B.HDiv ka K} (hM : 0 ≤ M) (hMS : ∀ V ∉ S, M V = 0)
    {y : Ide ka K} {D} (hy : IsIdDiv y D) : ∃ D' : B.HDiv ka K, (∀ V ∈ S, D' V = 0) ∧ D'.deg = D.deg ∧ y * (piE pi D')⁻¹ ∈ RaySubgroupOfDivisor M := by
  obtain ⟨n, hn⟩ := (S.image fun V => M V + 1 - D V).bddAbove
  obtain ⟨a, ha⟩ := hB.2.2.2.2.2.2.2.1 S (fun V => (y.1 V : K)⁻¹) (fun V => pi V) n fun V _ => hp V
  have p0 : ∀ V : P ka K, 0 < V.1.valuation (pi V : K) := fun V => by simp [zero_lt_iff]
  have h1 : ∀ V ∈ S, V.1.valuation (y.1 V * a - 1) ≤ V.1.valuation (pi V : K) ^ (M V + 1) := fun V hV => by
    have : (y.1 V : K) * a - 1 = y.1 V * (a - (y.1 V : K)⁻¹) := by field_simp
    rw [this, map_mul, hy V _ (hp V)]
    refine (mul_le_mul_right (ha V hV) _).trans ?_
    rw [← zpow_add₀ (p0 V).ne']
    have := hn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hV))
    exact zpow_le_zpow_right_of_le_one₀ (p0 V) (hp V).1.le (by linarith)
  have h2 : ∀ V ∈ S, V.1.valuation (y.1 V * a) = 1 := fun V hV => by
    simpa using V.1.valuation.map_one_add_of_lt ((h1 V hV).trans_lt (zpow_lt_one₀ (p0 V) (hp V).1 (Int.lt_add_one_iff.2 (hM V))))
  have a0 : a ≠ 0 := by rintro rfl; simpa using h2 _ hS.choose_spec
  obtain ⟨E, hE⟩ := hB.2.2.2.2.1 a a0
  let b := principalIdeleOfFunction hB.1 (Units.mk0 a a0) _ hE
  have hb : IsIdDiv (y * b) (D + E) := ideleDivisor₂_isMul hy hE
  have h3 : ∀ V ∈ S, (D + E) V = 0 := fun V hV =>
    (zpow_eq_one_iff_right₀ (p0 V).le (hp V).1.ne).1 ((hb V _ (hp V)).symm.trans (h2 V hV))
  have hw := (isIdDiv_zero_iff_allU hB).1 (add_neg_cancel (D + E) ▸ ideleDivisor₂_isMul hb (ideleDivisor₂_isInv (ideleDivisor₂_isPiE hp (D + E))))
  refine ⟨D + E, h3, by rw [deg_add, hB.2.2.2.2.2.1 a E a0 hE, add_zero], ?_⟩
  rw [show y * (piE pi (D + E))⁻¹ = b⁻¹ * (y * b * (piE pi (D + E))⁻¹) by rw [mul_comm y b]; group]
  refine Subgroup.mul_mem_sup (inv_mem (Subgroup.subset_closure ⟨_, fun _ => rfl⟩)) (Subgroup.subset_closure ⟨hw, fun V t ht => ?_⟩)
  by_cases hV : V ∈ S
  · have : ideleComponentFamily (y * b * (piE pi (D + E))⁻¹) V = y.1 V * a := by simp [ideleComponentFamily, piE, h3 V hV, b, principalIdeleOfFunction, -Finsupp.add_apply, -Finsupp.coe_add]
    rw [this, unif_eq ht (hp V)]
    exact (h1 V hV).trans (zpow_le_zpow_right_of_le_one₀ (p0 V) (hp V).1.le (by linarith))
  · rw [hMS V hV, zpow_zero]
    exact Valuation.map_sub_le _ (hw V).le (map_one _).le
theorem prr (r3 : R3) (or : RankinSelbergZerosPolesLocation) [Finite ka] (hK : B.IsFunField ka K) (hp : ∀ V, B.IsUnif V (pi V : K)) {M : B.HDiv ka K} (hM : 0 ≤ M) (T : Finset (P ka K)) :
    ∃ d₀ : ℤ, ∀ (y : Ide ka K) D, IsIdDiv y D → d₀ ≤ D.deg → ∃ V ∉ T, ∃ b : Ide ka K, (∃ a, ∀ v, b.1 v = a) ∧ y * b * (piE pi (Finsupp.single V 1))⁻¹ ∈ UnitIdelesOneModDivisor M := by
  have hB := base_holds ka K hK
  have hF := functionFieldDivisorFiniteness_holds ka K hK
  have := infPl_holds ka K hK
  obtain ⟨x0⟩ : Nonempty (P ka K) := inferInstance
  obtain ⟨gen, K0, om, wd⟩ := weilDifferentialExists_holds base_holds ka K hK
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : ka))).2 one_ne_zero
  have fr : IsGlobalCharacterFrame ka K ℂ gen K0 om ψ := ⟨‹_›, hK, inferInstance, inferInstance, wd, by rintro rfl; simp at hψ⟩
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : ℂ) two_pos
  have q1 : 1 < Nat.card ka := Finite.one_lt_card
  have q0 : (Nat.card ka : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let S := insert x0 (T ∪ M.support)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hMS : ∀ V ∉ S, M V = 0 := fun V hV => by_contra fun e => hV (by simp [S, e])
  have := finite_quotient_raySubgroup pi hp x0 hF hB M hM
  let cl := QuotientGroup.mk' (RaySubgroup pi x0 M)
  have kc : RaySubgroupOfDivisor M ≤ cl.ker := by rw [QuotientGroup.ker_mk']; exact le_sup_left
  have cu : ∀ χ : _ →* ℂˣ, Cusp 1 sq (sS S) (chS pi (χ.comp cl)) := fun χ => cusp_one_chS_of_isOfFinOrder hB sq hp hM ((ry_iff_Hf_le_ker _ _).2 fun x hx => by simp [MonoidHom.mem_ker.1 (kc hx)])
    (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (Ide ka K ⧸ RaySubgroup pi x0 M), Nat.card_pos, by ext x; simp [← map_pow χ]⟩) fun V hV => hMS V (val_mem_sS_iff_mem.not.1 hV)
  choose B B' hR using fun χ => r3 ka K ℂ gen K0 om ψ 1 fr sq S _ hsq hS (cu χ) 1 _ (cu 1)
  have o := fun χ => or ka K ℂ gen K0 om ψ 1 fr sq S _ hsq hS (cu χ) 1 _ _ _ (RingHom.id ℂ) (cu 1) (hR χ)
  obtain ⟨C, hC⟩ := hF.2.2
  let U := fun n : ℕ => (n.divisors.biUnion fun d => (hC d).1.toFinset) \ S
  have hU : ∀ n V, V ∈ U n ↔ (V ∉ S ∧ V.deg ∣ n) ∧ n ≠ 0 := fun n V => by simp [U, -Finset.mem_insert]; tauto
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (count (fun V : P ka K => V.deg) U (fun V => cl (piE pi (Finsupp.single V 1))) (Nat.card ka) (by positivity) B B'
    (fun χ n n1 => by
      rw [← (hR χ).1.2 n n1, Sat.sn, ← finsum_mem_coe_finset]
      simp [hU, show n ≠ 0 by omega, Sat.mul, Sat.inv, chS, psm, val_mem_sS_iff_mem, -Set.mem_ofPred_eq])
    (fun χ => (o χ).1) (fun e => by simpa [e, Sat.tw] using (hR 1).2.2.2 1)
    (small _ U (fun n x hx => ((hU n x).1 hx).1.2) _ C q1 hC))
  refine ⟨n₀, fun y D hy hd => ?_⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans hd)
  obtain ⟨D', d1, d2, d3⟩ := exists_divisor_avoiding_same_rayClass hB hp hS hM hMS hy
  obtain ⟨V, hV, e1, e2⟩ := h n (by omega) (cl y) fun χ b hb => by
    have b0 : b ≠ 0 := by rintro rfl; exact q0 (by simpa using ((o χ).2 0 hb).symm)
    have := chr S (χ.comp cl) (div_ne_zero b0 q0) (fun V hV => by
      simpa [chS, Sat.tw] using ((hR χ).2.2.2 (b / Nat.card ka)).1 (by rwa [hsq, mul_div_cancel₀ _ q0]) V (val_mem_sS_iff_mem.not.2 hV)) D' d1
    have e := MonoidHom.mem_ker.1 (kc d3)
    rw [map_mul, map_inv, mul_inv_eq_one] at e
    rw [e, ← MonoidHom.comp_apply, this, d2, hn]; simp [div_pow]; field_simp
  refine ⟨V, fun a => ((hU _ _).1 hV).1.1 (by simp [S, a]), ?_⟩
  obtain ⟨z, hz, _, ⟨j, rfl⟩, e⟩ := Subgroup.mem_sup.1 (QuotientGroup.eq.1 e2)
  obtain ⟨c, hc, u, hu, rfl⟩ := Subgroup.mem_sup.1 hz
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, ∀ v, c.1 v = a := by
    clear e hz
    induction hc using Subgroup.closure_induction with
    | mem x h => exact h
    | one => exact ⟨1, fun _ => rfl⟩
    | mul x y _ _ h1 h2 => obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a * b, fun v => by simp [ha, hb]⟩
    | inv x _ h => obtain ⟨a, ha⟩ := h; exact ⟨a⁻¹, fun v => by simp [ha]⟩
  obtain ⟨E, hE⟩ := hB.2.2.2.2.1 a a.ne_zero
  have i1 := ideleDivisor₂_isMul (ideleDivisor₂_isMul (show IsIdDiv c E from fun v t ht => ha v ▸ hE v t ht) ((isIdDiv_zero_iff_allU hB).2 (mem_UD_iff.1 hu).1))
    (isIdDiv_zpow (ideleDivisor₂_isPiE hp (Finsupp.single x0 1)) j)
  have i2 := congrArg PadicSections.B.HDiv.deg (ideleDivisor₂_uniq hB.1 (e ▸ i1) (ideleDivisor₂_isMul (ideleDivisor₂_isInv (ideleDivisor₂_isPiE hp _)) hy))
  rw [add_zero, Finsupp.smul_single_one, ← Finsupp.single_neg, deg_add, deg_add, deg_single, deg_single, hB.2.2.2.2.2.1 a E a.ne_zero hE, hn, e1] at i2
  have j0 : j = 0 := by have := (hB.2.2.2.2.2.2.1 x0).1; simpa [show x0.deg ≠ 0 by omega] using i2
  refine ⟨c⁻¹, ⟨a⁻¹, fun v => by simp [ha]⟩, ?_⟩
  simp only [j0, zpow_zero, mul_one] at e
  rwa [mul_comm, ← mul_assoc, ← e, mul_inv_cancel_comm]
end RayClassCharacters
theorem prR_of : CuspFormHypothesesConjunction → PrR := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r3, or, -⟩ ka K _ _ _ _ pi M hK hp hM
  obtain ⟨d, h⟩ := RayClassCharacters.prr r3 or hK hp hM ∅
  exact ⟨d, fun y D a b => by obtain ⟨V, -, e⟩ := h y D a b; exact ⟨V, e⟩⟩
end PadicSections.G.FunctionFieldLanglands.Cv
