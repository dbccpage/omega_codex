import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedEverywhere_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem alt (B : AdelicAnalysis.AdeleComponentProperties k) {x y : v.adicCompletion k} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 := ((B.nrm v x).2.2 y).2.trans_lt (max_lt hx hy)
theorem n1 (B : AdelicAnalysis.AdeleComponentProperties k) {x y : v.adicCompletion k} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  refine le_antisymm ?_ (not_lt.1 fun h' => ?_)
  · have := ((B.nrm v (x - y)).2.2 y).2
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le hy.le)
  · have := alt B h' (show ‖y - x‖ < 1 by rwa [norm_sub_rev])
    rw [add_sub_cancel, hy] at this
    exact lt_irrefl _ this
def U1 (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) : Subgroup (v.adicCompletion k)ˣ where
  carrier := {x | ‖x.val - 1‖ < 1}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy => by
    have := alt B (x := (x.val - 1) * y.val) (by rw [norm_mul, n1 B norm_one hy, mul_one]; exact hx) hy
    show ‖x.val * y.val - 1‖ < 1
    convert this using 2; ring
  inv_mem' := fun {x} hx => by
    show ‖(x⁻¹).val - 1‖ < 1
    rw [show (x⁻¹).val - 1 = -(x.val - 1) * (x⁻¹).val by simp [sub_mul], norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, n1 B norm_one hx, inv_one, mul_one]
    exact hx

theorem chars {A : Type} [CommGroup A] (H : Subgroup A) [Finite (A ⧸ H)] (m : ℕ) (h : m ≤ Nat.card (A ⧸ H)) :
    ∃ ξ : ℕ → A →* ℂˣ, (∀ a, ∀ x ∈ H, ξ a x = 1) ∧ (∀ a x, ‖((ξ a x : ℂˣ) : ℂ)‖ = 1) ∧ ∀ a < m, ∀ b < m, a ≠ b → ∃ x, ∀ y ∈ H, ξ a (x * y) ≠ ξ b (x * y) := by
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (A ⧸ H) ℂ] at h
  have := Fintype.ofFinite ((A ⧸ H) →* ℂˣ)
  obtain ⟨η⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := (A ⧸ H) →* ℂˣ) (by simpa using h)
  refine ⟨fun a => if h : a < m then (η ⟨a, h⟩).comp (QuotientGroup.mk' H) else 1, fun a x hx => ?_, fun a x => ?_, fun a ha b hb hab => ?_⟩
  · beta_reduce; split_ifs
    · simp [(QuotientGroup.eq_one_iff x).2 hx]
    · rfl
  · beta_reduce; split_ifs with h
    · exact ((Units.coeHom ℂ).isOfFinOrder ((η ⟨a, h⟩).isOfFinOrder (isOfFinOrder_of_finite (x : _ ⧸ H)))).norm_eq_one
    · simp
  · obtain ⟨c, hc⟩ := DFunLike.ne_iff.1 (η.injective.ne (show (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ from fun e => hab (congrArg Fin.val e)))
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨x, fun y hy => ?_⟩
    simp only [dif_pos ha, dif_pos hb, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk_mul_of_mem x hy]
    exact hc

theorem un (B : AdelicAnalysis.AdeleComponentProperties k) {u : Pl k} {ϖ : (u.adicCompletion k)ˣ} (q1 : 1 < q u) (nϖ : ‖ϖ.val‖ = q u ^ (-1 : ℤ)) : ∀ x : (u.adicCompletion k)ˣ, ∃ j : ℤ, ‖(x * ϖ ^ j).val‖ = 1 := fun x => by
    have h := ((B.nrm u x.val).2.1 (-WithZero.log (Valued.v x.val))).1 (by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 x.ne_zero)])
    refine ⟨WithZero.log (Valued.v x.val), ?_⟩
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, h, nϖ, ← _root_.zpow_mul, ← zpow_add₀ (by linarith)]
    simp
theorem quo (B : AdelicAnalysis.AdeleComponentProperties k) (hr : IwahoriForms.St_res) {u : Pl k} {ϖ : (u.adicCompletion k)ˣ} (q1 : 1 < q u) (nϖ : ‖ϖ.val‖ = q u ^ (-1 : ℤ)) :
    ∃ (z : 𝓞 k ⧸ u.asIdeal) (f : {o // o ≠ z} → (u.adicCompletion k)ˣ ⧸ (U1 B u ⊔ Subgroup.zpowers ϖ)), Function.Bijective f := by
  obtain ⟨fin, r1, r2, r3, r4⟩ := hr k u
  let H := U1 B u ⊔ Subgroup.zpowers ϖ
  have hz : ∀ (x : (u.adicCompletion k)ˣ) (j : ℤ), ((x * ϖ ^ j : (u.adicCompletion k)ˣ) : _ ⧸ H) = x := fun x j =>
    (QuotientGroup.eq.2 (by simpa using Subgroup.mem_sup_right (S := U1 B u) (Subgroup.zpow_mem_zpowers ϖ j))).symm
  have key : ∀ x y : (u.adicCompletion k)ˣ, ‖x.val‖ = 1 → ‖y.val‖ = 1 → ((x : _ ⧸ H) = y ↔ ‖x.val - y.val‖ < 1) := fun x y hx hy => by
    have e : ‖x.val - y.val‖ = ‖(x⁻¹ * y).val - 1‖ := by
      rw [show (x⁻¹ * y).val - 1 = -(x.val - y.val) * (x⁻¹).val by simp [sub_mul, mul_comm], norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hx, inv_one, mul_one]
    rw [QuotientGroup.eq, e]
    refine ⟨fun h => ?_, fun h => Subgroup.mem_sup_left (S := U1 B u) h⟩
    obtain ⟨a, ha, _, ⟨j, rfl⟩, h⟩ := Subgroup.mem_sup.1 h
    have := congrArg (fun z : (u.adicCompletion k)ˣ => ‖z.val‖) h
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, n1 B norm_one ha, nϖ, Units.val_inv_eq_inv_val, norm_inv, hx, hy, inv_one, one_mul, ← _root_.zpow_mul] at this
    have hj : j = 0 := by simpa using (zpow_eq_one_iff_right₀ (by linarith) q1.ne').1 this
    subst hj
    rw [← h]; simp only [zpow_zero, mul_one]; exact ha
  obtain ⟨z, hz0⟩ := r2 0 (by simp)
  rw [zero_sub, norm_neg] at hz0
  have nz : ∀ o : {o // o ≠ z}, ‖algebraMap (𝓞 k) (u.adicCompletion k) o.1.out‖ = 1 := fun o => le_antisymm (r1 _) (not_lt.1 fun h => o.2 (r3 _ _ (by
    rw [sub_eq_add_neg]; exact alt B h (by rwa [norm_neg]))))
  obtain ⟨U, hU⟩ : ∃ U : {o // o ≠ z} → (u.adicCompletion k)ˣ, ∀ o, (U o).val = algebraMap (𝓞 k) (u.adicCompletion k) o.1.out :=
    ⟨fun o => Units.mk0 _ (norm_ne_zero_iff.1 ((nz o).trans_ne one_ne_zero)), fun _ => rfl⟩
  have nU : ∀ o, ‖(U o).val‖ = 1 := fun o => by rw [hU]; exact nz o
  let f : {o // o ≠ z} → (u.adicCompletion k)ˣ ⧸ H := fun o => (U o : (u.adicCompletion k)ˣ)
  have fi : Function.Injective f := fun o o' h => by
    have := (key _ _ (nU o) (nU o')).1 h
    rw [hU, hU] at this
    exact Subtype.ext (r3 _ _ this)
  have fs : Function.Surjective f := fun c => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨j, hj⟩ := un B q1 nϖ x
    obtain ⟨o, ho⟩ := r2 _ hj.le
    have : o ≠ z := by
      rintro rfl
      have := alt B ho hz0
      rw [sub_add_cancel, hj] at this; exact lt_irrefl _ this
    exact ⟨⟨o, this⟩, ((key _ _ hj (nU ⟨o, this⟩)).2 (by rw [hU]; exact ho)).symm.trans (hz x j)⟩
  exact ⟨z, f, fi, fs⟩

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → IwahoriForms.St_res → TemperedEverywhere.St_xi := by
  intro hB hq hq2 hr k _ _ m T
  have B := hB k
  have := (hq k).2.1
  have e1 : ∀ᶠ v : Pl k in cofinite, (m : ℝ) < q v := by
    filter_upwards [(hq2 k 2 one_lt_two).tendsto_cofinite_zero.eventually_lt_const (show (0 : ℝ) < ((m : ℝ) + 1) ^ (-2 : ℝ) by positivity)] with v hv
    have h0 : 0 < q v := by linarith [(hq k).1 v]
    have := (Real.rpow_lt_rpow_iff_of_neg h0 (by positivity) (by norm_num)).1 hv
    linarith
  obtain ⟨u, hu, huT⟩ := (e1.and T.eventually_cofinite_notMem).exists
  have fin := (hr k u).1
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have hv : Valued.v (algebraMap k (u.adicCompletion k) π) = WithZero.exp (-1 : ℤ) := (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u π).trans hπ
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, Unif u ϖ := ⟨Units.mk0 (algebraMap k (u.adicCompletion k) π) (fun h => by rw [h, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm), hv⟩
  have q1 : 1 < q u := by linarith [(hq k).1 u]
  have nϖ : ‖ϖ.val‖ = q u ^ (-1 : ℤ) := ((B.nrm u _).2.1 1).1 hϖ
  obtain ⟨z, f, hf⟩ := quo B hr q1 nϖ
  have := Finite.of_surjective f hf.2
  obtain ⟨ξ, h1, h2, h3⟩ := chars (U1 B u ⊔ Subgroup.zpowers ϖ) m (by
    rw [← Nat.card_congr (Equiv.ofBijective f hf)]
    have h1 : Nat.card (𝓞 k ⧸ u.asIdeal) = Nat.card {o // o ≠ z} + 1 := by
      rw [← Nat.card_congr (Equiv.optionSubtypeNe z), Finite.card_option]
    have h2 : m < Nat.card (𝓞 k ⧸ u.asIdeal) := by
      rw [q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hu
      exact_mod_cast hu
    omega)
  have l1 : ‖ϖ.val‖ < 1 := by rw [nϖ]; exact zpow_lt_one_of_neg₀ q1 (by norm_num)
  refine ⟨u, huT, ϖ, ξ, hϖ, ⟨ϖ.ne_zero, l1, fun a x hx => h1 a x (Subgroup.mem_sup_left (S := U1 B u) (hx.trans_lt l1)), fun a x _ => h2 a x⟩, fun a ha b hb hab => ?_⟩
  obtain ⟨x, hx⟩ := h3 a ha b hb hab
  obtain ⟨j, hj⟩ := un B q1 nϖ x
  exact ⟨_, hj, hx _ (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers ϖ j))⟩

end GeneralLinearForms.Proofs₂.TemperedEverywhere_xi
