import Gln.ArtinConjecture.AllFields.EveryField.Companions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace ArtinAllFieldsProofs.TorusCharacters
open ArtinSoluble ArtinSoluble.L Filter Topology
open ArtinSoluble.L.Vec (CoefficientExtension₂.U)
open ArtinAllFields.EF
open ArtinAllFields.EF.MC (unitLog₂ fixingCyclotomicCharacter)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem eq_of_eq_on_artin_lifts {H : Type} [Group H] [TopologicalSpace H] [T2Space H] {δ ε : K.fixingSubgroup →ₜ* H}
    (h : ∀ u s, artin K u = QuotientGroup.mk s → δ s = ε s) (s : K.fixingSubgroup) : δ s = ε s :=
  congrFun ((map_continuous δ).ext_on (ClassFieldTheory₃.dense K) (map_continuous ε) fun t ⟨u, e⟩ => h u t e) s

theorem finOrder_of_kill (u : CoefficientExtension₂.U K) (h : ∀ l : CoefficientExtension₂.U K →ₜ* Multiplicative ℤ_[p], l u = 1) : IsOfFinOrder u := by
  have := Vec.CoefficientExtension₂.zpFinite p K
  let b := Module.finBasis ℚ_[p] K
  have z : ∀ i, b.coord i (P.padicLogarithm (u.1 : K)) = 0 := by
    intro i
    let f (v : CoefficientExtension₂.U K) : ℚ_[p] := b.coord i (P.padicLogarithm (v.1 : K))
    have cf : Continuous f := (b.coord i).continuous_of_finiteDimensional.comp
      (continuous_iff_continuousAt.2 fun v => (HasLog.of_lt p v.2).continuousAt_padicLog.tendsto.comp ((Vec.CoefficientExtension₂.emb K).continuous.tendsto v))
    have mf (v w) : f (v * w) = f v + f w := by
      simp only [f, Subgroup.coe_mul, Units.val_mul, (HasLog.of_lt p v.2).padicLog_mul (HasLog.of_lt p w.2), map_add]
    obtain ⟨M, hM⟩ := (isCompact_range cf).isBounded.exists_norm_le
    obtain ⟨a, a0, a1⟩ := NormedField.exists_norm_lt ℚ_[p] (inv_pos.2 (lt_max_of_lt_right one_pos : (0 : ℝ) < max M 1))
    have le (v) : ‖a * f v‖ ≤ 1 := by
      rw [norm_mul]
      refine (mul_le_mul a1.le ((hM _ ⟨v, rfl⟩).trans (le_max_left M 1)) (norm_nonneg _) (by positivity)).trans ?_
      exact (inv_mul_cancel₀ (lt_max_of_lt_right one_pos).ne').le
    let l : CoefficientExtension₂.U K →ₜ* Multiplicative ℤ_[p] :=
      ⟨.mk' (fun v => .ofAdd ⟨a * f v, le v⟩) fun v w => congrArg Multiplicative.ofAdd (Subtype.ext (show a * f (v * w) = a * f v + a * f w by rw [mf, mul_add])),
        continuous_ofAdd.comp ((continuous_const.mul cf).subtype_mk le)⟩
    have e : a * f u = 0 := congrArg (fun x : Multiplicative ℤ_[p] => (x.toAdd : ℚ_[p])) (h l)
    exact (mul_eq_zero.1 e).resolve_left (norm_pos_iff.1 a0)
  have : P.padicLogarithm (u.1 : K) = 0 := b.forall_coord_eq_zero_iff.1 z
  obtain ⟨n, hn, e⟩ := ((HasLog.of_lt p u.2).padicLog_eq_zero_iff.1 this).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext (Units.ext (by simpa using e))⟩

theorem artin_eq_mk_art (u : Kˣ) : artin K u = QuotientGroup.mk (art K u) := (mk_art_eq_artin K u).symm

theorem exists_model : ∃ φ : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p] × CoefficientExtension₂.U K, Function.Surjective φ ∧
    (∀ u : CoefficientExtension₂.U K, φ (art K u.1) = (1, u)) ∧
    (∀ u s, artin K u = QuotientGroup.mk s → ‖(u : K)‖ = 1 → (φ s).1 = 1 ∧ (IsOfFinOrder (φ s).2 → IsOfFinOrder u)) ∧
    (∃ s, (φ s).1 = .ofAdd 1) ∧
    ∀ (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (δ : K.fixingSubgroup →ₜ* H),
      ∃ l : Multiplicative ℤ_[p] × CoefficientExtension₂.U K →ₜ* H, ∀ s, δ s = l (φ s) := by
  have := Vec.CoefficientExtension₂.zpFinite p K
  obtain ⟨π, hπ⟩ := Vec.CoefficientExtension₂.exists_retract p K
  obtain ⟨w, w1, hw⟩ := Vec.CoefficientExtension₂.exists_unif p K
  have w0 := norm_pos_iff.2 w.ne_zero
  have ex (u : Kˣ) : ∃ n : ℤ, ‖(u : K)‖ = ‖(w : K)‖ ^ n := by
    obtain ⟨n, a, b⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 u.ne_zero) ((one_lt_inv₀ w0).2 w1)
    rw [inv_zpow, ← one_div] at a b
    rw [div_lt_iff₀ (zpow_pos w0 _)] at a
    rw [le_div_iff₀ (zpow_pos w0 _)] at b
    have e : ‖((u * w ^ (n + 1) : Kˣ) : K)‖ = ‖(u : K)‖ * ‖(w : K)‖ ^ (n + 1) := by simp
    refine ⟨-(n + 1), ?_⟩
    have k : ‖(u : K)‖ * ‖(w : K)‖ ^ (n + 1) = 1 := by
      refine b.eq_of_not_lt fun k => ?_
      refine (hw _ (by rw [e]; exact k)).not_gt ?_
      rw [e, zpow_add_one₀ w0.ne', ← mul_assoc]; exact lt_mul_of_one_lt_left w0 a
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left k
  choose v hv using ex
  have v_eq {u : Kˣ} {n : ℤ} (h : ‖(u : K)‖ = ‖(w : K)‖ ^ n) : v u = n :=
    zpow_right_injective₀ w0 w1.ne ((hv u).symm.trans h)
  let val : Kˣ →* Multiplicative ℤ_[p] := .mk' (fun u => .ofAdd (v u : ℤ_[p])) fun a b => by
    rw [v_eq (u := a * b) (n := v a + v b) (by rw [Units.val_mul, norm_mul, hv a, hv b, zpow_add₀ w0.ne']), Int.cast_add, ofAdd_add]
  have val_unit {u : Kˣ} (h : ‖(u : K)‖ = 1) : val u = 1 := by
    show Multiplicative.ofAdd (v u : ℤ_[p]) = 1
    simp [v_eq (n := 0) (h.trans (zpow_zero _).symm)]
  have cv : Continuous val := continuous_of_continuousAt_one val (continuousAt_const.congr
    ((Vec.CoefficientExtension₂.isOpen_U K).mem_nhds (one_mem _) |> fun h => Filter.mem_of_superset h fun u k => (val_unit (Pow.norm_of_sub_one k)).symm))
  let f : Kˣ →ₜ* Multiplicative ℤ_[p] × CoefficientExtension₂.U K := ⟨val.prod π.toMonoidHom, cv.prodMk π.continuous⟩
  obtain ⟨φ, hφ⟩ := ClassFieldTheory₃.exists_hom f
  have fu (u : Kˣ) : φ (art K u) = f u := hφ u _ (artin_eq_mk_art u)
  refine ⟨φ, ?_, fun u => ?_, fun u s e h => ?_, ⟨art K w, ?_⟩, fun H _ _ _ δ => ?_⟩
  · have d : DenseRange f := by
      refine ((PadicInt.denseRange_intCast (p := p)).prodMap (denseRange_id (X := CoefficientExtension₂.U K))).mono ?_
      rintro _ ⟨⟨n, x⟩, rfl⟩
      refine ⟨w ^ n * ((x * (π (w ^ n))⁻¹ : CoefficientExtension₂.U K) : Kˣ), Prod.ext ?_ ?_⟩
      · show val _ = _
        rw [map_mul, val_unit (u := ((x * (π (w ^ n))⁻¹ : CoefficientExtension₂.U K) : Kˣ)) (Pow.norm_of_sub_one (x * (π (w ^ n))⁻¹).2), mul_one]
        show Multiplicative.ofAdd (v (w ^ n) : ℤ_[p]) = _
        rw [v_eq (n := n) (by simp)]; rfl
      · show π _ = _
        simp [hπ]
    intro x
    exact closure_minimal (t := Set.range φ) (by rintro _ ⟨u, rfl⟩; exact ⟨_, fu u⟩) (isCompact_range φ.continuous).isClosed (d x)
  · rw [fu]; exact Prod.ext (val_unit (Pow.norm_of_sub_one u.2)) (hπ u)
  · rw [hφ u s e]
    refine ⟨val_unit h, fun k => ?_⟩
    obtain ⟨m, hm, x, q⟩ := Vec.CoefficientExtension₂.teich p h
    have : π u = x := by
      rw [← hπ x, ← div_eq_one, ← map_div]
      exact Vec.CoefficientExtension₂.eq_one p hm (by rw [← map_pow, q, map_one])
    have kx : IsOfFinOrder (x : Kˣ) := (CoefficientExtension₂.U K).subtype.isOfFinOrder (this ▸ k)
    have q' : u ^ m = (x : Kˣ) ^ m := by rwa [div_pow, div_eq_one] at q
    exact ((q' ▸ kx.pow) : IsOfFinOrder (u ^ m)).of_pow (by rintro rfl; simp [(Fact.out : p.Prime).ne_one] at hm)
  · rw [fu]; show Multiplicative.ofAdd (v w : ℤ_[p]) = _; rw [v_eq (n := 1) (by simp)]; simp
  · let L := onUnits δ
    obtain ⟨z, hz⟩ := IsFiniteZpModule.exists_zpow (p := p) (L w / L (π w : Kˣ))
    let l : Multiplicative ℤ_[p] × CoefficientExtension₂.U K →ₜ* H :=
      ⟨(z.toMonoidHom.comp (.fst _ _)) * ((L.toMonoidHom.comp (CoefficientExtension₂.U K).subtype).comp (.snd _ _)),
        (z.continuous.comp continuous_fst).mul (L.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
    refine ⟨l, eq_of_eq_on_artin_lifts (ε := l.comp φ) fun u s e => ?_⟩
    rw [ContinuousMonoidHom.comp_toFun, hφ u s e, ← onUnits_eq δ e]
    let n := v u
    have nu : ‖((u / w ^ n : Kˣ) : K)‖ = 1 := by
      rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, hv u, div_self (zpow_ne_zero _ w0.ne')]
    have key := Vec.CoefficientExtension₂.hom_ext (p := p) (f := L) (g := L.comp ((Vec.CoefficientExtension₂.incl K).comp π)) (fun x => congrArg L (congrArg Subtype.val (hπ x)).symm) nu
    simp only [map_div, map_zpow, ContinuousMonoidHom.comp_toFun] at key
    show L u = z (.ofAdd (n : ℤ_[p])) * L (π u : Kˣ)
    rw [show Multiplicative.ofAdd (n : ℤ_[p]) = Multiplicative.ofAdd 1 ^ n by simp [← ofAdd_zsmul], map_zpow, hz, div_zpow]
    rw [div_eq_iff_eq_mul.1 key]
    simp [Vec.CoefficientExtension₂.incl, div_eq_mul_inv, mul_comm, mul_left_comm] <;> rfl

theorem mem_of_tors {H : Type} [CommGroup H] (δ : K.fixingSubgroup →* H) (V : Subgroup H) (o : IsOpen (δ ⁻¹' (V : Set H)))
    (pw : ∀ g, ∃ k : ℕ, δ g ^ p ^ k ∈ V) (tors : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → IsOfFinOrder u → δ (art K u) ∈ V)
    {g : K.fixingSubgroup} (hg : ∀ l : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], l g = 1) : δ g ∈ V := by
  let D := (QuotientGroup.mk' V).comp δ
  let _ : TopologicalSpace D.range := ⊥
  have : DiscreteTopology D.range := ⟨rfl⟩
  have ok : IsOpen (D.ker : Set K.fixingSubgroup) := by
    convert o using 1; ext s; simp [D]
  have : Finite (K.fixingSubgroup ⧸ D.ker) := Subgroup.quotient_finite_of_isOpen _ ok
  have : Finite D.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange D).toEquiv
  have : IsFiniteZpModule p D.range := .of_isPGroup fun ⟨_, s, e⟩ => (pw s).imp fun k h => Subtype.ext (by
    subst e; show D s ^ p ^ k = 1
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (by rwa [map_pow]))
  have cD : Continuous D.rangeRestrict := continuous_of_continuousAt_one D.rangeRestrict (continuousAt_const.congr
    (Filter.mem_of_superset (ok.mem_nhds (one_mem _)) fun s h => Subtype.ext (show ((1 : D.range) : H ⧸ V) = D s from h.symm)))
  let D' : K.fixingSubgroup →ₜ* D.range := ⟨D.rangeRestrict, cD⟩
  have := Vec.CoefficientExtension₂.zpFinite p K
  obtain ⟨φ, -, hU, -, -, fac⟩ := exists_model (K := K)
  obtain ⟨l, hl⟩ := fac _ D'
  have a : (φ g).1 = 1 := hg ((ContinuousMonoidHom.fst _ _).comp φ)
  have b : IsOfFinOrder (φ g).2 := finOrder_of_kill _ fun m => hg (m.comp ((ContinuousMonoidHom.snd _ _).comp φ))
  have e : D' g = D' (art K (φ g).2.1) := by rw [hl, hl, hU]; exact congrArg l (Prod.ext a rfl)
  have t : D (art K (φ g).2.1) = 1 := (QuotientGroup.eq_one_iff _).2 (tors _ (φ g).2.2 ((CoefficientExtension₂.U K).subtype.isOfFinOrder b))
  exact (QuotientGroup.eq_one_iff (δ g)).1 ((congrArg Subtype.val e).trans t)

theorem norm_alg {u : Kˣ} (h : ‖(u : K)‖ = 1) : ‖Algebra.norm ℚ_[p] (u : K)‖ = 1 := by rw [ClassFieldTheory₃.norm_norm, h, one_pow]

theorem cyc_unit {u : Kˣ} (h : ‖(u : K)‖ = 1) {s : K.fixingSubgroup} (e : artin K u = QuotientGroup.mk s) :
    ((fixingCyclotomicCharacter s : ℤ_[p]) : ℚ_[p]) = Algebra.norm ℚ_[p] (u : K) := by
  have n := norm_alg h
  have v : (Algebra.norm ℚ_[p] (u : K)).valuation = 0 := by
    rw [Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.2 (Units.ne_zero _)),
      zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_eq_zero] at n
    exact n
  exact (ClassFieldTheory₃.cyclotomic e).trans (by simp [v])

theorem ulog_cycK_eq_logNorm_of_norm_eq_one {u : Kˣ} (h : ‖(u : K)‖ = 1) {s : K.fixingSubgroup} (e : artin K u = QuotientGroup.mk s) :
    ((unitLog₂ (fixingCyclotomicCharacter s)).toAdd : ℚ_[p]) = Vec.logNorm (u : K) := by
  rw [MC.Det.coe_unitLog_eq_padicLog, cyc_unit h e]; rfl

theorem continuous_ulog_cycK : Continuous fun s : K.fixingSubgroup => unitLog₂ (fixingCyclotomicCharacter s) := by
  have c : Continuous fun s : K.fixingSubgroup => fixingCyclotomicCharacter s :=
    (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  have : Continuous (unitLog₂ : ℤ_[p]ˣ → Multiplicative ℤ_[p]) := by
    refine continuous_ofAdd.comp (g := Multiplicative.ofAdd) (f := fun u => (unitLog₂ u).toAdd) (continuous_induced_rng.2 ?_)
    refine continuous_iff_continuousAt.2 fun u => ?_
    show ContinuousAt (fun u => ((unitLog₂ u).toAdd : ℚ_[p])) u
    simp only [MC.Det.coe_unitLog_eq_padicLog]
    exact (HasLog.of_norm p (PadicInt.norm_units u)).continuousAt_padicLog.comp
      (continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p]))).continuousAt
  exact this.comp c

end ArtinAllFieldsProofs.TorusCharacters
