import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.LevelOfFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
theorem exists_int_fun_doubleCoset_exponent {G : Type} [Group G] (γ δ : G) : ∃ θ : G → ℤ, ∀ (y : G) (a b : ℤ), ∃ w : ℤ, y⁻¹ * γ ^ (θ (γ ^ a * y * δ ^ b) - θ y - a) * y * δ ^ w = 1 := by
  let R : Setoid G := ⟨fun x y => ∃ a b : ℤ, γ ^ a * x * δ ^ b = y, fun x => ⟨0, 0, by simp⟩,
    by rintro x _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by group⟩, by rintro x _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩; exact ⟨a' + a, b + b', by group⟩⟩
  choose z w hz using fun x => (Quotient.mk_out (s := R) x : ∃ a b : ℤ, γ ^ a * _ * δ ^ b = x)
  refine ⟨z, fun y a b => ⟨w (γ ^ a * y * δ ^ b) - w y - b, ?_⟩⟩
  have h1 := hz (γ ^ a * y * δ ^ b)
  have h2 := hz y
  rw [← (Quotient.sound ⟨a, b, rfl⟩ : Quotient.mk R y = Quotient.mk R (γ ^ a * y * δ ^ b))] at h1
  generalize (Quotient.mk R y).out = s at h1 h2
  generalize z (γ ^ a * y * δ ^ b) = z1 at h1 ⊢
  generalize w (γ ^ a * y * δ ^ b) = w1 at h1 ⊢
  generalize z y = z0 at h2 ⊢
  generalize w y = w0 at h2 ⊢
  calc _ = y⁻¹ * γ ^ (-a) * (γ ^ z1 * s * δ ^ w1) * δ ^ (-b) := by rw [← h2]; group
    _ = 1 := by rw [h1]; group
theorem measure_eq_zero_of_invariant_of_apply_one {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (c : Multiplicative ℤ_[p] →ₜ* Q)
    (hc : ∀ y s t, s ≠ 1 → y * c s * y⁻¹ = c t → ∃ t', y = c t') (m : TestFunctionFunctional p Q) (hm : IsPadicMeasure₂ m)
    (h : ∀ k (φ ψ : LocallyConstant Q (ZMod (p ^ k))), (∀ t, φ (t * c (ofAdd 1)) = φ t) → (∀ t, ψ t = φ (c (ofAdd 1) * t)) → m k φ = m k ψ)
    (k : ℕ) (φ : LocallyConstant Q (ZMod (p ^ k))) (h1 : ∀ t, φ (t * c (ofAdd 1)) = φ t) (h0 : φ 1 = 0) : m k φ = 0 := by
  have e (r : ℕ) : c (ofAdd (r : ℤ_[p])) = c (ofAdd 1) ^ r := by rw [← map_pow, ← ofAdd_nsmul]; simp
  have hC (s : ℤ_[p]) : φ (c (ofAdd s)) = 0 := by
    refine (PadicInt.denseRange_natCast (p := p)).induction_on s ?_ fun r => ?_
    · exact (φ.isLocallyConstant.isClosed_fiber 0).preimage (f := fun s : ℤ_[p] => c (ofAdd s)) (by fun_prop)
    · rw [e]
      induction r with
      | zero => simpa
      | succ r ih => rw [pow_succ, h1, ih]
  set q := c (ofAdd 1) with hq0
  let T (r : ℕ) (ψ : LocallyConstant Q (ZMod (p ^ k))) : LocallyConstant Q (ZMod (p ^ k)) :=
    ⟨fun t => ψ (q ^ r * t), ψ.isLocallyConstant.comp_continuous (by fun_prop)⟩
  have hT (r : ℕ) (ψ : LocallyConstant Q (ZMod (p ^ k))) (hψ : ∀ t, ψ (t * q) = ψ t) : m k (T r ψ) = m k ψ := by
    induction r with
    | zero => congr 1; ext t; simp [T]
    | succ c ih =>
      rw [← ih]
      refine (h k _ _ (fun t => ?_) fun t => ?_).symm
      · change ψ _ = ψ _
        rw [← mul_assoc, hψ]
      · change ψ _ = ψ _
        rw [pow_succ, mul_assoc]
  obtain ⟨U, hU⟩ := exists_level_of_locallyConstant_pi (ι := Unit) (fun t => φ (t ())) (φ.isLocallyConstant.comp_continuous (continuous_apply _))
  have hfin : Finite (Q ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have hr := U.toSubgroup.pow_index_mem q
  have r0 : U.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  set r := U.toSubgroup.index
  have hφ (t : Q) : φ (q ^ r * t) = φ t := hU (fun _ => t) (fun _ => q ^ r * t) fun _ => by
    have := U.isNormal'.conj_mem _ hr t⁻¹; rw [inv_inv, mul_assoc] at this; exact this
  have hK : IsClosed ((fun z : Q × ℤ_[p] × ℤ_[p] => z.1⁻¹ * c (ofAdd (r * z.2.1)) * z.1 * c (ofAdd z.2.2)) ''
      ({y | φ y = 0}ᶜ ×ˢ {t | PadicInt.toZModPow k t = 0}ᶜ ×ˢ Set.univ)) :=
    (((φ.isLocallyConstant.isOpen_fiber 0).isClosed_compl.prod (((isLocallyConstant_toZModPow₉ k).isOpen_fiber 0).isClosed_compl.prod isClosed_univ)).isCompact.image
      (by fun_prop)).isClosed
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hK.isOpen_compl (by
    rintro ⟨⟨y, s, t⟩, ⟨hy, hs, -⟩, h⟩
    obtain ⟨t', h'⟩ := hc y⁻¹ (ofAdd (r * s)) (ofAdd t)⁻¹ (fun h2 => by
      have : (r : ℤ_[p]) * s = 0 := h2
      exact hs (by simp [(mul_eq_zero.1 this).resolve_left (by exact_mod_cast r0)])) (by
        rw [inv_inv, map_inv]; exact eq_inv_of_mul_eq_one_left h)
    refine hy ?_
    rw [inv_eq_iff_eq_inv, ← map_inv] at h'
    exact h' ▸ hC (toAdd t'⁻¹))
  let π := QuotientGroup.mk' V.toSubgroup
  have hπ : IsLocallyConstant π := by
    have : DiscreteTopology (Q ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  obtain ⟨θ, hθ⟩ := exists_int_fun_doubleCoset_exponent (π (q ^ r)) (π q)
  have H (y : Q) (a b : ℤ) : φ y * θ (π ((q ^ r) ^ a * y * q ^ b)) = φ y * (θ (π y) + a) := by
    by_cases hy : φ y = 0
    · simp [hy]
    obtain ⟨w, hw⟩ := hθ (π y) a b
    simp only [← map_zpow, ← map_mul, ← map_inv] at hw
    congr 1
    by_contra hn
    refine hV ((QuotientGroup.eq_one_iff _).1 hw) ⟨⟨y, ((θ (π ((q ^ r) ^ a * y * q ^ b)) - θ (π y) - a : ℤ) : ℤ_[p]), (w : ℤ_[p])⟩, ⟨hy, fun h2 => hn ?_, trivial⟩, ?_⟩
    · simp only [Set.mem_ofPred_eq, map_intCast] at h2
      push_cast at h2
      linear_combination h2
    · generalize θ (π ((q ^ r) ^ a * y * q ^ b)) - θ (π y) - a = z
      rw [← e, hq0, ← map_zpow c, ← map_zpow c, ← ofAdd_zsmul, ← ofAdd_zsmul]
      simp [mul_comm]
  let ψ : LocallyConstant Q (ZMod (p ^ k)) := ⟨fun t => φ t * θ (π t), φ.isLocallyConstant.mul (hπ.comp fun x => (θ x : ZMod (p ^ k)))⟩
  have : T r ψ = ψ + φ := by
    ext t
    change φ _ * θ (π _) = φ t * θ (π t) + φ t
    have := H t 1 0
    simp only [zpow_one, zpow_zero, mul_one, Int.cast_one] at this
    rw [hφ, this]; ring
  have h2 := hT r ψ fun t => by
    change φ _ * θ (π _) = φ t * θ (π t)
    have := H t 0 1
    simp only [zpow_one, zpow_zero, one_mul, Int.cast_zero, add_zero] at this
    rw [h1, this]
  rw [this, hm.1] at h2
  simpa using h2
theorem thD5 : SurfaceGroupBasicProperties → CentralisersProcyclicMalnormal → D5 := by
  classical
  rintro ⟨-, hU, hZ, -⟩ hCZ p _ g Q _ _ _ S q m hq hm h
  have := (hZ p).1
  obtain ⟨l, ⟨hl, -⟩, -⟩ := hU p _ _ Q S (Multiplicative ℤ_[p]) (hZ p).2.1 (fun _ => ofAdd 1) (fun _ => 1) ![] (by simp [rel])
  have lq : l q = ofAdd 1 := (hq l).trans (hl 0)
  obtain ⟨x, -, h2, h3⟩ := hCZ p _ _ Q S q (by omega) (by rintro rfl; rw [map_one] at lq; exact zero_ne_one (congrArg toAdd lq))
  obtain ⟨t0, rfl⟩ := (h2 q).1 (Commute.refl q)
  let μ (a : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
    { toFun t := ofAdd (a * toAdd t), map_one' := by simp, map_mul' s t := by simp [mul_add, ofAdd_add], continuous_toFun := by fun_prop }
  have hu : toAdd (l (x (ofAdd 1))) * toAdd t0 = 1 := by
    have := continuous_hom_padicInt_ext_one (l.comp x).toMonoidHom (μ (toAdd (l (x (ofAdd 1))))).toMonoidHom (l.comp x).continuous_toFun (μ _).continuous_toFun
      (by change l (x _) = ofAdd (_ * 1); simp)
    exact congrArg toAdd ((DFunLike.congr_fun this t0).symm.trans lq)
  have e : (x.comp (μ (toAdd t0))) (ofAdd 1) = x t0 := by change x (ofAdd (_ * 1)) = _; simp
  have key := measure_eq_zero_of_invariant_of_apply_one (x.comp (μ (toAdd t0))) (fun y s t hs hy => by
    obtain ⟨t', rfl⟩ := h3 y _ _ (fun h2 => by
      have : toAdd t0 * toAdd s = 0 := h2
      rcases mul_eq_zero.1 this with h4 | h4
      · simp [h4] at hu
      · exact hs h4) hy
    refine ⟨μ (toAdd (l (x (ofAdd 1)))) t', ?_⟩
    change _ = x (ofAdd (_ * (_ * _)))
    rw [← mul_assoc, mul_comm (toAdd t0), hu]; simp) m hm (by rw [e]; exact h)
  rw [e] at key
  obtain ⟨s, hs⟩ := exists_padicInt_of_compatible_residues₂ (fun k => m k (LocallyConstant.const _ 1)) fun k k' hk =>
    (hm.2 k' k (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom _ _ fun t => (map_one (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)))).symm).symm
  refine ⟨s, fun k φ hφ => ?_⟩
  have h5 := key k (φ - LocallyConstant.const _ (φ 1)) (fun t => congrArg (· - φ 1) (hφ t)) (sub_self _)
  have h6 := hm.2 k k (AddMonoidHom.mulRight (φ 1)) (LocallyConstant.const _ 1) (LocallyConstant.const _ (φ 1)) fun t => (one_mul _).symm
  rw [← sub_add_cancel φ (LocallyConstant.const _ (φ 1)), hm.1, h5, h6, hs]
  simp
end ProPGrothendieck.CuspidalExtension
