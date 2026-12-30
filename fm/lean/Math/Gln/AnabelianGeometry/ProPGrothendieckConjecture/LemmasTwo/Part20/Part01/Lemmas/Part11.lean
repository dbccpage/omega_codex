import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.BaseFieldFunctional

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical

theorem primitiveRoot_pow_appr_succ_eq_one_iff {p : ℕ} [Fact p.Prime] {θ : ℂ_[p]} {m : ℕ} (hθ : IsPrimitiveRoot θ (p ^ (m + 1)))
    (x : ℤ_[p]) : θ ^ x.appr (m + 1) = 1 ↔ (p : ℤ_[p]) ^ (m + 1) ∣ x := by
  have h := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (m + 1) x)
  have h2 := PadicInt.pow_p_dvd_int_iff (p := p) (m + 1) (x.appr (m + 1) : ℤ)
  rw [Int.cast_natCast] at h2
  rw [hθ.pow_eq_one_iff_dvd, dvd_iff_dvd_of_dvd_sub h, h2, ← Int.natCast_dvd_natCast, Nat.cast_pow]

theorem primitiveRoot_pow_appr_eq_self {p : ℕ} [Fact p.Prime] {θ : ℂ_[p]} {m : ℕ} (hθ : IsPrimitiveRoot θ (p ^ (m + 1)))
    (x : ℤ_[p]) (h1 : (p : ℤ_[p]) ^ (m + 1) ∣ x - 1) : θ ^ x.appr (m + 1) = θ := by
  have h := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (m + 1) x)
  have h2 : (p : ℤ_[p]) ^ (m + 1) ∣ ((1 - (x.appr (m + 1) : ℤ) : ℤ) : ℤ_[p]) := by
    have := dvd_sub h h1
    push_cast
    convert this using 1
    ring
  rw [PadicInt.pow_p_dvd_int_iff] at h2
  have h3 : x.appr (m + 1) ≡ 1 [MOD p ^ (m + 1)] := Nat.modEq_iff_dvd.2 (by push_cast; exact h2)
  have h4 : x.appr (m + 1) ≡ 1 [MOD orderOf θ] := by rw [← hθ.eq_orderOf]; exact h3
  have := (hθ.isOfFinOrder (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).pow_eq_pow_iff_modEq.2 h4
  simpa using this

theorem j2_holds : J2 := by
  intro p _ Y k G _ _ _ E _ _ _ α cα _ O l m N d s oO cl le hN hd _ tor D hD sD sO b θ ψ ϖ hθ hψ
    H1 H2 H3 H4 H5
  have oN : IsOpen (N : Set Y.Q) := by
    have h1 : IsOpen {y : O | (p : ℤ_[p]) ^ (m + 1) ∣ (l y).toAdd} :=
      (V.st_op (m + 1)).preimage (continuous_toAdd.comp cl)
    have h2 := oO.isOpenMap_subtype_val _ h1
    convert h2 using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, le hx⟩, (hN ⟨x, le hx⟩).1 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hN y).2 hy
  have S : j2S O N ψ d θ (p ^ (m + 1)) :=
    ⟨le, oN, hθ, Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt,
      by rw [hψ]; exact primitiveRoot_pow_appr_eq_self hθ _ hd, fun y => by rw [hN, hψ, primitiveRoot_pow_appr_succ_eq_one_iff hθ], fun y => ⟨_, hψ y⟩⟩
  have vsO : ∀ A ∈ LayerVertexGroups G O, A ≤ O := by
    rintro A ⟨v, g, rfl⟩
    exact inf_le_left
  have W : j2W O N d θ (p ^ m) D (OtherVertexGroups G O D) ϖ :=
    { fd := fun v hv => SO.A.exists_finiteDimensional_values oN hv
      hz := hθ.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ p m)
      dO := vsO D hD
      dS := sD
      oO := fun A hA => ⟨vsO A hA.1, sO A hA⟩
      un := fun g h1 h2 => Subtype.ext (H1 g.1 g.2 fun A hA x hx => by
        by_cases hv : A ∈ OtherVertexGroups G O D
        · exact h2 A hv x hx
        · have : ∃ q ∈ O, A = D.map (MulAut.conj q).toMonoidHom := by
            by_contra hn
            push Not at hn
            exact hv ⟨hA, hn⟩
          obtain ⟨q, hq, rfl⟩ := this
          obtain ⟨y, hy, rfl⟩ := hx
          exact j2_cl S (h := g.1) (h' := fun _ => 0) (fun ν hν y => (mem_newForms_iff.1 g.2).cj hν y)
            (fun _ _ _ => rfl) (vsO D hD) sD h1 hq hy)
      pj := H2 }
  have cα' : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  have near : ∀ᶠ e in 𝓝 (1 : E), j2K O N (α e) := by
    have h1 : ∀ᶠ e in 𝓝 (1 : E), ∀ y ∈ (Set.univ : Set Y.Q), α e y * y⁻¹ ∈ N :=
      isCompact_univ.eventually_forall_of_forall_eventually fun y _ => by
        have c : Continuous fun z : E × Y.Q => α z.1 z.2 * z.2⁻¹ := cα.mul continuous_snd.inv
        exact c.continuousAt.tendsto.eventually (oN.mem_nhds (by simp))
    filter_upwards [h1] with e he
    refine ⟨cα' e, fun x => ?_, fun y _ => he y trivial⟩
    have := le (he x trivial)
    constructor
    · intro h
      simpa using O.mul_mem (O.inv_mem this) h
    · intro h
      simpa using O.mul_mem this h
  have Ks : j2K O N (α s) := by
    obtain ⟨c, ⟨-, hc⟩, hcy⟩ := tor
    have nn : ∀ y ∈ O, α s y * y⁻¹ ∈ N := fun y hy => by
      have := (hN (c ⟨y, hy⟩ * ⟨y, hy⟩⁻¹)).2 (by
        rw [map_mul, hc l cl, map_inv, mul_inv_cancel]; simp)
      rwa [Subgroup.coe_mul, hcy] at this
    have io : ∀ y ∈ O, α s y ∈ O := fun y hy => hcy ⟨y, hy⟩ ▸ (c ⟨y, hy⟩).2
    have hle : O.map (α s).toMonoidHom ≤ O := by
      rintro _ ⟨y, hy, rfl⟩
      exact io y hy
    obtain ⟨e, he⟩ := Y.pro ⟨O, oO⟩
    have hi : (O.map (α s).toMonoidHom).index = O.index := Subgroup.index_map_equiv (H := O) (α s)
    have h1 := Subgroup.relIndex_mul_index hle
    have h0 : 0 < O.index := by
      rw [show O.index = p ^ e from he]
      exact pow_pos (Fact.out : p.Prime).pos _
    have h2 : (O.map (α s).toMonoidHom).relIndex O = 1 :=
      Nat.eq_of_mul_eq_mul_right h0 (by rw [h1, hi, one_mul])
    have h3 := Subgroup.relIndex_eq_one.1 h2
    refine ⟨cα' s, fun x => ⟨fun h => ?_, io x⟩, nn⟩
    obtain ⟨y, hy, e⟩ := h3 h
    exact (α s).injective e ▸ hy
  obtain ⟨π, c1, c2, c3⟩ := j2_main S W
  refine ⟨π, fun c => ⟨fun h => (c1 c).1 ((bounding_iff_restrictExtendByZero_eq_zero S (j2_ex S W.dO W.dS) c.2).1 (h.2 D rfl)),
    fun h => (c1 c).2 fun A hA => (bounding_iff_restrictExtendByZero_eq_zero S (j2_ex S (W.oO A hA).1 (W.oO A hA).2) c.2).1 (h.2 A hA)⟩,
    ?_, s, tor, fun ck A h on => c2 (α s) Ks H4 ck A h on, fun f h1 h2 => ?_⟩
  · filter_upwards [H3, near] with e he hK ck A h on
    exact c2 (α e) hK he ck A h on
  · refine c3 f {k | ∃ e, k = α e ∧ j2K O N (α e) ∧ SurfaceElementCondition α f e} ?_ fun T hT hTd =>
      H5 T ?_ hTd (hT _ ⟨s ^ b, rfl, by rw [map_pow]; exact Ks.pow b, h2⟩)
    · rintro _ ⟨e, rfl, K, cm⟩
      exact ⟨K, cm⟩
    · filter_upwards [h1, near] with e a1 a2
      exact hT _ ⟨e, rfl, a2, a1⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
