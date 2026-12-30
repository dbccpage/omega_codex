import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open PowerSeries
open scoped Pointwise
section
variable {E : Type} [Field E]
def coeffsMemValuationSubring (W : ValuationSubring E) (u : PowerSeries E) : Prop := ∀ n, coeff n u ∈ W
variable {W : ValuationSubring E} {u v : PowerSeries E}
theorem p3_mul (a : coeffsMemValuationSubring W u) (b : coeffsMemValuationSubring W v) : coeffsMemValuationSubring W (u * v) := fun n => by
  rw [coeff_mul]; exact sum_mem fun i _ => mul_mem (a _) (b _)
theorem p3_der (a : coeffsMemValuationSubring W u) : coeffsMemValuationSubring W (CompatibilityTheory.PowerSeries.derivative E u) := fun n => by
  rw [coeff_derivative]; exact mul_mem (a _) (add_mem (natCast_mem W n) (one_mem W))
theorem p3_inv (a : coeffsMemValuationSubring W u) (h : constantCoeff u = 1) : coeffsMemValuationSubring W u⁻¹ := by
  let u0 : PowerSeries W := PowerSeries.mk fun n => ⟨coeff n u, a n⟩
  have e : map W.subtype u0 = u := by ext n; simp [u0]
  have h0 : constantCoeff u0 = ((1 : Wˣ) : W) := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simpa using h
  have m := congrArg (map W.subtype) (mul_invOfUnit u0 1 h0)
  rw [map_mul, map_one, e, mul_comm] at m
  rw [← (eq_inv_iff_mul_eq_one (by rw [h]; exact one_ne_zero)).2 m]
  intro n; rw [coeff_map]; exact (coeff n (invOfUnit u0 1)).2
theorem p3_geo (t : E) : (1 - C t * PowerSeries.X) * (PowerSeries.mk fun i => t ^ i) = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul, coeff_one, pow_succ']
theorem p3_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : PowerSeries R) :
    map f (CompatibilityTheory.PowerSeries.derivative R u) = CompatibilityTheory.PowerSeries.derivative S (map f u) := by
  ext n; simp [coeff_derivative]
end
variable {p : ℕ} (X : CharPTower p)
theorem place_smul_cover (γ : X.F) {W : ValuationSubring X.E} (h : IsPlaceTrivialOnConstants X.k W) : IsPlaceTrivialOnConstants X.k (γ • W) := by
  refine ⟨fun e => h.1 (top_unique fun z _ => ?_), fun x hx => ?_⟩
  · have : γ • z ∈ γ • W := by rw [e]; trivial
    exact ValuationSubring.smul_mem_pointwise_smul_iff.1 this
  · rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact h.2 _ (hx.algHom (MulSemiringAction.toAlgHom X.k X.E γ⁻¹))
theorem p3_orb {V : Subgroup X.F} {W W' : ValuationSubring X.E} {δ : X.F} (h : δ ∈ V) :
    (∃ γ ∈ V, δ • W' = γ • W) ↔ ∃ γ ∈ V, W' = γ • W :=
  ⟨fun ⟨γ, a, b⟩ => ⟨δ⁻¹ * γ, mul_mem (inv_mem h) a, by rw [mul_smul, ← b, inv_smul_smul]⟩,
   fun ⟨γ, a, b⟩ => ⟨δ * γ, mul_mem h a, by rw [mul_smul, b]⟩⟩
theorem p3_step (h1 : P1) (V : OpenSubgroup X.F) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (W : ValuationSubring X.E) (a : X.E) :
    ∃ φ, ∀ W', IsPlaceTrivialOnConstants X.k W' → ((∃ γ ∈ V.toSubgroup, W' = γ • W) → φ - a ∈ W') ∧ ((¬ ∃ γ ∈ V.toSubgroup, W' = γ • W) → φ ∈ W') := by
  classical
  let U : OpenSubgroup X.F := V ⊓ ⟨MulAction.stabilizer X.F a, ok.2.2.1 a⟩
  obtain ⟨e, he⟩ := ok.2.1 U
  have : U.toSubgroup.FiniteIndex := ⟨by rw [he]; exact pow_ne_zero _ hp.ne_zero⟩
  have := Fintype.ofFinite (X.F ⧸ U.toSubgroup)
  have k := (h1 p X U hp ok).2.2 (fun W' => if ∃ γ ∈ V.toSubgroup, W' = γ • W then a else 0)
    (Finset.univ.image fun q : X.F ⧸ U.toSubgroup => q.out⁻¹ • W) (fun W' => ⟨fun γ hγ => ?_, fun γ hγ => ?_, ?_⟩)
  · obtain ⟨φ, hφ⟩ := k
    refine ⟨φ, fun W' h => ⟨fun o => ?_, fun o => ?_⟩⟩
    · have := hφ W' h; rwa [if_pos o] at this
    · have := hφ W' h; rwa [if_neg o, sub_zero] at this
  · split_ifs
    · exact hγ.2
    · exact smul_zero γ
  · exact if_congr (p3_orb X hγ.1) rfl rfl
  · split_ifs with o
    · obtain ⟨γ, -, rfl⟩ := o
      obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ⁻¹
      refine .inr ⟨δ.1⁻¹, inv_mem δ.2, Finset.mem_image.2 ⟨(γ⁻¹ : X.F), Finset.mem_univ _, ?_⟩⟩
      rw [hδ, mul_inv_rev, inv_inv, mul_smul]
    · exact .inl (zero_mem _)
theorem p3_of (h1 : P1) : P3 := by
  intro p X V hp ok W s hs
  classical
  choose Φ hΦ using p3_step X h1 V hp ok W
  set t := s⁻¹ with ht
  let q : ℕ → X.E := fun n => Nat.rec 1 (fun _ a => Φ (-(t * a)) + t * a) n
  let w : PowerSeries X.E := PowerSeries.mk q
  let l : PowerSeries X.E := 1 - C t * PowerSeries.X
  let g : PowerSeries X.E := PowerSeries.mk fun i => t ^ i
  have lg : l * g = 1 := p3_geo t
  have w0 : constantCoeff w = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; rfl
  obtain ⟨u, hu⟩ : ∃ u, u = w * l := ⟨_, rfl⟩
  have u0 : constantCoeff u = 1 := by simp [hu, w0, l]
  have ug : u * g = w := by rw [hu, mul_assoc, lg, mul_one]
  have A : ∀ W', IsPlaceTrivialOnConstants X.k W' → (∃ γ ∈ V.toSubgroup, W' = γ • W) → coeffsMemValuationSubring W' w := fun W' h o n => by
    rw [coeff_mk]
    cases n with
    | zero => exact one_mem _
    | succ n => have := (hΦ (-(t * q n)) W' h).1 o; rwa [sub_neg_eq_add] at this
  have B : ∀ W', IsPlaceTrivialOnConstants X.k W' → (¬ ∃ γ ∈ V.toSubgroup, W' = γ • W) → coeffsMemValuationSubring W' u := fun W' h o n => by
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, u0]; exact one_mem _
    | succ n =>
      have : coeff (n + 1) u = Φ (-(t * q n)) := by
        rw [hu, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_mk]
        show Φ (-(t * q n)) + t * q n - _ = _
        ring
      rw [this]; exact (hΦ _ W' h).2 o
  let τ : X.F → PowerSeries X.E →+* PowerSeries X.E := fun γ => map (MulSemiringAction.toRingHom X.F X.E γ)
  have tc : ∀ γ a n, coeff n (τ γ a) = γ • coeff n a := fun γ a n => by simp [τ]
  have tl : ∀ γ, τ γ l = l := fun γ => by
    have : γ • t = t := by rw [ht, smul_inv'', hs.2.1 γ trivial]
    simp [τ, l, this]
  have tk : ∀ γ (a : PowerSeries X.k), τ γ (map (algebraMap _ _) a) = map (algebraMap _ _) a := fun γ a => by
    ext n; rw [tc, coeff_map, smul_algebraMap]
  have tf : ∀ γ W' a, coeffsMemValuationSubring (γ⁻¹ • W') a → coeffsMemValuationSubring W' (τ γ a) := fun γ W' a h n => by
    rw [tc]; exact ValuationSubring.mem_inv_pointwise_smul_iff.1 (h n)
  have uu : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by rw [u0]; exact one_ne_zero)
  have ww : w * w⁻¹ = 1 := PowerSeries.mul_inv_cancel w (by rw [w0]; exact one_ne_zero)
  have lu : l * u⁻¹ = w⁻¹ := by
    rw [← mul_one (l * u⁻¹), ← ww]; linear_combination w⁻¹ * uu - w⁻¹ * u⁻¹ * hu
  have K : ∀ γ : V.toSubgroup, ∃ c : PowerSeries X.k, τ γ u = map (algebraMap _ _) c * u := fun γ => by
    have : ∀ n, ∃ c, coeff n (τ γ u * u⁻¹) = algebraMap X.k X.E c := fun n =>
      (h1 p X V hp ok).2.1 _ fun W' h => by
        have h' := place_smul_cover X γ.1⁻¹ h
        have e := p3_orb X (W := W) (W' := W') (inv_mem γ.2)
        by_cases o : ∃ γ ∈ V.toSubgroup, W' = γ • W
        · have : τ γ u * u⁻¹ = τ γ w * w⁻¹ := by
            rw [← lu, ← mul_assoc]; congr 1; rw [hu, map_mul, tl]
          rw [this]
          exact p3_mul (tf _ _ _ (A _ h' (e.2 o))) (p3_inv (A _ h o) w0) n
        · exact p3_mul (tf _ _ _ (B _ h' (mt e.1 o))) (p3_inv (B _ h o) u0) n
    choose c hc using this
    refine ⟨PowerSeries.mk c, ?_⟩
    have : map (algebraMap X.k X.E) (PowerSeries.mk c) = τ γ u * u⁻¹ := by ext n; rw [hc, coeff_map, coeff_mk]
    rw [this]; linear_combination (-τ γ u) * uu
  choose χ hχ using K
  have inj := map_injective (algebraMap X.k X.E) (algebraMap X.k X.E).injective
  have un : u ≠ 0 := left_ne_zero_of_mul_eq_one uu
  have c1 : χ 1 = 1 := inj (mul_right_cancel₀ un (by
    rw [← hχ, map_one, one_mul]; ext n; rw [tc]; exact one_smul _ _))
  have cm : ∀ a b, χ (a * b) = χ a * χ b := fun a b => inj (mul_right_cancel₀ un (by
    have : τ (a * b : V.toSubgroup) u = τ a (τ b u) := by ext n; rw [tc, tc, tc]; exact mul_smul _ _ _
    rw [← hχ, this, hχ b, map_mul, tk, hχ, map_mul]; ring))
  have ci : ∀ a, χ a * χ a⁻¹ = 1 := fun a => by rw [← cm, mul_inv_cancel, c1]
  refine ⟨u, ⟨⟨χ, c1⟩, cm⟩, ⟨u0, fun γ n => ?_, fun W' n h => ⟨fun o => ?_, fun o => ?_⟩⟩, fun γ f hf => ?_⟩
  · rw [← tc, hχ]; rfl
  · have := A W' h o n; rwa [← ug] at this
  · exact B W' h (fun ⟨γ, a, b⟩ => o γ a b) n
  have ld : CompatibilityTheory.PowerSeries.derivative X.E l = -C t := by
    simp [l, Derivation.leibniz]
  have D : -(CompatibilityTheory.PowerSeries.derivative X.E u * u⁻¹) - C t * g = -(CompatibilityTheory.PowerSeries.derivative X.E w * w⁻¹) := by
    have e : CompatibilityTheory.PowerSeries.derivative X.E u = w * -C t + l * CompatibilityTheory.PowerSeries.derivative X.E w := by
      rw [hu, Derivation.leibniz, ld, smul_eq_mul, smul_eq_mul]
    rw [e, ← lu]
    linear_combination (C t * g) * uu - (C t * u⁻¹) * ug
  have : f = -(CompatibilityTheory.PowerSeries.derivative X.k (χ γ) * χ γ⁻¹) := by
    ext n
    have := hf n (coeff n (-(CompatibilityTheory.PowerSeries.derivative X.E u * u⁻¹)))
      (fun δ => if h : δ ∈ V.toSubgroup then coeff n (-(CompatibilityTheory.PowerSeries.derivative X.k (χ ⟨δ, h⟩) * χ ⟨δ, h⟩⁻¹)) else 0)
      ⟨fun W' h => ⟨fun o => ?_, fun o => ?_⟩, fun δ hδ => ?_⟩
    · rw [← this, dif_pos γ.2]
    · have e : t ^ (n + 1) = coeff n (C t * g) := by rw [coeff_C_mul, coeff_mk, pow_succ']
      rw [e, ← map_sub, D, map_neg]
      exact neg_mem (p3_mul (p3_der (A _ h o)) (p3_inv (A _ h o) w0) n)
    · have b := B W' h (fun ⟨γ, a, b⟩ => o γ a b)
      rw [map_neg]
      exact neg_mem (p3_mul (p3_der b) (p3_inv b u0) n)
    · simp only [dif_pos hδ]
      rw [← tc, ← coeff_map, ← map_add]
      congr 1
      have e1 := hχ ⟨δ, hδ⟩
      have e2 := congrArg (map (algebraMap X.k X.E)) (ci ⟨δ, hδ⟩)
      have e3 := congrArg (τ δ) uu
      have e4 : τ δ (CompatibilityTheory.PowerSeries.derivative X.E u) = CompatibilityTheory.PowerSeries.derivative X.E (τ δ u) := p3_map _ _
      rw [map_mul, map_one] at e2 e3
      simp only at e1
      rw [map_neg, map_neg, map_mul, map_mul, e4, p3_map]
      rw [e1] at e3 ⊢
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      generalize map (algebraMap X.k X.E) (χ ⟨δ, hδ⟩) = a at *
      generalize map (algebraMap X.k X.E) (χ ⟨δ, hδ⟩⁻¹) = b at *
      have e5 : τ δ u⁻¹ = b * u⁻¹ := by
        linear_combination (b * u⁻¹) * e3 - (τ δ u⁻¹ * u * u⁻¹) * e2 - τ δ u⁻¹ * uu
      rw [e5]
      linear_combination -(CompatibilityTheory.PowerSeries.derivative X.E u * u⁻¹) * e2 - (CompatibilityTheory.PowerSeries.derivative X.E a * b) * uu
  show CompatibilityTheory.PowerSeries.derivative X.k (χ γ) = -(χ γ * f)
  rw [this]
  linear_combination (-CompatibilityTheory.PowerSeries.derivative X.k (χ γ)) * ci γ
end ProPGrothendieck.CurveTowers.S
