import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.DivisibleDifferential

noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.WeilPairingLegendre
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p)

theorem inv_p_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Nat.Prime.one_lt Fact.out))

variable (p) in
theorem geom (C : ℝ) : Tendsto (fun r : ℕ => C * (p : ℝ)⁻¹ ^ r) atTop (𝓝 0) :=
  mul_zero C ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) inv_p_lt).const_mul C

theorem lin_eq (l : (Unit × X.Φ → ℂ) →ₗ[ℂ] ℂ) (z) : l z = ∑ σ, z ((), σ) * l (dir X σ) := by
  conv_lhs => rw [← (Pi.basisFun ℂ _).sum_repr z]
  simp [Fintype.sum_prod_type]

theorem der_eq (G : (Unit × X.Φ → ℂ) → ℂ) (v) : der v G 0 = ∑ σ, v ((), σ) * der (dir X σ) G 0 := lin_eq X (fderiv ℂ G 0).toLinearMap v

def chr (r : ℕ) : (Unit × X.Φ → ℂ) → ℂ := (exists_char X r).choose

theorem chr_loc (r) : Fn X.ι (stdLat X.Φ Unit) {0} (chr X r) := (exists_char X r).choose_spec.1.mono (by simp)
theorem chr_pt {r y} (h : IsIntegral ℤ ((p : k) ^ r * y)) : chr X r (pt X y) = etr y := (exists_char X r).choose_spec.2 y h

theorem chr_chart (r) : ∃ c : Chart X.ι (stdLat X.Φ Unit), c.IsFn (chr X r) ∧
    ∀ y, IsIntegral ℤ ((p : k) ^ r * y) → pt X y ∈ c.tube ∧ chr X r (pt X y) = etr y :=
  (exists_char X r).choose_spec.1.isFn.imp fun _ h => ⟨h.2, fun _ hy => ⟨h.1 (mem_div X fun _ => hy), chr_pt X hy⟩⟩

theorem close (P : X.Params) {G G' r} (h : Fn X.ι (stdLat X.Φ Unit) {0} G) (h' : Fn X.ι (stdLat X.Φ Unit) {0} G')
    (e : ∀ y ∈ tor X r, G (pt X y) = G' (pt X y)) (σ) :
    dist (X.ι (der (dir X σ) G 0)) (X.ι (der (dir X σ) G' 0)) ≤ ‖X.ι (P.ω σ)‖ * (p : ℝ)⁻¹ ^ r := by
  simpa [dist_eq_norm, der, fderiv_sub (h.an rfl).differentiableAt (h'.an rfl).differentiableAt] using
    flat P ((loc X).sub_mem h h') (fun y hy => sub_eq_zero.2 (e y hy)) σ

theorem isPeriod : IsPeriod X.ι X.Φ X.Ω := by
  obtain ⟨P⟩ := X.nonempty_params
  have step : ∀ σ r, dist (X.ι (der (dir X σ) (chr X r) 0)) (X.ι (der (dir X σ) (chr X (r + 1)) 0)) ≤ ‖X.ι (P.ω σ)‖ * (p : ℝ)⁻¹ ^ r :=
    fun σ r => close X P (chr_loc X _) (chr_loc X _) (fun y hy => (chr_pt X hy.2).trans (chr_pt X (by
      rw [pow_succ', mul_assoc, ← nsmul_eq_mul]; exact IsIntegral.nsmul hy.2 p)).symm) σ
  choose Ω hΩ using fun σ => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ inv_p_lt (step σ))
  refine Classical.epsilon_spec (p := IsPeriod X.ι X.Φ) ⟨Ω, ∑ σ, (‖X.ι (P.ω σ)‖ + ‖X.ι (P.ω σ)‖ / (1 - (p : ℝ)⁻¹)), fun r c G hG h v hv => ?_⟩
  have l : Fn X.ι _ {0} G := .of_isFn hG (singleton_subset_iff.2 ((pt X).map_zero ▸ (h 0 (by simp [isIntegral_zero])).1))
  rw [← der, der_eq, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun σ _ => ?_
  rw [map_mul, mul_comm (Ω σ), ← mul_sub, norm_mul, ← dist_eq_norm, add_mul, div_mul_eq_mul_div]
  exact (mul_le_of_le_one_left dist_nonneg (hv σ)).trans ((dist_triangle ..).trans (add_le_add
    (close X P l (chr_loc X r) (fun y hy => (h y hy.2).2.trans (chr_pt X hy.2).symm) σ)
    (dist_le_of_le_geometric_of_tendsto _ _ inv_p_lt (step σ) (hΩ σ) r)))

theorem chr_near {Ω} (h : IsPeriod X.ι X.Φ Ω) (σ) : ∃ C, ∀ r, ‖X.ι (der (dir X σ) (chr X r) 0) - Ω σ‖ ≤ C * (p : ℝ)⁻¹ ^ r := h.imp fun C h r => by
  obtain ⟨c, a, b⟩ := chr_chart X r
  have := h r c _ a b (fun τ => dir X σ ((), τ)) fun τ => by by_cases e : τ = σ <;> simp [e]
  rwa [Fintype.sum_eq_single σ fun τ e => by simp [e], dir, Pi.single_eq_same, map_one, mul_one] at this

theorem tendsto_of_near {f : ℕ → ℂ_[p]} {x} (h : ∃ C, ∀ r, ‖f r - x‖ ≤ C * (p : ℝ)⁻¹ ^ r) : Tendsto f atTop (𝓝 x) :=
  tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm h.choose_spec (geom p _))

theorem norm_int {a : k} (h : IsIntegral ℤ a) (σ : k →+* ℂ) : ‖X.ι (σ a)‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral 
    (h.map_of_comp_eq (Int.castRingHom _) (X.ι.comp σ) (Subsingleton.elim _ _))

theorem pt_apply (y : k) (a) : pt X y a = a.2.1 y := rfl
theorem pt_mul (a y : k) : pt X a * pt X y = pt X (a * y) := funext fun s => (s.2.1.map_mul a y).symm

theorem der_near (σ) : ∃ C, ∀ (r : ℕ) G (a : k), Fn X.ι (stdLat X.Φ Unit) {0} G → IsIntegral ℤ a →
    (∀ y ∈ tor X r, G (pt X y) = G 0 * etr (a * y)) → ‖X.ι (der (dir X σ) G 0) - X.ι (G 0) * X.ι (σ.1 a) * X.Ω σ‖ ≤ C * (p : ℝ)⁻¹ ^ r := by
  obtain ⟨P⟩ := X.nonempty_params
  obtain ⟨C, hC⟩ := chr_near X (isPeriod X) σ
  refine ⟨‖X.ι (P.ω σ)‖ + C, fun r G a hG ha h => ?_⟩
  have l := (chr_loc X r).comp (loc X).one_mem (.mulLeft ℂ (pt X a)) (forall_pt X fun y hy => by simp [pt_mul, pt_mem, ha.mul hy]) (by simp)
  rw [← dist_eq_norm, add_mul]
  refine (dist_triangle ..).trans (add_le_add (close X P hG (l.smul (hG.norm_le rfl)) (fun y hy => ?_) σ) ?_)
  · simp [h y hy, pt_mul, chr_pt X (r := r) (y := a * y) (by rw [mul_left_comm]; exact ha.mul hy.2)]
  rw [der, fderiv_const_smul (l.an rfl).differentiableAt, ContinuousLinearMap.smul_apply, ← der, der_comp _ ((chr_loc X r).an (map_zero _)), map_zero,
    der_eq, Fintype.sum_eq_single σ fun τ e => by simp [e]]
  simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.single_eq_same, mul_one, pt_apply, smul_eq_mul, map_mul, dist_eq_norm, ← mul_assoc, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hG.norm_le rfl) (norm_nonneg _) (norm_int X ha _))).trans (hC r)

theorem trace_dot (a y : k) : 2 * (pt X a ⬝ᵥ pt X y).re = Algebra.trace ℚ k (a * y) := by
  simp [trace_eq X, dotProduct, Fintype.sum_prod_type, pt_apply]

theorem exists_two_mul_re_eq_trace (l : (Unit × X.Φ → ℂ) →ₗ[ℂ] ℂ) (h : ∀ y, IsIntegral ℤ y → ∃ r : ℚ, 2 * (l (pt X y)).re = r) :
    ∃ a : k, (∀ σ, l (dir X σ) = σ.1 a) ∧ ∀ y, 2 * (l (pt X y)).re = Algebra.trace ℚ k (a * y) := by
  choose r hr using fun i => h (integralBasis k i) (by rw [integralBasis_apply]; exact RingOfIntegers.isIntegral_coe _)
  obtain ⟨a, ha⟩ := ((Algebra.traceForm ℚ k).toDual (traceForm_nondegenerate ℚ k)).surjective ((integralBasis k).constr ℚ r)
  have e : ∀ y, 2 * (l (pt X y)).re = Algebra.trace ℚ k (a * y) := LinearMap.congr_fun ((integralBasis k).ext
    (f₁ := (AddMonoidHom.mk' (fun y => 2 * (l (pt X y)).re) (by simp [mul_add])).toRatLinearMap)
    (f₂ := Algebra.linearMap ℚ ℝ ∘ₗ Algebra.traceForm ℚ k a)
    fun i => (hr i).trans (congrArg Rat.cast ((LinearMap.congr_fun ha _).trans (Module.Basis.constr_basis ..)).symm))
  have z := LinearMap.congr_fun (LinearMap.ext_on (X.isLevel_std (n := Unit)).lat.span (f := Complex.reLm ∘ₗ l.restrictScalars ℝ)
    (g := Complex.reLm ∘ₗ (dotProductBilin ℂ ℂ (pt X a)).restrictScalars ℝ) (forall_pt X fun y _ =>
      mul_left_cancel₀ two_ne_zero ((e y).trans (trace_dot X a y).symm)))
  exact ⟨a, fun σ => Complex.ext (by simpa [pt_apply] using z (dir X σ)) (by simpa [pt_apply] using z (Complex.I • dir X σ)), e⟩

theorem pt_tors (y : k) : pt X y ∈ tors (stdLat X.Φ Unit) := X.isLevel_std.tors.ge ⟨_, rfl⟩

include X in
theorem exists_den (y : k) : ∃ N : ℕ, N ≠ 0 ∧ IsIntegral ℤ (N • y) := by simpa only [tors, ← map_nsmul, pt_mem, mem_setOf] using pt_tors X y

theorem Ω_hom (X' : CMTypeData k' p) (hι : X'.ι = X.ι) (f : (Unit × X'.Φ → ℂ) →ₗ[ℂ] Unit × X.Φ → ℂ) (hf : ∀ y, ∃ x, f (pt X' y) = pt X x) {σ τ}
    (ne : f (dir X' σ) ((), τ) ≠ 0) : X'.Ω σ = X.Ω τ := by
  have int : ∀ (f : (Unit × X'.Φ → ℂ) →ₗ[ℂ] Unit × X.Φ → ℂ) (a : k'), (∀ z ∈ stdLat X'.Φ Unit, f z ∈ stdLat X.Φ Unit) → IsIntegral ℤ a →
      (∀ y, ∃ x, f (pt X' y) = pt X x ∧ Algebra.trace ℚ k x = Algebra.trace ℚ k' (a * y)) →
      X.ι (σ.1 a) * X'.Ω σ = ∑ τ, X.ι (f (dir X' σ) ((), τ)) * X.Ω τ := fun f a hf ha h => by
    refine tendsto_nhds_unique (tendsto_of_near ((der_near X' σ).imp fun C hC r => ?_))
      (tendsto_finset_sum _ fun τ _ => (tendsto_of_near (chr_near X (isPeriod X) τ)).const_mul _)
    have one : (chr X r ∘ f) 0 = 1 := by simpa using chr_pt X (r := r) (y := 0) (by simp [isIntegral_zero])
    have := hC r _ a (Fn.comp (hι ▸ chr_loc X r) (loc X').one_mem f hf (A := {0}) (G := chr X r) (by simp)) ha fun y hy => by
      obtain ⟨x, e, t⟩ := h y
      have := hf (p ^ r • pt X' y) (mem_div X' fun _ => hy.2)
      rw [map_nsmul, e, ← map_nsmul, pt_mem, nsmul_eq_mul, Nat.cast_pow] at this
      rw [one, one_mul, Function.comp_apply, e, chr_pt X this]; simp [etr, t]
    rw [one, der_comp _ ((chr_loc X r).an (map_zero _)), map_zero, der_eq] at this
    simpa only [hι, map_sum, map_mul, map_one, one_mul] using this
  have rat : ∀ f : (Unit × X'.Φ → ℂ) →ₗ[ℂ] Unit × X.Φ → ℂ, (∀ y, ∃ x, f (pt X' y) = pt X x) →
      ∑ τ, X.ι (f (dir X' σ) ((), τ)) * (X'.Ω σ - X.Ω τ) = 0 := fun f hf => by
    choose x hx using hf
    have tr : ∀ y, 2 * (pt X 1 ⬝ᵥ f (pt X' y)).re = Algebra.trace ℚ k (x y) := fun y => by rw [hx, trace_dot, one_mul]
    obtain ⟨a, a1, a2⟩ := exists_two_mul_re_eq_trace X' (dotProductBilin ℂ ℂ (pt X 1) ∘ₗ f) fun y _ => ⟨_, tr y⟩
    obtain ⟨N, N0, hN⟩ := exists_den X' a
    obtain ⟨m, m0, hm⟩ := exists_nsmul_le ((X'.isLevel_std (n := Unit)).lat.fg.map (f.restrictScalars ℤ)) (L' := stdLat X.Φ Unit)
      (forall_mem_image.2 (forall_pt X' fun y _ => mem_of_eq_of_mem (hx y) (pt_tors X _)))
    have := int (N • m • f) (m • N • a) (fun z hz => nsmul_mem (hm _ ⟨z, hz, rfl⟩) N) (hN.nsmul m) fun y =>
      ⟨N • m • x y, by simp only [LinearMap.smul_apply, map_nsmul, hx], by
        simp only [smul_mul_assoc, map_nsmul, Rat.cast_inj.1 ((tr y).symm.trans (a2 y)), smul_comm m N]⟩
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_mul]
    rw [smul_comm m N a] at this
    simpa [← a1, dotProduct, Fintype.sum_prod_type, pt_apply, mul_assoc, ← Finset.mul_sum, N0, m0] using this
  have li := (linearIndependent_monoidHom k ℂ_[p]).comp (fun τ : X.Φ => (X.ι.comp τ.1).toMonoidHom)
    fun a b e => Subtype.ext (RingHom.ext fun x => X.ι.injective (DFunLike.congr_fun e x))
  simpa [ne, sub_eq_zero] using Fintype.linearIndependent_iff.1 li (fun τ => X.ι (f (dir X' σ) ((), τ)) * (X'.Ω σ - X.Ω τ)) (funext fun b => by
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun τ _ => ?_).trans (rat (.mulLeft ℂ (pt X b) ∘ₗ f) fun y => (hf y).elim fun x e => ⟨b * x, by simp [e, pt_mul]⟩)
    simp [pt_apply]; ring) τ

end ArtinSoluble.Z.K.WeilPairingLegendre
