import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.ConjugatePowerClosure

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Classical Topology
open scoped Matrix

section
variable {k G m : Type} [Field k] [Fintype m] {ρ ρ' : G → Matrix m m k} {F F' : MvPolynomial (m ⊕ m) k} {q : G}
theorem mem_fx_of_eqv (h : Eqv ρ F ρ' F') (hq : q ∈ ProjectiveFixedPointElements ρ F) : q ∈ ProjectiveFixedPointElements ρ' F' := by
  obtain ⟨A, ⟨A, rfl⟩, h1, h2⟩ := h
  obtain ⟨y, ⟨y0, hy⟩, c, hc⟩ := hq
  refine ⟨y ᵥ* (A⁻¹).1, ⟨fun h => y0 ?_, fun a b ha hb => ?_⟩, c, ?_⟩
  · have := congrArg (· ᵥ* A.1) h
    simpa only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one, Matrix.zero_vecMul] using this
  · have := h2 ((A⁻¹).1 *ᵥ a) ((A⁻¹).1 *ᵥ b)
    simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
    rw [this]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm] at ha hb
    exact hy _ _ ha hb
  · have : (A⁻¹).1 * ρ' q = ρ q * (A⁻¹).1 := by
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, Units.mul_inv_cancel_right]
    rw [Matrix.vecMul_vecMul, this, ← Matrix.vecMul_vecMul, hc, Matrix.smul_vecMul]
theorem mem_fx_map_ringEquiv (τ : k ≃+* k) (hq : q ∈ ProjectiveFixedPointElements ρ F) : q ∈ ProjectiveFixedPointElements (fun q => (ρ q).map τ) (map (τ : k →+* k) F) := by
  obtain ⟨y, ⟨y0, hy⟩, c, hc⟩ := hq
  refine ⟨τ ∘ y, ⟨fun h => y0 (funext fun i => by simpa using congrFun h i), fun a b ha hb => ?_⟩, τ c, ?_⟩
  · have hd : ∀ a : m → k, a ⬝ᵥ (τ ∘ y) = 0 → (τ.symm ∘ a) ⬝ᵥ y = 0 := fun a ha => by
      apply τ.injective
      simpa [dotProduct] using ha
    have := congrArg (τ : k →+* k) (hy _ _ (hd a ha) (hd b hb))
    rw [map_zero, MvPolynomial.map_eval] at this
    convert this using 3
    ext (i | i) <;> simp
  · ext i
    have := congrArg τ (congrFun hc i)
    simpa [Matrix.vecMul, dotProduct] using this
end

theorem allNodalCase_of_nodes : FormsAtGenericPoint → allTowerNodes → allNodalCase := by
  intro hG hN p _ k _ _ _ Q _ _ _ _ _ _ g a b F0 E _ _ _ _ _ _ _ _ j π κ s1 s2 s3 s4 s5 s6 s7 s8 s9 _ ι t _ σ G _ _ r κ' h R B ρ F
    hι ht hσ hr hκ hJ hc
  obtain ⟨⟨n, i0, l0, d⟩, V, hV, hinj⟩ := exists_seq_injective_of_not_countable (I := Σ n : ℕ, Fin n × ℕ × ℕ) _ _
    (fun c W => ∃ x : Fin c.1 → Q, r c.2.2.1 (x c.2.1) ≠ 1 ∧ ∀ l ≥ c.2.2.2, (∀ i, r l (x i) ∈ ProjectiveFixedPointElements (ρ W l) (F W l)) ∧
      ∀ q, r (l + 1) q ∈ ProjectiveFixedPointElements (ρ W (l + 1)) (F W (l + 1)) → ∃ i, isPowerOfConjModKer (r l) (x i) q) hc (by
      rintro W ⟨⟨n, x, ⟨i, hi⟩, hx⟩, -⟩
      obtain ⟨l, hl⟩ := exists_apply_ne_one_of_cf hr hi
      obtain ⟨d, hd⟩ := eventually_atTop.1 hx
      exact ⟨⟨n, i, l, d⟩, x, hl, hd⟩)
  obtain ⟨K, _, _, _, μ, U, ξ, ρ', F', -, -, -, hF, hτ⟩ := hG p k F0 E π ι t σ G κ' h R B ρ F hι ht hσ hJ V
    (fun i l => Set.mem_iInter.1 (hV i).1.2 l) hinj
  choose x hx0 hx using fun i => (hV i).2
  dsimp only at x hx0 hx
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map x) (by simp)
  have hz : Tendsto x U (𝓝 z) := hz
  have hl : ∀ l, ∀ᶠ w in U, ∀ i, r l (x w i) = r l (z i) := fun l => eventually_all.2 fun i =>
    (((continuous_apply i).tendsto z).comp hz).eventually (eventually_nhds_map_eq_of_isOpen_ker (hr.1 l).2 (z i))
  refine hN p k Q a b F0 E j π κ s1 s2 s3 s4 s5 s6 s7 s8 s9 G r n z (fun l => ProjectiveFixedPointElements (ρ' l) (F' l)) hr
    (fun l e q hq => by rw [hκ, hq, map_one]) ⟨i0, fun h0 => ?_⟩ ?_ fun l => ?_
  · obtain ⟨w, hw⟩ := (hl l0).exists
    exact hx0 w (by rw [hw, h0, map_one])
  · filter_upwards [eventually_ge_atTop d] with l hd
    refine ⟨fun i => ((hF l).2.2.1 _).2 ?_, fun e q hq => ?_⟩
    · filter_upwards [hl l] with w hw
      exact hw i ▸ (hx w l hd).1 i
    · obtain ⟨τ, -, hE⟩ := hτ e
      rw [hκ]
      have := mem_fx_of_eqv (hE l) (mem_fx_map_ringEquiv τ hq)
      exact this
  · obtain ⟨d', hd'⟩ := eventually_atTop.1 ((eventually_ker_le_ker_of_cf hr l).and (eventually_ge_atTop d))
    refine eventually_atTop.2 ⟨d' + 1, fun l' hl' q hq => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, l' = m + 1 := ⟨l' - 1, by omega⟩
    obtain ⟨h1, h2⟩ := hd' m (by omega)
    obtain ⟨w, hw, hw'⟩ := ((((hF (m + 1)).2.2.1 _).1 hq).and (hl l)).exists
    obtain ⟨i, hi⟩ := (hx w m h2).2 q hw
    obtain ⟨u, hu⟩ := isPowerOfConjModKer_mono h1 hi
    exact ⟨i, u, by simpa only [map_mul, hw' i] using hu⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
