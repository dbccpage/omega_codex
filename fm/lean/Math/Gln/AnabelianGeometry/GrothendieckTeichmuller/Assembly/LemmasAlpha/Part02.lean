import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
variable {I J : Type}
theorem exists_tendsto_eval_div_pow_rootMultiplicity (Q : ℂ[X]) (hQ : Q ≠ 0) (c : ℂ) : ∃ l : ℂ, l ≠ 0 ∧
    Tendsto (fun w => Q.eval (c + w) / w ^ (Q.rootMultiplicity c : ℤ)) (𝓝[≠] 0) (𝓝 l) := by
  obtain ⟨q, e, hq⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ c
  refine ⟨q.eval c, fun h => hq (dvd_iff_isRoot.2 h), ?_⟩
  have : Tendsto (fun w => q.eval (c + w)) (𝓝[≠] 0) (𝓝 (q.eval c)) := by
    have := (q.continuous.comp (continuous_const_add c)).tendsto 0
    simpa [Function.comp_def] using this.mono_left nhdsWithin_le_nhds
  refine this.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) => ?_)
  generalize Q.rootMultiplicity c = m at *
  subst e; simp; field_simp
theorem asymptotic_rootMultiplicity (G : I → ℂ[X]) (hG : Function.Injective G) (c : ℂ) :
    ModuliFrameLemmas.IsAsymptoticToMonomials (fun w i => (G i).eval (c + w)) fun i j => (G i - G j).rootMultiplicity c := fun i j h => by
  simpa using exists_tendsto_eval_div_pow_rootMultiplicity (G i - G j) (sub_ne_zero.2 (hG.ne h)) c
theorem tendsto_eval_inv_div_zpow_leadingCoeff (Q : ℂ[X]) : Tendsto (fun w => Q.eval w⁻¹ / w ^ (-Q.natDegree : ℤ)) (𝓝[≠] 0)
    (𝓝 Q.leadingCoeff) := by
  have : Tendsto (fun w => Q.reverse.eval w) (𝓝[≠] 0) (𝓝 Q.leadingCoeff) := by
    have := (Q.reverse.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [← coeff_zero_eq_eval_zero, coeff_zero_reverse] at this
  refine this.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) => ?_)
  have : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ Q
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at this
  simp only [← this, zpow_neg, zpow_natCast, inv_pow]; field_simp
theorem asymptotic_neg_natDegree (G : I → ℂ[X]) (hG : Function.Injective G) :
    ModuliFrameLemmas.IsAsymptoticToMonomials (fun w i => (G i).eval w⁻¹) fun i j => -(G i - G j).natDegree := fun i j h =>
  ⟨_, leadingCoeff_ne_zero.2 (sub_ne_zero.2 (hG.ne h)), by simpa using tendsto_eval_inv_div_zpow_leadingCoeff (G i - G j)⟩
theorem rootMultiplicity_le_natDegree_complex (Q : ℂ[X]) (hQ : Q ≠ 0) (c : ℂ) : Q.rootMultiplicity c ≤ Q.natDegree := by
  simpa using natDegree_le_of_dvd (pow_rootMultiplicity_dvd Q c) hQ
theorem low (Q : ℂ[X]) (hQ : Q ≠ 0) (c : ℂ) (d : ℕ) (h : Q.natDegree ≤ d) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ w in 𝓝[≠] (0 : ℂ), θ * ‖w‖ ^ d < ‖Q.eval (c + w)‖ := by
  obtain ⟨l, hl, t⟩ := exists_tendsto_eval_div_pow_rootMultiplicity Q hQ c
  filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hl)] with θ hθ
  filter_upwards [t.norm.eventually (Ioi_mem_nhds hθ.2), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 one_pos)] with w h1 (h2 : w ≠ 0) h3
  have p := norm_pos_iff.2 h2
  rw [norm_div, zpow_natCast, norm_pow, lt_div_iff₀ (pow_pos p _)] at h1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hθ.1.le) h1
  exact pow_le_pow_of_le_one p.le (by simpa using h3) ((rootMultiplicity_le_natDegree_complex Q hQ c).trans h)
theorem dv {Q : ℂ[X]} {c : ℂ} {d : ℕ} (h : (X - C c) ^ d ∣ Q) (hd : Q.natDegree ≤ d) :
    ∃ κ, Q = C κ * (X - C c) ^ d := by
  obtain ⟨q, rfl⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hq] at hd
  simp at hd
  exact ⟨q.coeff 0, by rw [← eq_C_of_natDegree_eq_zero hd, mul_comm]⟩
theorem gaps (S : Set ℂ) (hS : S.Finite) : ∃ R : ℝ, (∀ κ ∈ S, ‖κ‖ + 2 < R) ∧
    ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < 1 ∧ ∀ κ ∈ S, ∀ κ' ∈ S, κ ≠ κ' → 3 * θ < ‖κ - κ'‖ := by
  obtain ⟨R, hR⟩ := (hS.image norm).bddAbove
  refine ⟨R + 3, fun κ h => by linarith [hR ⟨κ, h, rfl⟩], ?_⟩
  have : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ κ ∈ S, ∀ κ' ∈ S, κ ≠ κ' → 3 * θ < ‖κ - κ'‖ := by
    refine (hS.eventually_all).2 fun κ _ => (hS.eventually_all).2 fun κ' _ => ?_
    by_cases h : κ = κ'
    · simp [h]
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (norm_pos_iff.2 (sub_ne_zero.2 h)) three_pos)] with θ hθ _
      linarith [hθ.2]
  filter_upwards [this, Ioo_mem_nhdsGT one_pos] with θ h h' using ⟨h'.1, h'.2, h⟩
theorem ev_rad {p : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), p w) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ w, w ≠ 0 → ‖w‖ ≤ 2 * ρ → p w := by
  obtain ⟨δ, hδ, H⟩ := Metric.mem_nhdsWithin_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ρ hρ w h1 h2
  exact H ⟨by simp; linarith [hρ.2], h1⟩
theorem flat {L : List (Set I)} {v : I → I → ℤ} (hL : ∀ A : Set I, A.Nontrivial → A ≠ Set.univ →
    (A ∈ L ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k ∉ A, v i k < v i j)) (A : Set I) (n : ℤ)
    (h1 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → v i j = n) (h2 : ∀ i ∈ A, ∀ k ∉ A, v i k < n) (nt : A.Nontrivial)
    (k : J ↪ I) (hk : Set.range k = A) : IsChildRepresentative L A k ∧ ∀ i j, Sib L A i j → i = j := by
  have s : ∀ i j, Sib L A i j → i = j := by
    rintro i j (h | ⟨B, hB, hs, hi, hj⟩)
    · exact h
    by_contra ne
    obtain ⟨x, hx, hx'⟩ := Set.exists_of_ssubset hs
    have := (hL B ⟨i, hi, j, hj, ne⟩ (by rintro rfl; exact hx' trivial)).1 hB i hi j hj ne x hx'
    rw [h1 i (hs.1 hi) j (hs.1 hj) ne, h1 i (hs.1 hi) x hx (by rintro rfl; exact hx' hi)] at this
    exact lt_irrefl _ this
  refine ⟨⟨?_, fun j => hk ▸ ⟨j, rfl⟩, fun i hi => ?_⟩, s⟩
  · by_cases u : A = Set.univ
    · exact Or.inr u
    · exact Or.inl ((hL A nt u).2 fun i hi j hj ne x hx => h1 i hi j hj ne ▸ h2 i hi x hx)
  · obtain ⟨j, rfl⟩ := hk.ge hi
    exact ⟨j, Or.inl rfl, fun j' h => (k.injective (s _ _ h)).symm⟩
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
theorem continuous_fv_tuple (g : I → SurfaceForm₂ K) : Continuous fun (z : FormSurface ι D.SurfaceFormSet) i => fv ι (g i) z.1 := by
  refine continuous_pi fun i => ?_
  have := (g i).2.2.continuous_eval₂ ι
  unfold fv; fun_prop
theorem sd0 : ∃ F : C(FormSurface ι D.SurfaceFormSet, PlaneConfiguration (Option D.S)), a.f0 = mk.comp F ∧
    ∀ z, (F z).1 none = z.1.1 ∧ ∀ x, (F z).1 (some x) = ι x.1 := by
  obtain ⟨F, h, e⟩ := lift a.rep.1 (continuous_fv_tuple _)
  exact ⟨F, e, fun z => by simp [h, fv, ClosedPlaneData.g0]⟩
theorem sd1 : ∃ F : C(FormSurface ι D.SurfaceFormSet, PlaneConfiguration (Option D.Gr)), a.f1 = mk.comp F ∧
    ∀ z, (F z).1 none = z.1.2 ∧ ∀ x, (F z).1 (some x) = x.1.eval₂ ι z.1.1 := by
  obtain ⟨F, h, e⟩ := lift a.rep.2.1 (continuous_fv_tuple _)
  exact ⟨F, e, fun z => by simp [h, fv, ClosedPlaneData.g1]⟩
theorem sd2 : ∃ F : C(FormSurface ι D.SurfaceFormSet, PlaneConfiguration (Option D.Pl)), a.f2 = mk.comp F ∧ ∀ z,
    (F z).1 none = z.1.1 * z.1.2 ∧ ∀ x, (F z).1 (some x) = ι x.1.1 * z.1.2 + x.1.2.eval₂ ι z.1.1 := by
  obtain ⟨F, h, e⟩ := lift a.rep.2.2 (continuous_fv_tuple _)
  exact ⟨F, e, fun z => by simp [h, fv, ClosedPlaneData.g2]⟩
theorem Φ0 (p) : (a.Φ p).1 = profinitePathMap a.f0 p := rfl
theorem Φ1 (p) : (a.Φ p).2.1 = profinitePathMap a.f1 p := rfl
theorem Φ2 (p) : (a.Φ p).2.2 = profinitePathMap a.f2 p := rfl
theorem Phi_conj_mem_H {z π p} (hπ : π ∈ P a.b z) (hp : p ∈ ProfiniteFundamentalGroup z) : a.Φ (π⁻¹ * p * π) ∈ a.H :=
  ⟨_, pi_mv' hp hπ, rfl⟩
end
theorem commute_inv_conj {H : Type} [Group H] {x y : H} (h : Commute x y) (π : H) :
    Commute (π⁻¹ * x * π) (π⁻¹ * y * π) := by simpa using h.conj π⁻¹
theorem cm_cj' {H : Type} [Group H] {x y π : H} (h : Commute x (π⁻¹ * y * π)) :
    Commute (π * x * π⁻¹) y := by simpa [mul_assoc] using h.conj π
theorem profiniteInt_hom_conj (l : BaseFacts) {H : Type} [Group H] [TopologicalSpace H] (w : H →ₜ* ProfiniteInt₃) (π x : H) :
    w (π⁻¹ * x * π) = w x := by
  rw [map_mul, map_mul, l.p1.zh.1, ← mul_assoc, ← map_mul]; simp
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
