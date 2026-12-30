import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TameFreeQuotients
namespace ArtinSoluble.L.Fam.FamilyDivisibility
open IsLocalRing Filter Topology Chars
variable {p : ℕ} [Fact p.Prime] {G Λ C K : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedField K] [NormedAlgebra C K] [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K] {δ₀ : Chars G C}

variable (p) in
include p in
theorem eventually_ball {δ : ℕ → Chars G C} (h : ∀ g, Tendsto (fun i => (δ i g : C)) atTop (𝓝 (δ₀ g))) :
    ∃ r : ℝ, r < 1 ∧ δ₀ ∈ ball C .univ r ∧ ∀ᶠ i in atTop, δ i ∈ ball C .univ r := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  obtain ⟨ρ, h0, h1, h2⟩ := exists_ball (p := p) δ₀
  obtain ⟨r, h3, h4⟩ := exists_between h1
  refine ⟨r, h4, ball_mono h3.le h2, ?_⟩
  rw [← ball_of_dense (h0.trans h3).le h4 hs]
  exact s.eventually_all.2 fun g _ => ((h g).sub_const 1).norm.eventually_le_const ((h2 g trivial).trans_lt h3)

theorem tendsto_near {f : Chars G C → K} (hf : E.HolNear f) {δ : ℕ → Chars G C} (h : ∀ g, Tendsto (fun i => (δ i g : C)) atTop (𝓝 (δ₀ g))) :
    ∀ᶠ χ in E.near C, Tendsto (fun i => f (χ * δ i)) atTop (𝓝 (f (χ * δ₀))) :=
  let ⟨_, h1, h2, h3⟩ := eventually_ball p h; (hf.approx (affinoid_ball (p := p) h1)).mono fun _ k => k.tendsto h3 h2 h

variable {ι : Λ →+* K} (hι : IsPoint ι) (hi : Function.Injective ι) (z : Roots p C)
include hι hi

theorem const_of_mul {b : E.units.𝔸 Λ} {x : E.𝔸 Λ} (hb : b.IsOver) (hx : x.IsOver) (hp : x.Primitive) (δ : Chars G C) (w : K)
    (h : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, E.val ι (E.ofD Λ b * x) (E.θ z n * (δ * ξ)) = w * E.val ι x (E.θ z n * (δ * ξ))) :
    ∃ a : Λ, b = algebraMap _ _ a ∧ ι a = w := by
  have ov := Edge.isOver_map (.id Λ) E.isHom_incl hb
  have h1 : ∀ᶠ χ in E.near C, E.val ι (E.ofD Λ b * x) χ = w * E.val ι x χ := by
    let _ : NormedAlgebra ℚ_[p] K := .restrictScalars ℚ_[p] C K
    have iso := norm_algebraMap' (𝕜 := C) K
    have m : ∀ {x : E.𝔸 Λ}, x.IsOver → E.val ι x ∈ E.valAlg K ι := fun h => Algebra.subset_adjoin ⟨_, 1, h, by simp⟩
    have k := E.eventually_eq_zero hι (z.map (algebraMap C K)) (sub_mem (m (ov.mul hx)) (Subalgebra.smul_mem _ (m hx) w)) (Chars.map _ iso δ)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at k
    specialize k fun ξ c => by
      obtain ⟨ξ, c', rfl⟩ := exists_map_eq_of_finOrder _ iso c
      simpa only [← E.map_θ _ iso, ← map_mul, E.val_chars_map (A := K) _ iso fun _ => rfl] using h ξ c'
    simpa only [E.val_chars_map (A := K) _ iso fun _ => rfl] using (E.tendsto_map _ iso).eventually k
  have h2 : ∀ᶠ χ in E.near C, E.units.val ι b (χ.comp E.incl) = w := by
    filter_upwards [E.eventually_mul_ball (h1.and ((E.val_mul hι ov hx).and (E.units.val_map hι E.isHom_incl (.id Λ) hb))) one_pos,
      E.exists_val_ne_zero hι hx hp] with χ k ⟨ν, _, e, ne⟩
    obtain ⟨k1, k2, k3⟩ := k ν (mem_ball_of_eq_one le_rfl e)
    rw [mul_right_cancel₀ ne (k1.symm.trans k2), k3]
    exact congrArg _ (ext_val fun d => by simp [e d d.2])
  obtain ⟨a, rfl⟩ := E.units.eq_const hι z hi hb 1 w fun ξ _ => by
    obtain ⟨ξ, rfl, -⟩ := exists_extend_of_injective (p := p) (φ := E.incl) Subtype.val_injective ξ
    exact ((E.tendsto_θ_mul z (1 * ξ)).eventually h2).frequently
  obtain ⟨χ, h3, h4⟩ := (h2.and ((E.isHom_incl.tendsto C).eventually (E.units.val_algebraMap hι))).exists
  exact ⟨a, rfl, by rwa [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ E.D), h4, ev_algebraMap] at h3⟩

theorem lemma4 {x y : Bool → E.𝔸 Λ} (hx : ∀ t, (x t).IsOver) (hy : ∀ t, (y t).IsOver) (hp : ∀ t, (x t).Primitive)
    {δ : Bool → ℕ → Chars G C} (hδ : ∀ t g, Tendsto (fun i => (δ t i g : C)) atTop (𝓝 (δ₀ g))) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c d : Bool → ℕ → Chars G C → K} (hc : ∀ t j, SeesOnly E.D (c t j)) (hd : ∀ t j, SeesOnly E.D (d t j)) (u) {v : K} (v0 : v ≠ 0)
    (h : ∀ η, IsOfFinOrder η → ∀ᶠ j in atTop, let χ t i := E.θ z (N j) * (δ t i * η)
      (∀ t, ∀ᶠ i in atTop, c t j (χ t i) * E.val ι (x t) (χ t i) = d t j (χ t i) * E.val ι (y t) (χ t i)) ∧
        Tendsto (fun i => c true j (χ true i) * c false j (χ false i)) atTop (𝓝 u) ∧
        Tendsto (fun i => d true j (χ true i) * d false j (χ false i)) atTop (𝓝 v)) :
    ∃ (b : Bool → E.units.𝔸 Λ) (a : Λ), ι a = u / v ∧ b true * b false = algebraMap _ _ a ∧ ∀ t, y t = E.ofD Λ (b t) * x t := by
  dsimp only at h
  have lim : ∀ {x : E.𝔸 Λ}, x.IsOver → ∀ t η, ∀ᶠ j in atTop,
      Tendsto (fun i => E.val ι x (E.θ z (N j) * (δ t i * η))) atTop (𝓝 (E.val ι x (E.θ z (N j) * (δ₀ * η)))) := fun h t η => by
    filter_upwards [hN.eventually ((E.tendsto_θ_mul z η).eventually (tendsto_near (E.overFun_val hι h).1 (hδ t)))] with j k
    simpa only [mul_assoc, mul_comm η] using k
  choose b hb e using fun t => E.exists_quotient_of_cross hι z hi (hx t) (hy t) (hp t) δ₀ fun ν fν hν ξ fξ =>
    hN.frequently (Eventually.frequently (by
      filter_upwards [h ξ fξ, h _ (fξ.mul fν), lim (hx t) t ξ, lim (hy t) t ξ, lim (hx t) t (ξ * ν), lim (hy t) t (ξ * ν)] with j h1 h2 l1 l2 l3 l4
      simp only [mul_assoc]
      refine tendsto_nhds_unique_of_eventuallyEq (l4.mul l1) (l3.mul l2) ?_
      filter_upwards [h1.1 t, h2.1 t, h1.2.2.eventually_ne v0] with i e1 e2 ne
      replace ne : d t j (E.θ z (N j) * (δ t i * ξ)) ≠ 0 := by cases t; exacts [right_ne_zero_of_mul ne, left_ne_zero_of_mul ne]
      simp only [← mul_assoc, hc t j _ ν hν, hd t j _ ν hν] at e1 e2 ne ⊢
      refine mul_left_cancel₀ ne ?_
      rw [← mul_assoc, ← e2, mul_left_comm, ← e1, mul_left_comm, ← mul_assoc]))
  obtain ⟨a, h1, h2⟩ := const_of_mul hι hi z ((hb true).mul (hb false)) ((hx true).mul (hx false)) (E.primitive_mul.2 ⟨hp _, hp _⟩) δ₀ (u / v)
    fun ξ fξ => hN.frequently (Eventually.frequently (by
      filter_upwards [h ξ fξ, eventually_all.2 fun t => lim (hx t) t ξ, eventually_all.2 fun t => lim (hy t) t ξ,
        hN.eventually ((E.tendsto_θ_mul z (δ₀ * ξ)).eventually ((E.val_mul hι (hx true) (hx false)).and (E.val_mul hι (hy true) (hy false))))]
        with j h1 l1 l2 m
      rw [map_mul, mul_mul_mul_comm, ← e, ← e, m.1, m.2, div_mul_eq_mul_div, eq_div_iff v0, mul_comm]
      refine tendsto_nhds_unique_of_eventuallyEq (h1.2.2.mul ((l2 _).mul (l2 _))) (h1.2.1.mul ((l1 _).mul (l1 _))) ?_
      filter_upwards [h1.1 true, h1.1 false] with i e1 e2
      rw [mul_mul_mul_comm, ← e1, ← e2, mul_mul_mul_comm]))
  exact ⟨b, a, h2, h1, e⟩

end ArtinSoluble.L.Fam.FamilyDivisibility
