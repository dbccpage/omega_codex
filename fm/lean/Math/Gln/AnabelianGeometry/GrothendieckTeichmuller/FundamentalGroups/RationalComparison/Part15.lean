import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalComparison.Part12
noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
theorem z_rk {J : Type} [Finite J] (a b : J → ℚ) (h : ∀ i j, a i = a j → b i = b j → i = j) :
    ∃ rk : J → ℕ, Function.Injective rk ∧ ∀ i j, rk j < rk i → a j < a i ∨ (a j = a i ∧ b j < b i) := by
  letI : LinearOrder J := LinearOrder.lift' (fun j => toLex (a j, b j)) fun i j e =>
    h i j (congrArg (fun t => (ofLex t).1) e) (congrArg (fun t => (ofLex t).2) e)
  have := Fintype.ofFinite J
  let o := (monoEquivOfFin J rfl).symm
  refine ⟨fun j => o j, Fin.val_injective.comp o.injective, fun i j hij => ?_⟩
  have : j < i := o.lt_iff_lt.1 hij
  exact Prod.Lex.toLex_lt_toLex.1 this
theorem z_irr {a b : ℚ} {m : ℤ} (h : (a : ℝ) + b * √2 = m) : b = 0 ∧ a = m := by
  have hb : b = 0 := by
    by_contra hb
    exact ((irrational_sqrt_two.ratCast_mul hb).ratCast_add a).ne_int m h
  subst hb
  exact ⟨rfl, by simp at h; exact_mod_cast h⟩
theorem z_int {a : ℚ} {m : ℤ} (h : a = m) (k : ℤ) (h1 : k < a) (h2 : a < k + 1) : False := by
  subst h
  have a1 : k < m := by exact_mod_cast h1
  have a2 : m < k + 1 := by exact_mod_cast h2
  omega
theorem admissible_of_sqrt_two_coordinates {J : Type} (A : J → V) (θ b : J → ℚ) (hA : ∀ j, A j 0 = ((2 / 3 + θ j / 3 : ℚ) : ℝ) + b j * √2)
    (h1 : ∀ j, -1 ≤ θ j ∧ (θ j < 1 ∨ (θ j = 1 ∧ b j < 0))) (h2 : ∀ j l, θ j = θ l → b j = b l → j = l) : IsAdmissibleTuple A := by
  refine ⟨fun j hl => ?_, fun j l hjl => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · obtain ⟨m, hm⟩ := hl 0
    obtain ⟨e1, e2⟩ := z_irr ((hA j).symm.trans hm)
    obtain ⟨c1, c2 | c2⟩ := h1 j
    · exact z_int e2 0 (by push_cast; linarith) (by push_cast; linarith)
    · linarith [c2.2]
  · obtain ⟨m, hm⟩ := hl 0
    rw [Pi.sub_apply, hA, hA] at hm
    obtain ⟨e1, e2⟩ := z_irr (a := (θ j - θ l) / 3) (b := b j - b l) (m := 2 * m) (by rw [← hm]; push_cast; ring)
    have u : ∀ j, θ j ≤ 1 := fun j => (h1 j).2.elim le_of_lt fun h => h.1.le
    rcases lt_trichotomy (θ j) (θ l) with c | c | c
    · exact z_int e2 (-1) (by push_cast; linarith [(h1 j).1, u l]) (by push_cast; linarith)
    · exact hjl (h2 j l c (by linarith))
    · exact z_int e2 0 (by push_cast; linarith) (by push_cast; linarith [(h1 l).1, u j])
  · obtain ⟨m, hm⟩ := hl 0
    rw [Pi.add_apply, hA, hA] at hm
    obtain ⟨e1, e2⟩ := z_irr (a := 2 / 3 + (θ j + θ l) / 6) (b := (b j + b l) / 2) (m := m) (by push_cast at hm ⊢; linarith)
    obtain ⟨c1, c2⟩ := h1 j
    obtain ⟨c3, c4⟩ := h1 l
    refine z_int e2 0 (by push_cast; linarith) ?_
    push_cast
    rcases c2 with c2 | ⟨c2, c2'⟩ <;> rcases c4 with c4 | ⟨c4, c4'⟩ <;> linarith
theorem halfPeriod_zero_eq_one (k : Fin 3) (hk : k ≠ 0) : ep k 0 = 1 := by fin_cases k <;> simp_all [ep]
theorem z_tr {I J : Type} (j : J ↪ I) {a b : M I} {p} (hp : p ∈ P a b) {A A' : Set (G (M I))} (hA : ∀ g ∈ A, p * g * p⁻¹ ∈ A')
    (h : ∀ y ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg j) y = 1 → (∀ g ∈ A, Commute y g) → y = 1) :
    ∀ y ∈ ProfiniteFundamentalGroup b, profinitePathMap (fg j) y = 1 → (∀ g ∈ A', Commute y g) → y = 1 := fun y hy h1 h2 => by
  have := h (p⁻¹ * y * p) (mem_Pi.2 (P.mul (P.mul (P.inv hp) (mem_Pi.1 hy)) hp)) (by simp [h1]) fun g hg => by
    have := (h2 _ (hA g hg)).eq
    show _ = _
    calc p⁻¹ * y * p * g = p⁻¹ * (y * (p * g * p⁻¹)) * p := by group
      _ = _ := by rw [this]; group
  calc y = p * (p⁻¹ * y * p) * p⁻¹ := by group
    _ = 1 := by rw [this]; group
theorem z_sh (e : El) {K : Type} [Finite K] {x y : X K} (h1 : x.1.1 = y.1.1) (h2 : ∀ i, Lat 2 (y.1.2 i - x.1.2 i)) :
    e.Wm K x = e.Wm K y := by
  choose t ht using h2
  refine (e.cov.fib K x y).2 ⟨1, 1, t, fun i j => by simp, by simpa using h1, fun i => funext fun k => ?_⟩
  have := ht i k
  simp only [Pi.sub_apply] at this
  simp [rm, Matrix.map_one]
  push_cast at this; linarith
theorem z_lat {n : ℕ} {α : ℚ} (ha : ∃ a : ℤ, α * n = a) {v : V} (h : Lat (2 * n) v) : Lat 2 ((α : ℝ) • v) := fun k => by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨m, hm⟩ := h k
  have ha' : (α : ℝ) * n = a := by exact_mod_cast ha
  exact ⟨a * m, by rw [Pi.smul_apply, hm]; push_cast; rw [← ha']; simp; ring⟩
theorem rc_l6 : L6 := by
  intro l e0 cv za p0 e K _ ρ h
  obtain ⟨n, hn⟩ := (p0 e K ρ h).2.1
  refine ⟨(p0 e K ρ h).1, fun φ x hφ => ⟨fun r hr h1 => ?_, ?_⟩⟩
  · obtain ⟨s, hs, rfl⟩ : r ∈ profinitePathMap (fb x ()) '' ProfiniteFundamentalGroup (fb0 x ()) := by rw [((e0 e Unit x x).2.1 x).2]; exact hr
    have := cv e Unit _ x () ((e.Wm K).comp (φ.comp (fb x ()))) n hn.1 (fun y y' hy => (z_sh e
      ((hφ _).1.trans ((y'.2.1.trans y.2.1.symm).trans (hφ _).1.symm)) fun i => by
        have := z_lat (hn.2 i) hy
        rw [(hφ _).2, (hφ _).2, add_sub_add_left_eq_sub, ← smul_sub]; exact this).symm) s hs h1
    rwa [profinitePathMap_comp, profinitePathMap_comp] at this
  · let x0 : X Unit := ⟨(I, x.1.2), x.2⟩
    have := (e.cov.cov Unit).2.2
    obtain ⟨p, hp⟩ : ∃ p, p ∈ P x0 x := ⟨_, cls_mem (PathConnectedSpace.somePath _ _)⟩
    obtain ⟨rk, r1, r2⟩ := z_rk (fun i => |ρ i|) ρ fun i j _ h => ρ.injective h
    have Z := za e Unit K x0 () (φ.comp (fb x0 ())) (fun _ => v0) (fun i => ρ i) rk rfl
      (fun y => ⟨(hφ _).1.trans y.2.1, (hφ _).2⟩) r1 fun i => by
        have h0 := (h.1 i).1
        have h0' : (ρ i : ℝ) ≠ 0 := by exact_mod_cast h0
        refine ⟨h0', fun k hk => ⟨(ρ i : ℝ)⁻¹ • (ep k - v0), by rw [smul_inv_smul₀ h0']; abel,
          admissible_of_sqrt_two_coordinates _ (fun j => ρ j / ρ i) 0 (fun j => by simp [v0, dg, Matrix.vecHead, halfPeriod_zero_eq_one k hk]; ring) (fun j => ?_)
            fun j l e _ => Subtype.ext (ρ.injective ((div_left_inj' h0).1 e))⟩⟩
        have a1 : |ρ j / ρ i| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.2 h0)]; exact (r2 i j j.2).elim le_of_lt fun h => h.1.le
        refine ⟨(abs_le.1 a1).1, .inl (lt_of_le_of_ne (abs_le.1 a1).2 fun e => ?_)⟩
        have := j.2
        rw [ρ.injective ((div_eq_one_iff_eq h0).1 e)] at this
        exact lt_irrefl _ this
    intro z hz h1 h2
    refine z_tr .inl (P.map (e.Wm K) (P.map φ hp)) (A := (fun r => e.w (profinitePathMap φ r)) '' ProfiniteFundamentalGroup x0) (A' := (fun r => e.w (profinitePathMap φ r)) '' ProfiniteFundamentalGroup x) ?_
      (fun y hy h1 h2 => Z y hy h1 fun r hr => h2 _ ⟨profinitePathMap (fb x0 ()) r, (k_g_mem (x := fb0 x0 ()) (fb x0 ()) hr :), by rw [profinitePathMap_comp]⟩) z hz h1 ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨p * s * p⁻¹, mem_Pi.2 (P.mul (P.mul hp (mem_Pi.1 hs)) (P.inv hp)), by simp [El.w]⟩
    · rintro _ ⟨s, hs, rfl⟩; exact h2 s hs
theorem uniformizationLemma13_holds : UniformizationLemma13 := by
  intro l p0 y0 za e K J _ _ a
  obtain ⟨φ, hφ⟩ := (p0 e _ _ a.two.adm.1).1
  let w : X Unit := ⟨(I, fun _ => dg √2), fun _ hl => by
    obtain ⟨m, hm⟩ := hl 0
    exact irrational_sqrt_two.ne_int _ hm, fun i j hij => (hij rfl).elim⟩
  let z : RationalTupleSpace a.ρ := ⟨(w, φ w), (hφ w).1, fun i => (hφ w).2 _⟩
  have hi : ∀ i j, a.α i = a.α j → a.β i = a.β j → i = j := fun i j h1 h2 =>
    a.η.injective (by rw [a.two.val, a.two.val, h1, h2])
  obtain ⟨rk, r1, r2⟩ := z_rk a.α a.β hi
  have Z := za e _ J (φ w) none (a.ψ z) (fun j => v0 - (a.α j : ℝ) • v0 + (a.β j : ℝ) • dg √2) (fun j => a.α j) rk (hφ w).1
    (fun y => ⟨((a.h z).2.2.1 y).1.trans (hφ w).1, fun j => by
      rw [((a.h z).2.2.1 y).2 j]; show _ + _ • dg √2 = _; module⟩) r1 fun i => by
      have h0 := (a.two.pos i).1
      have h0' : (a.α i : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      refine ⟨h0', fun k hk => ⟨(a.α i : ℝ)⁻¹ • (ep k - (v0 - (a.α i : ℝ) • v0 + (a.β i : ℝ) • dg √2)), by rw [smul_inv_smul₀ h0']; abel,
        admissible_of_sqrt_two_coordinates _ (fun j => a.α j / a.α i) (fun j => a.β j - a.α j / a.α i * a.β i)
          (fun j => by simp [v0, dg, Matrix.vecHead, halfPeriod_zero_eq_one k hk]; field_simp; ring) (fun j => ⟨?_, ?_⟩)
          fun j l e1 e2 => Subtype.ext (hi _ _ ((div_left_inj' h0.ne').1 e1) (by rw [e1] at e2; linarith))⟩⟩
      · linarith [div_pos (a.two.pos j).1 h0]
      · rcases r2 i j j.2 with c | c
        · exact .inl ((div_lt_one h0).2 c)
        · exact .inr ⟨by rw [c.1, div_self h0.ne'], by rw [c.1, div_self h0.ne']; linarith [c.2]⟩
  refine ⟨z, fun y hy h1 h2 => Z y ?_ h1 fun r hr => h2 _ ⟨r, hr, rfl⟩⟩
  rw [(a.h z).2.2.2] at hy; exact hy
theorem uniformizationLemma14_holds : UniformizationLemma14 := by
  intro l e0 cv y0 y1 y2 e K J _ _ ρ α β η h2
  obtain ⟨pc, a, rfl, rfl, rfl, rfl⟩ := y0 K J ρ α β η h2
  let k : ∀ z : RationalTupleSpace a.ρ, C(MovingPointFibre z.1.2 none, RationalTupleSpace a.ρ) := fun z => ⟨fun y => ⟨(z.1.1, y.1), y.2.1.trans z.2.1,
    fun i => (y.2.2 _ (Option.some_ne_none i)).trans (z.2.2 i)⟩, (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  have k1 : ∀ z, a.χ.comp (k z) = fb _ none := fun z => ContinuousMap.ext fun y => (a.h _).2.1
  have k2 : ∀ z, a.Ψ.comp (k z) = a.ψ z := fun z => ContinuousMap.ext fun y => by
    rw [ContinuousMap.comp_apply, (a.h _).2.2.2]
    exact Subtype.ext (Prod.ext ((((a.h _).2.2.1 _).1.trans y.2.1).trans ((a.h z).2.2.1 y).1.symm)
      (funext fun j => (((a.h _).2.2.1 _).2 j).trans (((a.h z).2.2.1 y).2 j).symm))
  have k3 : ∀ z r, e.pr (fb _ none) (a.ψ z) r = e.pr a.χ a.Ψ (profinitePathMap (k z) r) := fun z r => by
    simp only [El.pr, ← profinitePathMap_comp, k1, k2]
  have T : ∀ z z', ∀ p ∈ P z z', ∀ q ∈ e.FibreMapGraph _ (a.ψ z), e.pr a.χ a.Ψ p * q * (e.pr a.χ a.Ψ p)⁻¹ ∈ e.FibreMapGraph _ (a.ψ z') := by
    rintro z z' p hp _ ⟨r, hr, rfl⟩
    obtain ⟨r', hr', e1⟩ := y1 K a.ρ k (fun _ _ => rfl) z z' p hp r hr
    refine ⟨r', hr', (k3 z' r').trans ?_⟩
    rw [← e1, pr_map_mul, pr_map_mul, pr_map_inv, ← k3]; rfl
  refine ⟨a.χ, a.Ψ, a.ψ, pc, fun z => ⟨(a.h z).2.1, (a.h z).2.2.1, (a.h z).2.2.2, ?_, fun y hy h1 h3 => ?_⟩, T⟩
  · rintro b ⟨r, hr, e1⟩
    have := cv e _ _ z.1.2 none ((e.Wm J).comp (a.ψ z)) a.n a.den.1.1 (fun y y' hy => (z_sh e
      (((a.h z).2.2.1 _).1.trans ((a.h z).2.2.1 _).1.symm) fun j => by
        have := z_lat (a.den.2.1.2 j) hy
        rw [((a.h z).2.2.1 _).2, ((a.h z).2.2.1 _).2]
        convert this using 1; module).symm) r hr (congrArg Prod.fst e1)
    rw [profinitePathMap_comp] at this
    exact (congrArg Prod.snd e1).symm.trans this
  · obtain ⟨z0, Z⟩ := y2 e K J a
    obtain ⟨p, hp⟩ : ∃ p, p ∈ P z0 z := ⟨_, cls_mem (PathConnectedSpace.somePath _ _)⟩
    refine z_tr .inl (P.map (e.Wm J) (P.map a.Ψ hp)) (A := Prod.snd '' e.FibreMapGraph _ (a.ψ z0)) (A' := Prod.snd '' e.FibreMapGraph _ (a.ψ z)) ?_
      (fun y hy h1 h2 => Z y hy h1 fun q hq => h2 _ ⟨q, hq, rfl⟩) y hy h1 ?_
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨_, T _ _ p hp q hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩; exact h3 q hq
end PadicSections.GrothendieckTeichmullerTheory.R
