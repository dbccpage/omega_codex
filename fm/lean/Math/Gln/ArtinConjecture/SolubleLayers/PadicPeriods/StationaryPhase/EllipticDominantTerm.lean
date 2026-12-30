import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BallAction

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ]
open LevelWeights

theorem fractionalPow_frobeniusIterate (x : T) (l : ℤ) (α : IntAwayPrime p) : pw (frobeniusZPow p l x) α = pw x (ppow p l * α) := by
  rw [← frobeniusIterate_fractionalPow]; simp [pw, add_comm]

theorem ppow_cancel (l : ℤ) (α : IntAwayPrime p) : ppow p l * (ppow p (-l) * α) = α :=
  Subtype.ext (by simp [zpow_ne_zero l (pQ (p := p))])

theorem lev_mul (a b : IntAwayPrime p) : lev (a * b) ≤ lev a + lev b := by
  obtain ⟨⟨m, h⟩, n, k⟩ := And.intro (lev_le.1 (le_refl (lev a))) (lev_le.1 (le_refl (lev b)))
  exact lev_le.2 ⟨m * n, by push_cast; rw [← h, ← k]; ring⟩

theorem Moves.row [CompleteSpace R] {dd : d → WittVector p κ} {h : ℕ} (M : L.Moves dd h) {ρ : d → T}
    (A : ∀ l, L.Adm ρ (M.g l) (M.b l)) (l : κˣ → Letter d κ) (σ : κ →+* T) {u : T} (hu : u ≠ 0) (c : T) (η : d → IntAwayPrime p)
    (α α' β : Idx p d) (hα : α'.1 = α + η) (hc : α = β → c = 1) {r : ℝ}
    (H : ∀ x ∈ L.torus ρ, ‖four τ σ (fun a => M.m (l a) x * mon (fun j => L.c (L.aff (M.g (l a)) (M.b (l a)) x j) / L.c (x j)) (-β.1)) -
      τ.tm (c * (u * L.mono x (-η)))‖ ≤ ‖τ.tm (u * L.mono x (-η))‖ * r) :
    ‖∑ a : κˣ, τ.tm (u⁻¹ * (σ a)⁻¹) * (L.ker τ.tm ρ (L.aff (M.g (l a)) (M.b (l a))) (M.m (l a)) α' β - if α' = β then 1 else 0) -
      if α = β then 1 else 0‖ * ‖τ.tm (mon ρ β.1)‖ ≤ r * ‖τ.tm (mon ρ α.1)‖ := by
  have hρ := (A (l 1)).rad
  have a0 (r γ) : L.IsLaurentAnalyticOn τ .univ (L.torus ρ) _ := .term r γ (by simp)
  have a1 (a) := isLaurentAnalyticOn_kernel (τ := τ) (A (l a)) (M.isMul (l a)) (-β.1)
  have a2 (a) := (a1 a).sub hρ.dom (a0 1 (-β.1))
  have a3 := IsLaurentAnalyticOn.sum .univ fun (a : κˣ) _ => (IsLaurentAnalyticOn.const (τ.tm (u⁻¹ * (σ a)⁻¹))).mul hρ.dom (a2 a)
  have := norm_principalPart_le₃ (M := ‖τ.tm (mon ρ (-β.1 + -η))‖ * r) hρ (a3.sub hρ.dom (a0 (τ.tm c) (-β.1 + -η))) (fun x hx => by
    have x0 := hρ.dom.ne hx
    have e : L.mono x (-β.1 + -η) = u⁻¹ * L.mono x (-β.1) * (u * L.mono x (-η)) := by
      simp only [mono, mon_add x0]; field_simp
    rw [← norm_mono hx, e, map_mul _ _ (u * _), τ.norm_mul, mul_assoc ‖_‖]
    refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le le_rfl (H x hx))
    rw [mul_sub, four, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [show L.mono (L.aff (M.g (l a)) (M.b (l a)) x) (-β.1) =
        L.mono x (-β.1) * mon (fun j => L.c (L.aff (M.g (l a)) (M.b (l a)) x j) / L.c (x j)) (-β.1) by
          simp only [mono, ← mul_mon, mul_div_cancel₀ _ (x0 _)]]
      simp only [map_mul]; ring
    · simp only [map_mul]; ring) α'
  rw [principalPart_sub₂ hρ a3 (a0 _ _), principalPart_sum₂ hρ _ _ fun a _ => a2 a, principalPart_monomial hρ] at this
  have e : (if α'.1 = -(-β.1 + -η) then τ.tm c else 0) = if α = β then 1 else 0 := by
    simp +contextual only [neg_add, neg_neg, hα, add_left_inj, Subtype.val_inj, hc, map_one]
  simp only [e, principalPart_sub₂ hρ (a1 _) (a0 _ _), principalPart_monomial hρ, neg_neg, Subtype.val_inj] at this
  refine (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans_eq ?_
  rw [show α.1 = α'.1 + (-β.1 + -η + β.1) by rw [hα]; abel, mon_add hρ.1 α'.1, mon_add hρ.1 _ β.1]
  simp only [map_mul, τ.norm_mul]; ring

variable (p f d) in
structure _root_.ArtinSoluble.P.Phase.Weight where
  W : Idx p d → ℝ
  α₀ : Idx p d
  θ : ℝ
  ε : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1
  ε_pos : 0 < ε
  pos : ∀ β, 0 < W β
  le : ∀ β, W β ≤ 1
  small : ∀ δ > 0, ∀ i, ∃ n, ∀ β, δ ≤ W β → lev (β.1 i) ≤ n
  large : ∃ c > 0, ∀ k (β : Idx p d), (∀ i, lev (β.1 i) ≤ f * k) → c * ε ^ k ≤ W β

def _root_.ArtinSoluble.P.Phase.Weight.Elliptic (w : Weight p f d) (N : Idx p d → ℝ) (A : Letter d κ → Idx p d → Idx p d → R) : Prop :=
  ∀ α ≠ w.α₀, ∃ (l : κˣ → Letter d κ) (α' : Idx p d) (c : κˣ → R),
    (∀ a, ‖c a‖ * N α' * w.ε ^ ((l a).2.1 + 1) ≤ w.θ * w.W α * N α) ∧
    ∀ β, ‖∑ a, c a * (A (l a) α' β - if α' = β then 1 else 0) - if α = β then 1 else 0‖ * N β * w.W β ≤ w.θ * w.W α * N α

set_option maxHeartbeats 800000 in
theorem elliptic (L : LT p T f κ) (h7 : 7 ≤ p) {dd : d → WittVector p κ} (hd : ∀ i, dd i ≠ 0) :
    ∀ᶠ h in atTop, ∃ w : Weight p f d, ∀ (M : L.Moves dd h) (ρ : T), ‖ρ‖ = (‖L.ξ‖ ^ (0.4 : ℝ)) ^ p ^ (f * h) →
      ∀ (R : Type) [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] (τ : Teich p T R),
        τ.e = 1 → τ.ε ≤ w.ε → w.Elliptic (fun β => ‖τ.tm (mon (fun _ => ρ) β.1)‖)
          fun l => L.ker τ.tm (fun _ => ρ) (L.aff (M.g l) (M.b l)) (M.m l) := by
  have hf := L.two_le
  have hf' : (2 : ℝ) ≤ f := mod_cast hf
  have p0 := pR0 (p := p)
  choose n un hn using fun i => WittVector.exists_eq_pow_p_mul' (dd i) (hd i)
  obtain ⟨E, hE⟩ := Finite.exists_le n
  choose e he using fun i => Nat.le.dest (hE i)
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => LevelWeights.compare p (e i) hf (e j)).exists
  filter_upwards [eventually_gt_atTop N, eventually_gt_atTop 1] with h hh h1
  choose s hs using fun i => (⟨_, sub_add_cancel _ _⟩ : ∃ s : ℤ, s + (f * h : ℕ) = (2 * h + n i : ℕ))
  let δ (i) := frobeniusZPow p (s i) (L.c L.ξ ^ p ^ (f * h))
  obtain ⟨ϖ, ϖ0, ϖ1, hϖ⟩ : ∃ ϖ : ℝ, 0 < ϖ ∧ ϖ < 1 ∧ ∀ i (a : ℝ), ‖δ i‖ ^ a = ϖ ^ (a / p ^ e i) := by
    refine ⟨‖L.ξ‖ ^ ((p : ℝ) ^ (2 * h + E)), Real.rpow_pos_of_pos L.ξ_pos _,
      Real.rpow_lt_one (norm_nonneg _) (L.norm_lt _) (by positivity), fun i a => ?_⟩
    simp only [δ]
    rw [← frobeniusIterate_natCast, frobenius_frobenius, hs, norm_frobeniusIterate, norm_c, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _), zpow_natCast, ← he i]
    congr 1; field_simp; ring
  have le {a b : ℝ} (h : b ≤ a) : ϖ ^ a ≤ ϖ ^ b := Real.rpow_le_rpow_of_exponent_ge ϖ0 ϖ1.le h
  let sc (β : Idx p d) (i) := ppow p (-s i) * β.1 i
  let v (β i) := wt p f (e i) (lev (sc β i)) / p ^ e i
  let ω (β) := ⨆ i, v β i
  have v0 (β i) : 0 ≤ v β i := div_nonneg (wt_mono (Nat.zero_le _)) (by positivity)
  have v1 (β i) : v β i ≤ ω β := le_ciSup (Finite.bddAbove_range _) i
  have v2 (β i) : v β i ≤ 2 * lev (sc β i) := (div_le_iff₀ (by positivity)).2 (wt_bounds p _ _ hf).2
  let g : ℝ := 0.01 * (1 / p ^ f) / p ^ E
  have g0 : 0 < g := by positivity
  have g2 {m} (hm : m ≤ E) : g ≤ 0.01 * (1 / p ^ f) / p ^ m := by simp only [g]; gcongr; exact pR.le
  have g1 : g ≤ 1 := by
    have : 1 / (p : ℝ) ^ f ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ pR.le) (by positivity)
    have := g2 (Nat.zero_le _)
    rw [pow_zero] at this; linarith
  refine ⟨⟨fun β => ϖ ^ ω β, ⟨fun i => ppow p (s i), fun _ => ppow_pos _⟩, ϖ ^ g, ϖ ^ (10 * f : ℝ), by positivity,
    Real.rpow_lt_one ϖ0.le ϖ1 g0, by positivity, fun _ => by positivity,
    fun β => Real.rpow_le_one ϖ0.le ϖ1.le (Real.iSup_nonneg (v0 β)), fun c hc i => ?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc ϖ1
    refine ⟨lev (ppow p (s i)) + m * p ^ e i * p ^ f, fun β hβ => ?_⟩
    rw [← ppow_cancel (s i) (β.1 i)]
    refine (lev_mul _ _).trans (Nat.add_le_add_left ?_ _)
    have := hm.le.trans hβ
    rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff_of_base_lt_one ϖ0 ϖ1] at this
    have := (wt_bounds p _ _ hf).1.trans ((div_le_iff₀ (by positivity)).1 ((v1 β i).trans this))
    rw [mul_one_div, div_le_iff₀ (by positivity)] at this
    exact_mod_cast this
  · obtain ⟨m, hm⟩ := Finite.exists_le fun i => lev (ppow p (-s i))
    refine ⟨ϖ ^ (2 * m : ℝ), by positivity, fun k β hk => ?_⟩
    rw [← Real.rpow_mul_natCast ϖ0.le, ← Real.rpow_add ϖ0]
    refine le (Real.iSup_le (fun i => ?_) (by positivity))
    have : (lev (sc β i) : ℝ) ≤ m + f * k := mod_cast (lev_mul _ _).trans (add_le_add (hm i) (hk i))
    linarith [v2 β i, show (0 : ℝ) ≤ f * k by positivity]
  intro M ρ hρ R _ _ _ _ τ τe τε α hα
  dsimp only at τε hα ⊢
  have nt (x) : ‖τ.tm x‖ = ‖x‖ := by rw [τ.normTeichmuller₂, τe, Real.rpow_one]
  have S (i) : Scale f τ (e i) ‖δ i‖ := by
    have := hϖ i 1
    rw [Real.rpow_one] at this
    exact ⟨h7, hf, by rw [this]; positivity, this ▸ Real.rpow_lt_one ϖ0.le ϖ1 (by positivity), τe,
      by rwa [hϖ, mul_div_cancel_right₀ _ (by positivity)]⟩
  obtain ⟨i, i1, i2⟩ : ∃ i, sc α i ≠ 1 ∧ ω α ≤ v α i := by
    obtain ⟨i, hi⟩ : ∃ i, sc α i ≠ 1 := by
      contrapose! hα
      exact Subtype.ext (funext fun i => (ppow_cancel (s i) _).symm.trans ((congrArg _ (hα i)).trans (mul_one _)))
    have : Nonempty d := ⟨i⟩
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := v α)
    by_cases c : sc α j = 1
    · have : lev (1 : IntAwayPrime p) = 0 := Nat.le_zero.1 (lev_le.2 ⟨1, by simp⟩)
      exact ⟨i, hi, hj.ge.trans (le_trans (by simp [v, c, this]) (v0 α i))⟩
    · exact ⟨j, c, hj.ge⟩
  obtain ⟨c₁, c1, c2, kn⟩ := M.known hρ h7 h1 i (hn i) (hs i)
  obtain ⟨η, σ, u, c, η0, cα, H⟩ := (S i).relation L.card ((frobeniusZPow p (s i)).toRingHom.comp L.emb) rfl c1 c2
    (α := sc α i) (mul_pos (ppow_pos _) (α.2 i)) i1
  have k1 := (K_spec (e i) (lev (sc α i) - 1) hf).2.2
  have k2 (j) := hN i j (lev (sc α i) - 1)
  generalize K f (e i) (lev (sc α i) - 1) = k at H k1 k2
  let η' : d → IntAwayPrime p := Pi.single i (ppow p (s i) * η)
  have A := M.adm hρ (by omega)
  have rad := (A (i, 0, 1)).rad
  have ηx (x : d → L.X) : pw (frobeniusZPow p (s i) (L.c (x i))) (-η) = L.mono x (-η') := by
    rw [mono, mon_neg, mon_single, fracPow_neg, fractionalPow_frobeniusIterate]
  replace H (x : d → L.X) (hx : x ∈ L.torus fun _ => ρ) := H (frobeniusZPow p (s i) (L.c (x i))) (by
    simp only [δ, norm_frobeniusIterate, norm_pow, norm_c, hx i, hρ]
    rw [Real.rpow_pow_comm (norm_nonneg _), rpow_comm' (by positivity)])
  simp only [ηx, hϖ, div_self (pow_pos p0 _).ne', Real.rpow_one] at H
  have u1 : ϖ ≤ ‖u‖ * ‖mon (fun _ => ρ) η'‖⁻¹ := by
    simpa only [mono, L.c_pt _ (rad.2 i), mon_neg, norm_mul, norm_inv] using (H (fun _ => L.pt ρ) fun i => L.norm_pt (rad.2 i)).1
  have u0 : u ≠ 0 := by rintro rfl; simp [ϖ0.not_ge] at u1
  let α' : Idx p d := ⟨α + η', fun j => by
    rcases eq_or_ne j i with rfl | c
    · simpa [η', mul_add, sc, ppow_cancel] using mul_pos (ppow_pos (s j)) η0
    · simpa [η', c] using α.2 j⟩
  refine ⟨fun a => (i, k, a), α', fun a => τ.tm (u⁻¹ * (σ a)⁻¹), fun a => ?_, fun β => ?_⟩
  · simp only [nt, α', mon_add rad.1, norm_mul, norm_inv, norm_unit]
    calc _ = (‖u‖ * ‖mon (fun _ => ρ) η'‖⁻¹)⁻¹ * (ϖ ^ (10 * f : ℝ)) ^ (k + 1) * ‖mon (fun _ => ρ) α.1‖ := by
          rw [mul_inv, inv_inv]; ring
      _ ≤ ϖ⁻¹ * (ϖ ^ (10 * f : ℝ)) ^ (k + 1) * ‖mon (fun _ => ρ) α.1‖ := by gcongr
      _ ≤ _ := by
        gcongr ?_ * _
        rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast ϖ0.le, ← Real.rpow_add ϖ0, ← Real.rpow_add ϖ0]
        have : (lev (sc α i) : ℝ) ≤ f * k + f := by norm_cast; omega
        exact le (by push_cast; linarith [v2 α i, show (0 : ℝ) ≤ f * k by positivity])
  rw [← le_div_iff₀ (by positivity), mul_div_right_comm, ← Real.rpow_add ϖ0, ← Real.rpow_sub ϖ0]
  refine M.row A _ σ u0 (c (sc β i)) η' α α' β rfl (fun h => h ▸ cα) fun x hx => ?_
  obtain ⟨H1, H2⟩ := H x hx
  have pe (j) (y : T) : pw (frobeniusZPow p (s j) y) (-sc β j) = pw y ((-β.1) j) := by rw [fractionalPow_frobeniusIterate, mul_neg, ppow_cancel]; rfl
  rw [nt]
  refine norm_sub_le_trans_ultrametric₂ (four_sub fun a => ?_) ((H2 _ _ (kn k x hx) (sc β i)).trans (mul_le_mul_of_nonneg_left (le ?_) (norm_nonneg _)))
  swap
  · rw [sub_div, add_div]
    exact sub_le_sub (add_le_add (g2 (by have := he i; omega)) i2) (v1 β i)
  rw [mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← pe, ← mul_assoc, map_mul, ← mul_sub_one, map_prod]
  refine nmul (τ.le_one (nmul ((M.isMul _).2 x) (by rw [norm_fracPow, (kn k x hx).lin.one a, Real.one_rpow])))
    (nprod _ (by positivity) fun j hj => ?_).2
  obtain ⟨j', j1, j2⟩ := k2 j
  have er := M.err hρ h7 hx hh i j k a
  rw [if_neg (Finset.ne_of_mem_erase hj), zero_smul, add_zero, div_self (rad.dom.ne hx j), ← L.norm_c, ← norm_pow, ← Real.rpow_natCast] at er
  have er := norm_frobeniusIterate_le_rpow (p := p) (s j) er
  rw [map_sub, map_one] at er
  have sm := (S j).small (j := j') (er.trans ((S j).le (by
    have : (p : ℝ) ^ (f * K f (e j) j') ≤ p ^ (f * (k + N)) := pow_le_pow_right₀ pR.le (by gcongr)
    push_cast; linarith [pow_pos p0 (f * (k + N))]))) (sc β j)
  rw [pe, hϖ, sub_div] at sm
  refine ⟨sm.1, (sm.2.trans ?_).trans (mul_le_mul_of_nonneg_right H1 (by positivity))⟩
  rw [mul_comm, ← Real.rpow_add_one ϖ0.ne']
  have a1 : v α i ≤ wt p f (e i) (lev (sc α i) - 1 + 1) / p ^ e i := div_le_div_of_nonneg_right (wt_mono (by omega)) (by positivity)
  have a2 : wt p f (e j) (lev (sc β j)) / p ^ e j ≤ ω β := v1 β j
  exact le (by linarith)

end
end ArtinSoluble.P.Phase.LT
