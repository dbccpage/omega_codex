import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.Parameters
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices.Sc
open AbcFoundations HCone MumfordTateTateForms

theorem primes {n : ℕ} (hn : 4 ≤ n) : ∃ s : Finset Nat.Primes, (∀ P ∈ s, n < P.1 ∧ P.1 ≤ 2 * n) ∧
    (n : ℝ) / 3 ≤ (Nat.sqrt (2 * n) + s.card + 1 : ℝ) * Real.log (2 * n) := by
  refine ⟨(Finset.Ioc n (2 * n)).subtype Nat.Prime, fun P h => Finset.mem_Ioc.1 (Finset.mem_subtype.1 h), ?_⟩
  have := JetTheory.Scale.third_le_log hn
  rw [JetTheory.Scale.bertrandPrimes, ← Finset.card_subtype] at this
  exact this

theorem _root_.HeightLimitLattices.scaleProperty_holds (hN : MonomialMatrixLimitStatement) (hT : MonomialMatrixTauStatement) (hA : LatticeSettingStatement) (hG : GeometryStatement) : ScaleProperty := by
  intro A dg K _ g Δ l hI hl J _ j Cr v ρ₀ s γ₀ lam hi hlam
  obtain ⟨ρ, γ, c₀, hρ, orb⟩ := orbits_and_places K g Δ l hl J j v ρ₀ γ₀ hi
  obtain ⟨unit, e, C, c, ν, hc, hν, geo⟩ := hG K g Δ l hI hl
  refine ⟨ρ, γ, hρ, fun gap hg => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ r, Cr.lv r + Cr.co r ≤ δ :=
    ⟨_, fun r => Finset.single_le_sum (f := fun r => Cr.lv r + Cr.co r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)⟩
  obtain ⟨I, w, a, b, P, T, m, ϱ, hTP, h⟩ := nums hl.two_le e ρ c₀ δ C hc hg
  have tw : Tendsto w atTop atTop := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (h i).i_le) tendsto_id
  have tP : Tendsto P atTop atTop := tendsto_atTop_mono (fun i => (h i).wP) tw
  have tN : Tendsto (fun i => l ^ a i) atTop atTop := tendsto_atTop_mono (fun i => by have := (h i).two_mul_P_le_pow; omega) tP
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have t0 : ∀ (f : ℕ → ℝ) (x : ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ x / w i) → Tendsto f U (𝓝 0) := fun f x f0 f1 =>
    (squeeze_zero f0 f1 ((tendsto_natCast_atTop_atTop.comp tw).const_div_atTop x)).mono_left le
  have P8 : ∀ i, 8 ≤ P i := fun i => (h i).w8.trans (h i).wP
  have w0 : ∀ i, (0 : ℝ) < w i := fun i => by linarith [(h i).eight_le_w]
  have T0 : ∀ i, (0 : ℝ) < T i := fun i => by linarith [(h i).wT', w0 i]
  have H1 : ∀ i, (w i : ℝ) ^ 2 ≤ T i * w i := fun i => by nlinarith [(h i).wT', w0 i]
  have N0 : ∀ i, 0 < l ^ a i := fun i => pow_pos hl.pos _
  have Λw : ∀ i, Real.log (l ^ a i : ℕ) ≤ w i := fun i => by linarith [(h i).L9, (h i).L1]
  let Kd := (Cr.R × Fin (δ + 1)) ⊕ (Fin s ⊕ Fin 3)
  obtain ⟨β, tβ, ar⟩ := hA A dg Cr.R Kd P T tP hTP fun i => by have := (h i).two_mul_T_le_P; omega
  choose L fL nL dat using fun i => geo (a i) _ (T i) (P i) (m i) rfl
    ((h i).C_le.trans (by exact_mod_cast (by have := (h i).wP; have := (h i).two_mul_P_le_pow; omega : w i ≤ l ^ a i)))
    (h i).T_le' (by have := (h i).two_mul_P_le_pow; omega) (h i).m_le
  choose Pm p1 p2 using fun i => primes (show 4 ≤ P i by have := P8 i; omega)
  have p3 := fun i => (h i).count (p2 i)
  have p4 : ∀ i, (0 : ℝ) < (Pm i).card := fun i => lt_of_lt_of_le (by have := T0 i; have := w0 i; positivity) (p3 i)
  let M : ℕ → Kd → ℕ := fun i k => l ^ a i / ϱ i ^ Sum.elim (fun p => Cr.lv p.1 + Cr.co p.1) 0 k
  have hM : ∀ i k, P i ^ 2 ∣ M i k ∧ M i k ∣ l ^ a i := fun i k => by
    have := (h i).div (d := Sum.elim (fun p => Cr.lv p.1 + Cr.co p.1) 0 k) (by rcases k with k | k; exacts [hδ _, Nat.zero_le _])
    exact ⟨this.2, Dvd.intro _ this.1⟩
  have M0 : ∀ i k, 0 < M i k := fun i k => Nat.pos_of_dvd_of_pos (hM i k).2 (N0 i)
  haveI : ∀ i, NeZero (l ^ a i) := fun i => ⟨(N0 i).ne'⟩
  have nm : ∀ i, Nonempty (UniformizingLabelling (ResiduesAndBoxes Cr.R Kd (l ^ a i) (min (β i) i + 1) (M i) × ((Fin (min (β i) i + 1) → Fin (l ^ a i)) ×
      (Fin (min (β i) i + 1) → ZMod (l ^ a i * P i)))) (P i ^ P i)) := fun i => by
    haveI : NeZero (l ^ a i * P i) := ⟨mul_ne_zero (N0 i).ne' (by have := P8 i; omega)⟩
    exact @hN.1 _ (Fintype.ofFinite _) ⟨((0, fun k => ⟨0, M0 i _⟩), 0, 0)⟩ _
  obtain ⟨c₁, k1, k2⟩ := log_card hT Cr.R Kd C
  have c1 : 0 ≤ c₁ := (abs_nonneg C).trans k1
  have HH : ∀ i, (T i : ℝ) * w i ≤ P i * Real.log (l ^ a i : ℕ) ^ e := fun i =>
    (h i).cast_T_mul_w_le_P.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (h i).L1))
  let S : Setup Cr.R Kd :=
    { U := U, le := le, L := L, P₀ := P, N := fun i => l ^ a i, T := T, J := fun i => min (β i) i + 1, M := M
      P₀_ge := fun i => by have := P8 i; omega
      P₀_top := tP
      J_top := tendsto_atTop.2 fun n => by
        filter_upwards [tβ.eventually_ge_atTop n, eventually_ge_atTop n] with i x y
        omega
      N_le := ⟨δ + 2, fun i => ⟨(h i).sq, (h i).NP.dvd⟩⟩
      M_ge := fun i k => ⟨Nat.le_of_dvd (M0 i k) (hM i k).1, (hM i k).2⟩
      ν := fun i => (nm i).some
      H := fun i => P i * Real.log (l ^ a i : ℕ) ^ e
      H₀ := fun i => T i * w i
      H₀_ge := fun i => by nlinarith [H1 i, (h i).eight_le_w]
      T_le := fun i => (h i).T_le
      H₀_le := HH
      small := ⟨c₁, .of_forall fun i => ⟨(dat i).some.small.1.mono (mul_le_mul ((le_abs_self C).trans k1)
          ((Λw i).trans (by nlinarith [H1 i, (h i).eight_le_w])) (zero_le_one.trans (h i).L1) c1),
        (k2 _ _ _ _ (w i) (by linarith [(h i).eight_le_w]) (by have := (h i).two_mul_T_le_P; have := (h i).two_mul_P_le_pow; have := P8 i; omega)
          (by exact_mod_cast (by have := (h i).i_le; omega : min (β i) i + 1 ≤ w i)) (Λw i)
          (dat i).some.small.2).trans (mul_le_mul_of_nonneg_left (H1 i) c1)⟩⟩
      Pm := Pm
      Pm_ne := fun i => Finset.card_pos.1 (by exact_mod_cast p4 i)
      MemDyadicInterval := p1
      many := t0 _ 1 (fun i => by positivity) fun i => by
        rw [div_le_div_iff₀ (p4 i) (w0 i)]; linarith [p3 i] }
  have ts : ∀ x k, Cr.top x ≠ Cr.sp k := fun x k e => (Cr.top_co x).2 ⟨k, e.symm⟩
  let D : Rd S s :=
    { R₁ := {r | r ≠ Cr.sp 1 ∧ r ≠ Cr.sp 2}, Tp := Set.range Cr.top, sp := Cr.sp
      ν := fun i r => if r = Cr.sp 0 then 1 else l ^ a i / ϱ i ^ Cr.co r
      kd := Function.Embedding.inr, q := fun i => l ^ b i, I := I, Nf := fun i => P i ^ (δ + 1)
      rows := ⟨by rintro _ ⟨x, rfl⟩; exact ⟨ts _ _, ts _ _⟩, ⟨Cr.sp.injective.ne (by decide), Cr.sp.injective.ne (by decide)⟩,
        fun ⟨x, e⟩ => ts _ _ e, fun e => e.1 rfl, fun e => e.2 rfl⟩
      num := fun i => ⟨(h i).Pq, (h i).NP.trans (pow_succ _ _), fun k => Nat.div_one _, fun r => ⟨by
        split_ifs
        exacts [one_dvd _, Dvd.intro _ ((h i).div ((Nat.le_add_left _ _).trans (hδ r))).1], by
        rintro ⟨x, rfl⟩
        rw [if_neg (ts _ _), (Cr.top_co x).1]
        exact Nat.div_one _⟩⟩ }
  have mϱ : ∀ i, m i ∣ ϱ i := fun i => ⟨_, by rw [(h i).ϱ_eq, mul_assoc, mul_assoc]⟩
  have tD : Tendsto (fun i => (T i : ℝ) * w i / P i) U (𝓝 0) := t0 _ 1 (fun i => by positivity) fun i => by
    have := T0 i; have := w0 i
    rw [(h i).PT', div_le_div_iff₀ (by positivity) (w0 i)]
    nlinarith [mul_le_mul_of_nonneg_left (h i).eight_le_w (show 0 ≤ (T i : ℝ) * w i ^ 2 by positivity), mul_pos (T0 i) (pow_pos (w0 i) 2)]
  have P1 : ∀ i, (1 : ℝ) ≤ P i := fun i => by exact_mod_cast (by have := P8 i; omega : 1 ≤ P i)
  let E : Big Δ Cr s gap :=
    { unit := unit, Kd := Kd, S := S, D := D, m := m, ϱ := ϱ, k := fun r x => .inl (r, Fin.ofNat _ x)
      sp := rfl, Tp := rfl, R₁ := rfl
      k_inj := fun r r' x hx x' hx' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inl.inj e)
        have e3 : x % (δ + 1) = x' % (δ + 1) := congrArg Fin.val e2
        have := hδ r; have := hδ r'
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e3
        exact ⟨e1, e3⟩
      num := fun i => ⟨by have := (h i).wm; have := (h i).w8; omega, mϱ i, if_pos rfl, (h i).gap, fun r =>
        ⟨fun e => (congrArg (· * _) (if_neg e)).trans ((h i).div ((Nat.le_add_left _ _).trans (hδ r))).1, fun x _ =>
          ⟨((mϱ i).trans (h i).ϱ_dvd).trans ((dvd_pow_self _ two_ne_zero).trans (hM i _).1), ((h i).div (hδ r)).1⟩⟩⟩
      C := C, c := c, c_pos := hc, ν := fun i => ν (l ^ a i), ν_to := hν.comp tN, dp := fun i => P i, dp_ge := tD
      ϱ_le := fun i => (Nat.le_of_dvd (by have := P8 i; omega) (h i).ϱ_dvd).trans (by
        change P i ≤ l ^ a i
        have := (h i).two_mul_P_le_pow; omega)
      pos := fun i => ⟨P1 i, Nat.pos_of_dvd_of_pos (h i).ϱ_dvd (by have := P8 i; omega)⟩
      dat := fun i => (dat i).some }
  refine ⟨E, ar S rfl rfl fun i => Nat.succ_le_succ (min_le_left _ _), ?_, fun i δ' x => hlam (a i) δ' x, fun δ' => ?_,
    fun k => ?_⟩
  · obtain ⟨O, o1, -⟩ := exists_places_mul_mem_and_tendsto_zero_frames hI E (fun _ => ⊤) (fun _ => by simp) 1 S.H₀ (fun i => P i) (fun _ => le_rfl) P1
      (by simpa using tD)
    exact ⟨O, fun i => by rw [o1]⟩
  · refine ⟨l ^ c₀, .of_forall fun i => ⟨(h i).c_dvd.trans (dvd_pow_self _ (Nat.succ_ne_zero _)),
      fun k r hr => Function.extend_apply' _ _ _ hr, fun y => ?_⟩⟩
    obtain ⟨Z, hZ⟩ := (orb (a i)).1 (δ' i) y
    exact ⟨Function.extend Cr.top Z 0, fun k => (good_of Cr _ _).trans ((hZ k).trans (by rw [Nat.cast_pow]))⟩
  · choose H g1 g2 _ g4 using fun i => (orb (a i)).2 (b i)
    have s1 : ∀ i, (1 : ℝ) ≤ (m i * w i ^ 2 * (l ^ b i) ^ ρ : ℕ) := fun i => by
      have := (h i).wm; have := (h i).w8; have := hl.pos
      have : 0 < m i := by omega
      exact_mod_cast (by positivity : 0 < m i * w i ^ 2 * (l ^ b i) ^ ρ)
    obtain ⟨O, o1, o2, o3, o4⟩ := exists_places_mul_mem_and_tendsto_zero_frames hI E H g1 (γ k) S.H (fun i => ((m i * w i ^ 2 * (l ^ b i) ^ ρ : ℕ) : ℝ) ^ 2) HH
      (fun i => one_le_pow₀ (s1 i)) (t0 _ _ (fun i => by
        have : 0 ≤ S.H i := le_trans (by positivity) (HH i)
        positivity) fun i => (h i).deep hl.pos (g2 i))
    refine ⟨O, ⟨fun i => by rw [o2], t0 _ 1 (fun i => by positivity) fun i => ?_, o4⟩, fun i p => g4 i k _ (o3 i p)⟩
    have := s1 i; have := w0 i
    change _ / (ϱ i : ℝ) ≤ _
    rw [o1, Real.sqrt_sq (Nat.cast_nonneg _), (h i).ϱ_eq, Nat.cast_mul _ (w i), div_le_div_iff₀ (by positivity) this, one_mul]

end HeightLimitLattices.Sc
