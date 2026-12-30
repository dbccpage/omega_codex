import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Curve
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄.Lang
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (U : Unif p K)

theorem exists_root {k n : ℕ} (h : k < n) (a e : PrimeFieldClosureInTilt p) : ∃ ω : PrimeFieldClosureInTilt p, ω ^ n = a * ω ^ k + e := by
  have ha := CongruentModP.self (norm_le_one_of_mem_algClosurePrimeField a.2)
  have he := CongruentModP.self (norm_le_one_of_mem_algClosurePrimeField e.2)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (.X ^ n - (.C (sharp a.1) * .X ^ k + .C (sharp e.1))) fun h0 => by
    have := Polynomial.coeff_eq_zero_of_degree_lt (n := n) (h0.trans_lt (by exact_mod_cast h.pos))
    simp [Polynomial.coeff_C, h.ne', h.pos.ne'] at this
  replace hz : z ^ n = sharp a.1 * z ^ k + sharp e.1 := by simpa [sub_eq_zero] using hz
  have z1 : ‖z‖ ≤ 1 := not_lt.1 fun h1 => (pow_lt_pow_right₀ h1 h).not_ge <| by
    rw [← norm_pow, hz]; exact norm_add_le_of_le_ultrametric₄ (nmul ha.le (norm_pow _ _).le) (he.le.trans (one_le_pow₀ h1.le))
  obtain ⟨ω, hω, hl⟩ := exists_residue z1
  have c := CongruentModP.self (norm_le_one_of_mem_algClosurePrimeField hω)
  refine ⟨⟨ω, hω⟩, Subtype.ext (eq_of_mem_Fb_of_norm_sharp_sub_lt (Subtype.prop _) (Subtype.prop _) (lt_of_le_of_lt ?_ (max_lt (mixed p).lt hl)))⟩
  rw [norm_sub_rev]
  refine norm_sub_le_trans_ultrametric₂ (le_max_of_le_left ((ha.mul (c.pow k)).add he).2) (le_max_of_le_right (norm_sub_le_trans_ultrametric₂ (b := z ^ n) ?_ ?_))
  · rw [norm_sub_rev, hz, add_sub_add_right_eq_sub, ← mul_sub]; exact nmul ha.le (norm_pow_sub_pow_le₂ z1 c.le _)
  · simpa using norm_pow_sub_pow_le₂ z1 c.le n

def T : PrimeFieldClosureInTilt p →*₀ (Emb p K × ℤ → ℂ_[p]) where
  toFun ω j := sharp (frobeniusZPow p (U.d j.1 + U.f * j.2) ω.1)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem T_apply (ω j) : T U ω j = sharp (frobeniusZPow p (U.d j.1 + U.f * j.2) ω.1) := rfl
theorem T_cg (ω : PrimeFieldClosureInTilt p) (j : Emb p K × ℤ) : CongruentModP (frobeniusZPow p (U.d j.1 + U.f * j.2) ω.1) (T U ω j) := .self (norm_frobenius_le_one (norm_le_one_of_mem_algClosurePrimeField ω.2) _)
theorem T_le (ω j) : ‖T U ω j‖ ≤ 1 := (T_cg U ω j).le
theorem T_norm {ω} (h : ω ≠ 0) (j) : ‖T U ω j‖ = 1 := by simp [T_apply, norm_frobeniusIterate, norm_eq_one_of_mem_Fb ω.2 (by simpa using h)]
theorem T_succ (ω) (j : Emb p K × ℤ) : T U ω (j.1, j.2 + 1) = T U (ω ^ p ^ U.f) j := by
  simp only [T_apply, Subring.coe_pow, ← frobeniusIterate_natCast, frobenius_frobenius]; ring_nf

theorem T_add (a b j) : ‖T U (a + b) j - (T U a j + T U b j)‖ ≤ ‖U.π‖ := by
  have := ((T_cg U a j).add (T_cg U b j)).2
  rw [← map_add, LF.norm_p, ← LF.norm_p p K] at this
  exact this.trans (U.max _ (LF.norm_p_lt p K))

def O : Subring (Emb p K × ℤ → ℂ_[p]) := .closure (Set.range (T U) ∪ (fun a j => j.1 a) '' {a : K | ‖a‖ ≤ 1})

theorem T_mem (ω) : T U ω ∈ O U := Subring.subset_closure (.inl ⟨ω, rfl⟩)
theorem emb_mem {a : K} (h : ‖a‖ ≤ 1) : (fun j => j.1 a) ∈ O U := Subring.subset_closure (.inr ⟨a, h, rfl⟩)

theorem O_le {x} (h : x ∈ O U) (j) : ‖x j‖ ≤ 1 := by
  refine (Subring.closure_le (t := (padicComplexIntegers₄ p).comap (Pi.evalRingHom _ j))).2 ?_ h
  rintro _ (⟨ω, rfl⟩ | ⟨a, ha, rfl⟩)
  exacts [T_le U ω j, (LF.norm_emb _ _).trans_le ha]

theorem succ_mem {x} (h : x ∈ O U) : (fun j => x (j.1, j.2 + 1)) ∈ O U := by
  refine (Subring.closure_le (t := (O U).comap (RingHom.pi fun j => Pi.evalRingHom (fun _ => ℂ_[p]) (j.1, j.2 + 1)))).2 ?_ h
  rintro _ (⟨ω, rfl⟩ | ⟨a, ha, rfl⟩)
  · show (fun j : Emb p K × ℤ => T U ω (j.1, j.2 + 1)) ∈ O U
    simp only [T_succ]; exact T_mem U _
  · exact emb_mem U ha

theorem emb_digit {a : K} (h : ‖a‖ ≤ 1) : ∃ (ω : _) (b : K), ‖b‖ ≤ 1 ∧ ∀ j, j.1 a - T U ω j = j.1 U.π * j.1 b := by
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := LF.existsUnique_digit U h
  obtain ⟨ω, hω, e⟩ := exists_omega U t1
  exact ⟨⟨ω, hω⟩, (a - t) / U.π, by rw [norm_div]; exact div_le_one_of_le₀ (U.max _ t2) (norm_nonneg _),
    fun j => by rw [← map_mul, mul_div_cancel₀ _ U.ne, map_sub, T_apply, e]⟩

theorem exists_digit {x} (h : x ∈ O U) {ε : ℝ} (hε : 0 < ε) : ∃ ω, ∃ y ∈ O U, ∀ j, ‖x j - T U ω j - j.1 U.π * y j‖ ≤ ε := by
  let I : Ideal (O U) :=
    { carrier := {x | ∃ y ∈ O U, ∀ j, ‖x.1 j - j.1 U.π * y j‖ ≤ ε}
      zero_mem' := ⟨0, zero_mem _, by simp [hε.le]⟩
      add_mem' := fun ⟨y, hy, h⟩ ⟨z, hz, k⟩ => ⟨y + z, add_mem hy hz, fun j =>
        le_of_eq_of_le (congrArg norm (by simp; ring)) (norm_add_le_of_le_ultrametric₄ (h j) (k j))⟩
      smul_mem' := fun c _ ⟨y, hy, h⟩ => ⟨c * y, mul_mem c.2 hy, fun j =>
        le_of_eq_of_le (congrArg norm (by simp; ring)) (nmul (O_le U c.2 j) (h j))⟩ }
  let t : PrimeFieldClosureInTilt p →* O U := (T U).toMonoidHom.codRestrict (O U) (T_mem U)
  let q := Ideal.Quotient.mk I
  have hp0 : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ⟨_, emb_mem U (a := p / U.π)
    (by rw [norm_div]; exact div_le_one_of_le₀ (U.max _ (LF.norm_p_lt p K)) (norm_nonneg _)), fun j => by
      rw [← map_mul, mul_div_cancel₀ _ U.ne]; simp [hε.le]⟩
  have hadd (a b) : q (t (a + b)) = q (t a) + q (t b) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (mixed p).lt
    let r (a : PrimeFieldClosureInTilt p) : PrimeFieldClosureInTilt p := ⟨_, frobenius_mem_Fb a.2 (-n)⟩
    have hr a : r a ^ p ^ n = a := Subtype.ext (by simp [r, frobenius_pow_prime_pow])
    have : q (t (a + b)) = q ((t (r a) + t (r b)) ^ p ^ n) := Ideal.Quotient.eq.2 ⟨0, zero_mem _, fun j => by
      have := (T_cg U (r a) j).add (T_cg U (r b) j)
      simp only [r, frobenius_frobenius, ← map_add, ← sub_eq_add_neg] at this
      rw [Pi.zero_apply, mul_zero, sub_zero]
      exact this.root.trans hn.le⟩
    obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq hp.1 (t (r a)) (t (r b)) n
    rw [this, hc, ← map_pow, ← map_pow, hr, hr]
    simp only [map_add, map_mul, hp0]; ring
  have : O U ≤ ((RingHom.mk' (q.toMonoidHom.comp t) hadd).range.comap q).map (O U).subtype := Subring.closure_le.2 <| by
    rintro _ (⟨ω, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨t ω, ⟨ω, rfl⟩, rfl⟩
    · obtain ⟨ω, b, hb, e⟩ := emb_digit U ha
      refine ⟨⟨_, emb_mem U ha⟩, ⟨ω, Eq.symm (Ideal.Quotient.eq.2 ⟨_, emb_mem U hb, fun j => ?_⟩)⟩, rfl⟩
      exact (norm_eq_zero.2 (sub_eq_zero.2 (e j))).trans_le hε.le
  obtain ⟨x, ⟨ω, e⟩, rfl⟩ := this h
  exact ⟨ω, (Ideal.Quotient.eq (I := I) (x := x) (y := t ω)).1 e.symm⟩

theorem pow_le {n m : ℕ} (h : n ≤ m) : ‖U.π‖ ^ m ≤ ‖U.π‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) U.lt.le h

theorem pow_mul_le (τ : Emb p K) (n : ℕ) {z : ℂ_[p]} {r : ℝ} (h : ‖z‖ ≤ r) : ‖τ U.π ^ n * z‖ ≤ ‖U.π‖ ^ n * r := by
  rw [norm_mul, norm_pow, LF.norm_emb]; gcongr

theorem exists_lead {x} (h : x ∈ O U) {n : ℕ} (hn : ∀ j, ‖x j‖ ≤ ‖U.π‖ ^ n) :
    ∃ ω, ∀ j, ‖x j - j.1 U.π ^ n * T U ω j‖ ≤ ‖U.π‖ ^ (n + 1) := by
  have π0 := norm_pos_iff.2 U.ne
  induction n generalizing x with
  | zero =>
    obtain ⟨ω, y, hy, e⟩ := exists_digit U h π0
    exact ⟨ω, fun j => by simpa using nle (e j) (nmul' (LF.norm_emb _ _).le (O_le U hy j))⟩
  | succ n ih =>
    obtain ⟨ω, y, hy, e⟩ := exists_digit U h (pow_pos π0 (n + 1 + 1))
    obtain rfl : ω = 0 := by_contra fun h0 => U.lt.not_ge <| by
      obtain ⟨τ⟩ := LF.nonempty_emb p K
      have l (m : ℕ) : ‖U.π‖ ^ (m + 1) ≤ ‖U.π‖ := pow_le_of_le_one π0.le U.lt.le m.succ_ne_zero
      simpa [T_norm U h0] using norm_sub_le_of_le_ultrametric₂ ((hn (τ, 0)).trans (l _)) (nle ((e (τ, 0)).trans (l _)) (nmul' (LF.norm_emb _ _).le (O_le U hy _)))
    simp only [map_zero, Pi.zero_apply, sub_zero] at e
    obtain ⟨ω, hω⟩ := ih hy fun j => by
      have := norm_sub_le_of_le_ultrametric₂ (hn j) ((e j).trans (pow_le U (Nat.le_succ _)))
      rwa [sub_sub_cancel, norm_mul, LF.norm_emb, pow_succ', mul_le_mul_iff_right₀ π0] at this
    exact ⟨ω, fun j => norm_sub_le_trans_ultrametric₂ (e j) (le_of_eq_of_le (congrArg norm (by ring)) ((pow_mul_le U j.1 1 (hω j)).trans_eq (by ring)))⟩

def IsSum (C : Emb p K × ℤ → ℂ_[p]) : Prop := ∃ ω : ℕ → PrimeFieldClosureInTilt p, ∀ j, HasSum (fun k => j.1 U.π ^ k * T U (ω k) j) (C j)

theorem exists_isSum (P : ℕ → (Emb p K × ℤ → ℂ_[p]) → Prop) (h0 : P 0 0)
    (h : ∀ n, ∀ x ∈ O U, P n x → ∃ ω, P (n + 1) fun j => x j + j.1 U.π ^ n * T U ω j) :
    ∃ C, IsSum U C ∧ ∀ n, ∃ x ∈ O U, P n x ∧ ∀ j, ‖C j - x j‖ ≤ ‖U.π‖ ^ n := by
  choose! ω hω using h
  let x : ℕ → Emb p K × ℤ → ℂ_[p] := Nat.rec 0 fun n x j => x j + j.1 U.π ^ n * T U (ω n x) j
  have hx n : x n ∈ O U ∧ P n (x n) ∧ ∀ j, x n j = ∑ k ∈ Finset.range n, j.1 U.π ^ k * T U (ω k (x k)) j := by
    induction n with
    | zero => exact ⟨zero_mem _, h0, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨(O U).add_mem ih.1 ((O U).mul_mem (pow_mem (emb_mem U U.lt.le) n) (T_mem U _)), hω _ _ ih.1 ih.2.1,
        fun j => by rw [Finset.sum_range_succ, ← ih.2.2]⟩
  have hb (j : Emb p K × ℤ) k := (pow_mul_le U j.1 k (T_le U (ω k (x k)) j)).trans_eq (mul_one _)
  have hs j := (Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) U.lt) (hb j)).hasSum
  refine ⟨_, ⟨_, hs⟩, fun n => ⟨x n, (hx n).1, (hx n).2.1, fun j => ?_⟩⟩
  rw [(hx n).2.2]
  exact Ser.hasSum_norm_le ((hasSum_nat_add_iff' n).2 (hs j)) (by positivity) fun k => (hb j _).trans (pow_le U (by omega))

theorem eq_of_le {z w : ℂ_[p]} (h : ∀ n, ‖z - w‖ ≤ ‖U.π‖ ^ n) : z = w :=
  eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) U.lt) h)

theorem exists_unit {u : K} (hu : ‖u‖ = 1) :
    ∃ C, IsSum U C ∧ IsSum U C⁻¹ ∧ (∀ j, C j ≠ 0) ∧ ∀ τ i, C (τ, i) = τ u ^ i * C (τ, 0) := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ j, ‖j.1 u - T U a j‖ ≤ ‖U.π‖ := (emb_digit U hu.le).imp fun a ⟨b, hb, e⟩ j => by
    rw [e]; exact nmul' (LF.norm_emb _ _).le ((LF.norm_emb _ _).trans_le hb)
  have Q1 : 1 < p ^ U.f := Nat.one_lt_pow (LF.f_pos U).ne' hp.1.one_lt
  obtain ⟨w, hw⟩ := exists_root (Nat.sub_pos_of_lt Q1) 0 a
  rw [zero_mul, zero_add] at hw
  have w0 : w ≠ 0 := fun h => U.lt.not_ge <| by
    obtain ⟨τ⟩ := LF.nonempty_emb p K
    simpa [← hw, h, zero_pow (Nat.sub_pos_of_lt Q1).ne', LF.norm_emb, hu] using ha (τ, 0)
  obtain ⟨C, hC, H⟩ := exists_isSum U (fun n x => (∀ j, ‖j.1 u * x j - x (j.1, j.2 + 1)‖ ≤ ‖U.π‖ ^ n) ∧
      (n = 0 → x = 0) ∧ (n ≠ 0 → ∀ j, ‖x j - T U w j‖ ≤ ‖U.π‖)) (by simp) fun n x hx ⟨h1, h2, h3⟩ => by
    obtain rfl | hn := eq_or_ne n 0
    · refine ⟨w, fun j => ?_, by simp [h2]⟩
      dsimp only
      rw [T_succ, ← pow_sub_one_mul Q1.pos.ne', hw]
      exact le_of_eq_of_le (congrArg norm (by simp [h2]; ring)) ((nmul' (ha j) (T_le U w j)).trans_eq (pow_one _).symm)
    obtain ⟨e, he⟩ := exists_lead U (sub_mem (mul_mem (emb_mem U hu.le) hx) (succ_mem U hx)) h1
    obtain ⟨ω, hω⟩ := exists_root Q1 a e
    refine ⟨ω, fun j => ?_, by simp, fun _ j => ?_⟩ <;> dsimp only
    · rw [T_succ, hω, pow_one]
      refine le_of_eq_of_le (congrArg norm ?_) (norm_add_le_of_le_ultrametric₄ (he j) (pow_mul_le U j.1 n (norm_sub_le_of_le_ultrametric₂ (nmul' (ha j) (T_le U ω j)) (T_add U (a * ω) e j))))
      simp; ring
    · rw [add_sub_right_comm]
      exact norm_add_le_of_le_ultrametric₄ (h3 hn j) ((pow_mul_le U j.1 n (T_le U ω j)).trans (by simpa using pow_le U (Nat.pos_of_ne_zero hn)))
  have Cw j : ‖C j - T U w j‖ ≤ ‖U.π‖ := let ⟨x, _, h, e⟩ := H 1; norm_sub_le_trans_ultrametric₂ (by simpa using e j) (h.2.2 one_ne_zero j)
  obtain ⟨C', hC', H'⟩ := exists_isSum U (fun n x => ∀ j, ‖1 - C j * x j‖ ≤ ‖U.π‖ ^ n) (by simp) fun n x hx h => by
    obtain ⟨y, hy, -, e⟩ := H (n + 1)
    replace e j := nmul' (e j) (O_le U hx j)
    obtain ⟨ω, hω⟩ := exists_lead U (sub_mem (one_mem _) (mul_mem hy hx)) fun j =>
      le_of_eq_of_le (congrArg norm (by simp; ring)) (norm_add_le_of_le_ultrametric₄ (h j) ((e j).trans (pow_le U n.le_succ)))
    obtain ⟨v, rfl⟩ : w ∣ ω := ⟨⟨_, inv_mem_algClosurePrimeField w.2⟩ * ω, Subtype.ext (by simp [w0])⟩
    exact ⟨v, fun j => le_of_eq_of_le (congrArg norm (by simp; ring))
      (norm_sub_le_of_le_ultrametric₂ (norm_sub_le_of_le_ultrametric₂ (hω j) (e j)) (pow_mul_le U j.1 n (nmul' (Cw j) (T_le U v j))))⟩
  have inv j : C j * C' j = 1 := eq_of_le U fun n => let ⟨x, _, h, e⟩ := H' n
    le_of_eq_of_le (congrArg norm (by ring)) (norm_sub_le_of_le_ultrametric₂ (nmul (nle ((Cw j).trans U.lt.le) (T_le U w j)) (e j)) (h j))
  refine ⟨C, hC, (funext fun j => eq_inv_of_mul_eq_one_right (inv j) : C' = C⁻¹) ▸ hC', fun j => left_ne_zero_of_mul_eq_one (inv j), fun τ i => ?_⟩
  have u1 := (LF.norm_emb τ u).trans hu
  have u0 : τ u ≠ 0 := norm_pos_iff.1 (u1 ▸ one_pos)
  have step i : C (τ, i + 1) = τ u * C (τ, i) := eq_of_le U fun n => let ⟨x, _, h, e⟩ := H n
    le_of_eq_of_le (congrArg norm (by ring)) (norm_sub_le_of_le_ultrametric₂ (norm_sub_le_of_le_ultrametric₂ (e (τ, i + 1)) (nmul u1.le (e (τ, i)))) (h.1 (τ, i)))
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih, zpow_add_one₀ u0]; ring
  | pred i ih => refine mul_left_cancel₀ u0 ?_; rw [← step, sub_add_cancel, ih, zpow_sub_one₀ u0]; field_simp

theorem IsSum.mem {C} (h : IsSum U C) (j) : C j ∈ CompletedUnramifiedField p K := h.elim fun ω h =>
  (Subring.isClosed_topologicalClosure _).mem_of_tendsto (h j).tendsto_sum_nat (.of_forall fun _ => (CompletedUnramifiedField p K).sum_mem fun k _ =>
    mul_mem (pow_mem (LF.emb_mem_Wf _ _) _) (sharp_mem_completedUnramifiedIntegers (K := K) (frobenius_mem_Fb (ω k).2 _)).1)

variable {κ : Type} [Fintype κ] (G : Cover p K κ)

theorem eventually_rad_le {a : K} (ha : ‖a‖ < 1) {r ε : ℝ} (hr : r < 1) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z, G.D.rad z ≤ r → G.D.rad (a ^ k • z) ≤ ε := by
  have r0 z : 0 ≤ G.D.rad z := norm_nonneg _
  obtain ⟨n, hn⟩ := G.contract a ha
  obtain rfl | n0 := n.eq_zero_or_pos
  · refine .of_forall fun k z _ => ?_
    generalize a ^ k • z = z
    have h1 : G.D.rad z < 1 := (pi_norm_lt_iff one_pos).2 (G.D.lt z)
    have := hn z
    rw [pow_zero, one_smul] at this
    nlinarith [r0 z]
  have : ∀ᶠ s in 𝓝[<] (1 : ℝ), ∀ i : Fin n, ∀ z, G.D.rad z ≤ r → G.D.rad (a ^ i.1 • z) ≤ s := eventually_all.2 fun i => by
    obtain ⟨s, s1, hs⟩ := (G.smul_mor (a ^ i.1)).rad_le hr
    filter_upwards [Ioo_mem_nhdsLT s1] with t ht z hz using (hs z hz).trans ht.1.le
  obtain ⟨s, hs, s0, s1⟩ := (this.and (Ioo_mem_nhdsLT one_pos)).exists
  have key (q : ℕ) z (hz : G.D.rad z ≤ s) : G.D.rad ((a ^ n) ^ q • z) ≤ s ^ q * s := by
    induction q with
    | zero => simpa
    | succ q ih =>
      rw [pow_succ', mul_smul, pow_succ]
      exact (hn _).trans (by rw [sq]; exact mul_le_mul ih (ih.trans (mul_le_of_le_one_left s0.le (pow_le_one₀ s0.le s1.le))) (r0 _) (by positivity))
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one s0.le s1).comp (Nat.tendsto_div_const_atTop n0.ne')).eventually_le_const hε] with k hk z hz
  rw [← Nat.div_add_mod k n, pow_add, pow_mul, mul_smul]
  exact ((key _ _ (hs ⟨_, k.mod_lt n0⟩ z hz)).trans (mul_le_of_le_one_right (by positivity) s1.le)).trans hk

variable {U G} in
theorem IsSum.hasCurve {C} (hC : IsSum U C) {b b' : K} (h0 : b ≠ 0) (h1 : ‖b‖ < 1) (e : ∀ τ i, C (τ, i) = τ (b / b') ^ i * C (τ, 0))
    {d : Emb p K → ℂ_[p]} (h : HasCurve G fun τ y => d τ * lam U b τ y) : HasCurve G fun τ y => d τ * C (τ, 0) * lam U b' τ y := by
  obtain ⟨ω, hω⟩ := hC
  obtain ⟨γ, hγ, q⟩ := h
  have le k (y : TiltCp p) : ‖(ω k).1 * y‖ ≤ ‖y‖ := nmul (norm_le_one_of_mem_algClosurePrimeField (ω k).2) le_rfl
  choose φ hφ c using fun k => exists_mor (K := K) (D := std p Unit) (std p Unit) (fun _ => (Hol.const (ω k).2).mul (.coord ()))
    fun _ x => (le k _).trans_lt (co_lt _ x ())
  obtain ⟨f, hf, hs⟩ := exists_hasSum (D := std p Unit) (G := G) (.refl ℕ) (φ := fun k => U.π ^ k • γ ∘ φ k)
    (fun k => Submodule.smul_mem _ _ (Disc.IsMor.comp hγ (hφ k))) fun ρ hρ ε hε => by
      obtain ⟨r, r1, hr⟩ := Disc.IsMor.rad_le hγ hρ
      rw [Nat.cofinite_eq_atTop]
      refine (eventually_rad_le G U.lt r1 hε).mono fun k hk x hx => hk _ (hr _ ?_)
      simpa [rad_eq, c] using (le k _).trans ((co_le x ()).trans hx)
  refine hf.congr fun τ x => (hs τ x).unique ?_
  simp only [Pi.smul_apply, Function.comp, G.q_smul, q, c]
  have hy := co_lt (std p Unit) x ()
  generalize co (std p Unit) x () = y at hy
  have S : Summable (Function.uncurry fun k i => τ U.π ^ k * T U (ω k) (τ, i) * term U b τ y i) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun a => ?_)
      (tendsto_mul_cofinite_nhds_zero (summable_geometric_of_lt_one (norm_nonneg _) U.lt).tendsto_cofinite_zero
        (tendsto_zero_iff_norm_tendsto_zero.1 (hasSum_lam U h0 h1 τ hy).summable.tendsto_cofinite_zero)))
    exact norm_mul_le_of_le ((pow_mul_le U τ _ (T_le U _ _)).trans_eq (mul_one _)) le_rfl
  have E : ∑' k, ∑' i, τ U.π ^ k * T U (ω k) (τ, i) * term U b τ y i = C (τ, 0) * lam U b' τ y := by
    rw [← S.tsum_comm, lam, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have := (map_ne_zero τ).2 h0
    rw [tsum_mul_right, (hω (τ, i)).tsum_eq, e, term, term, map_div₀, div_zpow, zpow_neg, zpow_neg]
    field_simp
  rw [mul_assoc, ← E]
  refine (S.prod.hasSum.mul_left (d τ)).congr_fun fun k => ?_
  simp only [lam, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [Function.uncurry, term, T_apply, map_mul, map_pow]; ring

end ArtinSoluble.C.Rec.Tower₄.Lang
