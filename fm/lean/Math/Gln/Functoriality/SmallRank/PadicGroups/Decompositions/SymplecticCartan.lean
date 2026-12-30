import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SurjectivitySpectrum
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.SymplecticBruhat
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.G1 AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem exists_integralSp_clear_row (g : Sp n (Fv F v)) (a0 b0 : SymplecticIndex₂ n) (h0 : g.val a0 b0 ≠ 0)
    (hm : ∀ b, ‖g.val a0 b‖ ≤ ‖g.val a0 b0‖) : ∃ T ∈ Kv n v, (g * T).val a0 b0 = g.val a0 b0 ∧
      Sg (g * T) a0 b0 ∧ ∀ b ≠ b0, (g.val a0 b.swap ≠ 0 → b.swap = b0) → Sg T b b := by
  obtain ⟨T, a, b, k, c⟩ := clear (g.val a0) b0 h0
  refine ⟨T, k hm, b, a, fun b e h y e' => not_not.1 fun hb => ?_⟩
  rcases c b y (by rwa [one_apply_ne e'.symm]) with ⟨x, -⟩ | ⟨-, x, y⟩
  exacts [e x, y (h x)]
theorem exists_integralSp_mul_monomial (k : ℕ) : ∀ (R : Finset (SymplecticIndex₂ n)) (g : Sp n (Fv F v)), Rᶜ.card ≤ k →
    (∀ a ∈ R, a.swap ∈ R) → (∀ a ∈ R, ∃ b, Sg g a b) →
    ∃ p ∈ Kv n v, ∃ q ∈ Kv n v, ∀ a, ∃ b, Sg (p * g * q) a b := by
  induction k with
  | zero =>
    intro R g hk _ h
    have : R = Finset.univ := by simpa using hk
    exact ⟨1, one_mem _, 1, one_mem _, fun a => by simpa using h a (by simp [this])⟩
  | succ k ih =>
    intro R g hk hs h
    classical
    rcases Rᶜ.eq_empty_or_nonempty with e | ⟨a1, m1⟩
    · exact ih R g (by simp [e]) hs h
    obtain ⟨⟨a0, b0⟩, m0, max⟩ := (Rᶜ ×ˢ Finset.univ).exists_max_image
      (fun p : SymplecticIndex₂ n × SymplecticIndex₂ n => ‖g.val p.1 p.2‖) ⟨(a1, a1), by simpa using m1⟩
    have m0 : a0 ∉ R := by simpa using m0
    replace max : ∀ a ∉ R, ∀ b, ‖g.val a b‖ ≤ ‖g.val a0 b0‖ := fun a ha b => max (a, b) (by simpa using ha)
    have col : ∀ {g : Sp n (Fv F v)}, (∀ a ∈ R, ∃ b, Sg g a b) → ∀ a ∈ R, ∀ b c, g.val a b ≠ 0 →
        g.val c b ≠ 0 → c = a := fun {g} h a ha b c h1 h2 => by
      obtain ⟨b', hb'⟩ := h _ (hs a ha)
      obtain ⟨b1, hb1⟩ := h a ha
      have e1 : b = b1 := not_not.1 fun e => h1 (hb1 b e)
      have e2 : b' = b.swap := not_not.1 fun e => by
        have := hb1.one
        rw [symplectic_inv_apply, ← e1, hb' _ (Ne.symm e)] at this; simp at this
      subst e2
      simpa using hb'.col (c := c) (by simpa using h2)
    have h0 : g.val a0 b0 ≠ 0 := fun z => by
      have : ∀ b, g.val a0 b = 0 := fun b => norm_le_zero_iff.1 (by simpa [z] using max a0 m0 b)
      exact Sg.ne (g := g) (a := a0) (b := a0) (fun b _ => this b) (this _)
    obtain ⟨T, t1, t2, t3, t4⟩ := exists_integralSp_clear_row g a0 b0 h0 (max a0 m0)
    have h1 : ∀ a ∈ R, ∃ b, Sg (g * T) a b := fun a ha => by
      obtain ⟨b, hb⟩ := h a ha
      refine ⟨b, hb.mul (t4 b (fun e => m0 (col h a ha b a0 hb.ne (e ▸ h0) ▸ ha)) fun x => ?_)⟩
      exact (m0 (hb.col x ▸ hs a ha)).elim
    have nR : ∀ a, (g * T).val a b0 ≠ 0 → a ∉ R := fun a x ha => m0 (col h1 a ha b0 a0 x t3.ne ▸ ha)
    have ns : ∀ a : SymplecticIndex₂ n, ‖sg (Fv F v) a‖ = 1 := fun a => by cases a <;> simp [sg]
    obtain ⟨S, s1, -, s3, s4⟩ := exists_integralSp_clear_row (g * T)⁻¹ b0.swap a0.swap (inv_ne.2 (by simpa using t3.ne)) fun b => by
      simp only [symplectic_inv_apply, norm_mul, ns, one_mul, Sum.swap_swap, t2]
      by_cases z : (g * T).val b.swap b0 = 0
      · simp [z]
      · rw [mul_val, mul_apply]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun c _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (mem_integralSp_iff.1 t1 c b0)).trans (max _ (nR _ z) c)
    obtain ⟨p, p1, q, q1, H⟩ := ih (insert a0 (insert a0.swap R)) (S⁻¹ * (g * T)) (by
        have : (insert a0 (insert a0.swap R))ᶜ ⊂ Rᶜ := Finset.compl_ssubset_compl.2
          ((Finset.ssubset_iff_of_subset (fun x hx => by simp [hx])).2 ⟨a0, by simp, m0⟩)
        have := Finset.card_lt_card this
        omega) (by
        intro a ha
        simp only [Finset.mem_insert] at ha ⊢
        rcases ha with rfl | rfl | ha
        exacts [.inr (.inl rfl), .inl (by simp), .inr (.inr (hs a ha))]) (by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨_, (s4 a (swap_ne a).symm fun _ => rfl).inv.mul t3⟩
        · exact ⟨_, by simpa using s3.inv⟩
        · obtain ⟨b, hb⟩ := h1 a ha
          refine ⟨b, (s4 a (fun e => m0 (by simpa [e] using hs a ha)) fun x => ?_).inv.mul hb⟩
          exact (nR a (by simpa using inv_ne.1 x) ha).elim)
    exact ⟨p * S⁻¹, mul_mem p1 (inv_mem s1), T * q, mul_mem t1 q1, by simpa only [mul_assoc] using H⟩
theorem inv_mem_integralSp_doubleCoset (g : Sp n (Fv F v)) : ∃ k ∈ Kv n v, ∃ k' ∈ Kv n v, g⁻¹ = k * g * k' := by
  obtain ⟨p, p1, q, q1, H⟩ := exists_integralSp_mul_monomial _ ∅ g le_rfl (by simp) (by simp)
  obtain ⟨t, π, ht⟩ := mono_dec H
  have w1 : mS (dg t) * (p * g * q) ∈ Kv n v := mem_integralSp_iff.2 fun a b => by
    by_cases e : b = π a
    · rcases (ht a).1 with x | x <;> simp [e, x]
    · simp [(ht a).2 b e]
  have e : mS (dg t) * wSp n _ * mS (dg t) = wSp n (Fv F v) := Subtype.ext (by
    simp only [mul_val, siegelLevi_val, wSp_val, ← diagonalGL_inv₃, diagonalGL_val, fromBlocks_multiply]
    simp [← diagonal_neg])
  generalize hw : mS (dg t) * (p * g * q) = w at w1
  refine ⟨q * w⁻¹ * wSp n _ * p, mul_mem (mul_mem (mul_mem q1 (inv_mem w1)) weylElement_mem_integralSp) p1,
    q * w⁻¹ * (wSp n _)⁻¹ * p, mul_mem (mul_mem (mul_mem q1 (inv_mem w1)) (inv_mem weylElement_mem_integralSp)) p1, ?_⟩
  have e1 : g = p⁻¹ * (mS (dg t))⁻¹ * w * q⁻¹ := by rw [← hw]; group
  have e2 : wSp n _ * (mS (dg t))⁻¹ = mS (dg t) * wSp n (Fv F v) := by rw [mul_inv_eq_iff_eq_mul, e]
  calc g⁻¹ = q * w⁻¹ * (mS (dg t) * wSp n _) * (wSp n _)⁻¹ * p := by rw [e1]; group
    _ = _ := by rw [← e2, e1]; group
theorem inSph {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} (ψ : GlobalAddCharacter F S0) (n : ℕ) :
    InSph ψ n := by
  intro v 𝒲 h W m W' m' a b
  obtain ⟨c, hc⟩ := sph_line isOpen_Kv inv_mem_integralSp_doubleCoset h.1 m m' (fun e => by simpa [e] using a.1) a.2 b.2
  have := congrFun hc 1
  rw [b.1, Pi.smul_apply, a.1, smul_eq_mul, mul_one] at this
  rw [hc, ← this, one_smul]
end WhittakerFunctionals
