import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ReadingAtLargePrimes
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.ZeroCount
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.RankAtMostPrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open U
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {ι κ : ExponentialSizeIndexSets c.b} {σ : Type} [Fintype σ]
theorem hatI_mk {p : ℕ → Nat.Primes} {w} {𝓘 : ℕ → Finset Name} {V : IntegerVariableFamily ι σ} (h : ∀ᶠ y in ae ι, ∃ E : σ → NameSampleSpace → ZMod ((p y.1).1 ^ w),
    JetTheory.Indep (fun ω α => E α ω) (JetTheory.CoordinateRestriction₂ (𝓘 y.1)) ∧ Hat (c.lg y.1) E (V y.1 y.2)) : ∃ E, HatI p w 𝓘 V E := by
  have : ∀ j s, ∃ E : σ → NameSampleSpace → ZMod ((p j).1 ^ w), (JointlyUniform E ∧ JetTheory.Indep (fun ω α => E α ω) (JetTheory.CoordinateRestriction₂ (𝓘 j))) ∧ ((∃ E : σ → NameSampleSpace → ZMod ((p j).1 ^ w),
      JetTheory.Indep (fun ω α => E α ω) (JetTheory.CoordinateRestriction₂ (𝓘 j)) ∧ Hat (c.lg j) E (V j s)) → Hat (c.lg j) E (V j s)) := fun j s => by
    by_cases e : ∃ E : σ → NameSampleSpace → ZMod ((p j).1 ^ w), JetTheory.Indep (fun ω α => E α ω) (JetTheory.CoordinateRestriction₂ (𝓘 j)) ∧ Hat (c.lg j) E (V j s)
    · exact e.imp fun _ a => ⟨⟨a.2.1, a.1⟩, fun _ => a.2⟩
    · obtain ⟨E, u⟩ := JetTheory.exists_indep (σ → ZMod ((p j).1 ^ w)) (Z := JetTheory.CoordinateRestriction₂ (𝓘 j)) ⟨_, JetTheory.FiniteVariables.dependsOn_coordinateRestriction₃ _⟩
      exact ⟨fun α ω => E ω α, u, fun a => absurd a e⟩
  choose E u a using this
  exact ⟨E, u, (Eventually.mono h fun _ => a _ _ : ∀ᶠ y in ae ι, Hat (c.lg y.1) (E y.1 y.2) (V y.1 y.2))⟩
abbrev cn' (c : Rc A 𝕂 k ℛ 𝒞) (j : ℕ) (s : c.Co j) : Name := nm (c.μ s.1 j) (c.nc j s)
theorem registerIndexMap_injective {j} : Function.Injective (c.cn' j) := fun _ _ e => (c.nc j).injective (congrArg Prod.snd e)
theorem ξ_dep {j s} {I : Finset Name} (h : c.cn' j s ∈ I) : DependsOn (c.ξ j s) (I : Set Name) := fun _ _ e =>
  congrArg (fun x : ZMod _ => (x.val : ℤ)) (JetTheory.Vars.dependsOn_coord _ _ fun y m => e y (by rw [Finset.mem_singleton.1 m]; exact h))
theorem cast_ne {p a b : ℕ} (h : a < p) (l : b < a) : (a : ZMod p) ≠ b := fun e => by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (l.trans h)] at e; omega
theorem jointHatScale_ll_tau (c : Rc A 𝕂 k ℛ 𝒞) : IsSmallAgainst c.UU (fun j => card (c.LevelEntryIndex j) * (2 * k)) c.τ :=
  ((c.J_τ' 2).const (card ℛ * card 𝒞 * (2 * k))).mono (.of_forall fun j => by simp; exact le_of_eq (by ring)) (.of_forall fun _ => le_rfl)
set_option maxHeartbeats 800000 in
theorem hatS {v : Win c.F} (hv : c.WindowInRange v) : HatS v := by
  intro σ _ p w I dg ε f 𝓘 ⟨b, I₀, adm⟩ ind h
  refine hatI_mk (ae_iff.2 (ExponentialSizeIndexSets.Lil.iff.2 fun η e => ?_))
  have Nk := c.jointHatScale_ll_tau.trans (by simpa using c.τ_sc 1 (i := 2) (by first | omega | (have := c.lam_ge; omega)))
  filter_upwards [adm, ind, h, hv.wt, hv.eventually_windowPower_bounds₂ (2 * k - 1), c.J_top.eventually_ge_atTop (I + I₀ + card σ), Nk.lt, Nk.real ((card σ + η) / η),
    (c.sc_Q 0 (r := 0) (i := 2) (by first | omega | (have := c.lam_ge; omega)) (by have := c.E_pos; omega)).lt, μ_LP.mono fun _ h => h c.ne.some, (c.τ_Q 4).le (32 * (card σ + 1)), c.eventually_logScale_le₂, c.tau_le_log_and_log_lt_tau_add_one, c.τ_pos]
    with j ⟨𝓘₀, d₀, n₀⟩ ind ⟨pw₁, pl, nI⟩ wt pq J N N' kQ μ τQ lg τl τ0
  let col : σ ↪ c.Co j := ⟨fun γ => (c.ne.some, ⟨I + I₀ + equivFin σ γ, by have := (equivFin σ γ).2; omega⟩), fun _ _ e =>
    (equivFin σ).injective (Fin.ext (Nat.add_left_cancel (congrArg (fun s => (s.2 : ℕ)) e)))⟩
  obtain ⟨g, g0, gd, ge⟩ := det_poly ind col fun α γ => b j α (col γ)
  rw [pow_zero, pow_zero, mul_one, mul_one] at kQ
  have k0 := c.pos
  have Λ := c.lam_ge
  have τ4 : 1 ≤ c.τ j ^ 4 := Nat.one_le_pow _ _ τ0
  have Q2 : 32 ≤ c.Q j := by nlinarith
  have QL : c.Q j ≤ c.LP 1 j := Nat.le_self_pow (by first | omega | (have := c.lam_ge; omega)) _
  have z := ncard_zeros_weightedMonomials_le wt.2 N.le (fun y a => ((a / if dg then pw v (2 * k - 1 - y.2) j else 1 : ℕ) : ZMod (p j).1)) g0 fun y r rl i il i' l => by
    have q0 : 0 < (v j).p.1 ^ (2 * k - 1 - y.2) := by omega
    cases dg
    · simp only [Bool.false_eq_true, if_false, Nat.div_one] at pl ⊢
      refine cast_ne (lt_of_lt_of_le ?_ pl) (by nlinarith)
      have a : (v j).p.1 ^ (2 * k - 1 - y.2) ≤ c.Q j ^ (2 * k - 1 + 1) := (Nat.pow_le_pow_right (v j).p.2.pos (by first | omega | (have := c.lam_ge; omega))).trans pq.2.2
      have a' : c.Q j ^ (2 * k - 1 + 1) * c.Q j ≤ c.LP 1 j := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by first | omega | (have := c.lam_ge; omega)) (by first | omega | (have := c.lam_ge; omega))
      nlinarith [Nat.mul_le_mul a (show i + 1 ≤ c.Q j by omega)]
    · simp only [if_true, pw, Nat.mul_add_div q0, Nat.div_eq_of_lt rl, add_zero] at pl ⊢
      exact cast_ne (by first | omega | (have := c.lam_ge; omega)) l
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  refine (Nat.cast_le.2 (Set.ncard_le_ncard (t := {s : (WindowMonomialIndex v).ι j | MvPolynomial.eval (fun y => ((s.1 y / if dg then pw v (2 * k - 1 - y.2) j else 1 : ℕ) :
    ZMod (p j).1)) g = 0}) fun s => not_imp_comm.1 fun u => ?_)).trans ?_
  · let M : σ → c.Co j → ℤ := fun α y => ∑ r, ε j α r * (s.1 ((r.1, y), r.2) / if dg then pw v (2 * k - 1 - r.2) j else 1 : ℕ) + b j α y
    have μ' : c.LP 1 j * c.LP 1 j ≤ c.μ c.ne.some j := le_trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by first | omega | (have := c.lam_ge; omega)) (by first | omega | (have := c.lam_ge; omega))) μ.1
    have d : ∀ α, DependsOn (fun ω => ∑ y ∈ (Finset.univ.map col)ᶜ, M α y * c.ξ j y ω + (f j α - c.lin j (b j α)) ω)
        ((𝓘 j ∪ (𝓘₀ ∪ (Finset.univ.map col)ᶜ.image (c.cn' j)) : Finset Name) : Set Name) := fun α _ _ e => congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun y m => congrArg _ (ξ_dep (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) e))
      (d₀ α fun y m => e y (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
    obtain ⟨E, a, i, r⟩ := hat_lin (β := fun γ => c.μ (col γ).1 j) (l := fun γ => c.nc j (col γ)) (m := (p j).1 ^ w) (M := .of fun α γ => M α (col γ))
      (fun _ => ⟨(pw₁.trans (Nat.mul_le_mul_right _ (by first | omega | (have := c.lam_ge; omega)))).trans μ', (show 2 ≤ c.LP 1 j by omega).trans ((Nat.le_mul_self _).trans μ')⟩) (registerIndexMap_injective.comp col.injective) (fun γ m => by
        rcases Finset.mem_union.1 m with m | m
        · exact nI (col γ) (Nat.le_add_right_of_le (Nat.le_add_right _ _)) m
        rcases Finset.mem_union.1 m with m | m
        · exact n₀ (col γ) (Nat.le_add_right_of_le (Nat.le_add_left _ _)) m
        · obtain ⟨y, m, e⟩ := Finset.mem_image.1 m
          exact Finset.mem_compl.1 m (registerIndexMap_injective e ▸ Finset.mem_map_of_mem _ (Finset.mem_univ γ))) d (by
        rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
        refine .pow_left ((Nat.prime_iff_prime_int.1 (p j).2).irreducible.coprime_iff_not_dvd.2 fun z => u ?_)
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at z
        refine (ge _).trans (Eq.trans ?_ (((Int.castRingHom (ZMod (p j).1)).map_det _).symm.trans z))
        exact congrArg _ (Matrix.ext fun α γ => by simp only [M, of_apply, RingHom.mapMatrix_apply, map_apply, eq_intCast, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]))
    have ev : ∀ α, gf v dg j s (ε j α) + f j α = fun ω => ∑ γ, M α (col γ) * c.ξ j (col γ) ω +
        (∑ y ∈ (Finset.univ.map col)ᶜ, M α y * c.ξ j y ω + (f j α - c.lin j (b j α)) ω) := fun α => funext fun ω => by
      rw [← add_assoc, ← Finset.sum_map Finset.univ col fun y => M α y * c.ξ j y ω, Finset.sum_add_sum_compl]
      simp only [M, gf, lin, Pi.add_apply, Pi.sub_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [← Fintype.sum_prod_type_right' fun (r : c.LevelRowIndex j × Fin (2 * k)) (y : c.Co j) => _, ← ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc (c.LevelRowIndex j) (c.Co j) (Fin (2 * k))).symm)).sum_comp]
      exact (congrArg _ (by ring)).trans (add_assoc _ _ _).symm
    refine ⟨E, i.mono (fun _ _ e => e) fun _ _ e => funext fun y => congrFun e ⟨y.1, Finset.mem_union_left _ y.2⟩, a, fun α => ?_⟩
    beta_reduce
    rw [ev]
    refine ⟨JetTheory.Vars.loc₂ (Loc.pi fun γ => loc_iv _ _) ⟨_, d α⟩ fun (u : σ → ℤ) y => ∑ γ, M α (col γ) * u γ + y, (r α).trans ?_⟩
    have t0 : 0 < c.lg j := (Nat.cast_pos.2 τ0).trans_le τl.1
    have t4 := pow_le_pow_left₀ t0.le lg 4
    have a₁ : card σ * (p j).1 ^ w * (16 * c.τ j ^ 4) ≤ c.μ c.ne.some j := le_trans (by nlinarith [Nat.mul_le_mul pw₁ (τQ.trans QL)]) μ'
    change ∑ _γ : σ, (_ / c.μ c.ne.some j : ℝ) ≤ _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, inv_pow, ← one_div, div_le_div_iff₀ (Nat.cast_pos.2 (c.μ_pos _ _)) (by positivity), one_mul]
    refine le_trans ?_ (Nat.cast_le.2 a₁)
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have z := z.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gd))
    rw [div_mul_eq_mul_div, div_le_iff₀ e] at N'
    generalize card (c.LevelEntryIndex j) * (2 * k) = N₀, Set.ncard _ = B, card ((WindowMonomialIndex v).ι j) = t at *
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt N
    rw [hd, add_assoc, Nat.add_sub_cancel_left] at z
    rw [hd] at N'
    rify at z
    push_cast at N'
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < d + 1 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right N' (Nat.cast_nonneg t)]
theorem ndvd {D : ℕ → ℤ} (C : ℕ) (h : ∀ᶠ j in c.UU, D j ≠ 0 ∧ |D j| ≤ c.Q j ^ C) : ∀ᶠ P in c.mostP, ∀ᶠ j in c.UU, (D j : ZMod (P j).p.1) ≠ 0 := by
  refine (Eventually.filter_mono leP (most_rank (fun j => .of fun _ _ : Unit => (D j : 𝓞 (c.F.L j))) _ 1 (fun _ => one_pos) C (h.mono fun j h =>
    ⟨fun _ => C * c.Q j, 0, fun _ => by positivity, fun _ => le_rfl, fun _ _ s => ?_, ?_⟩))).mono fun P t => ?_
  · refine (congrArg norm (map_intCast (s.comp (algebraMap (𝓞 (c.F.L j)) (c.F.L j))) (D j))).trans_le ?_
    beta_reduce
    rw [Complex.norm_intCast, Pi.zero_apply, add_zero, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast h.2) (pow_le_pow_left₀ (Nat.cast_nonneg (c.Q j)) (by linarith [Real.add_one_le_exp (c.Q j)]) C)
  · have : (c.Q j : ℝ) ≤ c.hb (c.Q · ^ (2 * k + 1)) j := le_max_of_le_right (Nat.cast_le.2 (Nat.le_self_pow (by first | omega | (have := c.lam_ge; omega)) _))
    simpa using mul_le_mul_of_nonneg_left this C.cast_nonneg
  filter_upwards [h, t.eventually (gt_mem_nhds one_pos)] with j h t z
  obtain ⟨a, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z
  have p : (P j).ρ (P j).p.1 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (P j).mem
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (by simpa using h.1)), show Matrix.map (.of fun _ _ : Unit => (D j : 𝓞 (c.F.L j))) (P j).ρ = 0 from
    Matrix.ext fun _ _ => by rw [map_apply, of_apply, e, Int.cast_mul, map_mul, Int.cast_natCast, p, zero_mul, Matrix.zero_apply], rank_zero] at t
  simp at t
theorem indP {τ : ℕ → Type} [∀ j, Fintype (τ j)] {e : ∀ j, σ → τ j → ℤ} (C : ℕ)
    (h : ∀ᶠ j in c.UU, LinearIndependent ℤ (e j) ∧ card (τ j) ≤ c.Q j ∧ ∀ α y, |e j α y| ≤ c.Q j ^ C) : ∀ᶠ P in c.mostP, Ind (c := c) (pp P) e := by
  refine (ndvd (D := fun j => (of (e j) * (of (e j))ᵀ).det) (1 + (1 + (C + C)) * card σ) ?_).mono fun P t => t.mono fun j z => ?_
  · filter_upwards [h, c.Q_top.eventually_ge_atTop (card σ).factorial] with j ⟨i, l, b⟩ q
    refine ⟨fun z => ?_, (det_le (abv := .abs) (x := (c.Q j : ℤ) ^ (1 + (C + C))) fun α γ => ?_).trans ?_⟩
    · obtain ⟨u, u0, z⟩ := exists_vecMul_eq_zero_iff.2 z
      refine u0 (vecMul_injective_iff.2 (show LinearIndependent ℤ (of (e j)).row from i) ((dotProduct_self_eq_zero.1 ?_).trans (zero_vecMul _).symm))
      change u ᵥ* of (e j) ⬝ᵥ u ᵥ* of (e j) = 0
      nth_rw 2 [← mulVec_transpose]
      rw [dotProduct_mulVec, vecMul_vecMul, z, zero_dotProduct]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (c.Q j ^ C * c.Q j ^ C : ℤ) fun y _ =>
        (abs_mul _ _).trans_le (mul_le_mul (b α y) (b γ y) (abs_nonneg _) (by positivity))).trans ?_)
      rw [pow_add, pow_add, pow_one, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity)
    · rw [pow_add _ 1 (_ * _), pow_one, pow_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (by positivity)
  · let B : Matrix σ (τ j) (ZMod (P j).p.1) := (of (e j)).map (Int.castRingHom (ZMod (P j).p.1))
    have u : IsUnit (B * Bᵀ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun y => z (((Int.castRingHom (ZMod (P j).p.1)).map_det _).trans
      ((congrArg det Matrix.map_mul).trans y)))
    exact vecMul_injective_iff.1 (show Function.Injective B.vecMul from fun a a' y => vecMul_injective_of_isUnit u
      ((vecMul_vecMul _ _ _).symm.trans ((congrArg (· ᵥ* Bᵀ) y).trans (vecMul_vecMul _ _ _))))
end Rc
theorem rHat : PartsDef29 := fun _ _ _ => Rc.hatS

end TranscendenceDegreeOne.E
