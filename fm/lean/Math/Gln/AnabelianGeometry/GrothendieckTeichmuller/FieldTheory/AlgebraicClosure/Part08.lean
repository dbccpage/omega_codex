import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem isPrimitiveRoot_ex_one_div {N : ℕ} (h : 0 < N) : IsPrimitiveRoot (ex (1 / N)) N := by
  have := Complex.isPrimitiveRoot_exp N h.ne'
  have e : ex (1 / N) = Complex.exp (2 * Real.pi * Complex.I / N) := by
    unfold ex; congr 1; push_cast; ring
  rwa [e]

private theorem map_pow_succ_of_Hm {j : Qb →+* ℂ} {L : RatFuncClosure₂ → ℂ} (h : IsRingMapOverConstants j L) {u : RatFuncClosure₂} (hu : u ∈ IntegralOverRatPolynomial) (n : ℕ) :
    L (u ^ (n + 1)) = L u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : u ^ (n + 1) ∈ IntegralOverRatPolynomial := IsIntegral.pow hu _
    rw [pow_succ u, (h.2 _ hn _ hu).2, ih, ← pow_succ]

private theorem exists_conj_loop_generates_image_Dec (hINV : GaloisAlgebraFact9) (hPWA : GaloisAlgebraFact6) (hPWE : GaloisTopologyFact2) (hROT : RotationIsCuspLoopPower) (hAV : AV)
    (hTRN : GaloisAlgebraStatementA) (h1 : CoverClassFact1) (h2 : CoverClassFact2) (h3 : CoverClassFact3) (h4 : CoverClassFact4)
    (j : Qb →+* ℂ) (J : RatFuncClosure₂ →+* ℂ) (L : RatFuncClosure₂ → ℂ) (S : Set ℂ) (x : Lf S) (π : GeometricGaloisGroup₂ →ₜ* G (Lf S))
    (b : Qb) (z : Lf S) (γ : Path z z) (hJ : IsRingMapOverConstants j J) (hL : IsRingMapOverConstants j L) (hπ : IsPi J x π)
    (hb : L tt = j b) (hγ : Circ (j b) γ)
    (Γ : Type) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (ρ : G (Lf S) →ₜ* Γ) :
    ∃ ε ∈ P z x, (∀ a ∈ Dec L, ∃ k : ℕ, ρ (π a) = ρ (ε * cls γ ^ k * ε⁻¹)) ∧
      ∃ a ∈ Dec L, ρ (π a) = ρ (ε * cls γ * ε⁻¹) := by
  obtain ⟨N, hN, hΓ⟩ : ∃ N : ℕ, 0 < N ∧ ∀ a : Γ, a ^ N = 1 :=
    ⟨Nat.card Γ, Nat.card_pos, fun _ => pow_card_eq_one'⟩
  obtain ⟨hS, hx, hact⟩ := hπ
  obtain ⟨av1, av2, av3, -, av5, av6, -, av8⟩ := hAV
  obtain ⟨T, T0, w, i, o, -, -, hR⟩ := hPWE S (j b) N hS.1 hγ.1 hN
  obtain ⟨R1, pw1⟩ := hR 1
  obtain ⟨hT, hT0, hζ⟩ := hPWA _ _ _ _ _ _ _ _ _ _ pw1 hS.2
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (tt - (b : RatFuncClosure₂)) hN
  have hu' : (b : RatFuncClosure₂) + u ^ N = tt := by rw [hu]; ring
  have hpar : Par u := av5 (X ^ N + C b) u (by rwa [natDegree_X_pow_add_C]) (by
    rw [map_add, map_pow, aeval_X, aeval_C, add_comm]; exact hu')
  have huR : u ∈ IntegralOverRatPolynomial := (hpar u).2
    (isIntegral_algebraMap (x := (⟨u, Algebra.self_mem_adjoin_singleton ℚ u⟩ :
      Algebra.adjoin ℚ {u})))
  have hJu : j b + J u ^ N = x.1 := by rw [hx, ← hu', map_add, map_pow, hJ.1]
  have hJ0 : J u ≠ 0 := fun h => (av8 J u hpar).1 (h ▸ kk.zero_mem)
  have hLu : L u = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hn : u ^ (n + 1) ∈ IntegralOverRatPolynomial := IsIntegral.pow huR _
    rw [← hu', (hL.2 _ (av2 b) _ hn).1, hL.1, map_pow_succ_of_Hm hL huR] at hb
    exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 (add_eq_left.1 hb)
  have hau : ∀ a : GeometricGaloisGroup₂, J (a.1 u) ^ N = J u ^ N := fun a => by
    have ht : a.1 tt = tt := a.1.commutes _
    have hc : a.1 (b : RatFuncClosure₂) = b := a.2 b
    rw [← map_pow, ← map_pow, ← map_pow, hu, map_sub, ht, hc]
  have hmem : ∀ c : ℂ, c ^ N = J u ^ N → c ∉ T := fun c hc h => by
    rw [pw1.hT] at h
    have h' : j b + c ^ N ∈ S := h
    rw [hc, hJu] at h'
    exact x.2 h'
  let v : Lf T := ⟨J u, hmem _ rfl⟩
  have hwv : w v = x := Subtype.ext (by rw [pw1.hw]; exact hJu)
  obtain ⟨d, hd⟩ := h1 j J L u T0 (i v) o hT0.1 hJ hL hpar (pw1.hi v) (by rw [pw1.ho, hLu])
  obtain ⟨ε, hε, hrot⟩ := hROT S T T0 (j b) N w i o z γ hγ (hR 0) v d⁻¹ (P.inv hd.1)
  have hX : ∀ n m : ℕ, (X ^ n : ℂ[X]).coeff m ∈ kk := fun n m => by
    rw [coeff_X_pow]; split_ifs
    · exact kk.one_mem
    · exact kk.zero_mem
  have core : ∀ a ∈ Dec L, ∀ k : ℕ, J (a.1 u) = ex (1 / N) ^ k * J u →
      ρ (π a) = ρ (ε * cls γ ^ k * ε⁻¹) := by
    intro a ha k hk
    obtain ⟨R, pw⟩ := hR k
    have hζk := (hPWA _ _ _ _ _ _ _ _ _ _ pw hS.2).2.2
    let v' : Lf T := ⟨J (a.1 u), hmem _ (hau a)⟩
    have hwv' : w v' = x := Subtype.ext (by
      rw [pw1.hw]; change j b + J (a.1 u) ^ N = _; rw [hau, hJu])
    have hiv : i v' = R (i v) := Subtype.ext (by rw [pw.hR, pw.hi, pw.hi]; exact hk)
    have hRo : R o = o := Subtype.ext (by rw [pw.hR, pw.ho, mul_zero])
    have hJa : IsRingMapOverConstants j (fun y => J (a.1 y)) := ⟨fun c => by
      have hc : a.1 (c : RatFuncClosure₂) = c := a.2 c
      simp only [hc, hJ.1], fun p _ q _ => by simp only [map_add, map_mul, and_self]⟩
    obtain ⟨α, hα⟩ := h1 j J _ u T v v' hT.1 hJ hJa hpar rfl rfl
    have A1 := h4 _ _ _ _ _ _ _ (C (j b) + X ^ N) w (fun m => by
      rw [coeff_add]
      refine kk.add_mem ?_ (hX _ _)
      rw [coeff_C]; split_ifs
      · exact hS.2 hγ.1
      · exact kk.zero_mem) (fun y => by rw [pw.hw]; simp) hα
    rw [hwv, hwv'] at A1
    have e1 : profinitePathMap w α = π a := h2 J _ tt S x x _ _ hS av1 hx A1 (hact a)
    have A2 := h4 _ _ _ _ _ _ _ (X ^ 1) i (hX 1) (fun y => by rw [pw.hi]; simp) hα
    have A3 := h4 _ _ _ _ _ _ _ (C (ex (1 / N) ^ k) * X ^ 1) R (fun m => by
      rw [coeff_C_mul]; exact kk.mul_mem hζk (hX _ _))
      (fun y => by rw [pw.hR, eval_mul, eval_C, pow_one, eval_X]) hd
    rw [← hiv, hRo] at A3
    have A4 := (hINV _ _ _ _ _ _ ((hINV _ _ _ _ _ _ A3).1 a.1)).2 L (fun y hy => (ha y hy).symm)
    have e2 : profinitePathMap R d * profinitePathMap i α = d :=
      h2 J L u T0 _ _ _ _ hT0 hpar (pw.hi v) (h3 _ _ _ _ _ _ _ _ _ A2 A4) hd
    rw [← e1]
    refine hrot k R pw v' hiv α hα.1 ?_ Γ ρ hΓ
    rw [map_inv, inv_inv, eq_inv_mul_iff_mul_eq, e2]
  refine ⟨ε, hwv ▸ hε, fun a ha => ?_, ?_⟩
  · haveI : NeZero N := ⟨hN.ne'⟩
    obtain ⟨k, -, hk⟩ := (isPrimitiveRoot_ex_one_div hN).eq_pow_of_pow_eq_one (ξ := J (a.1 u) / J u)
      (by rw [div_pow, hau, div_self (pow_ne_zero _ hJ0)])
    exact ⟨k, core a ha k (by rw [hk, div_mul_cancel₀ _ hJ0])⟩
  · have hζ' : ex (1 / N) ^ 1 ∈ Set.range j := by rw [(av6 j).1]; exact hζ
    obtain ⟨c, hc⟩ := hζ'
    have hcN : c ^ N = 1 := j.injective (by
      rw [map_pow, hc, pow_one, (isPrimitiveRoot_ex_one_div hN).pow_eq_one, map_one])
    obtain ⟨a, ha, e⟩ := hTRN.2.2 j L b N u c hL hb hN hu' hcN
    refine ⟨a, ha, ?_⟩
    have := core a ha 1 (by rw [e, map_mul, hJ.1, hc])
    rwa [pow_one] at this

theorem lIN_holds : lIN := by
  intro hINV hPWA hPWE hROT hLIM hX1 hAV hTRN h1 h2 h3 h4 j J L S x π b z γ hJ hL hπ hb hγ
  haveI := hTRN.1
  have hD : IsClosed (π '' Dec L) := ((hTRN.2.1 L).isCompact.image π.continuous).isClosed
  have hX := fun g c m => hX1.2 (G (Lf S)) (G (Lf S)) (ContinuousMonoidHom.id _) g c m
  have hr := fun g => (hX g 1 1).2.2.2.2
  obtain ⟨ε, hε, h⟩ := hLIM (G (Lf S)) (G (Lf S)) (Option (Dec L)) (P z x)
    (fun k ε => k.elim (ε * cls γ * ε⁻¹) (fun a => ε⁻¹ * π a.1 * ε))
    (fun k => k.elim (π '' Dec L) (fun _ => Set.range (zp (cls γ)))) (P.compact z x)
    (by
      rintro (_ | a)
      · exact (continuous_id.mul continuous_const).mul continuous_inv
      · exact (continuous_inv.mul continuous_const).mul continuous_id)
    (by
      rintro (_ | a)
      · exact hD
      · change IsClosed (Set.range (zp (cls γ)))
        rw [hr]; exact isClosed_closure)
    (by
      intro Γ _ _ _ _ ρ
      obtain ⟨ε, hε, p, a, ha, q⟩ := exists_conj_loop_generates_image_Dec hINV hPWA hPWE hROT hAV hTRN h1 h2 h3 h4
        j J L S x π b z γ hJ hL hπ hb hγ Γ ρ
      refine ⟨ε, hε, ?_⟩
      rintro (_ | c)
      · exact ⟨π a, ⟨a, ha, rfl⟩, q⟩
      · obtain ⟨k, hk⟩ := p c.1 c.2
        refine ⟨cls γ ^ k, ?_, ?_⟩
        · change _ ∈ Set.range (zp (cls γ))
          rw [hr]; exact subset_closure ⟨k, rfl⟩
        · change _ = ρ (ε⁻¹ * π c.1 * ε)
          rw [map_mul, map_mul, hk, ← map_mul, ← map_mul]
          congr 1; group)
  refine ⟨ε, hε, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨m, hm⟩ := h (some ⟨a, ha⟩)
    have hm' : zp (cls γ) m = ε⁻¹ * π a * ε := hm
    exact ⟨m, by rw [(hX _ _ _).2.1, hm']; group⟩
  · obtain ⟨a, ha, e⟩ := h none
    have e' : π a = ε * cls γ * ε⁻¹ := e
    rw [hr, ← e']
    refine closure_minimal ?_ hD
    rintro _ ⟨k, rfl⟩
    refine ⟨a ^ k, ?_, map_pow _ _ _⟩
    induction k with
    | zero => intro y _; rw [pow_zero]; rfl
    | succ k ih =>
      intro y hy
      rw [pow_succ]
      exact (ih _ (hAV.2.2.1 a.1 y hy)).trans (ha y hy)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
