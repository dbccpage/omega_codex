import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SmallDiscValues
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.FrameCocycle
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogenySpecialisation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.ChowMembership

open Matrix Filter Complex
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw C
namespace W
variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] [Fact l.Prime] {Φ : Raw K₀ n g} {Z : Lin n g} {c} {z : Fin n → ℂ}
  (h : LG.Std Φ K₀ l)
include h

theorem admissible_of_mem_level_ring {io : ℂ →+* ℂ_[p]} (hz : G0 Φ io z) {ν} {G : Fn n} (hG : (fun τ : Φ.T => G τ) ∈ LG.LevelRing Φ K₀ (l ^ ν)) : G ∈ Φ.SlowGrowthSubring io z := by
  obtain ⟨X, e⟩ := tow_gen h ν
  rw [← e] at hG
  refine mem_admissible_iff.2 ⟨h.fam.mem_analyticSubring_of_analyticAt hz.1 ((X.an _ hG z hz.1).congr (extendZero_eventuallyEq_of_eq h.fam.dom.1 (fun _ => rfl) hz.1)), polynomialGrowth_of_mem_integralSeries fun d => ?_⟩
  have := X.tay_int ((io.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz.1⟩)).comp X.S.subtype) h (fun f => hz.int h (X.int _ f.2)) ⟨_, hG⟩ d
  change ‖io (((∏ i, (d i).factorial : ℕ) : ℂ) * _) / _‖ ≤ 1 at this
  rwa [map_mul, map_natCast, mul_div_cancel_left₀ _ (multiFactorial_ne_zero d), ser_res h.fam G hz.1] at this

theorem alg_of (hz : z ∈ Φ.T) (hy : ∀ i, Φ.y z i ∈ Qb) : Alg Φ z := by
  have := h.fin
  obtain ⟨A, -, -, mo, -, e⟩ := h.fam.etale
  have i1 : ∀ u ∈ K₀, u ∈ Qb := fun u hu => mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨u, hu⟩ : K₀)).map K₀.val)
  have i2 : IsIntegral Qb (Φ.a z) := ⟨A.map ((MvPolynomial.aeval (Φ.y z)).toRingHom.codRestrict Qb
    (LevelRing.Z.aeval_mem Qb (fun r => i1 _ (mem_field_of_mem_localizedIntegers₂ r.2)) hy)), mo.map _, by rw [Polynomial.eval₂_map]; exact e z hz⟩
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert (Φ.a z) (Set.range (Φ.y z)))) := by
    have : Finite (insert (Φ.a z) (Set.range (Φ.y z)) : Set ℂ) := (Set.finite_range _).insert _
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact isIntegral_trans (A := Qb) _ i2
    · exact mem_algebraicClosure_iff'.1 (hy i)
  exact ⟨hz, IntermediateField.finiteDimensional_sup _ _⟩

theorem point (hS : Std Φ Z c) (io : ℂ ≃+* ℂ_[p]) (hz : G0 Φ io.toRingHom z) {x} (hx : Φ.Near io.toRingHom z x) :
    ∃ s, MemDiscOf Φ K₀ io.toRingHom s z ∧ x = io.toRingHom ∘ Φ.y s := by
  obtain ⟨ψ, a⟩ := exists_evalHom_regular h hz hx
  obtain ⟨s, e⟩ := hS.full (io.symm.toRingHom.comp ψ) fun f c _ k => io.symm_apply_eq.2 (by
    rw [(a f).1, k]; exact val_cst h.fam _ hz.1 x c)
  have e : ∀ f, ψ f = io.toRingHom (f.1 s) := fun f => io.symm_apply_eq.1 (e f)
  exact ⟨s, ⟨s.2, fun G k => e ⟨_, k⟩ ▸ (a ⟨_, k⟩).2.1⟩,
    funext fun i => (value_extendZero_coordinate h.fam _ hz.1 x i).symm.trans ((a ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩).1.symm.trans (e _))⟩

theorem back (io : ℂ ≃+* ℂ_[p]) {s} (hs : G0 Φ io.toRingHom s) {γ : Mx g ℤ_[l]} (t : Tr Φ io.toRingHom z s γ) :
    (∀ G : Fn n, (fun τ : Φ.T => G τ) ∈ RegK Φ K₀ → io.symm (Φ.val io.toRingHom z (io.toRingHom ∘ Φ.y s) G) = G s) ∧
    Φ.Sends (fun G => io.symm (Φ.val io.toRingHom z (io.toRingHom ∘ Φ.y s) G)) (· s) γ := by
  refine ⟨fun G k => io.symm_apply_eq.2 ?_, fun a m m' k => ?_⟩
  · rw [same_val h hs (cl_of_tr h hs t) near_self G k, val_self h hs.1]; rfl
  · obtain ⟨c, e⟩ := t.2.2.2 a m m' k
    exact ⟨io.symm c, fun i => io.symm_apply_eq.2 ((e i).trans (by simp))⟩

theorem one (hW : P.LemW) (hS : Std Φ Z 0) (io : ℂ ≃+* ℂ_[p]) {w} (hw : w ∈ Φ.T) (hg : Φ.Good io.toRingHom w) {γ : Mx g ℤ_[l]} {T}
    (L : Lift Φ io.toRingHom w γ T) : ∀ᶠ x in nhds (io.toRingHom ∘ Φ.y w), ∀ s γ₀, x = io.toRingHom ∘ Φ.y s → Tr Φ io.toRingHom s w γ₀ → ∃ γ' T',
      Lift Φ io.toRingHom s γ' T' ∧ γ * γ₀ = γ₀ * γ' ∧ T * Jm Φ io.toRingHom s (io ∘ Φ.y w) = Jm Φ io.toRingHom s (io ∘ Φ.y w) * T' := by
  have f := h.fam
  have leg := fun y hy => ((preRow K₀ n g Φ Z 0 l hS f).1.dom.2.2 y hy).2
  obtain ⟨w', φ, μ, δ, lμ, hφ, ho, tw, nw, rfl, rfl⟩ := L
  have μ0 : μ ≠ 0 := by rintro rfl; exact lμ (dvd_zero l)
  have hg' := (tr_good h leg hw hg tw).1
  have gw := g0 hw hg
  have gw' := g0 tw.1 hg'
  obtain ⟨ν, Δ, mΔ, Δ0, hW⟩ := hW K₀ n g Φ Z 0 l hS f w hw μ μ0
  have r1 : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ p1 two_ne_zero)
  have r0 : 0 < ((p : ℝ) ^ 2)⁻¹ := inv_pos.2 (pow_pos (one_pos.trans p1) 2)
  filter_upwards [family f hS hw tw.1 hg hg' μ0 hφ ho (admissible_of_mem_level_ring h gw mΔ) Δ0 r0 r1, Metric.closedBall_mem_nhds _ r0]
  rintro _ ⟨x', τ, τ', B, ψ, nx, hτ, v, v', iΔ, iP⟩ ns s γ₀ rfl t0
  have nx' : Φ.Near io.toRingHom w' x' := fun i => (nx i).trans_lt r1
  obtain ⟨s', c', rfl⟩ := point h hS io gw' nx'
  have hs := (tr_good h leg hw hg t0).1
  have gs := g0 t0.1 hs
  have c := cl_of_tr h gw t0
  obtain ⟨γ₁, t1⟩ := tr_of_cl h gs (c.symm hw)
  obtain ⟨γ₂, t2⟩ := tr_of_cl h (c'.g0 gw') (c'.symm tw.1)
  obtain ⟨γ₃, t3⟩ := tr_of_cl h gs ((c'.trans (cl_of_tr h gw tw)).trans (c.symm hw))
  have e1 := tr_uniq h gs (tr_one h t0.1) (tr_mul h gs t0 t1)
  have e2 := tr_uniq h gw (tr_mul h gw (tr_mul h gs t2 t3) t0) tw
  have j1 := (padic_period_map_transport_cocycle h leg t0.1 hs t0 t1).symm.trans (frameMatrix_self h t0.1)
  have j2 := padic_period_map_transport_cocycle h leg hw hg (tr_mul h gs t2 t3) t0
  rw [padic_period_map_transport_cocycle h leg t0.1 hs t2 t3] at j2
  choose k1 k2 using fun i j => v _ (fullPeriodMatrix_entry_mem_admissible f hw hg i j)
  choose k3 k4 using fun i j => v' _ (fullPeriodMatrix_entry_mem_admissible f tw.1 hg' i j)
  have mM := mem_mul (mem_mul (N := fun _ => φ.map ((↑) : ℤ → ℂ)) k3 fun i j => intCast_mem B (φ i j)) iP
  let M : Mx g B := of fun i j => ⟨_, mM i j⟩
  have e3 : M * (of fun i j => ⟨_, k1 i j⟩) = (of fun i j => ⟨_, k3 i j⟩) * φ.map ((↑) : ℤ → B) := by
    ext i j u
    have := Matrix.ext_iff.2 (nonsing_inv_mul_cancel_right _ (Φ.per (τ' u) * φ.map ((↑) : ℤ → ℂ)) (f.per_unit (hτ u).1)) i j
    rw [mul_apply] at this
    simp only [mul_apply (M := M), mul_apply (M := of _), AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    exact this
  have e4 := congrArg (·.map ψ) e3
  simp only [Matrix.map_mul] at e4
  rw [show Matrix.map (of fun i j => ⟨_, k1 i j⟩) ψ = _ from (Matrix.ext k2).trans (val_per f hw hg t1.2.1), 
    show Matrix.map (of fun i j => ⟨_, k3 i j⟩) ψ = _ from (Matrix.ext k4).trans (val_per f tw.1 hg' nx'),
    show (φ.map ((↑) : ℤ → B)).map ψ = (φ.map ((↑) : ℤ → ℂ)).map io.toRingHom by ext; simp] at e4
  obtain ⟨b1, b2⟩ := back h io gs t1
  obtain ⟨b3, b4⟩ := back h io (c'.g0 gw') t2
  obtain ⟨φ₁, a1, a2, a3, a4⟩ := hW φ _ τ τ' B (io.symm.toRingHom.comp ψ)
    (fun G => io.symm (Φ.val io.toRingHom w (io.toRingHom ∘ Φ.y s) G)) (fun G => io.symm (Φ.val io.toRingHom w' (io.toRingHom ∘ Φ.y s') G)) ((M.map ψ).map io.symm) s s' γ₁ γ₂ hφ hτ
    (fun ν G k => ⟨(v G (admissible_of_mem_level_ring h gw k)).imp fun _ => congrArg io.symm, (v' G (admissible_of_mem_level_ring h gw' k)).imp fun _ => congrArg io.symm⟩)
    (fun i j => ⟨mM i j, rfl⟩) iΔ t0.1 c'.1 (fun G k => ⟨b1 G k, b3 G k⟩) b2 b4
  refine ⟨_, _, ⟨s', φ₁, μ, γ₃, lμ, a2, a3, t3, fun i => ?_, rfl, rfl⟩, ?_, ?_⟩
  · have n1 := (norm_le_pi_norm _ i).trans (mem_closedBall_iff_norm.1 ns)
    have := (analyticFunctions_lemma13 _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le n1 (nw i))) (nx i))
    convert this using 2
    simp
  · rw [e2, ← Matrix.mul_one (φ₁.map _), ← e1, ← Matrix.mul_assoc (φ₁.map _), a1]
    simp only [Matrix.mul_assoc]
  · have a5 : (P.IsogenyPeriodMatrix Φ s s' φ₁).map io.toRingHom = M.map ψ := by rw [← a4]; ext; simp
    have a6 : (Φ.per w).map io.toRingHom * (Φ.per w)⁻¹.map io.toRingHom = 1 := by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (f.per_unit hw), Matrix.map_one _ (map_zero _) (map_one _)]
    change _ * Jm Φ _ s (io.toRingHom ∘ Φ.y w) = Jm Φ _ s (io.toRingHom ∘ Φ.y w) * (_ * (P.IsogenyPeriodMatrix Φ s s' φ₁).map io.toRingHom)
    have := congrArg (· * ((Φ.per w)⁻¹.map io.toRingHom * Jm Φ io.toRingHom s (io.toRingHom ∘ Φ.y w))) e4
    simp only [Matrix.mul_assoc] at this
    rw [← Matrix.mul_assoc ((Φ.per w).map _), a6, Matrix.one_mul, j1, Matrix.mul_one] at this
    rw [a5, this, j2, Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]

end W
theorem lifts_move_to_algebraic_points (hF : FieldRow) (hW : P.LemW) : MoveStmt := by
  intro K₀ n g p _ Φ Z l _ io w hS f hw hg _ _ u γ T L
  have h : LG.Std Φ K₀ l := ⟨f, le_rfl, hS.fin⟩
  obtain ⟨x, hx, a, b⟩ := (dense_pi Set.univ fun _ _ => (hF.1 p).2 io).inter_nhds_nonempty
    ((eventually_all.2 fun a => W.one h hW hS io hw hg (L a)).and (Metric.ball_mem_nhds _ one_pos))
  obtain ⟨s, c, rfl⟩ := W.point h hS io (g0 hw hg) (x := x) fun i => (norm_le_pi_norm (x - _) i).trans_lt (mem_ball_iff_norm.1 b)
  obtain ⟨γ₀, t⟩ := tr_of_cl h (g0 hw hg) c
  refine ⟨s, γ₀, W.alg_of h c.1 fun i => ?_, (tr_good h (fun y hy => ((preRow K₀ n g Φ Z 0 l hS f).1.dom.2.2 y hy).2) hw hg t).1, t,
    fun i => a i s γ₀ rfl t⟩
  obtain ⟨y, k, e⟩ := hx i trivial
  exact io.injective e ▸ k

end MumfordTateTateForms.LG.LevelRing
