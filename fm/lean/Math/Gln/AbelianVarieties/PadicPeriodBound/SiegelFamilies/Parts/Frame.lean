import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.NormalFrame

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace J
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {Z : Lin n g} {β : Φ.ι ≃ CharacteristicVector₂ (g + g)}
  {io : ℂ ≃+* ℂ_[p]} {w : Fin n → ℂ}

abbrev ff (Φ : Raw K₀ n g) (r : Option (Fin g) → Φ.ι → K₀) (τ : Fin n → ℂ) := fj (fun j i => (r j i : ℂ)) (Φ.θ · τ)

theorem rows (hF : Facts g) (T : TorusRow) (b : Bas Φ l) (R : Rel Φ Φ.Reg) (H : ∀ τ ∈ Φ.T, Fib Φ Z β τ) (w) :
    ∃ r, (∀ τ ∈ Φ.T, Par (ff Φ r τ)) ∧ ∀ τ ∈ Ovr Φ w, NormalFrameCondition (ff Φ r τ) := by
  classical
  choose k hk using thetaChar_neg_eq_eighthRoot_zpow_mul hF
  have fin : (Φ.a '' Ovr Φ w).Finite := by
    obtain ⟨A, -, -, m, -, h⟩ := b.etale
    refine (Polynomial.finite_setOf_isRoot (m.map (MvPolynomial.aeval (Φ.y w)).toRingHom).ne_zero).subset ?_
    rintro _ ⟨τ, t, rfl⟩
    rw [Set.mem_setOf, Polynomial.IsRoot, Polynomial.eval_map, ← t.2]
    exact h τ t.1
  have := fin.to_subtype
  choose q q1 q2 using fun t : Φ.a '' Ovr Φ w => t.2
  obtain ⟨s, hs⟩ := generic (K₀ := K₀) (fun t i => Φ.θ i (q t) 0) (fun t i => gr (Φ.θ i (q t))) (fun t => (H _ (q1 t).1).zero.1)
    fun t => (H _ (q1 t).1).imm
  let ε : Option (Fin g) → ℤ := fun j => j.elim 1 fun _ => -1
  let r : Option (Fin g) → Φ.ι → K₀ := fun j i => s j i + ε j * s j (β.symm (-β i)) * ⟨ee (1 / 8) ^ k (-β i), zpow_mem (zeta_mem b) _⟩
  have e : ∀ τ ∈ Φ.T, ∀ j, ff Φ r τ j = fun z => ff Φ s τ j z + ε j * ff Φ s τ j (-z) := fun τ t j => funext fun z => by
    obtain ⟨x, a, h⟩ := (H τ t).val z
    simp only [fj, r, fun i => (h i).2, hk _ _ (H τ t).sieg, Finset.mul_sum]
    rw [← (β.trans ((Equiv.neg _).trans β.symm)).sum_comp fun i => (ε j : ℂ) * ((s j i : ℂ) * (a * (ee (1 / 8) ^ k (β i) * X0 (Z τ) (-β i) x))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h i).1]
    simp
    ring
  have P : ∀ τ ∈ Φ.T, Par (ff Φ r τ) := fun τ t z => by
    simp [e τ t, ε, add_comm]
  refine ⟨r, P, fun τ t => ?_⟩
  obtain ⟨t1, t2⟩ := q1 ⟨_, τ, t, rfl⟩
  have t3 := q2 ⟨_, τ, t, rfl⟩
  obtain ⟨s1, s2⟩ := hs ⟨_, τ, t, rfl⟩
  generalize q ⟨_, τ, t, rfl⟩ = τ' at t1 t2 t3 s1 s2
  obtain ⟨c, _, hc⟩ := R.1
  refine (H _ t1).sv T (H _ t.1) (fun i => ?_) ⟨P _ t1, ?_, ?_⟩ (P _ t.1)
  · rw [(hc _ t1).1, (hc _ t.1).1]
    exact reg_eq (t2.trans t.2.symm) t3 (c i).2
  · change ff Φ r τ' none 0 ≠ 0
    simpa [e _ t1, ε, fj] using s1
  · have : nN (ff Φ r τ') = (2 : ℂ) • of fun j k => ∑ i, s (some j) i * gr (Φ.θ i τ') k := by
      ext j k
      have a : AnalyticEverywhere (ff Φ s τ' (some j)) := analyticEverywhere_sum_mul (H _ t1).an _
      have u := congrFun (gradient_reframe a (-1) (S := 0) (by simp)) k
      have v := partialDeriv_sub (a 0).differentiableAt (analyticEverywhere_reframe a (-1) 0 0).differentiableAt k
      have x : gr (ff Φ s τ' (some j)) k = _ := gr_sum (H _ t1).an _ k
      rw [vecMul_neg, vecMul_one, Pi.neg_apply] at u
      simp only [nN, of_apply, e _ t1, Matrix.smul_apply, smul_eq_mul, ← x, ε, Option.elim, Int.cast_neg, Int.cast_one, neg_one_mul,
        ← sub_eq_add_neg]
      simp only [gr, reframe_neg_one_zero] at u v ⊢
      rw [v, u]; ring
    change (nN (ff Φ r τ')).det ≠ 0
    rw [this, det_smul]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) s2

theorem pol_mem (P : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) : (fun τ => MvPolynomial.aeval (Φ.y τ) P) ∈ Φ.Reg := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact Φ.Reg.algebraMap_mem a
  | add p q u v => simp only [map_add]; exact add_mem u v
  | mul_X p i u => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem u (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))
theorem clear (hB : BrgRow) (hG : GrowRow) (hR : RegRow) {c} (s : Std Φ Z c) (b : Bas Φ l) (u : Shp Φ io w) (t : w ∈ Φ.T)
    {J : Type} [Fintype J] (f h : J → Fn n) (an : ∀ j, AnalyticOnNhd ℂ (f j) Φ.T ∧ AnalyticOnNhd ℂ (h j) Φ.T ∧ ∀ τ ∈ Ovr Φ w, h j τ ≠ 0)
    (ev : ∀ σ : ℂ ≃+* ℂ, (∀ x : K₀, σ x = x) → ∀ τ ∈ Φ.T, ∀ τ' ∈ Φ.T, (∀ i, σ (Φ.θ i τ 0) = Φ.θ i τ' 0) →
      ∀ j, h j τ ≠ 0 → h j τ' ≠ 0 → σ (f j τ / h j τ) = f j τ' / h j τ') :
    ∃ d, Std (grow Φ K₀ Φ.b d) Z c ∧ Bas (grow Φ K₀ Φ.b d) l ∧ Shp (grow Φ K₀ Φ.b d) io w ∧ w ∈ (grow Φ K₀ Φ.b d).T ∧
      ∀ j, ∃ q ∈ (grow Φ K₀ Φ.b d).Reg, ∀ τ ∈ (grow Φ K₀ Φ.b d).T, f j τ = q τ * h j τ := by
  have R : Rel Φ Φ.Reg := u.1.mono fun _ h => h.1
  choose e r e0 he using fun j => hR _ _ _ Φ Z c l s b R (f j) (h j) w t (an j).1 (an j).2.1 (an j).2.2 fun σ τ τ' hσ =>
    ev σ.toRingEquiv σ.commutes τ τ.2 τ' τ'.2 (fun i => by
      obtain ⟨x, _, hx⟩ := R.1
      rw [(hx _ τ.2).1, (hx _ τ'.2).1]
      exact (hσ ⟨_, (hB _ _ _ Φ b.b_dvd.2.1 _).2 ⟨_, (x i).2, fun _ => rfl⟩⟩).1) j
  have E : MvPolynomial.aeval (Φ.y w) (∏ j, e j) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => e0 j
  obtain ⟨a1, a2, a3, -, -, a4⟩ := hG _ _ _ Φ Z c l s b K₀ le_rfl s.fin Φ.b b.b_dvd.2.1 dvd_rfl (Φ.d * ∏ j, e j) (∏ j, e j)
    (fun z => E (by rw [z, map_zero])) fun x => map_mul _ _ _
  refine ⟨_, a1, a2, a4 p io w u, ⟨t, by rw [map_mul]; exact mul_ne_zero (b.dom.2.2 w t).1 E⟩, fun j => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem e (Finset.mem_univ j)
  obtain ⟨q, q1, q2⟩ := a3 _ (mul_mem (r j).2 (pol_mem m)) 1
  refine ⟨q, q1, fun τ t => ?_⟩
  have z : MvPolynomial.aeval (Φ.y τ) (Φ.d * ∏ j, e j) ≠ 0 := t.2
  rw [hm, map_mul, map_mul] at z
  obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul z)
  rw [q2 τ t, hm, map_mul, Pi.mul_apply]
  field_simp
  linear_combination he j τ t.1

theorem parts_lemma77 (b : Bas Φ l) (r) : AnalyticOnNhd ℂ (fun τ => ff Φ r τ none 0) Φ.T ∧ AnM Φ.T (fun τ => nN (ff Φ r τ)) ∧
    AnM Φ.T fun τ => HessianAtOrigin (ff Φ r τ none) :=
  have a := JointlyAnalyticOn.fj (T := Φ.T) (θ := Φ.θ) b.an.2.2 fun j i => (r j i : ℂ)
  ⟨(a none).zero, fun j k => ((a (some j)).pd b.dom.1 k).zero, fun j k => (((a none).pd b.dom.1 k).pd b.dom.1 j).zero⟩
theorem adm (b : Bas Φ l) {r} (h : ∀ τ ∈ Φ.T, NormalFrameCondition (ff Φ r τ)) :
    Adm Φ (fun τ => normalFrameMatrix (ff Φ r τ)) (fun τ => nB (ff Φ r τ)) fun τ => nS (ff Φ r τ) := by
  obtain ⟨a1, a2, a3⟩ := parts_lemma77 b r
  have B : AnM Φ.T fun τ => nB (ff Φ r τ) := a2.adj.smul (a1.mul (a2.det.inv fun τ t => (h τ t).2.2))
  exact ⟨fun τ t => ⟨(h τ t).inv, normalFrameMatrix_isSymm (analyticEverywhere_sum_mul (fun i => JointlyAnalyticOn.jets (b.an.2.2 i) t) _)⟩, a2.smul (a1.inv fun τ t => (h τ t).2.1), B,
    ((B.tr.mul a3).mul B).smul ((analyticOnNhd_const.mul a1).inv fun τ t => mul_ne_zero two_ne_zero (h τ t).2.1).neg⟩

theorem serve (T : TorusRow) (hB : BrgRow) (hG : GrowRow) (hR : RegRow) {c} (s : Std Φ Z c) (b : Bas Φ l) (u : Shp Φ io w) (t : w ∈ Φ.T)
    (H : ∀ τ ∈ Φ.T, Fib Φ Z β τ) {r} (P : ∀ τ ∈ Φ.T, Par (ff Φ r τ)) (V : ∀ τ ∈ Ovr Φ w, NormalFrameCondition (ff Φ r τ)) :
    ∃ d, Std (grow Φ K₀ Φ.b d) Z c ∧ Bas (grow Φ K₀ Φ.b d) l ∧ Shp (grow Φ K₀ Φ.b d) io w ∧ w ∈ (grow Φ K₀ Φ.b d).T ∧
      ∀ τ ∈ (grow Φ K₀ Φ.b d).T, NormalFrameCondition (ff Φ r τ) := by
  obtain ⟨a1, a2, -⟩ := parts_lemma77 b r
  let U : (Fin n → ℂ) → Matrix Φ.ι (Fin g) ℂ := fun τ => of fun i => gr (Φ.θ i τ)
  have aU : AnM Φ.T U := fun i k => (JointlyAnalyticOn.pd b.dom.1 (b.an.2.2 i) k).zero
  have e : ∀ τ ∈ Φ.T, ff Φ r τ none 0 * (nN (ff Φ r τ)).det ≠ 0 → NormalFrameCondition (ff Φ r τ) ∧ ∀ i k, ff Φ r τ none 0 ^ 2 * (U τ * (nN (ff Φ r τ)).adjugate) i k /
      (ff Φ r τ none 0 * (nN (ff Φ r τ)).det) = gr (nθ (fun j i => (r j i : ℂ)) (Φ.θ · τ) i) k := fun τ t h => by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine ⟨⟨P τ t, h1, h2⟩, fun i k => ?_⟩
    rw [nθ, gradient_reframe ((H τ t).an i) _ (normalFrameMatrix_isSymm (analyticEverywhere_sum_mul (H τ t).an _)), nB, vecMul_smul]
    change _ = ff Φ r τ none 0 * (nN (ff Φ r τ)).det⁻¹ * (U τ * (nN (ff Φ r τ)).adjugate) i k
    field_simp
  obtain ⟨d, s1, b1, u1, t1, h⟩ := clear hB hG hR s b u t (J := Option (Φ.ι × Fin g))
    (fun j τ => j.elim 1 fun x => ff Φ r τ none 0 ^ 2 * (U τ * (nN (ff Φ r τ)).adjugate) x.1 x.2)
    (fun j τ => j.elim (ff Φ r τ none 0) fun _ => ff Φ r τ none 0 * (nN (ff Φ r τ)).det) (fun j => by
      cases j with
      | none => exact ⟨analyticOnNhd_const, a1, fun τ t => (V τ t).2.1⟩
      | some x => exact ⟨(a1.pow 2).mul (aU.mul a2.adj _ _), a1.mul a2.det, fun τ t => mul_ne_zero (V τ t).2.1 (V τ t).2.2⟩)
    fun σ hσ τ t τ' t' x j h h' => by
      cases j with
      | none =>
        simp only [Option.elim, map_div₀, map_one]
        exact congrArg (1 / ·) (map_rowCombination_zero σ.toRingHom (fun j i => hσ _) x none)
      | some j =>
        simp only [Option.elim, (e τ t h).2, (e τ' t' h').2]
        exact ((H τ t).eqv T (H τ' t') σ (hσ ⟨_, zeta_mem b⟩) x (fun _ _ => hσ _) (e τ t h).1 (e τ' t' h').1 j.1 j.2 j.2).1
  choose q q1 q2 using h
  have f0 : ∀ τ ∈ (grow Φ K₀ Φ.b d).T, ff Φ r τ none 0 ≠ 0 := fun τ t => right_ne_zero_of_mul_eq_one (q2 none τ t).symm
  let Q : (Fin n → ℂ) → Matrix Φ.ι (Fin g) ℂ := fun τ => of fun i k => q (some (i, k)) τ
  have sub : (grow Φ K₀ Φ.b d).T ⊆ Φ.T := fun _ h => h.1
  have key : ∀ i k, Set.EqOn (fun τ => (ff Φ r τ none 0 • U τ) i k) (fun τ => (Q τ * nN (ff Φ r τ)) i k) (grow Φ K₀ Φ.b d).T := fun i k => by
    have aQ : AnM (grow Φ K₀ Φ.b d).T Q := fun i k => analyticOnNhd_of_regular b1 (q1 _)
    refine ((aU.smul a1 i k).mono sub).eqOn_of_preconnected_of_eventuallyEq (aQ.mul (fun i k => (a2 i k).mono sub) i k)
      b1.dom.2.1.isPreconnected t1 ?_
    filter_upwards [b1.dom.1.mem_nhds t1, (a2.det w t).continuousAt.eventually_ne (V w ⟨t, rfl⟩).2.2] with τ t h
    have m : ff Φ r τ none 0 • (U τ * (nN (ff Φ r τ)).adjugate) = (nN (ff Φ r τ)).det • Q τ := by
      ext i k
      have := q2 (some (i, k)) τ t
      simp only [Option.elim] at this
      refine mul_left_cancel₀ (f0 τ t) ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Q, of_apply]
      linear_combination this
    have := congrArg (fun M : Matrix Φ.ι (Fin g) ℂ => M * nN (ff Φ r τ)) m
    simp only [Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one] at this
    rw [smul_comm] at this
    rw [smul_right_injective _ h this]
  refine ⟨d, s1, b1, u1, t1, fun τ t => ⟨P τ t.1, f0 τ t, fun z => ?_⟩⟩
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 z
  have m : ff Φ r τ none 0 • U τ = Q τ * nN (ff Φ r τ) := Matrix.ext fun i k => key i k t
  have := congrArg (· *ᵥ v) m
  simp only [← mulVec_mulVec, hv, mulVec_zero, smul_mulVec, smul_eq_zero, f0 τ t, false_or] at this
  exact v0 ((H τ t.1).imm v (congrFun this))

theorem last (T : TorusRow) (hB : BrgRow) (hG : GrowRow) (hR : RegRow) (s : Std Φ Z 0) (b : Bas Φ l) (u : Shp Φ io w) (t : w ∈ Φ.T)
    (H : ∀ τ ∈ Φ.T, Fib Φ Z β τ) {r} (V : ∀ τ ∈ Φ.T, NormalFrameCondition (ff Φ r τ)) : At io (Z w) l fun Φ => Nrm Φ := by
  have a : ∀ i, JointlyAnalyticOn Φ.T fun τ => nθ (fun j i => (r j i : ℂ)) (Φ.θ · τ) i := ((adm b V).bas b).an.2.2
  obtain ⟨d, s1, b1, u1, t1, h⟩ := clear hB hG hR s b u t (J := Option (Φ.ι × Fin g × Option (Fin g)))
    (fun j τ => j.elim 1 fun x => x.2.2.elim (gr (nθ (fun j i => (r j i : ℂ)) (Φ.θ · τ) x.1) x.2.1)
      (HessianAtOrigin (nθ (fun j i => (r j i : ℂ)) (Φ.θ · τ) x.1) x.2.1))
    (fun j τ => j.elim (ff Φ r τ none 0) fun _ => 1) (by
      rintro (_ | ⟨i, k, _ | k'⟩)
      · exact ⟨analyticOnNhd_const, (parts_lemma77 b r).1, fun τ t => (V τ t.1).2.1⟩
      · exact ⟨((a i).pd b.dom.1 k).zero, analyticOnNhd_const, fun _ _ => one_ne_zero⟩
      · exact ⟨(((a i).pd b.dom.1 k').pd b.dom.1 k).zero, analyticOnNhd_const, fun _ _ => one_ne_zero⟩)
    fun σ hσ τ t τ' t' x j _ _ => by
      have := (H τ t).eqv T (H τ' t') σ (hσ ⟨_, zeta_mem b⟩) x (fun _ _ => hσ _) (V τ t) (V τ' t')
      rcases j with _ | ⟨i, k, _ | k'⟩ <;> simp only [Option.elim, map_div₀, map_one, div_one]
      exacts [congrArg (1 / ·) (map_rowCombination_zero σ.toRingHom (fun j i => hσ _) x none), (this i k k).1, (this i k k').2]
  choose q q1 q2 using h
  have A := adm (r := r) b1 fun τ t => V τ t.1
  refine ⟨_, _, _, Z, w, A.std s1, A.bas b1, t1, rfl, shape_changeFrame u1, ⟨r, ⟨q none, q1 _⟩, fun τ t => ?_⟩,
    fun i k k' => ⟨⟨_, q1 (some (i, k, none))⟩, ⟨_, q1 (some (i, k, some k'))⟩, fun τ t =>
      ⟨(q2 (some (i, k, none)) τ t).trans (mul_one _), (q2 (some (i, k, some k')) τ t).trans (mul_one _)⟩⟩⟩
  have N := isNormal_jet_normalizedTheta (H τ t.1).an (V τ t.1)
  have D := N.dm fun j => analyticEverywhere_sum_mul (fun i => (a i).jets t.1) _
  refine ⟨.trans ?_ (q2 none τ t).symm, D.1, D.2, N.1⟩
  exact congrArg (q none τ * ·) (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (reframe_apply_zero _ _))

end J

theorem frameRow_of (hS : Stk) (T : TorusRow) (hL : LawRow) (hB : BrgRow) (hG : GrowRow) (hR : RegRow) (hK : KleinRow) : FrameRow := by
  rintro g p _ io _ l - - - - ⟨K₀, n, Φ, Z, w, s, b, t, rfl, u, -⟩
  have R : Rel Φ Φ.Reg := u.1.mono fun _ h => h.1
  obtain ⟨β, H⟩ := J.fib s b (hK hL _ _ _ Φ Z 0 l s b R)
  obtain ⟨r, P, V⟩ := J.rows (hS.facts g).toFacts T b R H w
  obtain ⟨d, s1, b1, u1, t1, V1⟩ := J.serve T hB hG hR s b u t H P V
  exact J.last (Φ := grow Φ K₀ Φ.b d) (β := β) T hB hG hR s1 b1 u1 t1 (fun τ t => let h := H τ t.1; ⟨h.sieg, h.an, h.val, h.zero, h.imm⟩) (r := r) V1

end MumfordTateTateForms.LG.LevelRing
