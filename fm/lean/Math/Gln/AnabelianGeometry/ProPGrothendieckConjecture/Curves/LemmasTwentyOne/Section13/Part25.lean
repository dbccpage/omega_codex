import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su cu)
open ProPGrothendieck.CurveTowers.T.B (Lw CuspRelationOverLayer)
open AbsoluteGrothendieck.L0 (Qb)
private theorem enum {X C B : Type} [Finite C] (cl : X → C) (sj : Function.Surjective cl) (x₀ : X) (R : Finset B) (f : ∀ W ∈ R, X)
    (h0 : ∀ W h, cl (f W h) ≠ cl x₀) (h1 : ∀ W h W' h', cl (f W h) = cl (f W' h') → W = W') :
    ∃ (ν : ℕ) (G : Fin (ν + 1) → X) (M : Finset (Fin ν)), G 0 = x₀ ∧ (∀ y, ∃! m, cl y = cl (G m)) ∧ M.card = R.card ∧
      (∀ m ∈ M, ∃ W h, G m.succ = f W h) ∧ ∀ W h, ∃ m ∈ M, G m.succ = f W h := by
  classical
  have hs : ∀ c, ∃ y, cl y = c ∧ (c = cl x₀ → y = x₀) ∧ ∀ W h, c = cl (f W h) → y = f W h := fun c => by
    by_cases a : c = cl x₀
    · exact ⟨x₀, a.symm, fun _ => rfl, fun W h o => absurd (o.symm.trans a) (h0 W h)⟩
    by_cases b : ∃ W h, c = cl (f W h)
    · obtain ⟨W, h, o⟩ := b
      refine ⟨f W h, o.symm, fun o' => absurd o' a, fun W' h' o' => ?_⟩
      obtain rfl := h1 W h W' h' (o.symm.trans o')
      rfl
    · obtain ⟨y, o⟩ := sj c
      exact ⟨y, o, fun o' => absurd o' a, fun W h o' => absurd ⟨W, h, o'⟩ b⟩
  choose s s1 s2 s3 using hs
  have : Nonempty C := ⟨cl x₀⟩
  obtain ⟨ν, hν⟩ : ∃ ν, Nat.card C = ν + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Nat.card_pos).symm⟩
  obtain ⟨e, e0⟩ : ∃ e : Fin (ν + 1) ≃ C, e 0 = cl x₀ :=
    ⟨(Finite.equivFinOfCardEq hν).symm.trans (Equiv.swap ((Finite.equivFinOfCardEq hν).symm 0) (cl x₀)), by simp⟩
  have hg : ∀ W : {W // W ∈ R}, ∃ m : Fin ν, e m.succ = cl (f W.1 W.2) := fun W => by
    obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 (show e.symm (cl (f W.1 W.2)) ≠ 0 from fun o => h0 W.1 W.2 (by rw [← e0, ← o, e.apply_symm_apply]))
    exact ⟨m, by rw [hm, e.apply_symm_apply]⟩
  choose g hg using hg
  refine ⟨ν, fun m => s (e m), R.attach.image g, s2 _ e0, fun y => ⟨e.symm (cl y), by simp [s1], fun m o => by simp only [s1] at o; simp [o]⟩, ?_, fun m hm => ?_, fun W h => ?_⟩
  · rw [Finset.card_image_of_injective _ fun W W' o => Subtype.ext (h1 _ W.2 _ W'.2 (by rw [← hg, ← hg, o])), Finset.card_attach]
  · obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨W.1, W.2, s3 _ _ _ (hg W)⟩
  · exact ⟨g ⟨W, h⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), s3 _ _ _ (hg ⟨W, h⟩)⟩
private theorem dv {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (t : Q →* Multiplicative ℤ_[p]) (ct : Continuous t) (c : ℤ_[p]) (c0 : c ≠ 0)
    (h : ∀ d, c ∣ (t d).toAdd) : ∃ τ : Q →* Multiplicative ℤ_[p], Continuous τ ∧ ∀ d, (t d).toAdd = c * (τ d).toAdd := by
  choose w hw using h
  refine ⟨MonoidHom.mk' (fun d => ofAdd (w d)) fun a b => ?_, continuous_ofAdd.comp ?_, hw⟩
  · rw [← ofAdd_add]
    congr 1
    refine mul_left_cancel₀ c0 ?_
    rw [mul_add, ← hw, ← hw, ← hw, map_mul, toAdd_mul]
  · refine ((continuous_const_mul c).isClosedEmbedding (mul_right_injective₀ c0)).isEmbedding.continuous_iff.2 ?_
    exact (continuous_toAdd.comp ct).congr hw
theorem surfaceActionLimitTower_of (hAB : M.LimitCurveAuxiliaryStatement) : M.EllipticLayerLemma := by
  intro p hp Y T N md r S mk V t t' e cv ab ok eO σ a R x x0 k k0 s1 s2 Rn hR
  obtain ⟨kk, -, cw⟩ := (hAB p Y T N md r S mk).2 t t' V ab cv
  replace cw := cw _ (ker_inf_ker_le_level a 0)
  have c1 : ∀ i q, t (cu S i q) = 1 ∧ t' (cu S i q) = 1 := fun i q => by
    have : cu S i 1 ∈ t.ker ⊓ t'.ker := kk ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)
    simpa [cu] using this
  have p0 : (p : ℤ_[p]) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
  obtain ⟨τ, cτ, hτ⟩ := dv (t.comp (TowerLevelSubgroup t t' a 0).subtype) (ab.2.1.comp continuous_subtype_val) _ p0 fun d => (mem_lv_iff_pow_dvd.1 d.2).1
  have t1 : ∀ d : TowerLevelSubgroup t t' a 0, t d.1 = 1 → τ d = 1 := fun d o => by
    have := hτ d
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, o, toAdd_one, eq_comm, mul_eq_zero_iff_left p0] at this
    exact toAdd_eq_zero.1 this
  obtain ⟨ε, hε⟩ := ab.2.2.2.1 (ofAdd ((p : ℤ_[p]) ^ a), 1)
  have e1 : t ε = ofAdd ((p : ℤ_[p]) ^ a) := congrArg Prod.fst hε
  have e2 : t' ε = 1 := congrArg Prod.snd hε
  have eU : ε ∈ TowerLevelSubgroup t t' a 0 := mem_lv_iff_pow_dvd.2 (by simp [e1])
  have : Finite (Y.Q ⧸ TowerLevelSubgroup t t' a 0) := Subgroup.quotient_finite_of_isOpen _ (lvO ab a 0).isOpen
  let cl : Fin (r + 1) × Y.Q → Fin (r + 1) × (Y.Q ⧸ TowerLevelSubgroup t t' a 0) := fun y => (y.1, ((y.2⁻¹ : Y.Q) : Y.Q ⧸ TowerLevelSubgroup t t' a 0))
  have uc : ∀ y z, CuspRelationOverLayer (TowerLevelSubgroup t t' a 0) y z ↔ cl y = cl z := fun y z => by simp only [cl, CuspRelationOverLayer, Prod.mk.injEq, QuotientGroup.eq, inv_inv]
  choose i q hq using fun W h => (hR W h).1
  obtain ⟨ν, G, M, g0, g1, g2, g3, g4⟩ := enum cl (fun c => by
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective c.2
      exact ⟨(c.1, y⁻¹), by simp [cl, hy]⟩) (0, 1) R (fun W h => (i W h, q W h))
    (fun W h o => (hR W h).2.1 (by have := (cw _ _ _ _).2 ((uc _ _).2 o); rwa [w2_m1, ← hq] at this))
    (fun W h W' h' o => (hR W h).2.2 W' h' (by have := (cw _ _ _ _).2 ((uc _ _).2 o.symm); rwa [← hq, ← hq] at this))
  refine ⟨⟨lvO ab a 0, τ, t'.comp (TowerLevelSubgroup t t' a 0).subtype, ν, x, k, Fin.cons ⟨ε, eU⟩ (Fin.cons ⟨σ, mem_level_zero_of_eq_one s1 a⟩ fun m => ⟨_, mem_level_zero_of_eq_one (c1 (G m.succ).1 (G m.succ).2).1 a⟩), G, M,
    ⟨cτ, ab.2.2.1.comp continuous_subtype_val, ?_, t1 _ s1, e2, s2, fun j o => ⟨⟨_, mem_level_zero_of_eq_one (c1 j o).1 a⟩, rfl, t1 _ (c1 j o).1, (c1 j o).2⟩⟩,
    fun m => rfl, fun y => (existsUnique_congr fun m => uc y (G m)).2 (g1 y), Finset.card_pos.1 (g2 ▸ Rn.card_pos), x0, k0⟩, rfl, rfl, by simp only [Fin.cons_one, Fin.cons_zero], g2, rfl, fun d => ⟨hτ d, rfl⟩, g0, ?_⟩
  · have := hτ ⟨ε, eU⟩
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, e1, toAdd_ofAdd, eq_comm, mul_eq_left₀ p0] at this
    exact congrArg ofAdd this
  · congr 1
    ext W
    refine ⟨fun h => (g4 W h).imp fun m o => ⟨o.1, ?_⟩, fun ⟨m, hm, o⟩ => ?_⟩
    · change W = mv T (G m.succ).2 (V (G m.succ).1)
      rw [o.2]; exact hq W h
    · obtain ⟨W', h, o'⟩ := g3 m hm
      change W = mv T (G m.succ).2 (V (G m.succ).1) at o
      rw [o'] at o
      exact (o.trans (hq W' h).symm) ▸ h
end ProPGrothendieck.CurveTowers.U
