import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.InvariantInnerProduct
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red PiTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
section
variable {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {U : Subgroup G} {t : G} {A : Submodule ℂ V} {p : ℂ[X]}
theorem sub_aeval (hA : Inv π A) (y : A) : (aeval (sub π A hA t) p y).1 = aeval (π t) p y.1 :=
  aeval_int (T := A.subtype) (C := ⊤) (by simp) (fun _ _ => rfl) p y trivial
theorem kill_sq [TopologicalSpace G] [IsTopologicalGroup G] (hU : IsExhaustedByCompactSubgroups U) (hs : Smooth π) (hA : Inv π A)
    (s : SubQ (quo π A hA) τ) (hp : ∀ f, aeval (π t) p f ∈ A ⊔ cv π U) (y) : aeval (τ t) p y ∈ cv τ U := by
  obtain ⟨B, R, hB, b1, b2⟩ := s
  obtain ⟨y, hy, rfl⟩ : y ∈ B.map R := by simp [b1]
  refine (aeval_int (T := R ∘ₗ B.subtype) (A := sub _ B hB t) (C := ⊤) (by simp) ((b2.sub hB) _) p ⟨y, hy⟩ trivial).subst
    (motive := (· ∈ cv τ U)) ((b2.sub hB).cv _ (hU.inter (smooth_quo hs hA) hB ?_))
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [sub_aeval, ← aeval_int (C := ⊤) (by simp) (eqOn_mkQ hA _) p y trivial]
  exact sup_le (c := (cv (quo _ _ hA) U).comap A.mkQ)
    (fun f hf => by simp [(Submodule.Quotient.mk_eq_zero _).2 hf]) (fun f hf => (eqOn_mkQ hA).cv _ hf) (hp y)
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
  {ρ : Rp (GLv (Fin n) v)} {κ x : Fin n → ℤ} {z : ℂ} {c : ℝ}
abbrev BlockInduction₂ (σ : ∀ i, Rp (GLv (β.B i) v)) := leviInducedRepresentation β.levi ((glD v _).U (mu β)) (nT σ)
theorem emb_X : Emb (ParabolicInducedSpace β σ 0) ρ → ∃ T : ρ.Y →ₗ[ℂ] _, Function.Injective T ∧ EqOn ρ.π (BlockInduction₂ σ) ⊤ T := fun ⟨T, a, b, c⟩ =>
  ⟨T.codRestrict _ fun y => (ind_eq σ).ge (b y), fun _ _ e => a (congrArg Subtype.val e), fun g y _ => Subtype.ext (c g y)⟩
def GG (d c : ℝ) (κ x : Fin n → ℤ) : ℝ := c * (∑ a, x a : ℤ) + (1 + 1 / d) / 2 * S κ x
theorem half (g : ∀ i, (σ i).Good) {i0 i1 : Fin β.r} (ne : i0 ≠ i1) (two : ∀ i, i = i0 ∨ i = i1)
    (hc : (glD v _).Cusp (σ i1).π) (cd : Fintype.card (β.B i1) = d) (d0 : 0 < d) {ε : ℝ}
    (ce : HasCentralExponent (σ i1) (d * c + ε * (n - d) / 2)) (H : HasExponentFormula (σ i0) d (c - ε / 2)) (gρ : ρ.Good) (E : Emb (ParabolicInducedSpace β σ 0) ρ)
    (hx : ∀ a b, κ a = κ b → x a = x b) (q : HasInvariantEigenfunctional ρ.π (unipotentRadicalGL κ _) (tG v x) z) : ∃ a0,
      (i1 < i0 → ε = 1 → ‖z‖ = qv v ^ (-(GG d c κ x - HigherBlockSum κ a0 x))) ∧
      (i0 < i1 → ε = -1 → ‖z‖ = qv v ^ (-(GG d c κ x - Lo κ a0 x))) := by
  obtain ⟨T, i, e⟩ := emb_X E
  have sm := smooth_nS (DM := BlockJacquetDatum v β) (ν := 0) (μ := mu β) (smooth_ten g)
  obtain ⟨s, -, z1, x1, n1⟩ := geoEx (lv β) sm (fun a b _ => hx a b)
    (gl_t (v := v) x ▸ q.ex.inj ((glD v _).exh trivial) gρ.1 (smooth_leviInducedRepresentation _) e i)
  have hx' : ∀ a b, (κ ∘ s.symm) a = (κ ∘ s.symm) b → (x ∘ s.symm) a = (x ∘ s.symm) b := fun a b => hx _ _
  obtain ⟨a0, cst, z2, q2, n2⟩ := exists_QE_block_norm_eq ne two hc ce hx'
    (x1.qe _ sm (irr_tw (irred_ten g)) trivial trivial fun a b r => hx _ _ r.2)
  have n3 := H _ _ _ (fun a b => hx' _ _) q2
  have k : ∀ a, ¬ β.blk a = i0 ↔ β.blk a = i1 := fun a => ⟨(two _).resolve_left, fun e e' => ne (e'.symm.trans e)⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := comb (μ := mu β) (fun a => β.blk a = i0) (fun a h => cst a ((k a).1 h)) hx'
    ((Fintype.card_congr (Equiv.subtypeEquivRight k)).trans cd)
  have e1 : SS' 0 κ (mu β ∘ s) x = SS' 0 (κ ∘ s.symm) (mu β) (x ∘ s.symm) :=
    Fintype.sum_equiv s _ _ fun a => Fintype.sum_equiv s _ _ fun b => by simp
  have e2 : HigherBlockSum κ (s.symm a0) x = HigherBlockSum (κ ∘ s.symm) a0 (x ∘ s.symm) := (Equiv.sum_comp s.symm _).symm
  have e3 : Lo κ (s.symm a0) x = Lo (κ ∘ s.symm) a0 (x ∘ s.symm) := (Equiv.sum_comp s.symm _).symm
  have e4 : ∑ a, x a = ∑ a, (x ∘ s.symm) a := (Equiv.sum_comp s.symm _).symm
  rw [n2, n3, leviRootSum_zero_eq_rootSum, e1, ← Real.rpow_add (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v), ← S_perm s.symm,
    eq_sub_of_add_eq c2.symm] at n1
  have d1 : (d : ℝ) ≠ 0 := by positivity
  have c6 : ∑ a, (x ∘ s.symm) a = n * (x ∘ s.symm) a0 - (Lo (κ ∘ s.symm) a0 (x ∘ s.symm) - HigherBlockSum (κ ∘ s.symm) a0 (x ∘ s.symm)) := by
    rw [← c3]; ring
  refine ⟨s.symm a0, fun l e => ?_, fun l e => ?_⟩
  · obtain ⟨c4, c5⟩ := c4 fun a b => by
      rw [← hmu, k]; rcases two (β.blk a) with p | p <;> rcases two (β.blk b) with q | q <;> simp [p, q, l.le, ne, ne.symm, l]
    rw [n1, GG, ← S_perm s.symm κ x, e2, e4, c1, c4, c5, c6, e]; congr 1; push_cast; field_simp; ring
  · obtain ⟨c4, c5⟩ := c5 fun a b => by
      rw [← hmu, k]; rcases two (β.blk a) with p | p <;> rcases two (β.blk b) with q | q <;> simp [p, q, l.le, ne, ne.symm, l]
    rw [n1, GG, ← S_perm s.symm κ x, e3, e4, c1, c4, c5, c6, e]; congr 1; push_cast; field_simp; ring
structure Desc (σ : ∀ i, Rp (GLv (β.B i) v)) (d : ℕ) (c : ℝ) : Prop where
  pos : 0 < d
  un : Un β d
  g : ∀ i, (σ i).Good ∧ (glD v _).Cusp (σ i).π
  ce : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * (c + (β.rho i).re / d))
theorem lev {a b} (h : β.blk a = β.blk b) : mu β a = mu β b := by simp [mu, h]
theorem Desc.val (D : Desc σ d c) {s α} (h : Val (lv β) (nT σ) (mu β) s α) : ‖α‖ = qv v ^ (-(GG d c (mu β) (mu β) +
    (∑ a, mu β a * mu β (s a) - ∑ a, mu β a * mu β a : ℤ))) := by
  obtain ⟨g, h⟩ := h
  have e : cw (lv β).gm (lv β).gm g ((BlockJacquetDatum v β).t (mu β)) = (BlockJacquetDatum v β).t (mu β ∘ s.symm) := by
    rw [← weylConjugation_torus (lv β).gm (lv β).gm g (mu β ∘ s.symm)]; simp [Function.comp_def]
  obtain ⟨c1, n1, e1⟩ := exists_ten_lt_eq_smul_one (x := mu β ∘ s.symm) D.ce fun a b r => (g _ _).1 (by simpa using lev r)
  obtain ⟨c2, n2, e2⟩ := act_t (σ := σ) (x := mu β)
  have := (irred_ten fun i => (D.g i).1).1
  obtain ⟨w, w0⟩ := exists_ne (0 : ⨂[ℂ] i, (σ i).Y)
  have k1 : c1 = dl (BlockJacquetDatum v β) 0 (mu β) ((BlockJacquetDatum v β).t (mu β)) * α :=
    smul_left_injective ℂ w0 (by have := h w; rw [e] at this; simpa [smul_smul, DB_t_eq_lt, e1] using this)
  have k2 : (dl (BlockJacquetDatum v β) 0 (mu β) (lt β v (mu β)) : ℂ)⁻¹ = c2 := smul_left_injective ℂ (pi_eq_zero.not.2 w0) (by
    have := nT_eq_act_zero σ (lt β v (mu β)) w
    rw [e2] at this; simpa using this)
  have d1 : (d : ℝ) ≠ 0 := by have := D.pos; positivity
  rw [DB_t_eq_lt, ← inv_mul_eq_iff_eq_mul₀ (Units.ne_zero _), k2] at k1
  rw [← k1, norm_mul, n1, n2, ← Real.rpow_add (residueCard_pos₃ v), GG, ← Equiv.sum_comp s]; congr 1
  have r := rho_S (β := β) (x := mu β)
  have m : ∀ a, (β.rho (β.blk a)).re = (((β.r : ℝ) - 1) / 2 + mu β a) * d := fun a => by rw [D.un.rho]; simp [mu]; left; ring
  have r2 : ∀ X S : ℝ, X * d = S / 2 → (1 + 1 / d) / 2 * S = S / 2 + X := fun X S e => by
    rw [show S = 2 * (X * d) by linarith]; field_simp
  simp only [m, ← mul_assoc, ← Finset.sum_mul] at r
  rw [r2 _ _ r]
  simp only [m, Function.comp, Equiv.symm_apply_apply, mul_div_cancel_right₀ _ d1, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  push_cast; ring
theorem Desc.mf (D : Desc σ d c) (b : Prop) (hb : ¬ b → β.r = 2) {A} (hA : Inv (BlockInduction₂ σ) A)
    (q : Ex (V := A) (sub _ A hA) (unipotentRadicalGL (mu β) _) (tG v (mu β)) z) (hz : ‖z‖ = qv v ^ (-GG d c (mu β) (mu β)) ↔ b) :
    ∃ p : ℂ[X], (∀ w : ℂ, (‖w‖ = qv v ^ (-GG d c (mu β) (mu β)) ↔ b) → p.eval w ≠ 0) ∧
      ∀ f, aeval (BlockInduction₂ σ (tG v (mu β))) p f ∈ A ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _) := by
  have key : ∀ s α, Val (lv β) (nT σ) (mu β) s α → (‖α‖ = qv v ^ (-GG d c (mu β) (mu β)) ↔ ∀ a, mu β (s a) = mu β a) :=
    fun s α h => by
    rw [D.val h, (Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'), neg_inj, add_eq_left, Int.cast_eq_zero]
    refine ⟨fun e a => ?_, fun e => by simp [e]⟩
    have z : ∑ a, (mu β (s a) - mu β a) ^ 2 = 0 := by
      have := Equiv.sum_comp s fun a => mu β a * mu β a
      rw [Finset.sum_congr rfl (g := fun a => mu β (s a) * mu β (s a) + mu β a * mu β a - 2 * (mu β a * mu β (s a)))
        fun a _ => by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 z a (by simp)
  obtain ⟨p, p0, hp⟩ := SquareIntegrableExponents.mf (lv β) (smooth_nS (smooth_ten fun i => (D.g i).1)) (irr_tw (irred_ten fun i => (D.g i).1))
    ((BlockJacquetDatum v β).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun i => (D.g i).2)) (y := mu β) (fun a b r => r.2)
    {w | ‖w‖ = qv v ^ (-GG d c (mu β) (mu β)) ↔ b} (fun s s' α h α' h' k k' a => by
      rw [Set.mem_setOf_eq, key _ _ k] at h; rw [Set.mem_setOf_eq, key _ _ k'] at h'
      by_cases e : b
      · rw [h.2 e, h'.2 e]
      obtain ⟨a1, h1⟩ := not_forall.1 (mt h.1 e); obtain ⟨a2, h2⟩ := not_forall.1 (mt h'.1 e)
      have g1 := k.1 a a1; have g2 := k'.1 a a2
      have bd : ∀ a, mu β a = 0 ∨ mu β a = -1 := fun a => by have := (β.blk a).2; have := hb e; simp only [mu]; omega
      have := bd a; have := bd a1; have := bd a2; have := bd (s a); have := bd (s' a); have := bd (s a1); have := bd (s' a2)
      omega) (A ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _)) (fun g hg => sup_le (c := (A ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _)).comap (BlockInduction₂ σ g))
      (fun f hf => Submodule.mem_sup_left (hA g f hf)) fun f hf => Submodule.mem_sup_right (action_mem_coinvariantsKer_of_conj ((glD v _).conj_mem_unipotentRadical₂ _ g hg) hf))
      le_sup_right
  rw [gl_t] at hp
  refine ⟨p, p0, hp.resolve_left fun k => p0 z hz (q p fun y => ((glD v _).exh trivial).inter (smooth_leviInducedRepresentation _) hA ?_)⟩
  rw [sub_aeval]
  exact k _ (Submodule.mem_sup_left y.2)
theorem Desc.qe (D : Desc σ d c) {A} (hA : Inv (BlockInduction₂ σ) A) (A0 : A ≠ ⊥) : ∃ z, HasInvariantEigenfunctional (V := A) (sub _ A hA) (unipotentRadicalGL (mu β) _) (tG v (mu β)) z ∧
    ‖z‖ = qv v ^ (-GG d c (mu β) (mu β)) := by
  obtain ⟨z, a, b⟩ := exists_QE_norm_eq_of_radGL_le (V := A) (π := sub _ A hA) (q := LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ A.subtype) (κ := mu β)
    (fun e => A0 (eq_bot_iff.2 fun f hf => Subtype.ext (funext fun g => by
      simpa [rt] using LinearMap.congr_fun e (⟨_, hA g f hf⟩ : A)))) (fun l p y e => by
      simpa [rt] using (mem_I.1 ((ind_eq σ).le y.1.2)).2 l p 1 e) D.ce (fun a b => lev) le_rfl
  refine ⟨z, a, b.trans ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div, rho_S, GG]
  congr 1; push_cast; ring
theorem Desc.inter (D : Desc σ d c) {A B} (hA : Inv (BlockInduction₂ σ) A) (hB : Inv (BlockInduction₂ σ) B) (A0 : A ≠ ⊥) (B0 : B ≠ ⊥) : A ⊓ B ≠ ⊥ :=
  fun e => by
  obtain ⟨z, q, hz⟩ := D.qe hA A0
  obtain ⟨z', q', hz'⟩ := D.qe hB B0
  obtain ⟨p, p0, hp⟩ := D.mf True (by simp) hA q.ex (by simpa)
  obtain ⟨p', p0', hp'⟩ := D.mf True (by simp) hB q'.ex (by simpa)
  have := q.ex.inj ((glD v _).exh trivial) (smooth_sub (smooth_leviInducedRepresentation _) _) (smooth_leviInducedRepresentation _) (eqOn_val hA) A.subtype_injective
    (p * p') fun y => by
      simpa [e] using sup_cv_inf_sup_cv_le ((glD v _).exh (μ := mu β) trivial) (smooth_leviInducedRepresentation _) hA hB (x := aeval (BlockInduction₂ σ (tG v (mu β))) (p * p') y)
        ⟨by rw [map_mul]; exact hp _, by rw [mul_comm, map_mul]; exact hp' _⟩
  simp [p0 z (by simpa), p0' z (by simpa)] at this
theorem Desc.two (D : Desc σ d c) (r2 : β.r = 2) (x0 : ∀ {ρ : Rp (GLv (Fin n) v)}, ρ.Good → ∃ (γ : Blocks n)
      (τ : ∀ i, Rp (GLv (γ.B i) v)), (∀ i, (τ i).Good ∧ (glD v _).Cusp (τ i).π) ∧ Emb (ParabolicInducedSpace γ τ 0) ρ)
    (red : ¬ IrrFn (ParabolicInducedSpace β σ 0)) (g : ρ.Good) (E : Emb (ParabolicInducedSpace β σ 0) ρ) (q : HasInvariantEigenfunctional ρ.π (unipotentRadicalGL (mu β) _) (tG v (mu β)) z) :
    ‖z‖ = qv v ^ (-GG d c (mu β) (mu β)) := by_contra fun hz => by
  obtain ⟨T, i, e⟩ := emb_X E
  have hA : Inv (BlockInduction₂ σ) (LinearMap.range T) := by rintro g _ ⟨y, rfl⟩; exact ⟨_, e g y trivial⟩
  have := g.2.1
  have A0 : LinearMap.range T ≠ ⊥ := fun k => (exists_ne (0 : ρ.Y)).elim fun y hy => hy (i (by simpa using k.le ⟨y, rfl⟩))
  have A1 : LinearMap.range T ≠ ⊤ := fun k => red ⟨ind_ne fun i => (D.g i).1, fun I hI r => by
    obtain ⟨T', a, b, c⟩ : ∃ T' : ρ.Y →ₗ[ℂ] _, Function.Injective T' ∧ LinearMap.range T' = AutomorphicComparison.ParabolicInducedSpace β σ 0 ∧
        ∀ g y, T' (ρ.π g y) = rt g (T' y) := ⟨Submodule.subtype _ ∘ₗ T, Subtype.val_injective.comp i, by
      rw [LinearMap.range_comp, k, Submodule.map_subtype_top, ind_eq], fun g y => congrArg Subtype.val (e g y trivial)⟩
    have m := Submodule.map_comap_eq_of_le (hI.trans b.ge)
    exact (g.2.2 (I.comap T') fun g y hy => by rw [Submodule.mem_comap, c]; exact r g _ hy).imp
      (fun z => by rw [← m, z]; simp) fun z => by rw [← m, z, Submodule.map_top, b]⟩
  obtain ⟨f, f0⟩ := @exists_ne _ (Submodule.Quotient.nontrivial_iff.2 A1) 0
  obtain ⟨ρ2, g2, -, s2⟩ := irr_fix (smooth_quo (smooth_leviInducedRepresentation _) hA) f0
  obtain ⟨γ, τ, hτ, E2⟩ := x0 g2
  obtain ⟨s, gd, -⟩ := step1 D.g hτ g2 (by rw [← ind_eq]; exact (sq_iff _).2 ((subquotient_quotient hA).trans s2)) E2
  obtain rfl := D.un.eq (D.un.of_block_preserving_perm (s := s) fun a b => by rw [← blk_eq (hmu β), ← blk_eq (hmu γ)]; exact gd a b) D.pos
  obtain ⟨q2, q0, hq⟩ := (emb_fr g2).1 E2
  obtain ⟨w, hw⟩ := (BlockJacquetDatum v β).cen_scalar (smooth_nS (DM := BlockJacquetDatum v β) (ν := 0) (μ := mu β) (smooth_ten fun i => (hτ i).1))
    (irr_tw (irred_ten fun i => (hτ i).1)) (mu β) trivial fun a b r => r.2
  have Q2 : HasInvariantEigenfunctional ρ2.π (unipotentRadicalGL (mu β) _) (tG v (mu β)) w := HasInvariantEigenfunctional.of q0
    (fun u hu y => (hq _ u y (Blocks.hasLeviComponent_one_iff.2 hu)).trans (act_one _ _ _ _)) fun y => by
      rw [hq (lt β v (mu β)) _ y (lt_levi (v := v) (β := β) ▸ β.hasLeviComponent_levi _), ← nT_eq_act_zero, ← DB_t_eq_lt (v := v), hw]; rfl
  obtain ⟨p, p0, hp⟩ : ∃ p : ℂ[X], p.eval w ≠ 0 ∧
      ∀ f, aeval (BlockInduction₂ σ (tG v (mu β))) p f ∈ LinearMap.range T ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _) := by
    by_cases k : ‖w‖ = qv v ^ (-GG d c (mu β) (mu β))
    · obtain ⟨z', q', hz'⟩ := D.qe hA A0
      exact (D.mf True (by simp) hA q'.ex (by simpa)).imp fun p h => ⟨h.1 w (by simpa), h.2⟩
    · exact (D.mf False (fun _ => r2) hA (q.ex.inj ((glD v _).exh trivial) g.1 (smooth_sub (smooth_leviInducedRepresentation _) _) (T := T.rangeRestrict)
        (fun g y _ => Subtype.ext (e g y trivial)) fun _ _ k => i (congrArg Subtype.val k)) (by simpa)).imp
        fun p h => ⟨h.1 w (by simpa), h.2⟩
  exact p0 (Q2.ex p (kill_sq ((glD v _).exh trivial) (smooth_leviInducedRepresentation _) hA s2 hp))
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red PiTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
  {ρ : Rp (GLv (Fin n) v)} {κ x : Fin n → ℤ} {z : ℂ} {c : ℝ}
theorem Desc.gd (D : Desc σ d c) (E : Emb (ParabolicInducedSpace β σ 0) ρ) {μ} {τ : Rp ((glD v (Fin n)).L μ)} {Q : ρ.Y →ₗ[ℂ] τ.Y} (gτ : τ.Good)
    (cτ : ((glD v _).levi μ trivial).Cusp τ.π) (pm : IsParabolicModuleMap ρ.π ((glD v _).U μ) τ.π Q) (sur : Function.Surjective Q) :
    ∃ s : Equiv.Perm (Fin n), ∀ a b, β.blk (s a) = β.blk (s b) ↔ μ a = μ b := by
  obtain ⟨lam, L'⟩ := (gt_gl (v := v)).lv μ
  have := locallyCompactSpace_closed_subgroup ((glD v (Fin n)).L_closed μ)
  obtain ⟨T, i, e⟩ := emb_X E
  obtain ⟨A, R, a, b, c'⟩ := (glD v _).subquotient_jacquetModule (smooth_leviInducedRepresentation _) (μ := μ) trivial (e.subquotient_of_injective i)
  obtain ⟨s', gd, -⟩ := geo (lv β) L' (smooth_nS (smooth_ten fun i => (D.g i).1)) (irr_tw (irred_ten fun i => (D.g i).1))
    ((BlockJacquetDatum v β).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun i => (D.g i).2)) gτ.1 gτ.2 cτ
    (SubQ.trans (τ := L'.jac ρ.π) ⟨A, R, fun m => a _, b, fun m => c' _⟩ ⟨⊤, (cv ρ.π _).liftQ Q fun y => map_eq_zero_of_mem_coinvariantKernel pm.2, inv_top,
      eq_top_iff.2 fun y _ => let ⟨y, k⟩ := sur y; ⟨Submodule.Quotient.mk y, trivial, k⟩, fun m y _ => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y; exact pm.1 m y⟩)
  exact ⟨s', fun a b => by rw [← blk_eq (hmu β), gd a b, L'.e]; simp⟩
def Lam (μ : Fin n → ℤ) : AddSubgroup (Fin n → ℤ) := ⟨⟨⟨{y | ∀ a b, μ a = μ b → y a = y b},
  fun p q a b e => by simp [p a b e, q a b e]⟩, fun _ _ _ => rfl⟩, fun p a b e => by simp [p a b e]⟩
theorem lin {μ : Fin n → ℤ} (χ : Lam μ → ℂ) (c0 : ∀ y, χ y ≠ 0) (mul : ∀ y y', χ (y + y') = χ y * χ y')
    (h : ∀ y, (∃ a, ‖χ y‖ = qv v ^ (-(GG d c μ y.1 - HigherBlockSum μ a y.1))) ∧ ∃ a, ‖χ y‖ = qv v ^ (-(GG d c μ y.1 - Lo μ a y.1))) :
    ∃ a0 a1, (∀ y, ‖χ y‖ = qv v ^ (-(GG d c μ y.1 - HigherBlockSum μ a0 y.1))) ∧ ∀ y : Lam μ, HigherBlockSum μ a0 y.1 = Lo μ a1 y.1 := by
  let u : Lam μ →+ ℝ := AddMonoidHom.mk' (fun y => Real.logb (qv v) ‖χ y‖ + GG d c μ y.1) fun y y' => by
    simp only [mul, norm_mul, Real.logb_mul (norm_ne_zero_iff.2 (c0 _)) (norm_ne_zero_iff.2 (c0 _)), GG, AddSubgroup.coe_add,
      S_add, Pi.add_apply, Finset.sum_add_distrib]
    push_cast; ring
  let H : Fin n → Lam μ →+ ℝ := fun a => AddMonoidHom.mk' (fun y => (HigherBlockSum μ a y.1 : ℝ)) fun y y' => by
    simp only [HigherBlockSum, ← Int.cast_add, ← Finset.sum_add_distrib, AddSubgroup.coe_add, Pi.add_apply]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
  let L : Fin n → Lam μ →+ ℝ := fun a => AddMonoidHom.mk' (fun y => (Lo μ a y.1 : ℝ)) fun y y' => by
    simp only [Lo, ← Int.cast_add, ← Finset.sum_add_distrib, AddSubgroup.coe_add, Pi.add_apply]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
  have lg := fun e => Real.logb_rpow (x := e) (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'
  obtain ⟨a0, h0⟩ := avoid (fun a => u - H a) fun y => (h y).1.imp fun a e => by simp [u, H, e, lg]
  obtain ⟨a1, h1⟩ := avoid (fun a => u - L a) fun y => (h y).2.imp fun a e => by simp [u, L, e, lg]
  rw [sub_eq_zero] at h0 h1
  refine ⟨a0, a1, fun y => ?_, fun y => Int.cast_injective (α := ℝ) (DFunLike.congr_fun (h0.symm.trans h1) y)⟩
  · rw [← Real.rpow_logb (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' (norm_pos_iff.2 (c0 y))]; congr 1
    have : Real.logb (qv v) ‖χ y‖ + GG d c μ y.1 = HigherBlockSum μ a0 y.1 := DFunLike.congr_fun h0 y
    linarith
theorem Desc.step (D : Desc σ d c) (r2 : 2 ≤ β.r) (x0 : ∀ {ρ : Rp (GLv (Fin n) v)}, ρ.Good → ∃ (γ : Blocks n)
      (τ : ∀ i, Rp (GLv (γ.B i) v)), (∀ i, (τ i).Good ∧ (glD v _).Cusp (τ i).π) ∧ Emb (ParabolicInducedSpace γ τ 0) ρ)
    (red : β.r = 2 → ¬ IrrFn (ParabolicInducedSpace β σ 0)) (g : ρ.Good) (E : Emb (ParabolicInducedSpace β σ 0) ρ)
    (h : ∀ (κ x : Fin n → ℤ) z, (∀ a b, κ a = κ b → x a = x b) → HasInvariantEigenfunctional ρ.π (unipotentRadicalGL κ _) (tG v x) z →
      (∃ a, ‖z‖ = qv v ^ (-(GG d c κ x - HigherBlockSum κ a x))) ∧ ∃ a, ‖z‖ = qv v ^ (-(GG d c κ x - Lo κ a x))) : HasExponentFormula ρ d c := by
  intro κ x z hx q
  obtain ⟨s, μ, an, rf, τ, Q, gτ, cτ, pm, sur, ev⟩ := expo g.1 g.2 hx q
  set D' := (glD v (Fin n)).levi μ trivial
  let Λ := Lam μ
  choose χ hχ using fun y : Λ => D'.cen_scalar gτ.1 gτ.2 y.1 trivial fun a b r => y.2 a b r.2
  have := gτ.2.1
  obtain ⟨w, w0⟩ := exists_ne (0 : τ.Y)
  obtain ⟨w, rfl⟩ := sur w
  have tq : ∀ (y : Λ) w, Q (ρ.π (tG v y.1) w) = χ y • Q w := fun y w => by
    rw [← gl_t, ← (glD v _).levi_t (ν := μ) trivial trivial, pm.1, hχ]; rfl
  have qe : ∀ y : Λ, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL μ _) (tG v y.1) (χ y) := fun y => HasInvariantEigenfunctional.of (fun e => w0 (by simp [e])) pm.2 (tq y)
  have c0 : ∀ y, χ y ≠ 0 := fun y e => w0 (pi_eq_zero.1 (by rw [hχ y, e]; simp))
  obtain ⟨a0, a1, nm, hl⟩ := lin (v := v) (d := d) (c := c) χ c0 (fun y y' => smul_left_injective ℂ w0 (by
      simp only [← tq, mul_smul, AddSubgroup.coe_add, tG_map_add, pi_mul])) fun y => h _ _ _ y.2 (qe y)
  by_cases t : ∃ t, μ a0 < μ t
  swap
  · let y : Λ := ⟨x ∘ s, fun a b e => hx _ _ (le_antisymm (not_lt.1 fun k => (rf _ _ k).ne' e) (not_lt.1 fun k => (rf _ _ k).ne e))⟩
    have : z = χ y := smul_left_injective ℂ w0 ((ev w).symm.trans (tq y w))
    push Not at t
    rw [this, nm, GG, show y.1 = x ∘ s from rfl, modulusExponent_eq_of_refines (κ := κ ∘ s) rf (x := x ∘ s) (fun a b => hx _ _), S_perm, ← Equiv.sum_comp s x]
    simp [HigherBlockSum, fun a => (t a).not_gt, y]
  exfalso
  obtain ⟨t, ht⟩ := t
  have two := eq_or_eq_of_higherBlockSum_eq (a1 := a1) (fun y hy => hl ⟨y, hy⟩) ht
  obtain ⟨s', gd'⟩ := D.gd E gτ cτ pm sur
  have r2' : β.r = 2 := le_antisymm (by
    simpa using (Finset.card_le_card (s := Finset.univ) (t := {β.blk (s' a0), β.blk (s' a1)}) fun i _ => by
      obtain ⟨a, rfl⟩ := β.surj i; obtain ⟨a, rfl⟩ := s'.surjective a
      simpa [gd'] using two a).trans Finset.card_le_two) r2
  obtain ⟨γ, hb⟩ := exists_blocks an
  obtain rfl := D.un.eq (D.un.of_block_preserving_perm (γ := γ) (s := s') fun a b => by rw [gd', blk_eq hb]) D.pos
  have lt : ∀ a b, μ a < μ b → mu β a < mu β b := fun a b => by simp only [← not_le, ← hb, ← hmu]; exact id
  let y : Λ := ⟨mu β, fun a b e => lev ((blk_eq hb _ _).1 e)⟩
  have := D.two r2' x0 (red r2') g E (by have := qe y; rwa [← rad_blk hb] at this)
  rw [nm, Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne', GG, GG, modulusExponent_eq_of_refines lt y.2, neg_inj, sub_eq_self, Int.cast_eq_zero] at this
  refine (Finset.sum_pos' (fun a _ => ?_) ⟨t, by simp, by simpa [ht] using lt _ _ ht⟩).ne' this
  split_ifs with k
  exacts [sub_nonneg.2 (lt _ _ k).le, le_rfl]
theorem rho_two {l h : Fin β.r} (lt : l < h) (two : ∀ i, i = l ∨ i = h) :
    (β.rho l).re = Fintype.card (β.B h) / 2 ∧ (β.rho h).re = -Fintype.card (β.B l) / 2 := by
  have e : ∀ (p : Fin β.r → Prop) [DecidablePred p] i, (∀ k, p k ↔ k = i) →
      (Finset.univ.filter fun a => p (β.blk a)).card = Fintype.card (β.B i) := fun p _ i h => by
    rw [Fintype.card_subtype]; exact congrArg _ (Finset.filter_congr fun a _ => h _)
  have z : ∀ (p : Fin β.r → Prop) [DecidablePred p], (∀ k, ¬ p k) → (Finset.univ.filter fun a => p (β.blk a)).card = 0 :=
    fun p _ h => by simp [h]
  simp only [Blocks.rho]
  rw [e (l < ·) h fun k => by rcases two k with rfl | rfl <;> simp [lt, lt.ne], z (· < l) fun k => by
    rcases two k with rfl | rfl <;> simp [lt.le], z (h < ·) fun k => by rcases two k with rfl | rfl <;> simp [lt.le],
    e (· < h) l fun k => by rcases two k with rfl | rfl <;> simp [lt, lt.ne']]
  simp
theorem key : ∀ {β1 : Blocks n} {π1 : ∀ i, Rp (GLv (β1.B i) v)}, (∀ i, (π1 i).Good) → EmbedsEquivariantly₂ (ParabolicInducedSpace β1 π1 0) (ParabolicInducedSpace β σ 0) →
      ∃ A, Inv (BlockInduction₂ σ) A ∧ A ≠ ⊥ ∧ ∀ (ρ : Rp (GLv (Fin n) v)) (T : ρ.Y →ₗ[ℂ] _), Function.Injective T → EqOn ρ.π (BlockInduction₂ σ) ⊤ T →
        (∀ y, T y ∈ A) → Emb (ParabolicInducedSpace β1 π1 0) ρ := fun {β1 π1} g ⟨S, a, b, c⟩ => by
    have r := AutomorphicComparison.rightInvariant_parabolicInducedSpace β1 π1 0
    refine ⟨((AutomorphicComparison.ParabolicInducedSpace β1 π1 0).map S).comap (Submodule.subtype _), fun g f ⟨y, hy, e⟩ => ⟨_, r g y hy, (c g y).trans
      (congrArg (rt g) e)⟩, fun e => ind_ne g (eq_bot_iff.2 fun f hf => b f hf (congrArg Subtype.val
        (e.le (show (⟨_, (ind_eq σ).ge (a f hf)⟩ : leviInductionSpace _ _ (nT σ)) ∈ _ from ⟨f, hf, rfl⟩)))), fun ρ T i e m => ?_⟩
    obtain ⟨R, hR⟩ := (S ∘ₗ (AutomorphicComparison.ParabolicInducedSpace β1 π1 0).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun f e => Subtype.ext (b f f.2 e))
    have k : ∀ y, S (R (T y).1).1 = (T y).1 := fun y => by
      obtain ⟨f, hf, e⟩ := m y
      have := LinearMap.congr_fun hR ⟨f, hf⟩
      rw [← show S f = (T y).1 from e]; exact congrArg (fun w => S w.1) this
    refine ⟨Submodule.subtype _ ∘ₗ R ∘ₗ Submodule.subtype _ ∘ₗ T, fun y y' e => i (Subtype.ext ?_), fun y => (R _).2,
      fun g y => sub_eq_zero.1 (b _ (sub_mem (R _).2 (r g _ (R _).2)) ?_)⟩
    · rw [← k, ← k y']; exact congrArg S e
    · rw [map_sub, c, sub_eq_zero]; exact (k _).trans ((congrArg Subtype.val (e g y trivial)).trans (congrArg (rt g) (k y).symm))
theorem irr_in {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv (Fin n) v) V} (ha : Admis π) {A}
    (hA : Inv π A) (A0 : A ≠ ⊥) : ∃ (ρ : Rp (GLv (Fin n) v)) (T : ρ.Y →ₗ[ℂ] V), ρ.Good ∧ Function.Injective T ∧
      EqOn ρ.π π ⊤ T ∧ ∀ y, T y ∈ A := by
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 A0
  obtain ⟨y, hy, y0, iy⟩ := (glD v _).exists_generatesIrreducible_of_admissible f0 ((eqOn_val _).adm_of_inj (Submodule.subtype_injective _) ha)
  exact ⟨⟨_, sub π _ (gen_inv {y})⟩, Submodule.subtype _, ⟨smooth_sub ha.1 (gen_inv _), iy.irr y0⟩, Subtype.val_injective, eqOn_val (gen_inv _),
    fun w => (gen_le (gen_inv _) (by simpa using hy)).trans (gen_le hA (by simpa using hf)) w.2⟩
theorem Desc.irr (D : Desc σ d c) (adm : Admis (AutomorphicComparison.rightInvariant_parabolicInducedSpace β σ 0).rep) {β1 β2 : Blocks n} {π1 : ∀ i, Rp (GLv (β1.B i) v)}
    {π2 : ∀ i, Rp (GLv (β2.B i) v)} (g1 : ∀ i, (π1 i).Good) (g2 : ∀ i, (π2 i).Good) (L1 : EmbedsEquivariantly₂ (ParabolicInducedSpace β1 π1 0) (ParabolicInducedSpace β σ 0))
    (L2 : EmbedsEquivariantly₂ (ParabolicInducedSpace β2 π2 0) (ParabolicInducedSpace β σ 0)) :
    ∃ ρ, Rp.Good ρ ∧ Emb (ParabolicInducedSpace β1 π1 0) ρ ∧ Emb (ParabolicInducedSpace β2 π2 0) ρ ∧ Emb (ParabolicInducedSpace β σ 0) ρ := by
  obtain ⟨A, hA, A0, a⟩ := key g1 L1
  obtain ⟨B, hB, B0, b⟩ := key g2 L2
  have adm' : Admis (BlockInduction₂ σ) := (fun P (h : IsRightInvariantSpace P) (e : P = AutomorphicComparison.ParabolicInducedSpace β σ 0) => (by subst e; exact adm : Admis h.rep)) _ _ (ind_eq σ)
  obtain ⟨ρ, T, g, i, e, m⟩ := irr_in adm' (A := A ⊓ B) (fun g f h => ⟨hA g f h.1, hB g f h.2⟩) (D.inter hA hB A0 B0)
  exact ⟨ρ, g, a _ _ i e fun y => (m y).1, b _ _ i e fun y => (m y).2, Submodule.subtype _ ∘ₗ T,
    Subtype.val_injective.comp i, fun y => (ind_eq σ).le (T y).2, fun g y => congrArg Subtype.val (e g y trivial)⟩
theorem exists_central_scalar_QE_iff (g : ρ.Good) (m : ℤ) : ∃ ω : ℂ, ρ.π (tG v fun _ => m) = ω • 1 ∧
    ∀ z, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL 0 _) (tG v fun _ => m) z ↔ z = ω := by
  obtain ⟨ω, h⟩ := (glD v _).cen_scalar g.1 g.2 (fun _ => m) trivial fun _ _ _ => rfl
  rw [gl_t] at h
  refine ⟨ω, h, fun z => ⟨fun ⟨l, l0, _, b⟩ => ?_, fun e => HasInvariantEigenfunctional.of (q := LinearMap.id) (have := g.2.1; one_ne_zero)
    (fun u hu y => by rw [show u = 1 from (glD v _).U_zero.le hu]; simp) (by simp [h, e])⟩⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  exact mul_right_cancel₀ hy (by simpa [h] using (b y).symm)
theorem CE_sum_of_emb (g : ρ.Good) (E : Emb (ParabolicInducedSpace β σ 0) ρ) {e : Fin β.r → ℝ} (h : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) :
    HasCentralExponent ρ (∑ a, e (β.blk a)) := fun m => by
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 E
  obtain ⟨ω, a, b⟩ := exists_central_scalar_QE_iff g m
  obtain ⟨z, c, d⟩ := exists_QE_norm_eq_of_radGL_le (κ := 0) (x := fun _ => m) q0 hq h (fun _ _ _ => rfl) ((glD v _).U_zero.le.trans bot_le)
  exact ⟨ω, a, by rw [← (b z).1 c, d]; simp [S, Finset.mul_sum]⟩
theorem HasExponentFormula.ce {d : ℝ} (g : ρ.Good) (h : HasExponentFormula ρ d c) : HasCentralExponent ρ (n * c) := fun m => by
  obtain ⟨ω, a, b⟩ := exists_central_scalar_QE_iff g m
  exact ⟨ω, a, by rw [h _ _ _ (fun _ _ _ => rfl) ((b ω).2 rfl)]; congr 1; simp [S]; ring⟩
theorem HasCentralExponent.uniq {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι v)} (g : ρ.Good) {e e'} (h : HasCentralExponent ρ e) (h' : HasCentralExponent ρ e') :
    e = e' := by
  obtain ⟨ω, a, b⟩ := h 1; obtain ⟨ω', a', b'⟩ := h' 1
  have := g.2.1
  rw [smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ ρ.Y)) (a.symm.trans a'), b',
    Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'] at b
  simpa using b.symm
theorem HasExponentFormula.sq (n0 : 0 < n) (d0 : 0 < d) (g : ρ.Good) (h : HasExponentFormula ρ d 0) : ∃ δ : SqInt v (Fin n), IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ) := by
  refine conv n0 g (fun μ _ c => ?_) fun c z q => ?_
  · obtain ⟨ω, a, b⟩ := h.ce g (μ ⟨0, n0⟩)
    exact ⟨ω, by simpa using b, by rw [gl_t, show μ = fun _ => μ ⟨0, n0⟩ from funext fun a => c _ _ trivial, a]⟩
  · rw [h _ _ _ (fun _ _ => id) q, ← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ v).le]
    refine Real.rpow_lt_rpow_of_exponent_lt (one_lt_residueCard₇ v) ?_
    obtain ⟨b, hb⟩ := c.2
    have : 0 < S (ε c) (ε c) := Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> omega)
      ⟨c.1, by simp, Finset.sum_pos' (fun b _ => by split_ifs <;> omega) ⟨b, by simp, by simp [ε, hb.not_ge]⟩⟩
    have : (0 : ℝ) < 1 / d * S (ε c) (ε c) := by positivity
    push_cast; linarith
theorem hc_cusp (n0 : 0 < n) (hc : (glD v _).Cusp ρ.π) (g : ρ.Good) (ce : HasCentralExponent ρ (n * c)) (d : ℝ) : HasExponentFormula ρ d c := fun κ x z hx q => by
  have k : ∀ a b, κ a = κ b := fun a b => by_contra fun e => q.ne_top (hc κ trivial fun c => e (c a b trivial))
  obtain ⟨m, rfl⟩ : ∃ m, x = fun _ => m := ⟨x ⟨0, n0⟩, funext fun a => hx _ _ (k _ _)⟩
  obtain ⟨ω, a, b⟩ := ce m
  obtain ⟨l, l0, -, e⟩ := q
  obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  rw [mul_right_cancel₀ hy (show z * l y = ω * l y by simpa [a] using (e y).symm), b]; congr 1; simp [S]; ring
theorem sq_emb (δ : SqInt v (Fin n)) (E : Emb (ParabolicInducedSpace β σ 0) (AutomorphicComparison.squareIntegrableRep δ)) {e : Fin β.r → ℝ} (mo : Monotone e)
    (h : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (i0 : Fin β.r) (h0 : ∀ i, i0 ≤ i) : (∀ i, i = i0) ∧ e i0 = 0 := by
  have g := AutomorphicComparison.sq_good δ
  obtain ⟨a0, rfl⟩ := β.surj i0
  have z : ∑ a, e (β.blk a) = 0 := by
    obtain ⟨ω, a, b⟩ := CE_sum_of_emb g E h 1
    obtain ⟨y, hy⟩ := @exists_ne _ δ.irr.1 0
    have := congrArg norm (δ.ip_inv (tG v fun _ => 1) y y)
    have y0 : δ.ip y y ≠ 0 := fun e => by simpa [e] using δ.ip_pos y hy
    simp only [show δ.π _ = _ from a, LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, smul_eq_mul, norm_mul,
      RingHom.id_apply, Complex.norm_conj, ← mul_assoc, b, ← Real.rpow_add (residueCard_pos₃ v)] at this
    have := mul_right_cancel₀ (norm_ne_zero_iff.2 y0) (this.trans (one_mul _).symm)
    rw [← Real.rpow_zero (qv v), Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'] at this
    push_cast at this; linarith
  by_cases all : ∀ i, i = β.blk a0
  · exact ⟨all, by simpa [all (β.blk _), a0.pos.ne'] using z⟩
  exfalso
  obtain ⟨i, hi⟩ := not_forall.1 all
  obtain ⟨a1, rfl⟩ := β.surj i
  let κ : Fin n → ℤ := fun a => if β.blk a = β.blk a0 then 1 else 0
  have rf : ∀ a b, κ a < κ b → mu β a < mu β b := fun a b => by
    have := h0 (β.blk a); simp only [κ, mu, Fin.ext_iff, Fin.le_def] at *; split_ifs <;> omega
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 E
  obtain ⟨w, c, d⟩ := exists_QE_norm_eq_of_radGL_le (κ := κ) (x := κ) q0 hq h (fun a b e => by simp only [κ, e])
    fun u hu => mem_unipotentRadicalGL.2 fun a b e => mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e)
  obtain ⟨c0, c1, c2⟩ := exists_isModulus_unipotent_torus (v := v) κ κ
  have := norm_sq_lt_of_QE_of_not_cen (glD v _) (normalizedHaar _ (IntegralGLSubgroup v (Fin n))) δ.smooth δ.irr δ.ip δ.ip_pos δ.ip_inv (S := {g | ‖g.val.det‖ = 1}) (fun g hg => by
    have := (glD v _).blockNorm_eq_one_of_mem (p := fun _ => True) (fun _ _ _ => Iff.rfl) hg
    rwa [JD.bn, show (glD v _).bm (fun _ => True) g = g.val.submatrix (Equiv.subtypeUnivEquiv fun _ => trivial)
      (Equiv.subtypeUnivEquiv fun _ => trivial) from rfl, det_submatrix_equiv_self] at this)
    (fun x => δ.sq x x) trivial (fun c => by simpa [κ, hi] using c a0 a1 trivial) c2 (gl_t (v := v) κ ▸ c)
  rw [d, c1, modulusExponent_eq_of_refines rf fun _ _ => id, ← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ v).le,
    Real.rpow_lt_rpow_left_iff (one_lt_residueCard₇ v)] at this
  have p : 0 < e (β.blk a0) := not_le.1 fun k => by
    have : ∑ a, κ a * e (β.blk a) ≤ 0 := Finset.sum_nonpos fun a _ => by simp only [κ]; split_ifs with c <;> simp [c, k]
    push_cast at *; linarith
  exact (Finset.sum_pos (fun a _ => p.trans_le (mo (h0 _))) ⟨a0, by simp⟩).ne' z
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
