import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.DescendingProductExponents
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.UnlinkedSegments
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LanglandsEmbedding
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac Module LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' x : Fin n → ℤ} {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} {z : ℂ}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
def CellContributes (DM : JD v (Fin n) M) (σ : Representation ℂ M W) (ν μ μ' x : Fin n → ℤ) (z : ℂ) (s : Equiv.Perm (Fin n)) : Prop :=
  ∃ z', Ex σ (DM.U (μ' ∘ s.symm)) (DM.t (x ∘ s.symm)) z' ∧
    ‖z‖ = qv v ^ (-(SS' ν μ' 0 x - SS' ν μ' (μ ∘ s) x : ℝ)) * ‖z'‖
theorem geometric_lemma_filtration (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (μ') (hx : ∀ a b, ν a = ν b → μ' a = μ' b → x a = x b) (z) : ∃ (N : ℕ)
    (A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ)) (s : Fin N → Equiv.Perm (Fin n)), A 0 = ⊥ ∧ A N = ⊤ ∧
    (∀ i : Fin N, A i ≤ A (i + 1)) ∧ (∀ i, ∀ q ∈ D.P μ', ∀ f ∈ A i, leviInducedRepresentation j (D.U μ) σ q f ∈ A i) ∧ (∀ i a, ν (s i a) = ν a) ∧
    (∀ i k, (∀ a, μ (s i a) = μ (s k a)) → i = k) ∧
    ∀ i : Fin N, (¬ CellContributes DM σ ν μ μ' x z (s i) → ∃ p : ℂ[X], p.eval z ≠ 0 ∧ ∀ f ∈ A (i + 1) ⊔ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ'),
        aeval (leviInducedRepresentation j (D.U μ) σ (D.t x)) p f ∈ A i ⊔ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ')) ∧
      ((∀ a b, ν a = ν b → μ (s i a) = μ (s i b) → μ' a = μ' b) → ∃ Φ, Semi L σ μ' (s i) (A i) (A (i + 1)) Φ) := by
  obtain ⟨N, s, h1, c, h0⟩ : ∃ (N : ℕ) (s : Fin N → Equiv.Perm (Fin n)), (∀ j a, ν (s j a) = ν a) ∧
      (WhittakerFunctionals.Cells (D.P μ) (D.P μ') fun j => D.w (s j)) ∧ ∃ i, s i = 1 := by
    obtain ⟨N, s, h1, c⟩ := L.gt.cells μ μ'
    obtain ⟨i, hi⟩ := c.cov (D.w 1)
    refine ⟨N, Function.update s i 1, fun k a => ?_, c.congr fun k => ?_, i, by simp⟩ <;> by_cases e : k = i
    · simp [e]
    · simp [e, h1]
    · simpa [e] using hi
    · simpa [e] using WhittakerFunctionals.self_mem_doubleCoset₂ _
  set E : Representation ℂ (D.P μ) W := σ.comp L.pm
  set X := leviInducedRepresentation j (D.U μ) σ
  let O := WhittakerFunctionals.OO (D.P μ) (D.P μ') fun j => D.w (s j)
  let A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun i => (compactInductionSubmodule E (O i)).comap (Submodule.subtype _)
  have hE := L.E_smooth hs
  have cE : ∀ a, EqOn σ σ ⊤ a → ∀ p, a * E p = E p * a := fun a ha p => LinearMap.ext fun y => ha _ y trivial
  have st : ∀ i, ∀ q ∈ D.P μ', ∀ f ∈ A i, X q f ∈ A i := fun i q hq f hf => rt_mem_compactInductionSubmodule hf fun g hg => by
    simp only [O, WhittakerFunctionals.OO, Set.mem_iUnion, mem_Z] at hg ⊢
    obtain ⟨k, hk, a, ha, b, hb, e⟩ := hg
    exact ⟨k, hk, a, ha, b * q⁻¹, mul_mem hb (inv_mem hq), by rw [← mul_assoc, ← e]; simp⟩
  have up : ∀ {O'} {f}, f ∈ compactInductionSubmodule E O' → f ∈ leviInductionSpace j (D.U μ) σ := fun h => L.mem_induced_iff_mem_compactInduction.2 (WhittakerFunctionals.mem_compactInduction_univ h)
  refine ⟨N, A, s, eq_bot_iff.2 fun f hf => Subtype.ext (funext fun g => by_contra fun e => by
    simpa [O, WhittakerFunctionals.OO] using hf.2.2.2 g e), eq_top_iff.2 fun f _ => by simpa [A, O, c.top] using L.mem_induced_iff_mem_compactInduction.1 f.2,
    fun i f hf => ⟨hf.1, hf.2.1, hf.2.2.1, fun g e => (WhittakerFunctionals.OO_succ_eq_union_doubleCoset (G := G) i).ge (Or.inl (hf.2.2.2 g e))⟩, st,
    h1, fun i k e => by_contra fun ne => c.ne i k ne (mem_Z.2
      ⟨D.w (s i) * (D.w (s k))⁻¹, fun a b hab => ?_, 1, one_mem _, by simp⟩), fun i => ?_⟩
  · obtain ⟨b, rfl⟩ := (s k).surjective b
    have := mul_permGL (s k) (D.φ (D.w (s i) * (D.w (s k))⁻¹)) a b
    rw [← L.gt.φ_w (h1 k), ← map_mul, inv_mul_cancel_right, L.gt.φ_w (h1 i)] at this
    rw [← this]; exact one_apply_ne fun e' => by rw [← e, ← show a = s i b from e'] at hab; exact lt_irrefl _ hab
  have ge := L.gt.geo h1 c i
  have pw := L.gt.Pw (μ := μ) (h1 i)
  have hA : ∀ f : leviInductionSpace j (D.U μ) σ, f ∈ A (i + 1) ↔ f.1 ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)) :=
    fun f => by rw [← WhittakerFunctionals.OO_succ_eq_union_doubleCoset i]; rfl
  have tr : ∀ f : leviInductionSpace j (D.U μ) σ, f.1 ∈ compactInductionSubmodule E (O i) ⊔ Submodule.span ℂ {x | ∃ y ∈ D.U μ', ∃ h ∈ compactInductionSubmodule E
      (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)), x = rt y h - h} → f ∈ A i ⊔ cv X (D.U μ') := fun f hf => by
    have : f.1 ∈ (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _) := by
      revert hf; generalize f.1 = z; revert z
      refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _))
        (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, hy, h, hh, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
    obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a
  refine ⟨fun no' => ?_, fun fine => ?_⟩
  · have no := fun z' e k => no' ⟨z', e, k⟩
    have tL := D.t_L (L.gt.all x)
    have tc : ∀ y ∈ cv X (D.U μ'), X (D.t x) y ∈ cv X (D.U μ') := fun y => D.torus_apply_mem_jacquetKernel (L.gt.all x)
    obtain ⟨a, a1, a2⟩ := L.gt.mod_t μ' 0 x
    obtain ⟨b, b1, b2⟩ := L.gt.mod_t μ' (μ ∘ s i) x
    rw [show D.U μ' ⊓ D.P 0 = D.U μ' from inf_eq_left.2 fun x _ a b e => by simp at e] at a2
    set d : ℂ := ((a : ℝ) : ℂ) / ((b : ℝ) : ℂ)
    have dn : d = ((qv v ^ (-(SS' ν μ' 0 x - SS' ν μ' (μ ∘ s i) x : ℝ)) : ℝ) : ℂ) := by
      rw [neg_sub', Real.rpow_sub (residueCard_pos₃ v), ← a1, ← b1, Complex.ofReal_div]
    have dp := Real.rpow_pos_of_pos (residueCard_pos₃ v) (-(SS' ν μ' 0 x - SS' ν μ' (μ ∘ s i) x : ℝ))
    have d0 : d ≠ 0 := dn ▸ Complex.ofReal_ne_zero.2 dp.ne'
    obtain ⟨p, hp⟩ := not_forall.1 fun e : Ex σ (DM.U (μ' ∘ (s i).symm)) (DM.t (x ∘ (s i).symm)) (d⁻¹ * z) =>
      no _ e (by rw [norm_mul, norm_inv, dn, Complex.norm_of_nonneg dp.le, mul_inv_cancel_left₀ dp.ne'])
    rw [Classical.not_imp] at hp
    have tP := pw.ge (D.L_le _ (tL _))
    have et : rho E (D.w (s i)) (D.t x) = σ (DM.t (x ∘ (s i).symm)) := by
      have : D.w (s i) * D.t x * (D.w (s i))⁻¹ = j (DM.t (x ∘ (s i).symm)) := D.emb.injective (Units.ext (Matrix.ext fun a b => by
        obtain ⟨a, rfl⟩ := (s i).surjective a; obtain ⟨b, rfl⟩ := (s i).surjective b
        rw [L.gt.w_conj' (h1 i), L.t, D.φ_t (L.gt.all _), D.φ_t (L.gt.all _)]; simp [uniformizerTorus_val, diagonal_apply]))
      rw [rho_eq tP]; simp only [this, E, MonoidHom.comp_apply, L.pm_apply_j]
    refine ⟨p.comp (C d⁻¹ * Polynomial.X), by simpa using hp.2, ?_⟩
    refine sup_le (c := (A i ⊔ cv X (D.U μ')).comap (aeval (X (D.t x)) _)) (fun f hf => ?_)
      fun y hy => Submodule.mem_sup_right (G2.aeval_mem tc _ y hy)
    have hf' : f.1 ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)) := by rw [← WhittakerFunctionals.OO_succ_eq_union_doubleCoset i]; exact hf
    have := low ge (B := cv σ (DM.U (μ' ∘ (s i).symm))) (fun r hr y => by
      rw [rho_eq hr.2]
      refine action_sub_mem_coinvariantsKer (π := σ) (mem_unipotentRadicalGL.2 fun a b e => ?_) y
      have := (L.gt.weyl_conj_mem_unipotent_iff (μ := μ' ∘ (s i).symm) (h1 i)).2 (show r ∈ _ by simpa [Function.comp_def] using hr.1)
      rw [L.leviComponent_val, ← leviPartMatrix_one (μ := μ)]; simp only [leviPartMatrix, of_apply]; split_ifs
      exacts [mem_unipotentRadicalGL.1 this a b e, rfl]) hE (fun ℓ hℓ => coinvariantsKer_le₂ fun m hm y => by
      have hp := D.L_le μ (L.mem m)
      have e : D.w (s i) * ((D.w (s i))⁻¹ * j m * D.w (s i)) * (D.w (s i))⁻¹ = j m := by group
      have h2 : (D.w (s i))⁻¹ * j m * D.w (s i) ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e.symm ▸ hp)
      have := hℓ _ ⟨by simpa [Function.comp_def] using (L.gt.weyl_conj_mem_unipotent_iff (μ := μ' ∘ (s i).symm) (h1 i)).1 (e.symm ▸ L.U.2 hm), h2⟩ y
      rw [rho_eq h2] at this
      simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
      simpa [sub_eq_zero] using this) (D.L_le _ (tL μ')) tP (fun q hq => by
      obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec (L.gt.all μ') hq
      have cm := congrArg Subtype.val ((D.levi μ' (L.gt.all μ')).t_cen (L.gt.all x)
        (fun a b r => hx a b ((L.gt.r a b).1 r.1) r.2) ⟨l, hl⟩)
      simp only [Subgroup.coe_mul, D.levi_t _ (L.gt.all x)] at cm
      convert mul_mem (D.conj_mem_unipotentRadical₂ μ' _ (inv_mem (D.L_le _ (tL μ'))) u hu) (inv_mem hu) using 1
      rw [mul_assoc _ (u * l), mul_assoc u, ← cm]; group) (fun y hy => et ▸ DM.torus_apply_mem_jacquetKernel (L.gm.all _) hy) a2 b2
      (p.comp (C d⁻¹ * Polynomial.X)) (fun y => by
        rw [comp_eq_aeval, ← aeval_algHom_apply, et]
        show aeval (aeval (d • σ (DM.t (x ∘ (s i).symm))) (C d⁻¹ * Polynomial.X)) p y ∈ _
        simpa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ d0, mul_inv_cancel₀ d0] using hp.1 y) hf'
    rw [← show ∀ p, (aeval (X (D.t x)) p f).1 = aeval (rtL (D.t x)) p f.1 from fun p => aeval_int (T := Submodule.subtype _)
      (C := ⊤) (by simp) (fun _ _ => rfl) p f trivial] at this
    rw [Submodule.mem_comap]
    generalize aeval (X (D.t x)) (p.comp (C d⁻¹ * Polynomial.X)) f = g at this
    have : g.1 ∈ (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _) := by
      revert this; generalize g.1 = z; revert z
      refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _))
        (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, hy, h, hh, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
    obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a
  have rU : ∀ r ∈ D.U (μ ∘ s i), ∀ y, rho E (D.w (s i)) r y = y := fun r hr y => by
    rw [rho_eq (pw.ge (D.U_le _ hr))]
    exact (congrArg (fun m => σ m y) (L.leviComponent_unipotent ((L.gt.weyl_conj_mem_unipotent_iff (h1 i)).2 hr) _)).trans (by simp)
  have tv : ∀ r ∈ D.U μ' ⊓ Pw (D.P μ) (D.w (s i)), ∀ y, rho E (D.w (s i)) r y = y := fun r hr => rU r (mem_unipotentRadicalGL.2 fun a b e => by
    by_cases c : ν a = ν b ∧ μ (s i a) = μ (s i b)
    · exact mem_unipotentRadicalGL.1 hr.1 a b (fine a b c.1 c.2).le
    · rw [one_apply_ne (by rintro rfl; simp at c)]
      by_cases c' : ν a = ν b
      · exact pw.le hr.2 a b (lt_of_le_of_ne e fun e' => c ⟨c', e'⟩)
      · exact D.blk r a b fun r => c' ((L.gt.r a b).1 r))
  obtain ⟨Φ, p1, p2, p3, p4, p5, p6⟩ := ge.phi tv hE
  have inv : ∀ f ∈ A (i + 1), ∀ u ∈ D.U μ', Φ (X u f).1 = Φ f.1 := fun f hf u hu => p3 u hu _ ((hA f).1 hf)
  refine ⟨Φ ∘ₗ Submodule.subtype _, fine, fun f hf h => ?_, fun f hf h => tr f (p5 _ ((hA f).1 hf) h), inv,
    fun f hf u hu => ?_, fun a ha f hf => p4 a (cE a ha) _ ((hA f).1 hf), fun M' _ _ _ DM' j' lam' L' g f hf m => ?_,
    fun h _ => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    have ha' : a ∈ A (i + 1) := (hA a).2 ⟨ha.1, ha.2.1, ha.2.2.1, fun g e => Or.inl (ha.2.2.2 g e)⟩
    rw [map_add, show (Φ ∘ₗ Submodule.subtype _) a = 0 from p1 _ ha, zero_add]
    exact (D.exh (L.gt.all μ')).kill (smooth_leviInducedRepresentation _) (fun u hu => st _ u (D.U_le _ hu)) _ (fun u hu f hf => inv f hf u hu)
      (by simpa using sub_mem hf ha') hb
  · obtain ⟨k, hk⟩ := D.shrink (isCompact_singleton (x := u)) (by simpa using hu.1) one_pos
    have hJ := hk _ (L.gt.all _) (D.gap_nsmul _ k) u rfl
    have ho : IsOpen ((D.J 1).comap (MulAut.conj (D.t (k • μ ∘ s i))).toMonoidHom : Set G) :=
      (D.J_open 1).preimage (f := fun x => D.t (k • μ ∘ s i) * x * (D.t (k • μ ∘ s i))⁻¹) (by fun_prop)
    have uP := pw.ge (D.U_le _ hu.1)
    have n1 := norm_iff (D.conj_mem_unipotentRadical₂ μ') (D.L_le _ hu.2)
    have := p2 u (D.L_le _ hu.2) uP 1 1 (mod_one ge.hν ge.cV n1 ho (D.isCompact_conj_congruenceSubgroup _ 1) hJ)
      (mod_one ge.hν₁ ge.cW (fun x => and_congr (n1 x) (((Pw _ _).mul_mem_cancel_right uP).trans
        ((Pw _ _).mul_mem_cancel_left (inv_mem uP))).symm) ho (D.isCompact_conj_congruenceSubgroup _ 1) hJ) _ ((hA f).1 hf)
    simpa [rU u hu.1] using this
  · have e := L.levi_embedding_weyl_conj L' g (h1 i) m
    have hl : ∀ m, j' m ∈ D.P (μ ∘ s i) := fun m => pw.le (mem_conjSubgroup_iff_mul_mul_inv.2 (L.levi_embedding_weyl_conj L' g (h1 i) m ▸ D.L_le μ (L.mem _)))
    obtain ⟨a, a1, a2⟩ := L'.mod (l := 0) (fun m a b e => by simp at e) m
    obtain ⟨b, b1, b2⟩ := L'.mod hl m
    rw [show D.U μ' ⊓ D.P 0 = D.U μ' from inf_eq_left.2 fun x _ a b e => by simp at e] at a2
    have := p2 _ (D.L_le _ (L'.mem m)) (pw.ge (hl m)) a b a2 b2 _ ((hA f).1 hf)
    rw [rho_eq (pw.ge (hl m))] at this
    simp only [← e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
    refine (congrArg _ this).trans ?_
    rw [smul_smul, leviModulus_eq_leviHalfSumRealCharacter, leviModulus_eq_leviHalfSumRealCharacter, a1, b1]; congr 1
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_inj]
    have key := char_ext L'.gm ⟨⟨fun m => leviHalfSumRealCharacter DM' ν μ' m * (rch DM' (fun x => -(SS' ν μ' 0 x : ℝ)) (fun x y => by
      rw [leviRootSum_add]; push_cast; ring) m / rch DM' (fun x => -(SS' ν μ' (μ ∘ s i) x : ℝ)) (fun x y => by
      rw [leviRootSum_add]; push_cast; ring) m) / leviHalfSumRealCharacter DM ν μ (cw L.gm L'.gm g m), by simp⟩, fun a b => by
        simp only [map_mul]; ring⟩ (fun m => div_pos (mul_pos (leviRealCharacter_pos _ _ _) (div_pos (leviRealCharacter_pos _ _ _) (leviRealCharacter_pos _ _ _)))
        (leviRealCharacter_pos _ _ _)) (fun k hk => by
        simp [leviHalfSumRealCharacter, realCharacter_eq_one_of_mem_normOne _ _ (DM'.K_le_G0 hk), realCharacter_eq_one_of_mem_normOne _ _ (DM.K_le_G0 (weylConjugation_mem_maximalCompact L.gm L'.gm g hk))]) (fun x c => by
        obtain ⟨x, rfl⟩ : ∃ y, x = y ∘ s i := ⟨x ∘ (s i).symm, by ext; simp⟩
        have := SS'_key (ν := ν) (μ := μ') (l := μ ∘ s i) (fun a b e => ⟨fun e' => ((L.e _ _).1 ((g a b).2
          ((L'.e a b).2 ⟨e, e'⟩))).2, fine a b e⟩) (x ∘ s i)
        rw [leviRootSum_comp_perm (h1 i)] at this
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, weylConjugation_torus, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ (L'.gm.all _) c,
          realCharacter_torus_eq_rpow _ _ (L.gm.all _) ((cen_comp_iff L.gm L'.gm g).1 c), ← Real.rpow_sub (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]
        rw [← Real.rpow_zero (qv v)]; congr 1
        have : ((SS' ν μ' 0 (x ∘ s i) + SS' ν μ 0 x : ℤ) : ℝ) = (2 * SS' ν μ' (μ ∘ s i) (x ∘ s i) : ℤ) := by rw [this]
        push_cast at this; linarith) m
    exact (div_eq_one_iff_eq (leviRealCharacter_pos _ _ _).ne').1 key
  · obtain ⟨y, y0⟩ := exists_ne (0 : W)
    obtain ⟨m0, hm0, hy⟩ := DM.exists_mem_fixedVectors_congruence hs y
    obtain ⟨m1, -, h2⟩ := D.exists_J (((continuous_const_mul (D.w (s i))).isOpen_preimage _ ge.op').mem_nhds
      (by simpa using Or.inr (WhittakerFunctionals.self_mem_doubleCoset₂ _)))
    have wK := L.gt.w_K (h1 i)
    obtain ⟨f, f1, f2, f3⟩ := WhittakerFunctionals.exists_sec (E := E) (D.w (s i)) y (D.J (m0 + m1)) (D.J_open _) (D.J_cpt _) fun p hp =>
      hy _ (L.pm_mem_J hm0 p (by simpa [mul_assoc] using D.J_conj wK (D.J_anti (Nat.le_add_right _ _) hp)))
    have hf : f ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)) :=
      ⟨f1.1, f1.2.1, f1.2.2.1, fun g e => by
        obtain ⟨p, hp⟩ := by_contra fun h => e (f3 g h)
        rcases h2 _ (D.J_anti (Nat.le_add_left _ _) hp) with h | h
        · exact .inl (by simpa [mul_assoc] using ge.st p p.2 1 (one_mem _) _ h)
        · obtain ⟨a, ha, b, hb, e⟩ := mem_Z.1 h
          exact .inr (mem_Z.2 ⟨p * a, mul_mem p.2 ha, b, hb, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩)⟩
    refine ⟨⟨f, up hf⟩, (hA _).2 hf, p6 f hf y (D.J (m0 + m1) ⊓ D.U μ') ⟨inf_le_right, (D.J_cpt _).inter_right ge.cV, _,
      (D.J_open (m0 + m1)).mem_nhds (one_mem _), fun x a b => ⟨a, b⟩⟩ (fun x hx e => ?_)
      (fun x hx => by simpa using f2 1 x hx.1) y0⟩
    rcases h with h | h
    · exact ⟨x, ⟨hx, pw.ge (h hx)⟩, 1, one_mem _, by simp⟩
    · obtain ⟨p, hp⟩ := by_contra fun h => e (f3 _ h)
      obtain ⟨u, hu, p', hp', e'⟩ := D.iwahori (μ := -(μ ∘ s i)) (by omega) (L.gt.all _) (inv_mem hp)
      have h3 : x * u ∈ D.P (- -(μ ∘ s i)) := by
        rw [show x * u = (D.w (s i))⁻¹ * p * D.w (s i) * p'⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e']; group]
        exact mul_mem (by rw [neg_neg, ← pw, mem_conjSubgroup_iff_mul_mul_inv]; simp [mul_assoc]) (inv_mem hp'.1)
      have := rad_opp (mul_mem (h.le hx) hu.1 : x * u ∈ D.U _) h3
      refine ⟨1, one_mem _, x, ⟨?_, hx⟩, by simp⟩
      rw [eq_inv_of_mul_eq_one_left (D.emb.injective (this.trans (map_one _).symm))]; exact (D.J _).inv_mem hu.2
end LocalHarmonicAnalysis.GeometricLemma
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac Module LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' x : Fin n → ℤ} {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} {z : ℂ}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem fac_ker {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (f : A →ₗ[ℂ] B) (g : A →ₗ[ℂ] C) (h : ∀ a, f a = 0 → g a = 0) : ∃ k : B →ₗ[ℂ] C, ∀ a, k (f a) = g a := by
  obtain ⟨k, e⟩ := LinearMap.exists_extend (((LinearMap.ker f).liftQ g h) ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨k, fun a => (LinearMap.congr_fun e ⟨f a, a, rfl⟩).trans ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]; rfl
theorem theta (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM' j' ν lam' μ') (hs : Smooth σ)
    (hx : ∀ a b, ν a = ν b → μ' a = μ' b → x a = x b) (m0 : Fin n → ℤ)
    (H : ∀ s : Equiv.Perm (Fin n), (∀ a, ν (s a) = ν a) → CellContributes DM σ ν μ μ' x z s → Gd lam lam' s ∧ ∀ a, μ (s a) = m0 a) :
    ∃ p : ℂ[X], p.eval z ≠ 0 ∧ ((∀ f, aeval (leviInducedRepresentation j (D.U μ) σ (D.t x)) p f ∈ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ')) ∨
      ∃ s, ∃ g : Gd lam lam' s, (∀ a, μ (s a) = m0 a) ∧ ∃ Θ : leviInductionSpace j (D.U μ) σ →ₗ[ℂ] W,
        (∀ f m, (dl DM' ν μ' m : ℂ) • Θ (leviInducedRepresentation j (D.U μ) σ (j' m) f) =
          (dl DM ν μ (cw L.gm L'.gm g m) : ℂ) • σ (cw L.gm L'.gm g m) (Θ f)) ∧
        ∀ f, Θ f = 0 → aeval (leviInducedRepresentation j (D.U μ) σ (D.t x)) p f ∈ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ')) := by
  obtain ⟨N, A, s, a0, aN, mo, st, h1, un, K⟩ := geometric_lemma_filtration L hs μ' hx z
  set X := leviInducedRepresentation j (D.U μ) σ
  set c := cv X (D.U μ')
  have jP : ∀ m, j' m ∈ D.P μ' := fun m => D.L_le _ (L'.mem m)
  have tP : D.t x ∈ D.P μ' := L'.t x ▸ jP _
  have pc : ∀ q ∈ D.P μ', ∀ f ∈ c, X q f ∈ c := fun q hq f => action_mem_coinvariantsKer_of_conj (D.conj_mem_unipotentRadical₂ _ _ hq)
  have tA : ∀ i, ∀ f ∈ A i ⊔ c, X (D.t x) f ∈ A i ⊔ c := fun i => sup_le (c := (A i ⊔ c).comap (X (D.t x)))
    (fun f hf => Submodule.mem_sup_left (st i _ tP f hf)) fun f hf => Submodule.mem_sup_right (pc _ tP f hf)
  have lw : ∀ a b, a + b ≤ N → (∀ i : Fin N, a ≤ i → i < a + b → ¬ CellContributes DM σ ν μ μ' x z (s i)) →
      ∃ p : ℂ[X], p.eval z ≠ 0 ∧ ∀ f ∈ A (a + b) ⊔ c, aeval (X (D.t x)) p f ∈ A a ⊔ c := fun a b le h => by
    obtain ⟨p, p0, hp⟩ := lower (T := X (D.t x)) {z} (fun i => A (a + i) ⊔ c) b (fun i => tA _) fun i hi =>
      ((K ⟨a + i, by omega⟩).1 (h _ (by simp) (by simpa))).imp fun p e => ⟨by simpa using e.1, e.2⟩
    exact ⟨p, p0 z rfl, hp⟩
  by_cases ex : ∃ k, CellContributes DM σ ν μ μ' x z (s k)
  swap
  · obtain ⟨p, p0, hp⟩ := lw 0 N (by simp) fun i _ _ e => ex ⟨i, e⟩
    exact ⟨p, p0, .inl fun f => by simpa [a0] using hp f (by simp [aN])⟩
  obtain ⟨k, hk⟩ := ex
  obtain ⟨g, e0⟩ := H _ (h1 k) hk
  have ne : ∀ i, i ≠ k → ¬ CellContributes DM σ ν μ μ' x z (s i) := fun i c e => c (un _ _ fun a => ((H _ (h1 i) e).2 a).trans (e0 a).symm)
  obtain ⟨p1, q1, r1⟩ := lw 0 k (by simp) fun i _ b => ne i (by rintro rfl; simp at b)
  obtain ⟨p2, q2, r2⟩ := lw (k + 1) (N - (k + 1)) (by omega) fun i b _ => ne i (by rintro rfl; simp at b)
  rw [show k + 1 + (N - (k + 1)) = N by omega, aN] at r2
  rw [zero_add, a0, bot_sup_eq] at r1
  obtain ⟨Φ, S⟩ := (K k).2 fun a b e1 e2 => ((L'.e a b).1 ((g a b).1 ((L.e _ _).2 ⟨by rw [h1, h1, e1], e2⟩))).2
  have ev := S.eqv M' DM' j' lam' L' g
  have k0 : ∀ f ∈ A (k + 1), Φ f = 0 → f ∈ A k ⊔ c := fun f hf z => S.sep f hf fun q hq => by
    obtain ⟨m, u, hu, rfl⟩ := L'.dec hq
    have := ev _ (st _ _ (D.U_le _ hu) f hf) m
    rw [S.inv f hf u hu, z, map_zero, smul_zero, smul_eq_zero, ← pi_mul] at this
    exact this.resolve_left (Units.ne_zero _)
  obtain ⟨Ψ, hΨ⟩ := fac_ker (c.mkQ ∘ₗ (A (k + 1)).subtype) (Φ ∘ₗ (A (k + 1)).subtype) fun (a : A (k + 1)) e =>
    S.zero a.1 a.2 (Submodule.mem_sup_right ((Submodule.Quotient.mk_eq_zero c).1 e))
  have dec : ∀ f, ∃ b ∈ A (k + 1), ∃ y ∈ c, b + y = aeval (X (D.t x)) p2 f := fun f => Submodule.mem_sup.1 (r2 f (by simp))
  have val : ∀ b ∈ A (k + 1), ∀ y ∈ c, Ψ (c.mkQ (b + y)) = Φ b := fun b hb y hy => by
    rw [map_add, show c.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).2 hy, add_zero]; exact hΨ ⟨b, hb⟩
  refine ⟨p1 * p2, by simp [q1, q2], .inr ⟨s k, g, e0, Ψ ∘ₗ c.mkQ ∘ₗ aeval (X (D.t x)) p2, fun f m => ?_, fun f e => ?_⟩⟩
  · obtain ⟨b, hb, y, hy, e⟩ := dec f
    have cm : X (j' m) (aeval (X (D.t x)) p2 f) = aeval (X (D.t x)) p2 (X (j' m) f) :=
      aeval_int (C := ⊤) (by simp) (fun f _ => by
        rw [← pi_mul, ← pi_mul, ← L'.t, ← map_mul, ← map_mul,
          DM'.t_cen (L'.gm.all x) (L'.cen.2 fun a b e => hx a b ((L'.e a b).1 e).1 ((L'.e a b).1 e).2)]) p2 f trivial
    simp only [LinearMap.comp_apply]
    rw [← cm, ← e, val b hb y hy, map_add (X _), val _ (st _ _ (jP m) b hb) _ (pc _ (jP m) y hy)]
    exact ev b hb m
  · obtain ⟨b, hb, y, hy, e'⟩ := dec f
    simp only [LinearMap.comp_apply] at e
    rw [← e', val b hb y hy] at e
    rw [map_mul, Module.End.mul_apply, ← e']
    exact r1 _ (add_mem (k0 b hb e) (Submodule.mem_sup_right hy))
theorem core (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM' j' ν lam' μ') (hs : Smooth σ) (hi : Irred σ)
    (hx : ∀ a b, ν a = ν b → μ' a = μ' b → x a = x b) (m0 : Fin n → ℤ)
    (H : ∀ s : Equiv.Perm (Fin n), (∀ a, ν (s a) = ν a) → CellContributes DM σ ν μ μ' x z s → Gd lam lam' s ∧ ∀ a, μ (s a) = m0 a)
    {V Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ G V} (hπ : Smooth π)
    {T : V →ₗ[ℂ] leviInductionSpace j (D.U μ) σ} (eT : EqOn π (leviInducedRepresentation j (D.U μ) σ) ⊤ T) (iT : Function.Injective T)
    {α : Representation ℂ M' Z} {q : V →ₗ[ℂ] Z} (q0 : q ≠ 0) (hq : IsLeviUnipotentMap π j' (D.U μ') α q) (hz : ∀ y, q (π (D.t x) y) = z • q y) :
    (∃ s, ∃ g : Gd lam lam' s, (∀ a, μ (s a) = m0 a) ∧ ∃ R : W →ₗ[ℂ] Z, Function.Injective R ∧
      EqOn ((tw σ (dl DM ν μ)).comp (cw L.gm L'.gm g)) (tw α (dl DM' ν μ')) ⊤ R) ∧
    ∃ p : ℂ[X], p.eval z ≠ 0 ∧ ∀ y, q y = 0 → aeval (π (D.t x)) p y ∈ cv π (D.U μ') := by
  obtain ⟨p, p0, h⟩ := theta L L' hs hx m0 H
  have back : ∀ y, aeval (leviInducedRepresentation j (D.U μ) σ (D.t x)) p (T y) ∈ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ') →
      aeval (π (D.t x)) p y ∈ cv π (D.U μ') := fun y e => mem_coinvariantKernel_of_injective (D.exh (L.gt.all μ')) hπ (smooth_leviInducedRepresentation _) eT iT (by
    rwa [aeval_int (C := ⊤) (by simp) (fun y _ => eT _ y trivial) p y trivial])
  have kill : ∀ y, aeval (π (D.t x)) p y ∈ cv π (D.U μ') → q y = 0 := fun y e => by
    have := map_eq_zero_of_mem_coinvariantKernel hq.2 e
    rw [aeval_eig (C := ⊤) (by simp) (fun y _ => hz y) p y trivial] at this
    exact (smul_eq_zero.1 this).resolve_left p0
  obtain h | ⟨s, g, e0, Θ, e1, e2⟩ := h
  · exact absurd (LinearMap.ext fun y => kill y (back y (h _))) q0
  obtain ⟨R, hR⟩ := fac_ker (Θ ∘ₗ T) q fun y e => kill y (back y (e2 _ e))
  have ir : Irred ((tw σ (dl DM ν μ)).comp (cw L.gm L'.gm g)) := ⟨hi.1, fun A hA => (irr_tw (χ := dl DM ν μ) hi).2 A fun m => by
    obtain ⟨m, rfl⟩ := cw_surjective L.gm L'.gm g m; exact hA m⟩
  have su := EqOn.surj (π := tw (π.comp j') (dl DM' ν μ')) (T := Θ ∘ₗ T) (fun m y _ => by
    rw [tw_apply, map_smul]; exact (congrArg (fun w => _ • Θ w) (eT _ y trivial)).trans (e1 _ m)) ir
    fun e => q0 (LinearMap.ext fun y => by rw [← hR, e]; simp)
  have eR : EqOn ((tw σ (dl DM ν μ)).comp (cw L.gm L'.gm g)) (tw α (dl DM' ν μ')) ⊤ R := fun m w _ => by
    obtain ⟨y, -, rfl⟩ := su.ge (Submodule.mem_top (x := w))
    rw [tw_apply, hR, ← hq.1, ← hR, ← map_smul]
    exact congrArg R ((congrArg (fun w => _ • Θ w) (eT _ y trivial)).trans (e1 _ m)).symm
  have iR := eR.inj ir fun e => q0 (LinearMap.ext fun y => by rw [← hR, e]; simp)
  exact ⟨⟨s, g, e0, R, iR, eR⟩, p, p0, fun y e => back y (e2 _ (iR (by rw [map_zero]; exact (hR y).trans e)))⟩
end LocalHarmonicAnalysis.GeometricLemma
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.SquareIntegrableExponents PiTensorProduct
open LocalHarmonicAnalysis.Jac hiding act AA
open AutomorphicRepresentationsGL (reidx IsBlockPermutation IsDual)
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound exponent_tensor_split sum_S)
theorem eq_of_rearrangement_le {n : ℕ} {ε κ : Fin n → ℝ} (h : ∀ a b, κ b < κ a ↔ ε a < ε b) (s : Equiv.Perm (Fin n))
    (le : ∑ a, κ a * ε (s a) ≤ ∑ a, κ a * ε a) (a) : ε (s a) = ε a := by
  have an : Antivary κ ε := fun a b e => ((h a b).2 e).le
  have a2 := an.sum_mul_eq_sum_mul_comp_perm_iff.1 (le.antisymm an.sum_mul_le_sum_mul_comp_perm)
  have mo : Monovary ε (ε ∘ s) := fun a b e => not_lt.1 fun c => ((h b a).2 c).not_ge (a2 e)
  have k := mo.sum_mul_comp_perm_le_sum_mul (σ := s.symm)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at k
  have k2 : ∑ a, ε (s a) * ε (s a) = ∑ a, ε a * ε a := Equiv.sum_comp s fun a => ε a * ε a
  have : ∑ a, (ε (s a) - ε a) ^ 2 = ∑ a, ε (s a) * ε (s a) + ∑ a, ε a * ε a - 2 * ∑ a, ε a * ε (s a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (ε (s a) - ε a)).1
    (le_antisymm (by linarith) (Finset.sum_nonneg fun a _ => sq_nonneg _)) a (Finset.mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z)
theorem sum_sq_le_sum_mul_of_floor_le {n : ℕ} {ε ε' : Fin n → ℝ} (h : ∀ N : ℕ, ∑ a, (⌊-(N * ε' a)⌋ : ℝ) * ε a ≤ ∑ a, (⌊-(N * ε' a)⌋ : ℝ) * ε' a) :
    ∑ a, ε' a * ε' a ≤ ∑ a, ε' a * ε a := not_lt.1 fun c => by
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ a, |ε' a - ε a|) / (∑ a, ε' a * ε' a - ∑ a, ε' a * ε a))
  rw [div_lt_iff₀ (sub_pos.2 c)] at hN
  have := h N
  rw [← sub_nonneg, ← Finset.sum_sub_distrib] at this
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← sub_pos, ← Finset.sum_sub_distrib] at hN
  have := add_pos_of_nonneg_of_pos this hN
  rw [← Finset.sum_add_distrib] at this
  refine this.not_ge (Finset.sum_nonpos fun a _ => ?_)
  have a1 := Int.floor_le (-(N * ε' a)); have a2 := Int.lt_floor_add_one (-(N * ε' a))
  have := le_abs_self (((⌊-(N * ε' a)⌋ : ℝ) + N * ε' a) * (ε' a - ε a))
  rw [abs_mul] at this
  have := mul_le_mul_of_nonneg_right (show |(⌊-(N * ε' a)⌋ : ℝ) + N * ε' a| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_nonneg (ε' a - ε a))
  nlinarith
theorem eq_sq {n : ℕ} {ε ε' : Fin n → ℝ} (h : ∑ a, ε' a * ε' a ≤ ∑ a, ε' a * ε a) (h' : ∑ a, ε a * ε a ≤ ∑ a, ε a * ε' a) (a) :
    ε a = ε' a := by
  have : ∑ a, (ε a - ε' a) ^ 2 = ∑ a, ε a * ε a + ∑ a, ε' a * ε' a - ∑ a, ε a * ε' a - ∑ a, ε' a * ε a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (ε a - ε' a)).1
    (le_antisymm (by linarith) (Finset.sum_nonneg fun a _ => sq_nonneg _)) a (Finset.mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {β β' : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
  {α : ∀ i, Rp (GLv (β'.B i) v)} {e : Fin β.r → ℝ} {e' : Fin β'.r → ℝ} {μ : Fin n → ℤ} {z : ℂ} {y : ℝ}
theorem step2' {γ : Blocks n} {τ : ∀ i, Rp (GLv (γ.B i) v)} (hσ : ∀ i, (σ i).Good) (hτ : ∀ i, (τ i).Good) {s} (g : Gd (mu β) (mu γ) s)
    (S : (⨂[ℂ] i, (σ i).Y) ≃ₗ[ℂ] ⨂[ℂ] i, (τ i).Y) (hS : ∀ m y, S (tensorBlockRep σ (cw (lv β).gm (lv γ).gm g m) y) = tensorBlockRep τ m (S y)) :
    ∃ e : Fin β.r ≃ Fin γ.r, (∀ a, e (β.blk (s a)) = γ.blk a) ∧ ∀ i k, e i = k → ∃ f : γ.B k ≃ β.B i, AutomorphicRepresentationsGL.IsIsomorphicRep (reidx f (σ i)) (τ k) := by
  classical
  have g' : ∀ a b, β.blk (s a) = β.blk (s b) ↔ γ.blk a = γ.blk b := fun a b => by
    rw [← blk_eq (hmu β), ← blk_eq (hmu γ)]; exact g a b
  choose r hr using γ.surj
  let e := Equiv.ofBijective (fun k => β.blk (s (r k))) ⟨fun a b h => by rw [← hr a, ← hr b]; exact (g' _ _).1 h,
    fun i => by
      obtain ⟨a, rfl⟩ := β.surj i; obtain ⟨a, rfl⟩ := s.surjective a
      exact ⟨_, (g' _ _).2 (hr _)⟩⟩
  refine ⟨e.symm, fun a => e.symm_apply_eq.2 ((g' _ _).2 (hr _).symm), fun i k h => ?_⟩
  obtain rfl : i = β.blk (s (r k)) := e.symm_apply_eq.1 h
  have m : ∀ a, γ.blk a = k ↔ β.blk (s a) = β.blk (s (r k)) := fun a => by rw [g', hr]
  let f : γ.B k ≃ β.B (β.blk (s (r k))) := s.subtypeEquiv m
  have hc : ∀ u : GLv (γ.B k) v, cw (lv β).gm (lv γ).gm g (Pi.mulSingle k u) =
      Pi.mulSingle (M := fun i => GLv (β.B i) v) (β.blk (s (r k))) (rx f u) := fun u =>
    (BlockJacquetDatum v β).emb.injective (Units.ext (Matrix.ext fun a b => by
      obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
      rw [weylConjugation_val, DB_phi_eq_levi, DB_phi_eq_levi, lev_single, lev_single]
      by_cases c : γ.blk a = k ∧ γ.blk b = k
      · rw [dif_pos c, dif_pos ⟨(m a).1 c.1, (m b).1 c.2⟩, reindexGL_val₅]; simp [f]
      · rw [dif_neg c, dif_neg fun c' => c ⟨(m a).2 c'.1, (m b).2 c'.2⟩]; simp [one_apply]))
  obtain ⟨p, p0, hp⟩ := contr hτ k
  obtain ⟨x, hx⟩ : ∃ x, p (S (PiTensorProduct.tprod ℂ x)) ≠ 0 := by
    by_contra! z
    have : p ∘ₗ S.toLinearMap = 0 := PiTensorProduct.ext (MultilinearMap.ext z)
    exact p0 (LinearMap.ext fun y => by simpa using LinearMap.congr_fun this (S.symm y))
  refine ⟨f, repIso_of_intertwiner_ne_zero (good_reidx f (hσ _)) (hτ k)
    (T := p ∘ₗ S.toLinearMap ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap x _) (fun u y _ => ?_) fun z => hx ?_⟩
  · refine (congrArg (fun t => p (S t)) (emb_eq σ x _ (rx f u) y trivial)).trans ?_
    refine Eq.trans (congrArg p ?_) (hp u _ trivial)
    exact (congrArg (fun l => S (tensorBlockRep σ l _)) (hc u).symm).trans (hS _ _)
  · rw [← emb_self σ x]; exact LinearMap.congr_fun z _
theorem hit (g : ∀ i, (σ i).Good) (tm : ∀ i, SatisfiesTemperedBound (σ i) (e i)) {s} (h : CellContributes (BlockJacquetDatum v β) (nT σ) 0 (mu β) μ μ z s)
    (nz : ‖z‖ = qv v ^ (-(S μ μ / 2 + y))) : ∑ a, μ a * e (β.blk (s a)) ≤ y := by
  have sm := smooth_nS (DM := BlockJacquetDatum v β) (ν := 0) (μ := mu β) (smooth_ten g)
  obtain ⟨z1, x1, n1⟩ := h
  obtain ⟨ζ, a, n2⟩ := exponent_tensor_split g (x1.qe _ sm (irr_tw (irred_ten g)) trivial trivial fun a b r => r.2)
  have q := residueCard_pos₃ v
  have n0 : ∀ i, 0 < ‖ζ i‖ := fun i => norm_pos_iff.2 fun e => let ⟨l, l0, _, b⟩ := a i
    l0 (LinearMap.ext fun y => by rw [← pi_inv' (π := (σ i).π) _ y, b, e, zero_mul]; rfl)
  let κ := μ ∘ s.symm
  have t := fun i => tm i _ (-Real.logb (qv v) ‖ζ i‖ - S (fun a : β.B i => κ a.1) (fun a => κ a.1) / 2) ⟨_, a i, by
      show _ = qv v ^ (-((S (fun a : β.B i => κ a.1) (fun a => κ a.1) : ℝ) / 2 + (_ - _)))
      rw [add_sub_cancel, neg_neg, Real.rpow_logb q (one_lt_residueCard₇ v).ne' (n0 i)]⟩
  have t := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => t i
  have e1 : SS' 0 μ (mu β ∘ s) μ = SS' 0 κ (mu β) κ :=
    Fintype.sum_equiv s _ _ fun a => Fintype.sum_equiv s _ _ fun b => by simp [κ]
  have e2 := congrArg (Int.cast (R := ℝ)) (sum_S (β := β) κ)
  rw [n1, n2, SquareIntegrableExponents.leviRootSum_zero_eq_rootSum, e1, ← SquareIntegrableExponents.S_perm s.symm μ μ, Finset.prod_congr rfl fun i _ =>
    (Real.rpow_logb q (one_lt_residueCard₇ v).ne' (n0 i)).symm, ← Real.rpow_sum_of_pos q, ← Real.rpow_add q, ← Real.rpow_add q,
    Real.rpow_right_inj q (one_lt_residueCard₇ v).ne'] at nz
  have e3 := sum_blk (x := κ) e
  rw [← Equiv.sum_comp s] at e3
  simp only [κ, Function.comp_apply, Equiv.symm_apply_apply] at e3
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, mul_comm (e _)] at t
  simp only [κ, Function.comp_apply] at t e2 nz
  push_cast at e2 t e3 nz; linarith
theorem key (g : ∀ i, (σ i).Good) (tm : ∀ i, SatisfiesTemperedBound (σ i) (e i)) (inj : Function.Injective e) (s0 : Equiv.Perm (Fin n))
    (h0 : ∀ a b, β'.blk a < β'.blk b ↔ e (β.blk (s0 a)) < e (β.blk (s0 b)))
    {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv (Fin n) v) V} (hπ : Smooth π)
    {T} (eT : EqOn π (BlockInduction₂ σ) ⊤ T) (iT : Function.Injective T) (gα : ∀ i, (α i).Good) {q : V →ₗ[ℂ] ⨂[ℂ] i, (α i).Y} (q0 : q ≠ 0)
    (hq : ∀ l p y, β'.HasLeviComponent l p → q (π p y) = act β' α 0 l (q y)) (hz : ∀ y, q (π (tG v (mu β')) y) = z • q y)
    (nz : ‖z‖ = qv v ^ (-(S (mu β') (mu β') / 2 + ∑ a, mu β' a * e (β.blk (s0 a))))) :
    (∃ s, IsBlockPermutation σ α s ∧ ∀ a, s (β.blk (s0 a)) = β'.blk a) ∧
    ∃ p : ℂ[X], p.eval z ≠ 0 ∧ ∀ y, q y = 0 → aeval (π (tG v (mu β'))) p y ∈ cv π (unipotentRadicalGL (mu β') _) := by
  rw [← gl_t] at hz ⊢
  have eq : ∀ a b, β'.blk a = β'.blk b ↔ β.blk (s0 a) = β.blk (s0 b) := fun a b => by
    rw [← inj.eq_iff]; simp only [le_antisymm_iff, ← not_lt, h0]
  obtain ⟨⟨s, gd, e0, R, iR, eR⟩, h⟩ := core (lv β) (lv β') (smooth_nS (smooth_ten g)) (irr_tw (irred_ten g)) (x := mu β') (z := z)
    (fun _ _ _ => id) (mu β ∘ s0) (fun s _ h => by
      have := eq_of_rearrangement_le (ε := fun a => e (β.blk (s0 a))) (κ := fun a => mu β' a) (fun a b => by rw [← h0]; simp [mu])
        (s.trans s0.symm) (by simpa using hit g tm h nz)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, inj.eq_iff] at this
      exact ⟨fun a b => by rw [blk_eq (hmu β), blk_eq (hmu β'), this, this, eq], fun a => by simp [mu, this]⟩)
    hπ eT iT (α := nT α) q0 ⟨fun m y => by rw [nT_eq_act_zero]; exact hq m _ y (β'.hasLeviComponent_levi m),
      fun u hu y => (hq _ u y (Blocks.hasLeviComponent_one_iff.2 hu)).trans (act_one _ _ _ _)⟩ hz
  refine ⟨?_, h⟩
  have eR : EqOn ((tensorBlockRep σ).comp (cw (lv β).gm (lv β').gm gd)) (tensorBlockRep α) ⊤ R := fun m y _ => by simpa [smul_smul] using eR m y trivial
  have := (irred_ten g).1
  have su := eR.surj (irred_ten gα) fun c => let ⟨y, hy⟩ := exists_ne (0 : ⨂[ℂ] i, (σ i).Y); hy (iR (by simp [c]))
  obtain ⟨t, a, b⟩ := step2' g gα gd (LinearEquiv.ofBijective R ⟨iR, fun y =>
    let ⟨z, _, h⟩ := su.ge (Submodule.mem_top (x := y)); ⟨z, h⟩⟩) fun m y => eR m y trivial
  exact ⟨t, fun i => b i _ rfl, fun c => by rw [← a, (blk_eq (hmu β) _ _).1 (e0 c)]⟩
end LocalHarmonicAnalysis.GeometricLemma
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.SquareIntegrableExponents PiTensorProduct
open LocalHarmonicAnalysis.Jac hiding act AA
open AutomorphicRepresentationsGL (reidx IsBlockPermutation IsDual)
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound exponent_tensor_split sum_S)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {β β' : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)}
  {α : ∀ i, Rp (GLv (β'.B i) v)} {e : Fin β.r → ℝ} {e' : Fin β'.r → ℝ} {μ : Fin n → ℤ} {z : ℂ} {y : ℝ}
  {ρ ρ' : Rp (GLv (Fin n) v)}
def IsTwistedTempered {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) (t : ℝ) : Prop :=
  ρ.Good ∧ SatisfiesTemperedBound ρ t ∧ HasCentralExponent ρ (Fintype.card ι * t)
theorem eig {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv (Fin n) v) V} {q : V →ₗ[ℂ] ⨂[ℂ] i, (σ i).Y}
    (hq : ∀ l p y, β.HasLeviComponent l p → q (π p y) = act β σ 0 l (q y)) (h : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) :
    ∃ z : ℂ, (∀ y, q (π (tG v (mu β)) y) = z • q y) ∧ ‖z‖ = qv v ^ (-(S (mu β) (mu β) / 2 + ∑ a, mu β a * e (β.blk a))) := by
  obtain ⟨c, c1, c2⟩ := act_t (σ := σ) (x := mu β)
  obtain ⟨d, d1, d2⟩ := exists_ten_lt_eq_smul_one h (x := mu β) fun a b => lev
  refine ⟨c * d, fun y => ?_, ?_⟩
  · rw [hq _ _ y (lt_levi (v := v) (β := β) ▸ β.hasLeviComponent_levi _), c2, d2]; simp [smul_smul]
  · rw [norm_mul, c1, d1, ← Real.rpow_add (residueCard_pos₃ v)]; congr 1; ring
theorem iso_of_embeds_in_standard_module (t : ∀ i, IsTwistedTempered (σ i) (e i)) (mo : StrictMono e) (ga : ρ.Good) (gb : ρ'.Good)
    (ea : Emb (ParabolicInducedSpace β σ 0) ρ) (eb : Emb (ParabolicInducedSpace β σ 0) ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  have g := fun i => (t i).1
  obtain ⟨T, t2, t1⟩ := emb_X ea
  obtain ⟨T', t2', t1'⟩ := emb_X eb
  let ev : leviInductionSpace β.levi ((glD v _).U (mu β)) (nT σ) →ₗ[ℂ] _ := LinearMap.proj (1 : GLv (Fin n) v) ∘ₗ Submodule.subtype _
  have e1 : ∀ l p φ, β.HasLeviComponent l p → ev (BlockInduction₂ σ p φ) = act β σ 0 l (ev φ) := fun l p φ h =>
    (congrArg φ.1 ((one_mul p).trans (mul_one p).symm)).trans ((mem_I.1 ((ind_eq σ).le φ.2)).2 l p 1 h)
  have nz : ∀ {a : Rp (GLv (Fin n) v)} {T}, a.Good → EqOn a.π (BlockInduction₂ σ) ⊤ T → Function.Injective T → ev ∘ₗ T ≠ 0 := fun {a T} g t i z => by
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    refine hy (i ((Subtype.ext (funext fun g => ?_)).trans (map_zero T).symm))
    have := LinearMap.congr_fun z (a.π g y)
    rw [LinearMap.comp_apply, t g y trivial] at this
    exact (congrArg (T y).1 (one_mul g).symm).trans this
  have sj := EqOn.surj (π := ρ'.π.comp β.levi) (τ := nT σ) (T := ev ∘ₗ T') (fun l y _ =>
    (congrArg ev (t1' _ y trivial)).trans ((e1 l _ _ (β.hasLeviComponent_levi l)).trans (nT_eq_act_zero _ _ _).symm)) (irr_tw (irred_ten g)) (nz gb t1' t2')
  obtain ⟨z, z1, z2⟩ := eig e1 fun i => (t i).2.2
  obtain ⟨-, p, p1, p2⟩ := key g (fun i => (t i).2.1) mo.injective 1 (fun a b => mo.lt_iff_lt.symm) (smooth_leviInducedRepresentation _)
    (T := LinearMap.id) (fun _ _ _ => rfl) Function.injective_id g (q := ev) (fun c => nz ga t1 t2 (by simp [c])) e1 z1 z2
  exact BernsteinZelevinskyTheory.iso_of_polynomial_mem_coinvariantKernel (X := BlockInduction₂ σ) (smooth_leviInducedRepresentation _) ((glD v _).exh (μ := mu β) trivial) ga gb t1 t1' t2 t2' (nz ga t1 t2)
    (fun y => let ⟨z, _, h⟩ := sj.ge (Submodule.mem_top (x := y)); ⟨z, h⟩)
    (fun u hu y => (congrArg ev (t1 u y trivial)).trans ((e1 _ _ _ (Blocks.hasLeviComponent_one_iff.2 hu)).trans (act_one _ _ _ _)))
    (fun y => (congrArg ev (t1 _ y trivial)).trans (z1 _)) p1 fun y y' h => p2 _ ((map_add ev _ _).trans h)
theorem ineq (t : ∀ i, IsTwistedTempered (σ i) (e i)) (t' : ∀ i, IsTwistedTempered (α i) (e' i)) (mo : Monotone e) (mo' : Monotone e') (g : ρ.Good)
    (ea : Emb (ParabolicInducedSpace β σ 0) ρ) (eb : Emb (ParabolicInducedSpace β' α 0) ρ) :
    ∑ a, e' (β'.blk a) * e' (β'.blk a) ≤ ∑ a, e' (β'.blk a) * e (β.blk a) := sum_sq_le_sum_mul_of_floor_le fun N => by
  let μ : Fin n → ℤ := fun a => ⌊-(N * e' (β'.blk a))⌋
  have an : ∀ a b, β'.blk a ≤ β'.blk b → μ b ≤ μ a := fun a b h =>
    Int.floor_mono (neg_le_neg (mul_le_mul_of_nonneg_left (mo' h) N.cast_nonneg))
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 eb
  obtain ⟨z, z1, z2⟩ := exists_QE_norm_eq_of_radGL_le q0 hq (fun i => (t' i).2.2) (κ := μ) (x := μ) (fun a b h => by simp [μ, h])
    fun u hu => mem_unipotentRadicalGL.2 fun a b h => mem_unipotentRadicalGL.1 hu a b (an _ _ ((hmu β' _ _).2 h))
  obtain ⟨T, t2, t1⟩ := emb_X ea
  obtain ⟨s, -, h⟩ := geoEx (lv β) (smooth_nS (smooth_ten fun i => (t i).1)) (κ := μ) (x := μ) (z := z) (fun a b _ => id)
    (gl_t (v := v) μ ▸ z1.ex.inj ((glD v _).exh trivial) g.1 (smooth_leviInducedRepresentation _) t1 t2)
  rw [modulusExponent_eq_of_refines (κ := μ) (fun a b h => not_le.1 fun c => h.not_ge (an _ _ ((hmu β' _ _).2 c))) fun _ _ => id, add_comm] at z2
  refine le_trans ?_ (hit (fun i => (t i).1) (fun i => (t i).2.1) h z2)
  exact Antivary.sum_mul_le_sum_mul_comp_perm (f := fun a => (μ a : ℝ)) (g := fun a => e (β.blk a)) fun a b h =>
    Int.cast_le.2 (an _ _ (β'.mono (not_lt.1 fun c => h.not_ge (mo (β.mono c.le)))))
theorem uniq (t : ∀ i, IsTwistedTempered (σ i) (e i)) (t' : ∀ i, IsTwistedTempered (α i) (e' i)) (mo : StrictMono e) (mo' : StrictMono e') (g : ρ.Good)
    (ea : Emb (ParabolicInducedSpace β σ 0) ρ) (eb : Emb (ParabolicInducedSpace β' α 0) ρ) : ∃ s, IsBlockPermutation σ α s ∧ ∀ a, s (β.blk a) = β'.blk a := by
  have k := eq_sq (ineq t t' mo.monotone mo'.monotone g ea eb) (ineq t' t mo'.monotone mo.monotone g eb ea)
  obtain ⟨T, t2, t1⟩ := emb_X ea
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 eb
  obtain ⟨z, z1, z2⟩ := eig hq fun i => (t' i).2.2
  exact (key (fun i => (t i).1) (fun i => (t i).2.1) mo.injective 1 (fun a b => by
    simp only [Equiv.Perm.one_apply, k, mo'.lt_iff_lt]) g.1 t1 t2 (fun i => (t' i).1) q0 hq z1 (by simpa only [← k, Equiv.Perm.one_apply] using z2)).1
theorem CE_iff_CE_definitions_agree {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι v)} {c} : HasCentralExponent ρ c ↔ BernsteinZelevinskyTheory.IsCentralExponent ρ c :=
  forall_congr' fun _ => exists_congr fun _ => and_congr_left fun _ => LinearMap.ext_iff
theorem opp {x : WeilDeligneTheory.Pt} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) x.v)} {e : Fin β.r → ℝ} {ρ : Rp (GLv (Fin n) x.v)}
    (t : ∀ i, IsTwistedTempered (σ i) (e i)) (an : StrictAnti e) (g : ρ.Good) (Q : Quo (ParabolicInducedSpace β σ 0) ρ) :
    ∃ α : ∀ i, Rp (GLv ((rv β).B i) x.v), (∀ i, (α i).Good) ∧ Emb (ParabolicInducedSpace (rv β) α 0) ρ ∧ ∃ s, IsBlockPermutation σ α s ∧ ∀ i, s i = i.rev := by
  have gσ := fun i => (t i).1
  choose σ' g' d using fun i => exists_dual (gσ i)
  obtain ⟨ρ', a, dρ, E⟩ := Ja.quo_dual gσ g' d g Q
  obtain ⟨q, q0, hq⟩ := (emb_fr a).1 E
  let μ : Fin n → ℤ := fun a => -mu (rv β) a.rev
  have hμ : ∀ a, μ a = β.r - 1 - β.blk a := fun a => by
    have := (β.blk a).2
    simp only [μ, mu, rv, Fin.rev_rev, Fin.val_rev]; omega
  obtain ⟨z, z1, z2⟩ := exists_QE_norm_eq_of_radGL_le q0 hq (e := fun i => -e i) (fun i => by
    rw [mul_neg]; exact CE_iff_CE_definitions_agree.2 ((CE_iff_CE_definitions_agree.1 (t i).2.2).dual (g' i) (d i))) (κ := μ) (x := μ) (fun a b h => by simp [hμ, h])
    fun u hu => mem_unipotentRadicalGL.2 fun a b h => mem_unipotentRadicalGL.1 hu a b (by simp only [hμ, mu] at h ⊢; omega)
  rw [modulusExponent_eq_of_refines (κ := μ) (fun a b h => by simp only [hμ, mu] at h ⊢; omega) fun _ _ => id, add_comm] at z2
  obtain ⟨z, z1, z2⟩ := Ja.exponent_dual_neg a g (BernsteinZelevinskyTheory.dual_symm dρ) ⟨z, z1, z2⟩
  have z1 := z1.perm Fin.revPerm
  rw [← S_perm Fin.revPerm, ← Equiv.sum_comp Fin.revPerm] at z2
  have k : (-μ) ∘ Fin.revPerm = mu (rv β) := funext fun a => by simp [μ]
  rw [k] at z1 z2
  obtain ⟨l, l0, l1, l2⟩ := z1
  obtain ⟨α, gα, r, rs, hr, hk⟩ := BernsteinZelevinskyTheory.fac g (β := rv β) l0 fun u hu => l1 u (Blocks.hasLeviComponent_one_iff.1 hu)
  have := (irred_ten gα).1
  obtain ⟨y, hy⟩ := exists_ne (0 : ⨂[ℂ] i, (α i).Y)
  obtain ⟨y, rfl⟩ := rs y
  obtain ⟨T, T1, T2⟩ := Q
  let ψ : leviInductionSpace β.levi ((glD x.v _).U (mu β)) (nT σ) →ₗ[ℂ] ρ.Y := T ∘ₗ Submodule.subtype _
  have hψ : ∀ g f, ψ (BlockInduction₂ σ g f) = ρ.π g (ψ f) := fun g f => T2 g _ ((ind_eq σ).le f.2)
  have ez : ∀ y, r (ρ.π (tG x.v (mu (rv β))) y) = z • r y := fun y => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub]
    refine hk _ fun m => ?_
    have c := congrArg (rv β).levi ((BlockJacquetDatum x.v (rv β)).t_cen (μ := mu (rv β)) trivial ((lv _).cen.2 fun _ _ => id) m)
    rw [map_mul, map_mul, (lv _).t, gl_t] at c
    rw [map_sub, map_sub, ← pi_mul, ← c, pi_mul, l2, map_smul, map_smul, smul_eq_mul, sub_self]
  obtain ⟨⟨s, s1, s2⟩, -⟩ := key gσ (fun i => (t i).2.1) an.injective Fin.revPerm (β' := rv β) (fun a b => by
      rw [an.lt_iff_gt]; exact Fin.rev_lt_rev) (smooth_leviInducedRepresentation _) (T := LinearMap.id) (fun _ _ _ => rfl) Function.injective_id gα
    (q := r ∘ₗ ψ) (fun c => hy (by
      obtain ⟨f, hf, rfl⟩ := T1.ge (Submodule.mem_top (x := y))
      exact LinearMap.congr_fun c ⟨f, (ind_eq σ).ge hf⟩)) (fun l p y h => (congrArg r (hψ p y)).trans (hr l p _ h))
    (fun y => (congrArg r (hψ _ y)).trans (ez _)) (by simpa [μ] using z2)
  refine ⟨α, gα, (emb_fr g).2 ⟨r, fun c => hy (by simp [c]), hr⟩, s, s1, fun i => ?_⟩
  obtain ⟨a, rfl⟩ := β.surj i
  simpa [rv] using s2 a.rev
end LocalHarmonicAnalysis.GeometricLemma
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open WeilDeligneTheory (Pt)
open AutomorphicRepresentationsGL (reidx IsBlockPermutation IsDual reindexToFin SC IsSeg InD IsSegmentQuotientFamily rhoB IrrFn UnlinkedSegmentsIrreducible QuasiSquareIntegrableIffSegment IsStandardOrder)
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.LinkedSegments
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {L L' M M' T T' : List (Cl x)}
  {φ φ' τ a a' b c c' : Cl x} {ρ ρ' : Rp (GLv ι x.v)} {s t : ℝ}
def nx (φ : Cl x) : ℝ := ex φ / dm φ
theorem CE_card_mul_nx_cl [Nonempty ι] (g : ρ.Good) : SquareIntegrableExponents.HasCentralExponent ρ (Fintype.card ι * nx (cl ρ)) := by
  rw [nx, dm_class_eq_card g, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]; exact CE_iff_CE_definitions_agree.2 (centralExponent_ex g)
theorem normalizedExponent_eq_of_centralExponent [Nonempty ι] (g : ρ.Good) (h : SquareIntegrableExponents.HasCentralExponent ρ (Fintype.card ι * t)) : nx (cl ρ) = t :=
  mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ((CE_card_mul_nx_cl g).uniq g h)
theorem rep' (h : 0 < dm a) : ∃ (n : ℕ) (_ : Nonempty (Fin n)) (ρ : Rp (GLv (Fin n) x.v)), ρ.Good ∧ cl ρ = a :=
  ⟨_, ⟨⟨0, h⟩⟩, rep h⟩
def unramifiedTwistClass (φ : Cl x) (t : ℝ) : Cl x := cl (φ.out.2.tw t)
theorem twistClass_cl (ρ : Rp (GLv ι x.v)) (t : ℝ) : unramifiedTwistClass (cl ρ) t = cl (ρ.tw t) :=
  let ⟨e, h⟩ := cl_eq.1 (cl_out (cl ρ)); cl_eq.2 ⟨e, tr (reidx_twist_iso _ _ _) (iso_tw _ h)⟩
theorem unramifiedTwistClass_add (φ : Cl x) (s t : ℝ) : unramifiedTwistClass (unramifiedTwistClass φ s) t = unramifiedTwistClass φ (s + t) := by
  rw [unramifiedTwistClass.eq_1 φ, twistClass_cl, unramifiedTwistClass]
  exact cl_eq.2 ⟨.refl _, tr (reidx_perm_iso _ _) (AutomorphicRepresentationsGL.ZelevinskyClassification.iso_of fun g => by
    show (_ : ℂ) • (_ : ℂ) • φ.out.2.π g = (_ : ℂ) • φ.out.2.π g
    rw [smul_smul, ← Complex.cpow_add _ _ (norm_det_ne_zero _), add_comm, Complex.ofReal_add])⟩
theorem unramifiedTwistClass_zero (φ : Cl x) : unramifiedTwistClass φ 0 = φ :=
  (cl_eq.2 ⟨.refl _, tr (reidx_perm_iso _ _) (AutomorphicRepresentationsGL.ZelevinskyClassification.iso_of fun g => by simp)⟩).trans (cl_out φ)
theorem unramifiedTwistClass_injective (h : unramifiedTwistClass a t = unramifiedTwistClass b t) : a = b := by
  simpa [unramifiedTwistClass_add, unramifiedTwistClass_zero] using congrArg (unramifiedTwistClass · (-t)) h
theorem nx_twc_eq_add (h : 0 < dm a) (t : ℝ) : nx (unramifiedTwistClass a t) = nx a + t := by
  obtain ⟨n, _, ρ, g, rfl⟩ := rep' h
  rw [twistClass_cl]; refine normalizedExponent_eq_of_centralExponent (good_tw g _) ?_
  rw [mul_add]; exact CE_iff_CE_definitions_agree.2 ((CE_iff_CE_definitions_agree.1 (CE_card_mul_nx_cl g)).tw t)
theorem cuspidal_unramifiedTwistClass : Cu c → Cu (unramifiedTwistClass c t) := fun ⟨n, σ, h, e⟩ => ⟨n, _, AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw h _, e ▸ (twistClass_cl _ _).symm⟩
open Classical in
def dl (φ : Cl x) : Cl x := if h : φ.out.2.Good then cl (exists_dual h).choose else φ
theorem dl_cl_eq_cl_of_isDual (g : ρ.Good) (g' : ρ'.Good) (d : IsDual ρ ρ') : dl (cl ρ) = cl ρ' := by
  have g0 := good_cl (cl_out (cl ρ)).symm g
  obtain ⟨e, h⟩ := cl_eq.1 (cl_out (cl ρ))
  rw [dl, dif_pos g0]
  have c := (exists_dual g0).choose_spec
  exact cl_eq.2 ⟨e, AutomorphicRepresentationsGL.ZelevinskyClassification.dual_uniq g (good_reidx _ c.1) g'
    (BernsteinZelevinskyTheory.dual_symm (dual_iso (BernsteinZelevinskyTheory.dual_symm (AutomorphicRepresentationsGL.ZelevinskyClassification.isDual_reidx e c.2)) (sy h))) d⟩
theorem dl_dl_cl_eq_cl (g : ρ.Good) : dl (dl (cl ρ)) = cl ρ :=
  let ⟨_, g', d⟩ := exists_dual g; by rw [dl_cl_eq_cl_of_isDual g g' d, dl_cl_eq_cl_of_isDual g' g (BernsteinZelevinskyTheory.dual_symm d)]
theorem dualClass_dualClass (h : 0 < dm a) : dl (dl a) = a := let ⟨_, g, e⟩ := rep h; e ▸ dl_dl_cl_eq_cl g
theorem nx_dl_eq_neg (h : 0 < dm a) : nx (dl a) = -nx a := by
  obtain ⟨n, _, ρ, g, rfl⟩ := rep' h
  obtain ⟨ρ', g', d⟩ := exists_dual g
  rw [dl_cl_eq_cl_of_isDual g g' d]; refine normalizedExponent_eq_of_centralExponent g' ?_
  rw [mul_neg]; exact CE_iff_CE_definitions_agree.2 ((CE_iff_CE_definitions_agree.1 (CE_card_mul_nx_cl g)).dual g' d)
theorem productDatum_map_dualClass (d : Dat β π L) : ∃ π' : ∀ i, Rp (GLv (β.B i) x.v), Dat β π' (L.map dl) ∧ ∀ i, IsDual (π i) (π' i) := by
  choose π' g' h using fun i => exists_dual (d.1 i)
  exact ⟨π', ⟨g', by rw [← d.2, List.map_ofFn]; exact congrArg _ (funext fun i => (dl_cl_eq_cl_of_isDual (d.1 i) (g' i) (h i)).symm)⟩, h⟩
theorem EL_dl_map_of_QL : IsQuotientOfProduct₂ φ L → ClassEmbedsInProduct (dl φ) (L.map dl) := by
  rintro ⟨n, ρ, β, π, g, rfl, d, q⟩
  obtain ⟨π', d', h⟩ := productDatum_map_dualClass d
  obtain ⟨ρ', g', e, q'⟩ := Ja.quo_dual d.1 d'.1 h g q
  exact ⟨n, ρ', β, π', g', (dl_cl_eq_cl_of_isDual g g' e).symm, d', q'⟩
theorem QL_dl_map_of_EL : ClassEmbedsInProduct φ L → IsQuotientOfProduct₂ (dl φ) (L.map dl) := by
  rintro ⟨n, ρ, β, π, g, rfl, d, q⟩
  obtain ⟨π', d', h⟩ := productDatum_map_dualClass d
  obtain ⟨ρ', g', e, q'⟩ := BernsteinZelevinskyTheory.emb_dual d.1 d'.1 h g q
  exact ⟨n, ρ', β, π', g', (dl_cl_eq_cl_of_isDual g g' e).symm, d', q'⟩
def IsSegmentClassOf (a c : Cl x) (k : ℕ) : Prop := ∃ (n m : ℕ) (Δ : Rp (GLv (Fin n) x.v)) (σ : Rp (GLv (Fin m) x.v)),
  IsSeg σ k Δ ∧ cl Δ = a ∧ cl σ = c
def IsSegmentClass (a : Cl x) : Prop := ∃ c k, IsSegmentClassOf a c k
theorem IsSegmentClassOf.cu : IsSegmentClassOf a c k → Cu c := fun ⟨_, _, _, σ, h, _, e⟩ => ⟨_, σ, h.1, e⟩
theorem IsSegmentClassOf.pos : IsSegmentClassOf a c k → 0 < dm a := fun ⟨_, _, _, _, h, e, _⟩ => by rw [← e, dm_class_eq_card h.2.1, Fintype.card_fin]; exact DescendingProductExponents.seg_pos h
theorem IsSegmentClass.pos : IsSegmentClass a → 0 < dm a := fun ⟨_, _, h⟩ => h.pos
theorem IsSegmentClassOf.any {σ : Rp (GLv (Fin m) x.v)} (h : SC σ) : IsSegmentClassOf (cl ρ) (cl σ) k → IsSeg σ k (reindexToFin ρ) := fun ⟨_, _, Δ, σ', s, e, e'⟩ => by
  obtain ⟨f, i⟩ := cl_eq.1 (e.trans (class_reindex (Fintype.equivFin ι).symm (good_cl e s.2.1)).symm)
  obtain ⟨f', i'⟩ := cl_eq.1 e'.symm
  exact AutomorphicRepresentationsGL.ZelevinskyClassification.transf (fun _ => IsSeg σ k) (fun _ _ _ => AutomorphicRepresentationsGL.ZelevinskyClassification.seg_iso) f i (AutomorphicRepresentationsGL.ZelevinskyClassification.seg_congr f' i' h s)
theorem IsSegmentClassOf.uniq (h : IsSegmentClassOf a c k) (h' : IsSegmentClassOf a' c k) : a = a' := by
  obtain ⟨_, _, Δ, σ, s, rfl, rfl⟩ := id h
  obtain ⟨n', _, Δ', _, s', rfl, -⟩ := id h'
  have a := h.any s.1; have b := h'.any s.1
  have e := (DescendingProductExponents.seg_dual a).1.trans (DescendingProductExponents.seg_dual b).1.symm
  rw [← class_reindex (Fintype.equivFin _).symm s.2.1, ← class_reindex (Fintype.equivFin _).symm s'.2.1]
  change cl (reindexToFin Δ) = cl (reindexToFin Δ')
  generalize reindexToFin Δ = p at a; generalize reindexToFin Δ' = q at b
  generalize Fintype.card (Fin n') = N at q b e
  subst e; exact cl_eq_of_rIso a.2.1 (DescendingProductExponents.seg_uniq a b)
def pts (c : Cl x) (k : ℕ) : List (Cl x) := List.ofFn fun i : Fin (k + 1) => unramifiedTwistClass c (i.val - k / 2)
theorem mem_pts : a ∈ pts c k ↔ ∃ i : ℕ, i ≤ k ∧ unramifiedTwistClass c (i - k / 2) = a := List.mem_ofFn.trans
  ⟨fun ⟨i, e⟩ => ⟨i, Nat.lt_succ_iff.1 i.2, e⟩, fun ⟨i, h, e⟩ => ⟨⟨i, Nat.lt_succ_iff.2 h⟩, e⟩⟩
theorem IsSegmentClassOf.supp (h : IsSegmentClassOf a c k) : supp a = pts c k := by
  refine ClassSubquotientOfProduct.supp_eq_of_subquotient_supercuspidal (IsQuotientOfProduct₂.sq ?_) fun a ha => let ⟨_, _, e⟩ := mem_pts.1 ha; e ▸ cuspidal_unramifiedTwistClass h.cu
  obtain ⟨n, m, Δ, σ, ⟨s, g, β, π, r, f, q⟩, rfl, rfl⟩ := h
  choose e he using f
  obtain rfl : π = _ := funext he
  rw [← induced_twist_zero_eq] at q
  refine ⟨n, Δ, β, _, g, rfl, ⟨fun i => good_tw (good_reidx _ s.2.1) _, ?_⟩, q⟩
  simp only [AutomorphicRepresentationsGL.ZelevinskyClassification.rb r, ← twistClass_cl, class_reindex _ s.2.1, pts]
  exact List.ext_getElem (by simp [r]) fun i h1 h2 => by simp only [List.getElem_ofFn]
theorem tempered_of_iso₂ (i : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h : SatisfiesTemperedBound ρ t) : SatisfiesTemperedBound ρ' t := fun μ y ⟨z, q, e⟩ => h μ y ⟨z, q.iso i, e⟩
theorem temperedCriterion_cl {ρ' : Rp (GLv ι' x.v)} (e : cl ρ = cl ρ') (h : IsTwistedTempered ρ t) : IsTwistedTempered ρ' t :=
  let ⟨f, i⟩ := cl_eq.1 e
  ⟨good_cl e h.1, tempered_of_iso₂ i (h.2.1.rx f), Fintype.card_congr f ▸ CE_iff_CE_definitions_agree.2 (((CE_iff_CE_definitions_agree.1 h.2.2).rx f).iso i)⟩
theorem IsSegmentClassOf.tc (h : IsSegmentClassOf (cl ρ) c k) : IsTwistedTempered ρ (nx c) := by
  obtain ⟨n, m, Δ, σ, s, e, rfl⟩ := h
  have : Nonempty (Fin m) := ⟨⟨0, s.1.1⟩⟩
  have H := DescendingProductExponents.harishChandraAdmissibility_of_descendingSubmodule s.1 (t := nx (cl σ)) (by simpa using CE_card_mul_nx_cl s.1.2.1) (DescendingProductExponents.descendingSubmodule_of_isSeg s) (DescendingProductExponents.seg_pos s)
  rw [add_zero] at H
  exact temperedCriterion_cl e ⟨s.2.1, WhittakerTypeLFactors.of_hc m.cast_nonneg H, by simpa using H.ce s.2.1⟩
theorem IsSegmentClassOf.nx (h : IsSegmentClassOf a c k) : nx a = nx c := by
  obtain ⟨n, _, ρ, g, rfl⟩ := rep' h.pos
  exact normalizedExponent_eq_of_centralExponent g h.tc.2.2
theorem IsSegmentClass.tc : IsSegmentClass (cl ρ) → IsTwistedTempered ρ (nx (cl ρ)) := fun ⟨_, _, h⟩ => h.nx ▸ h.tc
theorem IsSegmentClass.dl : IsSegmentClass a → IsSegmentClass (dl a) := by
  rintro ⟨_, k, n, m, Δ, σ, s, rfl, rfl⟩
  obtain ⟨hn, ρ, d, D⟩ := DescendingProductExponents.seg_dual s
  exact ⟨_, k, n, m, ρ, _, (DescendingProductExponents.segmentDescendingSubmodule_holds x n m k _ ρ 0 (DescendingProductExponents.supercuspidal_dual s.1)).2 ⟨hn, D⟩, (dl_cl_eq_cl_of_isDual s.2.1 D.1 d).symm, rfl⟩
theorem good_d (h : InD ρ t) : ρ.Good := let ⟨_, i⟩ := h; AutomorphicRepresentationsGL.CM.good_iso i (good_tw (AutomorphicComparison.sq_good _) _)
theorem isSegmentClass_of_essentiallySquareIntegrable (Z : QuasiSquareIntegrableIffSegment) [ne : Nonempty ι] (h : InD ρ t) : IsSegmentClass (cl ρ) ∧ nx (cl ρ) = t := by
  have g := good_d h
  obtain ⟨Δ, s⟩ := (Z x ι ρ ne g).1 ⟨t, h⟩
  refine ⟨⟨_, _, _, _, _, _, s, class_reindex _ g, rfl⟩, normalizedExponent_eq_of_centralExponent g fun m => ?_⟩
  obtain ⟨ω, c⟩ := AutomorphicRepresentationsGL.Lt.exists_isLocalCentralCharacter g
  refine ⟨ω (unif x.v ^ m), (congrArg _ (Units.ext (Jac.uniformizerTorus_val.trans <| Matrix.ext fun a b => by
    generalize unif x.v ^ m = u; simp [diagonal_apply]))).trans (c _), ?_⟩
  rw [AutomorphicRepresentationsGL.ZelevinskyClassification.d_cc g c h, norm_unif_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ _).le]; simp
end LocalHarmonicAnalysis.GeometricLemma
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open WeilDeligneTheory (Pt)
open AutomorphicRepresentationsGL (reidx IsBlockPermutation IsDual reindexToFin SC IsSeg InD IsSegmentQuotientFamily rhoB IrrFn UnlinkedSegmentsIrreducible QuasiSquareIntegrableIffSegment IsStandardOrder)
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.LinkedSegments
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {L L' M M' T T' : List (Cl x)}
  {φ φ' τ a a' b c c' : Cl x} {ρ ρ' : Rp (GLv ι x.v)} {s t : ℝ}
theorem mem_cl (Δ : AutomorphicRepresentationsGL.Sg x.v) {d} {τ : Rp (GLv (Fin d) x.v)} : Δ.Mem d τ ↔ cl τ ∈ pts (cl Δ.σ) Δ.k := by
  have : ∀ i : ℕ, ((i : ℂ) - Δ.k / 2) = ((i - Δ.k / 2 : ℝ) : ℂ) := fun i => by push_cast; rfl
  simp only [mem_pts, twistClass_cl, cl_eq, AutomorphicRepresentationsGL.Sg.Mem, this]
  exact ⟨fun ⟨e, i, a, b⟩ => ⟨i, a, e, b⟩, fun ⟨i, a, e, b⟩ => ⟨e, i, a, b⟩⟩
theorem pts_sub {k k' i : ℕ} (h : k' = k + 2 * i) (ha : a ∈ pts c k) : a ∈ pts c k' := by
  obtain ⟨j, l, rfl⟩ := mem_pts.1 ha
  exact mem_pts.2 ⟨j + i, by omega, by rw [h]; congr 1; push_cast; ring⟩
theorem unl {Δ Δ' : AutomorphicRepresentationsGL.Sg x.v} (e : nx (cl Δ.σ) = nx (cl Δ'.σ)) : ¬ Δ.Linked Δ' := fun ⟨h1, h2, Δ'', h⟩ => by
  have p : 0 < dm (cl Δ''.σ) := Cu.pos ⟨_, _, Δ''.sc, rfl⟩
  have k : ∀ Δ : AutomorphicRepresentationsGL.Sg x.v, (∀ d τ, Δ.Mem d τ → Δ''.Mem d τ) → ∃ i : ℕ, cl Δ.σ = unramifiedTwistClass (cl Δ''.σ) (i - Δ''.k / 2 + Δ.k / 2) := fun Δ h => by
    obtain ⟨i, -, e⟩ := mem_pts.1 ((mem_cl _).1 (h _ _ ((mem_cl Δ).2 (mem_pts.2 ⟨0, by simp, twistClass_cl _ _⟩))))
    exact ⟨i, by rw [← unramifiedTwistClass_add, e, ← twistClass_cl, unramifiedTwistClass_add]; simp [unramifiedTwistClass_zero]⟩
  obtain ⟨i, a⟩ := k Δ fun d τ m => (h d τ).2 (.inl m)
  obtain ⟨j, b⟩ := k Δ' fun d τ m => (h d τ).2 (.inr m)
  rw [a, b, nx_twc_eq_add p, nx_twc_eq_add p] at e
  have c : cl Δ.σ = cl Δ'.σ := by rw [a, b]; congr 1; linarith
  have e : 2 * i + Δ.k = 2 * j + Δ'.k := by exact_mod_cast (show (2 * i + Δ.k : ℝ) = 2 * j + Δ'.k by linarith)
  rcases le_total i j with l | l
  · exact h2 fun d τ m => (mem_cl _).2 (pts_sub (i := j - i) (by omega) (c ▸ (mem_cl _).1 m))
  · exact h1 fun d τ m => (mem_cl _).2 (pts_sub (i := i - j) (by omega) (c ▸ (mem_cl _).1 m))
def Hom (M : List (Cl x)) (t : ℝ) : Prop := ∀ a ∈ M, IsSegmentClass a ∧ nx a = t
theorem Hom.pos (h : Hom M t) : ∀ a ∈ M, 0 < dm a := fun a m => (h a m).1.pos
theorem Hom.perm (h : Hom M t) (p : M.Perm M') : Hom M' t := fun a m => h a (p.mem_iff.2 m)
theorem Hom.dl (h : Hom M t) : Hom (M.map dl) (-t) := List.forall_mem_map.2 fun a m =>
  ⟨(h a m).1.dl, by rw [nx_dl_eq_neg (h.pos a m), (h a m).2]⟩
theorem exists_isQ_unlinked (d : Dat β π M) (h : Hom M t) : ∃ Δ, IsSegmentQuotientFamily β π Δ ∧ ∀ i j, ¬ (Δ i).Linked (Δ j) := by
  have : ∀ i, ∃ Δ : AutomorphicRepresentationsGL.Sg x.v, IsSeg Δ.σ Δ.k (reindexToFin (π i)) ∧ nx (cl Δ.σ) = t := fun i => by
    obtain ⟨⟨c, k, s⟩, e⟩ := h _ (d.mem i)
    obtain ⟨_, m, _, σ, s', -, rfl⟩ := id s
    exact ⟨⟨m, σ, k, s'.1⟩, s.any s'.1, s.nx.symm.trans e⟩
  choose Δ a b using this
  exact ⟨Δ, a, fun i j => unl ((b i).trans (b j).symm)⟩
theorem ofFn_perm {α : Type*} {r r' : ℕ} {f : Fin r → α} {g : Fin r' → α} :
    (List.ofFn f).Perm (List.ofFn g) ↔ ∃ e : Fin r ≃ Fin r', ∀ i, f i = g (e i) := by
  classical
  rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map]
  refine ⟨fun h => ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq ?_, fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩, fun ⟨o, h⟩ => ?_⟩
  · have := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at this
    simp only [Fintype.card_subtype, eq_comm (b := c)]
    exact this
  · conv_rhs => rw [← Finset.map_univ_equiv o, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => h i
theorem exists_blockPerm_iff_perm (d : Dat β π L) (d' : Dat β' π' L') : (∃ s, IsBlockPermutation π π' s) ↔ L.Perm L' := by
  rw [← d.2, ← d'.2, ofFn_perm]; simp only [cl_eq]; rfl
theorem twistedTempered_of_homogeneous (ne : M ≠ []) (h : Hom M t) : ClassEmbedsInProduct (cl ρ) M → IsTwistedTempered ρ t := fun ⟨n, ρ', β, π, g, e, d, E⟩ => by
  have tc : ∀ i, IsTwistedTempered (π i) t := fun i => (h _ (d.mem i)).2 ▸ (h _ (d.mem i)).1.tc
  refine temperedCriterion_cl e ⟨g, fun μ y ⟨z, q, k⟩ => ?_, by simpa using SquareIntegrableExponents.CE_sum_of_emb g E (e := fun _ => t) fun i => (tc i).2.2⟩
  obtain ⟨T, t2, t1⟩ := SquareIntegrableExponents.emb_X E
  obtain ⟨s, -, H⟩ := SquareIntegrableExponents.geoEx (lv β) (Jac.smooth_nS (smooth_ten d.1)) (κ := μ) (x := μ) (z := z) (fun a b _ => id)
    (SquareIntegrableExponents.gl_t (v := x.v) μ ▸ q.ex.inj ((Jac.glD x.v _).exh trivial) g.1 (Jac.smooth_leviInducedRepresentation _) t1 t2)
  simpa [Finset.mul_sum, mul_comm] using hit d.1 (e := fun _ => t) (fun i => (tc i).2.1) H k
theorem exponent_eq_of_homogeneous (ne : M ≠ []) (h : Hom M t) (e : ClassEmbedsInProduct τ M) : nx τ = t := by
  obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨n, _, ρ, g, rfl⟩ := rep' (a := τ) (e.dim.1 ▸ (h.pos a m).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem m)))
  exact normalizedExponent_eq_of_centralExponent g (twistedTempered_of_homogeneous ne h e).2.2
theorem comb (t : ℝ) (P : Multiset (Cl x × ℕ)) : ∀ P' : Multiset (Cl x × ℕ), (∀ p ∈ P, 0 < dm p.1 ∧ nx p.1 = t) →
    (∀ p ∈ P', 0 < dm p.1 ∧ nx p.1 = t) → (P.map fun p => (pts p.1 p.2 : Multiset (Cl x))).sum =
      (P'.map fun p => (pts p.1 p.2 : Multiset (Cl x))).sum → P = P' := by
  classical
  have top : ∀ {P P' : Multiset (Cl x × ℕ)}, (∀ p ∈ P', 0 < dm p.1 ∧ nx p.1 = t) → (P.map fun p => (pts p.1 p.2 : Multiset (Cl x))).sum =
      (P'.map fun p => (pts p.1 p.2 : Multiset (Cl x))).sum → ∀ p ∈ P, 0 < dm p.1 ∧ nx p.1 = t → ∃ q ∈ P', p.2 ≤ q.2 ∧ (q.2 ≤ p.2 → p = q) :=
    fun {P P'} h' e p m h => by
    have : unramifiedTwistClass p.1 (p.2 - p.2 / 2) ∈ (P'.map fun p => (pts p.1 p.2 : Multiset (Cl x))).sum :=
      e ▸ Multiset.mem_bind.2 ⟨p, m, mem_pts.2 ⟨_, le_rfl, rfl⟩⟩
    obtain ⟨q, mq, k⟩ := Multiset.mem_bind.1 this
    obtain ⟨i, l, k⟩ := mem_pts.1 k
    have := congrArg nx k
    rw [nx_twc_eq_add h.1, nx_twc_eq_add (h' q mq).1, h.2, (h' q mq).2] at this
    have : 2 * i = p.2 + q.2 := by exact_mod_cast (show (2 * i : ℝ) = p.2 + q.2 by linarith)
    refine ⟨q, mq, by omega, fun c => ?_⟩
    have c : p.2 = q.2 := by omega
    rw [show i = p.2 by omega, ← c] at k
    exact Prod.ext (unramifiedTwistClass_injective k).symm c
  induction P using Multiset.strongInductionOn with
  | ih P ih =>
  intro P' h h' e
  by_cases z : P = 0
  · subst z
    exact (Multiset.eq_zero_of_forall_notMem fun q m => by simpa using top (P' := 0) (by simp) e.symm q m (h' q m)).symm
  obtain ⟨p, m, mx⟩ := P.toFinset.exists_max_image (·.2) (by simpa using z)
  rw [Multiset.mem_toFinset] at m
  obtain ⟨q, mq, -, k⟩ := top h' e p m (h p m)
  obtain ⟨r, mr, l, -⟩ := top h e.symm q mq (h' q mq)
  obtain rfl := k (l.trans (mx r (Multiset.mem_toFinset.2 mr)))
  obtain ⟨P, rfl⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem mq
  rw [ih P (Multiset.lt_cons_self _ _) P' (fun a b => h a (by simp [b])) (fun a b => h' a (by simp [b])) (by simpa using e)]
theorem hom_eq (h : Hom M t) (h' : Hom M' t) (e : ClassEmbedsInProduct τ M) (e' : ClassEmbedsInProduct τ M') : M.Perm M' := by
  have : Nonempty (Cl x) := ⟨τ⟩
  let dt : Cl x → Cl x × ℕ := fun a => Classical.epsilon fun p => IsSegmentClassOf a p.1 p.2
  let sg : Cl x × ℕ → Cl x := fun p => Classical.epsilon fun a => IsSegmentClassOf a p.1 p.2
  have d : ∀ a, IsSegmentClass a → IsSegmentClassOf a (dt a).1 (dt a).2 := fun a ⟨c, k, s⟩ => Classical.epsilon_spec (p := fun p : Cl x × ℕ => IsSegmentClassOf a p.1 p.2) ⟨(c, k), s⟩
  have k : ∀ {M}, Hom M t → ClassEmbedsInProduct τ M → (∀ p ∈ (M : Multiset _).map dt, 0 < dm p.1 ∧ nx p.1 = t) ∧
      (((M : Multiset _).map dt).map fun p => (pts p.1 p.2 : Multiset (Cl x))).sum = supp τ ∧ ((M : Multiset _).map dt).map sg = M :=
    fun {M} h e => ⟨Multiset.forall_mem_map_iff.2 fun a m => ⟨(d a (h a m).1).cu.pos, (d a (h a m).1).nx.symm.trans (h a m).2⟩, by
      rw [e.sq.supp, Multiset.map_map, ← Multiset.sum_coe, ← Multiset.map_coe]
      exact congrArg _ (Multiset.map_congr rfl fun a m => (d a (h a m).1).supp.symm), by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun a m => (Classical.epsilon_spec (p := fun b => IsSegmentClassOf b (dt a).1 (dt a).2)
        ⟨a, d a (h a m).1⟩).uniq (d a (h a m).1)).trans (Multiset.map_id _)⟩
  rw [← Multiset.coe_eq_coe, ← (k h e).2.2, ← (k h' e').2.2, comb t _ _ (k h e).1 (k h' e').1 ((k h e).2.1.trans (k h' e').2.1.symm)]
variable (Z : UnlinkedSegmentsIrreducible) (C : ClassTwistDual.Comm)
include Z
theorem hom_irr (d : Dat β π M) (h : Hom M t) : IrrFn (ParabolicInducedSpace β π 0) := let ⟨Δ, a, b⟩ := exists_isQ_unlinked d h; Z x n β π Δ a b
theorem embeds_of_subquotient_of_homogeneous (h : Hom M t) : ClassSubquotientOfProduct φ M → ClassEmbedsInProduct φ M := fun ⟨n, ρ, β, π, g, e, d, A, a1, a2, q⟩ => by
  have := g.2.1
  have i := hom_irr Z d h
  obtain rfl := (i.2 A a1 a2).resolve_left fun c => by
    obtain ⟨T, t, -⟩ := q
    rw [c, Submodule.map_bot] at t; exact bot_ne_top t
  exact ⟨n, ρ, β, π, g, e, d, quo_emb a2 i q⟩
theorem hom_uniq (h : Hom M t) (e : ClassEmbedsInProduct φ M) (e' : ClassEmbedsInProduct φ' M) : φ = φ' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := e
  obtain ⟨m, ρ', β', π', g', rfl, d', -⟩ := id e'
  obtain rfl : m = n := (d'.sum).symm.trans (d.sum)
  have i := BernsteinZelevinskyTheory.irr_fn.1 (hom_irr Z d h)
  have k : ∀ {ρ : Rp (GLv (Fin m) x.v)}, ρ.Good → Emb (ParabolicInducedSpace β π 0) ρ → AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicRepresentationsGL.parabolicProduct β π) := fun {ρ} g e => by
    obtain ⟨T, t1, t2⟩ := (BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 e
    have := g.2.1
    have su := t1.surj i fun c => let ⟨y, hy⟩ := exists_ne (0 : ρ.Y); hy (t2 (by simp [c]))
    exact ⟨LinearEquiv.ofBijective T ⟨t2, fun y => let ⟨z, _, h⟩ := su.ge (Submodule.mem_top (x := y)); ⟨z, h⟩⟩, fun g y => t1 g y trivial⟩
  exact cl_eq_of_rIso g (tr (k g e) (sy (k g' (e'.any g' d))))
omit Z in
include C in
theorem hom_perm (h : Hom M t) (p : M.Perm M') : ClassEmbedsInProduct φ M → ClassEmbedsInProduct φ M' := fun ⟨n, ρ, β, π, g, e, d, E⟩ => by
  obtain ⟨β', π', d'⟩ := exists_dat (h.perm p).pos ((p.map dm).sum_eq.symm.trans d.sum)
  obtain ⟨s, k⟩ := (exists_blockPerm_iff_perm d d').2 p
  obtain ⟨Δ, a, b⟩ := exists_isQ_unlinked d h
  exact ⟨n, ρ, β', π', g, e, d', BernsteinZelevinskyTheory.emb_le (C x n β β' π π' Δ s a b k) E⟩
end LocalHarmonicAnalysis.GeometricLemma
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open WeilDeligneTheory (Pt)
open AutomorphicRepresentationsGL (reidx IsBlockPermutation IsDual reindexToFin SC IsSeg InD IsSegmentQuotientFamily rhoB IrrFn UnlinkedSegmentsIrreducible QuasiSquareIntegrableIffSegment IsStandardOrder)
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.LinkedSegments
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {L L' M M' T T' : List (Cl x)}
  {φ φ' τ a a' b c c' : Cl x} {ρ ρ' : Rp (GLv ι x.v)} {s t : ℝ}
def IsStandardList (L : List (Cl x)) : Prop := (∀ a ∈ L, IsSegmentClass a) ∧ L.Pairwise fun a b => nx a ≤ nx b
def IsEquicentralSegmentProduct (τ : Cl x) (M : List (Cl x)) : Prop := M ≠ [] ∧ Hom M (nx τ) ∧ ClassEmbedsInProduct τ M
def IsTemperedBlockList (T : List (Cl x)) : Prop := ∀ τ ∈ T, ∃ M, IsEquicentralSegmentProduct τ M
theorem isTemperedBlockList_of_equicentral {Ms} (h : List.Forall₂ IsEquicentralSegmentProduct T Ms) : IsTemperedBlockList T := by
  induction h with
  | nil => simp [IsTemperedBlockList]
  | cons a _ ih => exact List.forall_mem_cons.2 ⟨⟨_, a⟩, ih⟩
theorem IsTemperedBlockList.tc (h : IsTemperedBlockList T) (d : Dat β π T) (i) : IsTwistedTempered (π i) (nx (cl (π i))) := let ⟨_, a, b, c⟩ := h _ (d.mem i); twistedTempered_of_homogeneous a b c
theorem groups (h : IsStandardList L) : ∃ Ms : List (List (Cl x)), Ms.flatten = L ∧ (∀ M ∈ Ms, M ≠ [] ∧ ∃ t, Hom M t) ∧
    Ms.Pairwise fun M M' => ∀ a ∈ M, ∀ b ∈ M', nx a < nx b := by
  induction L with
  | nil => exact ⟨[], rfl, by simp, .nil⟩
  | cons a L ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.imp List.forall_mem_cons.1 List.pairwise_cons.1 h
    obtain ⟨Ms, rfl, b, c⟩ := ih ⟨h2, h4⟩
    have one : Hom [a] (nx a) := by simp [Hom, h1]
    obtain _ | ⟨M, Ms⟩ := Ms
    · exact ⟨[[a]], rfl, by simpa using ⟨_, one⟩, by simp⟩
    obtain ⟨⟨ne, t, hm⟩, b'⟩ := List.forall_mem_cons.1 b
    obtain ⟨c1, c2⟩ := List.pairwise_cons.1 c
    obtain ⟨u, mu⟩ := List.exists_mem_of_ne_nil _ ne
    have le : nx a ≤ t := (hm u mu).2 ▸ h3 u (by simp [mu])
    have lt : ∀ M' ∈ Ms, ∀ w ∈ M', nx a < nx w := fun M' m w k => le.trans_lt ((hm u mu).2 ▸ c1 M' m u mu w k)
    rcases le.eq_or_lt with e | e
    · exact ⟨(a :: M) :: Ms, rfl, List.forall_mem_cons.2 ⟨⟨by simp, t, List.forall_mem_cons.2 ⟨⟨h1, e⟩, hm⟩⟩, b'⟩,
        List.pairwise_cons.2 ⟨fun M' m => List.forall_mem_cons.2 ⟨lt M' m, c1 M' m⟩, c2⟩⟩
    · exact ⟨[a] :: M :: Ms, rfl, List.forall_mem_cons.2 ⟨⟨by simp, _, one⟩, b⟩, List.pairwise_cons.2
        ⟨List.forall_mem_cons.2 ⟨by simpa using fun w k => (hm w k).2 ▸ e, by simpa using lt⟩, c⟩⟩
theorem eq_of_EL_of_pairwise_nx_lt (h : IsTemperedBlockList T) (o : T.Pairwise fun a b => nx a < nx b) (e : ClassEmbedsInProduct φ T) (e' : ClassEmbedsInProduct φ' T) : φ = φ' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := e
  obtain ⟨m, ρ', β', π', g', rfl, d', -⟩ := id e'
  obtain rfl : m = n := (d'.sum).symm.trans (d.sum)
  exact cl_eq_of_rIso g (iso_of_embeds_in_standard_module (h.tc d) (fun i j l => List.pairwise_ofFn.1 (d.2.symm ▸ o :) l) g g' e (e'.any g' d))
theorem c_uniq (h : IsTemperedBlockList T) (h' : IsTemperedBlockList T') (o : T.Pairwise fun a b => nx a < nx b) (o' : T'.Pairwise fun a b => nx a < nx b)
    (e : ClassEmbedsInProduct φ T) (e' : ClassEmbedsInProduct φ T') : T = T' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := e
  obtain ⟨β', π', d'⟩ := exists_dat e'.dim.2 (e'.dim.1.symm.trans ((dm_class_eq_card g).trans (Fintype.card_fin n)))
  obtain ⟨s, k, -⟩ := uniq (h.tc d) (h'.tc d') (fun i j l => List.pairwise_ofFn.1 (d.2.symm ▸ o :) l)
    (fun i j l => List.pairwise_ofFn.1 (d'.2.symm ▸ o' :) l) g e (e'.any g d')
  exact List.Perm.eq_of_pairwise (fun a b _ _ h k => (h.not_gt k).elim) o o' ((exists_blockPerm_iff_perm d d').1 ⟨s, k⟩)
theorem c_opp (h : IsTemperedBlockList T) (o : T.Pairwise fun a b => nx b < nx a) : IsQuotientOfProduct₂ φ T → ClassEmbedsInProduct φ T.reverse := by
  rintro ⟨n, ρ, β, π, g, rfl, d, q⟩
  obtain ⟨α, gα, E, s, k, r⟩ := opp (h.tc d) (fun i j l => List.pairwise_ofFn.1 (d.2.symm ▸ o :) l) g q
  refine ⟨n, ρ, _, α, g, rfl, ⟨gα, ?_⟩, E⟩
  have : ∀ i : Fin β.r, cl (α i) = cl (π i.rev) := fun i => by
    rw [cl_eq.2 (k i.rev), r, Fin.rev_rev]
  rw [← d.2]
  refine List.ext_getElem (by simp [rv]) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_reverse, this]
  exact congrArg (fun j => cl (π j)) (Fin.ext (by simp [Fin.val_rev, Nat.sub_sub, add_comm]))
variable (Z : UnlinkedSegmentsIrreducible) (C : ClassTwistDual.Comm)
include Z
theorem coarse (h : IsStandardList L) : ∃ T Ms, Ms.flatten = L ∧ List.Forall₂ IsEquicentralSegmentProduct T Ms ∧ (T.Pairwise fun a b => nx a < nx b) ∧
    ∀ φ, ClassEmbedsInProduct φ L → ClassEmbedsInProduct φ T := by
  obtain ⟨Ms, rfl, b, c⟩ := groups h
  have : Nonempty (Cl x) := ⟨Quotient.mk (st x) ⟨0, ⟨ℂ, 1⟩⟩⟩
  let f : List (Cl x) → Cl x := fun M => Classical.epsilon (ClassEmbedsInProduct · M)
  have k : ∀ M ∈ Ms, IsEquicentralSegmentProduct (f M) M := fun M m => by
    obtain ⟨ne, t, hm⟩ := b M m
    have e : ClassEmbedsInProduct (f M) M := Classical.epsilon_spec (exists_class_embeds_product hm.pos)
    exact ⟨ne, exponent_eq_of_homogeneous ne hm e ▸ hm, e⟩
  refine ⟨Ms.map f, Ms, rfl, List.forall₂_map_left_iff.2 (List.forall₂_same.2 k), List.pairwise_map.2
    (c.imp_of_mem fun {M M'} m m' e => ?_), fun φ e => ?_⟩
  · obtain ⟨u, mu⟩ := List.exists_mem_of_ne_nil _ (k M m).1
    obtain ⟨w, mw⟩ := List.exists_mem_of_ne_nil _ (k M' m').1
    rw [← ((k M m).2.1 u mu).2, ← ((k M' m').2.1 w mw).2]; exact e u mu w mw
  · obtain ⟨T, a, e⟩ := e.coarsen fun M m => (b M m).1
    have : List.Forall₂ Eq T (Ms.map f) := List.forall₂_map_right_iff.2
      (((List.forall₂_and_left _ _).2 ⟨k, a.flip⟩).imp fun M τ h => hom_uniq Z h.1.2.1 (embeds_of_subquotient_of_homogeneous Z h.1.2.1 h.2) h.1.2.2).flip
    exact List.forall₂_eq_eq_eq.le _ _ this ▸ e
theorem eq_of_EL_of_Sd (h : IsStandardList L) (e : ClassEmbedsInProduct φ L) (e' : ClassEmbedsInProduct φ' L) : φ = φ' :=
  let ⟨_, _, _, a, b, c⟩ := coarse Z h; eq_of_EL_of_pairwise_nx_lt (isTemperedBlockList_of_equicentral a) b (c _ e) (c _ e')
theorem sd_uniq (h : IsStandardList L) (h' : IsStandardList L') (e : ClassEmbedsInProduct φ L) (e' : ClassEmbedsInProduct φ L') : L.Perm L' := by
  obtain ⟨T, Ms, rfl, a, b, c⟩ := coarse Z h
  obtain ⟨T', Ms', rfl, a', b', c'⟩ := coarse Z h'
  obtain rfl := c_uniq (isTemperedBlockList_of_equicentral a) (isTemperedBlockList_of_equicentral a') b b' (c _ e) (c' _ e')
  clear b b' c c' e e' h h'
  induction a generalizing Ms' with
  | nil => cases a'; rfl
  | cons p _ ih => cases a' with | cons p' q => exact (hom_eq p.2.1 p'.2.1 p.2.2 p'.2.2).append (ih _ q)
include C
theorem resort (L' : List (Cl x)) : ∀ A L, IsStandardList L → IsStandardList L' → L.Perm L' → ClassEmbedsInProduct φ (A ++ L) → ClassEmbedsInProduct φ (A ++ L') := by
  induction L' with
  | nil => intro A L _ _ p e; rwa [p.eq_nil] at e
  | cons b L' ih =>
    intro A L h h' p e
    obtain ⟨X, Y, rfl⟩ := List.append_of_mem (p.mem_iff.2 List.mem_cons_self)
    have hm : Hom (X ++ [b]) (nx b) := fun a m => ⟨h.1 a (by simp at m ⊢; tauto), by
      rcases List.mem_append.1 m with m | m
      · refine ((List.pairwise_append.1 h.2).2.2 a m b (by simp)).antisymm ?_
        rcases List.mem_cons.1 (p.mem_iff.1 (List.mem_append_left _ m)) with e | e
        exacts [by rw [e], (List.pairwise_cons.1 h'.2).1 a e]
      · rw [List.mem_singleton.1 m]⟩
    obtain ⟨ψ, s, e⟩ := ClassEmbedsInProduct.grp (A := A) (M := X ++ [b]) (B := Y) (by simpa using e) (by simp)
    have := e.ins (hom_perm C hm (List.perm_append_singleton _ _) (embeds_of_subquotient_of_homogeneous Z hm s))
    have sub : (X ++ Y).Sublist (X ++ b :: Y) := by simp
    simpa using ih (A ++ [b]) (X ++ Y) ⟨fun a m => h.1 a (sub.subset m), h.2.sublist sub⟩
      ⟨fun a m => h'.1 a (by simp [m]), (List.pairwise_cons.1 h'.2).2⟩ (List.perm_middle.symm.trans p).cons_inv (by simpa using this)
theorem EL_reverse_of_QL_of_Sd (h : IsStandardList L.reverse) (q : IsQuotientOfProduct₂ φ L) : ClassEmbedsInProduct φ L.reverse := by
  have dc : ∀ a ∈ L, IsSegmentClass a := fun a m => h.1 a (List.mem_reverse.2 m)
  have e := EL_dl_map_of_QL q
  obtain ⟨T, Ms, f, a, b, c⟩ := coarse Z (L := L.map dl) ⟨List.forall_mem_map.2 fun a m => (dc a m).dl,
    List.pairwise_map.2 ((List.pairwise_reverse.1 h.2).imp_of_mem fun m m' e => by
      rwa [nx_dl_eq_neg (dc _ m).pos, nx_dl_eq_neg (dc _ m').pos, neg_le_neg_iff])⟩
  have p := (c _ e).dim.2
  have q' := QL_dl_map_of_EL (c _ e)
  obtain ⟨n, ρ, -, -, g, rfl, -⟩ := q
  rw [dl_dl_cl_eq_cl g] at q'
  have a' : List.Forall₂ IsEquicentralSegmentProduct (T.map dl) (Ms.map fun M => (M.map dl).reverse) :=
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (((List.forall₂_and_left _ _).2 ⟨p, a⟩).imp fun τ M ⟨p, h1, h2, h3⟩ =>
      have k := List.reverse_perm (M.map dl)
      ⟨by simpa using h1, nx_dl_eq_neg p ▸ h2.dl.perm k.symm, hom_perm C h2.dl k.symm (embeds_of_subquotient_of_homogeneous Z h2.dl (QL_dl_map_of_EL h3).sq)⟩))
  have := (c_opp (isTemperedBlockList_of_equicentral a') (List.pairwise_map.2 (b.imp_of_mem fun m m' e => by
    rwa [nx_dl_eq_neg (p _ m), nx_dl_eq_neg (p _ m'), neg_lt_neg_iff])) q').stage (List.rel_reverse (a'.imp fun _ _ h => h.2.2))
  have k : (Ms.map fun M => (M.map dl).reverse).reverse.flatten = (Ms.flatten.map dl).reverse := by
    rw [List.map_flatten, List.reverse_flatten, List.map_map]; rfl
  rwa [k, f, List.map_map, List.map_congr_left (f := dl ∘ dl) (g := id) fun a m => dualClass_dualClass (dc a m).pos, List.map_id] at this
omit Z C in
theorem std_sd (Q : QuasiSquareIntegrableIffSegment) (h : IsStandardOrder β π) : ∃ L, Dat β π L ∧ IsStandardList L.reverse := by
  obtain ⟨e, an, h⟩ := h
  have k := fun i => have := ne_B β i; isSegmentClass_of_essentiallySquareIntegrable Q (h i)
  exact ⟨_, ⟨fun i => good_d (h i), rfl⟩, fun a m => let ⟨i, e⟩ := List.mem_ofFn.1 (List.mem_reverse.1 m); e ▸ (k i).1,
    List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun i j l => by rw [(k i).2, (k j).2]; exact an l.le)⟩
theorem langlandsQuotient_iso_sub_reverse (Q : QuasiSquareIntegrableIffSegment) (x : Pt) (n : ℕ) (β β' : Blocks n) (d : ∀ i, Rp (GLv (β.B i) x.v)) (d') (s : Fin β.r ≃ Fin β'.r) (ρ ρ')
    (_ : 0 < n) (h : IsStandardOrder β d) (p : IsBlockPermutation d d' s) (r : ∀ i, (s i : ℕ) + i + 1 = β.r) (g : Rp.Good ρ) (g' : Rp.Good ρ')
    (q : Quo (ParabolicInducedSpace β d 0) ρ) (e : Emb (ParabolicInducedSpace β' d' 0) ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨L, D, S⟩ := std_sd Q h
  have c := fun i => cl_eq.2 (p i)
  refine iso_of_class_eq₂ g g' (eq_of_EL_of_Sd Z S (EL_reverse_of_QL_of_Sd Z C S ⟨n, ρ, β, d, g, rfl, D, q⟩) ⟨n, ρ', β', d', g', rfl,
    ⟨fun k => s.apply_symm_apply k ▸ good_cl (c _) (D.1 _), ?_⟩, e⟩)
  have hr : β'.r = β.r := by simpa using (Fintype.card_congr s).symm
  rw [← D.2]
  refine List.ext_getElem (by simp [hr]) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_reverse, c]
  simp only [List.length_ofFn] at h1
  rw [show (⟨i, h1⟩ : Fin β'.r) = s _ from Fin.ext ?_]
  have := r ⟨(List.ofFn fun i => cl (d i)).length - 1 - i, by simp; omega⟩
  simp only [List.length_ofFn] at this ⊢; omega
theorem langlandsQuotient_iso_iff_blockPerm (Q : QuasiSquareIntegrableIffSegment) (x : Pt) (n : ℕ) (β β' : Blocks n) (d : ∀ i, Rp (GLv (β.B i) x.v)) (d') (ρ ρ')
    (_ : 0 < n) (h : IsStandardOrder β d) (h' : IsStandardOrder β' d') (g : Rp.Good ρ) (g' : Rp.Good ρ') (q : Quo (ParabolicInducedSpace β d 0) ρ)
    (q' : Quo (ParabolicInducedSpace β' d' 0) ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' ↔ ∃ s, IsBlockPermutation d d' s := by
  obtain ⟨L, D, S⟩ := std_sd Q h
  obtain ⟨L', D', S'⟩ := std_sd Q h'
  have e := EL_reverse_of_QL_of_Sd Z C S ⟨n, ρ, β, d, g, rfl, D, q⟩
  have e' := EL_reverse_of_QL_of_Sd Z C S' ⟨n, ρ', β', d', g', rfl, D', q'⟩
  rw [exists_blockPerm_iff_perm D D', ← List.reverse_perm', ← List.perm_reverse (l₂ := L')]
  exact ⟨fun i => sd_uniq Z S S' e (cl_eq_of_rIso g i ▸ e'), fun p => iso_of_class_eq₂ g g' (eq_of_EL_of_Sd Z S' (resort Z C _ [] _ S S' p e) e')⟩
end LocalHarmonicAnalysis.GeometricLemma
end
end
section
namespace LocalHarmonicAnalysis.GeometricLemma
theorem langlands_classification_of_zelevinsky (Z : AutomorphicRepresentationsGL.UnlinkedSegmentsIrreducible) (C : ClassTwistDual.Comm) (Q : AutomorphicRepresentationsGL.QuasiSquareIntegrableIffSegment) : AutomorphicRepresentationsGL.PadicLanglandsClassification := ⟨langlandsQuotient_iso_sub_reverse Z C Q, langlandsQuotient_iso_iff_blockPerm Z C Q, LocalHarmonicAnalysis.langlandsQuotient_surjective⟩
end LocalHarmonicAnalysis.GeometricLemma
end
