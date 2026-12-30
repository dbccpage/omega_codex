import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.JacquetModules
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' κ : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ M W}
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem filt (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (hc : DM.Cusp σ) (μ') : ∃ (N : ℕ)
    (A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ)) (s : Fin N → Equiv.Perm (Fin n)), A 0 = ⊥ ∧ A N = ⊤ ∧
    (∀ i : Fin N, A i ≤ A (i + 1)) ∧ (∀ i, ∀ q ∈ D.P μ', ∀ f ∈ A i, leviInducedRepresentation j (D.U μ) σ q f ∈ A i) ∧
    (∀ i a (ha : EqOn σ σ ⊤ a), ∀ f ∈ A i, cmp _ ha f ∈ A i) ∧ (∀ i a, ν (s i a) = ν a) ∧
    (∀ i k, (∀ a, μ (s i a) = μ (s k a)) → i = k) ∧
    (WhittakerFunctionals.Cells (D.P μ) (D.P μ') fun j => D.w (s j)) ∧ (∀ i f, f ∈ A i ↔ ∀ g, f.1 g ≠ 0 → g ∈ WhittakerFunctionals.OO (D.P μ) (D.P μ') (fun j => D.w (s j)) i) ∧
    ∀ i : Fin N, ((∃ a b, ν a = ν b ∧ μ (s i a) = μ (s i b) ∧ μ' a ≠ μ' b) ∧
      A (i + 1) ≤ A i ⊔ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ')) ∨ ∃ Φ, Semi L σ μ' (s i) (A i) (A (i + 1)) Φ := by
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
    fun i a ha f hf => comp_mem_compactInductionSubmodule hf (cE a ha), h1, fun i k e => by_contra fun ne => c.ne i k ne (mem_Z.2
      ⟨D.w (s i) * (D.w (s k))⁻¹, fun a b hab => ?_, 1, one_mem _, by simp⟩), c, fun i f => ⟨fun h => h.2.2.2, fun h => let a := L.mem_induced_iff_mem_compactInduction.1 f.2; ⟨a.1, a.2.1, a.2.2.1, h⟩⟩, fun i => ?_⟩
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
  by_cases bad : ∃ a b, ν a = ν b ∧ μ (s i a) = μ (s i b) ∧ μ' a ≠ μ' b
  · refine .inl ⟨bad, fun f hf => tr f (ge.sep hE ((hA f).1 hf) fun q _ J _ _ ℓ hℓ => ?_)⟩
    obtain ⟨a, b, e1, e2, e3⟩ := bad
    have : ∀ y, ℓ y = 0 := fun y => coinvariantsKer_le₂ (S := LinearMap.ker ℓ) (fun m hm y => by
      have hp := D.L_le μ (L.mem m)
      have e : D.w (s i) * ((D.w (s i))⁻¹ * j m * D.w (s i)) * (D.w (s i))⁻¹ = j m := by group
      have h2 : (D.w (s i))⁻¹ * j m * D.w (s i) ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e.symm ▸ hp)
      have := hℓ _ ⟨by simpa [Function.comp_def] using (L.gt.weyl_conj_mem_unipotent_iff (μ := μ' ∘ (s i).symm) (h1 i)).1 (e.symm ▸ L.U.2 hm), h2⟩ y
      rw [rho_eq h2] at this
      simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
      simpa [sub_eq_zero] using this) ((hc (μ' ∘ (s i).symm) (L.gm.all _) fun c => e3 (by
        simpa using L.cen.1 c (s i a) (s i b) ((L.e _ _).2 ⟨by rw [h1, h1, e1], e2⟩))).ge trivial)
    simp [this]
  right
  have fine : ∀ a b, ν a = ν b → μ (s i a) = μ (s i b) → μ' a = μ' b := fun a b x y => by_contra fun z => bad ⟨a, b, x, y, z⟩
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
end LocalCoefficients.SteinbergJacquetFiltration
end
end
section
open Polynomial LinearMap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
section tr
variable {W Z : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] {S : Module.End ℂ W} {A B : Submodule ℂ W}
def IsProjectionOntoSubmodule (A : Submodule ℂ W) (p : Module.End ℂ W) : Prop := (∀ x, p x ∈ A) ∧ ∀ x ∈ A, p x = x
theorem exists_projection_onto_submodule₂ (A : Submodule ℂ W) : ∃ p, IsProjectionOntoSubmodule A p :=
  let ⟨r, h⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  ⟨A.subtype ∘ₗ r, fun x => (r x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩)⟩
def tau (S : Module.End ℂ W) (A : Submodule ℂ W) : ℂ := trace ℂ W (S * (exists_projection_onto_submodule₂ A).choose)
def IsStableSubmodule₇ (S : Module.End ℂ W) (A : Submodule ℂ W) : Prop := ∀ x ∈ A, S x ∈ A
variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
theorem tau_eq (h : IsStableSubmodule₇ S A) {p} (hp : IsProjectionOntoSubmodule A p) : tau S A = trace ℂ W (S * p) := by
  obtain ⟨a, b⟩ := (exists_projection_onto_submodule₂ A).choose_spec
  unfold tau
  generalize (exists_projection_onto_submodule₂ A).choose = q at a b
  have e1 : S * q = p * (S * q) := LinearMap.ext fun x => (hp.2 _ (h _ (a x))).symm
  have e2 : S * q * p = S * p := LinearMap.ext fun x => congrArg S (b _ (hp.1 x))
  rw [e1, trace_mul_comm, e2]
theorem tau_top : tau S ⊤ = trace ℂ W S := by rw [tau_eq (A := ⊤) (p := 1) (fun _ _ => trivial) ⟨fun _ => trivial, fun _ _ => rfl⟩, mul_one]
theorem tau_bot : tau S ⊥ = 0 := by
  rw [tau_eq (p := 0) (fun x h => by simp_all) ⟨fun _ => by simp, fun x h => by simp_all⟩]; simp
theorem tau_sup (hA : IsStableSubmodule₇ S A) (hB : IsStableSubmodule₇ S B) : tau S (A ⊔ B) + tau S (A ⊓ B) = tau S A + tau S B := by
  obtain ⟨r, r1, r2⟩ := exists_projection_onto_submodule₂ (A ⊔ B)
  obtain ⟨q, q1, q2⟩ := exists_projection_onto_submodule₂ (A ⊓ B)
  obtain ⟨s, hs⟩ := (A.subtype.coprod B.subtype).rangeRestrict.exists_rightInverse_of_surjective (range_rangeRestrict _)
  have e : range (A.subtype.coprod B.subtype) = A ⊔ B := by simp [range_coprod]
  let u := s ∘ₗ r.codRestrict _ fun x => e.ge (r1 x)
  let a : Module.End ℂ W := A.subtype ∘ₗ fst _ _ _ ∘ₗ u
  let b : Module.End ℂ W := B.subtype ∘ₗ snd _ _ _ ∘ₗ u
  have ab : ∀ x, a x + b x = r x := fun x => congrArg Subtype.val (LinearMap.congr_fun hs ⟨r x, e.ge (r1 x)⟩)
  have ha : ∀ x, a x ∈ A := fun x => (u x).1.2
  have hb : ∀ x, b x ∈ B := fun x => (u x).2.2
  have sAB : IsStableSubmodule₇ S (A ⊔ B) := fun x => sup_le (c := (A ⊔ B).comap S) (fun y h => Submodule.mem_sup_left (hA y h))
    (fun y h => Submodule.mem_sup_right (hB y h)) (x := x)
  rw [tau_eq sAB ⟨r1, r2⟩, tau_eq (A := A ⊓ B) (p := q * r) (fun x h => ⟨hA x h.1, hB x h.2⟩) ⟨fun x => q1 _, fun x h => by
      rw [Module.End.mul_apply, r2 x (Submodule.mem_sup_left h.1), q2 x h]⟩,
    tau_eq (p := a + q * b) hA ⟨fun x => add_mem (ha x) (q1 _).1, fun x h => by
      have := (ab x).trans (r2 x (Submodule.mem_sup_left h))
      rw [LinearMap.add_apply, Module.End.mul_apply, q2 _ ⟨by rw [eq_sub_of_add_eq' this]; exact sub_mem h (ha x), hb x⟩, this]⟩,
    tau_eq (p := b + q * a) hB ⟨fun x => add_mem (hb x) (q1 _).2, fun x h => by
      have := (ab x).trans (r2 x (Submodule.mem_sup_right h))
      rw [LinearMap.add_apply, Module.End.mul_apply, q2 _ ⟨ha x, by rw [eq_sub_of_add_eq this]; exact sub_mem h (hb x)⟩,
        add_comm, this]⟩, ← map_add, ← map_add, ← mul_add, ← mul_add, ← show a + b = r from LinearMap.ext ab, mul_add q]
  congr 2; abel
theorem tau_ker {T : W →ₗ[ℂ] Z} (hT : Function.Surjective T) {S' : Module.End ℂ Z} (h : ∀ x, T (S x) = S' (T x)) :
    trace ℂ Z S' = tau S ⊤ - tau S (ker T) := by
  obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective (range_eq_top.2 hT)
  have hs' : ∀ z, T (s z) = z := LinearMap.congr_fun hs
  rw [tau_top, tau_eq (p := 1 - s ∘ₗ T) (fun x hx => by simp_all) ⟨fun x => by simp [hs'], fun x hx => by simp_all⟩,
    mul_sub, map_sub, mul_one, sub_sub_cancel, show S * (s ∘ₗ T) = (S ∘ₗ s) ∘ₗ T from rfl, trace_comp_comm']
  congr 1; ext z; simp [h, hs']
theorem tau_zero {I : Type} (t : Finset I) (e : I → Module.End ℂ W) (hA : IsStableSubmodule₇ S A) (h1 : ∀ i, IsStableSubmodule₇ (e i) A)
    (h2 : ∀ x ∈ A, ∑ i ∈ t, e i x = x) (h3 : ∀ i x, e i (e i x) = e i x) (h4 : ∀ i x, e i (S (e i x)) = 0) : tau S A = 0 := by
  obtain ⟨p, p1, p2⟩ := exists_projection_onto_submodule₂ A
  have : S * p = ∑ i ∈ t, (S * e i * p) * (e i * p) := LinearMap.ext fun x => by
    simp only [LinearMap.sum_apply, Module.End.mul_apply, fun i => p2 _ (h1 i _ (p1 x)), h3]
    rw [← map_sum, h2 _ (p1 x)]
  rw [tau_eq hA ⟨p1, p2⟩, this, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [trace_mul_comm, show e i * p * (S * e i * p) = 0 from LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, p2 _ (hA _ (h1 i _ (p1 x))), h4]; rfl, map_zero]
theorem tau_line {x : W} (x0 : x ≠ 0) (h : S x = x) : tau S (Submodule.span ℂ {x}) = 1 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ x0
  have sp : ∀ y ∈ Submodule.span ℂ {x}, S y = y := fun y hy => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy; rw [map_smul, h]
  have m : ∀ y, l y • x ∈ Submodule.span ℂ {x} := fun y => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  rw [tau_eq (p := l.smulRight x) (fun y hy => by rwa [sp y hy]) ⟨m, fun y hy => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy; simp [hl]⟩,
    show S * l.smulRight x = l.smulRight x from LinearMap.ext fun y => sp _ (m y), trace_smulRight, hl]
end tr
section fl
variable {V : Type} [AddCommGroup V] [Module ℂ V]
structure Fl (T : Module.End ℂ V) (C : Submodule ℂ V) (N : ℕ) (A : ℕ → Submodule ℂ V) (Φ : Fin N → V →ₗ[ℂ] ℂ)
    (α : Fin N → ℂ) : Prop where
  a0 : A 0 = ⊥
  aN : A N = ⊤
  mo : ∀ i : Fin N, A i ≤ A (i + 1)
  st : ∀ i, IsStableSubmodule₇ T (A i)
  sc : IsStableSubmodule₇ T C
  ker : ∀ i : Fin N, ∀ f ∈ A (i + 1), Φ i f = 0 ↔ f ∈ A i ⊔ C
  eig : ∀ i : Fin N, ∀ f ∈ A (i + 1), Φ i (T f) = α i • Φ i f
  inj : Function.Injective α
variable {T : Module.End ℂ V} {C Y Y' : Submodule ℂ V} {N : ℕ} {A : ℕ → Submodule ℂ V} {Φ : Fin N → V →ₗ[ℂ] ℂ} {α : Fin N → ℂ}
def FlagStepOccurs (A : ℕ → Submodule ℂ V) (Φ : Fin N → V →ₗ[ℂ] ℂ) (Y : Submodule ℂ V) (i : Fin N) : Prop :=
  ∃ f ∈ Y, f ∈ A (i + 1) ∧ Φ i f ≠ 0
theorem IsStableSubmodule₇.aeval (h : IsStableSubmodule₇ T Y) (p : ℂ[X]) : IsStableSubmodule₇ (aeval T p) Y := fun f hf => SymplecticTransfer.G2.aeval_mem h p f hf
namespace Fl
variable (H : Fl T C N A Φ α)
include H
theorem split (c : C ≤ Y) {i : Fin N} {f} (hf : f ∈ Y) (h : f ∈ A (i + 1)) (z : Φ i f = 0) :
    ∃ a ∈ Y, a ∈ A i ∧ f - a ∈ C := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ((H.ker i f h).1 z)
  exact ⟨a, by simpa using sub_mem hf (c hb), ha, by simpa⟩
theorem down (c : C ≤ Y) (le : Y ≤ Y') (h : ∀ i, FlagStepOccurs A Φ Y' i → FlagStepOccurs A Φ Y i) : Y' ≤ Y := by
  have : ∀ i ≤ N, ∀ f ∈ Y', f ∈ A i → f ∈ Y := fun i => by
    induction i with
    | zero => intro _ f _ h; rw [H.a0] at h; simp_all
    | succ i ih =>
      intro hi
      have k : ∀ f ∈ Y', f ∈ A (i + 1) → Φ ⟨i, hi⟩ f = 0 → f ∈ Y := fun f a b z => by
        obtain ⟨x, x1, x2, x3⟩ := H.split (c.trans le) (i := ⟨i, hi⟩) a b z
        simpa using add_mem (c x3) (ih (by omega) x x1 x2)
      intro f a b
      by_cases z : Φ ⟨i, hi⟩ f = 0
      · exact k f a b z
      obtain ⟨g, g1, g2, g3⟩ := h ⟨i, hi⟩ ⟨f, a, b, z⟩
      simpa using add_mem (k (f - (Φ ⟨i, hi⟩ f / Φ ⟨i, hi⟩ g) • g) (sub_mem a (Y'.smul_mem _ (le g1)))
        (sub_mem b (Submodule.smul_mem _ _ g2)) (by simp [div_mul_cancel₀ _ g3])) (Y.smul_mem (Φ ⟨i, hi⟩ f / Φ ⟨i, hi⟩ g) g1)
  exact fun f hf => this N le_rfl f hf (H.aN.ge trivial)
theorem kill (c : C ≤ Y) (s : IsStableSubmodule₇ T Y) (i) (hi : i ≤ N) : ∃ p : ℂ[X],
    (∀ z, (∀ k : Fin N, (k : ℕ) < i → FlagStepOccurs A Φ Y k → α k ≠ z) → p.eval z ≠ 0) ∧ ∀ f ∈ Y, f ∈ A i → aeval T p f ∈ C := by
  induction i with
  | zero => exact ⟨1, by simp, fun f _ h => by rw [H.a0] at h; simp_all⟩
  | succ i ih =>
    obtain ⟨p, p1, p2⟩ := ih (by omega)
    have k : ∀ f ∈ Y, f ∈ A (i + 1) → Φ ⟨i, hi⟩ f = 0 → aeval T p f ∈ C := fun f a b z => by
      obtain ⟨x, x1, x2, x3⟩ := H.split c (i := ⟨i, hi⟩) a b z
      simpa using add_mem (H.sc.aeval p _ x3) (p2 x x1 x2)
    by_cases e : FlagStepOccurs A Φ Y ⟨i, hi⟩
    · refine ⟨p * (X - Polynomial.C (α ⟨i, hi⟩)), fun z h => ?_, fun f a b => ?_⟩
      · simpa [sub_eq_zero] using ⟨p1 z fun k hk => h k (by omega), (h ⟨i, hi⟩ (by simp) e).symm⟩
      · rw [map_mul]
        exact k _ (s.aeval _ _ a) ((H.st _).aeval _ _ b) (by simp [H.eig ⟨i, hi⟩ f b])
    · exact ⟨p, fun z h => p1 z fun k hk => h k (by omega), fun f a b => k f a b (by_contra fun z => e ⟨f, a, b, z⟩)⟩
theorem ev {i : Fin N} {f} (h : f ∈ A (i + 1)) (p : ℂ[X]) : Φ i (aeval T p f) = p.eval (α i) • Φ i f :=
  LocalHarmonicAnalysis.SquareIntegrableExponents.aeval_eig (H.st _) (H.eig i) p f h
theorem sup (c : C ≤ Y) (s : IsStableSubmodule₇ T Y) (c' : C ≤ Y') (s' : IsStableSubmodule₇ T Y') {i} (h : FlagStepOccurs A Φ (Y ⊔ Y') i) : FlagStepOccurs A Φ Y i ∨ FlagStepOccurs A Φ Y' i := by
  by_contra! n
  obtain ⟨p, p1, p2⟩ := H.kill c s N le_rfl
  obtain ⟨q, q1, q2⟩ := H.kill c' s' N le_rfl
  obtain ⟨f, a, b, z⟩ := h
  have : aeval T (p * q) f ∈ C := sup_le (c := C.comap (aeval T (p * q)))
    (fun y h => by rw [Submodule.mem_comap, mul_comm, map_mul]; exact H.sc.aeval _ _ (p2 y h (H.aN.ge trivial)))
    (fun y h => by rw [Submodule.mem_comap, map_mul]; exact H.sc.aeval _ _ (q2 y h (H.aN.ge trivial))) a
  have := (H.ker i _ ((H.st _).aeval _ _ b)).2 (Submodule.mem_sup_right this)
  rw [H.ev b] at this
  simp [z, p1 (α i) fun k _ e e' => n.1 (H.inj e' ▸ e), q1 (α i) fun k _ e e' => n.2 (H.inj e' ▸ e)] at this
theorem inf (c : C ≤ Y) (s : IsStableSubmodule₇ T Y) (c' : C ≤ Y') (s' : IsStableSubmodule₇ T Y') {i} (h : FlagStepOccurs A Φ Y i) (h' : FlagStepOccurs A Φ Y' i) :
    FlagStepOccurs A Φ (Y ⊓ Y') i := by
  obtain ⟨f, a, b, z⟩ := h
  obtain ⟨g, a', b', z'⟩ := h'
  obtain ⟨p, p1, p2⟩ := H.kill (Y := ⊤) le_top (fun _ _ => trivial) i i.2.le
  obtain ⟨x, -, x2, x3⟩ := H.split (Y := ⊤) le_top (f := f - (Φ i f / Φ i g) • g) trivial (sub_mem b (Submodule.smul_mem _ _ b'))
    (by simp [div_mul_cancel₀ _ z'])
  refine ⟨aeval T p f, ⟨s.aeval _ _ a, ?_⟩, (H.st _).aeval _ _ b, ?_⟩
  · simpa using add_mem (c' (add_mem (H.sc.aeval p _ x3) (p2 x trivial x2))) (s'.aeval p _ (Y'.smul_mem (Φ i f / Φ i g) a'))
  · rw [H.ev b]
    simp [z, p1 (α i) fun k hk _ e => by rw [H.inj e] at hk; omega]
end Fl
end fl
end LocalCoefficients.SteinbergJacquetFiltration
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem IsStableSubmodule₇.sup {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {A B} (hA : IsStableSubmodule₇ T A) (hB : IsStableSubmodule₇ T B) : IsStableSubmodule₇ T (A ⊔ B) :=
  fun x => sup_le (c := (A ⊔ B).comap T) (fun y h => Submodule.mem_sup_left (hA y h))
    (fun y h => Submodule.mem_sup_right (hB y h)) (x := x)
def m0 (n : ℕ) : Fin n → ℤ := fun a => -(a : ℤ)
def mp (n : ℕ) : Fin n → ℤ := fun a => (a : ℤ)
abbrev GG (v : Pl F) (n : ℕ) := GL (Fin n) (Fv F v)
abbrev InducedTrivialRep (v : Pl F) (n : ℕ) := leviInductionSpace ((glD v (Fin n)).L (m0 n)).subtype ((glD v (Fin n)).U (m0 n))
  (1 : Representation ℂ ((glD v (Fin n)).L (m0 n)) ℂ)
abbrev XX (v : Pl F) (n : ℕ) : Representation ℂ (GG v n) (InducedTrivialRep v n) := leviInducedRepresentation _ _ _
abbrev UnipotentCoinvariantKernel₃ (v : Pl F) (n : ℕ) := cv (XX v n) (unipotentRadicalGL (mp n) (Fv F v))
theorem lv0 {μ : Fin n → ℤ} (h : Function.Injective μ) : IsLeviIdentification (glD v (Fin n)) ((glD v (Fin n)).levi (m0 n) trivial)
    ((glD v (Fin n)).L (m0 n)).subtype 0 (m0 n) μ :=
  ⟨gt_gl, gt_gl.levi _ (by simp), fun _ => rfl, fun a b => by simp [m0, h.eq_iff, Fin.ext_iff]⟩
theorem m0_inj : Function.Injective (m0 n) := fun a b h => by simpa [m0, Fin.ext_iff] using h
theorem mp_inj : Function.Injective (mp n) := fun a b h => by simpa [mp, Fin.ext_iff] using h
theorem mem_V {f : GG v n → ℂ} : f ∈ InducedTrivialRep v n ↔ FSmooth f ∧ ∀ p ∈ weightParabolicGL v (m0 n), ∀ g, f (p * g) = f g :=
  and_congr_right fun _ => ⟨fun h p hp g => by
    obtain ⟨m, u, hu, rfl⟩ := (lv0 m0_inj).dec hp
    exact h m u hu g, fun h m u hu g => h _ (mul_mem m.2.1 (rad_le_par hu)) g⟩
theorem sm1 {H : Type} [Group H] [TopologicalSpace H] : Smooth (1 : Representation ℂ H ℂ) := fun ξ => by simp
theorem ir1 {H : Type} [Group H] : Irred (1 : Representation ℂ H ℂ) := ⟨inferInstance, fun W _ => eq_bot_or_eq_top W⟩
theorem cu1 : ((glD v (Fin n)).levi (m0 n) trivial).Cusp (1 : Representation ℂ _ ℂ) := fun κ _ h =>
  absurd (fun a b r => by rw [m0_inj r.2]) h
theorem smX : Smooth (XX v n) := smooth_leviInducedRepresentation _
theorem admissible_inducedTrivialRep : Admis (XX v n) := (glD v (Fin n)).ind_adm (μ := m0 n) trivial (σ := 1)
  ⟨sm1, fun _ _ => ⟨⊤, inferInstance, fun _ _ => trivial⟩⟩
theorem exh (μ : Fin n → ℤ) : IsExhaustedByCompactSubgroups (unipotentRadicalGL μ (Fv F v)) := (glD v (Fin n)).exh (μ := μ) trivial
def al (v : Pl F) (s : Equiv.Perm (Fin n)) (x : Fin n → ℤ) : ℂ :=
  ((qv v ^ ((S (m0 n) (x ∘ s.symm) : ℝ) / 2 - (S (mp n) x : ℝ) / 2) : ℝ) : ℂ)
theorem S_m0 (y : Fin n → ℤ) : S (m0 n) y = ∑ a : Fin n, y a * (n - 1 - 2 * a) := by
  have : ∀ a b : Fin n, (if m0 n b < m0 n a then y a - y b else 0) = (if a < b then y a else 0) - (if a < b then y b else 0) :=
    fun a b => by simp only [m0, neg_lt_neg_iff, Nat.cast_lt, Fin.val_fin_lt]; split_ifs <;> simp
  simp only [S, this, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => if a < b then y b else 0), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio]
  have := a.2
  simp only [Finset.sum_const, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
theorem S_mp (y : Fin n → ℤ) : S (mp n) y = -S (m0 n) y := by
  simp only [S, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [m0, mp, neg_lt_neg_iff]; split_ifs <;> simp
def x0 (n : ℕ) : Fin n → ℤ := fun a => (n : ℤ) ^ (a : ℕ)
theorem exponent_perm_injective : Function.Injective fun s : Equiv.Perm (Fin n) => al v s (x0 n) := fun s s' h => by
  simp only [al, Complex.ofReal_inj, Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne', sub_left_inj] at h
  have h : S (m0 n) (x0 n ∘ s.symm) = S (m0 n) (x0 n ∘ s'.symm) := by
    exact_mod_cast (show (S (m0 n) (x0 n ∘ s.symm) : ℝ) = S (m0 n) (x0 n ∘ s'.symm) by linarith)
  rw [S_m0, S_m0, ← Equiv.sum_comp s] at h
  conv at h => rhs; rw [← Equiv.sum_comp s']
  simp only [Function.comp, Equiv.symm_apply_apply, mul_sub, Finset.sum_sub_distrib, sub_right_inj, x0, mul_left_comm _ (2 : ℤ),
    ← Finset.mul_sum] at h
  refine Equiv.ext (congrFun (finFunctionFinEquiv.injective (Fin.ext ?_)))
  simp only [finFunctionFinEquiv_apply, mul_comm]
  exact_mod_cast mul_left_cancel₀ two_ne_zero h
structure Dat (v : Pl F) (n N : ℕ) (A : ℕ → Submodule ℂ (InducedTrivialRep v n)) (s : Fin N → Equiv.Perm (Fin n))
    (Φ : Fin N → InducedTrivialRep v n →ₗ[ℂ] ℂ) : Prop where
  c : WhittakerFunctionals.Cells (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) fun j => permGL _ (s j)
  sup : ∀ i f, f ∈ A i ↔ ∀ g, f.1 g ≠ 0 → g ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) (fun j => permGL _ (s j)) i
  st : ∀ i, ∀ q ∈ weightParabolicGL v (mp n), ∀ f ∈ A i, XX v n q f ∈ A i
  eig : ∀ x (i : Fin N), ∀ f ∈ A (i + 1), Φ i (XX v n (tG v x) f) = al v (s i) x • Φ i f
  fl : Fl (XX v n (tG v (x0 n))) (UnipotentCoinvariantKernel₃ v n) N A Φ fun i => al v (s i) (x0 n)
theorem ex_dat (v : Pl F) (n : ℕ) : ∃ N A s Φ, Dat v n N A s Φ := by
  obtain ⟨N, A, s, a0, aN, mo, st, -, h1, un, c, sp, H⟩ := filt (lv0 (v := v) (m0_inj (n := n))) sm1 cu1 (mp n)
  have hw : (fun j => (glD v (Fin n)).w (s j)) = fun j => permGL _ (s j) := funext fun j => gt_gl.φ_w (h1 j)
  rw [hw] at c sp
  choose Φ hΦ using fun i => (H i).resolve_left fun ⟨⟨a, b, _, e, e'⟩, _⟩ => e' (by rw [(s i).injective (m0_inj e)])
  set L := lv0 (v := v) (m0_inj (n := n))
  set L' := lv0 (v := v) (mp_inj (n := n))
  have g : ∀ i, Gd (m0 n) (m0 n) (s i) := fun i a b => by simp [m0_inj.eq_iff]
  have ev := fun i => (hΦ i).eqv _ _ _ _ L' (g i)
  have eig : ∀ x (i : Fin N), ∀ f ∈ A (i + 1), Φ i (XX v n (tG v x) f) = al v (s i) x • Φ i f := fun x i f hf => by
    have := ev i f hf (((glD v (Fin n)).levi (m0 n) trivial).t x)
    have cn : ∀ y, ((glD v (Fin n)).levi (m0 n) trivial).Cen y := fun y a b r => by rw [m0_inj r.2]
    have e := weylConjugation_torus L.gm L'.gm (g i) (x ∘ (s i).symm)
    rw [show (x ∘ (s i).symm) ∘ s i = x by ext; simp] at e
    rw [e, leviModulus_eq_leviHalfSumRealCharacter, leviModulus_eq_leviHalfSumRealCharacter, leviHalfSumRealCharacter, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ (L.gm.all _) (cn _), realCharacter_torus_eq_rpow _ _ (L.gm.all _) (cn _), leviRootSum_zero_eq_rootSum, leviRootSum_zero_eq_rootSum, Subgroup.subtype_apply,
      (glD v (Fin n)).levi_t (μ := x) trivial trivial, gl_t] at this
    have q0 : ((qv v ^ ((S (mp n) x : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).ne'
    refine mul_left_cancel₀ q0 (this.trans ?_)
    rw [al, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (residueCard_pos₃ v)]; simp
  refine ⟨N, A, s, Φ, c, sp, st, eig, a0, aN, mo, fun i => st i _ tG_mem_levGL.1, fun f hf => action_mem_coinvariantsKer_of_conj (fun u hu => par_norm tG_mem_levGL.1 hu) hf,
    fun i f hf => ⟨fun z => (hΦ i).sep f hf fun q hq => ?_, (hΦ i).zero f hf⟩, eig _,
    fun i k e => un i k fun a => by rw [exponent_perm_injective e]⟩
  obtain ⟨m, u, hu, rfl⟩ := L'.dec hq
  have := ev i _ (st _ _ ((glD v (Fin n)).U_le _ hu) f hf) m
  rw [(hΦ i).inv f hf u hu, z, map_zero, smul_zero, smul_eq_zero, ← pi_mul] at this
  exact this.resolve_left (Units.ne_zero _)
theorem injective_of_cuspidal_jacquet_quotient_for_borel {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GG v n) W} (sq : SubQ (XX v n) ρ) {μ}
    {τ : Rp ((glD v (Fin n)).L μ)} {Q : W →ₗ[ℂ] τ.Y} (gτ : τ.Good) (cτ : ((glD v _).levi μ trivial).Cusp τ.π)
    (pm : IsParabolicModuleMap ρ ((glD v _).U μ) τ.π Q) (sur : Function.Surjective Q) : Function.Injective μ := by
  obtain ⟨lam, L'⟩ := (gt_gl (v := v)).lv μ
  have := locallyCompactSpace_closed_subgroup ((glD v (Fin n)).L_closed μ)
  obtain ⟨A, R, a, b, c'⟩ := (glD v _).subquotient_jacquetModule smX (μ := μ) trivial sq
  have s1 : SubQ (L'.jac (XX v n)) (L'.jac ρ) := ⟨A, R, fun m => a _, b, fun m => c' _⟩
  have s2 : SubQ (L'.jac ρ) τ.π := ⟨⊤, (cv ρ _).liftQ Q fun y => map_eq_zero_of_mem_coinvariantKernel pm.2, inv_top,
      eq_top_iff.2 fun y _ => let ⟨y, k⟩ := sur y; ⟨Submodule.Quotient.mk y, trivial, k⟩, fun m y _ => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y; exact pm.1 m y⟩
  obtain ⟨s', gd, -⟩ := geo (σ := (1 : Representation ℂ _ ℂ)) (lv0 m0_inj) L' sm1 ir1 cu1 gτ.1 gτ.2 cτ (s1.trans s2)
  exact fun a b e => s'.injective (m0_inj ((gd a b).2 ((L'.e a b).2 ⟨rfl, e⟩)))
theorem borel₂ {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GG v n) W} (hs : Smooth ρ) (hi : Irred ρ)
    (sq : SubQ (XX v n) ρ) {κ x : Fin n → ℤ} {z} (hx : ∀ a b, κ a = κ b → x a = x b) (h : HasInvariantEigenfunctional ρ (unipotentRadicalGL κ _) (tG v x) z) :
    ∃ s : Equiv.Perm (Fin n), (∀ a b, κ (s a) < κ (s b) → mp n a < mp n b) ∧ HasInvariantEigenfunctional ρ (unipotentRadicalGL (mp n) _) (tG v (x ∘ s)) z := by
  obtain ⟨s, μ, an, rf, τ, Q, gτ, cτ, pm, sur, ev⟩ := expo hs hi hx h
  have inj := injective_of_cuspidal_jacquet_quotient_for_borel sq gτ cτ pm sur
  have sa := an.strictAnti_of_injective inj
  have := gτ.2.1
  obtain ⟨w, w0⟩ := exists_ne (0 : τ.Y)
  obtain ⟨w, rfl⟩ := sur w
  have q0 : HasInvariantEigenfunctional ρ (unipotentRadicalGL μ _) (tG v (x ∘ s)) z := HasInvariantEigenfunctional.of (fun e => w0 (by simp [e])) pm.2 ev
  have q := q0.perm Fin.revPerm
  have e : unipotentRadicalGL (μ ∘ Fin.revPerm) (Fv F v) = unipotentRadicalGL (mp n) _ := Subgroup.ext fun g => by
    simp only [mem_unipotentRadicalGL, Rad, Function.comp, sa.le_iff_ge, mp, Fin.revPerm_apply, Fin.rev_le_rev, Nat.cast_le, Fin.val_fin_le]
  rw [e] at q
  refine ⟨s * Fin.revPerm, fun a b e => ?_, by rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]; exact q⟩
  have := rf a.rev b.rev e
  rw [sa.lt_iff_gt, Fin.rev_lt_rev] at this
  simpa [mp] using this
theorem le_of_le_sup_jacquet_ker {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    {X : Representation ℂ G V} {U : Subgroup G} (hU : IsExhaustedByCompactSubgroups U) (hs : Smooth X)
    (H : ∀ ρ : Rp G, ρ.Good → SubQ X ρ.π → cv ρ.π U ≠ ⊤) {A B : Submodule ℂ V} (hA : Inv X A) (hB : Inv X B)
    (h : B ≤ A ⊔ cv X U) (le : A ≤ B) : B ≤ A := fun f hf => by_contra fun nf => by
  have hA' : Inv (sub _ B hB) (A.comap B.subtype) := fun g (x : B) hx => hA g x.1 (Submodule.mem_comap.1 hx)
  obtain ⟨ρ, g, -, s2⟩ := irr_fix (smooth_quo (smooth_sub hs hB) hA') (f := Submodule.Quotient.mk ⟨f, hf⟩)
    fun e => nf ((Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).1 e)
  refine H ρ g (((eqOn_val hB).subquotient_of_injective B.subtype_injective).trans ((subquotient_quotient hA').trans s2)) (eq_top_iff.2 fun y _ => ?_)
  simpa using kill_sq (t := 1) (p := 1) hU (smooth_sub hs hB) hA' s2 (fun x => by
    obtain ⟨a, ha, c, hc, e⟩ := Submodule.mem_sup.1 (h x.2)
    have := hU.inter hs hB (x := x - ⟨a, le ha⟩) (by simpa [← e] using hc)
    have := add_mem (Submodule.mem_sup_left (S := A.comap B.subtype) (x := ⟨a, le ha⟩) ha) (Submodule.mem_sup_right this)
    rw [add_sub_cancel] at this
    rw [map_one]; exact this) y
theorem faith {A B : Submodule ℂ (InducedTrivialRep v n)} (hA : Inv (XX v n) A) (hB : Inv (XX v n) B) (h : B ≤ A ⊔ UnipotentCoinvariantKernel₃ v n) (le : A ≤ B) :
    B ≤ A := le_of_le_sup_jacquet_ker (exh (mp n)) smX (fun ρ g sq => by
  have := g.2.1
  obtain ⟨s, -, q⟩ := borel₂ g.1 g.2 sq
    (κ := 0) (x := 0) (z := 1) (fun _ _ _ => rfl) (HasInvariantEigenfunctional.of (q := LinearMap.id) (fun e => one_ne_zero (α := Module.End ℂ ρ.Y) e)
      (fun u hu y => by rw [show u = 1 from Units.ext (Matrix.ext fun a b => mem_unipotentRadicalGL.1 hu a b le_rfl)]; simp)
      fun y => by simp [tG_map_zero])
  exact q.ne_top) hA hB h le
namespace Dat
variable {N : ℕ} {A : ℕ → Submodule ℂ (InducedTrivialRep v n)} {s : Fin N → Equiv.Perm (Fin n)} {Φ : Fin N → InducedTrivialRep v n →ₗ[ℂ] ℂ}
  (H : Dat v n N A s Φ) {P Q R : Submodule ℂ (InducedTrivialRep v n)}
include H
theorem sb (hP : Inv (XX v n) P) : IsStableSubmodule₇ (XX v n (tG v (x0 n))) (P ⊔ UnipotentCoinvariantKernel₃ v n) := IsStableSubmodule₇.sup (hP _) H.fl.sc
theorem le_of (hP : Inv (XX v n) P) (hQ : Inv (XX v n) Q) (le : P ≤ Q)
    (h : ∀ i, FlagStepOccurs A Φ (Q ⊔ UnipotentCoinvariantKernel₃ v n) i → FlagStepOccurs A Φ (P ⊔ UnipotentCoinvariantKernel₃ v n) i) : Q ≤ P :=
  faith hP hQ (le_sup_left.trans (H.fl.down le_sup_right (sup_le_sup_right le _) h)) le
theorem e_sup (hP : Inv (XX v n) P) (hQ : Inv (XX v n) Q) {i} (h : FlagStepOccurs A Φ ((P ⊔ Q) ⊔ UnipotentCoinvariantKernel₃ v n) i) :
    FlagStepOccurs A Φ (P ⊔ UnipotentCoinvariantKernel₃ v n) i ∨ FlagStepOccurs A Φ (Q ⊔ UnipotentCoinvariantKernel₃ v n) i :=
  H.fl.sup le_sup_right (H.sb hP) le_sup_right (H.sb hQ) (by rwa [← sup_sup_distrib_right])
theorem e_inf (hP : Inv (XX v n) P) (hQ : Inv (XX v n) Q) {i} (h : FlagStepOccurs A Φ (P ⊔ UnipotentCoinvariantKernel₃ v n) i) (h' : FlagStepOccurs A Φ (Q ⊔ UnipotentCoinvariantKernel₃ v n) i) :
    FlagStepOccurs A Φ ((P ⊓ Q) ⊔ UnipotentCoinvariantKernel₃ v n) i :=
  let ⟨f, a, b⟩ := H.fl.inf le_sup_right (H.sb hP) le_sup_right (H.sb hQ) h h'
  ⟨f, sup_cv_inf_sup_cv_le (exh _) smX hP hQ a, b⟩
end Dat
theorem inv_sup {P Q : Submodule ℂ (InducedTrivialRep v n)} (hP : Inv (XX v n) P) (hQ : Inv (XX v n) Q) : Inv (XX v n) (P ⊔ Q) := fun g =>
  IsStableSubmodule₇.sup (hP g) (hQ g)
theorem FlagStepOccurs.mono {V : Type} [AddCommGroup V] [Module ℂ V] {N} {A : ℕ → Submodule ℂ V} {Φ : Fin N → V →ₗ[ℂ] ℂ} {Y Y' i}
    (h : FlagStepOccurs A Φ Y i) (le : Y ≤ Y') : FlagStepOccurs A Φ Y' i := let ⟨f, a, b⟩ := h; ⟨f, le a, b⟩
theorem distrib {P Q R : Submodule ℂ (InducedTrivialRep v n)} (hP : Inv (XX v n) P) (hQ : Inv (XX v n) Q) (hR : Inv (XX v n) R) :
    P ⊓ (Q ⊔ R) = (P ⊓ Q) ⊔ (P ⊓ R) := by
  obtain ⟨N, A, s, Φ, H⟩ := ex_dat v n
  have i : ∀ {P Q : Submodule ℂ (InducedTrivialRep v n)}, Inv (XX v n) P → Inv (XX v n) Q → Inv (XX v n) (P ⊓ Q) :=
    fun a b g x h => ⟨a g x h.1, b g x h.2⟩
  refine (H.le_of (inv_sup (i hP hQ) (i hP hR)) (i hP (inv_sup hQ hR)) le_inf_sup fun k h => ?_).antisymm le_inf_sup
  have a := h.mono (sup_le_sup_right inf_le_left _)
  exact (H.e_sup hQ hR (h.mono (sup_le_sup_right inf_le_right _))).elim
    (fun b => (H.e_inf hP hQ a b).mono (sup_le_sup_right le_sup_left _))
    fun b => (H.e_inf hP hR a b).mono (sup_le_sup_right le_sup_right _)
end LocalCoefficients.SteinbergJacquetFiltration
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem pos {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ H V} (hs : Smooth π) {J : Subgroup H} (hJ : IsCompact (J : Set H)) (φ : V →ₗ[ℂ] ℂ) {x a : V}
    (h : x - a ∈ cv π J) (hx : ∀ j ∈ J, φ (π j x) = 0 ∨ φ (π j x) = 1) (h1 : φ x = 1) : ¬ ∀ j ∈ J, φ (π j a) = 0 := fun ha => by
  have := isCompact_iff_compactSpace.1 hJ
  letI : MeasurableSpace J := _root_.borel _
  haveI : BorelSpace J := ⟨rfl⟩
  let μ : Measure J := Measure.haarMeasure ⊤
  have hc : ∀ y, Continuous (fun a : J => φ (π (a⁻¹ : J) y)) := fun y =>
    ((orb_lc hs y).comp φ).continuous.comp (continuous_subtype_val.comp continuous_inv)
  have hi : ∀ y, Integrable (fun a : J => φ (π (a⁻¹ : J) y)) μ := fun y =>
    (hc y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let I : V →ₗ[ℂ] ℂ :=
    { toFun := fun y => ∫ a : J, φ (π (a⁻¹ : J) y) ∂μ
      map_add' := fun y y' => by simp only [map_add]; exact integral_add (hi y) (hi y')
      map_smul' := fun c y => by simp only [map_smul]; exact integral_smul c _ }
  have h0 : I (x - a) = 0 := coinvariantsKer_le₂ (S := LinearMap.ker I) (fun b hb ξ => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    have := integral_mul_left_eq_self (μ := μ) (fun a : J => φ (π (a⁻¹ : J) ξ)) (⟨b, hb⟩⁻¹ : J)
    simpa [I, pi_mul] using this) h
  have h2 : I a = 0 := by
    show ∫ b : J, φ (π (b⁻¹ : J) a) ∂μ = 0
    simp only [fun b : J => ha _ (b⁻¹).2, integral_zero]
  rw [map_sub, h2, sub_zero] at h0
  have := (Complex.continuous_re.comp (hc x)).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1)
    (HasCompactSupport.of_compactSpace _) (fun b => by rcases hx _ (b⁻¹).2 with e | e <;> simp_all) (by simp [h1])
  exact this.ne' ((integral_re (hi x)).trans (congrArg Complex.re h0))
def kj (n j : ℕ) : Fin n → ℤ := fun a => if (a : ℕ) ≤ j then -(a : ℤ) else -(a : ℤ) + 1
def qk (n k : ℕ) : Fin n → ℤ := fun a => if (a : ℕ) ≤ k then 0 else -1
theorem par_le {μ ν : Fin n → ℤ} (h : ∀ a b, ν a < ν b → μ a < μ b) : weightParabolicGL v μ ≤ weightParabolicGL v ν := fun g hg a b e => hg a b (h a b e)
theorem B_le_P (j) : weightParabolicGL v (m0 n) ≤ weightParabolicGL v (kj n j) := par_le fun a b => by simp only [kj, m0]; split_ifs <;> omega
theorem B_le_Q (k) : weightParabolicGL v (m0 n) ≤ weightParabolicGL v (qk n k) := par_le fun a b => by simp only [qk, m0]; split_ifs <;> omega
theorem P_le_Q {j k} (h : j ≠ k) : weightParabolicGL v (kj n j) ≤ weightParabolicGL v (qk n k) :=
  par_le fun a b => by simp only [qk, kj]; split_ifs <;> omega
theorem P_le_B {j} (h : n ≤ j + 1) : weightParabolicGL v (kj n j) ≤ weightParabolicGL v (m0 n) :=
  par_le fun a b => by have := a.2; have := b.2; simp only [m0, kj]; split_ifs <;> omega
def tv {a b : Fin n} (h : a ≠ b) (c : Fv F v) : GG v n := ⟨transvection a b c, transvection a b (-c),
  by rw [transvection_mul_transvection_same _ _ h]; simp, by rw [transvection_mul_transvection_same _ _ h]; simp⟩
theorem transvection_val_apply₂ {a b : Fin n} (h : a ≠ b) (c : Fv F v) (i k) :
    (tv h c).val i k = (if i = k then 1 else 0) + if a = i ∧ b = k then c else 0 := by
  simp [tv, transvection, single, one_apply]
theorem continuous_transvection {a b : Fin n} (h : a ≠ b) : Continuous (tv (v := v) h) := by
  have : Continuous fun c : Fv F v => transvection a b c := continuous_matrix fun i j => by
    simp only [transvection, Matrix.add_apply, single, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_neg⟩
theorem perm_mul (s t : Equiv.Perm (Fin n)) : permGL (Fv F v) (s * t) = permGL _ s * permGL _ t :=
  Units.ext (Matrix.ext fun i k => by rw [mul_permGL]; rfl)
theorem perm_one : permGL (Fv F v) (1 : Equiv.Perm (Fin n)) = 1 := Units.ext (by simp [permGL])
theorem diag_ne {b : GG v n} (hb : b ∈ weightParabolicGL v (m0 n)) (i) : b.val i i ≠ 0 := by
  have := b.det_ne_zero
  rw [det_of_upperTriangular (fun i k e => hb i k (by simpa [m0] using e))] at this
  exact Finset.prod_ne_zero_iff.1 this i (by simp)
theorem big {s : Equiv.Perm (Fin n)} (h : (1 : GG v n) ∈ (weightParabolicGL v (m0 n) : Set (GG v n)) * {permGL _ s} * (weightParabolicGL v (mp n) : Set _)) :
    s = 1 := by
  obtain ⟨b, hb, p, hp, e⟩ := GeometricLemmaDoubleCoset.mem_Z.1 h
  have : ∀ k : Fin n, (k : ℕ) ≤ s k := fun k => not_lt.1 fun l => diag_ne hb (s k) (by
    rw [← mul_permGL, eq_inv_of_mul_eq_one_left e.symm]; exact (inv_mem hp : p⁻¹ ∈ _) _ _ (by simpa [mp] using l))
  exact Equiv.ext fun k => Fin.ext ((Finset.sum_eq_sum_iff_of_le fun k _ => this k).1
    (Equiv.sum_comp s fun k => (k : ℕ)).symm k (by simp)).symm
section
variable {a b : Fin n} (ab : (b : ℕ) = a + 1)
include ab
theorem nab : a ≠ b := fun e => by simp [e] at ab
theorem permGL_swap_mem_parabolic : permGL (Fv F v) (Equiv.swap a b) ∈ weightParabolicGL v (kj n a) := fun i k e => one_apply_ne fun e' => by
  revert e; rw [show i = Equiv.swap a b k from e', Equiv.swap_apply_def]
  simp only [kj, Fin.ext_iff]; split_ifs <;> omega
theorem decP {p : GG v n} (hp : p ∈ weightParabolicGL v (kj n a)) : (p ∈ weightParabolicGL v (m0 n) ∧ p.val b a = 0) ∨
    ∃ c, ∃ β ∈ weightParabolicGL v (m0 n), p = β * permGL _ (Equiv.swap a b) * tv (nab ab) c := by
  have z : ∀ i k : Fin n, (k : ℕ) < i → ¬ (i = b ∧ k = a) → p.val i k = 0 := fun i k l h => hp i k (by
    simp only [kj, Fin.ext_iff] at h ⊢; split_ifs <;> omega)
  by_cases h : p.val b a = 0
  · refine .inl ⟨fun i k l => ?_, h⟩
    by_cases e : i = b ∧ k = a
    · rw [e.1, e.2, h]
    · exact z i k (by simpa [m0] using l) e
  refine .inr ⟨p.val b b / p.val b a, p * (tv (nab ab) (p.val b b / p.val b a))⁻¹ * permGL _ (Equiv.swap a b), fun i k l => ?_, by
    rw [mul_assoc (p * _), ← perm_mul, Equiv.swap_mul_self, perm_one]; simp⟩
  have l : (k : ℕ) < i := by simpa [m0] using l
  rw [mul_permGL]
  show (p.val * transvection a b (-(p.val b b / p.val b a)) : Matrix _ _ _) i _ = 0
  by_cases e : k = a
  · subst e
    rw [Equiv.swap_apply_left, mul_transvection_apply_same]
    by_cases e : i = b
    · subst e; field_simp; ring
    · rw [z i k l (by simp [e]), z i b (by simp only [Fin.ext_iff] at e; omega) (by simp [e])]; simp
  by_cases e' : k = b
  · subst e'
    rw [Equiv.swap_apply_right, mul_transvection_apply_of_ne _ _ _ _ (nab ab)]
    exact z _ _ (by omega) (by simp only [Fin.ext_iff]; omega)
  · rw [Equiv.swap_apply_of_ne_of_ne e e', mul_transvection_apply_of_ne _ _ _ _ e']
    exact z _ _ l (by simp [e])
variable {O : Set (GG v n)} (ho : IsOpen O) (hs : ∀ p ∈ weightParabolicGL v (m0 n), ∀ q ∈ weightParabolicGL v (mp n), ∀ g ∈ O, p * g * q ∈ O)
  {s : Equiv.Perm (Fin n)} (hd : s.symm b < s.symm a) (hw : permGL _ s ∈ O)
include hd in
theorem permGL_conj_tv_mem_parGL (c : Fv F v) : (permGL _ s)⁻¹ * tv (nab ab) c * permGL _ s ∈ weightParabolicGL v (mp n) := fun i k l => by
  have l : i < k := by simpa [mp] using l
  rw [perm_conj, transvection_val_apply₂, if_neg (s.injective.ne l.ne), if_neg, add_zero]
  rintro ⟨rfl, rfl⟩
  simp [l.not_gt] at hd
include ho hs hd hw
theorem step1 : permGL _ (Equiv.swap a b * s) ∈ O := by
  have : ∀ᶠ y in 𝓝 (0 : Fv F v), tv (nab ab).symm y * permGL _ s ∈ O :=
    ((continuous_transvection _).mul_const _).continuousAt.eventually_mem (ho.mem_nhds (by
      rwa [show tv (nab ab).symm (0 : Fv F v) = 1 from Units.ext (by simp [tv]), one_mul]))
  obtain ⟨y, y1, y0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  obtain ⟨c, β, hβ, e⟩ := (decP ab (p := tv (nab ab).symm y) fun i k l => by
    rw [transvection_val_apply₂, if_neg (by rintro rfl; simp at l), if_neg, add_zero]
    rintro ⟨rfl, rfl⟩; simp [kj, ab] at l).resolve_left fun h => y0 (by simpa [transvection_val_apply₂, (nab ab).symm] using h.2)
  have := hs _ (inv_mem hβ) _ (inv_mem (permGL_conj_tv_mem_parGL ab hd c)) _ y1
  rw [e] at this; rw [perm_mul]; convert this using 1; group
theorem step2 {p : GG v n} (hp : p ∈ weightParabolicGL v (kj n a)) : p * permGL _ s ∈ O := by
  rcases decP ab hp with h | ⟨c, β, hβ, rfl⟩
  · simpa using hs _ h.1 _ (one_mem _) _ hw
  · have := hs _ hβ _ (permGL_conj_tv_mem_parGL ab hd c) _ (step1 ab ho hs hd hw)
    rw [perm_mul] at this; convert this using 1; group
end
theorem desc {s : Equiv.Perm (Fin n)} (h : s ≠ 1) : ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ s.symm b < s.symm a := by
  by_contra! c
  cases n with
  | zero => exact h (Subsingleton.elim _ _)
  | succ m =>
    have := (Fin.monotone_iff_le_succ.2 fun i => c i.castSucc i.succ (by simp)).strictMono_of_injective s.symm.injective
    have e := (this.range_inj strictMono_id).1 (by simp)
    exact h (inv_eq_one.1 (Equiv.ext (congrFun e)))
theorem one_mem_O {O : Set (GG v n)} (ho : IsOpen O) (hs : ∀ p ∈ weightParabolicGL v (m0 n), ∀ q ∈ weightParabolicGL v (mp n), ∀ g ∈ O, p * g * q ∈ O)
    {s : Equiv.Perm (Fin n)} (hw : permGL _ s ∈ O) : 1 ∈ O := by
  classical
  obtain ⟨t, ht, mx⟩ := Finset.exists_max_image (Finset.univ.filter fun s => permGL (Fv F v) s ∈ O)
    (fun s : Equiv.Perm (Fin n) => ∑ i : Fin n, (i : ℤ) * s.symm i) ⟨s, by simpa⟩
  have ht : permGL _ t ∈ O := by simpa using ht
  by_cases e : t = 1
  · rwa [e, perm_one] at ht
  obtain ⟨a, b, ab, hd⟩ := desc e
  have := mx (Equiv.swap a b * t) (by simpa using step1 ab ho hs hd ht)
  rw [← Equiv.sum_comp (Equiv.swap a b), ← sub_nonpos, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add a b (nab ab) fun x hx => by simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, Equiv.Perm.mul_def]] at this
  simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_self, Equiv.swap_apply_left,
    Equiv.swap_apply_right, ab] at this
  have : (t.symm b : ℕ) < t.symm a := hd
  push_cast at *; nlinarith
theorem gen_top {H : Subgroup (GG v n)} (h : ∀ j, weightParabolicGL v (kj n j) ≤ H) : H = ⊤ := by
  have hB : weightParabolicGL v (m0 n) ≤ H := (B_le_P 0).trans (h 0)
  have hp : ∀ s, permGL (Fv F v) s ∈ H := fun s => by
    cases n with
    | zero => rw [Subsingleton.elim s 1, perm_one]; exact one_mem _
    | succ m =>
      have := Equiv.Perm.mclosure_swap_castSucc_succ m
      induction (this.ge (Submonoid.mem_top s)) using Submonoid.closure_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ (permGL_swap_mem_parabolic (by simp))
      | one => rw [perm_one]; exact one_mem _
      | mul x y _ _ a b => rw [perm_mul]; exact mul_mem a b
  obtain ⟨N, s, -, c⟩ := (gt_gl (v := v) (n := n)).cells (m0 n) (m0 n)
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨i, hi⟩ := c.cov g
  obtain ⟨a, ha, b, hb, rfl⟩ := GeometricLemmaDoubleCoset.mem_Z.1 hi
  exact mul_mem (mul_mem (hB ha) ((show (glD v (Fin n)).w (s i) = _ from gt_gl.φ_w fun _ => rfl) ▸ hp _)) (hB hb)
end LocalCoefficients.SteinbergJacquetFiltration
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open Classical
theorem XX_apply_val (g) (f : InducedTrivialRep v n) (x) : (XX v n g f).1 x = f.1 (x * g) := rfl
def LeftInvariantFunctions₂ (P : Subgroup (GG v n)) : Submodule ℂ (InducedTrivialRep v n) where
  carrier := {f | ∀ p ∈ P, ∀ g, f.1 (p * g) = f.1 g}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun a b p hp g => by simp [a p hp, b p hp]
  smul_mem' := fun c _ a p hp g => by simp [a p hp]
theorem Inv_XX_VP (P : Subgroup (GG v n)) : Inv (XX v n) (LeftInvariantFunctions₂ P) := fun g f hf p hp x => by simp only [XX_apply_val, mul_assoc, hf p hp]
def FunctionsSupportedIn (O : Set (GG v n)) : Submodule ℂ (InducedTrivialRep v n) where
  carrier := {f | ∀ g ∉ O, f.1 g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b g h => by simp [a g h, b g h]
  smul_mem' := fun c _ a g h => by simp [a g h]
def evalInducedTrivial (g : GG v n) : InducedTrivialRep v n →ₗ[ℂ] ℂ := LinearMap.proj g ∘ₗ Submodule.subtype _
def mulInducedTrivial (φ : InducedTrivialRep v n) : Module.End ℂ (InducedTrivialRep v n) where
  toFun f := ⟨φ.1 * f.1, mem_V.2 ⟨smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [smooth_iff.1 smX φ, smooth_iff.1 smX f] with j a b
    ext g; exact congrArg₂ (· * ·) (congrFun (congrArg Subtype.val a) g) (congrFun (congrArg Subtype.val b) g)),
    fun p hp g => by simp [(mem_V.1 φ.2).2 p hp, (mem_V.1 f.2).2 p hp]⟩⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' c a := Subtype.ext (mul_smul_comm _ _ _)
theorem mulInducedTrivial_apply (φ f : InducedTrivialRep v n) (g) : (mulInducedTrivial φ f).1 g = φ.1 g * f.1 g := rfl
section
variable {P J : Subgroup (GG v n)}
theorem mk_lr {p j} (hp : p ∈ P) (hj : j ∈ J) (g) : DoubleCoset.mk P J (p * g * j) = DoubleCoset.mk P J g :=
  ((CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨p, hp, j, hj, rfl⟩).symm
theorem mk_l {p} (hp : p ∈ P) (g) : DoubleCoset.mk P J (p * g) = DoubleCoset.mk P J g := by simpa using mk_lr hp J.one_mem g
theorem mk_r {j} (hj : j ∈ J) (g) : DoubleCoset.mk P J (g * j) = DoubleCoset.mk P J g := by simpa using mk_lr P.one_mem hj g
variable (hB : weightParabolicGL v (m0 n) ≤ P) (hJ : IsOpen (J : Set (GG v n)))
def chi (O : DoubleCoset.Quotient (P : Set (GG v n)) J) : InducedTrivialRep v n := ⟨fun g => if DoubleCoset.mk P J g = O then 1 else 0,
  mem_V.2 ⟨smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [hJ.mem_nhds J.one_mem] with j hj
    ext g; simp only [rt, mk_r hj]), fun p hp g => by simp only [mk_l (hB hp)]⟩⟩
theorem chi_val (O g) : (chi hB hJ O).1 g = if DoubleCoset.mk P J g = O then 1 else 0 := rfl
theorem indicator_mem_parabolicInvariants (O) : chi hB hJ O ∈ LeftInvariantFunctions₂ P := fun p hp g => by simp only [chi_val, mk_l hp]
theorem indicator_mem_fixedVectors (O) : chi hB hJ O ∈ fx (XX v n) J := fun j hj => Subtype.ext (funext fun g => by
  simp only [XX_apply_val, chi_val, mk_r hj])
theorem indicator_eq_zero_or_one (O g) : (chi hB hJ O).1 g = 0 ∨ (chi hB hJ O).1 g = 1 := by rw [chi_val]; split_ifs <;> simp
theorem chi_ne {w g} (h : (chi hB hJ (DoubleCoset.mk P J w)).1 g ≠ 0) : ∃ p ∈ P, ∃ j ∈ J, g = p * w * j :=
  (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 (by_contra fun e => h (if_neg (Ne.symm e)))
theorem chi_sum : ∃ t : Finset (DoubleCoset.Quotient (P : Set (GG v n)) J),
    (∀ O ∈ t, ∃ k ∈ IntegralGLSubgroup v (Fin n), O = DoubleCoset.mk P J k) ∧ ∀ f, ∑ O ∈ t, mulInducedTrivial (chi hB hJ O) f = f := by
  obtain ⟨T, h1, h2⟩ := cover_cosets hJ (integralGLSubgroup_compact (v := v) (ι := Fin n))
  refine ⟨T.image (DoubleCoset.mk P J), fun O hO => ?_, fun f => Subtype.ext (funext fun g => ?_)⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hO; exact ⟨k, h1 k hk, rfl⟩
  obtain ⟨p, k, a, b, rfl⟩ := iwasawa_parabolicGL (m0 n) g
  obtain ⟨t, c, d⟩ := h2 k b
  have : DoubleCoset.mk P J (p * k) ∈ T.image (DoubleCoset.mk P J) :=
    Finset.mem_image.2 ⟨t, c, by rw [← mk_lr (hB a) d]; simp [mul_assoc]⟩
  simp [mulInducedTrivial_apply, chi_val, this]
end
abbrev LevelSubgroupGL (v : Pl F) (n m : ℕ) := (glD v (Fin n)).J m
theorem levelSubgroup_isOpen₂ (m) : IsOpen (LevelSubgroupGL v n m : Set (GG v n)) := (glD v (Fin n)).J_open m
theorem exists_iwahori_factorisation_levelSubgroup {m} (hm : 0 < m) {j} (hj : j ∈ LevelSubgroupGL v n m) : ∃ b ∈ weightParabolicGL v (m0 n), ∃ u ∈ unipotentRadicalGL (mp n) (Fv F v), u ∈ LevelSubgroupGL v n m ∧ j = b * u := by
  obtain ⟨u, hu, p, hp, e⟩ := (glD v (Fin n)).iwahori (μ := mp n) hm trivial (inv_mem hj)
  exact ⟨p⁻¹, inv_mem hp.1, u⁻¹, inv_mem hu.1, inv_mem hu.2, by rw [← _root_.mul_inv_rev, ← e, inv_inv]⟩
theorem casselman_eq_top_of_indicator_mem {M : Submodule ℂ (InducedTrivialRep v n)} (hM : Inv (XX v n) M)
    (h : ∀ m, 0 < m → chi le_rfl (levelSubgroup_isOpen₂ m) (DoubleCoset.mk _ _ 1) ∈ M ⊔ UnipotentCoinvariantKernel₃ v n) : M = ⊤ := by
  have key : ∀ m, 0 < m → chi le_rfl (levelSubgroup_isOpen₂ m) (DoubleCoset.mk _ _ 1) ∈ M := fun m hm => by
    obtain ⟨k, hk, c, hc, e⟩ := Submodule.mem_sup.1 (h m hm)
    set f := chi le_rfl (levelSubgroup_isOpen₂ (v := v) (n := n) m) (DoubleCoset.mk _ _ 1)
    obtain ⟨J0, a, b, hc⟩ := (exh _).cv hc
    set D := glD v (Fin n)
    obtain ⟨r, hr⟩ := D.shrink (μ := mp n) (b.union ((D.J_cpt m).inter_left (D.U_closed (mp n))))
      (Set.union_subset a Set.inter_subset_left) hm
    have hr := hr _ trivial (D.gap_nsmul _ r)
    have tB : D.t (r • mp n) ∈ weightParabolicGL v (m0 n) := (D.t_L trivial _).1
    have tB' : D.t (r • mp n) ∈ weightParabolicGL v (mp n) := (D.t_L trivial _).1
    generalize D.t (r • mp n) = t at hr tB tB'
    let N1 := D.U (mp n) ⊓ (D.J m).comap (MulAut.conj t).toMonoidHom
    have cN : IsCompact (N1 : Set (GG v n)) := (D.isCompact_conj_congruenceSubgroup _ m).inter_left (D.U_closed _)
    have eM : ej smX cN f ∈ M := by
      rw [← e, map_add, ej_eq_zero_of_mem_cv smX cN (cv_mono (B := N1) (fun u hu => ⟨a hu, hr u (.inl hu)⟩) hc), add_zero]
      exact ej_mem_of_invariant smX cN (fun j _ => hM j) hk
    have eS : ej smX cN f ∈ FunctionsSupportedIn {g | ∃ p ∈ weightParabolicGL v (m0 n), ∃ u ∈ N1, g = p * u} := ej_mem_of_invariant smX cN (A := FunctionsSupportedIn {g | ∃ p ∈ weightParabolicGL v (m0 n), ∃ u ∈ N1, g = p * u})
      (fun j hj x hx g hg => hx _ fun ⟨p, hp, u, hu, e⟩ => hg ⟨p, hp, u * j⁻¹, mul_mem hu (inv_mem hj), by
        rw [← mul_assoc, ← e]; simp⟩) fun g hg => by_contra fun z => by
      obtain ⟨p, hp, j, hj, rfl⟩ := chi_ne _ _ z
      obtain ⟨b, hb, u, h1, h2, rfl⟩ := exists_iwahori_factorisation_levelSubgroup hm hj
      exact hg ⟨p * b, mul_mem hp hb, u, ⟨h1, hr u (.inr ⟨h1, h2⟩)⟩, by group⟩
    have eF := ej_mem_fx smX cN f
    have e0 : (ej smX cN f).1 1 ≠ 0 := fun z => pos smX cN (evalInducedTrivial 1) (x := f) (a := ej smX cN f)
      (by rw [← neg_sub]; exact neg_mem (ej_sub_mem_cv smX cN f)) (fun j _ => indicator_eq_zero_or_one le_rfl (levelSubgroup_isOpen₂ m) _ _) (if_pos rfl) fun j hj => by rwa [eF j hj]
    generalize ej smX cN f = e at eM eS eF e0
    have : e = e.1 1 • XX v n t⁻¹ f := Subtype.ext (funext fun g => by
      show _ = e.1 1 * f.1 (g * t⁻¹)
      by_cases z : ∃ p ∈ weightParabolicGL v (m0 n), ∃ u ∈ N1, g = p * u
      · obtain ⟨p, hp, u, hu, rfl⟩ := z
        rw [(mem_V.1 e.2).2 p hp, show f.1 (p * u * t⁻¹) = 1 from if_pos (by
          rw [← mk_lr (mul_mem hp (inv_mem tB)) (show t * u * t⁻¹ ∈ LevelSubgroupGL v n m from hu.2) 1]; simp [mul_assoc]), mul_one]
        simpa [XX_apply_val] using congrArg (fun x : InducedTrivialRep v n => x.1 1) (eF u hu)
      · rw [eS g z, show f.1 (g * t⁻¹) = 0 from by_contra fun y => z ?_, mul_zero]
        obtain ⟨p, hp, j, hj, e⟩ := chi_ne _ _ y
        obtain ⟨b, hb, u, h1, h2, rfl⟩ := exists_iwahori_factorisation_levelSubgroup hm hj
        refine ⟨p * b * t, mul_mem (mul_mem hp hb) tB, t⁻¹ * u * t, ⟨show _ ∈ unipotentRadicalGL _ _ by simpa using par_norm (inv_mem tB') h1, ?_⟩, by
          rw [eq_mul_of_mul_inv_eq e]; group⟩
        simpa [mul_assoc] using h2)
    rw [this] at eM
    simpa [pi_inv'] using hM t _ ((M.smul_mem_iff e0).1 eM)
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨m, hm, hf⟩ := (glD v (Fin n)).exists_mem_fixedVectors_congruence smX f
  obtain ⟨t, h1, h2⟩ := chi_sum le_rfl (levelSubgroup_isOpen₂ (v := v) (n := n) m)
  rw [← h2 f]
  refine sum_mem fun O hO => ?_
  obtain ⟨k, hk, rfl⟩ := h1 O hO
  convert M.smul_mem (f.1 k) (hM k⁻¹ _ (key m hm)) using 1
  refine Subtype.ext (funext fun g => ?_)
  show (if _ then 1 else 0) * f.1 g = f.1 k * if _ then 1 else 0
  by_cases z : DoubleCoset.mk (weightParabolicGL v (m0 n)) (LevelSubgroupGL v n m) g = DoubleCoset.mk _ _ k
  · obtain ⟨p, hp, j, hj, rfl⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 z.symm
    rw [if_pos z, if_pos (by rw [← mk_lr hp ((glD v _).J_conj hk hj) 1]; simp [mul_assoc]), mul_assoc, (mem_V.1 f.2).2 p hp,
      ← XX_apply_val, hf j hj, mul_comm]
  · rw [if_neg z, if_neg, zero_mul, mul_zero]
    intro y
    obtain ⟨p, hp, j, hj, e⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 y.symm
    refine z ?_
    rw [eq_mul_of_mul_inv_eq e, ← mk_lr hp ((glD v _).J_conj (inv_mem hk) hj) k]; simp [mul_assoc]
def ParabolicInvariantSum (v : Pl F) (n : ℕ) : ℕ → Submodule ℂ (InducedTrivialRep v n)
  | 0 => ⊥
  | k + 1 => ParabolicInvariantSum v n k ⊔ LeftInvariantFunctions₂ (weightParabolicGL v (kj n k))
theorem parabolicInvariantSum_invariant : ∀ k, Inv (XX v n) (ParabolicInvariantSum v n k)
  | 0 => fun g x h => by simp_all [ParabolicInvariantSum]
  | k + 1 => inv_sup (parabolicInvariantSum_invariant k) (Inv_XX_VP _)
theorem le_parabolicInvariantSum {j} : ∀ k, j < k → LeftInvariantFunctions₂ (weightParabolicGL v (kj n j)) ≤ ParabolicInvariantSum v n k
  | k + 1, h => (Nat.lt_succ_iff_lt_or_eq.1 h).elim (fun h => (le_parabolicInvariantSum k h).trans le_sup_left) fun e => e ▸ le_sup_right
theorem parabolicInvariantSum_le {M} : ∀ k, (∀ j < k, LeftInvariantFunctions₂ (weightParabolicGL v (kj n j)) ≤ M) → ParabolicInvariantSum v n k ≤ M
  | 0, _ => bot_le
  | k + 1, h => sup_le (parabolicInvariantSum_le k fun j hj => h j (by omega)) (h k (by omega))
theorem parabolic_mul_mul_mem_OO {N} {w : Fin N → GG v n} (i) : ∀ p ∈ weightParabolicGL v (m0 n), ∀ q ∈ weightParabolicGL v (mp n),
    ∀ g ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) w i, p * g * q ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) w i := fun p hp q hq g hg => by
  simp only [WhittakerFunctionals.OO, Set.mem_iUnion, GeometricLemmaDoubleCoset.mem_Z] at hg ⊢
  obtain ⟨k, hk, a, ha, b, hb, rfl⟩ := hg
  exact ⟨k, hk, p * a, mul_mem hp ha, b * q, mul_mem hb hq, by group⟩
end LocalCoefficients.SteinbergJacquetFiltration
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open Classical
namespace Dat
variable {N : ℕ} {A : ℕ → Submodule ℂ (InducedTrivialRep v n)} {s : Fin N → Equiv.Perm (Fin n)} {Φ : Fin N → InducedTrivialRep v n →ₗ[ℂ] ℂ}
  (H : Dat v n N A s Φ)
include H
theorem permGL_mem_doubleCosetUnion (i : Fin N) : permGL _ (s i) ∈ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) (fun j => permGL _ (s j)) (i + 1) :=
  (WhittakerFunctionals.OO_succ_eq_union_doubleCoset i).ge (.inr (WhittakerFunctionals.self_mem_doubleCoset₂ _))
theorem permGL_notMem_open_cells (i : Fin N) : permGL _ (s i) ∉ WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) (fun j => permGL _ (s j)) i := fun h => by
  simp only [WhittakerFunctionals.OO, Set.mem_iUnion] at h
  obtain ⟨k, hk, h⟩ := h
  exact H.c.ne i k (by rintro rfl; omega) h
theorem O1 {i : Fin N} (h : (i : ℕ) = 0) : WhittakerFunctionals.OO (weightParabolicGL v (m0 n)) (weightParabolicGL v (mp n)) (fun j => permGL _ (s j)) (i + 1) =
    (weightParabolicGL v (m0 n) : Set (GG v n)) * {permGL _ (s i)} * (weightParabolicGL v (mp n) : Set _) := by
  rw [WhittakerFunctionals.OO_succ_eq_union_doubleCoset, h]; simp [WhittakerFunctionals.OO]
theorem s0 {i : Fin N} : s i = 1 ↔ (i : ℕ) = 0 := by
  have k : ∀ i : Fin N, (i : ℕ) = 0 → s i = 1 := fun i h =>
    big ((H.O1 h).le (one_mem_O (H.c.op _) (parabolic_mul_mul_mem_OO _) (H.permGL_mem_doubleCosetUnion i)))
  refine ⟨fun e => ?_, k i⟩
  rw [H.fl.inj (a₁ := i) (a₂ := ⟨0, i.pos⟩) (by simp only [e, k ⟨0, i.pos⟩ rfl])]
theorem g1 {i : Fin N} (h : (i : ℕ) ≠ 0) : FlagStepOccurs A Φ (ParabolicInvariantSum v n (n - 1) ⊔ UnipotentCoinvariantKernel₃ v n) i := by
  obtain ⟨a, b, ab, hd⟩ := desc (mt H.s0.1 h)
  have st := fun p => step2 (p := p) ab (H.c.op _) (parabolic_mul_mul_mem_OO _) hd (H.permGL_mem_doubleCosetUnion i)
  obtain ⟨W, hW, hW'⟩ := compact_open_separated_mul_right
    (((integralGLSubgroup_compact (v := v) (ι := Fin n)).inter_left (isClosed_weightParabolicGL (μ := kj n a))).image (continuous_mul_const (permGL _ (s i))))
    (H.c.op (i + 1)) (by rintro _ ⟨p, hp, rfl⟩; exact st p hp.1)
  obtain ⟨m, -, hm⟩ := (glD v (Fin n)).exists_J hW
  let f := chi (B_le_P a) (levelSubgroup_isOpen₂ m) (DoubleCoset.mk _ _ (permGL (Fv F v) (s i)))
  have fA : f ∈ A (i + 1) := (H.sup _ _).2 fun g z => by
    obtain ⟨p, hp, j, hj, rfl⟩ := chi_ne _ _ z
    obtain ⟨p', k, h1, h2, rfl⟩ := iwasawa_parabolicGL (m0 n) p
    have := parabolic_mul_mul_mem_OO _ _ h1 _ (one_mem _) _ (hW' (Set.mul_mem_mul
      ⟨k, ⟨((weightParabolicGL v _).mul_mem_cancel_left (B_le_P _ h1)).1 hp, h2⟩, rfl⟩ (hm j hj)))
    simpa [mul_assoc] using this
  refine ⟨f, Submodule.mem_sup_left (le_parabolicInvariantSum _ (by have := b.2; omega) (indicator_mem_parabolicInvariants _ _ _)), fA, fun z => ?_⟩
  obtain ⟨x, hx, c, hc, e⟩ := Submodule.mem_sup.1 ((H.fl.ker i f fA).1 z)
  obtain ⟨J0, j1, j2, hc⟩ := (exh _).cv hc
  exact pos smX j2 (evalInducedTrivial (permGL _ (s i))) (x := f) (a := x) (by simpa [← e] using hc) (fun j _ => indicator_eq_zero_or_one (B_le_P a) (levelSubgroup_isOpen₂ m) _ _)
    (if_pos rfl) fun j hj => by_contra fun z => H.permGL_notMem_open_cells i ((H.sup _ _).1 (H.st _ _ (rad_le_par (j1 hj)) _ hx) _ z)
theorem g3 {i : Fin N} (h : (i : ℕ) = 0) {j} (hj : j + 1 < n) : ¬ FlagStepOccurs A Φ (LeftInvariantFunctions₂ (weightParabolicGL v (kj n j)) ⊔ UnipotentCoinvariantKernel₃ v n) i := by
  rintro ⟨f, a, b, z⟩
  obtain ⟨x, hx, c, hc, e⟩ := Submodule.mem_sup.1 a
  obtain ⟨J0, j1, j2, hc⟩ := (exh _).cv hc
  refine z ((H.fl.ker i f b).2 (Submodule.mem_sup_right (cv_mono j1 ((ej_eq_zero_iff_mem_cv smX j2).1 ?_))))
  have e1 := ej_mem_of_invariant smX j2 (fun j hj => H.st _ _ (rad_le_par (j1 hj))) b
  have e2 : ej smX j2 f ∈ LeftInvariantFunctions₂ (weightParabolicGL v (kj n j)) := by
    rw [← e, map_add, ej_eq_zero_of_mem_cv smX j2 hc, add_zero]; exact ej_mem_of_invariant smX j2 (fun j _ => Inv_XX_VP _ j) hx
  generalize ej smX j2 f = y at e1 e2
  refine Subtype.ext (funext fun g => by_contra fun z => ?_)
  rw [H.sup, H.O1 h, H.s0.2 h, perm_one] at e1
  obtain ⟨p, hp, q, hq, rfl⟩ := GeometricLemmaDoubleCoset.mem_Z.1 (e1 g z)
  have ab : ((⟨j + 1, hj⟩ : Fin n) : ℕ) = (⟨j, by omega⟩ : Fin n) + 1 := rfl
  rw [mul_one, (mem_V.1 y.2).2 p hp, ← e2 _ (permGL_swap_mem_parabolic ab)] at z
  obtain ⟨p', hp', q', hq', e⟩ := GeometricLemmaDoubleCoset.mem_Z.1 (e1 _ z)
  refine nab ab (Equiv.swap_eq_one_iff.1 (big (v := v) (GeometricLemmaDoubleCoset.mem_Z.2 ⟨p'⁻¹, inv_mem hp', q * q'⁻¹, mul_mem hq (inv_mem hq'), ?_⟩)))
  rw [mul_assoc, ← mul_assoc _ q, e]; group
theorem g2 {i : Fin N} (h : (i : ℕ) = 0) {M} (hM : Inv (XX v n) M) (e : A (i + 1) ≤ M ⊔ UnipotentCoinvariantKernel₃ v n) : M = ⊤ :=
  casselman_eq_top_of_indicator_mem hM fun m hm => e ((H.sup _ _).2 fun g z => by
    obtain ⟨p, hp, j, hj, rfl⟩ := chi_ne _ _ z
    obtain ⟨b, hb, u, h1, -, rfl⟩ := exists_iwahori_factorisation_levelSubgroup hm hj
    rw [H.O1 h, H.s0.2 h, perm_one]
    exact GeometricLemmaDoubleCoset.mem_Z.2 ⟨p * b, mul_mem hp hb, u, rad_le_par h1, by group⟩)
theorem g2' {i : Fin N} (h : (i : ℕ) = 0) {M} (hM : Inv (XX v n) M) (t : M ≠ ⊤) :
    ¬ FlagStepOccurs A Φ (M ⊔ UnipotentCoinvariantKernel₃ v n) i ∧ ∃ f ∈ A (i + 1), Φ i f ≠ 0 := by
  have k : ∀ f ∈ A (i + 1), Φ i f = 0 → f ∈ M ⊔ UnipotentCoinvariantKernel₃ v n := fun f a z => by
    have := (H.fl.ker i f a).1 z
    rw [h, H.fl.a0, bot_sup_eq] at this
    exact Submodule.mem_sup_right this
  refine ⟨fun ⟨g, g1, g2, g3⟩ => t (H.g2 h hM fun f a => ?_), by_contra fun z => t (H.g2 h hM fun f a => k f a ?_)⟩
  · simpa using add_mem (k (f - (Φ i f / Φ i g) • g) (sub_mem a (Submodule.smul_mem _ _ g2)) (by simp [div_mul_cancel₀ _ g3]))
      (Submodule.smul_mem _ (Φ i f / Φ i g) g1)
  · exact by_contra fun y => z ⟨f, a, y⟩
end Dat
variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GG v n) W} {T : InducedTrivialRep v n →ₗ[ℂ] W}
  (hi : Irred σ) (hT : Function.Surjective T) (e : EqOn (XX v n) σ ⊤ T)
include e in
theorem ker_inv : Inv (XX v n) (LinearMap.ker T) := fun g x h => by rw [LinearMap.mem_ker, e g x trivial, h, map_zero]
include hi hT in
theorem ker_ne : LinearMap.ker T ≠ ⊤ := fun k => by
  obtain ⟨y, hy⟩ := @exists_ne _ hi.1 0
  obtain ⟨x, rfl⟩ := hT y
  exact hy (k.ge trivial)
include hi hT e
theorem ker_eq : LinearMap.ker T = ParabolicInvariantSum v n (n - 1) := by
  obtain ⟨N, A, s, Φ, H⟩ := ex_dat v n
  obtain ⟨i, -⟩ := H.c.cov 1
  let o : Fin N := ⟨0, i.pos⟩
  obtain ⟨a, f, f1, f2⟩ := H.g2' (i := o) rfl (ker_inv e) (ker_ne hi hT)
  have le : ParabolicInvariantSum v n (n - 1) ≤ LinearMap.ker T := parabolicInvariantSum_le _ fun j hj => by
    refine (hi.2 ((LeftInvariantFunctions₂ (weightParabolicGL v (kj n j))).map T) (by
      rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, Inv_XX_VP _ g x hx, e g x trivial⟩)).elim (fun z => Submodule.map_le_iff_le_comap.1 z.le)
      fun z => ((H.e_sup (Inv_XX_VP _) (ker_inv e) (i := o) ⟨f, Submodule.mem_sup_left ?_, f1, f2⟩).elim
        (H.g3 (i := o) (j := j) rfl (by omega)) a).elim
    rw [← Submodule.comap_map_eq, z]; trivial
  exact (H.le_of (parabolicInvariantSum_invariant _) (ker_inv e) le fun i h => H.g1 fun z => a (by rwa [show o = i from Fin.ext z.symm])).antisymm le
theorem jacquet_exponent_eq {x z} (q : HasInvariantEigenfunctional σ (unipotentRadicalGL (mp n) _) (tG v x) z) : z = al v 1 x := by
  obtain ⟨N, A, s, Φ, H⟩ := ex_dat v n
  obtain ⟨i, -⟩ := H.c.cov 1
  let o : Fin N := ⟨0, i.pos⟩
  obtain ⟨-, f, f1, f2⟩ := H.g2' (i := o) rfl (ker_inv e) (ker_ne hi hT)
  obtain ⟨l, l0, l1, l2⟩ := q
  have c : UnipotentCoinvariantKernel₃ v n ≤ LinearMap.ker (l ∘ₗ T) := coinvariantsKer_le₂ fun u hu y => by simp [e u y trivial, l1 u hu]
  have n0 : l (T f) ≠ 0 := fun z => l0 (LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := hT y
    refine H.fl.down c le_top (fun i _ => ?_) (trivial : y ∈ (⊤ : Submodule ℂ _))
    by_cases h : (i : ℕ) = 0
    · exact ⟨f, z, by rwa [show i = o from Fin.ext h], by rwa [show i = o from Fin.ext h]⟩
    · exact (H.g1 h).mono (sup_le (by rw [← ker_eq hi hT e]; exact LinearMap.ker_le_ker_comp _ _) c))
  have := (H.fl.ker o (XX v n (tG v x) f - al v 1 x • f) (sub_mem (H.st _ _ tG_mem_levGL.1 _ f1) (Submodule.smul_mem _ _ f1))).1
    (by rw [map_sub, H.eig x o f f1, H.s0.2 rfl, map_smul, sub_self])
  rw [H.fl.a0, bot_sup_eq] at this
  have := c this
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_smul, e _ f trivial, l2, smul_eq_mul, sub_eq_zero] at this
  exact mul_right_cancel₀ n0 this
omit hi hT e in
theorem hc_st {ρ : Rp (GG v n)} {T : InducedTrivialRep v n →ₗ[ℂ] ρ.Y} (g : ρ.Good) (hT : Function.Surjective T) (e : EqOn (XX v n) ρ.π ⊤ T) :
    HasExponentFormula ρ 1 0 := fun κ x z hx q => by
  obtain ⟨s, rf, q⟩ := borel₂ g.1 g.2 ⟨⊤, T, inv_top, by simpa [LinearMap.range_eq_top], e⟩ hx q
  rw [jacquet_exponent_eq g.2 hT e q, al, ← S_perm s κ x, ← modulusExponent_eq_of_refines (κ := κ ∘ s) rf (x := x ∘ s) (fun a b => hx _ _), Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (residueCard_pos₃ v).le _), S_mp]
  congr 1; simp [← Equiv.Perm.inv_def]; ring
end LocalCoefficients.SteinbergJacquetFiltration
end
end
