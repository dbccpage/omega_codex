import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.IntegralForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.TraceMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

section
variable {C X G : Type} [NormedField C] [Group G] [MulAction G X] {O : Set X} {t : X → C} {Y W : Set C} {A : Set (X → C)} {σ : C → X}

theorem limits_lift_to_conjugate_limits (hY : IsClosedDiscsLessOpenDiscs Y) (hW : W ⊆ Y) (hσ : ∀ τ ∈ t '' O, σ τ ∈ O ∧ t (σ τ) = τ) (hO : ∀ x ∈ O, ∀ s : G, s • x ∈ O ∧ t (s • x) = t x)
    (hA : ∀ f ∈ A, ∀ s : G, (fun x => f (s • x)) ∈ A) (hL : Lim (O ∩ t ⁻¹' Y) {t} fun _ _ ξ ξ' => ∃ s : G, ∀ f ∈ A, ξ' f = ξ fun x => f (s • x))
    {R} (hR : Lim (O ∩ t ⁻¹' W) A R) : Lim (W ∩ t '' O) {id} fun E _ ξ ξ' => ∃ g : G, ∀ s : G,
      R E (fun f => ξ fun τ => f (s • g • σ τ)) fun f => ξ' fun τ => f (s • σ τ) := by
  intro E _ _ _ _ _ ξ ξ' p p' hi
  have m : ∀ (s : G), ∀ τ ∈ W ∩ t '' O, s • σ τ ∈ O ∩ t ⁻¹' W := fun s τ h => by
    obtain ⟨a, b⟩ := hσ τ h.2
    exact ⟨(hO _ a s).1, by rw [Set.mem_preimage, (hO _ a s).2, b]; exact h.1⟩
  have m1 : ∀ τ ∈ W ∩ t '' O, σ τ ∈ O ∩ t ⁻¹' Y := fun τ h => by
    have := m 1 τ h
    rw [one_smul] at this
    exact ⟨this.1, hW this.2⟩
  have bi : IsNormBoundedOn (id : C → C) (W ∩ t '' O) := (exists_norm_le_of_isClosedDiscsLessOpenDiscs hY).imp fun M hM τ h => hM τ (hW h.1)
  obtain ⟨g, hg⟩ := hL E _ _ (limit_point_map_of_mapsTo p σ m1) (limit_point_map_of_mapsTo p' σ m1) (by
    rintro f rfl
    have e : ∀ τ ∈ W ∩ f '' O, f (σ τ) = id τ := fun τ h => (hσ τ h.2).2
    exact (pt_congr_of_eqOn p bi e).trans ((hi id rfl).trans (pt_congr_of_eqOn p' bi e).symm))
  refine ⟨g, fun s => hR E _ _ (limit_point_map_of_mapsTo p _ fun τ h => ?_) (limit_point_map_of_mapsTo p' _ (m s)) fun f hf => (hg _ (hA f hf s)).symm⟩
  rw [smul_smul]; exact m _ τ h

theorem invariant_smul_smul_eq_perm_smul {M Q : Type} {H : Subgroup G} {s : Q → G} {g : G} {π : Equiv.Perm Q} (hπ : ∀ q, ∃ h ∈ H, s q * g = h * s (π q)) {Z : Set X}
    (hZ : ∀ x ∈ Z, ∀ s : G, s • x ∈ Z) {F : X → M} (hF : ∀ x ∈ Z, ∀ h ∈ H, F (h • x) = F x) {x : X} (hx : x ∈ Z) (q : Q) : F (s q • g • x) = F (s (π q) • x) := by
  obtain ⟨h, hh, e⟩ := hπ q
  rw [smul_smul, e, mul_smul, hF _ (hZ x hx _) h hh]
end

theorem sumsOverFibre_of_locality : BoundedFunctionLocality → BoundedTupleLocality → SumsOverFibre := by
  intro hLOC hNB p _ C _ _ _ _ _ hp X G n _ _ _ H _ O t β w Y A J J' hS hY exists_place_above₆ hw hA hfg hL hP hJ'
  obtain ⟨m, N, hN, hN1⟩ := kernelMatrixLineData_norm hP
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hd : Fintype.card (G ⧸ H) = H.index := by rw [Subgroup.index, Nat.card_eq_fintype_card]
  obtain ⟨s, hs, hπ⟩ := exists_right_coset_representatives H
  choose π hπ using hπ
  obtain ⟨M, α, hα, hα1⟩ := exists_integral_forms_unit_at_primitive_vectors (C := C) (Fin m × n) (G ⧸ H) many_classes
  obtain ⟨_, x0, -⟩ := hS.nonempty
  have : ∀ τ, ∃ x, τ ∈ t '' O → x ∈ O ∧ t x = τ := fun τ => by
    by_cases h : τ ∈ t '' O
    · obtain ⟨x, hx⟩ := h; exact ⟨x, fun _ => hx⟩
    · exact ⟨x0, fun h' => absurd h' h⟩
  choose σ hσ using this
  have hO : ∀ x ∈ O, ∀ s : G, s • x ∈ O ∧ t (s • x) = t x := fun x hx s => (exists_place_above₆ x hx _).2 ⟨s, rfl⟩
  have hZ : ∀ W : Set C, ∀ x ∈ O ∩ t ⁻¹' W, ∀ s : G, s • x ∈ O ∩ t ⁻¹' W := fun W x hx s =>
    ⟨(hO x hx.1 s).1, by rw [Set.mem_preimage, (hO x hx.1 s).2]; exact hx.2⟩
  have hZσ : ∀ W : Set C, ∀ τ ∈ W ∩ t '' O, σ τ ∈ O ∩ t ⁻¹' W := fun W τ h => ⟨(hσ τ h.2).1, by rw [Set.mem_preimage, (hσ τ h.2).2]; exact h.1⟩
  have hB : ∀ (W : Set C) (F : X → C) (g g' : G), IsNormBoundedOn F (O ∩ t ⁻¹' W) → IsNormBoundedOn (fun τ => F (g • σ τ)) (W ∩ t '' O) ∧ IsNormBoundedOn (fun τ => F (g • g' • σ τ)) (W ∩ t '' O) :=
    fun W F g g' ⟨K, hK⟩ => ⟨⟨K, fun τ h => hK _ (hZ W _ (hZσ W τ h) g)⟩, ⟨K, fun τ h => hK _ (hZ W _ (hZ W _ (hZσ W τ h) g') g)⟩⟩
  have hfibre : ∀ x ∈ O, ∃ q, ∃ h ∈ H, x = h • s q • σ (t x) := fun x hx => by
    obtain ⟨a, b⟩ := hσ (t x) ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := (exists_place_above₆ _ a x).1 ⟨hx, b.symm⟩
    obtain ⟨q, h, hh, e⟩ := hs g
    exact ⟨q, h, hh, by rw [smul_smul, ← e, ← hg]⟩
  have hA2 := fun f hf => (hA f hf).2
  have hl := fun a => norm_trcL_invariant_and_lim_eq (α := α a) hN (hZ Y) hN1
  have hle : ∀ a, ∀ x ∈ O ∩ t ⁻¹' Y, ‖traceMatrixLinearForm (α a) (N x)‖ ≤ 1 := fun a x hx =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q _ => by
      rw [norm_mul]; exact mul_le_one₀ (hα a q) (norm_nonneg _) ((hN1 x hx).1 q)
  obtain ⟨𝒴, h𝒴, hcov⟩ := hNB p C hp (t '' O) Y M (fun a τ => ∏ q, traceMatrixLinearForm (α a) (N (s q • σ τ))) hS hY
    (fun a => boundedOn_prod _ _ fun q => (hB Y _ _ 1 (bo_trcL_of_kernelMatrixLineData hN)).1)
    (fun τ h => by
      obtain ⟨a, ha⟩ := hα1 (fun q i => N (s q • σ τ) i.1 i.2) (fun q => (hN1 _ (hZ Y _ (hZσ Y τ h) _)).1) fun q => (hN1 _ (hZ Y _ (hZσ Y τ h) _)).2
      exact ⟨a, by rw [norm_prod]; exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun q _ => ha q⟩)
    (fun E _ _ _ _ _ ξ ξ' e e' hi a => by
      obtain ⟨g, hg⟩ := limits_lift_to_conjugate_limits hY subset_rfl hσ hO hA2 hL (hl a).2 E ξ ξ' e e' hi
      have b := fun q => hB Y _ (s q) g (bo_trcL_of_kernelMatrixLineData (α := α a) hN)
      rw [pt_map_finset_prod e _ _ fun q => (b q).1, pt_map_finset_prod e' _ _ fun q => (b q).1, norm_prod, norm_prod, ← Equiv.prod_comp (π g)]
      refine Finset.prod_congr rfl fun q _ => ?_
      have u := fun τ h => invariant_smul_smul_eq_perm_smul (F := fun x => ‖traceMatrixLinearForm (α a) (N x)‖) (hπ g) (hZ Y) (hl a).1 (hZσ Y τ h) q
      exact (le_antisymm (norm_point_le_of_forall_le e (b q).2 fun τ h => (u τ h).ge) (norm_point_le_of_forall_le e (b _).1 fun τ h => (u τ h).le)).trans (hg (s q)))
  refine ⟨𝒴, fun W hW => ⟨(h𝒴 W hW).1, ?_⟩, hcov⟩
  obtain ⟨hC, hWY, a, ha⟩ := h𝒴 W hW
  have hsub : O ∩ t ⁻¹' W ⊆ O ∩ t ⁻¹' Y := fun x hx => ⟨hx.1, hWY hx.2⟩
  obtain ⟨L, hL1, hL2⟩ := kernelMatrixLineData_one (α := α a) hN hsub (hZ W) fun x hx => by
    obtain ⟨q, h, hh, e⟩ := hfibre x hx.1
    have m0 := fun q => hsub (hZ W _ (hZσ W (t x) ⟨hx.2, x, hx.1, rfl⟩) (s q))
    rw [e, (hl a).1 _ (m0 q) h hh]
    refine (ha (t x) ⟨hx.2, x, hx.1, rfl⟩).trans ?_
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun q' _ => hle a _ (m0 q'))
  have hAn : ∀ F, boundedInvariantWithLimit H (O ∩ t ⁻¹' W) A F → IsBoundedApproximableOn (fun τ => ∑ q, F (s q • σ τ)) (W ∩ t '' O) := fun F hF =>
    hLOC p C hp _ W _ hS hC (boundedOn_sum _ _ fun q => (hB W _ _ 1 hF.1).1) fun E _ _ _ _ _ ξ ξ' e e' hi => by
      obtain ⟨g, hg⟩ := limits_lift_to_conjugate_limits hY hWY hσ hO hA2 hL hF.2.2 E ξ ξ' e e' hi
      have b := fun q => hB W _ (s q) g hF.1
      rw [limit_point_apply_sum e _ _ fun q => (b q).1, limit_point_apply_sum e' _ _ fun q => (b q).1, ← Equiv.sum_comp (π g)]
      exact Finset.sum_congr rfl fun q _ => (pt_congr_of_eqOn e (b _).2 fun τ h => (invariant_smul_smul_eq_perm_smul (hπ g) (hZ W) hF.2.1 (hZσ W τ h) q).symm).trans (hg (s q))
  obtain ⟨f, hf, g, hg, hfg⟩ := hfg
  have hβ : ∀ x ∈ O, ∀ h ∈ H, β (h • x) = β x := fun x hx h hh => (hw x hx h).2.2.2 ⟨h, hh, rfl⟩
  have Tf : boundedInvariantWithLimit H (O ∩ t ⁻¹' W) A f := ⟨boundedOn_mono (hA f hf).1 hsub, fun x hx h _ => by
    rw [(hfg _ (hO x hx.1 h).1).1, (hfg x hx.1).1, (hw x hx.1 h).2.1], fun _ _ _ _ _ _ _ _ _ _ h => h f hf⟩
  have Tg : boundedInvariantWithLimit H (O ∩ t ⁻¹' W) A g := ⟨boundedOn_mono (hA g hg).1 hsub, fun x hx h hh => by
    rw [(hfg _ (hO x hx.1 h).1).2, (hfg x hx.1).2, (hw x hx.1 h).2.1, hβ x hx.1 h hh], fun _ _ _ _ _ _ _ _ _ _ h => h g hg⟩
  let B : C → Matrix (Fin H.index × Fin m) (n × Fin H.index) C := fun τ kr ij =>
    ∑ q, g (s q • σ τ) ^ (kr.1 + ij.2 : ℕ) * f (s q • σ τ) ^ (H.index - ij.2) * L (s q • σ τ) kr.2 ij.1
  refine ⟨_, fun τ a => B τ (finProdFinEquiv.symm a), fun a ij => hAn _ (boundedInvariantWithLimit_mul (boundedInvariantWithLimit_mul (boundedInvariantWithLimit_pow Tg _) (boundedInvariantWithLimit_pow Tf _)) (hL1 _ _)), fun τ hτ v => ?_⟩
  let y : X → Fin m → C := fun x => (L x).mulVec fun i => ∑ j : Fin H.index, β x ^ (j : ℕ) * v (i, j)
  have m0 := hZσ W τ hτ
  have hy : ∀ x ∈ O ∩ t ⁻¹' W, ∀ h ∈ H, y (h • x) = y x := fun x hx h hh => by
    have : L (h • x) = L x := by ext i j; exact (hL1 i j).2.1 x hx h hh
    simp only [y, this, hβ x hx.1 h hh]
  have hrow : ∀ kr, (B τ).mulVec v kr = w (σ τ) ^ (kr.1 + H.index : ℕ) * ∑ q, β (s q • σ τ) ^ (kr.1 : ℕ) * y (s q • σ τ) kr.2 := fun kr => by
    simp only [B, y, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨e1, e2⟩ := hfg _ (hO _ m0.1 (s q)).1
    have e3 : (kr.1 : ℕ) + H.index = kr.1 + j + (H.index - j) := by have := j.2; omega
    rw [e1, e2, (hw _ m0.1 (s q)).2.1, e3]
    ring
  have e1 : v ∈ J' τ ↔ ∀ q, y (s q • σ τ) = 0 := by
    rw [hJ']
    refine ⟨fun h q => (hL2 _ (hZ W _ m0 _) _).1 (h _ (hO _ m0.1 _).1 ((hO _ m0.1 _).2.trans (hσ τ hτ.2).2)), fun h x hx e => ?_⟩
    subst e
    obtain ⟨q, k, hk, e⟩ := hfibre x hx
    refine (hL2 x ⟨hx, hτ.1⟩ _).2 ?_
    change y x = 0
    rw [e, hy _ (hZ W _ m0 _) k hk, h]
  have e2 : Matrix.mulVec (fun a => B τ (finProdFinEquiv.symm a)) v = 0 ↔ ∀ kr, (B τ).mulVec v kr = 0 := by
    rw [funext_iff, finProdFinEquiv.symm.surjective.forall]; rfl
  refine e1.trans (Iff.trans ?_ e2.symm)
  simp only [hrow]
  refine ⟨fun h kr => by simp [h], fun h q => funext fun r => ?_⟩
  refine eq_zero_of_weighted_power_sums_eq_zero (fun q => β (s q • σ τ)) (fun q => y (s q • σ τ) r) (fun q q' e => ?_) (fun k hk => ?_) q
  · have u : s q • σ τ = (s q * (s q')⁻¹) • s q' • σ τ := by rw [smul_smul, inv_mul_cancel_right]
    obtain ⟨k, hk, e'⟩ := (hw _ (hO _ m0.1 (s q')).1 (s q * (s q')⁻¹)).2.2.1 (by rw [← u]; exact e)
    simp only [u, e', hy _ (hZ W _ m0 _) k hk]
  · exact (mul_eq_zero.1 (h (⟨k, hd ▸ hk⟩, r))).resolve_left (pow_ne_zero _ (hw _ m0.1 1).1)
end ProPGrothendieck.SurfaceActionLimitTower.A
