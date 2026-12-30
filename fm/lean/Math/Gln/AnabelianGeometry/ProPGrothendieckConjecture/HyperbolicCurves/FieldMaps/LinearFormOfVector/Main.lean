import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.LinearFormOfVector.CocycleVanishing

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Topology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h}
theorem wf_del (H : analyticCocycleFamilyData p O x i) {N : Set (MulAut Q)} (tv : ∀ n ∈ N, IsTrivialOnHoms p O n) {ζ : CharacterSpace₂ p O} (so : MatricesSpanTop O x i e N ζ) : ∃ δ ∈ L0 p O x, δ ζ ≠ 0 ∧ ∀ ψ, δ ψ ≠ 0 → MatricesSpanTop O x i e N ψ := by
  have W : ∀ j, (fun ψ : CharacterSpace₂ p O => ψ.1 (x j)) - 1 ∈ L0 p O x := fun j => sub_mem (Algebra.subset_adjoin ⟨i, i, _, H.U.m j, .inr rfl⟩) (one_mem _)
  have k : ∀ b ∈ Submodule.span ℂ_[p] ((my O x i e · ζ.1) '' N), ∃ c : Matrix _ _ (L0 p O x), c.map (·.1 ζ) = b ∧
      ∀ ψ : CharacterSpace₂ p O, c.map (·.1 ψ) ∈ Submodule.span ℂ_[p] ((my O x i e · ψ.1) '' N) := fun b m => by
    induction m using Submodule.span_induction with
    | mem b m =>
      obtain ⟨n, m, rfl⟩ := m
      have t := tv n m
      have R : ∀ k j, (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 k (n.symm (x j))) ∈ L0 p O x := fun k j => Algebra.subset_adjoin ⟨i, k, _, (H.ch n t.1 _).1 (by simpa using H.U.m j), .inl rfl⟩
      let a : Matrix (Fin r) (Fin r) (L0 p O x) := .of fun j k => ⟨_, (L0 p O x).smul_mem (sub_mem (mul_mem (W i) (R (e k) (e j).swap)) (mul_mem (R (e k) i) (W (e j).swap))) (symplecticIndexSign (e j))⟩
      have : ∀ ψ, a.map (·.1 ψ) = my O x i e n ψ.1 := fun ψ => by
        ext j k
        rw [my_apply, character_comp_eq_of_tv H t]
        rfl
      exact ⟨a, this ζ, fun ψ => Submodule.subset_span ⟨n, m, (this ψ).symm⟩⟩
    | zero => exact ⟨0, rfl, fun ζ => zero_mem _⟩
    | add b c _ _ k l =>
      obtain ⟨b, rfl, k⟩ := k
      obtain ⟨c, rfl, l⟩ := l
      exact ⟨b + c, rfl, fun ζ => add_mem (k ζ) (l ζ)⟩
    | smul f b _ k =>
      obtain ⟨b, rfl, k⟩ := k
      exact ⟨f • b, rfl, fun ζ => Submodule.smul_mem _ f (k ζ)⟩
  choose a a1 a2 using fun j : Fin r × Fin r => k (Matrix.single j.1 j.2 1) (so.2 ▸ trivial)
  let M : Matrix (Fin r × Fin r) (Fin r × Fin r) (L0 p O x) := .of fun j k => a j k.1 k.2
  have ev : ∀ ψ, M.det.1 ψ = (M.map (·.1 ψ)).det := fun ψ => ((Pi.evalAlgHom ℂ_[p] _ ψ).comp (L0 p O x).val).map_det M
  refine ⟨_, mul_mem (W i) M.det.2, mul_ne_zero (sub_ne_zero.2 so.1) ?_, fun ψ d => ⟨sub_ne_zero.1 (left_ne_zero_of_mul d), eq_top_iff.2 fun b _ => ?_⟩⟩
  · rw [ev, show M.map (·.1 ζ) = 1 from Matrix.ext fun j k => (congrFun (congrFun (a1 j) k.1) k.2).trans (by simp [Matrix.single_apply, Matrix.one_apply, Prod.ext_iff])]
    simp
  obtain ⟨c, f⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (ev ψ ▸ right_ne_zero_of_mul d : (M.map (·.1 ψ)).det ≠ 0).isUnit) fun j => b j.1 j.2
  convert sum_mem fun j (_ : j ∈ Finset.univ) => Submodule.smul_mem _ (c j) (a2 j ψ)
  ext j k
  rw [Matrix.sum_apply]
  exact (congrFun f (j, k)).symm
end
def wf_L {K ι : Type} [Field K] [Fintype ι] (n : ι → K) : (ι → K) →ₗ[K] K := ⟨⟨(n ⬝ᵥ ·), dotProduct_add n⟩, fun a => dotProduct_smul a n⟩
def wf_M {K ι : Type} [Field K] (a b : ι) (A B : K) : (ι → K) →ₗ[K] K := ⟨⟨fun β => β a * A - β b * B, fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩
theorem wf_ex {K : Type} [Field K] {h : ℕ} (h2 : 2 ≤ h) {n : Ix h → K} (n0 : n ≠ 0) : ∃ a b β, n ⬝ᵥ β = 0 ∧ β a * n ⬝ᵥ standardSymplecticMatrix₃ b - β b * n ⬝ᵥ standardSymplecticMatrix₃ a ≠ 0 := by
  have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 h2
  obtain ⟨b, k⟩ := Function.ne_iff.1 n0
  obtain ⟨a, c, d⟩ : ∃ a : Ix h, a ≠ b ∧ b.swap ≠ a := by
    obtain j | j := b <;> obtain ⟨m, n⟩ := exists_ne j
    exacts [⟨.inl m, by simp [n]⟩, ⟨.inr m, by simp [n]⟩]
  refine ⟨a, b.swap, Pi.single a (n b) - Pi.single b (n a), by simp [mul_comm], ?_⟩
  have : n ⬝ᵥ standardSymplecticMatrix₃ b.swap ≠ 0 := by obtain j | j := b <;> simpa [standardSymplecticMatrix₃] using k
  simpa [c, d, index_swap_ne_self, this] using k
theorem wf_of (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (_vr : ProPGrothendieck.HyperbolicCurves.VanishingOnSubdisc) (py : ProPGrothendieck.HyperbolicCurves.CoefficientsAtOnePolynomial) : ProPGrothendieck.HyperbolicCurves.FinitelyManyWalls := by
  obtain ⟨qe, qw, qv, qc, -⟩ := hY
  intro p _ Y S O h x hs ch r i e N ζ y en so tv hy
  classical
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S qe qw qv qc hs ch (fun i j u => kc_apply_mem_la qe S hs ch qw i j) i
  obtain ⟨s1, -, -, s4⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x hs
  obtain ⟨-, -, e3⟩ := qe p Y S O h x hs ch
  have W := (qw p Y S O h x hs ch).2
  have h2 : 2 ≤ h := let ⟨_, _, c⟩ := hs.2; c.1
  have i0 : O.index ≠ 0 := fun c => by simp [s1, c] at h2
  have ir : O.index < r := by
    have a : Finset.univ ⊆ insert i (insert i.swap (Finset.univ.image e)) := fun j _ => by
      have := (en.2 j).2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      tauto
    have b := (Finset.card_le_card a).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))))
    have c : O.index * 1 ≤ O.index * (Y.g - 1) := Nat.mul_le_mul_left _ (by have := Y.sf.1; omega)
    simp at b
    omega
  obtain ⟨δ, d0, d1, d2⟩ := wf_del H tv so
  have dL : δ ∈ AnalyticFunctionAlgebra₂ p O := Algebra.adjoin_le (by
    rintro _ ⟨a, b, u, m, rfl | rfl⟩
    exacts [H.R a b u m, H.W u]) d0
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans (rw_p1 (p := p)))
  obtain ⟨l₀, b₀, f₀⟩ := exists_free_boundedHom_line hs e3
  obtain ⟨o, o1⟩ := exists_character_eq_exp_mul_boundedHom b₀ (z := 0) (by simpa using p0)
  simp only [zero_mul, exp_zero] at o1
  have t : Tr o := ⟨0, by simpa using o1⟩
  have G := fun l b φ m => ((W l b).2 0 φ ((W l b).1 φ m)).2.2 o t
  obtain ⟨F₀, g₀, -⟩ := (G l₀ b₀ δ dL).1
  obtain ⟨k, k0⟩ : ∃ k, coeff k F₀ ≠ 0 := by
    by_contra! c
    exact d1 (congrFun ((qc p Y S O h x hs ch).2.2 l₀ b₀ f₀ δ dL o t ((PowerSeries.ext c : F₀ = 0) ▸ g₀)) ζ)
  obtain ⟨g, hg⟩ := py p Y S O h x hs ch δ d0 k
  choose n hn using fun k => s4 _ (hy k).1.1
  replace hn : ∀ k l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l (y k) = (zC p ∘ n k) ⬝ᵥ (l ∘ x) := hn
  have n0 : ∀ k, (zC p ∘ n k) ⬝ᵥ (l₀ ∘ x) ≠ 0 := fun k c => let ⟨m, a, b⟩ := (hy k).1.2; b (f₀ _ (hy k).1.1 ((hn k _ b₀.1).trans c) m a)
  choose a b ab using fun k => wf_ex h2 (n := zC p ∘ n k) fun c => n0 k (by rw [c, zero_dotProduct])
  have ex := fun β => (e3 1 β (cocycle_one_zero O)).2 (by simp [sy])
  obtain ⟨k, j, c, f⟩ := wf_poly (fun k => wf_L (zC p ∘ n k)) (fun k => wf_M (a k) (b k) ((zC p ∘ n k) ⬝ᵥ standardSymplecticMatrix₃ (b k)) ((zC p ∘ n k) ⬝ᵥ standardSymplecticMatrix₃ (a k))) g _
    (hg _ o _ b₀ o1 g₀ ▸ k0) n0 ab (fun j β β1 β2 β3 => by
    obtain ⟨l, z, rfl, l1⟩ := ex β
    have hb : IsBoundedHom O l := ⟨z, fun u m => (l1 u m).trans β1⟩
    have yO := (hy j).1.1
    have m := H.R (a j) (b j) _ yO
    obtain ⟨F, g1, -⟩ := (G l hb δ dL).1
    obtain ⟨F', g2, -⟩ := (G l hb _ m).1
    have q : F * F' = 0 := (G l hb _ (mul_mem dL m)).1.unique (((G l hb δ dL).2 F g1).2.2 _ _ g2).2 ⟨⟨0, series_bounded_zero le_rfl⟩, fun w ψ _ s => by
      refine (mul_eq_zero.2 (or_iff_not_imp_left.2 fun d => wf_kill H en hs.1 i0 ir tv (hy j).1 (hy j).2 (d2 ψ d) (fun u v q => ?_) (H.U.k ψ.2.1 _ _))).trans (mp_zero w).symm
      obtain ⟨l', z', n'⟩ := (hy j).1.2
      have := q l l' z z'
      rw [(hn j l z).trans β2, zero_mul] at this
      rw [s u v, o1 u v, (mul_eq_zero.1 this).resolve_right n', mul_zero, exp_zero, one_mul]⟩
    rw [← hg l o F hb o1 g1, (mul_eq_zero.1 q).resolve_right fun q => β3 ?_, map_zero]
    refine wf_der Y.odd (M := ‖(standardSymplecticMatrix₃ (b j) : _ → ℂ_[p])‖ + ‖(standardSymplecticMatrix₃ (a j) : _ → ℂ_[p])‖) fun w w1 => ?_
    obtain ⟨ψ, s⟩ := exists_character_eq_exp_mul_boundedHom hb w1
    have c0 : kc O x (a j) ψ.1 (b j) (y j) = 0 := (g2.2 w ψ w1 fun u v => by rw [o1 u v, one_mul, s u v]).trans (q ▸ mp_zero w)
    have nm : ∀ u ∈ O, ‖ψ.1 u - 1‖ ≤ ‖w‖ := fun u v => by
      have := (norm_mul_le w _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb.2 u v))
      rwa [s u v, ← exp_zero, ((ex_holds₂ p ℂ_[p] Y.odd (by simp)).1 _ 0 (this.trans w1.le) (by simp)).2.1, sub_zero]
    obtain ⟨c, c1, c2, c3⟩ := (e3 ψ.1 (kv (a j) (b j) (ψ.1 ∘ x - 1)) ψ.2.1).2 (by rw [symplecticForm_koszulVector]; ring)
    obtain ⟨l', z', c4, -⟩ := ex (c ∘ x)
    rw [H.U.ex (H.U.k c1 _ _) c1 (fun d => (H.U.v c1 _ _ d).trans (congrFun c2 d).symm) yO] at c0
    convert norm_le_of_almost_additive_of_vanish_on_generators hs (d := fun u => l' u - c u) (z'.2.1.sub c1.2.1) (fun u v u' v' => ?_) (fun d => sub_eq_zero.2 (congrFun c4 d)) _ yO using 2
    · simp [c0, hn j l' z', c4, c2, kv, s _ (H.U.m _)]
    rw [(z'.2.2.2 u v u' v').2, (c1.2.2.2 u v u' v').2, show ∀ a b c d e : ℂ_[p], c + (1 : Y.Q → ℂ_[p]) u * d - (a + e * b) - (c - a) - (d - b) = -(b * (e - 1)) from
      fun _ _ _ _ _ => by simp only [Pi.one_apply]; ring, norm_neg, norm_mul, norm_pow, sq, ← mul_assoc]
    refine mul_le_mul ((c3 u' v').trans ((norm_sub_le _ _).trans ?_)) (nm u v) (norm_nonneg _) (by positivity)
    rw [norm_smul, norm_smul, mul_comm _ ‖w‖, mul_add]
    gcongr <;> exact nm _ (H.U.m _))
  refine ⟨k, j, c, fun l m s u => mul_left_cancel₀ (n0 k) ?_⟩
  have f1 := f (l ∘ x)
  have f2 := f (m ∘ x)
  simp only [← hn _ l s, ← hn _ m u, wf_L, LinearMap.coe_mk, AddHom.coe_mk] at f1 f2
  linear_combination l (y k) * f2 - m (y k) * f1
end ProPGrothendieck.HyperbolicCurves
