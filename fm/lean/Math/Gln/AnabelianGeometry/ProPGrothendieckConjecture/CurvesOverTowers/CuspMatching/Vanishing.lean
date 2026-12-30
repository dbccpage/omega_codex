import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PointValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves
open scoped Matrix Topology Kronecker
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h}
theorem exists_functional_ne_zero_forcing (H : analyticCocycleFamilyData p O x i) {N : Set (MulAut Q)} {ψ : CharacterSpace₂ p O} (b : HasBigImageAt O x i e N ψ) : ∃ δ ∈ L0 p O x, δ ψ ≠ 0 ∧ ∀ ζ, δ ζ ≠ 0 → HasBigImageAt O x i e N ζ := by
  have W : ∀ j, (fun ψ : CharacterSpace₂ p O => ψ.1 (x j)) - 1 ∈ L0 p O x := fun j => sub_mem (Algebra.subset_adjoin ⟨i, i, _, H.U.m j, .inr rfl⟩) (one_mem _)
  obtain ⟨δ, d0, d1, d2⟩ := finrank_span_le_off_minor_zeros (L0 p O x) {n ∈ N | HyperbolicCurves.IsTrivialOnHoms p O n} (fun n (ζ : CharacterSpace₂ p O) => my O x i e n ζ.1 ⊗ₖ (my O x i e n ζ.1).adjugateᵀ) (fun n m l => by
    have t := m.2
    have R : ∀ k j, (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 k (n.symm (x j))) ∈ L0 p O x := fun k j => Algebra.subset_adjoin ⟨i, k, _, (H.ch n t.1 _).1 (by simpa using H.U.m j), .inl rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin r) (Fin r) (L0 p O x), ∀ ψ, a.map (·.1 ψ) = my O x i e n ψ.1 :=
      ⟨.of fun j k => ⟨_, (L0 p O x).smul_mem (sub_mem (mul_mem (W i) (R (e k) (e j).swap)) (mul_mem (R (e k) i) (W (e j).swap))) (symplecticIndexSign (e j))⟩, fun ψ => by
        ext j k
        rw [my_apply, character_comp_eq_of_tv H t]
        rfl⟩
    convert sum_mem fun j (_ : j ∈ Finset.univ) => sum_mem fun k (_ : k ∈ Finset.univ) => (L0 p O x).smul_mem ((a ⊗ₖ a.adjugateᵀ) j k).2 (l (Matrix.single j k 1)) using 1
    funext ζ
    have c : (a.map (·.1 ζ)).adjugate = a.adjugate.map (·.1 ζ) := (((Pi.evalAlgHom ℂ_[p] _ ζ).comp (L0 p O x).val).map_adjugate a).symm
    rw [← ha, c, Matrix.matrix_eq_sum_single (a.map _ ⊗ₖ _)]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rfl) ψ
  refine ⟨_, mul_mem (W i) d0, mul_ne_zero (sub_ne_zero.2 b.1) d1, fun ζ d => ⟨sub_ne_zero.1 (left_ne_zero_of_mul d), ?_⟩⟩
  have := b.2
  rw [HasMaximalConjugationSpan, Set.image_image] at this ⊢
  exact this.trans (d2 ζ (right_ne_zero_of_mul d))
theorem cocycle_eq_zero_of_keepsPowerLines [IsTopologicalGroup Q] [CompactSpace Q] {X : ClosedCurveField p} {A : HyperbolicCurves.Cu X Q} {B} (ch : ∀ N : OpenSubgroup Q, ∃ O : OpenSubgroup Q, O ≤ N ∧ SubgroupLayerCondition O.toSubgroup) (o : IsOpen (O : Set Q)) {ζ : CharacterSpace₂ p O} (tr : HyperbolicCurves.Tr ζ)
    (ir : ∀ S : Set X.Ω, S.Finite → KeepsNoFunctionalLine O (InducedAutomorphisms A B S) ζ.1) {y : Q} (m : y ∈ O) (pk : KeepsPowerLines A B y) (y1 : ζ.1 y = 1) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : c y = 0 := by
  have z0 := ζ.2.1
  let K : Subgroup Q := ⟨⟨⟨{u ∈ O | ζ.1 u = 1}, fun a b => ⟨mul_mem a.1 b.1, by rw [(z0.2.2.2 _ a.1 _ b.1).1, a.2, b.2, mul_one]⟩⟩, one_mem _, z0.2.2.1⟩,
    fun {a} b => ⟨inv_mem b.1, by simpa [b.2, z0.2.2.1] using (z0.2.2.2 _ b.1 _ (inv_mem b.1)).1.symm⟩⟩
  obtain ⟨k, t⟩ := tr
  have f : {w : ℂ_[p] | w ^ p ^ k = 1 ∧ w ≠ 1}.Finite := (Polynomial.nthRoots (p ^ k) (1 : ℂ_[p])).finite_toSet.subset fun w a => (Polynomial.mem_nthRoots (NeZero.pos _)).2 a.1
  have oK : IsOpen (K : Set Q) := by
    convert z0.1.isOpen_inter_preimage o f.isClosed.isOpen_compl using 1
    exact Set.ext fun u => and_congr_right fun a => by simp [t u a]
  obtain ⟨U, le, cU⟩ := ch ⟨K, oK⟩
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  obtain ⟨j, j0, -, hj⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite y
  obtain ⟨S, fS, a⟩ := pk U j cU hj
  have R : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K 1 c := fun c z => d1_mono (N := K) (fun _ b => b.1) z fun u b => b.2.symm
  by_contra n
  replace n : c (y ^ j) ≠ 0 := additive_cocycle_pow (R c z) ⟨m, y1⟩ j ▸ mul_ne_zero (Nat.cast_ne_zero.2 j0.ne') n
  exact n (ir S fS (LinearMap.proj (y ^ j)) (fun d ⟨b, e⟩ => (e _ (le hj).1).trans (by rw [(le hj).2, sub_self, mul_zero])) (fun κ g _ => ⟨c (κ (y ^ j)) / c (y ^ j), fun d w => by
    rw [div_mul_eq_mul_div, eq_div_iff n, mul_comm (c _)]
    exact a κ g d c (d1_mono le (R d w) fun _ _ => rfl) (d1_mono le (R c z) fun _ _ => rfl)⟩) c z)
end
theorem finitelyManyWalls_holds : FinitelyManyWalls₂ := by
  obtain ⟨qe, qw, qv, qc, -⟩ := j_Y
  have py := coefficientsAtOnePolynomial_of_kernelValuesFinrank j_Y
  intro p _ Y S O h x hs ch X A tg nc B S₀ r i e ζ y en so ir hy
  classical
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S qe qw qv qc hs ch (fun i j u => kc_apply_mem_la qe S hs ch qw i j) i
  obtain ⟨-, -, -, s4⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x hs
  obtain ⟨-, -, e3⟩ := qe p Y S O h x hs ch
  have W := (qw p Y S O h x hs ch).2
  have h2 : 2 ≤ h := let ⟨_, _, c⟩ := hs.2; c.1
  obtain ⟨δ, d0, d1, d2⟩ := exists_functional_ne_zero_forcing H so
  have dL : δ ∈ AnalyticFunctionAlgebra₂ p O := Algebra.adjoin_le (by
    rintro _ ⟨a, b, u, m, rfl | rfl⟩
    exacts [H.R a b u m, H.W u]) d0
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans (rw_p1 (p := p)))
  obtain ⟨l₀, b₀, f₀⟩ := exists_free_boundedHom_line hs e3
  obtain ⟨o, o1⟩ := exists_character_eq_exp_mul_boundedHom b₀ (z := 0) (by simpa using p0)
  simp only [zero_mul, exp_zero] at o1
  have t : HyperbolicCurves.Tr o := ⟨0, by simpa using o1⟩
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
    have q : F * F' = 0 := (G l hb _ (mul_mem dL m)).1.unique (((G l hb δ dL).2 F g1).2.2 _ _ g2).2 ⟨⟨0, series_bounded_zero le_rfl⟩, fun w ψ w1 s => by
      refine (vanishingOnSubdisc_holds p Y S O h x hs ch {l} l 0 _ hb zero_lt_one ((W l hb).1 _ (mul_mem dL m)) (fun u v => v.2 l rfl z) (fun ξ tr v => mul_eq_zero.2 (or_iff_not_imp_left.2 fun d =>
        cocycle_eq_zero_of_keepsPowerLines (fun N => ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 N).2.1) hs.1 tr (fun T => ir ξ T tr (d2 ξ d)) yO (hy j).2 (v _ ⟨yO, by rintro _ rfl -; exact (hn j _ z).trans β2⟩) (H.U.k ξ.2.1 _ _)))
        0 w ψ (isExponentialOnLine_zero_and_norm_sub_one_le Y.odd hb w1 fun u v => by rw [s u v, o1 u v, one_mul]).1 fun u v => by rw [s u v.1, o1 u v.1, v.2 l rfl z, mul_zero, exp_zero, one_mul]).trans (mp_zero w).symm⟩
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
end ProPGrothendieck.CurvesOverTowers
