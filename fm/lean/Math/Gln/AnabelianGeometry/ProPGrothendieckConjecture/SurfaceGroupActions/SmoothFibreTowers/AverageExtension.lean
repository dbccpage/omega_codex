import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FiniteOrderCharacterKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.Approximation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
theorem phi_sec {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (S : Submodule K V) (f : V →ₗ[K] W) :
    ∃ g : W →ₗ[K] V, (∀ y, g y ∈ S) ∧ ∀ v ∈ S, f (g (f v)) = f v := by
  obtain ⟨s, hs⟩ := (f.domRestrict S).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨S.subtype.comp g, fun y => (g y).2, fun v hv => ?_⟩
  have a := LinearMap.congr_fun hg ⟨f v, ⟨v, hv⟩, rfl⟩
  have b := congrArg Subtype.val (LinearMap.congr_fun hs ⟨f v, ⟨v, hv⟩, rfl⟩)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at a ⊢
  rw [a]
  exact b
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem comp_conj_mem_weight_zero (wk : SurfaceActionWeightCriterion.WeightSpaceProperties) {Z : Ac Y} {A : Subgroup Z.E} (lo : Z.Lo A) (N : OpenSubgroup Y.Q) (q : Y.Q) (h1 : ∀ n ∈ N.toSubgroup, q * n * q⁻¹ ∈ N.toSubgroup)
    (h2 : ∀ n ∈ N.toSubgroup, q⁻¹ * n * q⁻¹⁻¹ ∈ N.toSubgroup) {l : Y.Q → ℂ_[p]} (hl : l ∈ Z.WeightHomSpan₂ A N 0) : (fun u => l (q * u * q⁻¹)) ∈ Z.WeightHomSpan₂ A N 0 := by
  have k := ((wk p Y Z A lo).2 N).2.2.2 (Z.j q⁻¹) 0 l hl
  have jq : Z.j q⁻¹ ∈ A := lo.2.1 ⟨_, rfl⟩
  have e : ∀ a u, Z.κ (Z.j a) u = a * u * a⁻¹ := fun a u => Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)
  have e1 : A.map (MulAut.conj (Z.j q⁻¹)).toMonoidHom = A := by
    ext a
    refine ⟨?_, fun ha => ⟨(Z.j q⁻¹)⁻¹ * a * Z.j q⁻¹, mul_mem (mul_mem (inv_mem jq) ha) jq, by simp [mul_assoc]⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact mul_mem (mul_mem jq hb) (inv_mem jq)
  have e2 : N.toSubgroup.map (Z.κ (Z.j q⁻¹)).toMonoidHom = N.toSubgroup := by
    ext a
    refine ⟨?_, fun ha => ⟨_, h1 a ha, (e _ _).trans (by group)⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact (e _ _).symm ▸ h2 b hb
  rw [e1, e2] at k
  convert k using 2 with u
  rw [← map_inv, inv_inv, e, (Z.inn 1 _).2]
  exact (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _).symm
theorem cocycle_of_mem_weight_space {Z : Ac Y} {A : Subgroup Z.E} (N : Subgroup Y.Q) (k : ℕ) {l : Y.Q → ℂ_[p]} (hl : l ∈ Z.WeightHomSpan₂ A N k) : NodalCurveWithGroup.IsCharacterCocyclePair N 1 l :=
  (Submodule.span_le (p := characterCocycles N 1 (cocycle_trivial_character N))).2 (fun _ h => h.1) hl
theorem phi_up (wk : SurfaceActionWeightCriterion.WeightSpaceProperties) {Z : Ac Y} {A : Subgroup Z.E} (lo : Z.Lo A) (N N' : OpenSubgroup Y.Q) (wo : Z.HasWeightsZeroOneOn A N) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l)
    (hl : l ∈ Z.WeightHomSpan₂ A N' 0) : l ∈ Z.WeightHomSpan₂ A N 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (wo l z)
  have w := (wk p Y Z A lo).2
  refine add_mem ha ((w N).2.1 0 b fun u hu => ?_)
  have k := (w (N ⊓ N')).1 b ⟨by simpa using sub_mem ((w N').2.2.1 (N ⊓ N') inf_le_right 0 hl) ((w N).2.2.1 (N ⊓ N') inf_le_left 0 ha), (w N).2.2.1 _ inf_le_left 1 hb⟩
  obtain ⟨e, he⟩ := Y.pro (N ⊓ N')
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (he.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) u
  have := k hn
  rw [cocycle_one_apply_pow (cocycle_of_mem_weight_space _ _ hb) hu] at this
  simpa [n0.ne'] using this
theorem phi_ext {O : Subgroup Y.Q} {ψ : Y.Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hO : IsOpen (O : Set Y.Q)) (n : ℕ) (hn : n ≠ 0) (hp : ∀ u ∈ O, ψ u ^ n = 1) :
    ∃ (N : OpenSubgroup Y.Q) (E : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p])), (∀ u ∈ N.toSubgroup, u ∈ O ∧ ψ u = 1) ∧ (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (E l)) ∧
      (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → Set.EqOn (c - E c) 0 N) ∧ (SurfaceActionWeightCriterion.WeightSpaceProperties → ∀ (Z : Ac Y) A, Z.Lo A → ∀ l ∈ Z.WeightHomSpan₂ A N 0, E l ∈ Z.WeightHomSpan₂ A N 0) := by
  obtain ⟨⟨N, hN⟩, o, ho, hg⟩ := exists_ker_and_generator_of_finite_order_character h hO n hn hp
  have cj : ∀ u ∈ O, ∀ n ∈ N.toSubgroup, u * n * u⁻¹ ∈ N.toSubgroup := fun u hu n hn =>
    (hN _).2 ⟨O.mul_mem (O.mul_mem hu ((hN _).1 hn).1) (O.inv_mem hu), (cocycle_apply_conj_of_character_eq_one h hu ((hN _).1 hn).1 ((hN _).1 hn).2).1⟩
  have o0 : ψ o ≠ 0 := left_ne_zero_of_mul_eq_one (cocycle_apply_inv h ho).1
  let T : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) := ∑ i ∈ Finset.range n, ((n : ℂ_[p]) * ψ o ^ i)⁻¹ • LinearMap.funLeft _ _ fun u => o ^ i * u * (o ^ i)⁻¹
  have tm : ∀ S : Submodule ℂ_[p] (Y.Q → ℂ_[p]), (∀ l ∈ S, ∀ q ∈ O, (fun u => l (q * u * q⁻¹)) ∈ S) → ∀ l ∈ S, T l ∈ S := fun S hS l hl => by
    rw [LinearMap.sum_apply]
    exact sum_mem fun i _ => S.smul_mem _ (hS l hl _ (pow_mem ho i))
  have ta : ∀ l u, T l u = ∑ i ∈ Finset.range n, ((n : ℂ_[p]) * ψ o ^ i)⁻¹ * l (o ^ i * u * (o ^ i)⁻¹) := fun l u => by
    rw [LinearMap.sum_apply, Finset.sum_apply]; rfl
  obtain ⟨g, g1, g2⟩ := phi_sec (characterCocycles O ψ h) (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : N → Y.Q))
  have key : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → ∀ u ∈ N.toSubgroup, g (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : N → Y.Q) (T l)) u = T l u := fun l hl u hu => by
    have z : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 (T l) := tm (characterCocycles _ 1 (cocycle_trivial_character _)) (fun l hl q hq => ⟨hl.1, hl.2.1.comp (f := fun u => q * u * q⁻¹) (by fun_prop) (cj q hq), rfl, fun a ha b hb => ⟨by simp, by
      have := (hl.2.2.2 _ (cj q hq a ha) _ (cj q hq b hb)).2
      rw [show q * a * q⁻¹ * (q * b * q⁻¹) = q * (a * b) * q⁻¹ by group] at this
      exact this⟩⟩) l hl
    obtain ⟨c, c1, c2⟩ : ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ Set.EqOn c (T l) N.toSubgroup := by
      by_cases h1 : ψ o = 1
      · have a : ∀ u ∈ O, u ∈ N.toSubgroup := fun u hu => (hN u).2 ⟨hu, by obtain ⟨i, hi⟩ := hg u hu; rw [hi, h1, one_pow]⟩
        exact ⟨T l, ⟨h.1, z.2.1.mono a, h.2.2.1, fun u hu v hv => ⟨(h.2.2.2 u hu v hv).1, by
          rw [((hN u).1 (a u hu)).2]; exact (z.2.2.2 u (a u hu) v (a v hv)).2⟩⟩, fun _ _ => rfl⟩
      · obtain ⟨c, c1, c2, -⟩ := exists_cocycle_extending_eigen_hom h hN ho h1 hg z fun v hv => by
          have a := Finset.sum_range_succ (fun i => ((n : ℂ_[p]) * ψ o ^ i)⁻¹ * l (o ^ i * v * (o ^ i)⁻¹)) n
          have m : o ^ n ∈ N.toSubgroup := (hN _).2 ⟨pow_mem ho n, by rw [cocycle_character_map_pow h ho, hp o ho]⟩
          rw [Finset.sum_range_succ', (cocycle_apply_conj_of_character_eq_one hl m hv rfl).2, hp o ho] at a
          simp only [pow_zero, one_mul, inv_one, mul_one, Pi.one_apply, add_left_inj] at a
          rw [ta, ta, ← a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show o ^ (i + 1) * v * (o ^ (i + 1))⁻¹ = o ^ i * (o * v * o⁻¹) * (o ^ i)⁻¹ by rw [pow_succ]; group]
          field_simp
          ring
        exact ⟨c, c1, c2⟩
    have e : LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : N → Y.Q) (T l) = LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : N → Y.Q) c := funext fun u => (c2 u.2).symm
    rw [e, ← c2 hu]
    exact congrFun (g2 c c1) ⟨u, hu⟩
  refine ⟨N, g ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : N → Y.Q) ∘ₗ T, fun u => (hN u).1, fun l => g1 _, fun c hc u hu => ?_, fun wk Z A lo l hl => ?_⟩
  · refine sub_eq_zero.2 (Eq.trans ?_ (key c (cocycle_restrict_ker_character hc fun u => (hN u).1) u hu).symm)
    have n0 : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [ta, Finset.sum_congr rfl (g := fun _ => (n : ℂ_[p])⁻¹ * c u) fun i _ => by
      rw [(cocycle_apply_conj_of_character_eq_one hc (pow_mem ho i) ((hN u).1 hu).1 ((hN u).1 hu).2).2, cocycle_character_map_pow h ho]; field_simp]
    simp [n0]
  · have a := tm _ (fun l hl q hq => comp_conj_mem_weight_zero wk lo N q (cj q hq) (cj _ (inv_mem hq)) hl) l hl
    simpa using add_mem (((wk p Y Z A lo).2 N).2.1 0 (_ - T l) fun u hu => sub_eq_zero.2 (key l (cocycle_of_mem_weight_space _ _ hl) u hu)) a
end
theorem j_phi : SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceActionWeightCriterion.WeightSpaceProperties → SurfaceActionWeightCriterion.DecompositionLocalConj → SurfaceActionWeightCriterion.HomActionMatrixExists → SurfaceActionWeightCriterion.SenOperatorWeightCriterion → FIL → ChartMatrixFunction := by
  intro sy' wk lo ro se fil p _ Y Z W _ G _ _ h r x t c ly _ we ht hc m ζ hζ
  have hx : Y.IsSurfaceSystemOf r.ker x := ⟨ly.2.1, ly.2.2.1⟩
  obtain ⟨-, s1, s2, -⟩ := (sy' p Y r.ker).2 h x hx
  have zp : ∀ i, (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] ∘ ζ) i ^ p ^ m = 1 := fun i => by rw [Function.comp, ← map_pow, hζ i, map_one]
  obtain ⟨ψ, c0, z0, ψx, -⟩ := (s1 _ m zp 0).1 (by simp [sy])
  have z := cocycle_zero_of_cocycle z0
  obtain ⟨N, E, n1, n2, n3, n4⟩ := phi_ext z hx.1 (p ^ m) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (s2 _ _ _ _ (cocycle_zero_pow_character z _) (cocycle_trivial_character _) (funext fun i => (congrArg (· ^ p ^ m) (congrFun ψx i)).trans (zp i))).1
  obtain ⟨k, y, hy⟩ := (sy' p Y N).1 N.isOpen
  obtain ⟨-, y1, y2, -⟩ := (sy' p Y N).2 k y hy
  have yN : ∀ i, y i ∈ N.toSubgroup := fun i => by obtain ⟨-, z, hz, -⟩ := hy; exact hz i ▸ (z i).2
  obtain ⟨U, T, ρ, hr⟩ := ro p Y Z W N k y hy
  have sn := fun V (hV : V ∈ c.Y0) => (se p Y Z W N k y U T ρ hy hr V (hc V hV).1).2 ((we V (hc V hV).1).1 N)
  obtain ⟨_, _, P, -, ap, hP⟩ := fil p W.X Y.odd c _ T ρ hr.1 (fun V hV s hs e => hr.2.2.2.2.1 V (hc V hV).1 s (by
    rw [Fx_union_eq_inf]
    refine ⟨(hc V hV).2 s ?_ e, (mem_Fx_insert_iff.1 hs).2⟩
    rwa [← Set.singleton_union, ← Fx_adjoin_Qb_eq_Fx_union_Cs, ht, Fx_adjoin_Qb_eq_Fx_union_Cs]) e) fun V hV Θ hΘ => (sn V hV Θ hΘ).1
  let fx := LinearMap.funLeft ℂ_[p] ℂ_[p] x
  let fy := LinearMap.funLeft ℂ_[p] ℂ_[p] (y ∘ finSumFinEquiv.symm)
  obtain ⟨A, a1, a2⟩ := phi_sec (characterCocycles r.ker ψ z) fx
  obtain ⟨B, b1, b2⟩ := phi_sec (characterCocycles N.toSubgroup 1 (cocycle_trivial_character _)) fy
  have b3 : ∀ v, fy (B v) = v := fun v => by
    obtain ⟨φ, l, l1, l2, l3⟩ := (y1 1 0 (by simp) (v ∘ finSumFinEquiv)).1 (by simp [sy])
    have e : fy l = v := funext fun i => (congrFun l3 _).trans (by simp)
    rw [← e]
    exact b2 l (cocycle_restrict_ker_character l1 fun u hu => ⟨hu, (y2 _ _ _ _ l1 (cocycle_trivial_character _) l2).1 hu⟩)
  obtain ⟨M, L, R, hM⟩ : ∃ (M : Matrix (Ix h) (Ix h) ℂ_[p]) (L : Matrix (Ix h) (Fin (k + k)) ℂ_[p]) (R : Matrix (Fin (k + k)) (Ix h) ℂ_[p]),
      ∀ (D : Matrix _ _ _) w, w - (M + L * D * R) *ᵥ w = fx (A w - E (B (D *ᵥ fy (A w)))) :=
    ⟨1 - (fx ∘ₗ A).toMatrix', (fx ∘ₗ E ∘ₗ B).toMatrix', (fy ∘ₗ A).toMatrix', fun D w => by
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec, LinearMap.comp_apply, map_sub]
      abel⟩
  refine ⟨fun V => M + L * P V * R, fun i j => ?_, fun V hV => ?_⟩
  · have := exists_approx_mvPolynomial_eval_on_chart c (fun (a : Fin (k + k) × Fin (k + k)) V => P V a.1 a.2) (fun a η hη => by obtain ⟨_, f, -, hf⟩ := ap a.1 a.2 η hη; exact ⟨f, hf⟩)
      (MvPolynomial.C (M i j) + ∑ b, (∑ a, MvPolynomial.C (L i a) * MvPolynomial.X (a, b)) * MvPolynomial.C (R b j))
    simpa [Matrix.mul_apply] using this
  have l0 := (lo p Y Z W V (hc V hV).1).1
  obtain ⟨-, pp, ⟨Θ, t1, t2⟩, -⟩ := hP V hV
  have kp : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → (l ∈ Z.WeightHomSpan₂ (W.De V) N 0 ↔ P V *ᵥ fy l = 0) := fun l hl => ((sn V hV Θ t1).2 l hl).trans (t2 _)
  have w1 : ∀ w, w - (M + L * P V * R) *ᵥ w ∈ Z.W0 (W.De V) r.ker x ζ := fun w => by
    refine Submodule.subset_span ⟨ψ, _, (characterCocycles r.ker ψ z).sub_mem (a1 w) (n2 _), ψx, (hM _ w).symm, N, ?_⟩
    have u := n4 wk Z _ l0 _ ((kp _ ((characterCocycles _ 1 (cocycle_trivial_character _)).sub_mem (cocycle_restrict_ker_character (a1 w) n1) (b1 (P V *ᵥ fy (A w))))).2 (by
      rw [map_sub, b3, Matrix.mulVec_sub, Matrix.mulVec_mulVec, pp, sub_self]))
    simpa using add_mem (((wk p Y Z _ l0).2 N).2.1 0 _ (n3 _ (a1 w))) u
  refine fun w => ⟨⟨fun hw => ?_, fun hw => by simpa [hw] using w1 w⟩, w1 w⟩
  refine (Submodule.span_le (p := LinearMap.ker (M + L * P V * R).mulVecLin)).2 ?_ hw
  rintro _ ⟨φ, d, d1, d2, rfl, N', d3⟩
  have e := (s2 _ _ _ _ d1 z (d2.trans ψx.symm)).1
  have d4 : NodalCurveWithGroup.IsCharacterCocyclePair r.ker ψ d := ⟨z.1, d1.2.1, z.2.2.1, fun a ha b hb => ⟨(z.2.2.2 a ha b hb).1, e ha ▸ (d1.2.2.2 a ha b hb).2⟩⟩
  have d5 : fx (A (d ∘ x)) = d ∘ x := a2 d d4
  have d6 : fy (A (d ∘ x)) = fy d := funext fun i => (s2 _ _ _ _ (a1 _) d4 rfl).2 d5 (n1 _ (yN _)).1
  have d7 := hM (P V) (d ∘ x)
  rw [d6, (kp d (cocycle_restrict_ker_character d4 n1)).1 (phi_up wk l0 N N' ((we V (hc V hV).1).1 N) (cocycle_restrict_ker_character d4 n1) d3), map_zero, map_zero, sub_zero, d5] at d7
  exact sub_eq_self.1 d7
end ProPGrothendieck.SurfaceActionLimitTower.J
