import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CharacterDisc.ChangeOfGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CharacterDisc.RationalRelations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {h : ℕ} {x : Ix h → Y.Q} (hs : Y.IsSurfaceSystemOf ⊤ x) (S₀ : NodalCurveWithGroup p Y.Q Y.g) (ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q))
include hs S₀ ch
theorem t8_ab : ∃ (n : Y.Q → Ix h → ℤ_[p]) (g : CharacterSpace₂ p (⊤ : Subgroup Y.Q) → (Ix h → ℤ_[p]) → ℂ_[p]), n.Surjective ∧ (∀ u l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l u = ∑ i, zC p (n u i) * l (x i)) ∧
    (∀ ψ a b, a + b = 0 → g ψ a * g ψ b = 1) ∧ (∀ v w, (∀ ψ, g ψ v = g ψ w) → v = w) ∧ ∀ γ : (Ix h → ℤ_[p]) →ₗ[ℤ_[p]] Ix h → ℤ_[p], Function.Injective γ →
      ∃ P : CharacterSpace₂ p (⊤ : Subgroup Y.Q) → CharacterSpace₂ p (⊤ : Subgroup Y.Q), (∀ ψ u, (P ψ).1 u = g ψ (γ (n u))) ∧ (∀ ψ, Tr ψ → Tr (P ψ)) ∧ ∀ φ ∈ AnalyticFunctionAlgebra₂ p ⊤, φ ∘ P ∈ AnalyticFunctionAlgebra₂ p ⊤ ∧ (φ ∘ P = 0 → φ = 0) := by
  classical
  have p1 := rw_p1 (p := p)
  obtain ⟨n, n0, n1, n2, n3, n4, n5⟩ := exists_abelianization_coordinates hs
  have qe := characterDiscOfFreeGroup_holds p Y S₀ ⊤ h x hs ch
  choose g g0 g1 g2 g3 using fun ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) => exists_continuous_character_of_norm_sub_one_lt (ψ.1 ∘ x) ((qe.1 _).2 ⟨ψ, rfl⟩)
  have g4 : ∀ (ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)) u, ψ.1 u = g ψ (n u) := fun ψ u => (((systemsCocyclesSecondHomology_holds p Y ⊤).2 h x hs).2.2.1 _ _ (g ψ ∘ n) 0 ψ.2.1 (Zc_zero_of_character ((g0 ψ).comp_continuousOn n0) (by simp [n1, g1])
    fun u o v o' => by simp [n2 u o v o', g2]) (funext fun i => by simp [n3, g3])).1 trivial
  replace n0 := continuousOn_univ.1 n0
  have zc := isometry_padicInt_coe_padicComplex (p := p).continuous
  have c : ∀ j, IsBoundedHom ⊤ fun u => zC p (n u j) := fun j => ⟨t8_z (by fun_prop) fun a b => by simp [n2], fun u _ => by rw [isometry_padicInt_coe_padicComplex.norm_map_of_map_zero (map_zero _)]; exact PadicInt.norm_le_one _⟩
  have ns : n.Surjective := fun a => (n4 a).imp fun _ o => o.2
  refine ⟨n, g, ns, fun u => n5 u trivial, fun ψ a b e => by rw [← g2, e, g1], fun v w e => funext fun j => isometry_padicInt_coe_padicComplex.injective ?_, fun γ i => ?_⟩
  · obtain ⟨s, rfl⟩ := ns v
    obtain ⟨t, rfl⟩ := ns w
    obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt ℂ_[p] (show 0 < (p : ℝ)⁻¹ by positivity)
    obtain ⟨ψ, k⟩ := exists_character_eq_exp_mul_boundedHom (c j) z1
    have b : ∀ u, ‖z * zC p (n u j)‖ ≤ (p : ℝ)⁻¹ := fun u => (norm_mul_le _ _).trans ((mul_le_of_le_one_right z0.le ((c j).2 u trivial)).trans z1.le)
    have := ((ex_holds₂ p ℂ_[p] Y.odd (by simp)).1 _ _ (b s) (b t)).2.1
    rw [← k s trivial, ← k t trivial, g4, g4, e, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
    exact mul_left_cancel₀ (norm_pos_iff.1 z0) this
  choose ε e2 using fun u => ns (γ (n u))
  have cγ := γ.continuous_on_pi
  have zε : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ ε) := fun l z => by
    rw [show l ∘ ε = fun u => ∑ i, zC p (γ (n u) i) * l (x i) from funext fun u => by rw [← e2]; exact n5 _ trivial l z]
    exact t8_z (by fun_prop) fun a b => by simp [n2, add_mul, Finset.sum_add_distrib]
  obtain ⟨P, hP⟩ : ∃ P : CharacterSpace₂ p (⊤ : Subgroup Y.Q) → CharacterSpace₂ p (⊤ : Subgroup Y.Q), ∀ ψ u, (P ψ).1 u = ψ.1 (ε u) :=
    ⟨fun ψ => discCharacterOfContinuousMul (g ψ ∘ γ ∘ n) (((g0 ψ).comp cγ).comp n0) (by simp [n1, g1]) (by simp [n2, g2]), fun ψ u => by rw [g4 ψ (ε u), e2]; rfl⟩
  refine ⟨P, fun ψ u => by rw [hP, g4, e2], fun ψ ⟨m, t⟩ => ⟨m, fun u _ => by rw [hP, t _ trivial]⟩, fun φ m => ⟨t8_pull P ε 1 0 (by simp) (by simp [hP]) zε m, fun o => ?_⟩⟩
  obtain ⟨l, b, f⟩ := exists_free_boundedHom_line hs qe.2.2
  refine (qc_holds p Y S₀ ⊤ h x hs ch).2.2 (l ∘ ε) ⟨zε l b.1, fun u _ => b.2 _ trivial⟩ (fun u _ k m z => ?_) φ m (discCharacterOfContinuousMul 1 continuous_const rfl (by simp)) ⟨0, fun _ _ => one_pow _⟩
    ⟨⟨0, series_bounded_zero le_rfl⟩, fun z ψ hz e => ?_⟩
  · have : n u = 0 := i (funext fun j => isometry_padicInt_coe_padicComplex.injective (by rw [← e2, map_zero, Pi.zero_apply, map_zero]; exact f _ trivial k _ (c j).1))
    simp [n5 u trivial m z, this]
  · obtain ⟨ψ₀, k⟩ := exists_character_eq_exp_mul_boundedHom b hz
    obtain rfl : P ψ₀ = ψ := Subtype.ext (funext fun u => by rw [hP, k _ trivial, e u trivial]; exact (one_mul _).symm)
    exact (congrFun o ψ₀).trans (mp_zero z).symm
theorem lines_through_points_of_generic_pair {l₀ l₁ : Y.Q → ℂ_[p]} (h0 : IsBoundedHom ⊤ l₀) (h1 : IsBoundedHom ⊤ l₁) {a b} (ma : a ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Y.Q)) (mb : b ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Y.Q))
    (H : ∀ (z : ℂ_[p]) ψ ψ', ‖z‖ < (p : ℝ)⁻¹ → (ψ.1 = fun u => exp (z * l₀ u)) → (ψ'.1 = fun u => exp (z * l₁ u)) → a ψ * b ψ' = a ψ' * b ψ)
    {ζ ξ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (t : Tr ζ) (t' : Tr ξ) {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l) (k : ∀ s u, l₀ s + l₁ u = 0 → ζ.1 s * ξ.1 u = 1 ∧ l s + l u = 0) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹) :
    ∃ ψ ψ' : CharacterSpace₂ p (⊤ : Subgroup Y.Q), (ψ.1 = ζ.1 * fun u => exp (z * l u)) ∧ (ψ'.1 = ξ.1 * fun u => exp (z * l u)) ∧ a ψ * b ψ' = a ψ' * b ψ := by
  have A : ∀ ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q), Tr ζ → ∃ P : CharacterSpace₂ p (⊤ : Subgroup Y.Q) → CharacterSpace₂ p (⊤ : Subgroup Y.Q), (∀ ψ, (P ψ).1 = ζ.1 * ψ.1) ∧ (∀ ψ, Tr ψ → Tr (P ψ)) ∧ ∀ φ ∈ AnalyticFunctionAlgebra₂ p ⊤, φ ∘ P ∈ AnalyticFunctionAlgebra₂ p ⊤ :=
    fun ζ ⟨m, t⟩ => ⟨fun ψ => discCharacterOfContinuousMul (ζ.1 * ψ.1) ((t8_c ζ).mul (t8_c ψ)) (by simp [t8_o]) fun _ _ => by simp only [Pi.mul_apply, t8_m]; ring, fun _ => rfl,
      fun ψ ⟨m', t'⟩ => ⟨m + m', fun w _ => show (ζ.1 w * ψ.1 w) ^ _ = _ by rw [mul_pow, pow_add, pow_mul, t _ trivial, mul_comm (p ^ m), pow_mul, t' _ trivial]; simp⟩,
      fun φ => t8_pull _ id ζ.1 m (fun u => t u trivial) (fun _ _ => rfl) fun _ z => z⟩
  obtain ⟨P, p1, p2, p3⟩ := A ζ t
  obtain ⟨P', q1, q2, q3⟩ := A ξ t'
  obtain ⟨ψ, e⟩ := exists_character_eq_exp_mul_boundedHom hl hz
  replace e : ψ.1 = _ := funext fun u => e u trivial
  refine ⟨P ψ, P' ψ, by rw [p1, e], by rw [q1, e], sub_eq_zero.1 (eq_zero_on_subdisc_of_eq_zero_on_torsion hs S₀ ch {l} (sub_mem (mul_mem (p3 a ma) (q3 b mb)) (mul_mem (q3 a ma) (p3 b mb)))
    (fun θ o d => sub_eq_zero.2 (t8_two Y.odd h0 h1 ma mb H (p2 θ o) (q2 θ o) fun s u q => ?_)) ψ fun u o => by simp [e, o.2 l rfl hl.1])⟩
  have := d (s * u) ⟨trivial, by rintro _ rfl z; rw [trivial_cocycle_map_mul z trivial trivial, (k s u q).2]⟩
  rw [p1, q1, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, (k s u q).1, ← t8_m, this, one_mul]
end
theorem t8_holds : ProPGrothendieck.HyperbolicCurves.T8 := by
  classical
  rintro p _ Y S₀ O h x hs ch X A - - rfl u r i e S - ⟨uq, -⟩ tu fx ⟨l', z', ne⟩ R ⟨δ, dm, d0, dR⟩
  obtain ⟨n, g, ns, n5, g2, g3, hP⟩ := t8_ab hs S₀ ch
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S₀ characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j _ m => kc_apply_mem_la characterDiscOfFreeGroup_holds S₀ hs ch properRingLawsAndGerms_holds i j m) i
  have uz : ∀ {l m : Y.Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → l ∘ x = m ∘ x → l = m := fun a b e => funext fun s => twisted_cocycle_eqOn_of_comp_eq hs a b e trivial
  have z0 := cocycle_one_zero (p := p) (⊤ : Subgroup Y.Q)
  have u0 : u 0 = 0 := by simpa using (uq 0 z0).2.2 (-1) 0 z0
  have za : ∀ (a : ℂ_[p]) {l m : Y.Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (a • l + m) := fun a l m b c =>
    t8_z (((continuousOn_univ.1 b.2.1).const_smul a).add (continuousOn_univ.1 c.2.1)) fun s t => by simp only [Pi.add_apply, Pi.smul_apply, trivial_cocycle_map_mul b trivial trivial, trivial_cocycle_map_mul c trivial trivial, smul_add]; abel
  have hm := Zc_hm_and_hm_comp₂ hs
  have hl : ∀ (a : ℂ_[p]) v w, u (NodalCurveWithGroup.hm ⊤ x (a • v + w)) ∘ x = a • u (NodalCurveWithGroup.hm ⊤ x v) ∘ x + u (NodalCurveWithGroup.hm ⊤ x w) ∘ x := fun a v w => by
    rw [uz (hm _).1 (za a (hm v).1 (hm w).1) (by rw [(hm _).2, Pi.add_comp, Pi.smul_comp, (hm _).2, (hm _).2]), (uq _ (hm v).1).2.2 a _ (hm w).1]; rfl
  have h0 : NodalCurveWithGroup.hm (p := p) ⊤ x 0 = 0 := uz (hm _).1 z0 (hm _).2
  let F : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] Ix h → ℂ_[p] := ⟨⟨fun v => u (NodalCurveWithGroup.hm ⊤ x v) ∘ x, fun v w => by simpa using hl 1 v w⟩, fun a v => by simpa [h0, u0] using hl a v 0⟩
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Ix h) (Ix h) ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → u l ∘ x = (l ∘ x) ᵥ* U := ⟨(LinearMap.toMatrix' F)ᵀ, fun l z => by
    rw [Matrix.vecMul_transpose, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', ← uz (hm (l ∘ x)).1 z (hm _).2, (hm _).2]; rfl⟩
  have K : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ s t, l s + u l t = (l ∘ x) ⬝ᵥ (zC p ∘ n s + U *ᵥ (zC p ∘ n t)) := fun l z s t => by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← hU l z, n5 s l z, n5 t _ (uq l z).1]
    simp [dotProduct, mul_comm]
  obtain ⟨α, β, ia, ib, ab, k⟩ := t8_lin U (fun d => by
    obtain ⟨v, v0, v1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
    refine v0 ((hm v).2.symm.trans ?_)
    rw [(uq _ (hm v).1).2.1 (uz (uq _ (hm v).1).1 z0 (by rw [hU _ (hm v).1, (hm v).2, v1]; rfl))]; rfl) fun o => ne (uz (uq _ z').1 z' (by rw [hU _ z', o, Matrix.vecMul_one]))
  obtain ⟨l₀, b0, b1, gn⟩ : ∃ l, IsBoundedHom ⊤ l ∧ IsBoundedHom ⊤ (u l) ∧ ∀ s t, l s + u l t = 0 → zC p ∘ n s + U *ᵥ (zC p ∘ n t) = 0 := by
    obtain ⟨y, hy⟩ := t8_gen U
    have c1 := continuousOn_univ.1 (hm y).1.2.1
    have c2 := continuousOn_univ.1 (uq _ (hm y).1).1.2.1
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (c1.prodMk c2).continuousOn
    obtain ⟨c, c0, cM⟩ := NormedField.exists_norm_lt ℂ_[p] (inv_pos.2 (lt_max_of_lt_right one_pos : 0 < max M 1))
    have b : ∀ w : ℂ_[p], ‖w‖ ≤ M → ‖c * w‖ ≤ 1 := fun w o => by
      rw [norm_mul]
      exact (mul_le_mul cM.le (o.trans (le_max_left M 1)) (norm_nonneg _) (by positivity)).trans (inv_mul_cancel₀ (by positivity)).le
    have z := za c (hm y).1 z0
    have q := (uq _ (hm y).1).2.2 c 0 z0
    rw [add_zero] at z q
    rw [u0, add_zero] at q
    refine ⟨_, ⟨z, fun s _ => b _ ((norm_fst_le (_, _)).trans (hM s trivial))⟩, ⟨(uq _ z).1, fun s _ => q ▸ b _ ((norm_snd_le (_, _)).trans (hM s trivial))⟩, fun s t o => hy _ _ ?_⟩
    rw [K _ z, Pi.smul_comp, (hm y).2, smul_dotProduct] at o
    exact (smul_eq_zero.1 o).resolve_left (norm_pos_iff.1 c0)
  have tl : ∀ ζ ξ : CharacterSpace₂ p (⊤ : Subgroup Y.Q), Tr ζ → Tr ξ → (∀ s t, α (n s) + β (n t) = 0 → ζ.1 s * ξ.1 t = 1) → A.TracesAgreeAlongWeightOneLines x i e S ζ.1 ξ.1 := fun ζ ξ t t' o l z b w hz N hN κ m => by
    have tv : IsTrivialOnHoms p ⊤ κ := by
      have := Subgroup.commutator_le_self N m
      rw [hN] at this
      clear m
      induction this using Subgroup.closure_induction with
      | mem _ a => exact a.2
      | one => exact ⟨continuous_id, fun _ _ _ _ => rfl⟩
      | mul a b _ _ c d => exact ⟨c.1.comp d.1, fun l z s _ => (c.2 l z _ trivial).trans (d.2 l z s trivial)⟩
      | inv a _ c => exact ⟨c.1.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv), fun l z s _ => by simpa using (c.2 l z (a⁻¹ s) trivial).symm⟩
    obtain ⟨a, ha⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H tv
    have tr : ∀ ψ, a.trace.1 ψ = (my ⊤ x i e κ ψ.1).trace := fun ψ => by rw [← ha]; simp [Matrix.trace]
    obtain ⟨ψ, ψ', e1, e2, e3⟩ := lines_through_points_of_generic_pair hs S₀ ch b0 b1 a.trace.2 (pow_mem (sub_mem (H.W (x i)) (one_mem _)) 2) (fun z ψ ψ' hz e1 e2 => by
      have := tu l₀ z b0 b1 hz N hN κ m
      rw [← e1, ← e2, ← tr, ← tr] at this
      exact this) t t' b (fun s t q => ⟨o s t (k _ _ (gn s t q)), by simpa [fx l w, gn s t q] using K l b.1 s t⟩) hz
    rw [← e1, ← e2, ← tr, ← tr]
    exact e3
  obtain ⟨P, p1, p2, p3⟩ := hP α ia
  obtain ⟨Q, q1, q2, q3⟩ := hP β ib
  obtain ⟨P', r1, r2, r3⟩ := hP (-α) (neg_injective.comp ia)
  obtain ⟨Q', s1, s2, s3⟩ := hP (-β) (neg_injective.comp ib)
  obtain ⟨v, hv⟩ := not_forall.1 (mt LinearMap.ext ab)
  obtain ⟨s, rfl⟩ := ns v
  obtain ⟨dom, th, -⟩ := qc_holds p Y S₀ ⊤ h x hs ch
  have f0 : (⟨_, sub_mem (p3 _ (H.W s)).1 (q3 _ (H.W s)).1⟩ : AnalyticFunctionAlgebra₂ p ⊤) * ⟨_, (p3 δ dm).1⟩ * ⟨_, (q3 δ dm).1⟩ * ⟨_, (r3 δ dm).1⟩ * ⟨_, (s3 δ dm).1⟩ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun o => hv (g3 _ _ fun ψ => by rw [← p1, ← q1]; exact sub_eq_zero.1 (congrFun (congrArg Subtype.val o) ψ)))
      fun o => d0 ((p3 δ dm).2 (congrArg Subtype.val o))) fun o => d0 ((q3 δ dm).2 (congrArg Subtype.val o))) fun o => d0 ((r3 δ dm).2 (congrArg Subtype.val o))) fun o => d0 ((s3 δ dm).2 (congrArg Subtype.val o))
  by_contra no
  refine th ⟨_, Subtype.property _, fun o => f0 (Subtype.ext o), fun ψ t o => no ?_⟩
  replace o : ((P ψ).1 s - (Q ψ).1 s) * δ (P ψ) * δ (Q ψ) * δ (P' ψ) * δ (Q' ψ) ≠ 0 := o
  simp only [mul_ne_zero_iff] at o
  refine ⟨P ψ, Q ψ, P' ψ, Q' ψ, fun q => o.1.1.1.1 (by rw [q, sub_self]), p2 ψ t, q2 ψ t, funext fun a => eq_inv_of_mul_eq_one_left (by rw [r1, p1]; exact g2 _ _ _ (neg_add_cancel _)),
    funext fun a => eq_inv_of_mul_eq_one_left (by rw [s1, q1]; exact g2 _ _ _ (neg_add_cancel _)), dR _ (p2 ψ t) o.1.1.1.2, dR _ (q2 ψ t) o.1.1.2, dR _ (r2 ψ t) o.1.2, dR _ (s2 ψ t) o.2,
    tl _ _ (p2 ψ t) (q2 ψ t) fun a b q => by rw [p1, q1]; exact g2 _ _ _ q, tl _ _ (r2 ψ t) (s2 ψ t) fun a b q => by rw [r1, s1]; exact g2 _ _ _ (by simpa [add_comm] using congrArg Neg.neg q)⟩
end ProPGrothendieck.HyperbolicCurves
