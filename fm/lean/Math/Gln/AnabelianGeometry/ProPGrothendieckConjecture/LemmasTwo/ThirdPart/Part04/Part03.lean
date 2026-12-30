import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part05
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Topology Filter IntermediateField OnePoint ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {k F : Type} [Field k] [Field F] [Algebra k F] {ι : k →+* ℂ} {t : F} [IsAlgClosed k] [Algebra.IsAlgebraic k⟮t⟯ F] (tr : Transcendental k t)
def JoinedAmongEmbeddings (t : F) : SphereValuedPlaces F ι → SphereValuedPlaces F ι → Prop := JoinedIn {P | P.1 t ∈ (↑) '' (Set.range ι)ᶜ}
theorem dn_t (g : F ≃ₐ[k⟮t⟯] F) (P : SphereValuedPlaces F ι) : (g • P).1 t = P.1 t := congrArg P.1 (algEquiv_apply_eq_of_mem_adjoin g.symm (mem_adjoin_simple_self k t))
theorem JoinedAmongEmbeddings.sm {P Q : SphereValuedPlaces F ι} (h : JoinedAmongEmbeddings t P Q) (g : F ≃ₐ[k⟮t⟯] F) : JoinedAmongEmbeddings t (g • P) (g • Q) := (h.map (continuous_const_smul g).continuousOn).mono (by rintro _ ⟨R, m, rfl⟩; exact Set.mem_of_eq_of_mem (s := _ '' _) (dn_t g R) m)
theorem dn_c (z : F) : Continuous fun P : SphereValuedPlaces F ι => P.1 z := (continuous_apply z).comp continuous_subtype_val
theorem dn_e (φ : F →+* ℂ) (h : φ.comp (algebraMap k F) = ι) (q : k[X][X]) (z) : (q.map (mapRingHom ι)).evalEval (φ t) (φ z) = φ (q.eval₂ (aeval t : k[X] →ₐ[k] F) z) := by
  rw [hom_eval₂, ← map_evalRingHom_eval, Polynomial.map_map, eval_map]; congr 1; ext <;> simp [← h]
include tr
theorem dn_j {φ ψ : F →+* ℂ} (h h') : PathJoinedEmbeddings ι φ ψ ↔ JoinedAmongEmbeddings t (em φ h : SphereValuedPlaces F ι) (em ψ h') := ((IsInducing.piMap fun _ => isOpenEmbedding_coe.isInducing).joinedIn_image (F := {f | ∃ φ : F →+* ℂ, ⇑φ = f ∧ φ.comp (algebraMap k F) = ι}) ⟨φ, rfl, h⟩ ⟨ψ, rfl, h'⟩).symm.trans (.trans (by
  rw [show Pi.map _ '' _ = Subtype.val '' {P : SphereValuedPlaces F ι | P.1 t ∈ (↑) '' (Set.range ι)ᶜ} from Set.ext fun f => ⟨by rintro ⟨_, ⟨χ, rfl, o⟩, rfl⟩; exact ⟨em χ o, embedding_place_apply_mem_compl_range tr χ o, rfl⟩, by
    rintro ⟨P, m, rfl⟩; obtain ⟨χ, o, rfl⟩ := sphereValuedPlace_eq_embedding_of_not_mem_range m; exact ⟨χ, ⟨χ, rfl, o⟩, rfl⟩⟩]; rfl) (IsInducing.subtypeVal.joinedIn_image (embedding_place_apply_mem_compl_range tr φ h) (embedding_place_apply_mem_compl_range tr ψ h')))
theorem dn_i [CharZero k] (z : F) : ∃ d ≠ (0 : k[X]), ∀ e ≠ (0 : k[X]), ∃ q : k[X][X], q.Monic ∧ q.eval₂ (aeval t : k[X] →ₐ[k] F) (aeval t (e * d) * z) = 0 ∧ q.derivative.eval₂ (aeval t : k[X] →ₐ[k] F) (aeval t (e * d) * z) ≠ 0 := by
  let := (aeval t : k[X] →ₐ[k] F).toRingHom.toAlgebra
  have : FaithfulSMul k[X] F := (faithfulSMul_iff_algebraMap_injective ..).2 (transcendental_iff_injective.1 tr)
  obtain ⟨d, n, i⟩ := (IsAlgebraic.of_ringHom_of_comp_eq (algEquivOfTranscendental k t tr) (RingHom.id F) (isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic z)) (AlgEquiv.surjective _) injective_id (RingHom.ext fun f => show _ = aeval t f by simp)).exists_integral_multiple
  refine ⟨d, n, fun e _ => ?_⟩
  replace i := mul_smul e d z ▸ i.smul e
  exact ⟨_, minpoly.monic i, minpoly.aeval _ _, fun o => (degree_derivative_lt (minpoly.ne_zero i)).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (fun w => (minpoly.natDegree_pos i).ne' (natDegree_eq_zero_of_derivative_eq_zero w)) o)⟩
theorem dn_f (z : F) : ∃ S : Finset k, ∀ P : SphereValuedPlaces F ι, P.1 t ∈ (↑) '' (ι '' S)ᶜ → P.1 z ≠ ∞ := by
  classical
  have := ι.charZero
  obtain ⟨d, n, h⟩ := dn_i tr z
  obtain ⟨q, m, e, -⟩ := h 1 one_ne_zero
  refine ⟨d.roots.toFinset, fun P ⟨u, o, w⟩ => ?_⟩
  obtain ⟨φ, h, rfl⟩ | ⟨V, p, a, b⟩ := sphereValuedPlace_embedding_or_centred P
  · exact coe_ne_infty _
  have tV : t ∈ V := by_contra fun m => by simp [(b t).2 m] at w
  obtain ⟨c, v⟩ := place_exists_residue t p tV
  have i : aeval t (1 * d) * z ∈ V := (V.valuation_le_one_iff _).1 ((Valuation.valuationSubring.integers V.valuation).mem_of_integral ⟨q.map ((aeval t : k[X] →ₐ[k] F).toRingHom.codRestrict _ fun f => (V.valuation_le_one_iff _).2 (place_aeval_mem p tV f)), m.map _, (eval₂_map ..).trans e⟩)
  have := mul_mem (placeValue_inv₃ ι t p (place_aeval_mem p tV d) (by
    rw [placeValue_aeval₂ ι t p tV, placeValue_eq_of_valuation_sub_lt_one₃ ι p v, eval_map, eval₂_hom, _root_.map_ne_zero]; exact fun r => o ⟨c, by simpa [n], coe_eq_coe.1 (w.trans ((a ..).2 v)).symm⟩)).1 i
  rw [one_mul, inv_mul_cancel_left₀ fun r => tr ⟨d, n, r⟩] at this
  exact fun r => (b z).1 r this
variable [IsAlgClosed F] [Pf (F ≃ₐ[k⟮t⟯] F)]
theorem dn_b {H : Set (F ≃ₐ[k⟮t⟯] F)} (o : IsOpen H) (m : 1 ∈ H) : ∃ S : Finset k, ∀ g (P : SphereValuedPlaces F ι), P.1 t ∈ (↑) '' (ι '' S)ᶜ → g • P = P → g ∈ H := by
  classical
  obtain ⟨T, hT⟩ := o.isClosed_compl.isCompact.elim_finite_subcover (fun z : {z : F × F // z.1 ≠ z.2} => {g | g z.1.1 = z.1.2}) (fun z => (CurveTowers.e1_gal _).isOpen_fiber _) fun g n =>
    (not_forall.1 fun q => n ((AlgEquiv.ext q : 1 = g) ▸ m)).elim fun z q => Set.mem_iUnion.2 ⟨⟨(z, g z), q⟩, rfl⟩
  choose S hS using dn_f (ι := ι) tr
  refine ⟨T.biUnion fun z => S z.1.1 ∪ S (z.1.1 - z.1.2)⁻¹, fun g P u e => by_contra fun n => ?_⟩
  obtain ⟨z, a, b⟩ := Set.mem_iUnion₂.1 (hT n)
  have l {w} (q : S w ⊆ _) := ne_infty_iff_exists.1 (hS w P (Set.image_mono (Set.compl_subset_compl.2 (Set.image_mono (Finset.coe_subset.2 (q.trans (Finset.subset_biUnion_of_mem _ a))))) u))
  obtain ⟨x, p⟩ := l Finset.subset_union_left
  obtain ⟨y, q⟩ := l Finset.subset_union_right
  have r : P.1 z.1.2 = x := e ▸ (congrArg P.1 (g.symm_apply_eq.2 b.symm)).trans p.symm
  have := (P.2.2.2 _ _ _ _ (P.2.2.2 _ _ _ _ p.symm (P.2.2.2 _ _ _ _ (P.2.1 (-1)) r).2).1 q.symm).2
  rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, mul_inv_cancel₀ (sub_ne_zero.2 z.2), ← (algebraMap k F).map_one, P.2.1] at this
  simp at this
variable [Countable k]
theorem dn_l {γ : ℝ → ℂ} (c : Continuous γ) (m : ∀ x, γ x ∉ Set.range ι) (P : SphereValuedPlaces F ι) (e : P.1 t = γ 0) : ∃ σ : ℝ → SphereValuedPlaces F ι, Continuous σ ∧ σ 0 = P ∧ (∀ x, (σ x).1 t = γ x) ∧ JoinedAmongEmbeddings t P (σ 1) := by
  obtain ⟨σ, a, b⟩ := (liftsExist_holds _ _ _ _ ((↑) '' (Set.range ι)ᶜ) (dn_c t) (surjective_sphereValuedPlace_apply tr) (sphereValuedPlace_apply_eq_iff_exists_smul tr) (fun g Q u v => by
    obtain ⟨φ, h, rfl⟩ := sphereValuedPlace_eq_embedding_of_not_mem_range u; exact inv_eq_one.1 (AlgEquiv.ext fun z => φ.injective (coe_eq_coe.1 (congrFun (congrArg Subtype.val v) z)))) ℝ).2 _ (continuous_coe.comp c) fun x => ⟨_, m x, rfl⟩
  obtain ⟨g, rfl⟩ := (sphereValuedPlace_apply_eq_iff_exists_smul tr ..).1 ((congrFun b 0).trans e.symm)
  have u x : (g • σ x).1 t = γ x := (dn_t ..).trans (congrFun b x)
  exact ⟨_, a.const_smul g, rfl, u, .ofLine (a.const_smul g).continuousOn rfl rfl (by rintro _ ⟨x, -, rfl⟩; exact ⟨_, m x, (u x).symm⟩)⟩
omit tr in
theorem dn_p {β : ℂ → ℂ} (i : Injective β) {a b} (u : β a ∉ Set.range ι) (v : β b ∉ Set.range ι) : ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ x, β (γ x) ∉ Set.range ι :=
  let ⟨γ, m⟩ := (((Set.countable_range ι).preimage_of_injOn i.injOn).isPathConnected_compl_of_one_lt_rank (by simp)).joinedIn a u b v; ⟨γ.extend, γ.continuous_extend, γ.extend_zero, γ.extend_one, fun _ => m _⟩
theorem dn_s {P : SphereValuedPlaces F ι} (m : JoinedAmongEmbeddings t P P) (u) (n : u ∉ Set.range ι) : ∃ Q, JoinedAmongEmbeddings t P Q ∧ Q.1 t = u := by
  obtain ⟨a, o, e⟩ := m.mem.1
  obtain ⟨γ, c, rfl, rfl, w⟩ := dn_p injective_id o n
  exact (dn_l tr c w P e.symm).elim fun σ h => ⟨_, h.2.2.2, h.2.2.1 1⟩
set_option maxHeartbeats 800000 in
theorem dn_z {P : SphereValuedPlaces F ι} (m : JoinedAmongEmbeddings t P P) (N : OpenNormalSubgroup (F ≃ₐ[k⟮t⟯] F)) {z : F} (f : ∀ g, g ∈ N ∨ JoinedAmongEmbeddings t P (g⁻¹ • P) → g z = z) : z ∈ k⟮t⟯ := by
  classical
  have := ι.charZero
  have := (finite_and_profinite_quotient_openNormal N).2
  have dn := (Set.countable_range ι).dense_compl ℝ
  obtain ⟨d, d0, h⟩ := dn_i tr z
  obtain ⟨S, hS⟩ := dn_b (ι := ι) tr N.isOpen N.one_mem
  obtain ⟨S', hS'⟩ := dn_f (ι := ι) tr z
  have e0 := (monic_prod_X_sub_C id (S ∪ S')).ne_zero
  obtain ⟨q₁, m₁, q1, -⟩ := h 1 one_ne_zero
  obtain ⟨q, m₂, q2, q3⟩ := h _ e0
  have : Nonempty (SphereValuedPlaces F ι) := ⟨P⟩
  choose! s s1 s2 using dn_s tr m
  have sg u (n : u ∉ Set.range ι) : ∃ φ : F →+* ℂ, φ.comp (algebraMap k F) = ι ∧ φ t = u ∧ ∀ a : k[X], (a.map ι).eval u * re ((s u).1 z) = φ (aeval t a * z) := by
    obtain ⟨φ, h, e⟩ := sphereValuedPlace_eq_embedding_of_not_mem_range (s1 u n).mem.2
    obtain rfl : φ t = u := coe_eq_coe.1 (e ▸ s2 u n :)
    exact ⟨φ, h, rfl, fun a => by rw [e, map_mul, aeval_def, hom_eval₂, h, eval_map]; rfl⟩
  obtain ⟨Z, _, _, _, _, _, r, ϖ, r1, r2, r3⟩ := exists_quotient_forallOrbitFibration (dn_c t) (surjective_sphereValuedPlace_apply tr) (sphereValuedPlace_apply_eq_iff_exists_smul tr) (ρ := QuotientGroup.mk' N.toSubgroup) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective _) fun g Q a b => (QuotientGroup.eq_one_iff g).2 (hS g Q a b)
  have ev Q : (surjInv r1.surjective (r Q)).1 z = Q.1 z := (((r2 Q).2.2 _).1 (surjInv_eq r1.surjective _).symm).elim fun g o => o.2 ▸ congrArg Q.1 (f g⁻¹ (.inl (inv_mem ((QuotientGroup.eq_one_iff g).1 o.1))))
  generalize hE : ∏ a ∈ S ∪ S', (X - C (id a)) = E at e0 q2 q3
  have lo u (n : u ∉ ι '' (S ∪ S' :)) : ∃ G : ℂ → ℂ, ContinuousAt G u ∧ ∀ᶠ v in 𝓝 u, v ∉ Set.range ι → re ((s v).1 z) = G v := by
    obtain ⟨ε, e, b⟩ := Metric.isOpen_iff.1 ((S ∪ S').finite_toSet.image ι).isClosed.isOpen_compl u n
    obtain ⟨β, o, rg⟩ : ∃ β : ℂ → ℂ, IsOpenEmbedding β ∧ Set.range β = Metric.ball u ε := ⟨_, (OpenPartialHomeomorph.univBall u ε).to_isOpenEmbedding (by simp), by
      rw [← OpenPartialHomeomorph.univBall_target (E := ℂ) u e, ← OpenPartialHomeomorph.image_source_eq_target]; simp⟩
    have mb {T} (l : T ⊆ S ∪ S') a : (β a : OnePoint ℂ) ∈ (↑) '' (ι '' T)ᶜ := ⟨_, fun w => b (rg.le ⟨a, rfl⟩) (Set.image_mono l w), rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, w⟩ := dn.inter_open_nonempty _ o.isOpen_range ⟨_, 0, rfl⟩
    obtain ⟨τ, c, p, y⟩ := r3 _ exists_continuous_lift_through_orbit_fibration (finite_and_profinite_quotient_openNormal N).1 ℂ _ (continuous_coe.comp o.continuous) (mb Finset.subset_union_left) a _ ((r2 _).1.trans (s2 _ w))
    obtain ⟨a', rfl⟩ := rg.ge (Metric.mem_ball_self e)
    obtain ⟨x, hx⟩ := ne_infty_iff_exists.1 (hS' (surjInv r1.surjective (τ a')) (by rw [← (r2 _).1, surjInv_eq r1.surjective]; exact Set.mem_of_eq_of_mem (congrFun p a') (mb Finset.subset_union_right a')))
    have ce := ((r1.continuous_iff (g := fun y => (surjInv r1.surjective y).1 z)).2 ((dn_c z).congr fun Q => (ev Q).symm)).comp c
    refine ⟨fun v => re ((surjInv r1.surjective (τ (invFun β v))).1 z), o.continuousAt_iff.1 ?_, (o.isOpen_range.eventually_mem ⟨a', rfl⟩).mono ?_⟩
    · simpa [ContinuousAt, comp_def, leftInverse_invFun o.injective _, ← hx, re] using (tendsto_finite_part_onePoint (ce.tendsto' a' _ hx.symm)).1
    rintro _ ⟨b, rfl⟩ w'
    obtain ⟨γ, g1, rfl, rfl, g2⟩ := dn_p o.injective w w'
    obtain ⟨σ, c1, c2, c3, c4⟩ := dn_l tr (o.continuous.comp g1) g2 _ (s2 _ w)
    obtain ⟨g, j⟩ := (sphereValuedPlace_apply_eq_iff_exists_smul tr ..).1 ((c3 1).trans (s2 _ w').symm)
    beta_reduce
    rw [leftInverse_invFun o.injective, ← show r (σ 1) = τ (γ 1) from congrFun ((r3 _ exists_smul_eq_of_continuous_lifts ℝ (r ∘ σ) (τ ∘ γ) (r1.continuous.comp c1) (c.comp g1) (funext fun x => ((r2 _).1.trans (c3 x)).trans (congrFun p _).symm)
      fun x => Set.mem_of_eq_of_mem ((r2 _).1.trans (c3 x)) (mb Finset.subset_union_left _)).choose_spec.2 0 ((congrArg r c2).trans y.symm)) 1, ev, ← j]
    exact congrArg (re <| (σ 1).1 ·) (f g⁻¹ (.inr ((j ▸ s1 _ w' :).trans (JoinedAmongEmbeddings.sm ((s1 _ w).trans c4) g).symm)))
  let ψ u := ((E * d).map ι).eval u * re ((s u).1 z)
  have l1 u (n : u ∉ ι '' (S ∪ S' :)) : ∃ y, Tendsto ψ (𝓝[(Set.range ι)ᶜ] u) (𝓝 y) ∧ (u ∉ Set.range ι → y = ψ u) := (lo u n).elim fun G o => ⟨_, ((((E * d).map ι).continuousAt.mul o.1).mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_iff.2 (o.2.mono fun v a b => congrArg (_ * ·) (a b).symm)), fun a => congrArg (_ * ·) (o.2.self_of_nhds a).symm⟩
  have l2 u (n : u ∉ Set.range ι) : extendFrom (Set.range ι)ᶜ ψ u = ψ u := (l1 u fun ⟨c, o⟩ => n ⟨c, o.2⟩).elim fun y o => (extendFrom_eq (dn u) o.1).trans (o.2 n)
  obtain ⟨p, p1, p2⟩ := exists_polynomial_of_continuous_root (continuousOn_univ.1 (continuousOn_extendFrom (f := ψ) (fun u _ => dn u) fun u _ => by_contra fun n => (_root_.em _).elim (fun ⟨c, o, w⟩ => n ⟨0, squeeze_zero_norm' (a := fun v => ‖(E.map ι).eval v‖ *
    (∑ i ∈ Finset.range (q₁.map (mapRingHom ι)).natDegree, ‖((q₁.map (mapRingHom ι)).coeff i).eval v‖ + 1)) (eventually_nhdsWithin_iff.2 (.of_forall fun v b => by
      obtain ⟨φ, h, rfl, y⟩ := sg v b
      have := norm_root_le_sum_coeff_add_one₂ (m₁.map (mapRingHom ι)) ((dn_e φ h ..).trans ((congrArg φ q1).trans φ.map_zero))
      rw [← y, one_mul] at this
      simpa only [ψ, Polynomial.map_mul, eval_mul, mul_assoc, norm_mul (eval _ (E.map ι))] using mul_le_mul_of_nonneg_left this (norm_nonneg (eval (φ t) (E.map ι)))))
      ((Continuous.tendsto' (by fun_prop) u _ (by rw [← w, eval_map, eval₂_hom, ← hE, eval_prod, Finset.prod_eq_zero o] <;> simp)).mono_left nhdsWithin_le_nhds)⟩) fun o => n ((l1 u o).imp fun _ => And.left)))
    (m₂.map (mapRingHom ι)) (Set.countable_range ι) fun u n => by
      obtain ⟨φ, h, rfl, y⟩ := sg u n
      rw [l2 _ n, derivative_map, show ψ _ = _ from y _, dn_e φ h, dn_e φ h, q2, _root_.map_ne_zero]
      exact ⟨φ.map_zero, q3⟩
  let := ι.toAlgebra
  let := Polynomial.algebra k ℂ
  obtain ⟨p, rfl⟩ := (lifts_iff_coeff_lifts (f := ι) p).2 fun n => minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (isIntegral_iff_isIntegral_coeff.1 ⟨q, m₂, (eval_map ..).symm.trans p1⟩ n)))
  obtain ⟨u, n⟩ := dn.nonempty
  obtain ⟨φ, h, rfl, y⟩ := sg u n
  have mem a : aeval t a ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k t)
  rw [(eq_inv_mul_iff_mul_eq₀ fun r => tr ⟨_, mul_ne_zero e0 d0, r⟩).2 (φ.injective (a₂ := aeval t p) ((y _).symm.trans ((l2 _ n).symm.trans ((p2 _).trans (by rw [aeval_def, hom_eval₂, h]; exact eval_map ..)))))]
  exact mul_mem (inv_mem (mem _)) (mem _)
theorem dn_g {P Q : SphereValuedPlaces F ι} (m : JoinedAmongEmbeddings t P P) (m' : JoinedAmongEmbeddings t Q Q) {U : Set (F ≃ₐ[k⟮t⟯] F)} (o : IsOpen U) (u : 1 ∈ U) : ∃ g ∈ U, JoinedAmongEmbeddings t Q (g⁻¹ • P) := by
  have := ι.charZero
  have := isGalois_adjoin_simple_of_isAlgClosed (k := k) t
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o u
  obtain ⟨a, b, e⟩ := m.mem.1
  obtain ⟨R, r, e'⟩ := dn_s tr m' a b
  obtain ⟨g, rfl⟩ := (sphereValuedPlace_apply_eq_iff_exists_smul tr ..).1 (e'.trans e)
  let Γ : Subgroup (F ≃ₐ[k⟮t⟯] F) := ⟨⟨⟨{g | JoinedAmongEmbeddings t R (g • R)}, fun {a b} u v => u.trans (mul_smul a b R ▸ JoinedAmongEmbeddings.sm v a)⟩, r.symm.trans r⟩, fun {a} u => JoinedIn.symm (inv_smul_smul a R ▸ JoinedAmongEmbeddings.sm u a⁻¹ :)⟩
  obtain ⟨y, v, x, w, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 ((InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup ⊔ Γ, Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_left N.isOpen)⟩).le
    (show g ∈ _ from fun z => algEquiv_apply_eq_of_mem_adjoin g (dn_z tr (r.symm.trans r) N fun h q => z.2 ⟨h, q.elim Subgroup.mem_sup_left fun q => Subgroup.mem_sup_right (inv_mem_iff.1 q)⟩)))
  exact ⟨y, n v, r.trans (by rw [mul_smul, inv_smul_smul]; exact w)⟩
omit tr [Algebra.IsAlgebraic k⟮t⟯ F] [Pf (F ≃ₐ[k⟮t⟯] F)] [Countable k]
theorem dn_r [CharZero k] {C : IntermediateField k F} (c : Cv C ∅) : (∃ t ∈ C, Transcendental k t) ∧ ∀ t ∈ C, Transcendental k t → Algebra.IsAlgebraic k⟮t⟯ F ∧ Pf (F ≃ₐ[k⟮t⟯] F) ∧ ∃ r : Ge C →* F ≃ₐ[k⟮t⟯] F, IsOpenEmbedding r ∧ ∀ u z, r u z = u.1 z := by
  have := c.2.2.2.1
  refine ⟨by_contra fun n => ?_, fun t m tr => ?_⟩
  · have : Algebra.IsAlgebraic k C := ⟨fun z => isAlgebraic_iff.2 (by_contra fun o => n ⟨z, z.2, o⟩)⟩
    exact zero_ne_one (trdeg_eq_zero.symm.trans c.2.1)
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one ((AbsoluteGenusZero.N.trdeg_eq_of_isAlgebraic_intermediate C).symm.trans c.2.1) t tr
  have := isGalois_adjoin_simple_of_isAlgClosed (k := k) t
  have := compactSpace_Ge C
  obtain ⟨r, a, b⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (inclusion (adjoin_simple_le_iff.2 m)).toRingHom (.id F) fun _ => rfl
  obtain ⟨S, hS⟩ := c.1
  refine ⟨‹_›, {}, r.comp (Ge C).subtype, ⟨((a.comp continuous_subtype_val).isClosedEmbedding fun u v e => Subtype.ext (AlgEquiv.ext fun z => (b ..).symm.trans ((DFunLike.congr_fun e z).trans (b ..)))).isEmbedding,
    (r.comp (Ge C).subtype).range.isOpen_of_mem_nhds (g := 1) (((eventually_all_finset S).2 fun z _ => (CurveTowers.e1_gal z).eventually_eq 1).mono fun g o => ⟨⟨.ofRingEquiv (f := g) fun z => ?_, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩, AlgEquiv.ext (b _)⟩)⟩, fun u => b u.1⟩
  exact (adjoin_le_iff (T := ((g : F →+* F).eqLocusField (.id F)).toIntermediateField fun c => g.commutes (algebraMap k _ c))).2 o (hS.ge z.2)
theorem dn_holds : ComplexCurvesConnected := by
  intro k F _ _ _ _ _ _ ι C c
  have := ι.charZero
  obtain ⟨⟨t, m, tr⟩, h⟩ := dn_r c
  obtain ⟨_, _, r, o, e⟩ := h t m tr
  refine ⟨?_, fun P Q U a b => ?_⟩
  · obtain ⟨u, n⟩ := ((Set.countable_range ι).dense_compl ℝ).nonempty
    obtain ⟨P, e⟩ := surjective_sphereValuedPlace_apply (ι := ι) tr u
    exact (sphereValuedPlace_eq_embedding_of_not_mem_range ⟨u, n, e.symm⟩).elim fun φ h => ⟨φ, .refl ⟨φ, rfl, h.1⟩⟩
  obtain ⟨φ, rfl, h⟩ := a.mem.1
  obtain ⟨ψ, rfl, h'⟩ := b.mem.1
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := dn_g tr ((dn_j tr h h).1 a) ((dn_j tr h' h').1 b) (o.isOpenMap _ U.isOpen) ⟨1, U.one_mem, r.map_one⟩
  exact ⟨u, v, funext (e u) ▸ (dn_j tr (ψ := φ.comp (r u)) h' (h ▸ RingHom.ext fun c => congrArg φ ((r u).commutes (algebraMap k _ c)))).2 w⟩
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
