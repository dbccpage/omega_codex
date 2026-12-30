import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G Module
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {ρ : Qb p → k}
  {d : Derivation k E E} {r : F → E}
variable (v L') in
def givesDistinctAbsValues (R : Finset (F ≃ₐ[L] F)) : Prop := ∀ σ ∈ R, ∀ τ ∈ R, (∀ b ∈ L', v (σ b) = v (τ b)) → σ = τ
theorem u2_rep {n : ℕ} (h : ∀ R : Finset (F ≃ₐ[L] F), givesDistinctAbsValues v L' R → R.card ≤ n) : ∃ R : Finset (F ≃ₐ[L] F), givesDistinctAbsValues v L' R ∧ 1 ∈ R ∧ ∀ σ : F ≃ₐ[L] F, ∃ τ ∈ R, ∀ b ∈ L', v (σ b) = v (τ b) := by
  classical
  by_contra o
  have : ∀ j, ∃ R : Finset (F ≃ₐ[L] F), givesDistinctAbsValues v L' R ∧ 1 ∈ R ∧ j ≤ R.card := fun j => by
    induction j with
    | zero => exact ⟨{1}, by simp [givesDistinctAbsValues], by simp⟩
    | succ j i =>
      obtain ⟨R, a, b, c⟩ := i
      obtain ⟨σ, s⟩ := not_forall.1 fun x => o ⟨R, a, b, x⟩
      refine ⟨insert σ R, fun x m y n e => ?_, Finset.mem_insert_of_mem b, by rw [Finset.card_insert_of_notMem fun m => s ⟨σ, m, fun _ _ => rfl⟩]; omega⟩
      rcases Finset.mem_insert.1 m with rfl | m' <;> rcases Finset.mem_insert.1 n with rfl | n'
      exacts [rfl, (s ⟨y, n', e⟩).elim, (s ⟨x, m', fun b k => (e b k).symm⟩).elim, a x m' y n' e]
  obtain ⟨R, a, -, c⟩ := this (n + 1)
  exact (h R a).not_gt c
theorem u2_c (σ : F ≃ₐ[L] F) (c : Qb p) : σ (algebraMap _ F c) = algebraMap _ F c := σ.commutes (algebraMap _ L c)
variable (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (st : ∀ σ : F ≃ₐ[L] F, ∀ a ∈ L', σ a ∈ L')
include vc st
theorem u2_ap {R : Finset (F ≃ₐ[L] F)} (I : givesDistinctAbsValues v L' R) (c : R → F) (m : ∀ σ, c σ ∈ L') : ∃ a ∈ L', ∀ σ : R, v (σ.1 a - c σ) < 1 := by
  have : Finite R := .of_fintype _
  let w : R → AbsoluteValue L' ℝ := fun σ => ⟨⟨fun b => v (σ.1 b), by simp⟩, fun _ => v.nonneg _, by simp, fun a b => by simpa using v.add_le _ _⟩
  have e : ∀ σ, w σ (algebraMap (Qb p) L' p) = (p : ℝ)⁻¹ := fun σ => (congrArg v (u2_c σ.1 _)).trans (by rw [vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p])
  have p1 : (p : ℝ)⁻¹ ≠ 1 := by simpa using hp.out.ne_one
  have p0 : 0 < (p : ℝ)⁻¹ := by simpa using hp.out.pos
  obtain ⟨a, h⟩ := Metric.denseRange_iff.1 (AbsoluteValue.denseRange_algebraMap_pi (v := w) (fun σ => ⟨_, (w σ).pos_iff.1 (e σ ▸ p0), e σ ▸ p1⟩) fun σ τ n o => by
    obtain ⟨t, -, x⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 o
    have y := congrFun x (algebraMap (Qb p) L' p)
    simp only [e] at y
    obtain rfl := (Real.rpow_right_inj p0 p1).1 (y.trans (Real.rpow_one _).symm)
    exact n (Subtype.ext (I _ σ.2 _ τ.2 fun b k => (Real.rpow_one _).symm.trans (congrFun x ⟨b, k⟩)))) (fun σ => .toAbs _ ⟨_, st σ.1.symm _ (m σ)⟩) 1 one_pos
  refine ⟨a, a.2, fun σ => ?_⟩
  have := (dist_pi_lt_iff one_pos).1 h σ
  rw [dist_eq_norm'] at this
  change v (σ.1 (a.1 - σ.1.symm (c σ))) < 1 at this
  simpa using this
variable (hv : IsNonarchimedean v) (h : IsResidueFieldOf v D L' ρ d r)
include hv h
omit vc st in
theorem u2_sum {I : Type} [Fintype I] {c b : I → F} (m : ∀ i, c i ∈ L' ∧ v (c i) ≤ 1) (n : ∀ i, b i ∈ L' ∧ v (b i) ≤ 1) : v (∑ i, c i * b i) ≤ 1 ∧ r (∑ i, c i * b i) = ∑ i, r (c i) * r (b i) := by
  have := map_sum (integerInfResidueHom hv h) (fun i => ⟨c i, m i⟩ * ⟨b i, n i⟩) Finset.univ
  simp only [map_mul] at this
  exact ⟨sum_mem (S := abvValuationSubring v hv) fun i _ => mul_mem (m i).2 (n i).2, (congrArg r (by simp)).trans this⟩
theorem card_values_mul_residueDegree_le_finrank (le : L ≤ L') [FiniteDimensional L (extendScalars le)] (S : IntermediateField k E) [FiniteDimensional S E] (s : ∀ a ∈ L, v a ≤ 1 → r a ∈ S) {R : Finset (F ≃ₐ[L] F)} (I : givesDistinctAbsValues v L' R) :
    R.card * finrank S E ≤ finrank L (extendScalars le) := by
  classical
  let t := finBasis S E
  choose b b1 b2 b3 using h.2.2
  choose a a1 a2 using fun j : R × Fin (finrank S E) => u2_ap vc st I (fun σ => b (if j.1 = σ then t j.2 else 0)) fun _ => b1 _
  have a3 : ∀ j (σ : R), v (σ.1 (a j)) ≤ 1 := fun j σ => sub_add_cancel (σ.1 (a j)) _ ▸ (hv _ _).trans (max_le (a2 j σ).le (b2 _))
  have := LinearIndependent.fintype_card_le_finrank (R := L) (b := fun j => (⟨a j, a1 j⟩ : extendScalars le)) (Fintype.linearIndependent_iff.2 fun g e j => by
    obtain ⟨i, -, x⟩ := Finset.exists_max_image Finset.univ (fun j => v (g j)) ⟨j, Finset.mem_univ j⟩
    by_contra n
    have g0 : 0 < v (g i) := (v.pos (by simpa using n)).trans_le (x j (Finset.mem_univ j))
    have l : ∀ j, v (g j / g i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one g0).2 (x j (Finset.mem_univ j))
    have y := (u2_sum hv h (c := fun j => g j / g i) (fun j => ⟨le (g j / g i).2, l j⟩) fun j => ⟨st _ _ (a1 j), a3 j i.1⟩).2
    have z : ∑ j, (g j).1 / (g i).1 * i.1.1 (a j) = 0 := by
      have := congrArg (fun z : extendScalars le => i.1.1 z.1 / (g i).1) e
      simpa [Finset.sum_div, Algebra.smul_def, div_mul_eq_mul_div, show ∀ c : L, i.1.1 c.1 = c from i.1.1.commutes] using this
    simp only [z, (u2_z h (zero_mem _) (by simp)).2 (by simp), fun j => ((u2_sub hv h (st _ _ (a1 j)) (a3 j i.1) (b1 _) (b2 _)).2 (a2 j i.1)).trans (b3 _), Fintype.sum_prod_type, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at y
    have := congrArg Subtype.val (Fintype.linearIndependent_iff.1 t.linearIndependent (fun j => ⟨_, s _ (g (i.1, j) / g i).2 (l _)⟩) y.symm i.2)
    have q := (u2_z h (le (g i / g i).2) (l i)).1 this
    simp [g0.ne'] at q)
  simpa using this
theorem u2_cnt (rc : IsConstantResidueMap ρ) {R : Finset (F ≃ₐ[L] F)} (fu : ∀ σ : F ≃ₐ[L] F, ∃ τ ∈ R, ∀ b ∈ L', v (σ b) = v (τ b)) {U : Submodule (Qb p) F} (uL : U ≤ L'.toSubmodule) {n : ℕ} {b : Fin n → U}
    (hb : ∀ i, (∀ σ : F ≃ₐ[L] F, v (σ (b i)) ≤ 1) ∧ ∀ c : _ → Qb p, ∃ σ : F ≃ₐ[L] F, ‖c i‖ ≤ v (σ (∑ j, c j • (b j).1))) (N : Submodule k E) [FiniteDimensional k N] (hN : ∀ i (σ : F ≃ₐ[L] F), r (σ (b i)) ∈ N) :
    n ≤ R.card * finrank k N ∧ (R.card * finrank k N ≤ n → ∀ z : R → N, ∃ a ∈ U, (∀ σ : F ≃ₐ[L] F, v (σ a) ≤ 1) ∧ ∀ σ : R, r (σ.1 a) = z σ) := by
  have : Finite R := .of_fintype _
  let Φ : Fin n → R → N := fun i σ => ⟨_, hN i σ⟩
  choose c c1 c2 using rc.2
  have e : ∀ (g : Fin n → k) (σ : F ≃ₐ[L] F), v (σ (∑ j, c (g j) • (b j).1)) ≤ 1 ∧ r (σ (∑ j, c (g j) • (b j).1)) = ∑ j, g j • r (σ (b j)) := fun g σ => by
    simpa only [map_sum, Algebra.smul_def, map_mul, u2_c, h.2.1 _ (c1 _), c2] using u2_sum hv h (fun j => ⟨L'.algebraMap_mem _, (vc _).trans_le (c1 (g j))⟩) fun j => ⟨st σ _ (uL (b j).2), (hb j).1 σ⟩
  have mU : ∀ g : Fin n → k, ∑ j, c (g j) • (b j).1 ∈ U := fun g => sum_mem fun j _ => U.smul_mem _ (b j).2
  have li : LinearIndependent k Φ := Fintype.linearIndependent_iff.2 fun g x i => by
    obtain ⟨σ, s⟩ := (hb i).2 fun j => c (g j)
    obtain ⟨τ, m, y⟩ := fu σ
    rw [← c2 (g i), (rc.1 _ _ (c1 _) (c1 0)).2.2]
    refine (s.trans_eq (y _ (uL (mU g)))).trans_lt ((u2_z h (st _ _ (uL (mU g))) (e g τ).1).1 ((e g τ).2.trans ?_))
    simpa [Φ] using congrArg Subtype.val (congrFun x ⟨τ, m⟩)
  have f : finrank k (R → N) = R.card * finrank k N := by simp [finrank_pi_fintype]
  have l := li.fintype_card_le_finrank
  rw [← f]
  refine ⟨by simpa using l, fun o z => ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ((li.span_eq_top_of_card_eq_finrank' (l.antisymm (by simpa using o))).ge (Submodule.mem_top (x := z)))
  exact ⟨_, mU g, fun σ => (e g σ).1, fun σ => (e g σ).2.trans (by simp [Φ])⟩
end
theorem isAlgebraic_intermediateField_of_le {k F : Type} [Field k] [Field F] [Algebra k F] {L L' : IntermediateField k F} (le : L ≤ L') [Algebra.IsAlgebraic L F] : Algebra.IsAlgebraic L' F :=
  ⟨fun a => ((Algebra.IsAlgebraic.isAlgebraic (R := L) a).isIntegral.map_of_comp_eq (inclusion le).toRingHom (RingHom.id F) (RingHom.ext fun _ => rfl)).isAlgebraic⟩
set_option maxHeartbeats 400000 in
theorem u2_of (rc : ReductionBasicStatement) (rf : ReductionExists) (hs : HS) (rk : RiemannRochWithForms) (pb : CurvePullbackStatement) (rd : ReductionDivisorsAndGenus) (u1 : U1) : U2 := by
  classical
  intro p hp F _ _ v D L p2 hv vc g x gn ga dx gd L' g' le gn' hg st'
  have st := fun σ => (st' σ).1
  obtain ⟨sm, u1⟩ := u1 p F v D L p2 hv vc g x gn ga dx gd L' g' le gn' hg st'
  obtain ⟨⟨k, _, ρ, hρ⟩, rc⟩ := rc p
  obtain ⟨_, _, -⟩ := rc k ρ hρ
  obtain ⟨Y, d, r, h⟩ := rf p F v D L p2 hv vc g x gn dx gd.1 k ρ hρ
  obtain ⟨T, d', r', h'⟩ := rf p F v D L' p2 hv vc g' x gn' dx sm k ρ hρ
  have xL := gd.1.1.1
  have vx : v x = 1 := le_antisymm gd.1.1.2.1 (by simpa [hp.out.ne_zero] using gd.1.1.2.2 0 (zero_mem _))
  have dY : d (r x) = 1 := by rw [(h.1 x xL x xL vx.le vx.le).2.2.2, dx]; exact map_one (integerInfResidueHom hv h)
  have dT : d' (r' x) = 1 := by rw [(h'.1 x (le xL) x (le xL) vx.le vx.le).2.2.2, dx]; exact map_one (integerInfResidueHom hv h')
  obtain ⟨K, hK⟩ := (hs p k Y d _ dY).2.1
  obtain ⟨K', hK'⟩ := (hs p k T d' _ dT).2.1
  obtain ⟨GY, s, -, rd⟩ := rd p F v D L p2 hv vc g x gn ga dx gd k ρ Y d r K hρ h hK
  obtain ⟨γ, GT⟩ := riemann (k := k) (F := T.F)
  lift γ to ℕ using isGenus_nonneg GT
  obtain ⟨i, hi⟩ := u2_lift hv h ((integerInfResidueHom hv h').comp (Subring.inclusion (inf_le_inf_right _ le))) fun a => (u2_z h' (le a.2.1) a.2.2).2
  obtain ⟨m, hm⟩ := (pb k Y T).1 ⟨i, fun c => by
    obtain ⟨c, l, rfl⟩ := hρ.2 c
    rw [← h.2.1 c l, ← h'.2.1 c l]; exact hi ⟨_, L.algebraMap_mem c, (vc c).trans_le l⟩⟩
  have mr : ∀ a ∈ L, v a ≤ 1 → m.ψ (r a) = r' a := fun a j l => hm ▸ hi ⟨a, j, l⟩
  obtain ⟨rh, rh'⟩ := riemannHurwitz_inequality_and_unramified_of_le pb m (fun a => by simpa [mr x xL vx.le, dT] using ((hs p k Y d _ dY).2.2.2.1 T.F).2 m.ψ d' a) hK hK'
  rw [u2_K hs rk p dY hK GY, u2_K hs rk p dT hK' GT] at rh rh'
  obtain ⟨_, _, _, -⟩ := gn
  obtain ⟨_, _, _, rfl⟩ := gn'
  obtain ⟨M, hM⟩ := (pb _ ⟨L⟩ ⟨L'⟩).1 (inclusion le)
  obtain ⟨n0, pM⟩ := deg_poleDivisor_map_eq_degree_mul pb M
  obtain ⟨f0, pm⟩ := deg_poleDivisor_map_eq_degree_mul pb m
  have dg : M.dg = relfinrank L L' := by
    rw [CurveMapWithPlaces.dg, hM, show (inclusion le).fieldRange = L.comap L'.val from SetLike.ext fun a => ⟨by rintro ⟨a, rfl⟩; exact a.2, fun j => AlgHom.mem_fieldRange.2 ⟨⟨_, j⟩, rfl⟩⟩]
    exact (finrank_comap _ _).trans (by rw [fieldRange_val])
  rw [dg, hM] at pM
  rw [dg, relfinrank_eq_finrank_of_le le] at n0
  have := finite_of_finrank_pos (Nat.pos_of_ne_zero n0)
  have := finite_of_finrank_pos (Nat.pos_of_ne_zero f0)
  have fi := fun R => card_values_mul_residueDegree_le_finrank vc st hv h' le m.ψ.fieldRange (fun a j l => ⟨_, mr a j l⟩) (R := R)
  rw [← relfinrank_eq_finrank_of_le le] at fi
  obtain ⟨R, I, R1, fu⟩ := u2_rep fun R I => (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero f0)).trans (fi R I)
  have R0 : (0 : ℤ) < R.card := by exact_mod_cast Finset.card_pos.2 ⟨_, R1⟩
  have key : ∀ y, y = x ∨ y = x⁻¹ → 2 * γ - 2 ≤ m.dg * (2 * (g : ℤ) - 2) ∧ ∀ᶠ j : ℕ in Filter.atTop, ∀ z : R → RiemannRochSubmodule₅ ((j : ℤ) • poleDivisor₄ (r' y)), ∃ a ∈ ModelChart L' y, (∀ σ : F ≃ₐ[L] F, v (σ a) ≤ 1) ∧ ∀ σ : R, r' (σ.1 a) = z σ := fun y e => by
    have ⟨yL, vy, dy, e'⟩ : y ∈ L ∧ v y = 1 ∧ d (r y) ≠ 0 ∧ (y⁻¹ = x ∨ y⁻¹ = x⁻¹) := by
      rcases e with rfl | rfl
      · simp [*]
      · simp [u2_inv hv h xL vx, d.leibniz_inv, (u2_div h xL vx.le xL vx).1, *]
    have y0 : y ≠ 0 := by rintro rfl; simp at vy
    have ch : ∀ y (yL : y ∈ L), v y = 1 → y = x ∨ y = x⁻¹ → ∀ a : L', (∀ V : Place (Qb p) L', ⟨y, le yL⟩ ∈ V.1 → a ∈ V.1) → (∀ σ : F ≃ₐ[L] F, v (σ a) ≤ 1) →
        a.1 ∈ ModelChart L' y ∧ ∀ (σ : F ≃ₐ[L] F) (τ : Place k T.F), r' y ∈ τ.1 → r' (σ a) ∈ τ.1 := fun y yL vy e a j b => by
      have c := isIntegral_integralPolynomialRing_of_abs_conj_le_one hv yL (gd.2.1 y e) (fun W w o => by_contra fun n => n (j ⟨W.comap L'.val, w, fun t => n (t.ge (show a ∈ _ from trivial))⟩ o)) b
      refine ⟨⟨a.2, c⟩, fun σ τ o => ?_⟩
      obtain ⟨W, P, w⟩ := u2_up hv h' vc τ
      exact (w _ (st σ _ a.2) (b σ)).1 (mem_valuationSubring_of_isIntegral_integralPolynomialRing (W.comap (σ : F →+* F)) (fun c l => show σ _ ∈ W from (u2_c σ c).symm ▸ P.2.2.1 c l)
        (show σ y ∈ W from (show σ y = y from σ.commutes ⟨y, yL⟩).symm ▸ (w y (le yL) vy.le).2 o) c)
    have c2 : ∀ (j : ℕ), ∀ a ∈ (RiemannRochSubmodule₅ ((j : ℤ) • poleDivisor₄ (k := Qb p) (Y := ⟨L'⟩) ⟨y, le yL⟩)).map L'.val.toLinearMap, (∀ σ : F ≃ₐ[L] F, v (σ a) ≤ 1) → a ∈ ModelChart L' y ∧ ∀ σ : F ≃ₐ[L] F, r' (σ a) ∈ RiemannRochSubmodule₅ ((j : ℤ) • poleDivisor₄ (r' y)) := by
      rintro j _ ⟨a, o, rfl⟩ b
      replace o := (mem_riemannRochSpace_smul_poleDivisor_iff (Y := ⟨L'⟩) (fun t => y0 (congrArg Subtype.val t)) j a).1 o
      have q : ∀ σ : F ≃ₐ[L] F, σ (a / ⟨y, le yL⟩ ^ j : L') = σ a / y ^ j := fun σ => by simp [show σ y = y from σ.commutes ⟨y, yL⟩]
      have a1 := ch y yL vy e a (fun V => (o V).1) b
      have a2 := (ch _ (inv_mem yL) (by simp [vy]) e' _ (fun V => (o V).2) fun σ => by rw [q]; simpa [vy] using b σ).2
      refine ⟨a1.1, fun σ => (mem_riemannRochSpace_smul_poleDivisor_iff (u2_div h' (le yL) vy.le (le yL) vy).1 j _).2 fun τ => ⟨a1.2 σ τ, fun t => ?_⟩⟩
      have := a2 σ τ (by rwa [u2_inv hv h' (le yL) vy])
      rwa [q, (u2_div h' (st σ _ a.2) (b σ) (pow_mem (le yL) j) (by simp [vy])).2, show r' (y ^ j) = r' y ^ j from map_pow (integerInfResidueHom hv h') ⟨y, le yL, vy.le⟩ j] at this
    have MN : deg (poleDivisor₄ (r y)) ≤ deg (poleDivisor₄ (k := Qb p) (Y := ⟨L⟩) ⟨y, yL⟩) := by
      refine (deg_mono (E := (poleDivisor₄ (k := Qb p) (Y := ⟨L⟩) ⟨y, yL⟩).mapDomain s) (sup_le ?_ (Finsupp.mapDomain_zero.ge.trans (Finsupp.mapDomain_mono le_sup_right)))).trans_eq (Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl)
      refine le_trans (fun V => ?_) (Finsupp.mapDomain_mono le_sup_left)
      rw [(rd _).1 ⟨y⁻¹, inv_mem yL⟩ (by simp [vy]) (fun U => (ord_inv U _).symm) V, u2_inv hv h yL vy, ord_inv]; rfl
    have M1 := u2_pos dy
    have dP := pm (r y)
    rw [mr y yL vy.le] at dP
    have c3 : ∀ᶠ j : ℕ in Filter.atTop, ∃ l : ℤ, j * (relfinrank L L' * deg (poleDivisor₄ (k := Qb p) (Y := ⟨L⟩) ⟨y, yL⟩)) + (1 - AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) L') ≤ l ∧ l ≤ R.card * (j * (m.dg * deg (poleDivisor₄ (r y))) + (1 - γ)) ∧
        (R.card * (j * (m.dg * deg (poleDivisor₄ (r y))) + (1 - γ)) ≤ l → ∀ z : R → RiemannRochSubmodule₅ ((j : ℤ) • poleDivisor₄ (r' y)), ∃ a ∈ ModelChart L' y, (∀ σ : F ≃ₐ[L] F, v (σ a) ≤ 1) ∧ ∀ σ : R, r' (σ.1 a) = z σ) := (Filter.eventually_ge_atTop (2 * γ)).mono fun j l => by
      have := finiteDimensional_riemannRochSpace₂ ((j : ℤ) • poleDivisor₄ (r' y))
      have := finiteDimensional_riemannRochSpace₂ ((j : ℤ) • poleDivisor₄ (k := Qb p) (Y := ⟨L'⟩) ⟨y, le yL⟩)
      have uL : (RiemannRochSubmodule₅ ((j : ℤ) • poleDivisor₄ (k := Qb p) (Y := ⟨L'⟩) ⟨y, le yL⟩)).map L'.val.toLinearMap ≤ L'.toSubmodule := by rintro _ ⟨a, -, rfl⟩; exact a.2
      obtain ⟨b, hb⟩ := u1 _ uL inferInstance
      obtain ⟨n1, n2⟩ := u2_cnt vc st hv h' hρ fu uL hb _ fun i => (c2 j _ (b i).2 (hb i).1).2
      have q := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (k := Qb p) (F := L')).1 ((j : ℤ) • poleDivisor₄ (k := Qb p) (Y := ⟨L'⟩) ⟨y, le yL⟩)
      rw [riemannRochDim_eq_finrank, (Submodule.equivMapOfInjective L'.val.toLinearMap Subtype.val_injective _).finrank_eq, deg_smul, add_sub_assoc] at q
      have w := riemannRoch_of_two_mul_genus_sub_one_le_deg GT (D := (j : ℤ) • poleDivisor₄ (r' y)) (by
        have : 1 * 1 ≤ m.dg * deg (poleDivisor₄ (r y)) := mul_le_mul (by omega) M1 zero_le_one (by omega)
        rw [deg_smul, dP]; nlinarith)
      rw [deg_smul, dP, add_sub_assoc, riemannRochDim_eq_finrank] at w
      rw [← w, ← pM]
      exact ⟨_, q, by exact_mod_cast n1, fun o z => (n2 (by exact_mod_cast o) z).imp fun a c => ⟨(c2 j a c.1 c.2.1).1, c.2⟩⟩
    obtain ⟨e1, e2⟩ := u2_num (c3.mono fun j ⟨l, a, b, _⟩ => a.trans b) (by exact_mod_cast fi R I) (by positivity) M1 MN
    rw [e2] at c3
    rw [← e1] at hg
    obtain ⟨j, l, a, b, -⟩ := c3.exists
    exact ⟨le_of_mul_le_mul_left (by nlinarith) R0, c3.mono fun j ⟨l, a, _, c⟩ => c (le_trans (by nlinarith) a)⟩
  refine ⟨fun W t P u => ?_, fun y e a aL o => ?_⟩
  · have : Algebra.IsAlgebraic L' F := isAlgebraic_intermediateField_of_le le
    obtain ⟨τ, O⟩ := u2_dn hv h' hρ P
    obtain ⟨a, b, c⟩ := (uniformizer_iff_isUnif_residue hv h (V := m.π τ) ⟨P, fun a j l => by rw [O.2 a (le j) l, ← m.ov, mr a j l]⟩ (exists_isUnif_thm _)).1 u
    exact (uniformizer_iff_isUnif_residue hv h' O (exists_isUnif_thm _)).2 ⟨le a, b, mr t a b.le ▸ rh' (key x (.inl rfl)).1 τ _ c⟩
  have ⟨yL, vy, dy⟩ : y ∈ L' ∧ v y = 1 ∧ d' (r' y)⁻¹ ≠ 0 := by
    rcases e with rfl | rfl
    · simp [le xL, d'.leibniz_inv, (u2_div h' (le xL) vx.le (le xL) vx).1, *]
    · simp [u2_inv hv h' (le xL) vx, le xL, *]
  have q : ∀ τ : Place k T.F, r' y ∈ τ.1 → v a ≤ 1 ∧ r' a ∈ τ.1 := fun τ t => by
    obtain ⟨W, P, w⟩ := u2_up hv h' vc τ
    have := o W P ((w y yL vy.le).2 t)
    exact ⟨P.1 a this, (w a aL (P.1 a this)).1 this⟩
  have va : v a ≤ 1 := by
    by_contra n
    obtain ⟨c, t⟩ := const_of_regular (k := k) (f := (r' y)⁻¹) fun τ => (mem_iff_ord _ _).1 ((τ.1.mem_or_inv_mem _).resolve_left fun t => n (q τ t).1)
    simp [t] at dy
  obtain ⟨j, j1, j2⟩ := ((key y e).2.and (Filter.eventually_ge_atTop (deg (poleDivisor₄ (r' a))).toNat)).exists
  obtain ⟨b, b1, b2, b3⟩ := j1 (Pi.single ⟨1, R1⟩ ⟨_, u2_big (fun τ t => (q τ t).2) (by omega)⟩)
  refine ⟨b, b1, (u2_sub hv h' b1.1 (b2 1) aL va).1 (by simpa using b3 ⟨1, R1⟩), fun σ => ?_⟩
  obtain ⟨τ, t, w⟩ := fu σ
  obtain rfl | n := eq_or_ne τ 1
  · exact .inl w
  · exact .inr (w b b1.1 ▸ (u2_z h' (st τ b b1.1) (b2 τ)).1 (by simpa [n] using b3 ⟨τ, t⟩))
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
