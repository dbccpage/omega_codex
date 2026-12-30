import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.FormsOnLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.F
open ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {t : U →* ℂ_[p]} {k : MulAut Y.Q} (cO : IsOpenCharacteristicSubgroup O)
include cO
theorem lg_indicator (c : Continuous k) (f : Y.Q → ℂ_[p]) : lg k (Set.indicator O f) = Set.indicator O (lg k f) := funext fun y => by
  have e := fun n => (Ke_of_Cr cO (continuous_coe_pow c n)).2 y
  by_cases m : y ∈ O
  · rw [Set.indicator_of_mem m]
    exact congrArg (limUnder atTop) (funext fun n => by rw [Set.indicator_of_mem m, Set.indicator_of_mem ((e _).2 m)])
  · rw [Set.indicator_of_notMem m]
    exact Tendsto.limUnder_eq (tendsto_const_nhds.congr fun n => by rw [Set.indicator_of_notMem m, Set.indicator_of_notMem (mt (e _).1 m), sub_self, mul_zero])
theorem exists_coboundary_of_vanish (t1 : t ≠ 1) {c} (m : c ∈ ContinuousTwistedCocycles t) (z : ∀ y : U, y.1 ∈ O → c y = 0) : ∃ β : ℂ_[p], ∀ y, c y = β * (t y - 1) := by
  have a := (continuous_and_map_mul_of_mem_cocycles m).2
  have := normal_of_Cr cO
  have i : O.index ≠ 0 := (Y.pro ⟨O, cO.1⟩).elim fun e h => h.trans_ne (pow_ne_zero _ hp.out.ne_zero)
  have b : ∀ y, t y = 1 → c y = 0 := fun y o => by
    have : ∀ n : ℕ, c (y ^ n) = n * c y := fun n => n.rec (by simpa using z 1 (one_mem O)) fun n q => by rw [pow_succ', a, o, q]; push_cast; ring
    exact (mul_eq_zero.1 ((this _).symm.trans (z _ (O.pow_index_mem y.1)))).resolve_left (Nat.cast_ne_zero.2 i)
  obtain ⟨u, n⟩ := not_forall.1 (mt (DFunLike.ext t 1) t1)
  refine ⟨c u / (t u - 1), fun y => ?_⟩
  have w : t (y * u * (u * y)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (t y), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have := a (y * u * (u * y)⁻¹) (u * y)
  rw [inv_mul_cancel_right, b _ w, w, a, a] at this
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 (show t u ≠ 1 from n))]
  linear_combination -this
variable (t) in
def rootOfUnityMultiplierSubgroup (φ : Y.Q → ℂ_[p]) (N : ℕ) : Subgroup (MulAut Y.Q) where
  carrier := {k | (Continuous k ∧ (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ y z : U, z.1 = k y → t z = t y) ∧ ∃ α : ℂ_[p], α ^ p ^ N = 1 ∧ ∀ y ∈ O, φ (k y) = α * φ y}
  one_mem' := ⟨⟨continuous_id, fun _ => .rfl, fun _ _ e => congrArg t (Subtype.ext e)⟩, 1, by simp, by simp⟩
  mul_mem' := fun {a b} ⟨⟨a1, a2, a3⟩, α, a4, a5⟩ ⟨⟨b1, b2, b3⟩, β, b4, b5⟩ => ⟨⟨a1.comp b1, fun y => (a2 _).trans (b2 y), fun y z e => (a3 ⟨_, (b2 y).2 y.2⟩ z e).trans (b3 y _ rfl)⟩, α * β,
    by rw [mul_pow, a4, b4, one_mul], fun y m => (a5 _ (cO.2 b b1 y m)).trans (by rw [b5 y m, mul_assoc])⟩
  inv_mem' := fun {a} ⟨⟨a1, a2, a3⟩, α, a4, a5⟩ => ⟨⟨continuous_inv_mulAut_of_t2 a1, fun y => by rw [← a2]; simp, fun y z e => (a3 z y (by simp [e])).symm⟩, α⁻¹, by rw [inv_pow, a4, inv_one], fun y m => by
    rw [eq_inv_mul_iff_mul_eq₀ (by rintro rfl; simp [hp.out.ne_zero] at a4), ← a5 _ (cO.2 _ (continuous_inv_mulAut_of_t2 a1) y m)]; simp⟩
theorem lg_mem_Bc_of_rootOfUnityMultiplier (t1 : t ≠ 1) {φ N} (x : φ ∈ adX t) (m : k ∈ rootOfUnityMultiplierSubgroup t cO φ N) : lg k φ ∘ Subtype.val ∈ TwistedCoboundaries t := by
  obtain ⟨α, a1, a2⟩ := m.2
  obtain ⟨b1, b2, b3⟩ := (pow_mem m (p ^ N)).1
  have a3 : ∀ n, ∀ y ∈ O, φ ((k ^ n) y) = α ^ n * φ y := fun n => n.rec (by simp) fun n q y o => by
    rw [pow_succ, MulAut.mul_apply, q _ (cO.2 k m.1.1 y o), a2 y o, pow_succ, mul_assoc]
  obtain ⟨β, h⟩ := exists_coboundary_of_vanish cO t1 (c := fun y => φ ((k ^ p ^ N) y) - φ y) (Submodule.subset_span ⟨((x.1.comp b1).sub x.1).comp continuous_subtype_val, fun u v => by
    have := x.2.2 ⟨_, (b2 u).2 u.2⟩ ⟨_, (b2 v).2 v.2⟩
    rw [b3 u _ rfl] at this
    simp only [Subgroup.coe_mul, map_mul, this, x.2.2]; ring⟩) fun y o => by rw [a3 _ _ o, a1, one_mul, sub_self]
  have e : ∀ j : ℕ, ∀ y : U, φ (((k ^ p ^ N) ^ j) y) - φ y = j * β * (t y - 1) := fun j => j.rec (by simp) fun j q y => by
    have := q ⟨_, (b2 y).2 y.2⟩
    rw [b3 y _ rfl] at this
    rw [pow_succ, MulAut.mul_apply]; push_cast
    linear_combination this + h y
  refine Submodule.mem_span_singleton.2 ⟨((p : ℂ_[p]) ^ N)⁻¹ * β, funext fun y => (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n l => ?_))).symm⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  have := prime_cast_padicComplex_ne_zero₂ (p := p)
  simp only [pow_add, pow_mul, e, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp
omit hp cO in
theorem weight_mem_or_coboundary (ul : OneRootOnLine) : ForallGeneratorLines fun p _ Y S s e U D x => OnlyWeightsMoveOnAllLayers S s e {0, 1, 2} → ∀ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ D ⊔ U.map MulAut.conj) → ∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → (∀ y : U, x y = 0 → t y = 1) → ∀ c ∈ ContinuousTwistedCocycles t, ∀ c₀ c₁,
    c₀ = Function.extend Subtype.val c (0 : Y.Q → ℂ_[p]) → c₁ = lw d c₀ ∘ Subtype.val → ∀ γ, F.HasGeneralizedWeight s (γ * e) c₀ → γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ c₁ ∈ TwistedCoboundaries t := by
  intro p hp Y S s e ϕ U D x x' h1 h2 cU h4 ug h6 h7 h8 h9 h10 h11 h12 mv d sd t ch t1 tx c mc φ _ e0 e1 γ ⟨r, gw⟩
  replace ul := ul p Y S s e ϕ U D x x' h1 h2 cU h4 ug h6 h7 h8 h9 h10 h11 h12
  subst e1
  rw [← or_assoc, ← or_assoc]
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨O, cO, kO⟩ := le_ker cU.1 (exists_characteristic_le_of_isProPSurfaceGroup (proP_surfaceGroup Y) Y.sf) ch
  have := normal_of_Cr cO
  obtain ⟨N, i⟩ := Y.pro ⟨O, cO.1⟩
  have tq : ∀ u, t u ^ p ^ N = 1 := fun u => by rw [← map_pow, ← i]; exact (kO _ (O.pow_index_mem u.1)).2
  have tO : ∀ y : U, y.1 ∈ O → t y = 1 := fun y m => (kO y m).2
  have X : φ ∈ adX t := e0 ▸ ad_ex cU.1 mc
  have φc : ∀ y : U, φ y = c y := fun y => e0 ▸ ad_e1 c y
  have z : ∀ k ∈ S, lg k (Set.indicator O φ) = 0 := fun k m => by_contra fun o => by
    obtain ⟨a, a1, a2⟩ := mv O cO k m _ _ ⟨X.1.indicator (by simp [IsClopen.frontier_eq ⟨O.isClosed_of_isOpen cO.1, cO.1⟩]), fun y => (Set.indicator_of_notMem · φ), fun y a z b => by
      rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (mul_mem a b)]
      exact (X.2.2 ⟨y, (kO y a).1⟩ ⟨z, (kO z b).1⟩).trans (by rw [tO _ a, one_mul])⟩ ⟨r, ((Function.Semiconj.iterate_right (f := Set.indicator (O : Set Y.Q)) (fun f => by
        rw [Set.indicator_sub', lg_indicator cO h1.1]; congr 1; exact Set.indicator_const_smul _ (γ * e) f) r φ).symm.trans ((congrArg _ gw).trans (Set.indicator_zero' _)))⟩ o
    obtain rfl := mul_right_cancel₀ (show e ≠ 0 by rintro rfl; simp at h2) a2
    rcases a1 with rfl | rfl | rfl <;> simp at n
  have b : ∀ k ∈ D, Continuous k ∧ (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ y z : U, z.1 = k y → t z = t y := fun k m => ⟨(h6 k m).1, (Ke_of_Cr cU (h6 k m).1).2, fun y z q => by
    have : x' z = x' y := by rw [h8, q]; exact congrArg (algebraMap ℚ_[p] ℂ_[p]) (congrFun (h12 k m) y)
    have w := h9.2.2 _ (z * y⁻¹).2 _ y.2
    rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right, this, right_eq_add] at w
    rw [← inv_mul_cancel_right z y, map_mul, tx _ w, one_mul]⟩
  have g1 : S ∩ D ⊆ rootOfUnityMultiplierSubgroup t cO φ N := fun k ⟨m, m'⟩ => by
    obtain ⟨b1, b2, b3⟩ := b k m'
    let κ : U → U := fun y => ⟨k y, (b2 y).2 y.2⟩
    let R : Module.End ℂ_[p] (ContinuousTwistedCocycles t) := (LinearMap.funLeft _ _ κ).restrict fun f o => Submodule.subset_span ⟨(continuous_and_map_mul_of_mem_cocycles o).1.comp ((b1.comp continuous_subtype_val).subtype_mk _), fun u v =>
      (congrArg f (Subtype.ext (map_mul k u.1 v.1))).trans (((continuous_and_map_mul_of_mem_cocycles o).2 (κ u) (κ v)).trans (by rw [b3 u _ rfl]; rfl))⟩
    let A : Module.End ℂ_[p] (IR.TwistedFirstCohomology t) := Submodule.mapQ _ _ R fun f o => (Submodule.mem_span_singleton.1 o).elim fun a q => Submodule.mem_span_singleton.2 ⟨a, funext fun y =>
      Eq.trans (by simp [b3 y (κ y) rfl]) (congrFun q (κ y))⟩
    obtain ⟨u, hu⟩ := ul k m'
    have u0 : t u ≠ 0 := fun o => by simpa [o, hp.out.ne_zero] using tq u
    obtain ⟨j, hj⟩ := ((hu κ t A (fun _ => rfl) (IsLocallyConstant.continuous ch) tx fun f => ⟨R f, rfl, rfl⟩).resolve_left t1).smul (t u)⁻¹
    rw [smul_sub, inv_smul_smul₀ u0] at hj
    let v : IR.TwistedFirstCohomology t := Submodule.Quotient.mk ⟨c, mc⟩
    have ev : ∀ y : U, y.1 ∈ O → ∃ E : IR.TwistedFirstCohomology t →ₗ[ℂ_[p]] ℂ_[p], ∀ f, E (Submodule.Quotient.mk f) = f.1 y := fun y o => ⟨Submodule.liftQ _ ((LinearMap.proj y).comp (Submodule.subtype _)) fun f q =>
      (Submodule.mem_span_singleton.1 q).elim fun a q => (congrFun q y).symm.trans (by simp [tO y o]), fun _ => rfl⟩
    have pw : ∀ n : ℕ, ∃ f, (A ^ n) v = Submodule.Quotient.mk f ∧ ∀ y, f.1 y = φ ((k ^ n) y) := fun n => n.rec ⟨_, rfl, fun y => (φc y).symm⟩ fun n ⟨f, q, q'⟩ =>
      ⟨R f, by rw [pow_succ', Module.End.mul_apply, q]; rfl, fun y => (q' (κ y)).trans (by rw [pow_succ]; rfl)⟩
    have f0 : ((t u)⁻¹ • A - 1) v = 0 := t4_fix (K := ℂ_[p]) hj (LinearMap.ker (LinearMap.toSpanSingleton (Module.End ℂ_[p] (IR.TwistedFirstCohomology t)) _ v)) (by
      show unipotentLog₂ p j ((t u)⁻¹ • A) v = 0
      obtain ⟨f, q⟩ := Submodule.Quotient.mk_surjective _ (unipotentLog₂ p j ((t u)⁻¹ • A) v)
      rw [← q, Submodule.Quotient.mk_eq_zero]
      refine Submodule.mem_span_singleton.2 ((exists_coboundary_of_vanish cO t1 f.2 fun y o => ?_).imp fun β h => funext fun y => (h y).symm)
      obtain ⟨E, hE⟩ := ev y o
      have := congrFun (z k m) y
      rw [lg_indicator cO b1, Set.indicator_of_mem o] at this
      rw [← hE, q]
      refine Eq.trans (Tendsto.limUnder_eq ?_).symm this
      simp only [unipotentLog₂, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
      refine (tendsto_finsetSum _ fun i _ => (tendsto_inv_pow_mul_choose_prime_pow i).mul_const _).congr' ((eventually_ge_atTop N).mono fun n l => ?_)
      obtain ⟨g, q1, q2⟩ := pw (p ^ n)
      have := congrArg (fun B => E (B v)) (pow_sub_one_eq_sum_choose_smul (p := p) hj (p ^ n))
      simp only [_root_.smul_pow, inv_pow, show t u ^ p ^ n = 1 by rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, tq, one_pow], inv_one, one_smul, LinearMap.sub_apply, map_sub, q1, Module.End.one_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul] at this
      simp only [mul_assoc, ← Finset.mul_sum, ← this, hE, q2, v, φc])
    refine ⟨⟨b1, b2, b3⟩, t u, tq u, fun y o => ?_⟩
    obtain ⟨E, hE⟩ := ev ⟨y, (kO y o).1⟩ o
    have := congrArg E ((inv_smul_eq_iff₀ u0).1 (sub_eq_zero.1 f0))
    exact (φc (κ ⟨y, _⟩)).trans (((hE (R _)).symm.trans this).trans (by rw [map_smul]; exact congrArg _ ((hE _).trans (φc _).symm)))
  have g2 : D ≤ rootOfUnityMultiplierSubgroup t cO φ N := fun k m => ⟨b k m, by
    by_contra! o
    choose! y y1 y2 using o
    obtain ⟨W, cW, w⟩ := exists_Cr_subset_of_isOpen Y (W := ⋂ α ∈ Polynomial.nthRootsFinset (p ^ N) (1 : ℂ_[p]), {n | φ (k (y α) * n) ≠ α * φ (y α)})
      (isOpen_biInter_finset fun α _ => isOpen_ne_fun (X.1.comp (continuous_const_mul _)) continuous_const)
      (Set.mem_iInter₂.2 fun α a => by simpa using y2 α ((Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos N) _).1 a))
    obtain ⟨k', m', q⟩ := ug.2.2.2.2 k m ⟨W, cW.1⟩
    obtain ⟨-, α, a1, a2⟩ := (Subgroup.closure_le _).2 g1 m'
    exact Set.mem_iInter₂.1 (w (q (y α))) α ((Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos N) _).2 a1) (by simpa using a2 _ (y1 α a1))⟩
  have g3 : U.map MulAut.conj ≤ rootOfUnityMultiplierSubgroup t cO φ N := by
    rintro _ ⟨u, m, rfl⟩
    have w : ∀ y : U, t (⟨u, m⟩ * y * (⟨u, m⟩ : U)⁻¹) = t y := fun y => by rw [map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]
    refine ⟨⟨(hasMultiplier_conj_one u).1, (Ke_of_Cr cU (hasMultiplier_conj_one u).1).2, fun y z q => (congrArg t (Subtype.ext q)).trans (w y)⟩, t ⟨u, m⟩, tq _, fun y o => ?_⟩
    have a := X.2.2 (⟨u, m⟩ * ⟨y, (kO y o).1⟩ * (⟨u, m⟩ : U)⁻¹) ⟨u, m⟩
    have a' := X.2.2 ⟨u, m⟩ ⟨y, (kO y o).1⟩
    rw [w, tO _ o] at a
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right] at a a'
    rw [MulAut.conj_apply]
    linear_combination a' - a
  rw [show lw d φ ∘ Subtype.val = ∑ k ∈ d.support, d k • (lg k φ ∘ Subtype.val : U → _) from funext fun y => by simp [lw, Finsupp.sum]]
  exact sum_mem fun k m => Submodule.smul_mem _ _ (lg_mem_Bc_of_rootOfUnityMultiplier cO t1 X (sup_le g2 g3 (sd k m)))
end ProPGrothendieck.SO.F
