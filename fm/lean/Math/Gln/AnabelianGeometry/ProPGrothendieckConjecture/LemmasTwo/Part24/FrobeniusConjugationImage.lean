import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.FrobeniusLiftMain

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Polynomial ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer Multiplicative
open ProPGrothendieck.MarkedExtensions₂ (FrobeniusGroupData₂ WK IsFrobeniusOffSet)
open ProPGrothendieck.MarkedExtensions₂.B (kf_gal mem_fixingSubgroup_isOfFinOrder_iff commutator_mem_fixingSubgroup_isOfFinOrder isClosed_fixingSubgroup_isOfFinOrder cy_eq_of_map_isOfFinOrder_eq_pow)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap gaussPoints_holds gaussPoint_valuation_algebraMap_lt_one_iff)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] (q : ℕ) (a : (B →ₜ* Multiplicative (PadicAlgCl p)) × PadicAlgCl p)
def pwR (y z : B) : Prop := (a.1 y).toAdd = a.2 * (a.1 z).toAdd
variable (p) in
def eigenvalueNormBound₃ (Γ : Subgroup B) : Prop := ∀ y ∈ Γ, a.1 y ≠ 1 → ∀ ι : PadicAlgCl p →+* ℂ, ‖ι a.2‖ ^ 2 * q ≤ 1
end
theorem rootsOfUnity_eq_of_valuation_sub_lt_one {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {N : ℕ} (n : v N = 1) {a b : k} (x : a ^ N = 1) (y : b ^ N = 1) (h : v (a - b) < 1) : a = b := by_contra fun o => by
  have N0 : N ≠ 0 := fun e => by simp [e] at n
  have u : ∀ {a : k}, a ^ N = 1 → v a = 1 := fun e => (pow_eq_one_iff_left N0).1 (by rw [← map_pow, e, map_one])
  have b0 : b ≠ 0 := fun e => by simpa [e] using u y
  refine n.not_lt (lt_of_eq_of_lt (congrArg v (show _ = ∑ i ∈ Finset.range N, (1 - (a / b) ^ i) by rw [Finset.sum_sub_distrib, geom_sum_eq (mt (div_eq_one_iff_eq b0).1 o), div_pow, x, y]; simp)) (v.map_sum_lt one_ne_zero fun i _ => ?_))
  rw [← mul_neg_geom_sum, map_mul, one_sub_div b0, map_div₀, u y, div_one, v.map_sub_swap]
  exact mul_lt_one_of_lt_of_le h (v.map_sum_le fun j _ => by simp [u x, u y])
theorem eigenvalueNormBound_range_of_unramified (wk : WK) (p : ℕ) [Fact p.Prime] (k K Ω B : Type) [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group B] [TopologicalSpace B] (S : Set (ValuationSubring K))
    (ρ : fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} →ₜ* B) (φ : Ω ≃ₐ[K] Ω) (a) (pk : (p : k) ≠ 0) (fg : (⊤ : IntermediateField k K).FG) (td : Algebra.trdeg k K = 1) (sf : S.Finite) (hφ : ∀ y, IsOfFinOrder y → φ y = y ^ Nat.card k)
    (ur : ∀ g, IsFrobeniusOffSet S g.1 1 → ρ g = 1) (h : ∀ g g', g'.1 * φ = φ * g.1 → pwR a (ρ g) (ρ g')) : eigenvalueNormBound₃ p (Nat.card k) a ρ.toMonoidHom.range := by
  rintro _ ⟨y₀, rfl⟩ n ι
  have hl : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  have := (kf_gal (K := K) (Ω := Ω) (ringChar k)).1
  have : Pf (Ω ≃ₐ[K] Ω) := {}
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have pΩ : (p : Ω) ≠ 0 := by simpa using (map_ne_zero ((algebraMap K Ω).comp (algebraMap k K))).2 pk
  have top := sd_top k hφ
  have gc := isClosed_fixingSubgroup_isOfFinOrder (K := K) (Ω := Ω)
  have gm := mem_fixingSubgroup_isOfFinOrder_iff (K := K) (Ω := Ω)
  have gn : Subgroup.Normal _ := ⟨fun y m x => by simpa using mul_mem (commutator_mem_fixingSubgroup_isOfFinOrder (K := K) (Ω := Ω) x y) m⟩
  obtain ⟨γ, g1, g2⟩ := sd_ext _ gn gc 1 φ φ (fun _ _ _ => (one_mul φ).trans (mul_one φ).symm) (sd_dvd k hφ) top
  replace wk := fun (E : Type) [Group E] [TopologicalSpace E] [Pf E] u W => wk p k K Ω S E u W pk fg td sf
  generalize _root_.fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} = G at *
  obtain ⟨L, cL, l1, e⟩ : ∃ L : G → PadicAlgCl p, Continuous L ∧ (∀ x y, L (x * y) = L x + L y) ∧ ∀ x, (a.1 (ρ x)).toAdd = L x := ⟨fun x => (a.1 (ρ x)).toAdd, a.1.continuous.comp ρ.continuous, by simp, fun _ => rfl⟩
  simp only [pwR, e] at h
  replace n : L y₀ ≠ 0 := e _ ▸ n
  have l0 : L 1 = 0 := by simpa using l1 1 1
  let κ : (Ω ≃ₐ[K] Ω) →* MulAut G := MulAut.conjNormal
  have ck : ∀ y, Continuous fun x => L (κ x y) := fun y => cL.comp (Continuous.subtype_mk (show Continuous fun x => x * y.1 * x⁻¹ by fun_prop) _)
  have kg : ∀ x ∈ G, ∀ y, L (κ x y) = L y := fun x m y => by linear_combination l1 ⟨x, m⟩ y - l1 (κ x y) ⟨x, m⟩ + congrArg L (Subtype.ext (inv_mul_cancel_right ..) : κ x y * ⟨x, m⟩ = ⟨x, m⟩ * y)
  have kf : ∀ y, L (κ φ⁻¹ y) = a.2 * L y := fun y => h _ _ (by simp [κ, mul_assoc])
  have b : ∀ x y, L (κ x y) = L (κ x y₀) / L y₀ * L y := fun x => by
    let H : Submonoid (Ω ≃ₐ[K] Ω) := ⟨⟨{x | ∀ y, L (κ x y) = L (κ x y₀) / L y₀ * L y}, fun {x z} u v y => by rw [map_mul, MulAut.mul_apply, MulAut.mul_apply, u, u (κ z y₀), v y]; ring⟩, fun y => by simp [n]⟩
    have c : IsClosed (H : Set (Ω ≃ₐ[K] Ω)) := (congrArg IsClosed (Set.setOf_forall _)).mpr <| isClosed_iInter fun y => isClosed_eq (ck y) (((ck y₀).div_const _).mul continuous_const)
    have i : ∀ {x}, x ∈ H → x⁻¹ ∈ H := fun {x} u y => by
      have s := u (κ x⁻¹ y)
      have t := u (κ x⁻¹ y₀)
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at s t
      rw [div_mul_eq_mul_div, eq_div_iff n]; linear_combination L (κ x⁻¹ y) * t - L (κ x⁻¹ y₀) * s
    exact top ⟨H, i⟩ c (fun x m y => by simp [kg x m, n]) (i (x := φ⁻¹) fun y => by rw [kf, kf, mul_div_cancel_right₀ _ n]) x
  obtain ⟨β, cβ, b⟩ : ∃ β : (Ω ≃ₐ[K] Ω) →* PadicAlgCl p, Continuous β ∧ ∀ x y, L (κ x y) = β x * L y := ⟨⟨⟨fun x => L (κ x y₀) / L y₀, by simp [n]⟩, fun x z => by simp only [map_mul, MulAut.mul_apply, b x (κ z y₀)]; ring⟩, (ck y₀).div_const _, b⟩
  have bg : ∀ x ∈ G, β x = 1 := fun x m => (mul_eq_right₀ n).1 ((b x _).symm.trans (kg x m _))
  have gg : ∀ x, x * (γ x)⁻¹ ∈ G := fun x => (QuotientGroup.eq_iff_div_mem.1 (top ((QuotientGroup.mk' G).eqLocus ((QuotientGroup.mk' G).comp γ.toMonoidHom)) (isClosed_eq QuotientGroup.continuous_mk (QuotientGroup.continuous_mk.comp γ.continuous))
    (fun x m => ((QuotientGroup.eq_one_iff _).2 m).trans (congrArg QuotientGroup.mk (g1 ⟨x, m⟩)).symm) (congrArg QuotientGroup.mk g2.symm) x) :)
  obtain ⟨c, cc, c1, c2⟩ : ∃ c : (Ω ≃ₐ[K] Ω) → PadicAlgCl p, Continuous c ∧ (∀ x y, c (x * y) = c x + β x * c y) ∧ ∀ y : G, c y = L y := ⟨fun x => L ⟨_, gg x⟩, cL.comp (Continuous.subtype_mk (by fun_prop) _), fun x y => by
    rw [← b, add_comm, ← l1]; exact congrArg L (Subtype.ext (by simp [κ, mul_assoc])), fun y => congrArg L (Subtype.ext (by simp [g1]))⟩
  obtain ⟨E, _, _, _, u, us, uk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq ((MonoidHom.mk' (fun x => ofAdd (L x)) l1).ker.map G.subtype) ⟨by rintro _ ⟨y, m, rfl⟩ x; exact ⟨κ x y, (b x y).trans (mul_eq_zero_of_right _ m), rfl⟩⟩
    (gc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage cL))
  have q := u.continuous.isClosedMap.isQuotientMap u.continuous us
  have dn : ∀ {T : Type} (f : (Ω ≃ₐ[K] Ω) → T), (∀ x (y : G), L y = 0 → f (x * y) = f x) → ∃ t : E → T, ∀ x, t (u x) = f x := fun f o => ⟨f ∘ Function.surjInv us, fun x => by
    obtain ⟨y, m, w⟩ := uk.le (show x⁻¹ * Function.surjInv us (u x) ∈ u.toMonoidHom.ker by simp [Function.surjInv_eq])
    exact (congrArg f (eq_inv_mul_iff_mul_eq.1 w).symm).trans (o x y m)⟩
  have cg : ∀ y ∈ G, cy p K Ω y = 1 := fun y m => Units.ext ((cy_eq_of_map_isOfFinOrder_eq_pow p pΩ y 1 (by simpa using (gm y).1 m)).trans Nat.cast_one)
  obtain ⟨t, e1⟩ := dn β fun x y _ => by simp [bg y y.2]
  obtain ⟨d, e2⟩ := dn c fun x y o => by simp [c1, c2, o]
  obtain ⟨χ, e3⟩ := dn (cy p K Ω) fun x y _ => by simp [cg y y.2]
  obtain ⟨-, -, -, -, -, -, -, ⟨_, s, Q, q1, fb, rfl⟩, a1, a2⟩ := wk E u ⟨_, ⊥, _, ι, .mk' χ (us.forall₂.2 fun x y => by rw [← map_mul, e3, e3, e3, map_mul])⟩ us
    (fun s m => uk.ge ⟨⟨s, (gm s).2 (by simpa using m.elim fun A b => apply_eq_pow_of_isOfFinOrder_of_valuation k b.2.2)⟩, (e _).symm.trans (congrArg toAdd ((congrArg a.1 (ur _ m)).trans (map_one _))), rfl⟩) rfl rfl rfl e3
  have cd : ∀ (l : Module.Dual (PadicAlgCl p) (PadicAlgCl p)), Continuous l := fun l => (continuous_mul_const (l 1)).congr fun y => by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have t1 : t 1 = 1 := by rw [← map_one u, e1, map_one]
  obtain ⟨-, a2, a3⟩ := a2 ⊤ (PadicAlgCl p) ((algebraMap _ _).toMonoidHom.comp ((⟨⟨t, t1⟩, us.forall₂.2 fun x y => show t _ = t _ * t _ by rw [← map_mul, e1, e1, e1, map_mul]⟩ : E →* _).comp (Subgroup.subtype _))) ⟨isOpen_univ, inferInstance, fun v =>
    ⟨fun l => (cd l).comp ((((q.continuous_iff.2 (cβ.congr fun x => (e1 x).symm)).comp continuous_subtype_val).mul continuous_const).sub continuous_const), .of_forall fun y o => show t y.1 * v - v = 0 by rw [show y.1 = 1 from o, t1, one_mul, sub_self]⟩⟩
  obtain ⟨w, hw⟩ := a2 fun A _ => Ideal.eq_bot_or_top A
  have w1 : w ≤ -1 := not_lt.1 fun o => (a3 w o hw (fun x => d x.1) ⟨fun l => (cd l).comp ((q.continuous_iff.2 (cc.congr fun x => (e2 x).symm)).comp continuous_subtype_val), .of_forall fun y o => show d y.1 = 0 by
    rw [show y.1 = u (1 : G) from o.trans (map_one u).symm, e2, c2, l0]⟩ fun ⟨x, _⟩ ⟨y, _⟩ => by obtain ⟨x, rfl⟩ := us x; obtain ⟨y, rfl⟩ := us y; simpa [← map_mul, e1, e2] using c1 x y).elim fun v o =>
      n (by simpa [e1, e2, c2, bg] using o ⟨u y₀, trivial⟩ ⟨_, y₀.2, rfl⟩)
  have sq := fb.elim fun A b => apply_eq_pow_of_isOfFinOrder_of_valuation k b.2.2
  obtain ⟨j, m, z, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : Q ≠ 0) _ hl.1.ne_one
  have := charP_of_injective_algebraMap (algebraMap K Ω).injective (ringChar k)
  have : NeZero (m : Ω) := ⟨mt (CharP.cast_eq_zero_iff ..).1 z⟩
  have := NeZero.of_neZero_natCast Ω (n := m)
  obtain ⟨ζ, y⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  obtain rfl : ζ = 1 := s.injective ((sq ζ (y.isOfFinOrder (NeZero.ne m))).trans (by rw [pow_mul', y.1, one_pow, map_one]))
  obtain rfl := y.unique .one
  have := Fintype.ofFinite k
  obtain ⟨i, -, hi⟩ := FiniteField.card k (ringChar k)
  have pw : ∀ (g : Ω ≃ₐ[K] Ω) N, (∀ y, IsOfFinOrder y → g y = y ^ N) → ∀ (r : ℕ) y, IsOfFinOrder y → (g ^ r) y = y ^ N ^ r := fun g N o r y f => by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, o y f, ← pow_mul, ← pow_succ']
  have ij : (ringChar k ^ j * 1) ^ i.1 = Nat.card k ^ j := by rw [mul_one, Nat.card_eq_fintype_card, hi, pow_right_comm]; rfl
  obtain ⟨_, rfl, f⟩ := hw ⟨_, trivial⟩ _ (a.2 ^ j) ((a1 _ _ ⟨s, _, q1, fb, rfl⟩).2.2.2 i.1 i.2) (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (show t (u s ^ i.1)⁻¹ * 1 = _ * 1 by
    rw [← map_pow, ← map_inv, e1, ← mul_right_cancel₀ n ((b ..).symm.trans (kf y₀)), ← map_pow, ← mul_inv_cancel_right (s ^ i.1)⁻¹ (φ ^ j), map_mul, inv_pow,
      bg ((s ^ i.1)⁻¹ * φ ^ j) ((gm _).2 fun y o => (s ^ i.1).symm_apply_eq.2 ((pw _ _ hφ _ y o).trans (ij ▸ (pw _ _ sq _ y o).symm))), one_mul]), one_ne_zero⟩)
  have j0 : j ≠ 0 := fun o => by simp [o] at q1
  have k1 : (1 : ℝ) ≤ Nat.card k ^ j := one_le_pow₀ (Nat.one_le_cast.2 Nat.card_pos)
  rw [← Nat.cast_pow, show (_ ^ _ : ℕ) = _ from ij, Nat.cast_pow, map_pow, norm_pow, pow_right_comm] at f
  refine (pow_le_one_iff_of_nonneg (by positivity) j0).1 ?_
  rw [mul_pow, show _ ^ j = _ from f, ← Real.rpow_add_one (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos k1 (by linarith)
theorem eigenvalueNormBound_range_of_frobenius_conj (wk : WK) (p : ℕ) [Fact p.Prime] (k Ω B D : Type) [Field k] [Finite k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D]
    (t w : Ω) (E : Finset Ω) (r : D →* RingAut Ω) (ρ : D →ₜ* B) (φ : RingAut Ω) (a) (p0 : (p : k) ≠ 0) (ht : Transcendental k t) (al : Algebra.IsAlgebraic k⟮t⟯ Ω)
    (rc : ∀ y, {d | r d y = y} ∈ nhds (1 : D)) (ri : ∀ g : RingAut Ω, (∃ d, r d = g) ↔ g t = t ∧ g w = w ∧ ∀ y, IsOfFinOrder y → g y = y)
    (ie : ∀ d (A : ValuationSubring Ω), (E : Set Ω) ⊆ A → IsInertiaMap A (r d) → ρ d = 1) (f1 : φ t = t) (f2 : φ w = w) (f3 : ∀ y, IsOfFinOrder y → φ y = y ^ Nat.card k)
    (co : ∀ d, ∃ d', (∀ y, r d' (φ y) = φ (r d y)) ∧ pwR a (ρ d) (ρ d')) : eigenvalueNormBound₃ p (Nat.card k) a ρ.toMonoidHom.range := by
  have : IsAlgClosure k⟮t⟯ Ω := ⟨inferInstance, al⟩
  obtain ⟨F, _, _, _, _, _, hU, fin⟩ := MarkedExtensions₂.B.exists_field_of_open_subgroup₂ (MulAction.stabilizer (Ω ≃ₐ[k⟮t⟯] Ω) w) (stabilizer_isOpen_of_isIntegral w)
  let _ : Algebra k F := ((algebraMap k⟮t⟯ F).comp (algebraMap k k⟮t⟯)).toAlgebra
  have : IsScalarTower k k⟮t⟯ F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k k⟮t⟯ := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType k F := .comp k k⟮t⟯ F
  have : IsAlgClosure F Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k⟮t⟯) F⟩
  have mk : ∀ g : RingAut Ω, g t = t → g w = w → (∀ c, g (algebraMap k Ω c) = algebraMap k Ω c) → ∀ x, g (algebraMap F Ω x) = algebraMap F Ω x := fun g u v c =>
    (hU (AlgEquiv.ofRingEquiv (f := g) fun y => rc_eq (g : Ω →+* Ω) c (S := {t}) (fun _ (e : _ = t) => e ▸ u) y y.2)).1 v
  have h := fun d => (ri _).1 ⟨d, rfl⟩
  let r1 : D →* Ω ≃ₐ[F] Ω := .mk' (fun d => .ofRingEquiv (f := r d) (mk _ (h d).1 (h d).2.1 fun c => (rc_fin _ c).elim (fun e => by rw [e, map_zero]) ((h d).2.2 _)))
    fun a b => AlgEquiv.ext fun y => by simp
  let G := _root_.fixingSubgroup (Ω ≃ₐ[F] Ω) {y : Ω | IsOfFinOrder y}
  let r2 : D →* G := r1.codRestrict G fun d => (_root_.mem_fixingSubgroup_iff _).2 (h d).2.2
  have c2 : Continuous r2 := (MarkedExtensions₂.M.continuous_of_stabilizer_mem_nhds_one r1 rc).subtype_mk _
  have s2 : Function.Surjective r2 := fun g => by
    obtain ⟨d, e⟩ := (ri g.1.toRingEquiv).2 ⟨(g.1.restrictScalars k⟮t⟯).commutes (AdjoinSimple.gen k t), (hU (g.1.restrictScalars _)).2 g.1.commutes, (_root_.mem_fixingSubgroup_iff _).1 g.2⟩
    exact ⟨d, Subtype.ext (AlgEquiv.ext fun y => DFunLike.congr_fun e y)⟩
  obtain ⟨χ, e⟩ : ∃ χ : G →* B, ∀ d, χ (r2 d) = ρ d := ⟨_, r2.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s2) ⟨ρ.toMonoidHom, fun d m =>
    ie d ⊤ (fun _ _ => trivial) fun y _ => by rw [show r d y = y from DFunLike.congr_fun (congrArg Subtype.val m) y]; simp⟩⟩
  have top : k⟮AdjoinSimple.gen k t⟯ = ⊤ := lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)
  have t1 : Transcendental k (AdjoinSimple.gen k t) := fun h => ht (isAlgebraic_iff.1 h)
  have t0 : Transcendental k (AdjoinSimple.gen k t)⁻¹ := fun h => t1 (IsAlgebraic.inv_iff.1 h)
  have fS : (⋃ y ∈ E, ⋃ a ∈ (minpoly k⟮t⟯ y).coeffs, {V : ValuationSubring k⟮t⟯ | a ∉ V}).Finite := E.finite_toSet.biUnion fun y _ => (Finset.finite_toSet _).biUnion fun a _ => ((finite_valuationSubring_mem_not_mem t1 top a).union (finite_valuationSubring_mem_not_mem t0 (top_le_iff.1 (top.ge.trans
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _))))) a)).subset fun V u => (V.mem_or_inv_mem _).imp (⟨·, u⟩) (⟨·, u⟩)
  have := eigenvalueNormBound_range_of_unramified wk p k F Ω B {W | W.comap (algebraMap k⟮t⟯ F) ∈ ⋃ y ∈ E, ⋃ a ∈ (minpoly k⟮t⟯ y).coeffs, {V : ValuationSubring k⟮t⟯ | a ∉ V}} ⟨χ, (c2.isClosedMap.isQuotientMap c2 s2).continuous_iff.2 (ρ.continuous.congr fun s => (e s).symm)⟩
    (.ofRingEquiv (f := φ) (mk φ f1 f2 fun c => (rc_fin _ c).elim (fun e => by rw [e, map_zero]) fun e => by
      have := Fintype.ofFinite k
      rw [f3 _ e, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card])) a p0 (fg_top _ _)
    (((MarkedExtensions₂.trdeg_eq_of_isAlgebraic_tower k k⟮t⟯ F).1 inferInstance).symm.trans (((MarkedExtensions₂.trdeg_eq_of_isAlgebraic_tower k k⟮t⟯ Ω).1 al).trans (by simpa using (isTranscendenceBasis_single_of_isAlgebraic ht al).cardinalMk_eq_trdeg.symm)))
    ((fS.biUnion fun A _ => fin A).subset fun W m => Set.mem_biUnion m rfl) f3 (s2.forall.2 fun d ⟨A, _, u, v⟩ => (e d).trans (ie d A (fun y m => ?_) fun y m => by have := v y m; rwa [pow_one] at this))
    (s2.forall.2 fun d g u => ?_)
  · convert this using 1
    exact Subgroup.ext fun b => ⟨fun ⟨d, u⟩ => ⟨r2 d, (e d).trans u⟩, fun ⟨g, u⟩ => (s2 g).elim fun d v => ⟨d, (e d).symm.trans (v ▸ u)⟩⟩
  · simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at u
    exact rc_min (K := k⟮t⟯) A (al.1 y).isIntegral fun a n => IsScalarTower.algebraMap_apply k⟮t⟯ F Ω a ▸ u y m a n
  · obtain ⟨d', v, b⟩ := co d
    obtain rfl : g = r2 d' := Subtype.ext (AlgEquiv.ext (φ.surjective.forall.2 fun y => (DFunLike.congr_fun u y).trans (v y).symm))
    exact (congrArg₂ (pwR a) (e d) (e d')).mpr b
end ProPGrothendieck.MotivicMarkedExtensions.X
