import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.FiniteFieldBase
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
theorem fixall (S : LadicGaloisSystem l A) {F : FractionFieldGaloisGroup A} (hd : ∀ H : Subgroup (FractionFieldGaloisGroup A), IsClosed (H : Set (FractionFieldGaloisGroup A)) → F ∈ H → H = ⊤) {y} (h : y ᵥ* M S F⁻¹ = y) (g) : y ᵥ* M S g = y := by
  let H : Subgroup (FractionFieldGaloisGroup A) :=
    { carrier := {g | y ᵥ* M S g = y}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by change _ = _; rw [map_mul, ← vecMul_vecMul, ha, hb]
      inv_mem' := fun {a} (ha : _ = _) => by simpa [← map_mul] using congrArg (· ᵥ* M S a⁻¹) ha.symm }
  have := hd H (isClosed_eq (continuous_const.matrix_vecMul (continuous_matrix S.cont)) continuous_const) (H.inv_mem_iff.1 h)
  exact this.ge (Subgroup.mem_top g)
theorem count_one_eigenvalues_le_one (S : LadicGaloisSystem l A) {F : FractionFieldGaloisGroup A} (hd : ∀ H : Subgroup (FractionFieldGaloisGroup A), IsClosed (H : Set (FractionFieldGaloisGroup A)) → F ∈ H → H = ⊤) (la : (Fin S.d → PadicAlgCl l) →ₗ[PadicAlgCl l] PadicAlgCl l)
    (h1 : ∀ g v, la (v ᵥ* M S g) = la v) (h2 : ∀ v, (∀ g, v ᵥ* M S g = v) → la v = 0 → v = 0) : (rt S F⁻¹).count 1 ≤ 1 := by
  obtain ⟨S', Q, x, a, -⟩ := exists_extension_of_invariant_submodule (Z := S) (W := LinearMap.ker la) fun g _ v hv => (h1 g v).trans hv
  have e1 := la.finrank_range_add_finrank_ker
  have e2 := (LinearMap.range la).finrank_le
  have e3 := x.d
  have e4 := Multiset.count_le_card 1 (rt Q F⁻¹)
  rw [a.rank] at e1
  simp [card_system_eigenvalues] at e1 e2 e4
  rw [x.rt, Multiset.count_add, Multiset.count_eq_zero_of_notMem fun h => ?_]
  · omega
  obtain ⟨y, h0, hy⟩ := eig.1 h
  refine h0 (a.inj (by
    rw [zero_vecMul]
    exact h2 _ (fun g => by rw [vecMul_vecMul, ← x.hI, ← vecMul_vecMul, fixall S' hd (by simpa using hy)]) ((a.2 _).2 ⟨y, rfl⟩)))
theorem exists_invariant_functional_tensor_dual (X : LadicGaloisSystem l A) (hs : X.Simple) : ∃ la : (Fin (tensorSystem X (dual X)).d → PadicAlgCl l) →ₗ[PadicAlgCl l] PadicAlgCl l,
    (∀ g v, la (v ᵥ* M (tensorSystem X (dual X)) g) = la v) ∧ ∀ v, (∀ g, v ᵥ* M (tensorSystem X (dual X)) g = v) → la v = 0 → v = 0 := by
  let Y : (Fin (X.d * X.d) → PadicAlgCl l) →ₗ[PadicAlgCl l] Matrix (Fin X.d) (Fin X.d) (PadicAlgCl l) :=
    ⟨⟨fun v => of fun i j => v (finProdFinEquiv (j, i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hY : ∀ v g, Y (v ᵥ* kr (M X g) (M X g⁻¹)ᵀ) = M X g⁻¹ * Y v * M X g := fun v g => by
    ext i j
    change ∑ s, v s * _ = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [kr, mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show Y v b a = v (finProdFinEquiv (a, b)) from rfl]; simp; ring
  refine ⟨traceLinearMap _ _ _ ∘ₗ Y, fun g v => ?_, fun v h h0 => ?_⟩
  · refine (congrArg trace (hY v g)).trans ?_
    rw [trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]; rfl
  · obtain ⟨c, hc⟩ := scal hs.2 (Y v) (by
      rintro _ ⟨g, rfl⟩
      have := (congrArg Y (h g)).symm.trans (hY v g)
      change M X g * _ = _ * M X g
      conv_lhs => rw [this]
      simp [← mul_assoc, ← map_mul])
    change (Y v).trace = 0 at h0
    have hd := hs.1
    rw [hc] at h0
    have : c = 0 := by simpa [show X.d ≠ 0 by omega] using h0
    rw [this, zero_smul] at hc
    ext s
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
    exact congrFun (congrFun hc j) i
variable [Algebra A B] [IsScalarTower ka A B]
def su (b : B) (u : A →ₐ[ka] kb) (c : ℕ) (io : PadicAlgCl l →+* ℂ) (X : LadicGaloisSystem l B) (m : ℕ) : ℂ := ∑ᶠ z ∈ RationalFibrePoints b (c * m) u, io (X.tr (c * m) z)
variable (l) in
structure CurveCaseTraceData (b : B) (u : A →ₐ[ka] kb) (c : ℕ) (F : FractionFieldGaloisGroup B) : Prop where
  hP : Pts
  hb : Base ka kb l
  hN : Nice ka B b
  hc : 1 ≤ c
  hF : Deg ka F c
  bd : ∃ C : ℕ, ∀ m, 1 ≤ m → (RationalFibrePoints b (c * m) u).Finite ∧ (RationalFibrePoints b (c * m) u).ncard ≤ C * (Nat.card ka ^ c) ^ m
  pt : ∃ m, 1 ≤ m ∧ ∃ z, z ∈ RationalFibrePoints b (c * m) u
  pd : ∀ (X : LadicGaloisSystem l B) (io : PadicAlgCl l →+* ℂ) (s : ℝ), 0 < s → X.Unr kb ka b → IsPureOfModulus ka kb X b io s → ∃ T L : Multiset ℂ,
    (∀ m, 1 ≤ m → su b u c io X m = ((Nat.card ka : ℂ) ^ c) ^ m * ps T m - ps L m) ∧ (∀ m, ps T m = io (ct (GeometricElements B) X (F ^ m)⁻¹)) ∧
    T.card = Module.finrank (PadicAlgCl l) (X.cofix (GeometricElements B)) ∧ (∀ x ∈ T, ‖x‖ = s ^ c) ∧ ∀ la : (Fin X.d → PadicAlgCl l) →ₗ[PadicAlgCl l] PadicAlgCl l,
      (∀ g v, la (v ᵥ* M X g) = la v) → (∀ v, (∀ g, v ᵥ* M X g = v) → la v = 0 → v = 0) → T.count 1 ≤ 1
theorem cs_ex [Finite A] (hP : Pts) (h1 : PushforwardRelDimOne) {b : B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (hF : PushforwardHypotheses ka kb b (LocalSystemEquidistribution.one l B) e) (ht : Algebra.trdeg ka B = 1) :
    ∃ (c : ℕ) (F : FractionFieldGaloisGroup B), Nat.card (A →ₐ[ka] kb) = c ∧ (∀ g : FractionFieldGaloisGroup B, ∀ n, Deg ka g n → c ∣ n) ∧ ∀ u : A →ₐ[ka] kb, CurveCaseTraceData l b u c F := by
  have hF' := hF
  obtain ⟨hb, f1, f2, f3, f4, f5, -⟩ := hF
  obtain ⟨r, h, hr⟩ := exists_isGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) e f3 f5
  obtain ⟨c, F, c1, c2, c3, c4, c5, c6⟩ := fld (A := A) hP hb
  obtain ⟨F, rfl⟩ := h.surj F
  have := f2.2.1
  have hnf : ImageFixingElements e = GeometricElements B := Set.ext fun g => (nf_iff hr g).trans (Iff.trans ⟨fun e => e ▸ fun _ _ => rfl, fun H => AlgEquiv.ext fun x => by
    simpa using deg_all hb (deg0.2 H) x⟩ (h.geo g).symm)
  obtain ⟨C, hC⟩ := exists_ncard_rational_points_le hP hb (d := 1) (by simpa using ht)
  have bd := fun (u : A →ₐ[ka] kb) m (hm : 1 ≤ m) => hC _ (Nat.mul_pos c1 hm) (RationalFibrePoints b (c * m) u) fun z hz => hz.2.1
  refine ⟨c, F, c3, fun g n H => c4 _ n ((h.deg g n).1 H), fun u => ⟨hP, hb, f2, c1, (h.deg _ _).2 c2, ⟨C, fun m hm => by simpa [pow_mul] using bd u m hm⟩, ?_, fun X io s hs hu hp => ?_⟩⟩
  · obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData hP h1 hF' h hr
    obtain ⟨n, a, z, z1, z2, z3⟩ := p.pt u (fnz u p.nice.1)
    exact ⟨n, a, z, z1, mul_comm n c ▸ (mem_PQ_mul ⟨z1, z2⟩ c).2, z3⟩
  obtain ⟨p⟩ := nonempty_pushforwardCoinvariantData hP h1 ⟨hb, f1, f2, f3, f4, f5, hu⟩ h hr
  have u0 := fnz u p.nice.1
  have fr := c5 _ _ u c2
  have bs := p.bs
  rw [hnf] at bs
  refine ⟨(rt p.R0 (r F)⁻¹).map io, (rt p.R1 (r F)⁻¹).map io, fun m hm => ?_, fun m => ?_, by simp [card_system_eigenvalues, bs.rank], ?_, fun la a1 a2 => ?_⟩
  · have := congrArg io (p.tr _ (Nat.mul_pos c1 hm) u (mem_PQ_mul ⟨u0, rat_of_frb fr⟩ m))
    rw [tr_pow hP hb p.nice p.u0 ⟨u0, rat_of_frb fr⟩, tr_pow hP hb p.nice p.u1 ⟨u0, rat_of_frb fr⟩, ev_eq hP hb p.nice p.u0 u0 fr, ev_eq hP hb p.nice p.u1 u0 fr] at this
    rw [su, ps_map, ps_map, ← pow_mul]
    exact ((io.toAddMonoidHom.map_finsum_mem _ (bd u m hm).1).symm.trans this).trans (by simp)
  · rw [ps_map, powerSum_eigenvalues_eq_trace_pow, ct, bs.tr (p.eq _), map_inv, map_pow r, inv_pow]
  · simpa using p.pu hP hb h f2 hs hp c c1 u u0 _ fr
  · rw [← io.map_one, Multiset.count_map_eq_count' _ _ io.injective]
    refine count_one_eigenvalues_le_one _ c6 (la ∘ₗ p.U.vecMulLinear) (h.surj.forall.2 fun g v => ?_) fun v a3 a4 => bs.inj ?_
    · simpa [p.eq] using a1 g (v ᵥ* p.U)
    · rw [zero_vecMul]; exact a2 _ (fun g => by rw [vecMul_vecMul, ← p.eq, ← vecMul_vecMul, a3]) a4
end PadicSections.G.FunctionFieldLanglands.GenericPurity
