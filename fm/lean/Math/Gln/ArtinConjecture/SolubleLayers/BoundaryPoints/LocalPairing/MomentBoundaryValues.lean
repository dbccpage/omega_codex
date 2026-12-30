import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LocalPairing.Defs
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LocalPairing.Layer
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.Tori
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Twisting
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundarySum
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.ArtinFormalism.Layer
noncomputable section
namespace ArtinSoluble.D.Tests.MomentBoundaryValues
open Filter Topology P P.Disc IsUltrametricDist
open PadicHodge (Qp)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {C σ ι X A : Type} [NormedField C] [NormedAlgebra (Qp p) C] [Fintype σ]

section Tensor
variable [CommRing A] [Algebra (Qp p) A]

@[simp] theorem comp_tmul (φ : Module.Dual (Qp p) A) (a) (c : C) : P.comp φ (a ⊗ₜ c) = φ a • c := rfl

theorem comp_tmul_mul (φ : Module.Dual (Qp p) A) (a : A) (c : C) (w) :
    P.comp φ (a ⊗ₜ[Qp p] c * w) = c * P.comp (φ ∘ₗ LinearMap.mulLeft _ a) w := by
  induction w with
  | zero => simp
  | tmul => simp
  | add _ _ h k => simp only [mul_add, map_add, h, k]

theorem sum_comp [Fintype ι] (b : Module.Basis ι (Qp p) A) (w : A ⊗[Qp p] C) : ∑ i, b i ⊗ₜ P.comp (b.coord i) w = w := by
  induction w with
  | zero => simp
  | tmul => simp only [comp_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.coord_apply, b.sum_repr]
  | add _ _ h k => simp only [TensorProduct.tmul_add, Finset.sum_add_distrib, map_add, h, k]

variable [Module.Finite (Qp p) A] (S : Subsemiring (X → C))

theorem comp_mul_mem {F G : X → A ⊗[Qp p] C} (hF : ∀ φ, (fun x => P.comp φ (F x)) ∈ S) (hG : ∀ φ, (fun x => P.comp φ (G x)) ∈ S)
    (φ) : (fun x => P.comp φ (F x * G x)) ∈ S := by
  let b := Module.finBasis (Qp p) A
  convert S.sum_mem (t := .univ) fun i _ => mul_mem (hF (b.coord i)) (hG (φ ∘ₗ LinearMap.mulLeft _ (b i))) using 1
  ext x
  simp only [Finset.sum_apply, Pi.mul_apply, ← comp_tmul_mul, ← map_sum, ← Finset.sum_mul, sum_comp]

theorem comb_mem [Fintype ι] {c d : ι → X → A} {F : ι → X → A ⊗[Qp p] C}
    (hc : ∀ i (φ : Module.Dual (Qp p) A), (fun x => algebraMap _ C (φ (c i x))) ∈ S)
    (hd : ∀ i (φ : Module.Dual (Qp p) A), (fun x => algebraMap _ C (φ (d i x))) ∈ S)
    (hF : ∀ i φ, (fun x => P.comp φ (F i x)) ∈ S) (φ) : (fun x => P.comp φ (∑ i, (c i x * d i x) • F i x ^ 2)) ∈ S := by
  simp only [Algebra.algebraMap_eq_smul_one, ← comp_tmul] at hc hd
  convert S.sum_mem (t := .univ) fun i _ => comp_mul_mem S (comp_mul_mem S (hc i) (hd i)) (comp_mul_mem S (hF i) (hF i)) φ using 1
  ext x
  simp [Algebra.smul_def, sq]

end Tensor

theorem exists_convOn [CompleteSpace C] {y : ℕ → Qp p} (hy : Tendsto y cofinite (𝓝 0)) {r M : ℝ} (r0 : 0 < r)
    {a : ℕ → MvPowerSeries σ C} (ha : ∀ i, ConvOn r (a i)) (hM : ∀ i m, ‖(a i).coeff m‖ * r ^ m.degree ≤ M) :
    ∃ b : MvPowerSeries σ C, ConvOn r b ∧ ∀ χ : Chars p σ, (∀ j, ‖coord χ j‖ ≤ r) → HasSum (fun i => y i • ev (a i) χ) (ev b χ) := by
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  have key {ε : ℝ} (h : 0 < ε) : ∀ᶠ x : ℕ × (σ →₀ ℕ) in cofinite, ‖y x.1 • (a x.1).coeff x.2‖ * r ^ x.2.degree < ε := by
    have h1 := eventually_cofinite.1 ((hy.norm.mul_const M).eventually_lt_const (u := ε) (by simpa))
    have h2 (i) := eventually_cofinite.1 ((Tendsto.const_mul ‖y i‖ (ha i)).eventually_lt_const (u := ε) (by simpa))
    simp only [norm_smul, mul_assoc]
    exact eventually_cofinite.2 ((h1.biUnion fun i _ => (h2 i).image (Prod.mk i)).subset fun x hx =>
      Set.mem_biUnion (x := x.1) (fun k => hx ((mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg _)).trans_lt k)) ⟨x.2, hx, rfl⟩)
  obtain ⟨b, hb⟩ : ∃ b : MvPowerSeries σ C, ∀ m, b.coeff m = ∑' i, y i • (a i).coeff m :=
    ⟨fun m => ∑' i, y i • (a i).coeff m, fun _ => rfl⟩
  refine ⟨b, tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (by positivity), fun ε h => ?_⟩, fun χ hχ => ?_⟩
  · filter_upwards [((eventually_cofinite.1 (key (half_pos h))).image Prod.snd).eventually_cofinite_notMem] with m hm
    refine lt_of_le_of_lt ?_ (half_lt_self h)
    rw [← le_div_iff₀ (by positivity), hb]
    exact norm_tsum_le_of_forall_le fun i => (le_div_iff₀ (by positivity)).2 (le_of_lt (by_contra fun k => hm ⟨(i, m), k, rfl⟩))
  have s : Summable fun x : ℕ × (σ →₀ ℕ) => y x.1 • (a x.1).coeff x.2 * mon C χ x.2 :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (NormedAddGroup.tendsto_nhds_zero.2 fun ε h => (key h).mono fun x =>
      lt_of_le_of_lt (by
        rw [norm_mul, norm_mon, Disc.wt, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]; gcongr; exact hχ _))
  have := s.prod.hasSum
  rw [← Summable.tsum_comm (f := fun i m => y i • (a i).coeff m * mon C χ m) s] at this
  simpa only [ev_eq, hb, ← tsum_mul_right, ← tsum_const_smul'', smul_mul_assoc] using this

def Lat (y : ι → Qp p) : Prop :=
  ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ (∀ i, y i ∈ E) ∧ ∃ M, ∀ i, ‖y i‖ ≤ M

theorem Lat.comp {y : ι → Qp p} (h : Lat y) (f : X → ι) : Lat fun x => y (f x) :=
  let ⟨E, a, b, M, c⟩ := h; ⟨E, a, fun _ => b _, M, fun _ => c _⟩

theorem Lat.scale (B : Boundary p C) {y : ι → Qp p} (h : Lat y) : ∃ d : C, d ≠ 0 ∧ ∃ s : Finset C,
    (∀ c ∈ s, B.j.IsIntegralElem c) ∧ ∀ i, d * algebraMap _ C (y i) ∈ Subring.closure (Set.range B.j ∪ s) := by
  classical
  obtain ⟨E, _, mem, M, hM⟩ := h
  let V := Subalgebra.toSubmodule E.toSubalgebra
  have : FiniteDimensional ℚ_[p] V := ‹_›
  let b := Module.finBasis ℚ_[p] V
  obtain ⟨K, K0, hK⟩ := b.equivFunL.toContinuousLinearMap.bound
  have small (r : ℝ) : ∀ᶠ d : ℚ_[p] in 𝓝[≠] 0, ‖d‖ * r ≤ 1 :=
    nhdsWithin_le_nhds ((tendsto_norm_zero.mul_const r).eventually_le_const (by simp))
  obtain ⟨d, d0, d1, d2⟩ := (eventually_mem_nhdsWithin.and ((small (K * M)).and (eventually_all.2 fun k => small ‖b k‖))).exists
  refine ⟨algebraMap (Qp p) C (algebraMap ℚ_[p] _ (d * d)), by simpa using d0,
    Finset.univ.image fun k => algebraMap _ C (d • (b k).1),
    Finset.forall_mem_image.2 fun k _ => B.isIntegralElem_of_norm_le ((norm_smul _ _).trans_le (d2 k)), fun i => ?_⟩
  have e : ∑ k, b.equivFun ⟨y i, mem i⟩ k • (b k).1 = y i := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_equivFun ⟨y i, mem i⟩)
  rw [← e, map_sum, Finset.mul_sum]
  refine sum_mem fun k _ => ?_
  rw [← map_mul, ← Algebra.smul_def, smul_smul, mul_right_comm, mul_smul, Algebra.smul_def, map_mul]
  refine mul_mem (Subring.subset_closure (.inl (B.padicInt_mem ⟨_, ?_⟩))) (Subring.subset_closure (.inr (by simp)))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ k).trans ((hK ⟨y i, mem i⟩).trans
    (mul_le_mul_of_nonneg_left (hM i) K0.le))) (norm_nonneg _)).trans d1

variable (C) in
theorem iwasawa_map {y : Chars p σ → Qp p} (h : IsIwasawa y) :
    ∃ a : MvPowerSeries σ (Qp p), Lat (a.coeff ·) ∧ ∀ χ, algebraMap _ C (y χ) = ev (a.map (algebraMap _ C)) χ := by
  obtain ⟨a, E, _, mem, bd, rfl⟩ := h
  refine ⟨a, ⟨E, ‹_›, mem, bd⟩, fun χ => ?_⟩
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range (coord χ)) fun x _ => Algebra.IsIntegral.isIntegral x
  let E' := E ⊔ IntermediateField.adjoin ℚ_[p] (Set.range (coord χ))
  let V := Subalgebra.toSubmodule E'.toSubalgebra
  have : FiniteDimensional ℚ_[p] V := inferInstanceAs (FiniteDimensional ℚ_[p] E')
  have := FiniteDimensional.complete ℚ_[p] V
  have m (m) : a.coeff m * mon (Qp p) χ m ∈ E' := mul_mem (le_sup_left (a := E) (mem m))
    (prod_mem fun s _ => pow_mem (le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := coord χ) s))) _)
  have s : Summable fun m => a.coeff m * mon (Qp p) χ m :=
    (Summable.of_norm (f := fun k => (⟨_, m k⟩ : V)) (summable_norm bd χ)).map V.subtype continuous_subtype_val
  rw [ev_eq, ev_eq, s.map_tsum _ (continuous_algebraMap _ C)]
  simp [mon]

section BV
variable (B : Boundary p C) {f : ℕ} (τ₀ : ZMod f) (U : ZMod f → Set (Chars p σ))

def bv : Subsemiring (ZMod f × Chars p σ × ℕ → C) where
  carrier := {G | ∃ a : MvPowerSeries σ B.F, Bdd a ∧ ∀ τ, ∀ ξ ∈ U τ, (ev a ξ, fun n => G (τ, ξ, n)) ∈ BoundaryPointRing.takes B (ofType_le f τ₀ τ)}
  zero_mem' := ⟨0, ⟨0, by simp⟩, fun _ _ _ => by rw [ev_zero]; exact zero_mem _⟩
  one_mem' := ⟨1, ⟨1, fun m => by classical rw [MvPowerSeries.coeff_one]; split_ifs <;> simp⟩, fun _ _ _ => by rw [ev_one]; exact one_mem _⟩
  add_mem' := fun ⟨a, ⟨M, ha⟩, h⟩ ⟨b, ⟨N, hb⟩, k⟩ => ⟨a + b, ⟨M + N, fun m => norm_add_le_of_le (ha m) (hb m)⟩, fun τ ξ m => by
    rw [add_ev ⟨M, ha⟩ ⟨N, hb⟩]; exact add_mem (h τ ξ m) (k τ ξ m)⟩
  mul_mem' := fun ⟨a, ⟨M, ha⟩, h⟩ ⟨b, ⟨N, hb⟩, k⟩ => ⟨a * b, ⟨M * N, fun m => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (norm_mul_le_of_le (ha 0) (hb 0)))
      fun _ _ => norm_mul_le_of_le (ha _) (hb _)⟩, fun τ ξ m => by
    rw [mul_ev ⟨M, ha⟩ ⟨N, hb⟩]; exact mul_mem (h τ ξ m) (k τ ξ m)⟩

variable {B τ₀ U} in
theorem mem_boundaryValues {d : C} (d0 : d ≠ 0) {G : ZMod f × Chars p σ × ℕ → C} {a : MvPowerSeries σ B.F} (ha : Bdd a)
    (h : ∀ τ, ∀ ξ ∈ U τ, ∃ u, B.Takes atTop (ev a ξ) u ∧ ∀ᶠ n in ofType f τ₀ τ, u n = d * G (τ, ξ, n)) : G ∈ bv B τ₀ U := by
  obtain ⟨M, ha⟩ := ha
  refine ⟨algebraMap C B.F d⁻¹ • a, ⟨_, fun m => norm_mul_le_of_le le_rfl (ha m)⟩, fun τ ξ m => ?_⟩
  obtain ⟨u, t, e⟩ := h τ ξ m
  have := Subalgebra.smul_mem _ (BoundaryPointRing.mem_takes le_rfl t) d⁻¹
  rw [ev_smul, ← Algebra.smul_def]
  refine ⟨this.1, ?_⟩
  filter_upwards [ofType_le f τ₀ τ this.2, e] with n a b using Eq.trans a (by simp [b, d0])

theorem iwasawa_mem_boundaryValues (ℓ) {y : Chars p σ → Qp p} (h : IsIwasawa y) :
    (fun x => algebraMap _ C (y (B.θ ℓ x.2.2 * x.2.1))) ∈ bv B τ₀ U := by
  obtain ⟨a, l, e⟩ := iwasawa_map C h
  obtain ⟨d, d0, s, hs, m⟩ := l.scale B
  obtain ⟨b, hb, -⟩ := B.exists_tw ℓ s hs (d • a.map (algebraMap _ C)) m
  exact mem_boundaryValues d0 hb.1 fun τ ξ _ => ⟨_, hb.2 ξ, .of_forall fun n => by rw [ev_smul, e]⟩

end BV

variable {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {J : Finset (Marked p)} {Z : Zeta Y C} {𝒯 : Torus Y L} {τ : ZMod D.f}

local instance : BoundaryPointRing.IsInt p Y.O := ⟨Y.O_injective, Y.O_range⟩

local instance : Nonempty (Y.𝕋 →ₐ[Y.O] Y.O) := ⟨Y.origin, fun a => by simp [ArtinSoluble.R.Family.origin, Y.axis_O]⟩

theorem lin_seed (Y : Data D) : BoundaryPointRing.Lin p Y.O (C := Qp p) Y.x₀ := BoundaryPointRing.lin_pt (Qp p) Y.x₀

theorem lin (A : Y.Jet) (φ : Module.Dual (Qp p) A.A) : BoundaryPointRing.Lin p Y.O fun a => φ (A.x a) := BoundaryPointRing.lin_jet A.r A.x A.x_O φ

theorem lat (A : Y.Jet) (φ : Module.Dual (Qp p) A.A) : Lat fun a => φ (A.x a) := by
  have : IsArtinianRing A.A := .of_finite (Qp p) _
  obtain ⟨n, e, he⟩ := BoundaryPointRing.pt_finite Y.x₀ A.x fun a ha =>
    let ⟨n, h⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal (x := A.x a).2 fun h => (h.map A.r).ne_zero ((A.r_x a).trans ha)
    ⟨n, by simpa using h⟩
  obtain ⟨E, _, hE⟩ := Y.O_range
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range fun i => φ (A.x (e i)))
    fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E ⊔ .adjoin ℚ_[p] (Set.range fun i => φ (A.x (e i))), inferInstance, fun a => ?_, (lin A φ).bdd⟩
  obtain ⟨c, hc⟩ := he a
  simp only [← hc, map_sum, (lin A φ).smul]
  exact sum_mem fun i _ => mul_mem (le_sup_left (a := E) (hE.le ⟨c i, rfl⟩).1)
    (le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))

theorem iwasawa_point (A : Y.Jet) {f : Chars p (Fin 𝒯.k) → 𝒯.Λ →+* A.A}
    (hf : ∀ ξ, 𝒯.IsPoint (f ξ) A.x fun g => algebraMap (Qp p) _ (ξ g)) (b) (φ : Module.Dual (Qp p) A.A) :
    IsIwasawa fun ξ => φ (f ξ b) := by
  obtain ⟨E, h1, h2, h3⟩ := (lat A φ).comp ((BoundaryPointRing.ser b).coeff ·)
  refine ⟨fun m => φ (A.x ((BoundaryPointRing.ser b).coeff m)), E, h1, h2, h3, funext fun ξ => ?_⟩
  have e (a) : f ξ (algebraMap Y.𝕋 _ a) = A.x a := RingHom.congr_fun (hf ξ).x a
  have := BoundaryPointRing.hasSum_jet (O := Y.O) A.r (f ξ) (fun o => (e _).trans (A.x_O o)) (hf ξ).ξ φ b
  simp only [e] at this
  exact ((ev_eq _ ξ).trans this.tsum_eq).symm

theorem isNull (Z : Zeta Y C) (L) : BoundaryPointRing.IsNull (Z.e L) := fun n => Nat.cofinite_eq_atTop ▸ Z.e_null L n

theorem val_apply (y χ T F) : Z.val L τ y χ T F = lsum fun i => y (Z.e L i) • Z.θ L τ T i fun g => (χ g : Qp p) * F g := rfl

theorem comp_jet (A : Y.Jet) (φ χ T F) : P.comp φ ((Z.jet L τ A χ).m T F) = Z.val L τ (fun a => φ (A.x a)) χ T F := by
  simp only [Zeta.jet, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, TensorProduct.mk_apply, comp_tmul, val_apply,
    ← LinearMap.map_smul_of_tower lsum]
  rw [← map_sum]
  refine congrArg _ (funext fun i => ?_)
  conv_rhs => rw [← (Module.finBasis (Qp p) A.A).sum_repr (A.x (Z.e L i))]
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Finset.sum_smul, smul_smul, smul_eq_mul, mul_comm (φ _)]

theorem onTame {S x} (hx : IsDual L.K S J x) : L.OnTame (lev L.K S J) (∏ q ∈ J, x q) := by
  rw [Finset.prod_fn]
  exact ⟨continuous_finset_prod _ fun q m => (hx.tame q m).1.2.1,
    fun a b h => Finset.prod_congr rfl fun q m => h _ (Tame.mono (add_subset_lev m) (hx.tame q m))⟩

theorem onTame_up {T} {F : L.G → ℤ_[p]} (h : L.OnTame T F) : L.OnTame T (up F) :=
  ⟨((continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val).comp h.1, fun a b k => congrArg zq (h.2 a b k)⟩

theorem norm_up (F : X → ℤ_[p]) (g) : ‖up F g‖ ≤ 1 := (norm_algebraMap' _ (F g : ℚ_[p])).trans_le (F g).2

theorem hol_val (I : Imports Z) (h𝒯 : 𝒯.Full) (hJ : Y.Probes L J) {η} (hη : L.IsReal η) {y : Y.𝕋 → Qp p} (hy : BoundaryPointRing.Lin p Y.O y) (τ) :
    HolOn (𝒯.X τ) fun ξ => Z.val L τ y (𝒯.twist ξ * η) (lev L.K (𝒯.S ∪ L.ram η) J) (up (dualFn L.K (𝒯.S ∪ L.ram η) J)) := by
  intro r r0 r1
  have := Z.bd.complete
  obtain ⟨M, h⟩ := I.hol L 𝒯 τ η hη _ (isLevel_lev (𝒯.modulus.level.union hη.ram.1) J) subset_lev r r0 r1
  choose a h1 h2 h3 using fun i => h i (up (dualFn L.K (𝒯.S ∪ L.ram η) J))
    (onTame_up (onTame (Classical.epsilon_spec ((h𝒯 J hJ).imp fun _ h => h.mono subset_rfl Set.subset_union_left)))) (norm_up _)
  obtain ⟨b, hb, s⟩ := exists_convOn (hy.tendsto (isNull Z L)) r0 h1 h2
  refine ⟨b, hb, fun ξ m k => ?_⟩
  simp only [val_apply, h3 _ ξ m k]
  rw [lsum_eq (s ξ k).summable, (s ξ k).tsum_eq]

theorem mul_mem_X {θ ξ : Chars p (Fin 𝒯.k)} (hθ : IsOfFinOrder θ) (h : ξ ∈ 𝒯.X τ) : θ * ξ ∈ 𝒯.X τ := fun g hg s hs => by
  obtain ⟨n, n0, hn⟩ := hθ.exists_pow_eq_one
  have : NeZero n := ⟨n0.ne'⟩
  let u : L.G → rootsOfUnity n (Qp p) := fun x => ⟨θ (𝒯.π x), by simpa using DFunLike.congr_fun hn (𝒯.π x)⟩
  have c : ContinuousAt (u ∘ L.loc g) 1 := ((θ.continuous.comp 𝒯.π.continuous).subtype_mk _).continuousAt.comp
    ((Local.continuousOn_loc (L := L) g).continuousAt ((Local.isOpen_H (L := L) g).mem_nhds (one_mem _)))
  have one : L.loc g 1 = 1 := by rw [Local.loc_eq L (one_mem _)]; simp
  rw [ContinuousAt, nhds_discrete (rootsOfUnity n (Qp p)), tendsto_pure] at c
  have e : ∀ᶠ x in 𝓝 1, 𝒯.twist (θ * ξ) (L.loc g x) = 𝒯.twist ξ (L.loc g x) := c.mono fun x k => by
    have : θ (𝒯.π (L.loc g x)) = 1 := by simpa [u, one] using k
    simp [Torus.twist, this]
  exact Eq.trans (congrArg Classical.epsilon (funext fun a => propext
    ⟨fun k => k.congr (e.mono fun x k => by simp only [Function.comp, k]),
      fun k => k.congr (e.mono fun x k => by simp only [Function.comp, k])⟩)) (h g hg s hs)

variable (Z 𝒯) in
def unit (A : Y.Jet) (ξ : Chars p (Fin 𝒯.k)) (n : ℕ) : A.A ⊗[Qp p] C :=
  A.x (Z.z L n) ⊗ₜ (Z.const L (𝒯.twist ξ) n * algebraMap (Qp p) C (𝒯.twist (𝒯.θ Z.bd.toRoots n * ξ) (Z.b L n)))

variable (Z 𝒯) in
theorem isUnit_unit (A : Y.Jet) (ξ n) : IsUnit (unit Z 𝒯 A ξ n) := by
  have {a : A.A} {c : C} (h : IsUnit a) (k : IsUnit c) : IsUnit (a ⊗ₜ[Qp p] c) := by
    simpa using (h.map (Algebra.TensorProduct.includeLeftRingHom (R := Qp p))).mul (k.map Algebra.TensorProduct.includeRight)
  exact this ((Units.isUnit _).map _) ((Units.isUnit _).mul ((Units.isUnit _).map _))

theorem jet_raw_eq_moment_translate (I : Imports Z) (A : Y.Jet) (hJ : Y.Probes L J) {x} (hx : IsDual L.K 𝒯.S J x) {ξ} (hξ : ξ ∈ 𝒯.X τ) (b) :
    (Z.jet L τ A (𝒯.twist ξ)).raw 𝒯.S J = (Z.jet L τ A (𝒯.twist ξ)).m (lev L.K 𝒯.S J) fun g => zq ((∏ q ∈ J, x q) (b * g)) := by
  have hf : Y.Extends ((Algebra.TensorProduct.includeLeftRingHom (R := Qp p) (B := C)).comp A.x) := fun m =>
    (Artin.isUnit_jet A (a := A.x m) (by rw [A.r_x]; exact (Y.extends_seed m).ne_zero)).map Algebra.TensorProduct.includeLeftRingHom
  have line : Artin.HasEulerPolyAtTestPrimes hf (Z.jet L τ A (𝒯.twist ξ * 1)) :=
    Artin.hasEulerPolyAtTestPrimes_of_isTwist I hf (algebraMap (Qp p) _) (𝒯.isTwist ξ L.isReal_one) fun w => rfl
  have n := (I.jet τ A).norm L 𝒯 ξ hξ 1 L.isReal_one
  simp only [mul_one, Fields.TotallyRealLayer.ram_one, Set.union_empty] at line n
  have h0 (q) (m : q ∈ J) := (line q (hJ.probe q m)).2.1
  rw [n.kuriharaNumber_eq_moment (𝒯.new hJ) h0 hx]
  simpa using (n.shift (𝒯.new hJ) h0 (one_mem _) hx b).symm

theorem eq_one_of_pow (odd : Odd p) {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) {n : ℕ} (n0 : n ≠ 0) (e : u ^ n = 1) : u = 1 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p (Fact.out : p.Prime).ne_one
  have pr := PadicInt.prime_p (p := p)
  have hu : ¬ (p : ℤ_[p]) ∣ u := fun d => pr.not_dvd_one ((dvd_sub_right d).1 h)
  have := emultiplicity_pow_sub_pow_of_prime pr (h.trans (sub_dvd_pow_sub_pow _ _ (p ^ k))) (mt pr.dvd_of_dvd_pow hu) (n := m)
    fun d => hm (by simpa [ZMod.natCast_eq_zero_iff] using map_dvd PadicInt.toZMod d)
  rw [emultiplicity_pow_prime_pow_sub_pow_prime_pow pr odd h hu, ← pow_mul, e, one_pow, one_pow, sub_self] at this
  by_contra ne
  simpa [(FiniteMultiplicity.of_prime_left pr (sub_ne_zero.2 ne)).emultiplicity_eq_multiplicity] using this.symm

theorem half_eq {T} (hT : pPlaces p ⊆ T) {a b : L.G} (h : ∀ l ∈ Homs L.K T, l a = l b) : L.half zq a = L.half zq b := by
  obtain ⟨m, hm, e⟩ := TorAux.exists_log (L := L)
  obtain ⟨g, rfl⟩ := mul_left_surjective b a
  have m0 : m g = 0 := by simpa [hm.1] using h m (Homs.mono hT hm)
  have n1 : ‖((eps p g : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.norm_units _
  obtain ⟨n, n0, hn⟩ := ((padicLogarithm_eq_zero_iff ((norm_algebraMap' (Qp p) _).trans n1)).1
    (by rw [padicLog_algebraMap n1, ← e, m0]; simp)).exists_pow_eq_one
  have : D.sqrtEps (Subgroup.inclusion L.le g) = 1 := Units.ext (eq_one_of_pow D.p_odd (n := 2 * n) (by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.sqrtEps_spec.2.1]) (by omega) (by
    rw [pow_mul, ← Units.val_pow_eq_pow_val, D.sqrtEps_spec.1]
    exact Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective (by simpa using hn))))
  simp [Fields.TotallyRealLayer.half, this]

theorem unit_mul_jet_raw_mem_boundaryValues (I : Imports Z) (h𝒯 : 𝒯.Full) (A : Y.Jet) (hJ : Y.Probes L J) (φ) :
    (fun x => P.comp φ (unit Z 𝒯 A x.2.1 x.2.2 * (Z.jet L x.1 A (𝒯.twist (𝒯.θ Z.bd.toRoots x.2.2 * x.2.1))).raw 𝒯.S J)) ∈
      bv Z.bd Z.τ₀ 𝒯.X := by
  obtain ⟨x, hx⟩ := h𝒯 J hJ
  have hF := onTame hx
  have sh {τ ξ} (hξ : ξ ∈ 𝒯.X τ) := jet_raw_eq_moment_translate I A hJ hx hξ
  generalize ∏ q ∈ J, x q = F at hF sh
  have lv := isLevel_lev 𝒯.modulus.level J
  let μ (i) := Z.θB L (𝒯.l 𝒯.ell) (lev L.K 𝒯.S J) i ∘ₗ LinearMap.mulRight (Qp p) (up F) ∘ₗ
    LinearMap.mulLeft (Qp p) (fun g => (L.half zq g : Qp p)) ∘ₗ LinearMap.funLeft (Qp p) (Qp p) 𝒯.π
  have hμ (i) : BoundaryPointRing.IsMeasure (μ i) := fun ψ c r hr =>
    (I.bound L 𝒯 _ lv subset_lev i (fun g => (L.half zq g : Qp p) * ψ (𝒯.π g) * up F g)
      (((continuous_half L).mul (c.comp 𝒯.π.continuous)).mul (onTame_up hF).1) fun a b h => by
        rw [half_eq lv.2 h, (onTame_up hF).2 a b fun l k => h l k.1, show 𝒯.π a = 𝒯.π b from
          congrArg Multiplicative.ofAdd (funext fun j => h _ (Homs.mono subset_lev (𝒯.coord j).hom))]).1 r fun g =>
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_up id _) (hr _)) (norm_up F g)).trans_eq (by simp)
  obtain ⟨d, d0, s, hs, m⟩ := ((lat A φ).comp (Z.e L)).scale Z.bd
  obtain ⟨y, hy⟩ : ∃ y : ℕ → C, ∀ i, d * algebraMap _ C (φ (A.x (Z.e L i))) = y i := ⟨_, fun _ => rfl⟩
  simp only [hy] at m
  have y0 : Tendsto y cofinite (𝓝 0) := by
    simpa [hy] using (((continuous_algebraMap (Qp p) C).tendsto _).comp ((lin A φ).tendsto (isNull Z L))).const_mul d
  have le (i k) : ‖(algebraMap C Z.bd.F (y i) • BoundaryPointRing.series (μ i)).coeff k‖ ≤ ‖y i‖ :=
    (norm_mul_le_of_le (norm_algebraMap' _ _).le ((hμ i).norm_coeff k)).trans_eq (mul_one _)
  have le1 (i k) := (le i k).trans (BoundaryPointRing.norm_le_of_integral Z.bd (BoundaryPointRing.integral_of_mem Z.bd hs (m i)))
  choose a ha using fun k => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (le · k) (tendsto_zero_iff_norm_tendsto_zero.1 y0))
  refine mem_boundaryValues (a := a) d0 ⟨1, fun k => norm_hasSum_le (ha k) zero_le_one (le1 · k)⟩ fun τ ξ hξ => ?_
  have e := (hasSum_ev_of_coeff (b := a) zero_le_one le1 ha ξ).tsum_eq
  simp only [ev_smul, (hμ _).ev_series, ← Algebra.smul_def] at e
  obtain ⟨n₀, h⟩ := I.value L 𝒯 τ ξ hξ 1 Fields.TotallyRealLayer.isCyc_one
  simp only [mul_one] at h
  obtain ⟨⟨c, M, c1, c2⟩, h⟩ := h _ lv subset_lev
  have eμ (i) : (μ i fun g => ξ g) = Z.θB L (𝒯.l 𝒯.ell) (lev L.K 𝒯.S J) i fun g => 𝒯.twist ξ g * zq (F g) := rfl
  simp only [eμ] at e
  rw [← e]
  refine ⟨_, Z.bd.takes_tsum hs m (Nat.cofinite_eq_atTop ▸ y0) ⟨c, M, c1, Set.range_subset_iff.2 fun i => c2 ⟨i, F, hF, rfl⟩⟩,
    eventually_inf_principal.2 ((eventually_ge_atTop n₀).mono fun n hn ht => ?_)⟩
  have := h n hn ht F hF ⟨⟨fun a => φ (A.x a), (lin A φ).add⟩, fun o a => ((lin A φ).smul o a).trans (algebraMap_smul _ _ _)⟩
    (lin A φ).cont _ rfl
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_mul] at this
  simp only [← hy, mul_assoc, tsum_mul_left, this, unit, comp_tmul_mul]
  rw [sh (mul_mem_X (θ := 𝒯.θ Z.bd.toRoots n) (finOrder_θ _ _ n) hξ) (Z.b L n), comp_jet]
  rfl

end ArtinSoluble.D.Tests.MomentBoundaryValues
