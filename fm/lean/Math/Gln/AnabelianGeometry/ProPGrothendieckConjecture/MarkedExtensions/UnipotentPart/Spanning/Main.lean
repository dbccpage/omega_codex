import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.NonScalarElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.Transvections

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A
open scoped MvPowerSeries.WithPiTopology
theorem map_transvection_extend_apply {h : ℕ} (s : Fin (h + 1)) {A B : Type} [Field A] [Field B] (f : A →+* B) (c : A) (v : _ → ℤ) (i j) :
    f ((1 + c • tv (Function.extend (bsE s) (fun i => (v i : A)) 0)) (bsE s i) (bsE s j)) = (1 + f c • tv fun i => (v i : B)) i j := by
  have q := (complIndexEmbedding_injective s).extend_apply (fun i => (v i : A)) 0
  have : f (((Matrix.J _ A).mulVec (Function.extend (bsE s) (fun i => (v i : A)) 0)) (bsE s j)) = (Matrix.J _ B).mulVec (fun i => (v i : B)) j := by
    rcases j with j | j
    · exact (congrArg f ((J_mulVec_inl _ _).trans (congrArg _ (q (.inr j))))).trans (by simp [J_mulVec_inl])
    · exact (congrArg f ((J_mulVec_inr _ _).trans (q (.inl j)))).trans (by simp [J_mulVec_inr])
  simp [tv, Matrix.vecMulVec_apply, q, this, Matrix.one_apply, (complIndexEmbedding_injective s).eq_iff, apply_ite f]
theorem existsLargeSubgroupClass_of (r0 : R0) (_fe : UniversalCharacterExists) (zv : CocyclesFromValues) (_bu : BU) (ls : ClosedSubgroupChains) (sv : PowerSeriesCharacterStatement) (b1 : B1) : ExistsLargeSubgroupClass := by
  intro p _ g Y W hp ax hZ hχ dn
  by_cases! e0 : ∀ L : ProfiniteLayer W, Set.range L.j ≠ W.Z
  · refine ⟨{⊥}, ⟨⟨_, rfl⟩, ?_⟩, fun L h => (e0 L h).elim⟩
    rintro _ rfl
    exact ⟨⟨bot_le, isClosed_singleton, isOpen_normalizer_of_isOpen (H := ⊤) isOpen_univ (by simp)⟩, eq_bot_iff.2 (Subgroup.topologicalClosure_minimal _ (by simp) isClosed_singleton), fun _ _ _ _ => bot_inf_eq _⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 2 := ⟨g - 2, by have := Y.hy; omega⟩
  obtain ⟨s, θ₀, u, z₀, c0, t0, u1, u2, z1, y₁, y₂, v1, v2, v3⟩ := b1 p _ Y W hp ax hZ hχ dn
  obtain ⟨l, l1, -⟩ := id dn
  obtain ⟨o, oi⟩ := r0.1 p
  set x := Sum.elim Y.M.S.a Y.M.S.b with hx
  set κ := KernelConj Y.M
  have kc : ∀ e, Continuous (κ e) := fun e => continuous_kernelConj_apply Y.M continuous_const continuous_id
  let ι : ℤ_[p] →+* o := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).codRestrict o (r0.2 p o 0 oi).2.2.2.1
  have ci : Continuous ι := ((continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val).subtype_mk _
  have ii : Function.Injective (o.subtype.comp ι) := (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective
  have cm : Continuous (MvPowerSeries.map (σ := Unit) ι) := continuous_pi fun d => ci.comp (continuous_apply d)
  let θ : Y.F →* MvPowerSeries Unit o := (PowerSeries.map ι).toMonoidHom.comp θ₀
  have ct : Continuous θ := cm.comp c0
  have tx : ∀ i, θ (x i) = if i = .inl s then 1 + PowerSeries.X else 1 := fun i => by
    show PowerSeries.map ι (θ₀ _) = _
    rw [t0]; split_ifs <;> simp
  have bn : ∀ y, θ y = PowerSeries.map ι (PowerSeries.binomialSeries ℤ_[p] (l (.inl s) y).toAdd) := fun y => congrArg (PowerSeries.map ι) (continuous_hom_ext_generators (A := MvPowerSeries Unit ℤ_[p]) Y.M.S
    (f' := ⟨⟨fun y => PowerSeries.binomialSeries ℤ_[p] (l (.inl s) y).toAdd, by simp⟩, by simp [PowerSeries.binomialSeries_add]⟩) c0
    (continuous_pi fun d => ((PadicInt.continuous_choose (d ())).comp (l _).continuous).smul continuous_const) (fun i => by
      show θ₀ (x i) = PowerSeries.binomialSeries ℤ_[p] (l (.inl s) (x i)).toAdd
      rw [t0, l1]
      split_ifs
      · simpa using (PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 1).symm
      · simp) y)
  obtain ⟨L₀, e0⟩ := e0
  obtain ⟨φ, ψ, f1, f2, f3, f4⟩ := exists_equivariant_inverse_homs hZ L₀ e0
  obtain ⟨a, ⟨J, j1, j2⟩, -⟩ := zv p _ W hp ax
    { O := Y.F, h := h, d := L₀.d, S := Y.M.S, j := Y.M.j, κ := κ, l := L₀.l.comp ψ, inj := Y.M.inj, act := j_kernelConj _, ex := fun e => hχ ▸ Y.M.mark e _ (j_kernelConj _ e),
      fib := ⟨fun q => hZ.ge (Mx_proj_comp_j _ q), .of_forall fun z m => (Y.M.ex z).1 (hZ.le m)⟩, onto := L₀.onto.comp fun y => ⟨_, f2 y⟩,
      ker := fun y => (L₀.ker _).trans ⟨fun k => f1 y ▸ un_map_of_equivariant φ f3 k, un_map_of_equivariant ψ f4⟩, four := L₀.four } o Unit θ 1 oi ct continuous_const
  change Y.F → Fin (h + 2) ⊕ Fin (h + 2) → _ at J
  obtain ⟨p1, p2, p3⟩ := exists_cocycle_basis_powerSeries s x θ ct tx a J j1
  have cz : ∀ k y, MvPowerSeries.constantCoeff (J y k) = ι (l k y).toAdd := fun k y => by
    have : _ = ∑ i, MvPowerSeries.constantCoeff (J y i) * ι (l k (x i)).toAdd := j2 (fun y : Y.F => ι (l k y).toAdd) ⟨ci.comp (l k).continuous, fun (y z : Y.F) => by
      show _ = _ + PowerSeries.constantCoeff (θ y) * _
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bn, PowerSeries.coeff_map]; simp⟩ y
    simpa [l1, -Fintype.sum_sum_type] using this.symm
  clear a j1 j2 f1 f2 f3 f4 φ ψ e0 L₀
  have ex : ∀ w, IsContinuousCocycle₃ θ w → ∀ y, θ y = 1 → w y = ∑ k, J y (bsE s k) * w (x (bsE s k)) := fun w a y b => by
    rw [p2 w a, (mul_eq_zero.1 ((p3 y).symm.trans (sub_eq_zero.2 b))).resolve_right PowerSeries.X_ne_zero, zero_mul, zero_add]
  let Γ : Subgroup Y.E := ⟨⟨⟨{e | ∀ y, l (.inl s) (κ e y) = l (.inl s) y}, fun a b y => by rw [map_mul, MulAut.mul_apply, a, b]⟩, by simp⟩, fun {e} a y => by rw [← a]; simp⟩
  have g1 : ∀ e ∈ Γ, ∀ y, θ (κ e y) = θ y := fun e a y => by rw [bn, bn, a]
  have g2 : ∀ e ∈ Γ, ∀ w, IsContinuousCocycle₃ θ w → IsContinuousCocycle₃ θ (w ∘ κ e) := fun e a w b => ⟨b.1.comp (kc e), fun y z => by simp [b.2, g1 e a]⟩
  have g3 : ∀ e ∈ Γ, ∀ i, θ (κ e (x (bsE s i))) = 1 := fun e a i => by rw [g1 e a, tx, if_neg (complIndexEmbedding_ne s i).1]
  let M := PowerSeries.map o.subtype
  let ρ : Γ →* doubledSquareMatrix (PowerSeries (PadicAlgCl p)) (h + 1) := M.mapMatrix.toMonoidHom.comp ⟨⟨fun e => .of fun i k => J (κ e.1⁻¹ (x (bsE s i))) (bsE s k), Matrix.ext fun i k => by simp [p1]⟩,
    fun a b => Matrix.ext fun i k => by simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using ex _ (g2 _ (inv_mem b.2) _ (p1 k).1) _ (g3 _ (inv_mem a.2) i)⟩
  have r1 : ∀ (e : Γ) i k, ρ e⁻¹ i k = M (J (κ e (x (bsE s i))) (bsE s k)) := fun e i k => congrArg (fun e => M (J (κ e _) _)) (inv_inv e.1)
  have r2 : ∀ (e : Γ) i k, bsC (ρ e⁻¹) i k = algebraMap ℚ_[p] _ (l (bsE s k) (κ e (x (bsE s i)))).toAdd := fun e i k =>
    (congrArg PowerSeries.constantCoeff (r1 e i k)).trans (congrArg Subtype.val (cz _ _))
  obtain ⟨T, bg, hT⟩ := exists_bg_span_map_eq_top ls hp W ρ (by
      simp only [Γ, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_eq ((l _).continuous.comp (continuous_kernelConj_apply Y.M continuous_id continuous_const)) continuous_const)
    (fun i k j => continuous_subtype_val.comp ((continuous_apply _).comp ((p1 k).1.1.comp (continuous_kernelConj_apply Y.M continuous_subtype_val.inv continuous_const)))) (fun v => by
      obtain ⟨e, c, c0, k⟩ := exists_action_eq_transvection hZ hp ax hχ dn (Function.extend (bsE s) (fun i => v i) 0)
      refine ⟨(⟨e, continuous_hom_ext_generators Y.M.S (f := (l _).toMonoidHom.comp (κ e).toMonoidHom) (f' := (l _).toMonoidHom) ((l _).continuous.comp (kc e)) (l _).continuous fun i =>
        toAdd.injective (Subtype.ext ((k _ _ (l1 _) i).trans ?_))⟩ : Γ)⁻¹, algebraMap _ _ c, by simpa using c0, Matrix.ext fun i j => ?_⟩
      · show _ = ((l (.inl s) (x i)).toAdd : ℚ_[p])
        by_cases q : i = .inl s <;> simp [q, l1, tv, Matrix.vecMulVec_apply, J_mulVec_inl, Function.extend_apply' _ _ _ fun ⟨k, e⟩ => (complIndexEmbedding_ne s k).2 e]
      · rw [r2, k _ _ (l1 _), map_transvection_extend_apply])
    ⟨le_rfl, ax.2.2.1, isOpen_normalizer_of_isOpen (H := ⊤) isOpen_univ fun e _ y a => ax.1.conj_mem y a e⟩ (⟨u, u2 _⟩ : Γ)⁻¹ (inv_mem u1)
    (Matrix.ext fun i k => by rw [r2, u2, l1, Matrix.one_apply]; by_cases q : i = k <;> simp [q, (complIndexEmbedding_injective s).eq_iff]) fun c e => v3 (by
      have w : IsContinuousCocycle₃ θ (PowerSeries.map ι ∘ z₀) := ⟨cm.comp z1.1, fun y z => (congrArg (PowerSeries.map ι) (z1.2 y z)).trans (by rw [map_add, map_mul]; rfl)⟩
      have : ∀ y, θ₀ y = 1 → PowerSeries.map (o.subtype.comp ι) (z₀ (κ u y)) = c * PowerSeries.map (o.subtype.comp ι) (z₀ y) := fun y a => by
        have b : θ y = 1 := (congrArg (PowerSeries.map ι) a).trans (map_one _)
        show M (((PowerSeries.map ι ∘ z₀) ∘ κ u) y) = c * M ((PowerSeries.map ι ∘ z₀) y)
        rw [ex _ (g2 u (u2 _) _ w) y b, ex _ w y b, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Function.comp_apply, ex _ w _ (g3 u (u2 _) i), map_mul, map_mul, map_sum, mul_left_comm]
        simp [← r1 ⟨u, u2 _⟩, e, Matrix.one_apply, -Fintype.sum_sum_type]
      exact PowerSeries.map_injective _ ii (by rw [map_mul, map_mul, this _ v1, this _ v2]; ring))
  refine ⟨T, bg, fun L e hl N m fx => ?_⟩
  obtain ⟨φ, ψ, f1, f2, f3, -⟩ := exists_equivariant_inverse_homs hZ L e
  let b := algebraMap (PowerSeries (PadicAlgCl p)) (FractionRing (PowerSeries (PadicAlgCl p)))
  have b0 : b PowerSeries.X ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 PowerSeries.X_ne_zero
  have b2 : b.comp M PowerSeries.X ≠ 0 := by simpa [M] using b0
  have n : N ≤ Γ := fun u a y => toAdd.injective (ii (by
    simpa [f3, f1] using congrFun (fx u a (fun y => o.subtype.comp ι (l (.inl s) (φ y)).toAdd) ⟨continuous_subtype_val.comp (ci.comp ((l _).continuous.comp φ.continuous)), by simp⟩) (ψ y)))
  have k : ∀ (u : N) y, θ (φ (L.κ u y)) = θ (φ y) := fun u y => by rw [f3, g1 _ (n u.2)]
  refine sv p _ W hp ax L N o Unit _ (θ.comp φ.toMonoidHom) (b.comp M) oi fx (ct.comp φ.continuous) (fun y a => (bn _).trans (by
      rw [show l (.inl s) (φ.toMonoidHom y) = 1 from hl y a ((l _).comp φ)]; simp)) ⟨ψ (x (.inl s)), fun a => b2 (by simpa [f1, tx] using a)⟩
    (sa_of_span_basis_matrices_eq_top (fun i => ψ (x (bsE s i))) (fun k y => J (φ y) (bsE s k)) (fun k => ⟨(p1 k).1.1.comp φ.continuous, fun y z => by simpa using (p1 k).1.2 _ _⟩) (fun w a => ?_) k
      (fun u w a => ⟨a.1.comp ((ψ.continuous.comp ((kc u).comp φ.continuous)).congr fun y => (congrArg ψ (f3 u y).symm).trans (f2 _)), fun y z => ?_⟩) (top_le_iff.1 ((hT N m _ b b0).ge.trans (Submodule.span_mono ?_))))
  · refine Submodule.mem_span_singleton.2 ⟨b.comp M (w (ψ (x (.inl s)))) / b.comp M PowerSeries.X, funext fun y => ?_⟩
    have c := congrArg (b.comp M) (p2 (w ∘ ψ) ⟨a.1.comp ψ.continuous, fun y z => by simpa [f1] using a.2 (ψ y) (ψ z)⟩ (φ y))
    have d := congrArg (b.comp M) (p3 (φ y))
    simp only [map_add, map_mul, map_sum, map_sub, map_one, Function.comp_apply, f2] at c d
    show _ * (b.comp M (θ (φ y)) - 1) = _
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, c, d, mul_comm (b.comp M (w _)), add_sub_cancel_right]
    field_simp
  · exact (congrArg w (map_mul (L.κ u) y z)).trans ((a.2 _ _).trans (congrArg (_ + · * _) (k u y)))
  · rintro _ ⟨u, a, rfl⟩
    exact ⟨⟨_, inv_mem a⟩, Matrix.ext fun i k => congrArg (fun y => b (M (J y _))) ((f3 _ _).trans (congrArg _ (f1 _)))⟩
end ProPGrothendieck.MarkedExtensions₂.B
