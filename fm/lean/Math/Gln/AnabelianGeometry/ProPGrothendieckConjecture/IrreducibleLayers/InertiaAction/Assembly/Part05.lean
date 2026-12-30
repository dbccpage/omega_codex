import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n}
section
variable (cc : MarkedExtensions₂.SurfaceGroupCuspidalElements) (U : Up X)
include cc
theorem mem_movingCuspNormalizer_iff {x : U.E} : x ∈ MovingCuspNormalizer U ↔ ∀ s, KernelConj U.A.N x (U.A.N.S.c (Fin.last n) (ofAdd s)) = U.A.N.S.c (Fin.last n) (ofAdd (X.χ (X.M.π (U.A.N.π x)) * s)) := by
  have a : ∀ {x : U.E}, (∀ s, KernelConj U.A.N x (U.A.N.S.c (Fin.last n) (ofAdd s)) = U.A.N.S.c (Fin.last n) (ofAdd (X.χ (X.M.π (U.A.N.π x)) * s))) → x ∈ MovingCuspNormalizer U := fun {x} h =>
    Subgroup.mem_set_normalizer_iff.2 fun y => ⟨by rintro ⟨s, rfl⟩; exact ⟨_, (congrArg _ (h s.toAdd).symm).trans (j_kernelConj _ _ _)⟩, fun ⟨s, e⟩ => ⟨ofAdd ((X.χ (X.M.π (U.A.N.π x)))⁻¹.1 * s.toAdd), by
      refine (MulAut.conj x).injective (((j_kernelConj _ _ _).symm.trans (congrArg _ (h _))).trans ?_)
      rwa [Units.mul_inv_cancel_left]⟩⟩
  refine ⟨fun h s => ?_, a⟩
  obtain ⟨e, ⟨-, m⟩, o⟩ := exists_mem_subgroupD_proj_eq U.A (U.A.N.π x)
  obtain ⟨q, k⟩ := (U.A.N.ex (x * e⁻¹)).1 (by simp [o])
  obtain ⟨t, w⟩ := (Subgroup.mem_set_normalizer_iff.1 (show U.A.N.j q ∈ MovingCuspNormalizer U from k ▸ mul_mem h (inv_mem (a m))) _).1 ⟨ofAdd 1, rfl⟩
  obtain ⟨-, -, u, rfl⟩ := (cc p g _ _ U.A.N.S U.fo.hy).2.2.1 (Fin.last n) _ (ofAdd 1) t q (by simp) (U.A.N.inj (by simpa using w.symm))
  rw [← o, eq_mul_of_mul_inv_eq k.symm, map_mul, MulAut.mul_apply, m, kernelConj_j_eq_conj, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]; rfl
theorem movingCuspNormalizer_profinite : Pf (MovingCuspNormalizer U) :=
  have : IsClosed (MovingCuspNormalizer U : Set U.E) := by
    rw [show (MovingCuspNormalizer U : Set U.E) = {x | _} from Set.ext fun x => mem_movingCuspNormalizer_iff cc U, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (continuous_kernelConj_apply _ continuous_id continuous_const) ((U.A.N.S.c _).continuous.comp (continuous_ofAdd.comp
      ((Units.continuous_val.comp (U.fo.ct.comp U.A.N.π.continuous)).mul continuous_const)))
  haveI := isCompact_iff_compactSpace.1 this.isCompact
  {}
theorem movingCuspNormalizer_surjective (x : X.E) : ∃ e : MovingCuspNormalizer U, U.A.N.π e = x := (exists_mem_subgroupD_proj_eq U.A x).elim fun e h => ⟨⟨e, (mem_movingCuspNormalizer_iff cc U).2 h.1.2⟩, h.2⟩
theorem last_cusp_mem_movingCuspNormalizer (s) : U.A.N.j (U.A.N.S.c (Fin.last n) s) ∈ MovingCuspNormalizer U := (mem_movingCuspNormalizer_iff cc U).2 fun t => by
  rw [kernelConj_j_eq_conj, Mx_proj_comp_j, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]; simp
theorem eq_last_cusp_of_mem_movingCuspNormalizer_ker {x : U.E} (h : x ∈ MovingCuspNormalizer U) (o : U.A.N.π x = 1) : ∃ s, U.A.N.j (U.A.N.S.c (Fin.last n) s) = x := by
  obtain ⟨q, rfl⟩ := (U.A.N.ex x).1 o
  have := (mem_movingCuspNormalizer_iff cc U).1 h 1
  rw [kernelConj_j_eq_conj] at this
  obtain ⟨-, -, u, rfl⟩ := (cc p g _ _ U.A.N.S U.fo.hy).2.2.1 _ _ _ _ q (by simp) this
  exact ⟨u, rfl⟩
end
theorem j_range_eq_pi_ker : X.M.j.toMonoidHom.range = X.M.π.toMonoidHom.ker := Subgroup.ext fun e => (X.M.ex e).symm
section
variable {Γ B : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ] [Group B] [TopologicalSpace B] [Pf B] (k : K1) {q : Γ →* B} (c : Continuous q) (s : Function.Surjective q) {ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {G : Subgroup B}
omit [Pf Γ] in
theorem point_apply_eq_of_eventuallyEq (z : IsSemisimplePoint ζ) {f h : Γ → ℂ_[p]} (e : f =ᶠ[𝓝 1] h) : ζ f = ζ h := sub_eq_zero.1 ((map_sub ζ f h).symm.trans (z.2.1 _ (e.mono fun _ => sub_eq_zero.2)))
include k c s
theorem commutesModuloSubgroup_comap_ker (z : IsSemisimplePoint ζ) (h : CommutesModuloSubgroup (ζ ∘ₗ LinearMap.funLeft _ _ q) G ⊥) : CommutesModuloSubgroup ζ (G.comap q) q.ker := fun f a b e m => by
  obtain ⟨l, u, v⟩ := ((k p Γ).2.2.2 B q c).2.2 s f a b
  rw [point_apply_eq_of_eventuallyEq z v, point_apply_eq_of_eventuallyEq z ((Continuous.tendsto' (f := fun x => e * x * e⁻¹) (by fun_prop) 1 1 (by simp)).eventually v)]
  refine .trans (congrArg ζ (funext fun x => ?_)) (h l u (.of_forall fun y o => by rw [Subgroup.mem_bot.1 o, mul_one]) _ m)
  simp [LinearMap.funLeft_apply]
theorem commutesModuloSubgroup_funLeft_of_comap {J J'} (h : CommutesModuloSubgroup ζ (G.comap q) J) (l : J ≤ Subgroup.comap q J') : CommutesModuloSubgroup (ζ ∘ₗ LinearMap.funLeft _ _ q) G J' := fun f a b e m => by
  obtain ⟨e, rfl⟩ := s e
  refine .trans (congrArg ζ (funext fun x => ?_)) (h _ (((k p Γ).2.2.2 B q c).1 f a) ((((c.prodMap c).tendsto' 1 1 (by simp [Prod.ext_iff])).eventually b).mono fun y o i => by simpa using o (l i)) e m)
  simp [LinearMap.funLeft_apply]
end
theorem eventually_action_mem_iff (O : OpenSubgroup X.F) : ∀ᶠ e in 𝓝 (1 : X.E), ∀ y, KernelConj X.M e y ∈ O ↔ y ∈ O := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : X.E)) (P := fun e y => y⁻¹ * KernelConj X.M e y ∈ O) fun y _ =>
    ((continuous_snd.inv.mul (continuous_kernelConj_apply X.M continuous_fst continuous_snd)).tendsto' _ 1 (by simp)).eventually_mem O.mem_nhds_one
  exact this.mono fun e h y => by simpa using O.toSubgroup.mul_mem_cancel_right (y := y) (h y trivial)
theorem am_ho (th : AdmissibleSpaceThickening) (o : p ≠ 2) {O : OpenSubgroup X.F} {l : X.F → ℂ_[p]} (h : IsZeroExtendedHom O.toSubgroup l) : IsAdmissibleFunction O l := by
  classical
  let i : X.F → ℚ_[p] := (O : Set X.F).indicator 1
  have e : ∀ t : X.F → X.F, (∀ y, t y ∈ O ↔ y ∈ O) → ∀ f ∈ ℚ_[p] ∙ i, f ∘ t ∈ ℚ_[p] ∙ i := fun t a f m => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    convert m using 1; ext y; simp [i, Set.indicator, a]
  have d : ∀ f ∈ ℚ_[p] ∙ i, Continuous f ∧ ∀ y ∉ O, f y = 0 := fun f m => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact ⟨(O.isClopen.continuous_indicator continuous_const).const_smul c, fun y u => by simp [i, Set.indicator, u]⟩
  obtain ⟨S, a, -, b⟩ := th p g n X O o (ℚ_[p] ∙ i) ⟨inferInstance, fun f m => ⟨(d f m).1, (d f m).2, fun x u => ⟨e _ (fun y => O.toSubgroup.mul_mem_cancel_left u) f m, e _ (fun y => O.toSubgroup.mul_mem_cancel_right u) f m⟩⟩,
    (eventually_action_mem_iff O).mono fun x => e _⟩
  · refine ⟨inferInstance, S, a, b l h.1.continuousOn fun u v w => ?_⟩
    obtain ⟨w1, w2⟩ := w i (Submodule.mem_span_singleton_self _)
    have i1 : ∀ y : O, i y = 1 := fun y => Set.indicator_of_mem y.2 _
    have l1 : ∀ x y : O, l (x * y) = l x + l y := fun x y => h.2.2 _ x.2 _ y.2
    simp only [i1, mul_one, Finsupp.sum] at w1 w2
    simp only [Finsupp.sum, l1, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, w2, mul_zero, zero_smul, zero_add]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.sum_mul, w1, zero_mul, zero_smul, Finset.sum_const_zero]
theorem character_mem_matrixCoefficients {Γ : Type} [Group Γ] [TopologicalSpace Γ] (η : Γ →* ℤ_[p]ˣ) (c : Continuous η) : ch η ∈ MatrixCoefficientGerms p Γ := Submodule.subset_span
  ⟨1, fun e => .scalar _ ((η e : ℤ_[p]) : ℚ_[p]), 0, 0, ⟨⊤, (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p]) |>.comp c))).continuousOn, by simp, fun a _ b _ => by simp⟩,
    .of_forall fun e => by simp⟩
theorem up_gm {D} (h : X.IsGeometricSubgroup D) (U : Up X) : U.fo.IsGeometricSubgroup (up D U) :=
  ⟨h.1.comap _, h.2.1.preimage U.A.N.π.continuous, fun q => show U.A.N.π _ ∈ D from (Mx_proj_comp_j U.A.N q).symm ▸ one_mem D, fun _ m => h.2.2.2 _ m⟩
theorem cuspTowerSemisimplePointStatement_of_steps (cc : MarkedExtensions₂.SurfaceGroupCuspidalElements) (k1 : K1) (k4 : K4) (th : AdmissibleSpaceThickening) (cf : TracesFixedStatement) (x2 : X2) (xn : CyclicExtensionStatement) (e1 : E1) (hl : FreeFactorsInOpenSubgroups) (f1 : F1) : CuspTowerSemisimplePointStatement := by
  intro p _ g X D o ⟨i, gm, _⟩ U V Y ζ g0 g1 g2 z iv O l oO hO y
  have := movingCuspNormalizer_profinite cc U
  let q : MovingCuspNormalizer U →ₜ* X.E := U.A.N.π.comp ⟨(MovingCuspNormalizer U).subtype, continuous_subtype_val⟩
  have pz := fun (B : Type) [Group B] [TopologicalSpace B] [Pf B] a c => ((k1 p (MovingCuspNormalizer U)).2.2.2 B a c).2.1
  have z1 := pz _ q.toMonoidHom q.continuous ζ z
  have c0 := cf p g 0 X ⊤ o _ ℂ_[p] z1 D gm g0 (commutesModuloSubgroup_funLeft_of_comap k1 q.continuous (movingCuspNormalizer_surjective cc U) iv (j_range_eq_pi_ker (X := X) ▸ le_rfl))
  have h0 := (e1 p g 0 X ⊤ o _ ℂ_[p] z1 c0).2 (by have := X.hy; omega)
  obtain ⟨ξ, w, j1, j2⟩ := xn p g 0 X ⊤ o (MovingCuspNormalizer U) q ⟨(U.A.N.j.comp (U.A.N.S.c _)).toMonoidHom.codRestrict _ (last_cusp_mem_movingCuspNormalizer cc U), (U.A.N.j.comp (U.A.N.S.c _)).continuous.subtype_mk _⟩ D ζ _ i gm (movingCuspNormalizer_surjective cc U)
    (fun x => ⟨⟨fun a => (eq_last_cusp_of_mem_movingCuspNormalizer_ker cc U x.2 a).imp fun _ => Subtype.ext, by rintro ⟨s, rfl⟩; exact Mx_proj_comp_j _ _⟩, fun s => Subtype.ext ((j_kernelConj _ _ _).symm.trans (congrArg _ ((mem_movingCuspNormalizer_iff cc U).1 x.2 s)))⟩) rfl z c0 h0 iv
  have bs : ∀ f : MovingCuspNormalizer U → ℂ_[p], (∀ a b, nb U b = 1 → f (a * b) = f a) → IsLocallyInvariantUnder (X.M.π.comp q).toMonoidHom.ker f := fun f h => .of_forall fun a => h _ _
  have z2 := pz _ (MovingCuspNormalizer U).subtype continuous_subtype_val ξ w
  have i2 := j_range_eq_pi_ker (X := U.fo) ▸ commutesModuloSubgroup_comap_ker k1 U.A.N.π.continuous U.A.N.surj z2 (commutesModuloSubgroup_funLeft_of_comap k1 q.continuous (movingCuspNormalizer_surjective cc U) j1 bot_le)
  have i3 := x2 p g 1 U.fo ⊤ o _ ℂ_[p] z2 _ _ (f1 p g 0 X ⊤ o U ξ _ i w ((j2 _ (character_mem_matrixCoefficients (X.χ.comp (nb U)) (U.fo.ct.comp q.continuous)) (bs _ fun a b h => by simp only [ch, MonoidHom.comp_apply, map_mul, h, map_one, mul_one])).trans h0) rfl
    (cf p g 1 U.fo ⊤ o _ ℂ_[p] z2 _ (up_gm gm U) g1 i2)) i2
  have z3 := pz _ Y.l.toMonoidHom Y.l.continuous ξ w
  have i4 := j_range_eq_pi_ker (X := V.fo) ▸ commutesModuloSubgroup_comap_ker k1 V.A.N.π.continuous V.A.N.surj z3 (G := up D U) (by
    convert i3 using 1; ext f; exact congrArg ξ (funext fun x => congrArg f (Y.sec x)))
  obtain ⟨W, m, m1, rfl⟩ := (hl p g 2 V.fo ⊤ o two_ne_zero).2 Y.T Y.S Y.t ⟨O, oO⟩ l Y.inj hO
  have co : (fun e => m (KernelConj V.A.N e (Y.t y))) ∈ MatrixCoefficientGerms p V.E := by
    by_cases u : Y.t y ∈ W
    · exact (k4 p g 2 V.fo W o _ ℂ_[p] z3 m (am_ho th o m1)).1 .id _ u
    · exact ((k1 p V.E).1.2 0 (zero_mem _)).2.1 _ ((eventually_action_mem_iff (X := V.fo) W).mono fun e h => m1.2.1 _ (mt (h _).1 u))
  simp only [Function.comp, Y.act]
  exact (j2 _ (((k1 p (MovingCuspNormalizer U)).2.2.2 _ Y.l.toMonoidHom Y.l.continuous).1 _ co) (bs _ fun a b h => by
    change m (KernelConj _ (Y.l _) _) = m (KernelConj _ (Y.l _) _)
    rw [← Y.act, ← Y.act, map_mul, Y.one h, mul_one])).symm.trans
    ((e1 p g 2 V.fo ⊤ o _ ℂ_[p] z3 (cf p g 2 V.fo ⊤ o _ ℂ_[p] z3 _ (up_gm (up_gm gm U) V) g2 i4)).1 _ m W.isOpen m1 _)
end ProPGrothendieck.IR.J2
