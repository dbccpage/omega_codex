import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.ClosedFieldFrame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.KernelPreservation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p}
  {e : X.Au → ℤ_[p]} {a : ℂ_[p]}

theorem t1_one (h : A.IsPadicClass p e) : e 1 = 0 := by simpa using h.1 1 (one_mem _) 1 (one_mem _)

theorem surjective_of_Hz_of_norm_eq_one (p2 : p ≠ 2) (h : A.IsPadicClass p e) {s : X.Au} (hs : ‖e s‖ = 1) : e.Surjective := by
  obtain ⟨S, -, hJ, τ, hτ, ht⟩ := A.lv
  let F := IntermediateField.adjoin ℚ_[p] (S ∪ X.ConstantField₃)
  have : IsGalois F X.Ω := isGalois_intermediateField_of_mem ev_holds₂ p2 ht (IntermediateField.subset_adjoin _ _ (Or.inl hτ))
  have m : ∀ g : X.Ω ≃ₐ[F] X.Ω, g.restrictScalars ℚ_[p] ∈ A.J := fun g =>
    hJ.ge (mem_Fx_iff_forall_apply_eq.2 fun x o => g.commutes ⟨x, IntermediateField.subset_adjoin _ _ o⟩)
  let φ : (X.Ω ≃ₐ[F] X.Ω) →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun g => Multiplicative.ofAdd (e (g.restrictScalars ℚ_[p])))
    fun g g' => congrArg Multiplicative.ofAdd (h.1 _ (m g) _ (m g'))
  have c : Continuous φ := by
    refine continuous_of_continuousAt_one φ fun W w => ?_
    rw [map_one] at w
    obtain ⟨H, o, r⟩ := h.2.2 W w
    obtain ⟨T, f, k⟩ := o.2.1
    obtain ⟨U, u⟩ := exists_openSubgroup_mem_iff_mem_fixing (F := F) f
    refine mem_map.2 <| mem_of_superset (U.isOpen.mem_nhds U.one_mem) fun g d => r _ (k _ (mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (mem_Fx_iff_forall_apply_eq.1 ((u g).1 d) x) (mem_Fx_iff_forall_apply_eq.1 ((go_geo A).1 (m g)) x)))
  have sJ : s ∈ A.J := by_contra fun n => by simp [h.2.1 s n] at hs
  let g : X.Ω ≃ₐ[F] X.Ω := { s.toRingEquiv with commutes' := fun x => apply_eq_self_of_mem_Fx_of_mem_adjoin (hJ.le sJ) x.2 }
  have cl : IsClosed (Set.range fun g => (φ g).toAdd) := (isCompact_range (continuous_toAdd.comp c)).isClosed
  obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.2 hs
  have d : DenseRange fun n : ℕ => (n : ℤ_[p]) * e s :=
    (Function.Surjective.denseRange (f := (· * e s)) fun x => ⟨x * u⁻¹.1, by simp [← hu]⟩).comp PadicInt.denseRange_natCast (by fun_prop)
  intro x
  obtain ⟨k, hk⟩ := closure_minimal (t := Set.range fun g => (φ g).toAdd) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨g ^ n, by simp only [map_pow, toAdd_pow, nsmul_eq_mul]; rfl⟩) cl (d x)
  exact ⟨_, hk⟩

theorem t1_op (A : CurveWithCusps X) : A.IsCoveringGroup A.J := ⟨le_rfl, (go_geo A).2, fun _ _ _ _ m _ => m⟩

theorem kernel_le_curveGroup_inertia (A : CurveWithCusps X) : A.K ≤ A.J := sInf_le (t1_op A)

theorem t1_K (h : A.IsPadicClass p e) : ∀ k ∈ A.K, e k = 0 := fun k m => by_contra fun n => by
  obtain ⟨H, o, r⟩ := h.2.2 _ (isOpen_compl_singleton.mem_nhds (Ne.symm n))
  exact r k ((sInf_le o : A.K ≤ H) m) rfl

theorem t1_res {s : X.Au} (m : s ∈ A.J) : X.res s = 1 := res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 m)

theorem exists_classValue_of_sheet (l1 : L1) (p2 : p ≠ 2) (sh : A.IsDiscSheet₂ t V ρ b) (h : A.IsPadicClass p e) (z : A.Z0 V e) : ∃ a, A.HasValueAtPlace₅ t V e a := by
  obtain ⟨sa, al⟩ := (l1 p X p2 A t V ρ b sh).1
  obtain ⟨c, φ, o⟩ := al _ h
  obtain rfl := (((l1 p X p2 A t V _ _ sa).2 p X.ζ _ X.ep h).2 c _ o.2).1.2 z
  exact ⟨_, _, _, φ, o, rfl⟩

theorem t1_z0 (l1 : L1) (p2 : p ≠ 2) (h : A.HasValueAtPlace₅ t V e a) : A.IsPadicClass p e ∧ A.Z0 V e := by
  obtain ⟨r, d, φ, o, -⟩ := h
  exact ⟨o.2.2.1, (((l1 p X p2 A t V _ _ o.2.1).2 p X.ζ _ X.ep o.2.2.1).2 0 _ o.2).1.1 rfl⟩

theorem t1_lin (l1 : L1) (l2 : L2) (p2 : p ≠ 2) {I : Type} [Fintype I] {f : I → X.Au → ℤ_[p]} {c : I → ℂ_[p]} (y : I → ℤ_[p])
    (h : A.HasValueAtPlace₅ t V e a) (hf : ∀ i, A.HasValueAtPlace₅ t V (f i) (c i)) (q : ∀ s ∈ A.J, e s = ∑ i, y i * f i s) : a = ∑ i, zC p (y i) * c i := by
  obtain ⟨r, d, φ, o, -⟩ := id h
  have := go_lin l1 l2 p2 o.2.1 (e := fun i : Option I => i.elim e f) (a := fun i => i.elim a c) (w := fun i => i.elim (-1) fun i => zC p (y i))
    (by rintro (_ | i); exacts [h, hf i]) fun s m => by simp [q s m]
  simpa [neg_add_eq_zero] using this

theorem t1_act (l2 : L2) (p2 : p ≠ 2) {g : X.Au} (nm : A.NormalisesGroupAndCusps g) (gv : g • V = V) (gt : g t = t) (h : A.HasValueAtPlace₅ t V e a) :
    A.HasValueAtPlace₅ t V ((X.χ g).1 • cj ℤ_[p] g e) (X.res g • a) := by
  obtain ⟨r, d, φ, o, q⟩ := h
  have := (l2 p X p2 A t V r d _ 0 φ o).2.2.2.1 _ nm
  rw [gt, gv] at this
  exact ⟨_, _, _, this, congrArg _ q⟩

theorem conjAction_padicInt_apply (g s : X.Au) : cj ℤ_[p] g e s = e (g⁻¹ * s * g) := rfl

theorem liesOverRationalPointOutside_res (l1 : L1) (l2 : L2) (p2 : p ≠ 2) {g : X.Au} (tv : FixesParameterAndClasses A t V g) : A.FixesValueRatios t V (X.res g) := by
  obtain ⟨nm, ⟨k, k1, kv⟩, gt, ce⟩ := tv
  have kJ := kernel_le_curveGroup_inertia A k1
  have nm' : A.NormalisesGroupAndCusps (k * g) := ⟨fun s => by
    rw [← nm.1 s, show k * g * s * (k * g)⁻¹ = k * (g * s * g⁻¹) * k⁻¹ by group, mul_mem_cancel_right (inv_mem kJ), mul_mem_cancel_left kJ], fun W => by
    rw [← nm.2 W, mul_smul]
    exact ⟨fun o => by simpa using (A.st _ o).2 _ (inv_mem kJ), fun o => (A.st _ o).2 _ kJ⟩⟩
  have key : ∀ e a, A.HasValueAtPlace₅ t V e a → X.res g • a = zC p (X.χ (k * g)).1 * a := fun e a h => by
    obtain ⟨r, d, φ, o, -⟩ := id h
    have hz := o.2.2.1
    have h2 := t1_act l2 p2 nm' kv (by rw [AlgEquiv.mul_apply, gt]; exact mem_Fx_iff_forall_apply_eq.1 (o.2.1.2.1 kJ) t rfl) h
    rw [map_mul X.res, t1_res kJ, one_mul] at h2
    have := t1_lin l1 l2 p2 (I := Unit) (f := fun _ => e) (c := fun _ => a) (fun _ => (X.χ (k * g)).1) h2 (fun _ => h) fun s m => by
      have h3 := congrFun (ce e hz) (k⁻¹ * s * k)
      rw [conjAction_padicInt_apply, hz.1 _ (mul_mem (inv_mem kJ) m) _ kJ, hz.1 _ (inv_mem kJ) _ m, t1_K hz k k1, t1_K hz _ (inv_mem k1), zero_add, add_zero] at h3
      rw [Pi.smul_apply, conjAction_padicInt_apply, show (k * g)⁻¹ * s * (k * g) = g⁻¹ * (k⁻¹ * s * k) * g by group, h3]
      simp
    simpa using this
  intro e e' a a' h h'
  rw [key _ _ h, key _ _ h']; ring

theorem t1_div (h : A.IsPadicClass p e) (z : A.Z0 V e) (n : ∀ s, ‖e s‖ ≠ 1) : ∃ x, A.IsPadicClass p x ∧ A.Z0 V x ∧ e = (p : ℤ_[p]) • x := by
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  choose x hx using fun s => (PadicInt.norm_lt_one_iff_dvd (e s)).1 (lt_of_le_of_ne (PadicInt.norm_le_one _) (n s))
  have z0 : ∀ s, e s = 0 → x s = 0 := fun s o => (mul_eq_zero.1 ((hx s).symm.trans o)).resolve_left p0
  refine ⟨x, ⟨fun s m s' m' => mul_left_cancel₀ p0 (by rw [mul_add, ← hx, ← hx, ← hx, h.1 s m s' m']), fun s m => z0 s (h.2.1 s m), fun W w => ?_⟩,
    fun s m o => z0 s (z s m o), funext hx⟩
  obtain ⟨ε, e0, e1⟩ := Metric.mem_nhds_iff.1 w
  have q := norm_pos_iff.2 p0
  obtain ⟨H, o, r⟩ := h.2.2 _ (Metric.ball_mem_nhds 0 (mul_pos q e0))
  refine ⟨H, o, fun s m => e1 ?_⟩
  have := r s m
  rw [mem_ball_zero_iff, hx, norm_mul] at this
  exact mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left this q.le)

theorem conj_mem_padicInertiaSubgroup₂ (wi : WildInertiaAndTameGroup) (p2 : p ≠ 2) {σ : padicAbsGaloisGroup p} (h : σ ∈ padicInertiaSubgroup p) (τ : padicAbsGaloisGroup p) : τ * σ * τ⁻¹ ∈ padicInertiaSubgroup p :=
  (wi p p2 _).2.1.2 fun a o => by
    have := (wi p p2 _).2.1.1 h (τ⁻¹ a) (by rwa [norm_padicAbsGaloisGroup_apply])
    rw [← norm_padicAbsGaloisGroup_apply τ, map_sub] at this
    simpa using this

theorem t1_s1 (a : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • a = a := instMulSemiringActionAbsGaloisPadicComplex.one_smul a

theorem t1_fin (U : OpenSubgroup (padicAbsGaloisGroup p)) : ∃ T : Finset (Qb p), ∀ σ : padicAbsGaloisGroup p, (∀ y ∈ T, σ y = y) → σ ∈ U := by
  obtain ⟨E, f, k⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨T, rfl⟩ : E.FG := IntermediateField.fg_of_fg_toSubalgebra _ (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 f))
  exact ⟨T, fun g m => k ((mem_fixingSubgroup_adjoin_iff _ g).2 m)⟩

variable (A t V) in
def IsInertiaTrivialOnClassesAndRoots (g : X.Au) : Prop := X.res g ∈ padicInertiaSubgroup p ∧ FixesParameterAndClasses A t V g ∧ ∀ m, X.res g (X.ζ m) = X.ζ m

theorem t1_nz (l2 : L2) (p2 : p ≠ 2) {g : X.Au} (nm : A.NormalisesGroupAndCusps g) (gv : g • V = V) (gt : g t = t) {σ h : padicAbsGaloisGroup p} (g1 : X.res g = σ⁻¹)
    (m : A.FixesValueRatios t V h) : A.FixesValueRatios t V (σ * h * σ⁻¹) := fun e e' a a' o o' => by
  have := congrArg (σ • ·) (m _ _ _ _ (t1_act l2 p2 nm gv gt o) (t1_act l2 p2 nm gv gt o'))
  simp only [g1] at this
  rw [padicComplex_galois_smul_mul₂, padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul σ σ⁻¹, ← padicGalois_mul_smul σ σ⁻¹, mul_inv_cancel, t1_s1, t1_s1] at this
  rw [padicGalois_mul_smul, padicGalois_mul_smul, padicGalois_mul_smul, padicGalois_mul_smul]
  exact this

theorem subnormal_succ_of_isClosed_inertia (wi : WildInertiaAndTameGroup) (p2 : p ≠ 2) {n : ℕ} {R : Subgroup (X.Au × X'.Au)} (sn : Birational₂.IsSubnormalUpToFiniteIndex n (R.map (X.res.comp (MonoidHom.fst _ _))))
    {B : Subgroup (padicAbsGaloisGroup p)} (hB : ∀ σ, σ ∈ B ↔ ∃ g ∈ R, X.res g.1 = σ ∧ σ ∈ padicInertiaSubgroup p ∧ X'.res g.2 ∈ padicInertiaSubgroup p) (cB : IsClosed (B : Set (padicAbsGaloisGroup p))) :
    Birational₂.IsSubnormalUpToFiniteIndex (n + 1) B := by
  have le : B ≤ R.map (X.res.comp (MonoidHom.fst _ _)) := fun σ m => let ⟨g, g1, g2, _⟩ := (hB σ).1 m; ⟨g, g1, g2⟩
  refine ⟨cB, _, le, Or.inr ((Subgroup.normal_subgroupOf_iff le).2 ?_), sn⟩
  rintro σ _ m ⟨γ, γ1, rfl⟩
  obtain ⟨g, g1, rfl, g3, g4⟩ := (hB σ).1 m
  exact (hB _).2 ⟨γ * g * γ⁻¹, mul_mem (mul_mem γ1 g1) (inv_mem γ1), by simp, conj_mem_padicInertiaSubgroup₂ wi p2 g3 _, by simpa using conj_mem_padicInertiaSubgroup₂ wi p2 g4 _⟩

theorem t1_n0 (kr : KummerClosedFieldProperty) (l1 : L1) (l2 : L2) (ba : ClassBasesAndAction) (nd : LieExtensionStabilizerUnit) (p2 : p ≠ 2) {n : ℕ} (hV : V ∈ A.C) (c4 : A.C4) (sh : A.IsDiscSheet₂ t V ρ b)
    {B : Subgroup (padicAbsGaloisGroup p)} (sn : Birational₂.IsSubnormalUpToFiniteIndex n B) {k : ℕ} {x : Fin k → ℂ_[p]} (hx : ∀ σ : padicAbsGaloisGroup p, (∀ i, σ • x i = x i) ↔ A.FixesValueRatios t V σ)
    (hI : ∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, A.FixesValueRatios t V σ) → H.relIndex B = 0) (U₀ : OpenSubgroup (padicAbsGaloisGroup p)) :
    ∃ σ ∈ B, σ ∈ U₀ ∧ (∀ m, σ (X.ζ m) = X.ζ m) ∧ (∀ g, X.res g = σ → A.NormalisesGroupAndCusps g → A.KeepsUniversalPoint V g → g t = t → FixesParameterAndClasses A t V g) ∧
      ∃ u ∈ ClosedSubfieldGeneratedBy x, ‖u - 1‖ * p ≤ 1 ∧ ¬ HasKummerExponent X.ζ σ u (0 : ℤ_[p]) := by
  obtain ⟨d, U, π, cπ, hU⟩ := (ba p X p2 A t ρ b V hV c4 sh).2
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (padicAbsGaloisGroup p), (H : Set (padicAbsGaloisGroup p)) = {σ | ∀ i, σ • x i = x i} :=
    ⟨{ carrier := {σ | ∀ i, σ • x i = x i}
       mul_mem' := fun {σ τ} h h' i => by rw [padicGalois_mul_smul, h' i, h i]
       one_mem' := fun i => t1_s1 _
       inv_mem' := fun {σ} h i => by rw [← h i, ← padicGalois_mul_smul, inv_mul_cancel, t1_s1, h i] }, rfl⟩
  have mH : ∀ σ, σ ∈ H ↔ A.FixesValueRatios t V σ := fun σ => (Set.ext_iff.1 hH σ).trans (hx σ)
  obtain ⟨j, cj, hj⟩ : ∃ j : (U ⊓ U₀ : OpenSubgroup (padicAbsGaloisGroup p)) →* U, Continuous j ∧ ∀ σ, (j σ).1 = σ.1 :=
    ⟨MonoidHom.mk' (fun σ => ⟨σ.1, σ.2.1⟩) fun _ _ => rfl, continuous_subtype_val.subtype_mk _, fun _ => rfl⟩
  have cH : IsClosed (H : Set (padicAbsGaloisGroup p)) := by rw [hH]; exact (kr p p2 _ x).1 x
  have c1 : ∀ σ : (U ⊓ U₀ : OpenSubgroup (padicAbsGaloisGroup p)), ∀ h ∈ H, σ.1 * h * σ.1⁻¹ ∈ H := fun σ h m => by
    obtain ⟨g, g1, g2, g3, g4⟩ := (hU (j σ⁻¹)).1
    exact (mH _).2 (t1_nz l2 p2 g2 g3 g4 (g1.trans (hj _)) ((mH _).1 m))
  have c2 : ∀ σ, π (j σ) = 1 → σ.1 ∈ H ∧ ∀ m, σ.1 (X.ζ m) = X.ζ m := fun σ o => by
    obtain ⟨g, g1, g2, g3, g4⟩ := (hU (j σ)).1
    have := liesOverRationalPointOutside_res l1 l2 p2 (((hU (j σ)).2.2 g g1 g2 ⟨1, one_mem _, by rwa [one_mul]⟩ g4).1 o)
    have h2 := (hU (j σ)).2.1 o
    rw [g1, hj] at this
    rw [hj] at h2
    exact ⟨(mH _).2 this, h2⟩
  obtain ⟨σ, u, σB, σ1, hu, u1, u2⟩ := nd p p2 n d X.ζ B H (U ⊓ U₀) (π.comp j) X.ep sn (cπ.comp cj) cH (hI H fun σ m => (mH σ).1 m) fun σ => ⟨c1 σ, c2 σ⟩
  refine ⟨σ.1, σB, σ.2.2, (c2 σ σ1).2, fun g g1 g2 g3 g4 => ((hU (j σ)).2.2 g (g1.trans (hj σ).symm) g2 g3 g4).1 σ1, u,
    (kr p p2 _ x).2 u fun τ o => hu τ ((mH τ).2 ((hx τ).1 o)), ?_, u2⟩
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_one] at u1
  exact u1

end ProPGrothendieck.CurvesOverTowers
