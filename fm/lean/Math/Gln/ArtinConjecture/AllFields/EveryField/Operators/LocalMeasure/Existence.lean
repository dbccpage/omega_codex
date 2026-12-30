import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WeakTopology
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.LocalMeasure
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Kron (IsDist IsTest)
open scoped Weak

section
variable {X M : Type} [Group X] [AddCommGroup M] {O U : Set X}

def pre (g h : X) (U : Set X) : Set X := (g * · * h) ⁻¹' U

@[simp] theorem pre_pre (g h g' h' : X) : pre g' h' (pre g h U) = pre (g * g') (h' * h) U := by ext; simp [pre, mul_assoc]
@[simp] theorem pre_one : pre 1 1 U = U := by simp [pre]

variable [TopologicalSpace X] [IsTopologicalGroup X]

theorem test_homeo (t : IsTest O U) (e : X ≃ₜ X) : IsTest (e ⁻¹' O) (e ⁻¹' U) := ⟨e.isCompact_preimage.2 t.1, e.isOpen_preimage.2 t.2, Set.preimage_mono t.3⟩
theorem test_pre (t : IsTest O U) (g h : X) : IsTest (pre g h O) (pre g h U) := test_homeo t ((Homeomorph.mulLeft g).trans (.mulRight h))

theorem dist_pre {m : Set X → M} (g h : X) (d : IsDist (pre g h O) m) : IsDist O fun U => m (pre g h U) :=
  fun _ _ a b k => d _ _ (test_pre a g h) (test_pre b g h) (k.preimage _)

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] (o : IsOpen O) (one : 1 ∈ O)
include o one

theorem eq_of_pre {m m' : Set X → M} (d : IsDist .univ m) (d' : IsDist .univ m') (t : IsTest .univ U)
    (h : ∀ g W, g⁻¹ ∈ U → IsTest O W → m (pre g 1 W) = m' (pre g 1 W)) : m U = m' U :=
  d.eq_of_local d' t fun y k => Kron.eventually_smallTestSets.2 ⟨pre y⁻¹ 1 O, (o.preimage (by fun_prop)).mem_nhds (by simpa), fun W w => by
    simpa using h y⁻¹ (pre y 1 W) (by simpa) (by simpa using test_pre w y 1)⟩

theorem exists_ext (ρ : X → X → M →+ M) (mul : ∀ g h g' h' x, ρ g' h' (ρ g h x) = ρ (g * g') (h' * h) x) {a : Set X → M} (d : IsDist O a)
    (act : ∀ g h U, IsTest O U → IsTest O (pre g h U) → ρ g h (a U) = a (pre g h U)) :
    ∃ m, IsDist .univ m ∧ (∀ U, IsTest O U → m U = a U) ∧ ∀ g h U, IsTest .univ U → ρ g h (m U) = m (pre g h U) := by
  have back {g h U} (t : IsTest (pre g h O) U) : IsTest O (pre g⁻¹ h⁻¹ U) := by simpa using test_pre t g⁻¹ h⁻¹
  obtain ⟨m, dm, e⟩ := Kron.exists_glue (O := fun i : X × X => pre i.1 i.2 O) (m := fun i U => ρ i.1 i.2 (a (pre i.1⁻¹ i.2⁻¹ U)))
    (fun i => o.preimage (by fun_prop)) (fun i => (dist_pre _ _ (by simpa)).map _) fun i j U u v => by
      simpa [mul] using congrArg (ρ j.1 j.2) (act (i.1 * j.1⁻¹) (j.2⁻¹ * i.2) _ (back u) (by simpa using back v))
  replace dm : IsDist .univ m := dm.mono fun x _ => Set.mem_iUnion.2 ⟨(x⁻¹, 1), by simpa [pre]⟩
  replace e {U} (t : IsTest O U) (g h) : m (pre g h U) = ρ g h (a U) := by simpa using e (g, h) _ (test_pre t g h)
  exact ⟨m, dm, fun U t => by simpa using (e t 1 1).trans (act 1 1 U t (by simpa)),
    fun g h U t => eq_of_pre o one (dm.map (ρ g h)) (dist_pre g h dm) t fun k W _ w => by simp only [pre_pre, e w, mul]⟩
end

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

instance locCpt : LocallyCompactSpace (GL (Fin N) K) :=
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  have : LocallyCompactSpace (Matrix (Fin N) (Fin N) K) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → K))
  inferInstance

instance totDisc : TotallyDisconnectedSpace (GL (Fin N) K) :=
  have := CoefficientExtension₂.ultra K
  have : TotallyDisconnectedSpace (Matrix (Fin N) (Fin N) K) := inferInstanceAs (TotallyDisconnectedSpace (Fin N → Fin N → K))
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

variable [NeZero N] {U : Set (GL (Fin N) K)}

scoped instance : Unique (triv N).d := inferInstanceAs (Unique Unit)

theorem shift_triv : (triv N).shift = 0 := by simp [Weight.shift, triv]
theorem poly_triv : (triv N).poly = 1 := rfl

theorem coef_triv (Φ : GL (Fin N) K → (triv N).End K ℂ_[p]) (k) : coef (triv N) Φ k = Φ k default default := by
  have (g : GL (Fin N) ℂ_[p]) : (triv N).rep g = 1 := by simp [Weight.rep, shift_triv, Weight.ρ, poly_triv]
  simp [coef, Weight.twist, this, ← Pi.one_def, Matrix.trace]

theorem mem_lat_triv {Λ : Type} [CommRing Λ] [Algebra (Z2 p) Λ] {f : GL (Fin N) K → Λ} : f ∈ lat K Λ (triv N) ↔ IsSch (cpt K N) f := by
  refine ⟨fun h => ?_, fun h => h.induction (zero_mem _) (fun _ _ => add_mem) fun U x t => ?_⟩
  · refine Submodule.span_induction ?_ .zero (fun _ _ _ _ => .add) (fun a _ _ h => h.const_smul a) h
    rintro _ ⟨f, ⟨su, Φ, c, e⟩, rfl⟩
    replace e : (fun k => inc (f k)) = fun k => Φ k default default := e.trans (funext (coef_triv Φ))
    have i := leftInverse_invFun (f := inc (p := p)) ((algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective)
    have s := (IsSch.mk (O := .univ) c.1 c.2 (Set.subset_univ _)).comp (· default default) rfl
    rw [← e] at s
    simpa only [i _, comp_def] using ((IsSch.mk s.1 s.2 su).comp (invFun inc) (by simpa using i 0)).comp (algebraMap (Z2 p) Λ) (map_zero _)
  · have c := IsSch.ite t (1 : (triv N).End K ℂ_[p])
    have : algebraMap (Z2 p) Λ ∘ (fun y => if y ∈ U then 1 else 0) ∈ lat K Λ (triv N) := Submodule.subset_span ⟨_,
      ⟨fun y h => t.3 (not_not.1 fun n => h (by simp [n])), _, ⟨c.1, c.2⟩, funext fun y => by by_cases h : y ∈ U <;> simp [coef_triv, h]⟩, rfl⟩
    simpa [Pi.smul_def] using Submodule.smul_mem _ (f x) this

variable [Fact (7 ≤ p)] {𝔈 : Curve p} (F : Model 𝔈 K) (s : Bool) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

omit [Fact (7 ≤ p)] in
theorem z2_smul (z : Z2 p) (x : E.𝔸 Λ) : algebraMap (Z2 p) Λ z • x = z • x := by
  rw [CoefficientExtension₂.smul_eq, CoefficientExtension₂.smul_eq, ← IsScalarTower.algebraMap_apply (Z2 p) Λ]

instance isCoeff : IsCoeff p (E.𝔸 Λ) := ⟨inferInstance, Weak.t2, Weak.linear,
  fun v => Weak.tendsto_iff.2 fun e _ => (eventually_ge_atTop e).mono fun n h => sub_mem (zero_mem _) (Weak.mem_nbd_of_mem_ideal_pow (Ideal.pow_le_pow_right h (by
    rw [nsmul_eq_mul, Nat.cast_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Weak.p_mem Λ E) n)))),
  fun _ => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero⟩

section
variable {Λ} {x : Pole p (F.Idx N) → E.𝔸 Λ}

theorem hasSum_act (n : Null x) (g h : GL (Fin N) K) (β) : HasSum (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • x α) (F.act g h x β) := by
  simp only [z2_smul]; exact 𝔈.hasSum_op n _ β

theorem act_over {c} (n : Bdry.Null c x) (g h : GL (Fin N) K) :
    Bdry.Null (c + 1) (F.act g h x) ∧ ∀ β, Sums (c + 1) (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • x α) (F.act g h x β) := by
  obtain ⟨B, hB, l⟩ := CoefficientExtension₂.exists_mat n (M := fun a b => algebraMap Λ _ (algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) a b))) fun a k => by
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 (𝔈.null_mat (F.isUnit_mulMat g h) a) ((p : ℝ)⁻¹ ^ k) (by have := NeZero.pos p; positivity)] with b hb
    obtain ⟨z, e⟩ := CoefficientExtension₂.pow_dvd.2 hb.le
    simp only [e, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (E.natCast_mem_I _) k)
  simp only [← CoefficientExtension₂.smul_eq] at l
  have (β : _) : Sums (c + 1) (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • x α) (B β) :=
    fun j => (l β j).mono fun s h => by rw [← neg_sub, mul_neg]; exact h.neg
  rw [show F.act g h x = B from funext fun β => (hasSum_act F (Weak.of_null n) g h β).unique (Weak.of_sums (this β))]
  exact ⟨hB, this⟩

theorem null_of {ι : Type} {x : ι → E.𝔸 Λ} (h : ∃ c, Bdry.Null c x) : Tendsto x cofinite (𝓝 0) := h.elim fun _ => Weak.of_null
end

theorem exists_rho (g h : GL (Fin N) K) : ∃ ρ : CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E →+ CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E,
    ∀ x β, (ρ x).1 β = E.univ Λ (S.π (g * h).det) * F.act g h x.1 β :=
  ⟨.mk' (fun x => ⟨fun β => E.univ Λ (S.π (g * h).det) * F.act g h x.1 β, Exists.elim x.2 fun _ n => ⟨_, (act_over F n g h).1.mul_left (m := 0) fun _ => Bdry.over_algebraMap _⟩⟩)
    fun x y => Subtype.ext (funext fun β => by
      simp only [Submodule.coe_add, Pi.add_apply, Model.act, 𝔈.op_add (null_of x.2) (null_of y.2), mul_add]), fun _ _ => rfl⟩

variable [IsAdicComplete (maximalIdeal Λ) Λ]

variable (N) in
theorem spec : IsMeas F s S Λ (meas (N := N) F s S Λ) := Classical.epsilon_spec <| by
  have V := (vecs F N).isVectors S Λ
  choose ρ hρ using exists_rho (N := N) F S Λ
  have (f : GL (Fin N) K → Λ) : ∃ x : CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E, ∀ h : IsSch (cpt K N) f, x.1 = (vecs F N).a S Λ s ⟨f, mem_lat_triv.2 h⟩ :=
    (em (IsSch (cpt K N) f)).elim (fun h => ⟨⟨_, V.null s ⟨f, mem_lat_triv.2 h⟩⟩, fun _ => rfl⟩) fun n => ⟨0, fun h => (n h).elim⟩
  choose a ha using this
  have add {f g} (h : IsSch (cpt K N) f) (k : IsSch (cpt K N) g) : (a fun x => f x + g x) = a f + a g := Subtype.ext <| by
    rw [Submodule.coe_add, ha _ h, ha _ k, ha _ (h.add k), ← map_add]; rfl
  obtain ⟨m, d, e, act⟩ := exists_ext (RationalInterpolation.isClopen_cpt (K := K) (N := N)).2 RationalInterpolation.one_mem_cpt ρ (a := fun U => a fun y => if y ∈ U then 1 else 0)
    (fun g h g' h' x => Subtype.ext (funext fun β => by
      have := (hasSum_act F (𝔈.null_op (F.isUnit_mulMat g h) (null_of x.2)) g' h' β).mul_left (E.univ Λ (S.π (g * h).det)).1
      rw [Model.act, ← 𝔈.op_mul (F.isUnit_mulMat g h) (F.isUnit_mulMat g' h') (null_of x.2), F.mulMat_mul] at this
      have k := hasSum_act F (null_of (ρ g h x).2) g' h' β
      simp only [mul_smul_comm, hρ] at this k
      rw [hρ, hρ, k.unique this]
      simp only [map_mul, Units.val_mul, Model.act]; ring))
    (fun U W u w k => by
      rw [← add (.ite u 1) (.ite w 1)]
      exact congrArg a (Set.indicator_union_of_disjoint k 1))
    fun g h U u w => Subtype.ext (funext fun β => by
      obtain ⟨c, k⟩ := V.act s ⟨_, mem_lat_triv.2 (.ite u 1)⟩ ⟨_, mem_lat_triv.2 (.ite w 1)⟩ g h fun _ => rfl
      rw [hρ, ha _ (.ite u 1), ha _ (.ite w 1), (hasSum_act F (null_of (V.null s _)) g h β).unique (Weak.of_sums (k β)), map_inv, Units.mul_inv_cancel_left])
  obtain ⟨μ, pos, neg⟩ : ∃ μ : _ → CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E, (∀ U, IsTest .univ U → μ U = m U) ∧ ∀ U, ¬ IsTest .univ U → μ U = 0 :=
    ⟨fun U => if IsTest .univ U then m U else 0, fun _ => (if_pos ·), fun _ => (if_neg ·)⟩
  have dμ (α) : IsDist .univ fun U => (μ U).1 α := fun U W u w k => congrArg (·.1 α) (d.congr pos U W u w k)
  refine ⟨fun α U => (μ U).1 α, dμ, fun α U n => by rw [neg U n]; rfl, fun U => (μ U).2, fun f α => ?_, fun g h U => ?_⟩
  · refine .trans ?_ (congrFun (ha f.1 (mem_lat_triv.1 f.2)) α)
    refine isSchwartz_induction₂ (mem_lat_triv.1 f.2) (P := fun f => integ (fun U => (μ U).1 α) (fun x => algebraMap Λ (E.𝔸 Λ) (f x)) = (a f).1 α) (fun f g h k x y => ?_) fun U w t => ?_
    · simp only [add h k, Submodule.coe_add, Pi.add_apply, ← x, ← y, map_add]
      exact integ_add ((dμ α).mono (Set.subset_univ _)) (h.comp _ (map_zero _)) (k.comp _ (map_zero _))
    · simp only [apply_ite (algebraMap Λ (E.𝔸 Λ)), map_zero]
      rw [integ_ite (dμ α).empty, pos U t.univ, e U t, ha _ (.ite t _), ha _ (.ite t _), smul_eq_mul, mul_comm, ← Algebra.smul_def, ← Pi.smul_apply, ← map_smul]
      exact congrArg ((vecs F N).a S Λ s · α) (Subtype.ext (funext fun y => by simp))
  · have : μ ((g * · * h) ⁻¹' U) = ρ g h (μ U) := by
      by_cases t : IsTest .univ U
      · rw [pos U t, act g h U t]; exact pos _ (test_pre t g h)
      · rw [neg U t, map_zero]; exact neg (pre g h U) fun k => t (by simpa using (test_pre k g⁻¹ h⁻¹).univ)
    obtain ⟨c, n⟩ := (μ U).2
    simp only [this, hρ, map_inv, Units.inv_mul_cancel_left]
    exact ⟨_, (act_over F n g h).2⟩

theorem meas_cpt (t : IsTest (cpt K N) U) (α) : meas F s S Λ α U = (vecs F N).a S Λ s ⟨_, mem_lat_triv.2 (.ite t 1)⟩ α := by
  rw [← (spec N F s S Λ).eq]
  simp only [comp_def, apply_ite (algebraMap Λ (E.𝔸 Λ)), map_zero, map_one]
  rw [integ_ite ((spec N F s S Λ).dist α).empty, smul_eq_mul, mul_one]

theorem hasSum_meas (g h : GL (Fin N) K) (U β) : HasSum (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • meas F s S Λ α U)
    (E.univ Λ (S.π (g * h).det)⁻¹ * meas F s S Λ β (pre g h U)) := ((spec N F s S Λ).act g h U).elim fun _ k => Weak.of_sums (k β)

variable {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} (S' : Site K E') [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
  [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {φ : G →ₜ* G'} (hφ : E.IsHom E' φ) (j : Λ →+* Λ') [IsLocalHom j]

theorem map_meas (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
    (hU : ∀ g ∈ U, φ (S.π g.det) = S'.π g.det) (α) : Edge.map hφ j (meas F s S Λ α U) = meas F s S' Λ' α U := by
  have m := spec N F s S Λ
  have m' := spec N F s S' Λ'
  by_cases t : IsTest .univ U
  swap; · rw [m.junk _ _ t, m'.junk _ _ t, map_zero]
  refine eq_of_pre (m := fun U => Edge.map hφ j (meas F s S Λ α U)) RationalInterpolation.isClopen_cpt.2 RationalInterpolation.one_mem_cpt ((m.dist α).map (Edge.map hφ j).toAddMonoidHom) (m'.dist α) t fun g W k w => ?_
  have e (β) : Edge.map hφ j (meas F s S Λ β W) = meas F s S' Λ' β W := by
    rw [meas_cpt F s S Λ w, meas_cpt F s S' Λ' w]; exact (vecs F N).map S S' hφ hS j hj s _ _ (fun _ => by simp) β
  have sm (a : Λ) (x : E.𝔸 Λ) : Edge.map hφ j (a • x) = j a • Edge.map hφ j x := by simp [CoefficientExtension₂.smul_eq]
  have un (x : G) : Edge.map hφ j (E.univ Λ x) = E'.univ Λ' (φ x) := by simp
  have q : φ (S.π (g * 1).det)⁻¹ = (S'.π (g * 1).det)⁻¹ := by simpa using hU _ k
  have := (hasSum_meas F s S Λ g 1 W α).map _ (Weak.continuous_map hφ j)
  simp only [comp_def, sm, hj, e, (Edge.map hφ j).map_mul, un, q] at this
  exact (Units.mul_right_inj _).1 (this.unique (hasSum_meas F s S' Λ' g 1 W α))

end ArtinAllFields.EF.Op.LocalMeasure
