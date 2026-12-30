import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.PoleDivisor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem exists_eventually_of_eventually_exists_finite {I A : Type} [Finite A] (𝒰 : Ultrafilter I) {T : I → A → Prop} (h : ∀ᶠ i in 𝒰, ∃ a, T i a) :
    ∃ a, ∀ᶠ i in 𝒰, T i a := by
  obtain ⟨_, a₀, -⟩ := h.exists
  have : Nonempty A := ⟨a₀⟩
  obtain ⟨a, ha⟩ := ultrafilter_eventually_const_of_finite 𝒰 fun i => Classical.epsilon (T i)
  refine ⟨a, ?_⟩
  filter_upwards [h, ha] with i h1 h2
  exact h2 ▸ Classical.epsilon_spec h1

theorem exists_ultralimit_perm_action {I Z Γ : Type} {W : I → Type} [Group Γ] (𝒰 : Ultrafilter I) (s : Z → ∀ i, W i) (g : ∀ i, Γ → W i → W i)
    (h1 : ∀ i w, g i 1 w = w) (hm : ∀ i γ δ w, g i (γ * δ) w = g i γ (g i δ w))
    (inj : ∀ a b, (∀ᶠ i in 𝒰, s a i = s b i) → a = b) (ex : ∀ γ a, ∃ b, ∀ᶠ i in 𝒰, s b i = g i γ (s a i)) :
    ∃ G : Γ →* Equiv.Perm Z, ∀ γ a, ∀ᶠ i in 𝒰, s (G γ a) i = g i γ (s a i) := by
  choose u hu using ex
  let m : MulAction Γ Z :=
    { smul := u
      one_smul := fun a => inj _ _ (by
        filter_upwards [hu 1 a] with i hi
        exact hi.trans (h1 _ _))
      mul_smul := fun γ δ a => inj _ _ (by
        filter_upwards [hu (γ * δ) a, hu γ (u δ a), hu δ a] with i e1 e2 e3
        exact e1.trans ((hm _ _ _ _).trans (by rw [← e3]; exact e2.symm))) }
  exact ⟨MulAction.toPermHom Γ Z, hu⟩

variable {k K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]

theorem pd_le_pd_of_ord_matching {M : CoordinatisedFunctionField k} {L : CoordinatisedFunctionField K} {a : M.F} {b : L.F} (R : M.FunctionFieldPlace → L.FunctionFieldPlace → Prop) (h1 : ∀ P P' Q, R P Q → R P' Q → P = P')
    (h2 : ∀ P, ∃ Q, R P Q ∧ ord P a = ord Q b) : M.pd a ≤ L.pd b := by
  choose c hc he using h2
  have hi : c.Injective := fun P P' h => h1 P P' _ (hc P) (h ▸ hc P')
  have := L.sum_poleOrder_le_poleDegree b ((M.pv a).support.image c)
  rw [Finset.sum_image fun _ _ _ _ h => hi h] at this
  rw [CoordinatisedFunctionField.poleDegree_eq_deg_poleDivisor, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg, Finsupp.sum]
  simpa only [CoordinatisedFunctionField.pv_apply_eq_max_neg_ord, he] using this

theorem ord_ringEquiv_eq {M : CoordinatisedFunctionField k} {L : CoordinatisedFunctionField K} (T : M.F ≃+* L.F) {P : M.FunctionFieldPlace} {Q : L.FunctionFieldPlace} (h : ∀ x, T x ∈ Q.1 ↔ x ∈ P.1) (x : M.F) :
    ord Q (T x) = ord P x := by
  simp only [mem_iff_ord] at h
  obtain ⟨t, t0, ht⟩ := exists_ord_eq P 1
  have key : ∀ y, ord Q (T y) = ord P y * ord Q (T t) := fun y => by
    by_cases hy : y = 0
    · simp [hy, ord_zero]
    have e1 := h (y / t ^ ord P y)
    have e2 := h (y / t ^ ord P y)⁻¹
    rw [map_inv₀, ord_inv, ord_inv] at e2
    rw [map_div₀, map_zpow₀, ord_div Q (by simpa using hy) (zpow_ne_zero _ (by simpa using t0)),
      ord_div P hy (zpow_ne_zero _ t0), ord_zpow, ord_zpow, ht] at e1 e2
    have := e1.mpr (by omega)
    have := e2.mpr (by omega)
    omega
  obtain ⟨s, -, hs⟩ := exists_ord_eq Q 1
  have e := key (T.symm s)
  rw [T.apply_symm_apply, hs] at e
  rw [key, Int.eq_one_of_mul_eq_one_left ((h t).mpr (by omega)) e.symm, mul_one]

theorem poleDegree_action_le {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (γ : Γ) {v w : X.V} (h : A.V γ v = w) (g : X.Fn) :
    (X.C w).pd (A.F γ g w) ≤ (X.C v).pd (g v) := by
  obtain ⟨T, hT⟩ := quo_T A γ h
  refine pd_le_pd_of_ord_matching (fun P Q => A.P γ ⟨v, Q⟩ = ⟨w, P⟩) (fun P P' Q e e' => eq_of_heq (Sigma.mk.inj (e.symm.trans e')).2) fun P => ?_
  obtain ⟨⟨u, Q⟩, hz⟩ := (A.P γ).surjective ⟨w, P⟩
  have h1 := A.pv γ ⟨u, Q⟩
  rw [hz] at h1
  obtain rfl : v = u := (A.V γ).injective (h.trans h1)
  refine ⟨Q, hz, ?_⟩
  rw [hT]
  refine ord_ringEquiv_eq T.toRingEquiv (fun x => ?_) _
  have := (quo_P A γ h Q P).mp hz (Function.update 0 v x)
  rwa [hT, Function.update_self] at this

variable {I : Type} {𝒰 : Ultrafilter I} {κ : (I → k) →+* K}
section
variable {M : I → CoordinatisedFunctionField k} {L : CoordinatisedFunctionField K} {f : L.F → ∀ i, (M i).F} {q : L.FunctionFieldPlace → ∀ i, (M i).FunctionFieldPlace} (hu : U1 𝒰 κ M L f q)
include hu

theorem eventually_poleDegree_le_limit (a : L.F) : ∀ᶠ i in 𝒰, (M i).pd (f a i) ≤ L.pd a := by
  have : ∀ i, Nonempty (M i).FunctionFieldPlace := fun i => exists_place
  filter_upwards [ultrafilter_eventually_forall_of_forall_section₂ 𝒰 (fun i (P : (M i).FunctionFieldPlace) => ∃ Q, q Q i = P ∧ ord P (f a i) = ord Q a) fun P => by
    obtain ⟨Q, hQ, -⟩ := hu.sq P
    filter_upwards [hQ, (hu.od a Q).1] with i e1 e2
    exact ⟨Q, e1, e1 ▸ e2.1⟩] with i hi
  exact pd_le_pd_of_ord_matching _ (fun _ _ _ e e' => e.symm.trans e') hi

omit [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K] in
theorem eq_of_eventually_function_eq {a b : L.F} (h : ∀ᶠ i in 𝒰, f a i = f b i) : a = b := by
  obtain ⟨i, e, e1, -, -, e2⟩ := (h.and (hu.hom (a - b) b)).exists
  rw [sub_add_cancel, e, eq_comm, add_eq_right] at e1
  exact sub_eq_zero.mp (e2.mp e1)
end

variable {X : I → NodalCurve k} {Y : NodalCurve K} {e : ∀ i, Y.V → (X i).V} {f : ∀ v, (Y.C v).F → ∀ i, ((X i).C (e i v)).F}

abbrev limitPointSeq (q : ∀ v, (Y.C v).FunctionFieldPlace → ∀ i, ((X i).C (e i v)).FunctionFieldPlace) (z : Y.Pt) (i : I) : (X i).Pt := ⟨e i z.1, q z.1 z.2 i⟩

variable {q : ∀ v, (Y.C v).FunctionFieldPlace → ∀ i, ((X i).C (e i v)).FunctionFieldPlace} (hu : IsNodalCurveUltralimit 𝒰 κ X Y e f q)
include hu

omit [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K] in
theorem vertex_eq_of_eventually_eq (v w : Y.V) (h : ∀ᶠ i in 𝒰, e i v = e i w) : v = w := by
  obtain ⟨i, e1, e2, -⟩ := (h.and hu.bij).exists
  exact e2.1 e1

omit [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K] in
theorem exists_vertex_eventually_eq (u : ∀ i, (X i).V) : ∃ v, ∀ᶠ i in 𝒰, e i v = u i :=
  exists_eventually_of_eventually_exists_finite 𝒰 (hu.bij.mono fun i h => h.1.2 (u i))

omit [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K] in
theorem point_eq_of_eventually_limitPointSeq_eq (z w : Y.Pt) (h : ∀ᶠ i in 𝒰, limitPointSeq q z i = limitPointSeq q w i) : z = w := by
  obtain ⟨v, P⟩ := z
  obtain ⟨u, Q⟩ := w
  obtain rfl : v = u := vertex_eq_of_eventually_eq hu v u (h.mono fun i hi => congrArg Sigma.fst hi)
  exact congrArg _ (((hu.u v).sq (q v Q)).unique (h.mono fun i hi => eq_of_heq (Sigma.mk.inj hi).2) (Eventually.of_forall fun _ => rfl))

omit [CharZero K] [IsAlgClosed K] in
theorem exists_point_eventually_limitPointSeq_eq (P : ∀ i, (X i).Pt) : ∃ z, ∀ᶠ i in 𝒰, limitPointSeq q z i = P i := by
  obtain ⟨v, hv⟩ := exists_vertex_eventually_eq hu fun i => (P i).1
  have : ∀ i (u : (X i).V), ∃ R : ((X i).C u).FunctionFieldPlace, u = (P i).1 → (⟨u, R⟩ : (X i).Pt) = P i := fun i u => by
    by_cases h : u = (P i).1
    · subst h; exact ⟨(P i).2, fun _ => rfl⟩
    · exact ⟨exists_place.some, fun h' => (h h').elim⟩
  choose R hR using this
  obtain ⟨Q, hQ, -⟩ := (hu.u v).sq fun i => R i (e i v)
  refine ⟨⟨v, Q⟩, ?_⟩
  filter_upwards [hv, hQ] with i e1 e2
  rw [← hR i _ e1, ← e2]

omit [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K] in
theorem exists_function_sequence_eventually : ∃ φ : Y.Fn → ∀ i, (X i).Fn, ∀ᶠ i in 𝒰, (∀ a v, φ a i (e i v) = f v (a v) i) ∧
    ∀ g g' : (X i).Fn, (∀ v, g (e i v) = g' (e i v)) → g = g' := by
  have : ∀ (a : Y.Fn) i, ∃ g : (X i).Fn, (e i).Bijective → ∀ v, g (e i v) = f v (a v) i := fun a i => by
    by_cases h : (e i).Bijective
    · exact ⟨Equiv.piCongrLeft (fun u => ((X i).C u).F) (Equiv.ofBijective _ h) fun v => f v (a v) i,
        fun _ v => Equiv.piCongrLeft_apply_apply _ (Equiv.ofBijective _ h) _ v⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose φ hφ using this
  exact ⟨φ, hu.bij.mono fun i h => ⟨fun a => hφ a i h.1, fun g g' hg => funext (h.1.2.forall.mpr hg)⟩⟩

variable {Γ : Type} [Group Γ] (A : ∀ i, (X i).Ac Γ)

theorem exists_ultralimit_action_on_functions {φ : Y.Fn → ∀ i, (X i).Fn} (hκ : UltraproductFieldCondition 𝒰 κ) (hφ : ∀ᶠ i in 𝒰, (∀ a v, φ a i (e i v) = f v (a v) i) ∧
    ∀ g g' : (X i).Fn, (∀ v, g (e i v) = g' (e i v)) → g = g') :
    ∃ G : Γ →* (Y.Fn ≃ₐ[RatFunc K] Y.Fn), ∀ γ a, ∀ᶠ i in 𝒰, φ (G γ a) i = (A i).F γ (φ a i) := by
  have inj : ∀ a b, (∀ᶠ i in 𝒰, φ a i = φ b i) → a = b := fun a b h => funext fun v => eq_of_eventually_function_eq (hu.u v) (by
    filter_upwards [h, hφ] with i e1 e2
    rw [← e2.1, ← e2.1, e1])
  have ext : ∀ (a : Y.Fn) (g : ∀ i, (X i).Fn), (∀ v, ∀ᶠ i in 𝒰, f v (a v) i = g i (e i v)) → ∀ᶠ i in 𝒰, φ a i = g i :=
    fun a g h => by
      filter_upwards [eventually_all.mpr h, hφ] with i e1 e2
      exact e2.2 _ _ fun v => (e2.1 a v).trans (e1 v)
  obtain ⟨G, hG⟩ := exists_ultralimit_perm_action 𝒰 φ (fun i γ g => (A i).F γ g) (fun i w => by simp) (fun i γ δ w => by simp) inj
    fun γ a => by
      have : ∀ w, ∃ b, ∀ᶠ i in 𝒰, f w b i = (A i).F γ (φ a i) (e i w) := fun w => by
        obtain ⟨v, hv⟩ := exists_vertex_eventually_eq hu fun i => ((A i).V γ).symm (e i w)
        refine (hu.u w).sf _ ((Y.C v).pd (a v)) ?_
        filter_upwards [hv, hφ, eventually_poleDegree_le_limit (hu.u v) (a v)] with i e1 e2 e3
        have := poleDegree_action_le (A i) γ (v := e i v) (w := e i w) ((Equiv.eq_symm_apply _).mp e1) (φ a i)
        rw [e2.1] at this
        exact this.trans e3
      choose b hb using this
      exact ⟨b, ext b _ hb⟩
  have add : ∀ a b, ∀ᶠ i in 𝒰, φ (a + b) i = φ a i + φ b i := fun a b => ext _ _ fun v => by
    filter_upwards [hφ, (hu.u v).hom (a v) (b v)] with i e1 e2
    rw [Pi.add_apply (φ a i), e1.1, e1.1]; exact e2.1
  have mul : ∀ a b, ∀ᶠ i in 𝒰, φ (a * b) i = φ a i * φ b i := fun a b => ext _ _ fun v => by
    filter_upwards [hφ, (hu.u v).hom (a v) (b v)] with i e1 e2
    rw [Pi.mul_apply (φ a i), e1.1, e1.1]; exact e2.2.1
  have fix : ∀ γ a (c : I → RatFunc k), (∀ᶠ i in 𝒰, φ a i = algebraMap _ _ (c i)) → G γ a = a := fun γ a c h => inj _ _ (by
    filter_upwards [h, hG γ a] with i e1 e2
    rw [e2, e1, AlgEquiv.commutes])
  let R : Γ → Y.Fn ≃+* Y.Fn := fun γ =>
    { toEquiv := G γ
      map_add' := fun a b => inj _ _ (by
        filter_upwards [hG γ (a + b), hG γ a, hG γ b, add a b, add (G γ a) (G γ b)] with i e1 e2 e3 e4 e5
        exact e1.trans (by rw [e4, map_add, ← e2, ← e3]; exact e5.symm))
      map_mul' := fun a b => inj _ _ (by
        filter_upwards [hG γ (a * b), hG γ a, hG γ b, mul a b, mul (G γ a) (G γ b)] with i e1 e2 e3 e4 e5
        exact e1.trans (by rw [e4, map_mul, ← e2, ← e3]; exact e5.symm)) }
  have com : ∀ γ, (R γ).toRingHom.comp (algebraMap (RatFunc K) Y.Fn) = algebraMap _ _ := fun γ => by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K)) (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · obtain ⟨a, rfl⟩ := hκ.1 c
      refine fix γ _ (fun i => RatFunc.C (a i)) (ext _ _ fun v => ?_)
      filter_upwards [(hu.u v).cs a] with i e1
      rw [RatFunc.algebraMap_C, Pi.algebraMap_apply, Pi.algebraMap_apply, algebraMap_ratFunc_C_eq_const₂, algebraMap_ratFunc_C_eq_const₂]
      exact e1.1
    · refine fix γ _ (fun i => RatFunc.X) (ext _ _ fun v => ?_)
      filter_upwards [(hu.u v).cs 0] with i e1
      exact e1.2.1
  refine ⟨{ toFun := fun γ => { toRingEquiv := R γ, commutes' := fun c => RingHom.congr_fun (com γ) c }
            map_one' := AlgEquiv.ext fun a => ?_
            map_mul' := fun γ δ => AlgEquiv.ext fun a => ?_ }, hG⟩
  · exact DFunLike.congr_fun (map_one G) a
  · exact DFunLike.congr_fun (map_mul G γ δ) a

include A in
theorem nonempty_ultralimit_action (hκ : UltraproductFieldCondition 𝒰 κ) : Nonempty (Y.Ac Γ) := by
  obtain ⟨φ, hφ⟩ := exists_function_sequence_eventually hu
  obtain ⟨F, hF⟩ := exists_ultralimit_action_on_functions hu A hκ hφ
  obtain ⟨V, hV⟩ := exists_ultralimit_perm_action (W := fun i => (X i).G.V) 𝒰 (fun v i => e i v) (fun i γ u => (A i).V γ u) (fun i w => by simp)
    (fun i γ δ w => by simp) (vertex_eq_of_eventually_eq hu) fun γ v => exists_vertex_eventually_eq hu _
  obtain ⟨P, hP⟩ := exists_ultralimit_perm_action 𝒰 (limitPointSeq q) (fun i γ u => (A i).P γ u) (fun i w => by simp)
    (fun i γ δ w => by simp) (point_eq_of_eventually_limitPointSeq_eq hu) fun γ v => exists_point_eventually_limitPointSeq_eq hu _
  obtain ⟨H, hH⟩ := exists_ultralimit_perm_action 𝒰 (fun η => limitPointSeq q (Y.nd η)) (fun i γ u => (A i).P γ u) (fun i w => by simp)
    (fun i γ δ w => by simp) (fun a b h => Y.inj (point_eq_of_eventually_limitPointSeq_eq hu _ _ h)) fun γ η => exists_eventually_of_eventually_exists_finite 𝒰 (by
      filter_upwards [hu.bij] with i ⟨_, r, hr⟩
      obtain ⟨θ, hθ⟩ := r.surjective ((A i).H γ (r η))
      exact ⟨θ, (hr θ).2.symm.trans ((congrArg (X i).nd hθ).trans (((A i).ph γ (r η)).trans (congrArg ((A i).P γ) (hr η).2)))⟩)
  have pv : ∀ γ z, (P γ z).1 = V γ z.1 := fun γ z => vertex_eq_of_eventually_eq hu _ _ (by
    filter_upwards [hP γ z, hV γ z.1] with i e1 e2
    exact (congrArg Sigma.fst e1).trans (((A i).pv _ _).trans e2.symm))
  have ph : ∀ γ η, Y.nd (H γ η) = P γ (Y.nd η) := fun γ η => point_eq_of_eventually_limitPointSeq_eq hu _ _ (by
    filter_upwards [hP γ (Y.nd η), hH γ η] with i e1 e2
    exact e2.trans e1.symm)
  have mem : ∀ (a : Y.Fn) (z : Y.Pt), ∀ᶠ i in 𝒰, φ a i (limitPointSeq q z i).1 ∈ (limitPointSeq q z i).2.1 ↔ a z.1 ∈ z.2.1 := fun a z => by
    filter_upwards [hφ, ((hu.u z.1).od (a z.1) z.2).1] with i e1 e2
    rw [mem_iff_ord, mem_iff_ord, ← e2.1, ← e1.1]
  refine ⟨{ V := V, H := H, P := P, F := F, pv := pv, ph := ph, s := fun γ η => ?_, ι := fun γ η => ?_,
            fv := fun γ a v => ?_, fp := fun γ a z => ?_, fr := fun γ z hz => ?_ }⟩
  · exact (congrArg Sigma.fst (ph γ η)).trans (pv _ _)
  · obtain ⟨i, ⟨-, r, hr⟩, h1⟩ := (hu.bij.and (eventually_all.mpr (hH γ))).exists
    have h2 : ∀ θ, r (H γ θ) = (A i).H γ (r θ) := fun θ => (X i).inj 
      ((hr _).2.trans ((h1 θ).trans (((A i).ph γ (r θ)).trans (congrArg ((A i).P γ) (hr θ).2)).symm))
    refine r.injective ((hr _).1.symm.trans ?_)
    refine (congrArg (X i).ι (h2 η)).trans (((A i).ι γ (r η)).trans ((h2 (Y.ι η)).trans ?_).symm)
    exact congrArg ((A i).H γ) (hr η).1.symm
  · obtain ⟨i, e1, e2, e3, e4, e5⟩ := (hφ.and ((hV γ v).and ((hF γ a).and (((hu.u v).hom (a v) 0).and
      ((hu.u (V γ v)).hom (F γ a (V γ v)) 0))))).exists
    have h1 : ∀ w : (X i).V, w = (A i).V γ (e i v) → ((A i).F γ (φ a i) w = 0 ↔ φ a i (e i v) = 0) := by
      rintro _ rfl; exact (A i).fv _ _ _
    have h2 := h1 _ e2
    rw [← e3, e1.1, e1.1 a v] at h2
    exact e5.2.2.2.symm.trans (h2.trans e4.2.2.2)
  · obtain ⟨i, e1, e2, e3, e4⟩ := ((hP γ z).and ((hF γ a).and ((mem a z).and (mem (F γ a) (P γ z))))).exists
    rw [← e3, ← e4, e1, e2, (A i).fp γ]
  · by_cases h : γ = 1
    · exact Or.inl h
    obtain ⟨θ, hθ⟩ : ∃ θ, ∀ᶠ i in 𝒰, limitPointSeq q (Y.nd θ) i = limitPointSeq q z i := exists_eventually_of_eventually_exists_finite 𝒰 (by
      filter_upwards [hu.bij, hP γ z] with i ⟨_, r, hr⟩ e1
      rw [hz] at e1
      obtain ⟨η, hη⟩ := ((A i).fr γ _ e1.symm).resolve_left h
      obtain ⟨θ, rfl⟩ := r.surjective η
      exact ⟨θ, (hr θ).2.symm.trans hη⟩)
    exact Or.inr ⟨θ, point_eq_of_eventually_limitPointSeq_eq hu _ _ hθ⟩

omit hu in
theorem ultralimitGroupActionExists_of_nrm : FunctionAndNormValues₂ → UltralimitGroupActionExists := by
  intro _ C _ _ _ K _ _ _ I 𝒰 κ hκ X Y e f q hu Γ _ _ A
  exact nonempty_ultralimit_action hu A hκ

end ProPGrothendieck.NodalCurveReduction
