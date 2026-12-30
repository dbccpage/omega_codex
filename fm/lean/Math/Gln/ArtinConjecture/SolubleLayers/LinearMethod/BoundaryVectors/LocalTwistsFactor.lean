import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TameCharactersFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.GroupRingFactorisation
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G α β I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Site K E} (hS : S.IsUniv)
  (F : Model 𝔈 K) (𝒱 : Weight N)

theorem tendsto_of_holAt {c : ℕ} {f : Chars G ℂ_[p] → ℂ_[p]} (h : E.HolAt (c + 1) f) {δ} (hδ : δ ∈ E.nearSet ℂ_[p] (c + 1)) {l : Filter I}
    {ψ : I → Chars G ℂ_[p]} (t : ∀ g, Tendsto (fun i => (ψ i g).1) l (𝓝 (δ g))) : Tendsto (fun i => f (ψ i)) l (𝓝 (f δ)) := by
  have pos := (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)).trans_le hδ.1
  have t0 : E.t δ ≠ 0 := fun e => by simp [e] at pos
  have unif {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∀ᶠ i in l, ∀ g, ‖(δ g).1 - 1‖ ≤ r → ‖(ψ i g).1 - 1‖ ≤ r := by
    obtain ⟨s, hs⟩ := ‹IsFiniteZpModule p G›.fg
    filter_upwards [s.eventually_all.2 fun g _ => (t g).eventually (eventually_norm_sub_lt _ h0)] with i hi g hg
    have e (g) : ‖((ψ i / δ) g).1 - 1‖ = ‖(ψ i g).1 - δ g‖ := by
      rw [show (ψ i / δ) g = ψ i g / δ g from rfl, Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, Chars.norm_eq_one, div_one]
    simpa using C.Rec.Ser.add_le' ((e g).ge.trans ((Set.ext_iff.1 (Chars.ball_of_dense h0.le h1 hs) (ψ i / δ)).1
      (fun g m => (e g).trans_le (hi g m).le) g trivial)) hg
  obtain ⟨r, h0, h1, hr⟩ := Chars.exists_ball (p := p) δ
  have tt : Tendsto (fun i => E.t (ψ i)) l (𝓝 (E.t δ)) := (t _).sub_const 1
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨a, k, H⟩ := h _ (Chars.affinoid_ball (p := p) h1) ε hε
  have tp : Tendsto (fun i => Chars.poly a (ψ i)) l (𝓝 (Chars.poly a δ)) := tendsto_finset_sum _ fun g _ => (t g).mul_const _
  filter_upwards [unif h0 h1, unif pos (pow_lt_one₀ (norm_nonneg _) (Chars.norm_sub_one_lt (p := p) δ _) c.succ_ne_zero),
    tt.eventually_mem ((IsUltrametricDist.isOpen_sphere 0 (norm_ne_zero_iff.2 t0)).mem_nhds (by simp)),
    (((tt.pow k).inv₀ (pow_ne_zero _ t0)).smul tp).eventually (eventually_norm_sub_lt _ hε)] with i u1 u2 e lt
  rw [mem_sphere_zero_iff_norm] at e
  simpa [dist_eq_norm] using C.Rec.Ser.sub_le' (C.Rec.Ser.add_le'
    (H (ψ i) ⟨fun g m => u1 g (hr g m), e ▸ hδ.1, fun d a b => e ▸ u2 d (hδ.2 d a b)⟩) lt.le) (H δ ⟨hr, hδ⟩)

include hS in
theorem exists_sec : ∃ σ : G →ₜ* Kˣ, (∀ g, ‖(σ g).1‖ = 1 ∧ S.π (σ g) = g) ∧ ∀ j x, IsFar 𝔈 j x → S.Lifts (x.χ.comp σ) x.χ := by
  have := CoefficientExtension₂.ultra K
  have := CoefficientExtension₂.zpFinite p K
  let e : CoefficientExtension₂.U K ≃* G := .ofBijective (S.π.comp (CoefficientExtension₂.incl K)) ⟨(injective_iff_map_eq_one _).2 fun u h => Subtype.ext (hS.inj u u.2 h),
    fun g => let ⟨u, h, e⟩ := hS.surj g; ⟨⟨u, h⟩, e⟩⟩
  refine ⟨(CoefficientExtension₂.incl K).comp ⟨e.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) (S.π.comp (CoefficientExtension₂.incl K)).continuous⟩,
    fun g => ⟨Pow.norm_of_sub_one (e.symm g).2, e.apply_symm_apply g⟩, fun j x hx u hu => ?_⟩
  obtain ⟨m, hm, v, h⟩ := CoefficientExtension₂.teich p hu
  have a : S.π (u / v) = 1 := CoefficientExtension₂.eq_one p hm (by rw [← map_pow, h, map_one])
  have b : x.χ (u / v) = 1 := Units.ext (root_eq_one hm (by rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one]; rfl)
    (hx.pro _ (by rw [Units.val_div_eq_div_val, norm_div, hu, Pow.norm_of_sub_one v.2, div_one])))
  rw [map_div, div_eq_one] at a b
  rw [a, b]
  exact congrArg (fun v : CoefficientExtension₂.U K => (x.χ v).1) (e.symm_apply_apply v)

variable (𝔈) in
def va (A : E.𝔸 (Z2 p)) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : ℂ_[p] := E.val inc A (χ.comp (exists_sec (𝔈 := 𝔈) hS).choose)

theorem ev_isFar : ∀ᶠ x in far 𝔈 K, ∃ j, IsFar 𝔈 j x := eventually_far.2 fun j => ⟨0, fun _ _ h => ⟨j, h⟩⟩

theorem down {P : _ → Prop} (h : ∀ᶠ y in S.far 𝔈 ℂ_[p], P y) : ∀ᶠ x in far 𝔈 K, P (x, x.χ.comp (exists_sec (𝔈 := 𝔈) hS).choose) := by
  filter_upwards [hS.eventually_far.1 h, ev_isFar] with x h ⟨j, k⟩ using h _ ((exists_sec hS).choose_spec.2 j x k)

theorem of_near {P : _ → Prop} (h : ∀ᶠ δ in E.near ℂ_[p], P δ) : ∀ᶠ x in far 𝔈 K, P (x.χ.comp (exists_sec (𝔈 := 𝔈) hS).choose) :=
  down hS (P := fun y => P y.2) ((h.prod_inr _).filter_mono inf_le_left)

theorem val_eq : ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ A, E.val inc A y.2 = va 𝔈 hS A y.1.χ := S.ev_lifts.mono fun y h A => by
  refine congrArg (E.val inc A) (ContinuousMonoidHom.ext fun g => Units.ext ?_)
  obtain ⟨a, b⟩ := (exists_sec (𝔈 := 𝔈) hS).choose_spec.1 g
  have := h _ a
  rwa [b] at this

theorem to_far : Tendsto Prod.fst (S.far 𝔈 ℂ_[p]) (far 𝔈 K) := tendsto_inf_left tendsto_fst

def app (s : Bool) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Filter (Kˣ →ₜ* ℂ_[p]ˣ) :=
  𝓟 {ψ | IsAlg ψ ∧ ∀ σ, side σ = s → integerWeights ψ σ = integerWeights χ σ} ⊓ ⨅ (u : Kˣ) (_ : ‖u.1‖ = 1), comap (fun ψ => (ψ u).1) (𝓝 (χ u))

theorem tendsto_app {s} {χ : Kˣ →ₜ* ℂ_[p]ˣ} {l : Filter I} {ψ} : Tendsto ψ l (app s χ) ↔
    (∀ᶠ i in l, IsAlg (ψ i) ∧ ∀ σ, side σ = s → integerWeights (ψ i) σ = integerWeights χ σ) ∧ ∀ u : Kˣ, ‖u.1‖ = 1 → Tendsto (fun i => (ψ i u).1) l (𝓝 (χ u)) := by
  simp only [app, tendsto_inf, tendsto_principal, tendsto_iInf, tendsto_comap_iff]; rfl

abbrev Cont (s : Bool) (f : (Kˣ →ₜ* ℂ_[p]ˣ) → ℂ_[p]) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Prop := Tendsto f (app s χ) (𝓝 (f χ))

theorem eventually_continuous_value (s c) : ∀ᶠ x in far 𝔈 K, ∀ m (A : E.𝔸 (Z2 p)), A.Over c m → Cont s (va 𝔈 hS A) x.χ := by
  obtain ⟨c', _, h⟩ := E.exists_holAt ℂ_[p] (isPoint_inc (p := p)) c
  filter_upwards [of_near hS (P := (· ∈ E.nearSet ℂ_[p] (c' + 1))) (mem_iInf_of_mem (c' + 1) (mem_principal_self _))] with x hx m A hA
  exact tendsto_of_holAt (h m A hA).1 hx fun g => (tendsto_app.1 tendsto_id).2 _ ((exists_sec hS).choose_spec.1 g).1

theorem cont_null (s) {A} (h : A ∈ CoefficientExtension₂.nulls α (Z2 p) E) : ∀ᶠ x in far 𝔈 K, ∀ a, Cont s (va 𝔈 hS (A a)) x.χ := by
  obtain ⟨c, ⟨m, h⟩, -⟩ := h
  exact (eventually_continuous_value hS s c).mono fun _ k a => k m _ (h a)

def pf : Filter (Pt K) := far 𝔈 K ⊓ 𝓟 {x | Pos F 𝒱 x}

variable {F 𝒱}

theorem positiveFilter_le_far : pf F 𝒱 ≤ far 𝔈 K := inf_le_left
theorem eventually_pos_positiveFilter : ∀ᶠ x in pf F 𝒱, Pos F 𝒱 x := mem_inf_of_right (mem_principal_self _)

theorem pos_dense (s) {P : Pt K → Prop} (h : ∀ᶠ x in pf F 𝒱, P x) : ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → ∃ᶠ ψ in app s x.χ, P ⟨x.n, x.η, ψ⟩ := by
  refine eventually_far.2 fun j => (eventually_far.1 (eventually_inf_principal.1 h) j).imp fun n₀ H x le hx pos => ?_
  have := CoefficientExtension₂.ultra K
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ u : K, ‖u‖ = 1 → ‖u ^ m - 1‖ < 1 := by
    obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
    exact ⟨_, Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt U.f_pos.ne'), fun u h => let ⟨_, a, _⟩ := U.existsUnique_digit h.le; digit_pow a.1 h a.2⟩
  let k (n : ℕ) (σ : Emb p K) : ℤ := (m * (if side σ = s then 0 else 1) * n.factorial : ℕ)
  have alg (n) := (isAlg_algHom (k n)).2 ▸ hx.isAlg.mul (isAlg_algHom (k n)).1
  have val (u : Kˣ) (hu : ‖u.1‖ = 1) : ∃ v : CoefficientExtension₂.U ℂ_[p], ∀ n, (x.χ * algHom (k n)) u = x.χ u * v.1 ^ n.factorial := by
    choose v hv using fun σ : Emb p K => CoefficientExtension₂.lift (x := embIn ℂ_[p] σ u ^ m)
      (by simpa only [← FarTwistSite.norm_embIn σ, map_sub, map_pow, map_one] using hm _ hu)
    refine ⟨∏ σ, v σ ^ (if side σ = s then 0 else 1), fun n => congrArg (x.χ u * ·) (Units.ext ((algHom_apply _ _).trans ?_))⟩
    simp only [k, zpow_natCast, pow_mul, Units.val_pow_eq_pow_val, SubmonoidClass.coe_finset_prod, Units.coe_prod, Subgroup.coe_pow, hv, Finset.prod_pow]
  refine ((tendsto_app (l := atTop) (ψ := fun n => x.χ * algHom (k n))).2
    ⟨.of_forall fun n => ⟨(alg n).1, fun σ e => by rw [(alg n).2]; simp [k, e]⟩, fun u hu => ?_⟩).frequently (Eventually.frequently ?_)
  · obtain ⟨v, e⟩ := val u hu
    simpa only [e, Units.val_mul, Units.val_pow_eq_pow_val, mul_one] using (tendsto_pow_factorial (Pow.norm_of_sub_one v.2)).const_mul (x.χ u).1
  filter_upwards [eventually_all.2 fun σ => eventually_ge_atTop (1 - 𝒱.low - integerWeights x.χ σ).toNat] with n hn
  have e : sm (x.χ * algHom (k n)) = sm x.χ := by
    rw [sm, (alg n).2, show algHom (integerWeights x.χ + k n) = algHom (integerWeights x.χ) * algHom (k n) by
      simp only [algHom, Pi.add_apply, zpow_add, Finset.prod_mul_distrib], mul_div_mul_right_eq_div, sm]
  refine H _ le ⟨hx.even, (alg n).1, by simpa only [e] using hx.sm_eq, fun u hu => ?_⟩ fun s' => ⟨(alg n).1, fun i => ?_⟩
  · obtain ⟨v, e⟩ := val u hu
    simp only [e]; exact (CoefficientExtension₂.U ℂ_[p]).mul_mem (hx.pro u hu) (pow_mem v.2 _)
  · have := hn (F.emb (s', i))
    have := pos.pos i
    have := n.self_le_factorial.trans (Nat.le_mul_of_pos_left _ m0)
    simp only [(alg n).2]; simp only [Pi.add_apply, k, F.side_emb]
    split_ifs with e
    · subst e; omega
    · rw [mul_one]; omega

theorem exists_isOver_va_eq_const {c} (h : c ∈ W2 p) : ∃ r : E.𝔸 (Z2 p), r.IsOver ∧ ∀ᶠ x in far 𝔈 K, va 𝔈 hS r x.χ = c := by
  obtain ⟨z, rfl⟩ := mem_unramifiedIntegers_iff.1 h
  exact ⟨_, Bdry.isOver_algebraMap (algebraMap _ _ z), (of_near hS (E.val_algebraMap (isPoint_inc (p := p)))).mono fun x h =>
    (h _).trans (ev_algebraMap ..)⟩

variable (F 𝒱) in
def overconvergentVectors (α : Type) : AddSubmonoid (Pt K → α → ℂ_[p]) where
  carrier := {v | ∃ A ∈ CoefficientExtension₂.nulls α (Z2 p) E, ∀ᶠ x in pf F 𝒱, ∀ a, va 𝔈 hS (A a) x.χ = v x a}
  zero_mem' := ⟨0, Submodule.zero_mem _, positiveFilter_le_far ((of_near hS (E.val_zero (isPoint_inc (p := p)))).mono fun _ h _ => h)⟩
  add_mem' := fun ⟨A, a, h⟩ ⟨B, b, k⟩ => ⟨_, Submodule.add_mem _ a b, by
    filter_upwards [h, k, positiveFilter_le_far (of_near hS (CoefficientExtension₂.val_add isPoint_inc a b))] with x h k e i using (e i).trans (congrArg₂ _ (h i) (k i))⟩

variable {hS} {v w : Pt K → α → ℂ_[p]}

theorem mem_ov_of_eventually_eq (h : v ∈ overconvergentVectors hS F 𝒱 α) (e : ∀ᶠ x in pf F 𝒱, ∀ a, v x a = w x a) : w ∈ overconvergentVectors hS F 𝒱 α :=
  let ⟨A, a, h⟩ := h; ⟨A, a, (h.and e).mono fun _ h a => (h.1 a).trans (h.2 a)⟩

theorem comp_mem_ov_of_interp {A} (h : Interp F 𝒱 S v A) {f : β → α} (hf : Injective f) : (fun x b => v x (f b)) ∈ overconvergentVectors hS F 𝒱 β :=
  ⟨A ∘ f, h.null.imp fun _ h => ⟨h.1.imp fun _ h _ => h _, fun j => hf.tendsto_cofinite.eventually (h.2 j)⟩,
    eventually_inf_principal.2 ((down hS h.val).mono fun _ h k _ => h k _)⟩

theorem value_mul_mem_overconvergent (h : v ∈ overconvergentVectors hS F 𝒱 α) {r : E.𝔸 (Z2 p)} (hr : r.IsOver) : (fun x a => va 𝔈 hS r x.χ * v x a) ∈ overconvergentVectors hS F 𝒱 α := by
  obtain ⟨A, ⟨c, a⟩, h⟩ := h
  obtain ⟨n, hr, le⟩ := (hr.eventually.and (eventually_ge_atTop c)).exists
  replace a := CoefficientExtension₂.null_mono a le
  obtain ⟨m, hm⟩ := a.1
  refine ⟨_, ⟨n, a.mul_left fun _ => hr⟩, ?_⟩
  filter_upwards [h, positiveFilter_le_far (of_near hS (E.eventually_conv (isPoint_inc (p := p)) n))] with x h k i
  rw [← h]; exact Bdry.Conv.val_mul k hr (hm i)

def Low (l : Filter I) (v : I → ℂ_[p]) : Prop := ∃ r < 1, ∀ᶠ x in l, ‖v x‖ ≤ r

theorem Low.mono {l : Filter I} {v w : I → ℂ_[p]} (h : Low l v) (k : ∀ᶠ x in l, ‖w x‖ ≤ ‖v x‖) : Low l w :=
  h.imp fun _ h => ⟨h.1, (k.and h.2).mono fun _ h => h.1.trans h.2⟩

variable (hS F 𝒱) in
theorem exists_filter : ∃ l ≤ pf F 𝒱, (∀ r : E.𝔸 (Z2 p), r.IsOver → (∀ v, Low l v → Low l fun x => va 𝔈 hS r x.χ * v x) ∧
      (IsUnit r → ¬ Low l fun x => va 𝔈 hS r x.χ)) ∧
    ∀ α, ∀ A ∈ CoefficientExtension₂.nulls α (Z2 p) E, (∀ a, ¬ IsUnit (A a)) → ∃ r < 1, ∀ᶠ x in l, ∀ a, ‖va 𝔈 hS (A a) x.χ‖ ≤ r := by
  obtain ⟨y, t, wt, H⟩ := hS.exists_seq 𝔈 fun _ => 1 - 𝒱.low
  have e := t.eventually (val_eq hS)
  refine ⟨map (Prod.fst ∘ y) atTop, le_inf (to_far.comp t) (tendsto_principal.2 (.of_forall fun n s => ⟨(wt n).1, by simp [(wt n).2]⟩)),
    fun r hr => ?_, fun α A ⟨c, h⟩ n => ((H α A c h).2 n).imp fun r h => ⟨h.1, eventually_map.2 ((h.2.and e).mono fun _ h a => h.2 _ ▸ h.1 a)⟩⟩
  have mul {r : E.𝔸 (Z2 p)} (hr : r.IsOver) (v) : Low (map (Prod.fst ∘ y) atTop) v → Low (map (Prod.fst ∘ y) atTop) fun x => va 𝔈 hS r x.χ * v x := by
    rintro ⟨a, a1, h⟩
    obtain ⟨c, hr⟩ := hr.eventually.exists
    obtain ⟨b, b1, hb⟩ := (((continuous_mul_const a).tendsto' 1 a (one_mul a)).eventually_lt_const a1).exists_gt
    exact ⟨_, hb, eventually_map.2 <| by
      filter_upwards [(H Unit (fun _ => r) c ⟨⟨c, fun _ => hr⟩, by simp⟩).1 b b1, eventually_map.1 h, e] with n k h e using
        norm_mul_le_of_le (e r ▸ k ()) h⟩
  refine ⟨mul hr, fun u h => ?_⟩
  obtain ⟨r', e⟩ := u.exists_right_inv
  obtain ⟨a, a1, h⟩ := mul (hr.of_mul_eq_one e) _ h
  obtain ⟨x, h, k, o⟩ := (h.and ((of_near hS ((E.val_mul isPoint_inc hr (hr.of_mul_eq_one e)).and
    (E.val_one (isPoint_inc (p := p))))).filter_mono (to_far.comp t))).exists
  simp only [va] at h
  rw [mul_comm, ← k, e, o, norm_one] at h
  exact a1.not_ge h

end ArtinSoluble.L.Vec.GroupRingFactorisation
