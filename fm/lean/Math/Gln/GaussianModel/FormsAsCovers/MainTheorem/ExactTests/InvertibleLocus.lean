import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.SmallWallWeight

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole isWhole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} {z V W G D : P → ℝ} {Θ : Tests.Poly P} {κ : TheoryConstantsCost} {m : ℕ} {T : Sheaves P} {M : T.Ob} {ζ : Class P} {t : ℕ → Term P}

variable (T z M) in
def IsAway : Prop := ∀ᶠ δ in 𝓝[>] (0 : ℝ), T.mass (T.cone (δ • z) M) = 0

theorem isAway_of (fit : Fit κ T) (e : T.Eff z) (h : T.mass (T.cone z M) = 0) : IsAway z T M := by
  obtain ⟨R, pR, dom⟩ := ((eventually_gt_atTop 0).and (eventually_dom e.1)).exists
  filter_upwards [Ioc_mem_nhdsGT (inv_pos.2 pR), Ioc_mem_nhdsGT one_half_pos] with δ a b
  have d := (dom.smul ((abs_of_pos a.1).trans_le a.2)).mono (inv_mul_le_one (a := R))
  refine (T.mass_nonneg _).antisymm' ?_
  grw [fit.rules.mass_cone (eff_smul e a.1.le) e fun p => by have : 0 ≤ z p := e.2 p; dsimp; nlinarith [b.2], T.mass_twist le_rfl d.neg.1 d.neg.2 rfl, h]; simp

def Void (T : Sheaves P) (z W G : P → ℝ) (Θ : Tests.Poly P) : Prop :=
  ∀ ⦃c χ M⦄, T.IsTest (fun _ => True) c χ → IsAway z T M → T.LiesOn W M → ∀ ⦃E⦄, T.Eff E → E ≤ G → T.op (X E * Θ) χ M = 0

variable [Divisors P] [Divisors Y]

theorem void_ample {k ξ η} {a b : Fin k → _} (E : Near.IsEdge (whole P) z W G ξ η a b) (thom : IsThom (whole P) k z ξ η Θ) (h : IsBand (whole P) z W) :
    ∀ᶠ T in ample (whole P) κ.C κ.K, Fit κ T → ∀ {c χ M}, T.IsTest (fun _ => True) c χ → IsAway z T M → T.LiesOn W M → T.LiesOn G M → T.op Θ χ M = 0 := by
  obtain ⟨ι, _, F, e, x⟩ := exists_scales (Sum.elim a b) (by simp [E.left.memDivisors, E.right.memDivisors]) h.dW E.div E.nonneg E.below
  choose dF _ le r pr half S x using x
  choose B tame using fun i => thom.tame h (dF i) <| E.tame (C := κ.C) (K := κ.K) h (dF i) (fun p q => q.trans_le (le i p)) (pr i) (half i) (S i).toLeft (S i).toRight
    (fun p q j => by simpa using x i p q (.inl j)) fun p q j => by simpa using x i p q (.inr j)
  filter_upwards [eventually_all.2 tame, ample_le (eventually_all.2 fun i => eventually_countable_forall.2 fun l : ℕ => Space.eventually_inf (dF i) (h.deep l)), ample_dom h.dz one_pos,
    ample_le ((eventually_nef h.convex).and ((eventually_nef h.concave).and (eventually_nef ((whole P).sup_mem h.concave (zero_mem _))))),
    ample_le (eventually_countable_forall.2 fun l : ℕ => eventually_eff (h.deep l)), ample_le (eventually_rich_subtheory (eventually_cover F E.div dF (Fintype.card ι) fun p q => by
      rw [← e, Finset.sum_apply] at q ⊢
      exact (Finset.exists_le_of_sum_le (Finset.nonempty_of_sum_ne_zero q.ne') (by simp [← Finset.mul_sum])).imp fun _ => And.right))] with T tame inf dom nef eff cover fit c χ M t away band on
  obtain ⟨δ, away, pδ, one⟩ := (Eventually.and away (Ioc_mem_nhdsGT one_pos)).exists
  have ez := eff_smul ⟨dom.div, h.nonneg⟩ pδ.le
  have q := fit.sub nef.2 ez.2 (T.Nef.smul_mem pδ.le nef.1) (by simpa using (dom_smul dom pδ.le one).2)
  refine cover q (T.op Θ χ ·.1) (fun _ _ _ e _ _ _ => thick_top.additive_op t.1 Θ e trivial trivial trivial) (fun i N (on : T.LiesOn _ N.1) => ?_) ⟨M, band, away⟩ on
  have deep (l : ℕ) : q.sheaves.LiesOn (W - (l : ℝ) • z) N := by
    obtain ⟨n, kills⟩ := N.2.1
    obtain ⟨j, big⟩ := exists_nat_ge (n * l / δ)
    let D (i : Option (Fin j)) := i.elim ((n : ℝ) • ((W - (l : ℝ) • z) ⊔ 0)) fun _ => δ • z
    have pos : ∀ i, T.Eff (D i) := Option.rec (eff_smul (eff l) n.cast_nonneg) fun _ => ez
    obtain ⟨R, one, dom⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun s => eventually_dom (sum_mem (t := s) fun i _ => (pos i).1))).exists
    refine (q.sheaves.cut_sum (M := N) one (fun i => (pos i).2) dom (T.kills_mono kills fun p _ => ?_)).mem (thick_liesOn _) ?_
    · have : 0 ≤ z p := h.nonneg p
      simp only [Fintype.sum_option, D, Option.elim, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      dsimp; grw [← le_max_left, ← big]; apply le_of_eq; field_simp; ring
    rintro L ⟨_ | _, k⟩
    exacts [liesOn_sup_zero ▸ k.liesOn.of_smul, (thick_liesOn _).zero ((T.mass_nonneg _).antisymm' ((fit.rules.summand ez k).trans L.2.2.le))]
  refine abs_nonpos_iff.1 (Norm.Setup.le_of_eps (f := fun ε => c * (ε * T.mass N.1)) fun ε p => ?_)
  obtain ⟨l, tame⟩ := Eventually.exists (tame i ε p)
  obtain ⟨θ, tame, zero⟩ := (((TendstoNhdsWithinIoi.mul_const pδ (tendsto_id (x := 𝓝[>] 0))).eventually ((zero_mul δ).symm ▸ tame)).and (isAway_of fit ez N.2.2)).exists
  exact (tame c χ _ t (inf i l _ (on.mono fun _ _ => min_le_right ..) (deep l))).trans_eq (by simp [Near.slope, mul_smul, zero])

theorem IsAway.smul (h : IsAway z T M) {c : ℝ} (p : 0 < c) : IsAway (c • z) T M := by
  simpa only [IsAway, smul_smul] using! (TendstoNhdsWithinIoi.mul_const p (tendsto_id (x := 𝓝[>] 0))).eventually (p := fun δ => T.mass (T.cone (δ • z) M) = 0) (by rwa [zero_mul])

theorem Pulls.void {ρ : Y → P} (s : Pulls ρ) {Λ : Type} [PseudoMetricSpace Λ] {k ξ η e u} {g : P → Λ} {a b : Fin k → _} (tube : IsTube (whole P) z W D e u g ξ η a b)
    (thom : IsThom (whole P) k z ξ η Θ) (h : IsBand (whole P) z W) (deg : Θ.IsHomogeneous m) (vars : ∀ u ∈ Θ.vars, u ∈ (whole P).Div) {z' : Y → ℝ} {t : ℝ} (pt : 0 < t)
    (ez : z ∘ ρ = t • z') : ∀ᶠ T in (whole Y).rich, Fit κ T → Void T z' (W ∘ ρ) ((e ⊓ u) ∘ ρ) (rename (· ∘ ρ) Θ) := by
  have out := Pulls.out (P := P)
  obtain ⟨_, ⟨H, cH, rfl⟩, void⟩ := void_ample (κ := κ) (out.tube tube (zero_mem _) le_rfl le_sup_right).edge (out.thom thom) ⟨out h.convex, fun _ => h.nonneg _, out h.concave⟩
  filter_upwards [s.rich void, eventually_div (Space.mem_div (Y := whole Y) (s cH)), eventually_div (s.div h.dz), s.op_eq (deg.rename_isHomogeneous (f := (· ∘ Inert.out))) fun _ i => by
    classical obtain ⟨u, j, rfl⟩ := MvPolynomial.mem_vars_rename _ _ i; exact out.div (vars u j)] with T void div dz eq fit c χ M test away on E eff le
  obtain ⟨R, pR, dom, dE⟩ := ((eventually_gt_atTop 0).and ((eventually_dom div).and (eventually_dom eff.1))).exists
  have p := inv_pos.2 pR; have small := eff_smul eff p.le
  have zero : NormOn T (fun M => IsAway (z ∘ ρ) T M ∧ T.LiesOn (W ∘ ρ) M ∧ T.LiesOn ((e ⊓ u) ∘ ρ) M) (rename (· ∘ ρ) Θ) 0 := fun c χ test M on => by
    have := (congrFun (eq p test) M).symm.trans (void _ p ((Push.inert T ρ p).fit_directImage fit).rules (by
        show (Push.inert T ρ p).map _ ∈ T.Nef
        rw [map_sub, Push.map_H]; simpa only [smul_sub, inv_smul_smul₀ pR.ne'] using! T.Nef.smul_mem p.le dom.2) ((Push.inert T ρ p).fit_directImage fit) (Push.isTest.2 test)
      (Eventually.mono (on.1.smul p) fun δ k => by rw [smul_comm] at k; exact k) (Push.liesOn_comp ▸ on.2.1) (Push.liesOn_comp ▸ on.2.2))
    simp only [MvPolynomial.rename_rename] at this
    simpa using! (mul_eq_zero.1 this).resolve_left (by positivity)
  simpa [mul_nonpos_iff, p.le, pR.not_ge] using abs_mul_le_cone zero eff p ((dE.smul (abs_of_pos p).le).mono inv_mul_le_one) test (M := M)
    ⟨(Eventually.and (ez ▸ away.smul pt : IsAway (z ∘ ρ) T M) self_mem_nhdsWithin).mono fun δ k => by
        rw [T.cone_comm (eff_smul ⟨dz, fun _ => h.nonneg _⟩ (le_of_lt k.2)) small]; exact ((thick_liesOn 0).cone small ((thick_liesOn 0).zero k.1)).mass_eq le_rfl,
      (thick_liesOn _).cone small on, (T.kills_cone small M).liesOn.of_smul.of_smul.mono fun q _ => le q⟩

open NumberField FormsAsCovers.Near.Copy in
theorem TubeFamily.void {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] {pr : P → Graph.Pair n} {ε} (A : TubeFamily N pr ε) (h : True.IsFamily pr) (f i)
    {ρ : Y → P} (s : Pulls ρ) : ∀ᶠ T in (whole Y).rich, Fit κ T →
      Void T (fun y => (pr (ρ y)).chain.z) (A.W ∘ ρ) ((A.patches f).G i ∘ ρ) (rename (· ∘ ρ) ((A.patches f).Θ i)) := by
  obtain ⟨⟨c, close⟩, γ, eq⟩ := And.intro A.real.close (A.real.thom.exists_eq (Subtype.prop _) (Subtype.prop _))
  have pos p := (pr p).chain.z_nonneg
  have up {j} (q : Many n P j) := le_mul_of_one_le_left (pos q.2) (one_le_pow₀ (n := j) q.1.one_le)
  have tube := isTube_congr (isTube_mono (fun _ => Grand.Chain.z_nonneg _) (fun q => (Grand.Chain.smul_z ..).trans_le (up q)) A.tubes.data.tube)
    (Subtype.prop _) (Subtype.prop _) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).1) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).2) fun _ _ => rfl
  let π := A.tubes.copies f isWhole 0
  obtain ⟨e, pe, -, ee⟩ := π.fibre i
  have := Pulls.void (κ := κ) (m := Grand.frank n - 1) (Pulls.comp (π.copy i) s) tube A.real.thom
    ⟨Many.convex (convex_z ⟨h.chains.2, h.chains.3⟩) le_rfl, fun q => (pos _).trans (up q), Many.convex_snd A.concave⟩ (True.isHomogeneous_thom A.real.thom)
    (fun _ i => by classical obtain ⟨u, -, rfl⟩ := MvPolynomial.mem_vars_rename _ _ (eq ▸ i); exact u.2) (z' := fun y => (pr (ρ y)).chain.z) pe (congrArg (· ∘ ρ) ee)
  rwa [show rename (· ∘ ρ) ((A.patches f).Θ i) = _ from MvPolynomial.rename_rename ..]

theorem Term.IsValid.vertical {t : Term P} (v : t.IsValid m) (low : ∃ c : ℝ, t.e ≤ c • z) (dz : z ∈ (whole P).Div) (pz : 0 ≤ z) {ρ : Y → P} (s : Pulls ρ) {D} (d : D ∈ (whole Y).Div) (p : 0 ≤ D) :
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ {c χ M}, T.IsTest (fun _ => True) c χ → IsAway (z ∘ ρ) T M → T.op ((t.pull ρ).poly D) χ M = 0 := by
  obtain ⟨⟨a, low⟩, b, top⟩ := And.intro low v.2
  filter_upwards [eventually_div (s.div dz), eventually_div ((v.pull s).first d p)] with T dz div fit c χ M test away
  obtain ⟨R, pR, dom⟩ := ((eventually_gt_atTop 0).and (eventually_dom dz)).exists
  have pos := inv_pos.2 pR
  obtain ⟨δ, k, zero⟩ := ((fit.rules.abs_op_le (z := R⁻¹ • z ∘ ρ) (a := (|b| * |a| + 1) * R) (smul_nonneg pos.le fun _ => pz _) ((dom.smul (abs_of_pos pos).le).mono inv_mul_le_one) div (by positivity) fun y => by
    have : 0 ≤ z (ρ y) := pz _; have e : t.e (ρ y) ≤ a * z (ρ y) := low _
    show |t.f (ρ y) * min (D y) (t.e (ρ y))| ≤ _ * (R⁻¹ * z (ρ y))
    grw [abs_mul, (top _).trans (le_abs_self b), abs_of_nonneg (a := min _ _) (le_min (p y) (v.1 _)), min_le_right, e, ← (lt_add_one _).le, ← le_abs_self a]; apply le_of_eq; field_simp).and (away.smul pos)).exists
  simpa [Term.poly, op_mul, Near.slope, zero] using k _ _ M (thick_top.exists_op test (t.pull ρ).Θ).choose_spec

theorem Class.Extends.op_eq (h : ζ.Extends z t) (v : ζ.IsValid m) (dz : z ∈ (whole P).Div) (pz : 0 ≤ z) {ρ : Y → P} (s : Pulls ρ) {D} (d : D ∈ (whole Y).Div) (p : 0 ≤ D) (j) :
    ∃ I ≥ j, ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ {c χ M}, T.IsTest (fun _ => True) c χ → IsAway (z ∘ ρ) T M →
      T.op ((ζ.pull ρ).poly D j) χ M = T.op (∑ i ∈ Finset.range I, ((t i).pull ρ).poly D) χ M := by
  obtain ⟨I, le, u, e, low⟩ := h j
  classical
  refine ⟨I, le, (u.toFinset.eventually_all.2 fun a m => (show a.IsValid _ from v j a (e ▸ Multiset.mem_add.2 (.inr (Multiset.mem_toFinset.1 m)))).vertical (κ := κ)
    (low a (Multiset.mem_toFinset.1 m)) dz pz s d p).mono fun T h fit c χ M test away => ?_⟩
  simp only [Class.poly, Class.pull, e, Multiset.map_add, Multiset.sum_add, map_add, Multiset.map_map]
  exact add_eq_left.2 (Multiset.sum_induction (p := fun θ => T.op θ χ M = 0) _ (fun _ _ a b => by simp [a, b]) (by simp)
    (Multiset.forall_mem_map_iff.2 fun a m => h a (Multiset.mem_toFinset.2 m) fit test away))

open NumberField in
theorem Class.Extends.linear {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] {pr : P → Graph.Pair n} {ε} {A : TubeFamily N pr ε} {f}
    (h : ζ.Extends (fun p => (pr p).chain.z) (patch (A.patches f))) (v : ζ.IsValid m) (family : True.IsFamily pr) {ρ : Y → P} (s : Pulls ρ) {D E G : Y → ℝ} {δ : ℝ} (mem : δ ∈ Set.Ioc 0 1)
    (dD : D ∈ (whole Y).Div) (dE : E ∈ (whole Y).Div) (dG : G ∈ (whole Y).Div) (pD : 0 ≤ D) (pE : 0 ≤ E) (on : ∀ y, 0 < G y → G y ≤ A.W (ρ y) ∧ E y ≤ A.W (ρ y) ∧ D y = δ * E y) :
    ∀ᶠ T in (whole Y).rich, ∀ j, Fit κ T → ∀ {c χ M}, T.IsTest (fun _ => True) c χ → T.LiesOn G M → T.mass (T.cone (fun y => (pr (ρ y)).chain.z) M) = 0 →
      T.op ((ζ.pull ρ).poly D j) χ M = δ * T.op ((ζ.pull ρ).poly E j) χ M := eventually_countable_forall.2 fun j => by
  classical
  have dz := Space.mem_div (Y := whole P) (Copy.convex_z ⟨family.chains.2, family.chains.3⟩); have pz p := (pr p).chain.z_nonneg
  suffices ∀ a ∈ (ζ.terms j).toFinset, ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ {c χ M}, T.IsTest (fun _ => True) c χ → T.LiesOn G M → IsAway (fun y => (pr (ρ y)).chain.z) T M →
      T.op ((a.pull ρ).poly D) χ M = δ * T.op ((a.pull ρ).poly E) χ M by
    filter_upwards [(Finset.eventually_all _).2 this, eventually_div (s.div dz)] with T h div fit c χ M t on zero
    replace h a m := h a (Multiset.mem_toFinset.2 m) fit t on (isAway_of fit ⟨div, fun _ => pz _⟩ zero)
    simp only [Class.poly, Class.pull]
    generalize ζ.terms j = u at h
    induction u using Multiset.induction with
    | empty => simp
    | cons a u ih => simp only [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, Pi.add_apply, mul_add, h a (by simp), ih fun a m => h a (by simp [m])]
  intro a m
  obtain ⟨I, -, u, e, low⟩ := h j
  have valid := v j a (Multiset.mem_toFinset.1 m)
  obtain m | m := (Multiset.mem_add.1 (e ▸ Multiset.mem_toFinset.1 m)).symm
  · filter_upwards [valid.vertical (κ := κ) (low a m) dz pz s dD pD, valid.vertical (κ := κ) (low a m) dz pz s dE pE] with T x y fit c χ M t _ z using by rw [x fit t z, y fit t z, mul_zero]
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
  have times := (Times.of (Θ := rename (· ∘ ρ) ((A.patches f).Θ i)) ((valid.pull s).first dD pD)).sub ((Times.of ((valid.pull s).first dE pE)).smul δ)
  have size y (q : 0 < G y) : |(((patch (A.patches f) i).pull ρ).first D - δ • ((patch (A.patches f) i).pull ρ).first E) y| ≤ (A.patches f).G i (ρ y) := by
    obtain ⟨⟨pos, one⟩, -, top, eq⟩ := And.intro mem (on y q)
    obtain ⟨a, c, d⟩ : 0 ≤ E y ∧ 0 ≤ (A.patches f).e i (ρ y) ∧ 0 ≤ (A.patches f).G i (ρ y) := ⟨pE y, valid.1 _, A.tubes.data.tube.edge.nonneg _⟩
    show |(A.patches f).w i (ρ y) * min (D y) ((A.patches f).e i (ρ y)) - δ * ((A.patches f).w i (ρ y) * min (E y) ((A.patches f).e i (ρ y)))| ≤ _
    rw [mul_left_comm, ← mul_sub, eq]
    by_cases z : (A.patches f).w i (ρ y) = 0
    · simp [z, d]
    obtain le | lt := le_or_gt (E y) ((A.patches f).e i (ρ y))
    · simp [le, (mul_le_of_le_one_left a one).trans le, d]
    have := min_le_left (δ * E y) ((A.patches f).e i (ρ y)); have := min_le_right (δ * E y) ((A.patches f).e i (ρ y))
    grw [abs_mul, show |(A.patches f).w i (ρ y)| ≤ 1 from (f.gentle i).abs_le _, one_mul, min_eq_right lt.le, abs_of_nonneg (sub_nonneg.2 (le_min (by gcongr) (mul_le_of_le_one_left c one))),
      ← show min ((A.patches f).e i (ρ y)) (A.W (ρ y) - (A.patches f).e i (ρ y)) ≤ (A.patches f).G i (ρ y) from
        min_le_min_left _ (sub_le_iff_le_add'.2 (A.tubes.data.band _ (f.support i _ z)).2)]
    exact le_min (by nlinarith) (by nlinarith)
  generalize _ - δ • ((patch (A.patches f) i).pull ρ).first E = x at times size
  have pG : 0 ≤ (A.patches f).G i ∘ ρ := fun _ => A.tubes.data.tube.edge.nonneg _
  have part {x} (d : x ∈ (whole Y).Div) : (x ⊔ 0) ⊓ (A.patches f).G i ∘ ρ ∈ (whole Y).Div :=
    inf_div (sup_div d (zero_mem _)) (s.div (((A.tubes.copies f isWhole 0).copy i).div A.tubes.data.tube.edge.div))
  filter_upwards [A.void (κ := κ) family f i s, eventually_div (part times.1), eventually_div (part (neg_mem times.1)),
    times.op_eq ((Times.of (part times.1)).sub (.of (part (neg_mem times.1)))) dG fun y q => by
      have := abs_le.1 (size y q); dsimp; generalize (A.patches f).G i _ = a at this; clear * - this; grind only [= min_def, = max_def]] with T void a b eq fit c χ M t lies z
  replace void := void fit t z (lies.mono (on · · |>.1))
  replace eq := (eq t lies).trans (by
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, void ⟨a, le_inf le_sup_right pG⟩ inf_le_right, void ⟨b, le_inf le_sup_right pG⟩ inf_le_right, sub_self] : _ = (0 : ℝ))
  simp only [Term.poly, show ((patch (A.patches f) i).pull ρ).Θ = (A.patches f).c i • rename (· ∘ ρ) ((A.patches f).Θ i) from map_smul .., mul_smul_comm, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at eq ⊢
  linear_combination (A.patches f).c i * eq

theorem Stock.cauchy {q l F Z τ Z' V' π} (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (ext : ζ.Extends z t) :
    ∃ A, ∀ ε > 0, ∃ π : Tests.Poly (P × ℝ), ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ),
    R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef → Near.NormOn T (fun _ => True) (rename (· ∘ σ) π) (A * R ^ (m + 1 + 1)) ∧
      ∀ᶠ j in atTop, Near.NormOn T (fun M => T.mass (T.cone (fun y => z (σ y).1) M) = 0) (rename (· ∘ σ) (ζ.line V j - π)) (ε * R ^ (m + 1 + 1)) := by
  obtain ⟨b, sum, bound⟩ : ∃ b : ℕ → ℝ, Summable (fun i => |π.c i| * b i) ∧ ∀ i, Bounded (True.wider F) (π.cycle (point (V ∘ down) coord) i) (b i) :=
    ⟨_, .symm ⟨h.sound.tidy.bounded_cycle, (h.sound.tidy.summable.mul_right ((True.wider F).R * fee (True.wider F))).congr fun _ => by ring⟩⟩
  refine ⟨∑' i, |π.c i| * b i, fun ε pε => ?_⟩
  obtain ⟨J, tail⟩ := sum.vanishing (Iic_mem_nhds pε)
  obtain ⟨I, big⟩ := J.exists_nat_subset_range
  refine ⟨∑ i ∈ .range I, ((t i).pull Prod.fst).poly (point (V ∘ Prod.fst) Prod.snd), fun Y _ σ s => ?_⟩
  have dz : z ∈ (whole P).Div := pulls_origin.div (u := z ∘ down) (h.frames.fibre ▸ F.dom.div)
  choose K late eq using ext.op_eq (κ := κ) h.valid dz h.frames.nonneg (Pulls.fst.comp s) (s.div h.div) fun _ => le_max_right ..
  filter_upwards [eventually_countable_forall.2 eq, eventually_div ((Pulls.fst.comp s).div dz),
    fitted_iff.1 (h.frames.unit s (True.Wall.theories_wider (F := F) (eventually_countable_forall.2 fun i => (bound i).norm))),
    eventually_countable_forall.2 fun i => s.op_eq (θ := (patch π i).poly (point (V ∘ down) coord)) ((MvPolynomial.isHomogeneous_X ℝ _).mul (h.good i).valid.5) fun u m =>
      Norm.Setup.tame_div (MvPolynomial.mem_supported.1 ((True.wider F).polys.smul_mem (bound i).mem (π.c i)) (patch_poly (π := π) i ▸ m))] with T eq div norm push fit R one nef
  have main (S : Finset ℕ) {c χ} M (test : T.IsTest (fun _ => True) c χ) :
      |T.op (∑ i ∈ S, ((t i).pull (Prod.fst ∘ σ)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ)) χ M| ≤ (∑ i ∈ S, |π.c i| * b i) * R ^ (m + 1 + 1) * c * T.mass M := by
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    have e := push i (inv_pos.2 (one_pos.trans_le one)) test
    conv_lhs at e => rw [patch_poly, map_smul]
    simp only [(h.terms i).2, ← Term.pull_poly, Term.pull_pull] at e
    have : _ ≤ _ * T.mass M := (congrArg (|· M|) e).ge.trans ((((norm fit R one nef).1 i thick_top (Push.isTest.2 test)).smul (π.c i)).le trivial)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, inv_pow, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at this
    exact this.trans_eq (by ring)
  simp only [map_sub (rename (R := ℝ) fun u : P × ℝ → ℝ => u ∘ σ), map_sum (rename (R := ℝ) fun u : P × ℝ → ℝ => u ∘ σ),
    ← Term.pull_poly, Term.pull_pull, Class.line, ← Class.pull_poly, Class.pull_pull]
  refine ⟨fun c χ test M _ => (main _ M test).trans ?_, (eventually_ge_atTop I).mono fun j le c χ test M zero => ?_⟩ <;> have := test.2 <;> have := T.mass_nonneg M
  · gcongr; exact sum.sum_le_tsum _ fun i _ => mul_nonneg (abs_nonneg _) (bound i).2
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, eq j fit test (isAway_of fit ⟨div, fun _ => h.frames.nonneg _⟩ zero), ← Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub,
    ← Finset.sum_sdiff_eq_sub (Finset.range_mono (le.trans (late j)))]
  grw [main _ M test, Set.mem_Iic.1 (tail _ (Finset.sdiff_disjoint.mono_right big))]

end FormsAsCovers.Summit.Exact
