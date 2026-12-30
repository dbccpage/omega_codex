import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Shape
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas

open NumberField Filter Topology RamanujanSelberg Matrix Function
open GeneralLinearForms.Local (PlaceOf CompletionLanglandsSubgroup LG)
open GeneralLinearForms.LanglandsGroupStatements (primeDegreeK FunctorialLifts₂.ps)
open Automorphic (IsChar)
open GaussianFoundations LanglandsGroupTheory GaussianFoundations.Integers
open GeneralLinearForms.Link

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.Unique (ph proj_apply_of_mem_ker componentMapKernel exists_small)
variable {K : Type} [Field K] [NumberField K]

theorem flow_ext {Y : GaussianFoundations.Flow} {G : Type} [_root_.Group G] (π : Y →* G) {a b : Y} (h : π (ph Y a) = π (ph Y b)) (p : Y.pos a = Y.pos b) : π a = π b := by
  have h : π (Y.real (-Y.pos a) * a) = π (Y.real (-Y.pos b) * b) := h
  rw [p, map_mul, map_mul] at h
  exact mul_left_cancel h
theorem pos_conj (Y : GaussianFoundations.Flow) (x z : Y) : Y.pos (x * z * x⁻¹) = Y.pos z := by
  have := Y.pos_mul (x * z * x⁻¹) x
  rw [inv_mul_cancel_right, Y.pos_mul] at this
  linarith
theorem pos_pow (Y : GaussianFoundations.Flow) (z : Y) (n : ℕ) : Y.pos (z ^ n) = n * Y.pos z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Y.pos_mul, ih]; push_cast; ring

theorem abelian {A ι : Type} [CommGroup A] [TopologicalSpace A] {l : Filter ι} {R : ι → A → Prop} (h : ∀ η : A → ℂ, IsChar 1 η → ∀ᶠ v in l, ∀ a, R v a → η a = 1)
    {d : ℕ} (σ : UnitaryRep A d) : ∀ᶠ v in l, ∀ a, R v a → σ a = 1 := by
  have := Automorphic.Curve.char_induction (P := fun d χ => ∀ᶠ v in l, ∀ a, R v a → χ a = d) (Automorphic.isChar_iff.2 ⟨σ.toMonoidHom, σ.continuous, fun _ => rfl⟩)
    (.of_forall (by simp)) (fun _ _ a b => (a.and b).mono fun v k a r => by simp [k.1 a r, k.2 a r]) fun {d} ρ c u s => by
      choose e he using fun a => s (ρ a) fun g => (Commute.all a g).map ρ
      have e0 (a) : ρ a 0 0 = e a := by simp [he a]
      have mu (a b) : e (a * b) = e a * e b := by rw [← e0, map_mul, he a, he b]; simp [mul_comm]
      refine (h e (Automorphic.isChar_one_iff.2 ⟨funext e0 ▸ c.matrix_elem 0 0, fun a => ?_, mu⟩)).mono fun v k a r => by simp [he a, k a r]
      have x : e a⁻¹ = star (e a) := by rw [← e0, u, ← e0]; rfl
      have y := mu a a⁻¹
      rw [mul_inv_cancel, ← e0, map_one, x, one_apply_eq] at y
      have := congrArg norm y
      rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg (e a)]
  exact this.mono fun v k a r => ST.eq_one_of_trace _ (k a r)

variable (W : CommonWitness)
def Loc (v : Pl K) (n : ℕ) (z : W.M.Z) : Prop := ∃ (p : Nat.Primes) (y : W.M.Z) (g : LG p) (t : K →+* PadicAlgCl p),
  W.M.GivesPadicEmbedding y t ∧ PlaceOf t v ∧ QuaternionForms.WeilGroup.deg g.1 = primeDegreeK v * n ∧ z = y⁻¹ * W.M.j p g * y

theorem one {φ : W.M.H K → ℂ} (c : IsChar 1 φ) : ∀ᶠ v in cofinite, ∀ u u' : W.M.H K, W.M.Fr K v u' → Loc W v 1 u → φ u = φ u' := by
  obtain ⟨γ, t⟩ := W.M.sys K ⟨φ, c.continuous⟩ 1 c (.inr rfl)
  obtain ⟨Y, h, -⟩ := (W.liftingCondition.rules K).1.full γ ((W.M.aut K γ).2 ⟨_, t⟩).1
  filter_upwards [h.2, t.2.1] with v s k ⟨u, m⟩ u' f ⟨p, y, g, τ, a, pl, d, e⟩
  obtain rfl : u = _ := e
  have R := ((W.liftingCondition.rules K).2.2.2 p).1
  have := W.liftingCondition.good K Y γ h t.2.2 p τ v _ pl s g ((R.mem y τ g a).1 m) 1 d
  rw [W.liftingCondition.well K _ γ t, R.eq y τ _ g a t.1.choose_spec.map_conj, ← k u' f 1, pow_one] at this
  exact (dite_eq_left m).symm.trans this

theorem above {p : Nat.Primes} {t : K →+* PadicAlgCl p} {v : Pl K} (h : PlaceOf t v) : v ∈ Maass.Legs.primesAbove K p :=
  Maass.Legs.mem_primesAbove.2 ((h _).2 (by
    have : ‖algebraMap ℚ_[p] (PadicAlgCl p) (p : ℕ)‖ < 1 := by rw [PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
    simpa using this))

section
variable {L : Lin} [GaussianFoundations.World L] [Large L] {Θ : Theta L} {N : Cover Θ W.M.Z} (Λ : Labels N K) (c : Λ.group ≃ₜ* W.M.H K) (cv : ∀ w, (c w).1 = w.1)
  (hc : ∀ v w, Λ.IsFrob v w ↔ W.M.Fr K v (c w)) (jp : ∀ p g, W.M.Z.pos (W.M.j p g) = QuaternionForms.WeilGroup.deg g.1 * Real.log p)
include jp in
theorem Loc.pos {v : Pl K} {z} (h : Loc W v 1 z) : W.M.Z.pos z = Real.log (Ideles.pnorm v) := by
  obtain ⟨p, y, g, t, -, pl, d, rfl⟩ := h
  have := pos_conj _ y⁻¹ (W.M.j p g)
  rw [inv_inv] at this
  rw [this, jp, d, pnorm_eq_pow (above pl)]
  simp [primeDegreeK, primeDegree, Ideles.pnorm]

include cv hc jp
theorem cls : ∀ᶠ v : Pl K in cofinite, ∀ u : Λ.group, Loc W v 1 u → Λ.cls u = Ideles.primeClass v := by
  let Y := classFlow K
  have po (u : Λ.group) : Y.pos (toClassFlow (Λ.cls u)) = W.M.Z.pos u := LFunctionPoles₂.expImaginary_inj fun y => by
    have := ModelCorollaries.Statement.chebotarev (Λ := Λ) (LFunctionPoles₂.isChar_expImaginary (p := fun u => Y.pos (toClassFlow (Λ.cls u))) (Y.continuous_pos.comp (by fun_prop))
      (fun _ _ => by rw [map_mul, map_mul, Y.pos_mul]) y) (LFunctionPoles₂.isChar_pos y) (.of_forall fun v u f => by rw [f.1, pos_toClassFlow, f.pos]) u
    simpa only [LFunctionPoles₂.expImaginary, mul_comm] using this
  obtain ⟨V, n, ns⟩ : Y.Lie := Ideles.lie_quotient one_ne_zero le_rfl
  obtain ⟨d, σ, k⟩ := exists_small ⟨Y.ker⟩ (V := Subtype.val ⁻¹' V) (continuous_subtype_val.continuousAt n)
  have inj : componentMapKernel σ = ⊥ := ((componentMapKernel σ).map_eq_bot_iff_of_injective Y.ker.subtype_injective).1 (ns _ (by rintro _ ⟨x, a, rfl⟩; exact k a))
  have := abelian (l := cofinite) (R := fun (v : Pl K) a => ∃ u u' : Λ.group, Λ.IsFrob v u' ∧ Loc W v 1 u ∧ a = Λ.cls u * (Λ.cls u')⁻¹) (fun η e => by
    filter_upwards [one W (e.comp (Λ.cls.comp (c.symm : W.M.H K →ₜ* Λ.group)).toMonoidHom (ContinuousMonoidHom.continuous_toFun _))] with v k _ ⟨u, u', f, l, e'⟩
    subst e'
    have x : η (Λ.cls (c.symm (c u))) = η (Λ.cls (c.symm (c u'))) := k (c u) (c u') ((hc _ _).1 f) (by rwa [cv])
    have m := (Automorphic.isChar_one_iff.1 e).2.2
    rw [c.symm_apply_apply, c.symm_apply_apply] at x
    rw [m, x, ← m, mul_inv_cancel, e.map_one, Nat.cast_one]) ((σ.comp (ph Y)).comp toClassFlow)
  filter_upwards [this, Λ.eventually_exists] with v k ⟨u', f⟩ u l
  rw [← f.1]
  refine injective_toClassFlow (flow_ext (.id Y) (congrArg Subtype.val ?_) ((po u).trans (((l.pos W jp).trans f.pos.symm).trans (po u').symm)))
  have : ph Y (toClassFlow (Λ.cls u * (Λ.cls u')⁻¹)) ∈ componentMapKernel σ := k _ ⟨u, u', f, l, rfl⟩
  rwa [inj, Subgroup.mem_bot, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at this

theorem core (fr : ∀ (G : Type) [_root_.Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : W.M.Z →ₜ* G), Galois.NoSmallSubgroups G →
      ∀ᶠ p : Nat.Primes in cofinite, (∀ g, QuaternionForms.WeilGroup.deg g.1 = 0 → f (W.M.j p g) = 1) ∧ ∀ g, QuaternionForms.WeilGroup.deg g.1 = 1 → IsConj (f (frob N p)) (f (W.M.j p g))) {d : ℕ} (ρ : UnitaryRep Λ.group d) :
    ∀ᶠ v in cofinite, ∀ u : Λ.group, (Loc W v 0 u → ρ u = 1) ∧ (Loc W v 1 u → ∃ u', Λ.IsFrob v u' ∧ ρ u' = ρ u) := by
  obtain ⟨Y, π, ⟨V, n, ns⟩, t, t'⟩ := exists_through Λ.isOpen ρ Λ.cls GaussianFoundations.Motives.Local.noSmall_unitary lie_ideleClasses
  let r : W.M.Z.ker →* Y := π.toMonoidHom.comp W.M.Z.ker.subtype
  have cr : Continuous r := π.continuous.comp continuous_subtype_val
  have : CompactSpace r.range := isCompact_iff_compactSpace.1 (isCompact_range cr)
  let f : W.M.Z →ₜ* r.range := ⟨r.rangeRestrict.comp (ph _).toMonoidHom, (cr.comp (ph _).continuous).subtype_mk _⟩
  have ex {a b} (h : f a = f b) (p : W.M.Z.pos a = W.M.Z.pos b) : π.toMonoidHom a = π.toMonoidHom b := flow_ext _ (congrArg Subtype.val h) p
  have := fr _ f ⟨_, continuous_subtype_val.continuousAt n, fun H l => (H.map_eq_bot_iff_of_injective r.range.subtype_injective).1 (ns _ (by rintro _ ⟨x, a, rfl⟩; exact l a))⟩
  have := Maass.Legs.eventually_primesAbove (F := K) (Q := fun v => ∀ p, v ∈ Maass.Legs.primesAbove K p → _) |>.1
    (this.mono fun p h v m p' m' => (eq_of_primesAbove m m' ▸ h : (∀ g, QuaternionForms.WeilGroup.deg g.1 = 0 → f (W.M.j p' g) = 1) ∧ ∀ g, QuaternionForms.WeilGroup.deg g.1 = 1 → IsConj (f (frob N p')) (f (W.M.j p' g))))
  filter_upwards [this, cls W Λ c cv hc jp] with v h k u
  refine ⟨fun ⟨p, y, g, τ, _, pl, dg, e⟩ => ?_, fun l => ?_⟩
  · have dg : QuaternionForms.WeilGroup.deg g.1 = 0 := by simpa using dg
    obtain ⟨_, x⟩ := t 1 u (by
      have := ex (((h p (above pl)).1 g dg).trans (map_one f).symm) (by rw [jp, dg]; simp)
      rw [e]
      show π.toMonoidHom 1 = π.toMonoidHom _
      simp only [map_mul, this, map_one, map_inv, mul_one, inv_mul_cancel])
    exact x.trans (map_one ρ)
  · have po := l.pos W jp
    have k := k u l
    obtain ⟨p, y, g, τ, -, pl, dg, e⟩ := l
    obtain ⟨a, b⟩ := h p (above pl)
    obtain ⟨w, d1⟩ : ∃ w : QuaternionForms.WeilGroup p, QuaternionForms.WeilGroup.deg w = 1 := QuaternionForms.Local.deg_surjective 1
    obtain ⟨⟨_, s, rfl⟩, b⟩ := isConj_iff.1 (b (w, 1) d1)
    have fs : f s = ⟨r s, s, rfl⟩ := Subtype.ext (congrArg r (proj_apply_of_mem_ker _ s))
    have a := a ((((w, 1) : LG p) ^ primeDegree v)⁻¹ * g) (by
      have d1 : w.val.2.toAdd = 1 := d1
      have dg : g.1.val.2.toAdd = primeDegree v * (1 : ℕ) := dg
      show ((w ^ primeDegree v)⁻¹ * g.1).val.2.toAdd = 0
      simp [d1, dg])
    have F := (isFrobenius_frob N p).conj (y⁻¹ * s)
    have x : π.toMonoidHom u = π.toMonoidHom ((y⁻¹ * s * frob N p * (y⁻¹ * s)⁻¹) ^ primeDegree v) := ex (by
      rw [map_mul, map_inv, map_pow, map_mul, map_inv, map_pow, inv_mul_eq_one, ← b, ← fs] at a
      rw [e, map_mul, map_mul, ← a, conj_pow, conj_pow]
      simp [mul_assoc]) (by rw [po, pos_pow, F.pos, pnorm_eq_pow (above pl)]; simp)
    obtain ⟨m, x1⟩ := t u _ x
    obtain ⟨_, x2⟩ := t' u _ x
    exact ⟨⟨_, m⟩, ⟨x2.trans k, p, _, above pl, F, rfl⟩, x1⟩
end

structure Bridge {L : Lin} [GaussianFoundations.World L] {Θ : Theta L} {N : Cover Θ W.M.Z} (Λ : Labels N K) (ε : K →+* Qbar) where
  J : Λ.group ≃ₜ* W.L.sub ε
  x : W.M.Z
  val (w) : (J w).1 = x * w * x⁻¹
  frob (d) (ρ : UnitaryRep (W.L.sub ε) d) : ∀ᶠ v in cofinite, UnramifiedAt ρ v ∧ ∀ u : W.L.sub ε, Shape.Frob W.L ε v u → ∃ u', Λ.IsFrob v u' ∧ ρ (J u') = ρ u
  named (δ : UnitaryRep Λ.group 1) (κ l) : FiniteCoverTheory.Statement.HasEigenvalues Λ δ (SatakeSystemBackground.ch κ) → ExactTransfers.HasIsobaricInfinitesimalCharacter₂ (SatakeSystemBackground.ch κ) l → ∀ (y : W.M.Z) ζ (w : Λ.group),
    w.val = (y * x)⁻¹ * W.P.ι (Twisted.eW ζ) * (y * x) → (δ w).val.trace = LanglandsGroupStatements.tx (l (W.L.complex.comp (Shape.mv W.L y ε))) ζ

theorem bridge : ∃ (L : Lin) (_ : GaussianFoundations.World L) (_ : Large L) (Θ : Theta L) (N : Cover Θ W.M.Z), Equipped L ∧ IsAbsolute N ∧ FiniteCoverTheory.IsInfinite N W.P.ι ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ Λ : Labels N K, (∀ a : SatakeSystemBackground.Sys K, Good K → (Represents Θ a ↔ LanglandsGroupStatements.IsWeaklyAutomorphic a)) ∧ ∀ ε, Nonempty (Bridge W Λ ε) := by
  obtain ⟨L, _, _, _, _, S, hE, -, i, lab, jp, -, fr⟩ := W.built
  refine ⟨L, _, ‹_›, _, _, hE, S.absolute, i, fun K _ _ => ?_⟩
  obtain ⟨Λ, c, cv, hc⟩ := lab K
  have tr {d a} (ρ : UnitaryRep Λ.group d) (k : ModelCorollaries.Statement.Corresponds Λ ρ a) (o : GoodFieldModel.IsGoodFieldOrRankOne a) : ∃ φ : C(W.M.H K, ℂ), (∀ w, φ (c w) = (ρ w).val.trace) ∧ W.M.Tr φ a := by
    have ch : IsChar d fun u => (ρ (c.symm u)).val.trace := Automorphic.isChar_iff.2 ⟨(ρ.comp (c.symm : W.M.H K →ₜ* Λ.group)).toMonoidHom, ContinuousMonoidHom.continuous_toFun _, fun _ => rfl⟩
    refine ⟨⟨_, ch.continuous⟩, fun w => congrArg (fun u => (ρ u).val.trace) (c.symm_apply_apply w), ⟨d, ch⟩, (LFunctionPoles₂.corresponds_iff.1 k).mono fun v k u f j => ?_, o⟩
    rw [← k (c.symm u) ((hc _ _).2 (by simpa using f)) j, ← map_pow]; rfl
  refine ⟨Λ, fun a g => ⟨fun h => ?_, fun h => ?_⟩, fun ε => ?_⟩
  · obtain ⟨d, ρ, k⟩ := LFunctionPoles₂.s_rep (Λ := Λ) S.absolute a h
    exact ((W.M.aut K a).2 ((tr ρ k (.inl g)).imp fun _ => And.right)).1
  · obtain ⟨φ, ⟨d, ch⟩, k, -⟩ := (W.M.aut K a).1 ⟨h, .inl g⟩
    obtain ⟨ρ, -, k⟩ := LFunctionPoles₂.exists_of_char (Λ := Λ) (ch.comp (c : Λ.group →ₜ* W.M.H K).toMonoidHom (ContinuousMonoidHom.continuous_toFun _)) (γ := a)
      (k.mono fun v k w f j => by rw [← k _ ((hc _ _).1 f) j, ← map_pow]; rfl)
    exact k.represents
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  let J : Λ.group ≃ₜ* W.L.sub ε := c.trans (GoodField₂.Group.iso h).symm
  have e (w) : (J w).val = x * w.val * x⁻¹ := by rw [← cv]; rfl
  have loc {v n p} [Fact p.Prime] {y g} {z : Λ.group} (pl : W.L.IsPlace (Shape.mv W.L y ε) p v) (d : HasDegree v g n) (k : W.L.fin p g = y * J z * y⁻¹) : Loc W v n z := by
    have pl : PlaceOf (p := ⟨p, Fact.out⟩) ((W.L.padic p).comp (Shape.mv W.L y ε)) v := pl
    refine ⟨⟨p, Fact.out⟩, y * x, g, _, fun a => ?_, pl, (Places.hasDegree_iff pl g n).1 d, ?_⟩
    · rw [map_mul, AlgEquiv.mul_apply, h a]; rfl
    · rw [show W.M.j ⟨p, Fact.out⟩ g = _ from k, e]; group
  refine ⟨⟨J, x, e, fun d ρ => (core W Λ c cv hc jp fr (ρ.comp J)).mono fun v k => ⟨fun p _ y g z pl d e => ?_, fun u ⟨_, p, _, y, w, pl, d, e⟩ => ?_⟩, fun δ κ l k hl y ζ w e => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := J.surjective z
    exact (k z).1 (loc pl d e)
  · obtain ⟨u, rfl⟩ := J.surjective u
    exact (k u).2 (loc pl d e)
  · obtain ⟨φ, eφ, t⟩ := tr δ (Λ.eventually_exists.and k) (.ch κ)
    have := W.P.named K φ _ l t hl (y * x) ζ
    rw [← e, ← cv, show W.P.b K ↑(y * x) = W.L.complex.comp (Shape.mv W.L y ε) from RingHom.ext fun a => (W.names K _ a).trans (by rw [map_mul, AlgEquiv.mul_apply, h a]; rfl)] at this
    exact (eφ w).symm.trans ((dite_eq_left (c w).2).symm.trans this)

end GeneralLinearForms.MainStatements₂.Params
