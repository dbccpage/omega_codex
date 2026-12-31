import Gln.GaussianModel.FiniteCovers.MainTheoremPart01
import Gln.GaussianModel.LanglandsGroup.Main

open Filter GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms QuaternionForms.Translations LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Link.VH
variable {L : Lin} [World L] [Integers.Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [CField K] {α : Translations K Flow.line}

section
variable {X : α.Extension Z} {ψ : OpsIn X.L L} (h : ψ.PresentsCover N X.β) {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M]
  (f : Z →ₜ* M) (s : NoSmallSubgroups M)
include h s

theorem places : ∀ᶠ p : Nat.Primes in cofinite, ∃ z, IsFrobenius N p z ∧ (∃ o : X.β.Place, o.IsOver (some p)) ∧
    ∀ o : X.β.Place, o.IsOver (some p) → (∀ σ ∈ o.D, Z.pos σ = 0 → f σ = 1) ∧ ∃ θ ∈ o.D, Z.pos θ = Real.log p ∧ IsConj (f z) (f θ) := by
  obtain ⟨L', _, R, κ, A, k⟩ := h.arithmetic
  filter_upwards [exists_of_likely (Motives.GaloisCurveConstruction.likely_hasLength R), eventually_unramified N f s] with p ⟨v, l⟩ u
  obtain ⟨z, hz, e⟩ := l.mem
  refine ⟨z, isFrobenius_of_stab R l hz e, A.exists_place _, fun o => A.stabiliser f fun j hj => (k p v l j hj).mono ?_⟩
  rintro _ ⟨g, w, hw, x, rfl⟩
  have : f ((z ^ j)⁻¹ * w) = 1 := u _ (Group.hasLength_point R l) _ (Motives.GaloisCurveConstruction.stab_val R (mul_mem (inv_mem (pow_mem hz j)) hw)) (by simp [Z.pos_mul, x, e])
  rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at this
  exact isConj_iff.2 ⟨f g, by simp [this]⟩

theorem frobenius_iff {P : ℕ → M → Prop} (c : ∀ p g x, P p x → P p (g * x * g⁻¹)) :
    X.Frobenius f P ↔ ∀ᶠ p : Nat.Primes in cofinite, ∀ z, IsFrobenius N p z → P p (f z) := by
  have t {Q : Nat.Primes → Prop} : (∀ᶠ p : ℕ in atTop, ∀ h : p.Prime, Q ⟨p, h⟩) ↔ ∀ᶠ p in cofinite, Q p := by
    rw [← Nat.cofinite_eq_atTop]
    refine ⟨fun h => (Subtype.val_injective.tendsto_cofinite.eventually h).mono fun p h => h p.2, fun h => ((eventually_cofinite.1 h).image Subtype.val).subset fun p hp => ?_⟩
    obtain ⟨h, k⟩ := not_forall.1 hp
    exact ⟨⟨p, h⟩, k, rfl⟩
  have c' {p x y} (i : IsConj x y) (h : P p x) : P p y := let ⟨g, e⟩ := isConj_iff.1 i; e ▸ c p g x h
  refine (t (Q := fun p => ∃ o : X.β.Place, o.IsOver (some p) ∧ (∀ σ ∈ o.D, Z.pos σ = 0 → f σ = 1) ∧ ∃ θ ∈ o.D, Z.pos θ = Real.log p ∧ P p (f θ))).trans (eventually_congr ?_)
  filter_upwards [places h f s, eventually_conj N f s] with p ⟨z, hz, ⟨o, ho⟩, k⟩ x
  refine ⟨fun ⟨o, ho, u, θ, h1, h2, h3⟩ z' hz' => ?_, fun y => let ⟨u, θ, h1, h2, h3⟩ := k o ho; ⟨o, ho, u, θ, h1, h2, c' h3 (y z hz)⟩⟩
  obtain ⟨-, θ', k1, k2, k3⟩ := k o ho
  obtain ⟨g, e⟩ := x z z' hz hz'
  have := u _ (mul_mem (inv_mem h1) k1) (by simp [Z.pos_mul, h2, k2])
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  rw [e, map_mul, map_mul, map_inv]
  exact c _ _ _ (c' k3.symm (this ▸ h3))

end

theorem hypothesis (hE : Equipped L) (hA : IsAbsolute N) {φ : OpsIn K L} (h : φ.PresentsCover Θ.cover α) : α.Hypothesis := by
  obtain ⟨L', _, _, _, S, -, m, -⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨K', _, α', φ', h'⟩ := exists_presentsCover S.Θ.cover
  have H := h'.hypothesis S.ground.mainTheorems
  have tr {Y} (E' : α'.Extension Y) : ∃ E : α.Extension Y, ∀ {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M]
      (f : Y →ₜ* M) (_ : NoSmallSubgroups M) {P : ℕ → M → Prop} (_ : ∀ p g x, P p x → P p (g * x * g⁻¹)), E'.Frobenius f P → E.Frobenius f P := by
    obtain ⟨M', ψ', k', -⟩ := h'.exists_lift E'.i (fun _ => E'.out.mem_consts) E'.out.apply_map fun a x => E'.out.fixed x
    obtain ⟨q, r'⟩ := IsAbsolute.exists_restricts (N := S.E.toCover) S.absolute M'
    obtain ⟨M₀, r⟩ := Motives.GaloisCurveConstruction.exists_quotient N ⟨q, r'.surjective, r'.pos_eq⟩
    have r : Maass.Legs.Restricts N M₀ q := ⟨fun _ _ _ x => (r.mem.1 x).1, r'.surjective, r'.pos_eq, fun u _ x => r.act x u⟩
    obtain ⟨E, ψ, k⟩ := h.exists_extension M₀
    refine ⟨E, fun f s P c x => (frobenius_iff k f s c).2 ?_⟩
    filter_upwards [(frobenius_iff k' f s c).1 x, m.frobenius (f.comp q) s, eventually_conj M₀ f s] with p a b d y hy
    obtain ⟨g, e⟩ := b _ _ (isFrobenius_frob N p) (isFrobenius_frob _ p)
    obtain ⟨g', e'⟩ := d _ _ ((isFrobenius_frob N p).restrict r) hy
    have := c p (f (q g))⁻¹ _ (a _ ((isFrobenius_frob _ p).restrict r'))
    rw [show f (q (frob _ p)) = _ from e] at this
    rw [e', map_mul, map_mul, map_inv]
    exact c _ _ _ (by simpa [mul_assoc] using this)
  refine ⟨?_, fun W w => ?_⟩
  · obtain ⟨E', x⟩ := H.numbers
    obtain ⟨E, y⟩ := tr E'
    refine ⟨E, fun U _ o => ?_⟩
    have : DiscreteTopology (Motives.GalQ ⧸ U) := QuotientGroup.discreteTopology o
    refine y (ContinuousMonoidHom.comp ⟨QuotientGroup.mk' U, QuotientGroup.continuous_mk⟩ (Flow.snd _)) ⟨{1}, (isOpen_discrete _).mem_nhds rfl, fun S s => eq_bot_iff.2 s⟩ ?_ (x U o)
    rintro p ⟨g⟩ _ ⟨σ, a, rfl⟩
    exact ⟨_, a.conj g, rfl⟩
  · obtain ⟨Y, E', n, π, a, b, x⟩ := H.curves W w
    obtain ⟨E, y⟩ := tr E'
    refine ⟨Y, E, n, π, a, b, y π ?_ (fun p g x h => ?_) x⟩
    · open scoped Matrix.Norms.Operator in
      exact Galois.noSmallSubgroups_of_injective (Matrix.unitaryGroup (Fin n) ℂ).subtype continuous_subtype_val Subtype.val_injective
    · rwa [Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

theorem exists_infinity (hE : Equipped L) (hA : IsAbsolute N) : ∃ (K : Type) (_ : CField K) (β : Translations K Z) (ψ : OpsIn K L) (ι : WeilReal →ₜ* Z),
    ψ.PresentsCover N β ∧ FiniteCoverTheory.IsInfinite N ι ∧ Function.Injective ι ∧ ∀ o : β.Place, o.IsOver none → ∃ g, ∀ u, u ∈ o.D ↔ ∃ w, g * ι w * g⁻¹ = u := by
  obtain ⟨K, _, α, φ, h⟩ := exists_presentsCover Θ.cover
  have := h.integral
  have H := hypothesis hE hA h
  obtain ⟨X, ψ, k⟩ := h.exists_extension N
  obtain ⟨I⟩ := FiniteCoverTheory.Infinity.nonempty_atInfinity H X
  obtain ⟨κ, A⟩ := Integral.out X
  refine ⟨_, _, _, ψ, I.ι, k, FiniteCoverTheory.Infinity.isInfinite_of_isLocalMap k H I.isLocalMap, ?_, fun o ho => ?_⟩
  · have c := Θ.constants_le.trans N.le
    have : Products N.field.lin := (hasProducts_iff.2 ⟨hasPackings c, (Global.exchanges_constants L).mono c (Set.subset_univ _)⟩).lin
    have : AlgClosed (Op N.field.lin) := algClosed_op.2 (.of_image N.field.incl (by
      rw [Global.World.image_incl]; exact IsClosure.of_le hA (rich Θ.constants_le) N.le le_rfl) (rich c).isRich_lin.1)
    obtain ⟨i, hi⟩ := k.toPresents.exists_iso
    have : AlgClosed X.L := .of_surjective (φ := i) fun a => by
      obtain ⟨Y, hY⟩ := N.field.exists_incl (k.mem_range.1 ⟨a, rfl⟩)
      obtain ⟨y, rfl⟩ := (Op.exists_graph (Γ := Y)).2 ⟨N.field.incl.eq_iff.1 (by rw [Hom.map_map, hY, Op.graph_fst, Lax.map_top]),
        N.field.incl.eq_iff.1 (by rw [Hom.map_comap, hY, Op.graph_inr, Lax.map_bot])⟩
      exact ⟨y, ψ.toOpHom.injective ((DFunLike.congr_fun hi y).trans (Op.graph_inj.1 ((graph_ofFEmb ..).trans hY)))⟩
    let e (σ : Flow.line × Z.ker) : Z := Z.real (Flow.line.pos σ.1) * σ.2
    let β : Translations X.L (Flow.line × Z.ker) := ⟨fun σ => X.β (e σ), fun a => by simp [e, X.β.one_apply], fun σ τ a => by
      rw [← X.β.mul_apply]; congr 2; simp only [e, Prod.fst_mul, Prod.snd_mul, Flow.pos_mul, Z.real_add, Subgroup.coe_mul, mul_assoc]; rw [← mul_assoc (Z.real _) σ.2, Z.real_comm _ σ.2, mul_assoc], fun _ _ => X.β.const _,
      fun a => (X.β.continuous a).comp ((Z.continuous_real.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)), fun σ x => by
        have := X.β.faithful _ x
        have p : Flow.line.pos σ.1 = 0 := by simpa [e, Z.pos_mul, Z.pos_real, show Z.pos σ.2 = 0 from σ.2.2] using congrArg Z.pos this
        exact Prod.ext p (Subtype.ext (by simpa [e, p] using this))⟩
    let r : I.T.M.G →* Z := I.l.o.D.subtype.comp I.l.r
    let f : Embedding β X.i I.T := ⟨I.l.e, I.l.base, (Z.posHom.comp r).prod ((Z.phase.codRestrict _ Z.pos_phase).comp r), fun σ => (I.pos_r σ).trans (I.T.M.π.pos_map' σ).symm,
      fun σ a => (I.l.equivariant σ a).trans (congrArg (fun z => I.l.e (X.β z a)) (Z.real_mul_phase _).symm)⟩
    exact fun a b x => I.w.symm.injective (H.injective f I.isOver H.infinity (congrArg (fun z => (Z.posHom z, Z.phase.codRestrict Z.ker Z.pos_phase z)) x))
  · obtain ⟨g, rfl⟩ := A.conjugate (I.l.above.isOver.2 I.isOver) ho
    refine ⟨g, fun u => I.l.o.mem_D_smul.trans ⟨fun x => ?_, ?_⟩⟩
    · obtain ⟨σ, e⟩ := I.l.surjective ⟨_, x⟩
      exact ⟨I.w σ, by rw [I.ι_w, e]; simp [mul_assoc]⟩
    · rintro ⟨w, rfl⟩
      rw [show g⁻¹ * (g * I.ι w * g⁻¹) * g = I.ι w by group]
      exact (I.l.r (I.w.symm w)).2

end GeneralLinearForms.Link.VH
