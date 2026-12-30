import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem quo_desc {Γ α β : Type} [Group Γ] (ρ : Γ →* Equiv.Perm α) (G : Subgroup Γ) [hG : G.Normal] (q : α → β)
    (hq : q.Surjective) (he : ∀ a b, q a = q b ↔ ∃ g ∈ G, ρ g a = b) :
    ∃ ρ' : Γ ⧸ G →* Equiv.Perm β, ∀ (γ : Γ) a, ρ' (γ : Γ ⧸ G) (q a) = q (ρ γ a) := by
  have key : ∀ γ a b, q a = q b → q (ρ γ a) = q (ρ γ b) := by
    intro γ a b h
    obtain ⟨g, hg, rfl⟩ := (he a b).1 h
    refine (he _ _).2 ⟨γ * g * γ⁻¹, hG.conj_mem g hg γ, ?_⟩
    simp [Equiv.Perm.mul_apply]
  obtain ⟨f, hf⟩ : ∃ f : Γ → β → β, ∀ γ a, f γ (q a) = q (ρ γ a) :=
    ⟨fun γ b => q (ρ γ (Function.surjInv hq b)), fun γ a => key γ _ _ (Function.surjInv_eq hq (q a))⟩
  let e : Γ → Equiv.Perm β := fun γ =>
    { toFun := f γ, invFun := f γ⁻¹
      left_inv := fun b => by
        obtain ⟨a, rfl⟩ := hq b
        show f _ (f _ (q a)) = q a
        rw [hf, hf]; simp
      right_inv := fun b => by
        obtain ⟨a, rfl⟩ := hq b
        show f _ (f _ (q a)) = q a
        rw [hf, hf]; simp }
  have he' : ∀ γ a, e γ (q a) = q (ρ γ a) := hf
  let ρ0 : Γ →* Equiv.Perm β :=
    { toFun := e
      map_one' := Equiv.ext fun b => by
        obtain ⟨a, rfl⟩ := hq b
        rw [he']; simp
      map_mul' := fun γ δ => Equiv.ext fun b => by
        obtain ⟨a, rfl⟩ := hq b
        rw [Equiv.Perm.mul_apply, he', he', he', map_mul, Equiv.Perm.mul_apply] }
  have hk : G ≤ ρ0.ker := fun g hg => by
    rw [MonoidHom.mem_ker]
    refine Equiv.ext fun b => ?_
    obtain ⟨a, rfl⟩ := hq b
    show e g (q a) = q a
    rw [he']
    exact ((he a (ρ g a)).2 ⟨g, hg, rfl⟩).symm
  exact ⟨QuotientGroup.lift G ρ0 hk, fun γ a => by rw [QuotientGroup.lift_mk]; exact he' γ a⟩

theorem exists_descended_action_on_functions {k : Type} [Field k] {X : NodalCurve k} {Γ : Type} [Group Γ] (A : X.Ac Γ) (G : Subgroup Γ) [hG : G.Normal]
    {Z : NodalCurve k} {q : X.V → Z.V} (I : Z.Fn →ₐ[RatFunc k] X.Fn) (hq : q.Surjective)
    (iz : ∀ f v, I f v = 0 ↔ f (q v) = 0) (ir : ∀ f, f ∈ I.range ↔ ∀ γ ∈ G, A.F γ f = f) :
    ∃ F' : Γ ⧸ G →* (Z.Fn ≃ₐ[RatFunc k] Z.Fn), ∀ (γ : Γ) f, I (F' (γ : Γ ⧸ G) f) = A.F γ (I f) := by
  have hinj : Function.Injective I := by
    intro f g h
    funext w
    obtain ⟨v, rfl⟩ := hq w
    have h0 : I (f - g) v = 0 := by simp [h]
    have h1 := (iz _ v).1 h0
    simpa [sub_eq_zero] using h1
  have hm : ∀ γ f, ∃ g, I g = A.F γ (I f) := by
    intro γ f
    have hr : A.F γ (I f) ∈ I.range := by
      rw [ir]
      intro g hg
      have h1 : g * γ = γ * (γ⁻¹ * g * γ⁻¹⁻¹) := by group
      have h2 : γ⁻¹ * g * γ⁻¹⁻¹ ∈ G := hG.conj_mem g hg γ⁻¹
      rw [← AlgEquiv.mul_apply, ← map_mul, h1, map_mul, AlgEquiv.mul_apply, (ir (I f)).1 ⟨f, rfl⟩ _ h2]
    exact (AlgHom.mem_range I).1 hr
  obtain ⟨t, ht⟩ : ∃ t : Γ → Z.Fn → Z.Fn, ∀ γ f, I (t γ f) = A.F γ (I f) :=
    ⟨fun γ f => Classical.choose (hm γ f), fun γ f => Classical.choose_spec (hm γ f)⟩
  let e : Γ → (Z.Fn ≃ₐ[RatFunc k] Z.Fn) := fun γ =>
    { toFun := t γ, invFun := t γ⁻¹
      left_inv := fun f => hinj (by
        rw [ht, ht, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply])
      right_inv := fun f => hinj (by
        rw [ht, ht, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply])
      map_mul' := fun a b => hinj (by rw [ht, map_mul, map_mul, map_mul, ht, ht])
      map_add' := fun a b => hinj (by rw [ht, map_add, map_add, map_add, ht, ht])
      commutes' := fun c => hinj (by rw [ht, AlgHom.commutes, AlgEquiv.commutes]) }
  have he : ∀ γ f, I (e γ f) = A.F γ (I f) := ht
  let F0 : Γ →* (Z.Fn ≃ₐ[RatFunc k] Z.Fn) :=
    { toFun := e
      map_one' := AlgEquiv.ext fun f => hinj (by rw [he, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply])
      map_mul' := fun γ δ => AlgEquiv.ext fun f => hinj (by
        rw [AlgEquiv.mul_apply, he, he, he, map_mul, AlgEquiv.mul_apply]) }
  have hk : G ≤ F0.ker := fun g hg => by
    rw [MonoidHom.mem_ker]
    refine AlgEquiv.ext fun f => hinj ?_
    show I (e g f) = I f
    rw [he]
    exact (ir (I f)).1 ⟨f, rfl⟩ g hg
  exact ⟨QuotientGroup.lift G F0 hk, fun γ f => by rw [QuotientGroup.lift_mk]; exact he γ f⟩

theorem quo_two : NodalQuotientProperties := by
  intro k _ X Γ _ A G Z q r I Q hI hC _
  obtain ⟨V', hV⟩ := quo_desc (β := Z.G.V) A.V G q hC.sq.1 hC.sq.2
  obtain ⟨H', hH⟩ := quo_desc (β := Z.G.H) A.H G r hC.sr.1 hC.sr.2
  obtain ⟨P', hP⟩ := quo_desc A.P G Q hI.sq.1 hI.sq.2
  obtain ⟨F', hF⟩ := exists_descended_action_on_functions A G I hC.sq.1 hI.eqZeroIffQuotient hI.ir
  refine ⟨{ V := V', H := H', P := P', F := F', s := ?_, ι := ?_, pv := ?_, ph := ?_, fv := ?_, fp := ?_, fr := ?_ }⟩
  · intro γ η
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨θ, rfl⟩ := hC.sr.1 η
    rw [hH, (hC.s _).1, (hC.s _).1, hV]
    exact congrArg q (A.s γ θ)
  · intro γ η
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨θ, rfl⟩ := hC.sr.1 η
    rw [hH, (hC.s _).2, (hC.s _).2, hH]
    exact congrArg r (A.ι γ θ)
  · intro γ z
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨w, rfl⟩ := hI.sq.1 z
    rw [hP, hI.quotientFst, hI.quotientFst]
    exact (congrArg q (A.pv γ w)).trans (hV γ w.1).symm
  · intro γ η
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨θ, rfl⟩ := hC.sr.1 η
    rw [hH]
    exact (hI.qn _).trans ((congrArg Q (A.ph γ θ)).trans ((hP γ _).symm.trans (congrArg (P' γ) (hI.qn θ).symm)))
  · intro γ f v
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨w, rfl⟩ := hC.sq.1 v
    rw [hV]
    have h1 : I (F' γ f) (A.V γ w) = 0 ↔ I f w = 0 := by rw [hF]; exact A.fv γ (I f) w
    exact (hI.eqZeroIffQuotient _ _).symm.trans (h1.trans (hI.eqZeroIffQuotient f w))
  · intro γ f z
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨w, rfl⟩ := hI.sq.1 z
    rw [hP, hI.ip, hI.ip, hF]
    exact A.fp γ (I f) w
  · intro γ z h
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨w, rfl⟩ := hI.sq.1 z
    rw [hP] at h
    obtain ⟨g, hg, hgw⟩ := (hI.sq.2 _ _).1 h
    rw [← Equiv.Perm.mul_apply, ← map_mul] at hgw
    rcases A.fr _ _ hgw with h1 | ⟨η, rfl⟩
    · left
      rw [QuotientGroup.eq_one_iff, eq_inv_of_mul_eq_one_right h1]
      exact G.inv_mem hg
    · right
      exact ⟨r η, hI.qn η⟩

end ProPGrothendieck.NodalCurveReduction
