import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
theorem exists_perm_hom_of_graph {Γ S : Type} [Group Γ] (R : Γ → S → S → Prop) (ex : ∀ γ s, ∃ t, R γ s t) (un : ∀ γ s t t', R γ s t → R γ s t' → t = t')
    (one : ∀ s, R 1 s s) (mul : ∀ γ γ' s t u, R γ s t → R γ' t u → R (γ' * γ) s u) :
    ∃ φ : Γ →* Equiv.Perm S, ∀ γ s t, φ γ s = t ↔ R γ s t := by
  choose a ha using ex
  let _ : MulAction Γ S :=
    { smul := a
      one_smul := fun s => un _ _ _ _ (ha 1 s) (one s)
      mul_smul := fun γ' γ s => un _ _ _ _ (ha _ s) (mul _ _ _ _ _ (ha γ s) (ha γ' _)) }
  exact ⟨MulAction.toPermHom Γ S, fun γ s t => ⟨fun e => e ▸ ha γ s, un _ _ _ _ (ha γ s)⟩⟩
variable {k : Type} [Field k]
def CarriesPlace {M N : CoordinatisedFunctionField k} (θ : M.F → N.F) (P : M.FunctionFieldPlace) (Q : N.FunctionFieldPlace) : Prop := ∀ f, θ f ∈ Q.1 ↔ f ∈ P.1
structure IsSemilinearCoordEquiv (σ : k ≃+* k) {M N : CoordinatisedFunctionField k} (θ : M.F ≃+* N.F) : Prop where
  cs : ∀ a, θ (M.κ a) = N.κ (σ a)
  x : θ M.x = N.x
theorem exists_carriesPlace_of_semilinear {σ : k ≃+* k} {M N : CoordinatisedFunctionField k} {θ : M.F ≃+* N.F} (h : IsSemilinearCoordEquiv σ θ) (P : M.FunctionFieldPlace) : ∃ Q, CarriesPlace θ P Q := by
  refine ⟨⟨P.1.comap (θ.symm : N.F →+* M.F), fun c => ?_, fun e => P.2.2 (top_le_iff.1 fun y _ => ?_)⟩, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := σ.surjective c
    show θ.symm (N.κ _) ∈ P.1
    rw [← h.cs, θ.symm_apply_apply]; exact P.2.1 a
  · have : θ y ∈ P.1.comap (θ.symm : N.F →+* M.F) := e ▸ trivial
    simpa using this
  · simp
theorem isSemilinearCoordEquiv_refl_of_algEquiv {M N : CoordinatisedFunctionField k} (θ : M.F ≃ₐ[RatFunc k] N.F) : IsSemilinearCoordEquiv (RingEquiv.refl k) θ.toRingEquiv :=
  ⟨fun a => (θ.restrictScalars k).commutes a, θ.commutes _⟩
theorem map_algebraMap_of_isSemilinearCoordEquiv_refl {M N : CoordinatisedFunctionField k} {θ : M.F ≃+* N.F} (h : IsSemilinearCoordEquiv (RingEquiv.refl k) θ) (u : RatFunc k) :
    θ (algebraMap _ _ u) = algebraMap _ _ u := by
  have : (θ : M.F →+* N.F).comp (algebraMap (RatFunc k) M.F) = algebraMap (RatFunc k) N.F := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k)) (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact h.cs a
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
      exact h.x
  exact congrArg (· u) this
theorem nonempty_action_of_component_isos (Y : NodalCurve k) (Γ : Type) [Group Γ] (R : Γ → ∀ v w : Y.V, ((Y.C v).F ≃ₐ[RatFunc k] (Y.C w).F) → Prop)
    (ex : ∀ γ v, ∃ w θ, R γ v w θ) (u1 : ∀ γ v w w' θ θ', R γ v w θ → R γ v w' θ' → w = w')
    (u2 : ∀ γ v w θ θ', R γ v w θ → R γ v w θ' → θ = θ') (one : ∀ v, R 1 v v AlgEquiv.refl)
    (mul : ∀ γ γ' v w u θ θ', R γ v w θ → R γ' w u θ' → R (γ' * γ) v u (θ.trans θ'))
    (pr : ∀ γ (z z' w w' : Y.Pt) θ θ', R γ z.1 z'.1 θ → CarriesPlace θ z.2 z'.2 → R γ w.1 w'.1 θ' → CarriesPlace θ' w.2 w'.2 →
      (z' = w' → z = w) → Y.NodalPointRelation z w → Y.NodalPointRelation z' w')
    (fr : ∀ γ (z : Y.Pt) θ, R γ z.1 z.1 θ → CarriesPlace θ z.2 z.2 → γ = 1 ∨ z ∈ Set.range Y.nd) : Nonempty (Y.Ac Γ) := by
  obtain ⟨V, hV⟩ := exists_perm_hom_of_graph (fun γ v w => ∃ θ, R γ v w θ) ex (fun γ v w w' ⟨_, a⟩ ⟨_, b⟩ => u1 _ _ _ _ _ _ a b) (fun v => ⟨_, one v⟩)
    fun _ _ _ _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, mul _ _ _ _ _ _ _ a b⟩
  obtain ⟨P, hP⟩ := exists_perm_hom_of_graph (fun γ (z w : Y.Pt) => ∃ θ, R γ z.1 w.1 θ ∧ CarriesPlace θ z.2 w.2)
    (fun γ z => by
      obtain ⟨w, θ, h⟩ := ex γ z.1
      obtain ⟨Q, hQ⟩ := exists_carriesPlace_of_semilinear (isSemilinearCoordEquiv_refl_of_algEquiv θ) z.2
      exact ⟨⟨w, Q⟩, θ, h, hQ⟩)
    (by
      rintro γ z ⟨w, Q⟩ ⟨w', Q'⟩ ⟨θ, a, a'⟩ ⟨θ', b, b'⟩
      obtain rfl : w = w' := u1 _ _ _ _ _ _ a b
      obtain rfl := u2 _ _ _ _ _ a b
      refine congrArg _ (Subtype.ext (ValuationSubring.ext _ _ fun y => ?_))
      obtain ⟨f, rfl⟩ := θ.surjective y
      exact (a' f).trans (b' f).symm)
    (fun z => ⟨_, one z.1, fun _ => Iff.rfl⟩)
    fun _ _ _ _ _ ⟨_, a, a'⟩ ⟨_, b, b'⟩ => ⟨_, mul _ _ _ _ _ _ _ a b, fun f => (b' _).trans (a' f)⟩
  have hp : ∀ γ η, Y.NodalPointRelation (P γ (Y.nd η)) (P γ (Y.nd (Y.ι η))) := fun γ η => by
    obtain ⟨θ, a, a'⟩ := (hP γ (Y.nd η) _).1 rfl
    obtain ⟨θ', b, b'⟩ := (hP γ (Y.nd (Y.ι η)) _).1 rfl
    exact pr γ _ _ _ _ θ θ' a a' b b' (fun e => (P γ).injective e) ⟨η, rfl, rfl⟩
  obtain ⟨H, hH⟩ := exists_perm_hom_of_graph (fun γ η ζ => Y.nd ζ = P γ (Y.nd η)) (fun γ η => (hp γ η).imp fun _ h => h.1)
    (fun _ _ _ _ a b => Y.inj (a.trans b.symm)) (fun _ => by simp) fun _ _ _ _ _ a b => by rw [b, a, map_mul]; rfl
  have su : ∀ γ w, ∃ v θ, R γ v w θ := fun γ w => ((V γ).surjective w).imp fun v h => (hV _ _ _).1 h
  obtain ⟨F, hF⟩ := exists_perm_hom_of_graph (fun γ (f g : Y.Fn) => ∀ v w θ, R γ v w θ → g w = θ (f v))
    (fun γ f => by
      choose v θ h using su γ
      refine ⟨fun w => θ w (f (v w)), fun v' w θ' h' => ?_⟩
      obtain rfl : v' = v w := (V γ).injective (((hV _ _ _).2 ⟨_, h'⟩).trans ((hV _ _ _).2 ⟨_, h w⟩).symm)
      rw [u2 _ _ _ _ _ h' (h w)])
    (fun γ f g g' a b => funext fun w => by
      obtain ⟨v, θ, h⟩ := su γ w
      rw [a _ _ _ h, b _ _ _ h])
    (fun f v w θ h => by
      obtain rfl := u1 _ _ _ _ _ _ (one v) h
      rw [u2 _ _ _ _ _ h (one v)]; rfl)
    fun γ γ' f g g' a b v u θ h => by
      obtain ⟨w, θ1, h1⟩ := ex γ v
      obtain ⟨u', θ2, h2⟩ := ex γ' w
      have h3 := mul _ _ _ _ _ _ _ h1 h2
      obtain rfl := u1 _ _ _ _ _ _ h h3
      rw [u2 _ _ _ _ _ h h3, b _ _ _ h2, a _ _ _ h1]; rfl
  have hf := fun γ f => (hF γ f _).1 rfl
  let F1 : Γ → (Y.Fn ≃ₐ[RatFunc k] Y.Fn) := fun γ =>
    { toEquiv := F γ
      map_mul' := fun f g => (hF _ _ _).2 fun v w θ h => by
        show F γ f w * F γ g w = θ (f v * g v)
        rw [hf γ f _ _ _ h, hf γ g _ _ _ h, map_mul]
      map_add' := fun f g => (hF _ _ _).2 fun v w θ h => by
        show F γ f w + F γ g w = θ (f v + g v)
        rw [hf γ f _ _ _ h, hf γ g _ _ _ h, map_add]
      commutes' := fun u => (hF _ _ _).2 fun v w θ _ => (θ.commutes u).symm }
  have pv : ∀ γ z, (P γ z).1 = V γ z.1 := fun γ z => ((hV _ _ _).2 (((hP γ z _).1 rfl).imp fun _ h => h.1)).symm
  refine ⟨{ V := V, H := H, P := P, pv := pv, ph := fun γ η => (hH γ η _).1 rfl
            s := fun γ η => (congrArg Sigma.fst ((hH γ η _).1 rfl)).trans (pv _ _)
            F := MonoidHom.mk' F1 fun γ γ' => AlgEquiv.ext fun f => congrArg (· f) (map_mul F γ γ')
            ι := fun γ η => ?_, fv := fun γ f v => ?_, fp := fun γ f z => ?_, fr := fun γ z h => ?_ }⟩
  · obtain ⟨ζ, a, b⟩ := hp γ η
    exact (congrArg Y.ι ((hH γ η ζ).2 a)).trans ((hH _ _ _).2 b).symm
  · obtain ⟨θ, h⟩ := (hV γ v _).1 rfl
    exact (hf γ f _ _ _ h).congr_left.trans (map_eq_zero θ)
  · obtain ⟨θ, h, h'⟩ := (hP γ z _).1 rfl
    show F γ f _ ∈ _ ↔ _
    rw [hf γ f _ _ _ h]; exact h' _
  · obtain ⟨θ, a, b⟩ := (hP _ _ _).1 h
    exact fr γ z θ a b
end ProPGrothendieck.NodalCurveReduction
