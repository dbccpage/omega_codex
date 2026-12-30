import Gln.AnabelianGeometry.TeichmullerForms.Complements.MultiplicityStatement
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Multiplicity
open Rigidity Rigidity.SpectralDecompositionProof Functional MarkedCurve Submodule

variable {p g k : ℕ} {P : ProfiniteGrp.{0}} {X : MarkedCurve g P} {α : P ≃ₜ* P} {σ : Qbar ≃+* Qbar}

theorem nonempty_ringEquiv {C C' : Curve g} (h : (Quot.mk _ C : CurveClass g) = Quot.mk _ C') :
    Nonempty (C.F ≃+* C'.F) :=
  (Equivalence.eqvGen_iff (r := fun C C' : Curve g => Nonempty (C.F ≃+* C'.F))
    ⟨fun _ => ⟨.refl _⟩, .map .symm, .map2 .trans⟩).1 (Quot.eqvGen_exact h)

theorem mem_fieldOfModuli {C : Curve g} {c : Qbar} : c ∈ C.fieldOfModuli ↔
    ∀ e : C.F ≃+* C.F, e (algebraMap Qbar _ c) = algebraMap Qbar _ c := by
  simp only [Curve.fieldOfModuli, Subfield.mem_iInf]
  refine ⟨fun h e => ?_, fun h σ e he => (algebraMap Qbar C.F).injective ((he c).symm.trans (h e))⟩
  obtain ⟨σ, he, -⟩ := Curve.existsUnique_constants e
  exact (he c).trans (congrArg _ (h σ e he))

theorem exists_conjugate {C : Curve g} (c : C.fieldOfModuli) (C' : Curve g) :
    ∃ d, ∀ e : C.F ≃+* C'.F, e (algebraMap Qbar _ c.1) = algebraMap Qbar _ d := by
  obtain _ | ⟨⟨e₀⟩⟩ := isEmpty_or_nonempty (C.F ≃+* C'.F)
  · exact ⟨0, isEmptyElim⟩
  obtain ⟨σ, he, -⟩ := Curve.existsUnique_constants e₀
  exact ⟨σ c, fun e => (e₀.symm_apply_eq.1 (mem_fieldOfModuli.1 c.2 (e.trans e₀.symm))).trans (he c)⟩

theorem translatesTo_add {Λ Λ' M M' : Functional g P k} (h : Λ.TranslatesTo α σ Λ')
    (h' : M.TranslatesTo α σ M') : (Λ + M).TranslatesTo α σ (Λ' + M') :=
  fun f f' hf => by simp [h f f' hf, h' f f' hf]

theorem translatesTo_of_span {s : Set (Functional g P k)} (S : Module.End Qbar (Functional g P k))
    (W : Submodule Qbar (Functional g P k))
    (h : ∀ Λ ∈ s, ∃ Λ' ∈ W, Λ.TranslatesTo α σ Λ' ∧ (S Λ).TranslatesTo α σ (S Λ'))
    {Λ Λ' : Functional g P k} (hΛ : Λ ∈ span Qbar s) (hΛ' : Λ.TranslatesTo α σ Λ') :
    Λ' ∈ W ∧ (S Λ).TranslatesTo α σ (S Λ') := by
  suffices ∃ Λ' ∈ W, Λ.TranslatesTo α σ Λ' ∧ (S Λ).TranslatesTo α σ (S Λ') from
    let ⟨_, h₁, h₂, h₃⟩ := this
    h₂.unique hΛ' ▸ ⟨h₁, h₃⟩
  clear hΛ'
  induction hΛ using span_induction with
  | mem Λ hΛ => exact h Λ hΛ
  | zero => exact ⟨0, zero_mem _, .zero, (map_zero S).symm ▸ .zero⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨_, h₁, h₂, h₃⟩, _, h₁', h₂', h₃'⟩ := And.intro h h'
    exact ⟨_, add_mem h₁ h₁', translatesTo_add h₂ h₂', by simpa only [map_add] using translatesTo_add h₃ h₃'⟩
  | smul c _ _ h =>
    obtain ⟨_, h₁, h₂, h₃⟩ := h
    exact ⟨_, smul_mem _ _ h₁, h₂.smul c, by simpa only [map_smul] using h₃.smul c⟩

theorem isStable_summand (C : CurveClass g) : IsStable (summand P k C) := fun α σ _ _ h hΛ => by
  refine (translatesTo_of_span 0 _ ?_ hΛ h).1
  rintro _ ⟨X, q, rfl, rfl⟩
  obtain ⟨Y, e, he⟩ := X.exists_twist α σ
  exact ⟨_, subset_span ⟨Y, _, Quot.sound ⟨e.symm⟩, rfl⟩, evaluation_translatesTo he q, .zero⟩

variable (k) in
def generator (q : X.Frame) : summand P k (Quot.mk _ X.toCurve) := ⟨_, evaluation_mem_summand q⟩

theorem exists_isEquivariant (hg : 2 ≤ g) (hE : EvaluationsSpan g P k) (c : X.fieldOfModuli) :
    ∃ T : Module.End Qbar (summand P k (Quot.mk _ X.toCurve)), IsEquivariant T ∧
      ∀ q : X.Frame, T (generator k q) = c.1 • generator k q := by
  choose d hd using fun Y : MarkedCurve g P => exists_conjugate c Y.toCurve
  have hσ {Y Z : MarkedCurve g P} {e α σ} (h : Y.Induces Z e α σ) (e₀ : X.F ≃+* Y.F) : d Z = σ (d Y) :=
    (algebraMap Qbar Z.F).injective (by rw [← h.1, ← hd Y e₀, ← hd Z (e₀.trans e)]; rfl)
  obtain ⟨S, hS⟩ : ∃ S : Module.End Qbar (Functional g P k), ∀ x, S (delta k hg x) = d x.out • delta k hg x := by
    obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective _
      (LinearMap.ker_eq_bot.2 (linearIndependent_delta hg hE))
    refine ⟨Finsupp.linearCombination Qbar (fun x => d x.out • delta k hg x) ∘ₗ R, fun x => ?_⟩
    have : R (delta k hg x) = .single x 1 := by simpa using LinearMap.congr_fun hR (.single x 1)
    simp [this]
  have key {Y : MarkedCurve g P} (e : X.F ≃+* Y.F) (q) : S (evaluation k Y q) = d Y • evaluation k Y q := by
    obtain ⟨b, hb⟩ : ∃ b : Qbar, b • delta k hg ⟦Y⟧ = evaluation k Y q :=
      mem_span_singleton.1 ((isomorphic_out Y).evaluation_mem_span q _)
    rw [← hb, map_smul, hS, hσ (isomorphic_out Y).choose_spec e, smul_comm]
    rfl
  have hle : summand P k (Quot.mk _ X.toCurve) ≤ (summand P k (Quot.mk _ X.toCurve)).comap S := by
    refine span_le.2 ?_
    rintro _ ⟨Y, q, hY, rfl⟩
    exact mem_comap.2 (key (nonempty_ringEquiv hY.symm).some q ▸ smul_mem _ _ (subset_span ⟨Y, q, hY, rfl⟩))
  refine ⟨S.restrict hle, fun α σ Λ _ h => (translatesTo_of_span S ⊤ ?_ Λ.2 h).2, fun q => Subtype.ext ?_⟩
  · rintro _ ⟨Y, q, hY, rfl⟩
    obtain ⟨e₀⟩ := nonempty_ringEquiv hY.symm
    obtain ⟨Z, e, he⟩ := Y.exists_twist α σ
    refine ⟨_, trivial, evaluation_translatesTo he q, ?_⟩
    rw [key e₀, key (e₀.trans e), hσ he e₀]
    exact (evaluation_translatesTo he q).smul _
  · rw [(algebraMap Qbar X.F).injective (hd X (.refl _))]
    exact key (.refl _) q

theorem eq_bot_or_eq_bot {V W W' : Submodule Qbar (Functional g P k)}
    (h : ∀ T : Module.End Qbar V, IsEquivariant T → T = 0 ∨ Function.Injective T) (hW : IsStable W)
    (hW' : IsStable W') (hd : Disjoint W W') (hV : W ⊔ W' = V) : W = ⊥ ∨ W' = ⊥ := by
  subst hV
  obtain ⟨U, hU, hc⟩ := hd.symm.exists_isCompl
  let S := W.projection U hc.symm
  have h₁ {Λ} (h : Λ ∈ W) : S Λ = Λ := projection_apply_left hc.symm ⟨Λ, h⟩
  have h₀ {Λ} (h : Λ ∈ W') : S Λ = 0 := (projection_apply_eq_zero_iff hc.symm).2 (hU h)
  refine (h (S.restrict fun Λ _ => mem_sup_left (projection_apply_mem hc.symm Λ)) fun α σ Λ _ h =>
    (translatesTo_of_span (s := W ∪ W') S ⊤ (fun M hM => ?_) (by simp [span_union]) h).2).imp ?_ ?_
  · obtain ⟨M', h, -⟩ := M.existsUnique_translatesTo α σ
    refine ⟨M', trivial, h, hM.elim (fun hM => ?_) fun hM => ?_⟩
    · rwa [h₁ hM, h₁ (hW _ _ _ _ h hM)]
    · rw [h₀ hM, h₀ (hW' _ _ _ _ h hM)]
      exact .zero
  · exact fun h => (Submodule.eq_bot_iff _).2 fun Λ hΛ =>
      (h₁ hΛ).symm.trans congr(($h ⟨Λ, mem_sup_left hΛ⟩).1)
  · exact fun h => (Submodule.eq_bot_iff _).2 fun Λ hΛ => congrArg Subtype.val <|
      (injective_iff_map_eq_zero _).1 h ⟨Λ, mem_sup_right hΛ⟩ (Subtype.ext (h₀ hΛ))

theorem evaluationsSpan (D : Decomposition g P k) : EvaluationsSpan g P k := by
  refine ⟨fun Λ h => SetLike.le_def.1 (iSup_le fun _ => span_mono ?_)
    ((D.bounded_iff Λ).1 ((D.finiteHeight_iff Λ).1 h)), D.independent⟩
  exact fun _ ⟨X, q, _, h⟩ => ⟨X, q, h⟩

variable [RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hP

theorem numberField_fieldOfModuli (C : Curve g) : NumberField C.fieldOfModuli := by
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨X, rfl⟩ := C.exists_marking hP
  obtain ⟨t, ht⟩ := exists_induces_fixing hP X ⟨⊤, Subgroup.normal_of_characteristic ⊤⟩ ∅
  let L := IntermediateField.adjoin ℚ (t : Set Qbar)
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let i : X.fieldOfModuli →+* L := X.fieldOfModuli.subtype.codRestrict L fun c =>
    (InfiniteGalois.fixedField_fixingSubgroup L).le fun σ => by
      obtain ⟨e, _, he, -⟩ := ht σ.1.toRingEquiv fun c hc => σ.2 ⟨c, IntermediateField.subset_adjoin _ _ hc⟩
      exact (algebraMap Qbar X.F).injective ((he.1 c).symm.trans (mem_fieldOfModuli.1 c.2 e))
  exact { to_finiteDimensional := .of_injective i.toRatAlgHom.toLinearMap i.injective }

theorem eq_of_apply_generator {T T' : Module.End Qbar (summand P k (Quot.mk _ X.toCurve))}
    (hT : IsEquivariant T) (hT' : IsEquivariant T') (q : X.Frame)
    (h : T (generator k q) = T' (generator k q)) : T = T' := by
  refine LinearMap.ext_on span_span_coe_preimage
    fun (Λ : summand P k (Quot.mk _ X.toCurve)) ⟨Y, q', hY, (hΛ : Λ.1 = _)⟩ => ?_
  obtain ⟨e⟩ := nonempty_ringEquiv hY.symm
  obtain ⟨α, σ, he⟩ := exists_induces hP X Y e
  obtain ⟨q', rfl⟩ := q'.map_surjective e
  obtain ⟨b, -, hb⟩ := (Isomorphic.equivalence.refl X).exists_evaluation_eq (k := k) q' q
  have ht := evaluation_translatesTo (k := k) he q'
  rw [← hΛ, hb] at ht
  have := hT α σ (b • generator k q) Λ ht
  rw [map_smul, h, ← map_smul] at this
  exact Subtype.ext (this.unique (hT' α σ _ Λ ht))

variable [Fact p.Prime] (D : Decomposition g P k)
include hg D

theorem apply_mem_span {V W : Submodule Qbar (Functional g P k)} {T : V →ₗ[Qbar] W}
    (hT : IsEquivariant T) {q : X.Frame} {Λ : V} (hΛ : Λ.1 = evaluation k X q) (hb : (T Λ).1.IsBounded) :
    (T Λ).1 ∈ Qbar ∙ Λ.1 := by
  classical
  rw [hΛ]
  refine mem_span_evaluation hg hP (evaluationsSpan D) (MochizukiProPIsomorphism.holds p) hb q (.of_forall fun N => ?_)
  refine (exists_induces_fixing hP X N (insert q.x (Finset.univ.image q.u))).imp fun t ht σ hσ => ?_
  obtain ⟨e, α, he, hq, hα⟩ := ht σ hσ
  refine ⟨α, ⟨⟨e, he⟩, hT α σ Λ Λ ?_⟩, 1, by simpa using hα⟩
  have hq : q.map e = q := by ext <;> exact hq _ (by simp)
  simpa only [hq, ← hΛ] using evaluation_translatesTo (k := k) he q

theorem exists_apply_generator {T : Module.End Qbar (summand P k (Quot.mk _ X.toCurve))}
    (hT : IsEquivariant T) (q : X.Frame) : ∃ c : X.fieldOfModuli, T (generator k q) = c.1 • generator k q := by
  obtain ⟨c, hc⟩ := mem_span_singleton.1 <| apply_mem_span hg hP D hT (q := q) (Λ := generator k q) rfl
    ((D.bounded_iff _).2 (mem_iSup_of_mem _ (T _).2))
  replace hc : T (generator k q) = c • generator k q := Subtype.ext hc.symm
  refine ⟨⟨c, mem_fieldOfModuli.2 fun e => ?_⟩, hc⟩
  obtain ⟨α, σ, he⟩ := exists_induces hP X X e
  obtain ⟨b, -, hb⟩ := (Isomorphic.equivalence.refl X).exists_evaluation_eq (k := k) (q.map e) q
  replace hb : generator k (q.map e) = b • generator k q := Subtype.ext hb
  have ht := evaluation_translatesTo (k := k) he q
  have := hT α σ (generator k q) (generator k (q.map e)) ht
  rw [hb, map_smul, hc, smul_comm, ← hb] at this
  rw [he.1, smul_left_injective Qbar (evaluation_ne_zero (evaluationsSpan D) _) ((ht.smul c).unique this)]

theorem exists_ringHom (X : MarkedCurve g P) :
    ∃ ψ : X.fieldOfModuli →+* Module.End Qbar (summand P k (Quot.mk _ X.toCurve)),
      Set.range ψ = {T | IsEquivariant T} ∧ ∀ c (q : X.Frame), ψ c (generator k q) = c.1 • generator k q := by
  obtain ⟨q⟩ := X.nonempty_frame hg
  choose ψ hψ hq using exists_isEquivariant (X := X) hg (evaluationsSpan D)
  have key (c : X.fieldOfModuli) {T : Module.End Qbar (summand P k (Quot.mk _ X.toCurve))}
      (hT : IsEquivariant T) (h : T (generator k q) = c.1 • generator k q) : ψ c = T :=
    eq_of_apply_generator hP (hψ c) hT q ((hq c q).trans h.symm)
  exact ⟨{
    toFun := ψ
    map_one' := key _ (fun _ _ _ _ h => h) (one_smul Qbar _).symm
    map_mul' a b := key _ (fun _ _ _ _ h => hψ a _ _ _ _ (hψ b _ _ _ _ h))
      (by rw [Module.End.mul_apply, hq, map_smul, hq, smul_smul, mul_comm]; rfl)
    map_zero' := key _ (fun _ _ _ _ _ => .zero) (zero_smul Qbar _).symm
    map_add' a b := key _ (fun _ _ _ _ h => translatesTo_add (hψ a _ _ _ _ h) (hψ b _ _ _ _ h))
      (by rw [LinearMap.add_apply, hq, hq, ← add_smul]; rfl) },
    subset_antisymm (Set.range_subset_iff.2 hψ) fun T hT =>
      (exists_apply_generator hg hP D hT q).imp fun c => key c hT, hq⟩

theorem eachOnce : EachOnce g P k where
  marking C := (C.exists_marking hP).imp fun X h => ⟨h, X.nonempty_frame hg⟩
  numberField := numberField_fieldOfModuli hP
  translate := existsUnique_translatesTo
  stable := isStable_summand
  endomorphisms X := by
    obtain ⟨ψ, hψ, hq⟩ := exists_ringHom hg hP D X
    have := nontrivial_iff_ne_bot.2 (D.occurs (Quot.mk _ X.toCurve))
    refine ⟨ψ, ψ.injective, hψ, fun c q Λ h => ?_⟩
    obtain rfl : Λ = generator k q := Subtype.ext h
    exact hq c q
  isotypic C W T hW hT Λ := by
    refine (span_le (p := (summand P k C).comap (W.subtype ∘ₗ T))).2 ?_
      (span_span_coe_preimage.ge (mem_top (x := Λ)))
    exact fun Λ ⟨_, _, _, h⟩ => (span_singleton_le_iff_mem _ _).2 Λ.2
      (apply_mem_span hg hP D hT h (hW _ (T Λ).2))
  indecomposable := by
    rintro ⟨C⟩ W W'
    obtain ⟨X, rfl⟩ := C.exists_marking hP
    obtain ⟨ψ, hψ, -⟩ := exists_ringHom hg hP D X
    refine eq_bot_or_eq_bot fun T hT => ?_
    obtain ⟨c, rfl⟩ := hψ.superset hT
    exact (eq_or_ne c 0).imp (fun h => by rw [h, map_zero]) fun h =>
      ((Module.End.isUnit_iff _).1 (h.isUnit.map ψ)).1

omit hg hP D in
theorem multiplicityOne_of (h : SpectralDecomposition) : MultiplicityOne := fun g p hg hp P hP =>
  have := Fact.mk hp
  ((h g p hg hp).2.2 P hP).mono fun _ => eachOnce hg hP

end MainClauses.AnabelianReciprocity.Forms.Multiplicity
