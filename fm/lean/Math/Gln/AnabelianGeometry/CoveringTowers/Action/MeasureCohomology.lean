import Gln.AnabelianGeometry.CoveringTowers.Action.GroupRingCohomology

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

section MassZero

variable (p : ℕ) [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (V : Subgroup E)

abbrev massZero : Submodule ℤ_[p] (Iwasawa p (Layer V)) :=
  LinearMap.ker (Iwasawa.augmentation p _).toLinearMap

def toMassZero : Iwasawa p (Layer V) →ₗ[ℤ_[p]] massZero p V :=
  (.id - Algebra.linearMap _ _ ∘ₗ (Iwasawa.augmentation p _).toLinearMap :
    Module.End ℤ_[p] (Iwasawa p (Layer V))).codRestrict (massZero p V) fun a => by simp

@[simp]
theorem coe_toMassZero (a : Iwasawa p (Layer V)) :
    (toMassZero p V a).1 = a - algebraMap ℤ_[p] _ (Iwasawa.augmentation p _ a) := rfl

theorem mem_ker_toMassZero (a : Iwasawa p (Layer V)) :
    a ∈ LinearMap.ker (toMassZero p V) ↔ a = algebraMap ℤ_[p] _ (Iwasawa.augmentation p _ a) :=
  Subtype.ext_iff.trans sub_eq_zero

theorem ker_toMassZero : LinearMap.ker (toMassZero p V) = Submodule.span ℤ_[p] {1} := by
  refine le_antisymm (fun a ha => ?_) ?_
  · rw [(mem_ker_toMassZero p V a).1 ha, Algebra.algebraMap_eq_smul_one]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_ker_toMassZero, map_one, map_one]

variable [V.Normal]

def massZeroRep : Representation ℤ_[p] (E ⧸ V) (massZero p V) :=
  QuotientGroup.lift V
    { toFun e := (push p V V e).toLinearMap.restrict fun a ha => (augmentation_push a).trans ha
      map_one' := LinearMap.ext fun a => Subtype.ext (push_of_mem V.one_mem a.1)
      map_mul' e e' := LinearMap.ext fun a =>
        Subtype.ext (push_push (.of_normal V e) (.of_normal V e') a.1).symm }
    fun _ hv => LinearMap.ext fun a => Subtype.ext (push_of_mem hv a.1)

@[simp]
theorem coe_massZeroRep (e : E) (a : massZero p V) : (massZeroRep p V e a).1 = push p V V e a.1 := rfl

end MassZero

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem exists_regularSequence_massZero (h : Standing ρ X) (hk : 2 ≤ k) :
    ∃ D ≤ X.kernel, D.Normal ∧ (∀ x y : D, Commute (x.1 : X.group ⧸ lastTerm X) y.1) ∧
      HasRegularSequence (fun d : D => (push p (lastTerm X) (lastTerm X) d.1).toLinearMap) 4
        (LinearMap.ker (toMassZero p (lastTerm X))) := by
  obtain ⟨D, hD, hn, _, hcomm, φ, hφ, hφV⟩ := exists_penultimateTerm h hk
  refine ⟨D, hD, hn, fun x y => commutatorElement_eq_one_iff_commute.1
    ((QuotientGroup.eq_one_iff _).2 (hcomm x y)), ?_⟩
  let _ : MulAction D (Layer (lastTerm X)) :=
    { smul d := move (lastTerm X) (lastTerm X) d.1
      one_smul v := congr($(move_of_mem (lastTerm X).one_mem) v)
      mul_smul x y v := (move_move (.of_normal _ x.1) (.of_normal _ y.1) v).symm }
  have hDV : D ≤ .normalizer (lastTerm X : Set X.group) := Subgroup.le_normalizer_of_normal
  have : ContinuousSMul D (Layer (lastTerm X)) :=
    ⟨((Layer.continuous_act _).comp ((continuous_inclusion hDV).prodMap continuous_id)).congr
      fun z => congr($(move_eq_act ⟨z.1.1, hDV z.1.2⟩) z.2).symm⟩
  have : SMulCommClass D D (Layer (lastTerm X)) := ⟨fun x y v => by
    have : (x * y * x⁻¹ * y⁻¹) • y • x • v = y • x • v := congr($(move_of_mem (hcomm x y)) _)
    simpa only [mul_smul, inv_smul_smul] using this⟩
  have hreg := hasRegularSequence_measures (Z := {(1 : Layer (lastTerm X))})
    (by rintro d _ rfl; exact map_one (move (lastTerm X) (lastTerm X) d.1)) φ hφ
    (fun d v hv hd => hφV d (by_contra fun hV => hv (eq_one_of_move_eq h (hD d.2) hV hd)))
    (fun d : D => (push p (lastTerm X) (lastTerm X) d.1).toLinearMap) (fun _ => continuous_push)
    fun _ => push_of
  rwa [Set.image_singleton, map_one,
    (Submodule.isCompact_of_fg (Submodule.fg_span_singleton _)).isClosed.submodule_topologicalClosure_eq,
    ← ker_toMassZero] at hreg

theorem massZero_lowCohomologyVanishes (h : Standing ρ X) (hk : 2 ≤ k) :
    LowCohomologyVanishes fun x a => massZeroRep p (lastTerm X) x a := by
  obtain ⟨D, -, hn, hcomm, hreg⟩ := exists_regularSequence_massZero h hk
  refine hreg.lowCohomologyVanishes (fun a => ⟨a, Subtype.ext ?_⟩) _
    ((QuotientGroup.mk' _).comp D.subtype) ?_ hcomm fun d a => Subtype.ext (by simp)
  · rw [coe_toMassZero, show Iwasawa.augmentation p _ a.1 = 0 from a.2, map_zero, sub_zero]
  · rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact hn.map _ (QuotientGroup.mk'_surjective _)

theorem measure_invariant (h : Standing ρ X) (hk : 2 ≤ k) {a : Iwasawa p (Layer (lastTerm X))}
    (ha : ∀ x ∈ X.kernel, push p (lastTerm X) (lastTerm X) x a = a) :
    a = algebraMap ℤ_[p] _ (Iwasawa.augmentation p _ a) := by
  obtain ⟨D, hD, -, -, d, hd, -⟩ := exists_regularSequence_massZero h hk
  exact (mem_ker_toMassZero ..).1 (hd a (by simp [ha d (hD d.2)]))

theorem measure_oneCocycle (h : Standing ρ X) (hk : 2 ≤ k) (u : X.group → Iwasawa p (Layer (lastTerm X)))
    (hmass : ∀ e, Iwasawa.augmentation p _ (u e) = 0)
    (hu : ∀ e e', u (e * e') = u e + push p (lastTerm X) (lastTerm X) e (u e'))
    (hlast : ∀ v ∈ lastTerm X, u v = 0) :
    ∃ b, Iwasawa.augmentation p _ b = 0 ∧ ∀ e, u e + b = push p (lastTerm X) (lastTerm X) e b := by
  have hout (e : X.group) : u (e : X.group ⧸ lastTerm X).out = u e := by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (lastTerm X) e
    rw [hv, hu, hlast v v.2, map_zero, add_zero]
  obtain ⟨b, hb⟩ := (massZero_lowCohomologyVanishes h hk).one (fun x => ⟨u x.out, hmass _⟩) <|
    QuotientGroup.mk_surjective.forall₂.2 fun e e' => Subtype.ext <| by
      simp [← QuotientGroup.mk_mul, hout, hu]
  exact ⟨b, b.2, fun e => eq_sub_iff_add_eq.1 ((hout e).symm.trans congr($(hb e).1))⟩

theorem measure_twoCocycle (h : Standing ρ X) (hk : 2 ≤ k)
    (c : X.group → X.group → Iwasawa p (Layer (lastTerm X)))
    (hmass : ∀ e e', Iwasawa.augmentation p _ (c e e') = 0)
    (hc : ∀ e e' e'', c e e' + c (e * e') e'' =
      push p (lastTerm X) (lastTerm X) e (c e' e'') + c e (e' * e''))
    (hlast : ∀ v ∈ lastTerm X, ∀ e, c v e = 0 ∧ c e v = 0) :
    ∃ b : X.group → Iwasawa p (Layer (lastTerm X)), (∀ e, Iwasawa.augmentation p _ (b e) = 0) ∧
      (∀ e e', b e + push p (lastTerm X) (lastTerm X) e (b e') + c e e' = b (e * e')) ∧
      ∀ v ∈ lastTerm X, b v = 0 := by
  have hleft (e e' : X.group) : c (e : X.group ⧸ lastTerm X).out e' = c e e' := by
    have hv := QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (e : X.group ⧸ lastTerm X))
    simpa [hlast _ hv, push_of_mem hv] using hc ((e : X.group ⧸ lastTerm X).out / e) e e'
  have hright (e e' : X.group) : c e (e' : X.group ⧸ lastTerm X).out = c e e' := by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (lastTerm X) e'
    simpa [hlast v v.2, hv] using (hc e e' v).symm
  obtain ⟨b, hb⟩ := (massZero_lowCohomologyVanishes h hk).two (fun x y => ⟨c x.out y.out, hmass _ _⟩) <|
    QuotientGroup.mk_surjective.forall₃.2 fun e e' e'' => Subtype.ext <| by
      simp only [← QuotientGroup.mk_mul, hleft, hright, Submodule.coe_sub, Submodule.coe_add,
        coe_massZeroRep, Submodule.coe_zero]
      linear_combination -hc e e' e''
  have key (e e' : X.group) :
      c e e' = push p (lastTerm X) (lastTerm X) e (b e').1 - (b (e * e' : X.group)).1 + (b e).1 := by
    rw [← hleft, ← hright]
    exact congr($(hb e e').1)
  refine ⟨fun e => -(b e).1, fun e => (-b e).2, fun e e' => ?_, fun v hv => ?_⟩
  · rw [key, map_neg]
    ring
  · simpa [hlast v hv, (QuotientGroup.eq_one_iff v).2 hv, push_of_mem hv] using (key v v).symm

end MainClauses.AnabelianReciprocity.Tower.Action
