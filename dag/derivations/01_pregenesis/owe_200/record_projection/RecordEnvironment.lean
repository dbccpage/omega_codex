import InstalledRecordRule

namespace Owe200.PackedTranslation

open Lean4Lean

/-- The native structure η conversion, expressed using the two recursor terms. -/
def packedEtaRule : VDefEq :=
  ⟨0, .lam box (pack (carrier (.bvar 0)) (element (.bvar 0))),
      .lam box (.bvar 0), .forallE box box⟩

private theorem etaLeft {E : VEnv} {U : Nat} {Γ : List VExpr}
    (s : Signature E) (ord : E.Ordered) (iota : Iota E) (wf : OnCtx Γ (E.IsType U)) :
    E.HasType U (box :: Γ) (pack (carrier (.bvar 0)) (element (.bvar 0))) box :=
  pack_type s.toConstructors (carrier_congr s (.bvar .zero))
    (element_congr s ord iota (Γ := box :: Γ) (U := U) ⟨wf, _, box_type s.toConstructors⟩ (.bvar .zero))

theorem etaRule_wellTyped {E : VEnv} (s : Signature E) (ord : E.Ordered) (iota : Iota E) :
    packedEtaRule.WF E :=
  ⟨.lamDF (box_type s.toConstructors) (etaLeft s ord iota trivial),
   .lamDF (box_type s.toConstructors) (.bvar .zero)⟩

/-- Open the additional structure equation in an arbitrary well-formed context. -/
theorem eta_of_installed_rule {E : VEnv} {U : Nat} {Γ : List VExpr} {p : VExpr}
    (s : Signature E) (ord : E.Ordered) (iota : Iota E) (installed : E.defeqs packedEtaRule)
    (wf : OnCtx Γ (E.IsType U)) (hp : E.HasType U Γ p box) :
    E.IsDefEq U Γ (pack (carrier p) (element p)) p box := by
  have rule : E.IsDefEq U Γ (.lam box (pack (carrier (.bvar 0)) (element (.bvar 0))))
      (.lam box (.bvar 0)) (.forallE box box) :=
    .extra (ls := []) installed (by simp) rfl
  have left := VEnv.IsDefEq.beta (etaLeft s ord iota wf) hp
  have right := VEnv.IsDefEq.beta (VEnv.HasType.bvar (env := E) (U := U)
    (Γ := box :: Γ) Lookup.zero) hp
  have eq := left.symm.trans ((VEnv.IsDefEq.appDF rule hp).trans right)
  simpa [VExpr.inst, pack, carrier, element, elim, carrierMotive, carrierBranch, elementMotive,
    elementBranch, small, ctor, box, VExpr.lift, VExpr.liftN, liftVar] using eq

/- Build an actual finite presentation. Each constant is checked in the preceding
   environment. Both endpoints of each equation are checked before installation. -/

private def withBox : VEnv :=
  (VEnv.empty.addConst ``Owe200.Packed ⟨0, .sort two⟩).getD .empty

private def withCtor : VEnv :=
  (withBox.addConst ``Owe200.Packed.mk ⟨0, ctorType⟩).getD .empty

private def withRec : VEnv :=
  (withCtor.addConst ``Owe200.Packed.rec ⟨1, recType (.param 0)⟩).getD .empty

private def withIota : VEnv := withRec.addDefEq packedIotaRule
def recordEnv : VEnv := withIota.addDefEq packedEtaRule

private theorem orderedBox : withBox.Ordered :=
  .const .empty (ci := ⟨0, .sort two⟩) ⟨_, .sortDF trivial trivial rfl⟩
    (n := ``Owe200.Packed) rfl

private theorem orderedCtor : withCtor.Ordered := by
  have hb {Γ : List VExpr} : withBox.HasType 0 Γ box (.sort two) :=
    .constDF (ci := ⟨0, .sort two⟩) (ls := []) rfl (by simp) (by simp) rfl .nil
  have wf : (⟨0, ctorType⟩ : VConstant).WF withBox :=
    ⟨_, .forallEDF small_type (.forallEDF (.bvar .zero) hb)⟩
  exact .const orderedBox wf (n := ``Owe200.Packed.mk) rfl

private theorem orderedRec : withRec.Ordered := by
  let v := VLevel.param 0
  have s : Constructors withCtor := ⟨rfl, rfl⟩
  obtain ⟨_, motive⟩ := motiveIsType (Γ := []) s (v := v) (U := 1) (by decide)
  have m : withCtor.HasType 1 [motiveType v] (.bvar 0) (motiveType v) := .bvar .zero
  obtain ⟨_, branch⟩ := branchIsType s orderedCtor m
  let Δ := box :: branchType (.bvar 0) :: motiveType v :: []
  have m' : withCtor.HasType 1 Δ (.bvar 2) (motiveType v) := .bvar (.succ (.succ .zero))
  have p : withCtor.HasType 1 Δ (.bvar 0) box := .bvar .zero
  have wf : (⟨1, recType v⟩ : VConstant).WF withCtor :=
    ⟨_, .forallEDF motive (.forallEDF branch (.forallEDF (box_type s) (.appDF m' p)))⟩
  exact .const orderedCtor wf (n := ``Owe200.Packed.rec) rfl

private theorem orderedIota : withIota.Ordered :=
  .defeq orderedRec (iotaRule_wellTyped ⟨⟨rfl, rfl⟩, rfl⟩ orderedRec)

theorem recordEnv_ordered : recordEnv.Ordered := by
  have s : Signature withIota := ⟨⟨rfl, rfl⟩, rfl⟩
  have iota : Iota withIota := iota_of_installed_rule s orderedIota (Or.inl rfl)
  exact .defeq orderedIota (etaRule_wellTyped s orderedIota iota)

theorem recordEnv_signature : Signature recordEnv := ⟨⟨rfl, rfl⟩, rfl⟩

private theorem recordEnv_iota : Iota recordEnv :=
  iota_of_installed_rule recordEnv_signature recordEnv_ordered (Or.inr (Or.inl rfl))

variable {U : Nat} {Γ : List VExpr}

theorem record_carrier_congr {p q : VExpr} (hp : recordEnv.IsDefEq U Γ p q box) :
    recordEnv.IsDefEq U Γ (carrier p) (carrier q) small :=
  carrier_congr recordEnv_signature hp

theorem record_element_congr (wf : OnCtx Γ (recordEnv.IsType U)) {p q : VExpr}
    (hp : recordEnv.IsDefEq U Γ p q box) :
    recordEnv.IsDefEq U Γ (element p) (element q) (carrier p) :=
  element_congr recordEnv_signature recordEnv_ordered recordEnv_iota wf hp

theorem record_constructor_conversion (wf : OnCtx Γ (recordEnv.IsType U)) {a x : VExpr}
    (ha : recordEnv.HasType U Γ a small) (hx : recordEnv.HasType U Γ x a) :
    recordEnv.IsDefEq U Γ (carrier (pack a x)) a small ∧
      recordEnv.IsDefEq U Γ (element (pack a x)) x a :=
  ⟨carrier_iota recordEnv_signature recordEnv_ordered recordEnv_iota wf ha hx,
   element_iota recordEnv_signature recordEnv_ordered recordEnv_iota wf ha hx⟩

theorem record_neutral_eta (wf : OnCtx Γ (recordEnv.IsType U)) {p : VExpr}
    (hp : recordEnv.HasType U Γ p box) :
    recordEnv.IsDefEq U Γ (pack (carrier p) (element p)) p box :=
  eta_of_installed_rule recordEnv_signature recordEnv_ordered recordEnv_iota (Or.inl rfl) wf hp

#print axioms etaRule_wellTyped
#print axioms eta_of_installed_rule
#print axioms recordEnv_ordered
#print axioms record_carrier_congr
#print axioms record_element_congr
#print axioms record_constructor_conversion
#print axioms record_neutral_eta

end Owe200.PackedTranslation
