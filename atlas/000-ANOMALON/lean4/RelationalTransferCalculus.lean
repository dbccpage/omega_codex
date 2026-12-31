/-
FRAGMENT. This file does not compile: the definitions it depends on are lost.
Nothing cites it, and no statement in it counts as proved.
-/
Rel) (hX : LeftTotal T.caseRel) (hY : RightTotal T.ansRel)
    (h : CaseSerial S₂) : CaseSerial S₁ :=
  case_preserve_serial (T := T.converse)
    (fun m₂ m₁ x₂ x₁ y₂ y₁ hm hx hy hs => hrefl m₁ m₂ x₁ x₂ y₁ y₂ hm hx hy hs) hM hX hY h

-- Fiberwise mode-tagging transfer (constructive with sections; classical without sections).
theorem case_preserve_modeTaggedPolicy_constructive
    {M₁ : Type u₁} {X₁ : Type w₁} {Y₁ : Type v₁}
    {M₂ : Type u₂} {X₂ : Type w₂} {Y₂ : Type v₂}
    {K₁ : Type t₁} {K₂ : Type t₂}
    {T : CaseRelTransform M₁ X₁ Y₁ M₂ X₂ Y₂}
    {S₁ : CaseRelSpec M₁ X₁ Y₁} {S₂ : CaseRelSpec M₂ X₂ Y₂}
    {τ₁ : M₁ → K₁} {τ₂ : M₂ → K₂}
    (hpres : CaseForwardPreserves T S₁ S₂)
    (hTag : K₂ → K₁)
    (hFiber : ∀ m₂ : M₂, ∃ m₁ : M₁, T.modeRel m₁ m₂ ∧ τ₁ m₁ = hTag (τ₂ m₂))
    (fX : X₂ → X₁) (hfX : ∀ x₂, T.caseRel (fX x₂) x₂)
    (fY : Y₁ → Y₂) (hfY : ∀ y₁, T.ansRel y₁ (fY y₁))
    (h : ModeTaggedPolicy S₁ τ₁) : ModeTaggedPolicy S₂ τ₂ := by
  rcases h with ⟨d₁, hd₁⟩
  refine ⟨fun k₂ x₂ => fY (d₁ (hTag k₂) (fX x₂)), fun m₂ x₂ => ?_⟩
  rcases hFiber m₂ with ⟨m₁, hm, htagEq⟩
  have hs1 : S₁.acc m₁ (fX x₂) (d₁ (hTag (τ₂ m₂)) (fX x₂)) := by
    rw [← htagEq]
    exact hd₁ m₁ (fX x₂)
  exact hpres m₁ m₂ (fX x₂) x₂ _ _ hm (hfX x₂) (hfY _) hs1

theorem case_preserve_modeTaggedPolicy_classical
    {M₁ : Type u₁} {X₁ : Type w₁} {Y₁ : Type v₁}
    {M₂ : Type u₂} {X₂ : Type w₂} {Y₂ : Type v₂}
    {K₁ : Type t₁} {K₂ : Type t₂}
    {T : CaseRelTransform M₁ X₁ Y₁ M₂ X₂ Y₂}
    {S₁ : CaseRelSpec M₁ X₁ Y₁} {S₂ : CaseRelSpec M₂ X₂ Y₂}
    {τ₁ : M₁ → K₁} {τ₂ : M₂ → K₂}
    (hpres : CaseForwardPreserves T S₁ S₂)
    (hTag : K₂ → K₁)
    (hFiber : ∀ m₂ : M₂, ∃ m₁ : M₁, T.modeRel m₁ m₂ ∧ τ₁ m₁ = hTag (τ₂ m₂))
    (hX : RightTotal T.caseRel) (hY : LeftTotal T.ansRel)
    (h : ModeTaggedPolicy S₁ τ₁) : ModeTaggedPolicy S₂ τ₂ :=
  case_preserve_modeTaggedPolicy_constructive hpres hTag hFiber
    (fun x₂ => Classical.choose (hX x₂)) (fun x₂ => Classical.choose_spec (hX x₂))
    (fun y₁ => Classical.choose (hY y₁)) (fun y₁ => Classical.choose_spec (hY y₁)) h

-- Exact schema-level multi-case characterizations (handling all empty-carrier boundaries).
theorem schema_case_preserve_pointwiseCommon_iff
    {M₁ : Type u₁} {X₁ : Type w₁} {Y₁ : Type v₁}
    {M₂ : Type u₂} {X₂ : Type w₂} {Y₂ : Type v₂}
    (T : CaseRelTransform M₁ X₁ Y₁ M₂ X₂ Y₂) :
    (∀ (S₁ : CaseRelSpec M₁ X₁ Y₁) (S₂ : CaseRelSpec M₂ X₂ Y₂),
        CaseForwardPreserves T S₁ S₂ → PointwiseCommon S₁ → PointwiseCommon S₂) ↔
      IsEmpty X₂ ∨
      (Nonempty X₁ ∧ IsEmpty Y₁) ∨
      (IsEmpty M₂ ∧ Nonempty Y₂) ∨
      (RightTotal T.caseRel ∧ RightTotal T.modeRel ∧ LeftTotal T.ansRel) := by
  constructor
  · intro H
    by_cases hX₂ : Nonempty X₂
    · rcases hX₂ with ⟨x₂₀⟩
      by_cases hM₂Y₂ : IsEmpty M₂ ∧ Nonempty Y₂
      · right; right; left; exact hM₂Y₂
      · by_cases hX₁ : Nonempty X₁
        · rcases hX₁ with ⟨x₁₀⟩
          by_cases hY₁ : Nonempty Y₁
          · rcases hY₁ with ⟨y₁₀⟩
            have hM₂ : Nonempty M₂ := by
              by_contra hM₂e
              haveI : IsEmpty M₂ := ⟨fun m => hM₂e ⟨m⟩⟩
              let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ _ _ => True⟩
              let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun m _ _ => isEmptyElim m⟩
              have hpres : CaseForwardPreserves T S₁ S₂ :=
                fun _ m₂ _ _ _ _ _ _ _ _ => isEmptyElim m₂
              rcases H S₁ S₂ hpres (fun _ => ⟨y₁₀, fun _ => trivial⟩) x₂₀ with ⟨y₂, _⟩
              exact hM₂Y₂ ⟨‹IsEmpty M₂›, ⟨y₂⟩⟩
            rcases hM₂ with ⟨m₂₀⟩
            right; right; right
            refine ⟨?_, ?_, ?_⟩
            · intro x₂
              by_contra hnone
              let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ _ _ => True⟩
              let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun _ x _ => x ≠ x₂⟩
              have hpres : CaseForwardPreserves T S₁ S₂ := by
                intro _ _ x₁ x' _ _ _ hx _ _ heq
                exact hnone ⟨x₁, heq ▸ hx⟩
              rcases H S₁ S₂ hpres (fun _ => ⟨y₁₀, fun _ => trivial⟩) x₂ with ⟨_, hy₂⟩
              exact hy₂ m₂₀ rfl
            · intro m₂
              by_contra hnone
              let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ _ _ => True⟩
              let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun m _ _ => m ≠ m₂⟩
              have hpres : CaseForwardPreserves T S₁ S₂ := by
                intro m₁ m' _ _ _ _ hm _ _ _ heq
                exact hnone ⟨m₁, heq ▸ hm⟩
              rcases H S₁ S₂ hpres (fun _ => ⟨y₁₀, fun _ => trivial⟩) x₂₀ with ⟨_, hy₂⟩
              exact hy₂ m₂ rfl
            · intro y₁
              by_contra hnone
              let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ _ y => y = y₁⟩
              let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun _ _ _ => False⟩
              have hpres : CaseForwardPreserves T S₁ S₂ := by
                intro _ _ _ _ y' y₂ _ _ hy hs
                exact hnone ⟨y₂, hs ▸ hy⟩
              rcases H S₁ S₂ hpres (fun _ => ⟨y₁, fun _ => rfl⟩) x₂₀ with ⟨_, hy₂⟩
              exact hy₂ m₂₀
          · right; left
            exact ⟨⟨x₁₀⟩, ⟨fun y => hY₁ ⟨y⟩⟩⟩
        · exfalso
          haveI : IsEmpty X₁ := ⟨fun x => hX₁ ⟨x⟩⟩
          let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ x _ => isEmptyElim x⟩
          let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun _ _ _ => False⟩
          have hpres : CaseForwardPreserves T S₁ S₂ :=
            fun _ _ x₁ _ _ _ _ _ _ _ => isEmptyElim x₁
          rcases H S₁ S₂ hpres (fun x₁ => isEmptyElim x₁) x₂₀ with ⟨y₂, hy₂⟩
          exact hM₂Y₂ ⟨⟨hy₂⟩, ⟨y₂⟩⟩
    · left
      exact ⟨fun x => hX₂ ⟨x⟩⟩
  · rintro (hX₂ | ⟨⟨x₁⟩, hY₁⟩ | ⟨hM₂, ⟨y₂⟩⟩ | ⟨hX, hM, hY⟩) S₁ S₂ hpres h
    · exact fun x₂ => hX₂.false x₂
    · rcases h x₁ with ⟨y₁, _⟩
      exact False.elim (hY₁.false y₁)
    · exact fun _ => ⟨y₂, fun m₂ => hM₂.false m₂⟩
    · exact case_preserve_pointwiseCommon hpres hX hM hY h

theorem schema_case_reflect_pointwiseCommon_iff
    {M₁ : Type u₁} {X₁ : Type w₁} {Y₁ : Type v₁}
    {M₂ : Type u₂} {X₂ : Type w₂} {Y₂ : Type v₂}
    (T : CaseRelTransform M₁ X₁ Y₁ M₂ X₂ Y₂) :
    (∀ (S₁ : CaseRelSpec M₁ X₁ Y₁) (S₂ : CaseRelSpec M₂ X₂ Y₂),
        CaseBackwardReflects T S₁ S₂ → PointwiseCommon S₂ → PointwiseCommon S₁) ↔
      IsEmpty X₁ ∨
      (Nonempty X₂ ∧ IsEmpty Y₂) ∨
      (IsEmpty M₁ ∧ Nonempty Y₁) ∨
      (LeftTotal T.caseRel ∧ LeftTotal T.modeRel ∧ RightTotal T.ansRel) := by
  have h := schema_case_preserve_pointwiseCommon_iff T.converse
  refine Iff.trans ?_ h
  constructor
  · intro H S₂ S₁ hpres h2
    exact H S₁ S₂ (fun m₁ m₂ x₁ x₂ y₁ y₂ hm hx hy hs => hpres m₂ m₁ x₂ x₁ y₂ y₁ hm hx hy hs) h2
  · intro H S₁ S₂ hrefl h2
    exact H S₂ S₁ (fun m₂ m₁ x₂ x₁ y₂ y₁ hm hx hy hs => hrefl m₁ m₂ x₁ x₂ y₁ y₂ hm hx hy hs) h2

theorem schema_case_preserve_serial_iff
    {M₁ : Type u₁} {X₁ : Type w₁} {Y₁ : Type v₁}
    {M₂ : Type u₂} {X₂ : Type w₂} {Y₂ : Type v₂}
    (T : CaseRelTransform M₁ X₁ Y₁ M₂ X₂ Y₂) :
    (∀ (S₁ : CaseRelSpec M₁ X₁ Y₁) (S₂ : CaseRelSpec M₂ X₂ Y₂),
        CaseForwardPreserves T S₁ S₂ → CaseSerial S₁ → CaseSerial S₂) ↔
      IsEmpty M₂ ∨ IsEmpty X₂ ∨
      (Nonempty M₁ ∧ Nonempty X₁ ∧ IsEmpty Y₁) ∨
      (RightTotal T.modeRel ∧ RightTotal T.caseRel ∧ LeftTotal T.ansRel) := by
  constructor
  · intro H
    by_cases hM₂ : Nonempty M₂
    · rcases hM₂ with ⟨m₂₀⟩
      by_cases hX₂ : Nonempty X₂
      · rcases hX₂ with ⟨x₂₀⟩
        by_cases hM₁ : Nonempty M₁
        · by_cases hX₁ : Nonempty X₁
          · by_cases hY₁ : Nonempty Y₁
            · rcases hY₁ with ⟨y₁₀⟩
              right; right; right
              refine ⟨?_, ?_, ?_⟩
              · intro m₂
                by_contra hnone
                let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ _ _ => True⟩
                let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun m _ _ => m ≠ m₂⟩
                have hpres : CaseForwardPreserves T S₁ S₂ := by
                  intro m₁ m' _ _ _ _ hm _ _ _ heq
                  exact hnone ⟨m₁, heq ▸ hm⟩
                rcases H S₁ S₂ hpres (fun _ _ => ⟨y₁₀, trivial⟩) m₂ x₂₀ with ⟨_, hne⟩
                exact hne rfl
              · intro x₂
                by_contra hnone
                let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ _ _ => True⟩
                let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun _ x _ => x ≠ x₂⟩
                have hpres : CaseForwardPreserves T S₁ S₂ := by
                  intro _ _ x₁ x' _ _ _ hx _ _ heq
                  exact hnone ⟨x₁, heq ▸ hx⟩
                rcases H S₁ S₂ hpres (fun _ _ => ⟨y₁₀, trivial⟩) m₂₀ x₂ with ⟨_, hne⟩
                exact hne rfl
              · intro y₁
                by_contra hnone
                let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ _ y => y = y₁⟩
                let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun _ _ _ => False⟩
                have hpres : CaseForwardPreserves T S₁ S₂ := by
                  intro _ _ _ _ y' y₂ _ _ hy hs
                  exact hnone ⟨y₂, hs ▸ hy⟩
                rcases H S₁ S₂ hpres (fun _ _ => ⟨y₁, rfl⟩) m₂₀ x₂₀ with ⟨_, hf⟩
                exact hf
            · right; right; left
              exact ⟨hM₁, hX₁, ⟨fun y => hY₁ ⟨y⟩⟩⟩
          · exfalso
            haveI : IsEmpty X₁ := ⟨fun x => hX₁ ⟨x⟩⟩
            let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun _ x _ => isEmptyElim x⟩
            let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun _ _ _ => False⟩
            have hpres : CaseForwardPreserves T S₁ S₂ :=
              fun _ _ x₁ _ _ _ _ _ _ _ => isEmptyElim x₁
            rcases H S₁ S₂ hpres (fun _ x₁ => isEmptyElim x₁) m₂₀ x₂₀ with ⟨_, hf⟩
            exact hf
        · exfalso
          haveI : IsEmpty M₁ := ⟨fun m => hM₁ ⟨m⟩⟩
          let S₁ : CaseRelSpec M₁ X₁ Y₁ := ⟨fun m _ _ => isEmptyElim m⟩
          let S₂ : CaseRelSpec M₂ X₂ Y₂ := ⟨fun _ _ _ => False⟩
          have hpres : CaseForwardPreserves T S₁ S₂ :=
            fun m₁ _ _ _ _ _ _ _ _ _ => isEmptyElim m₁
          rcases H S₁ S₂ hpres (fun m₁ _ => isEmptyElim m₁) m₂₀ x₂₀ with ⟨_, hf⟩
          exact hf
      · right; left
        exact ⟨fun x => hX₂ ⟨x⟩⟩
    · left
      exact ⟨fun m => hM₂ ⟨m⟩⟩
  · rintro (hM₂ | hX₂ | ⟨⟨m₁⟩, ⟨x₁⟩, hY₁⟩ | ⟨hM, hX, hY⟩) S₁ S₂ hpres h
    · exact fun m₂ _ => hM₂.false m₂
    · exact fun _ x₂ => hX₂.false x₂
    · rcases h m₁ x₁ with ⟨y₁, _⟩
      exact False.elim (hY₁.false y₁)
    · exact case_preserve_serial hpres hM hX hY h

theorem schema_case_reflect_serial_iff
    {M₁ : Type u₁} {X₁ : Type w₁} {Y₁ : Type v₁}
    {M₂ : Type u₂} {X₂ : Type w₂} {Y₂ : Type v₂}
    (T : CaseRelTransform M₁ X₁ Y₁ M₂ X₂ Y₂) :
    (∀ (S₁ : CaseRelSpec M₁ X₁ Y₁) (S₂ : CaseRelSpec M₂ X₂ Y₂),
        CaseBackwardReflects T S₁ S₂ → CaseSerial S₂ → CaseSerial S₁) ↔
      IsEmpty M₁ ∨ IsEmpty X₁ ∨
      (Nonempty M₂ ∧ Nonempty X₂ ∧ IsEmpty Y₂) ∨
      (LeftTotal T.modeRel ∧ LeftTotal T.caseRel ∧ RightTotal T.ansRel) := by
  have h := schema_case_preserve_serial_iff T.converse
  refine Iff.trans ?_ h
  constructor
  · intro H S₂ S₁ hpres h2
    exact H S₁ S₂ (fun m₁ m₂ x₁ x₂ y₁ y₂ hm hx hy hs => hpres m₂ m₁ x₂ x₁ y₂ y₁ hm hx hy hs) h2
  · intro H S₁ S₂ hrefl h2
    exact H S₂ S₁ (fun m₂ m₁ x₂ x₁ y₂ y₁ hm hx hy hs => hrefl m₁ m₂ x₁ x₂ y₁ y₂ hm hx hy hs) h2

/-!
## 8. Explicit Failure Cases (Countermodels for Every Quantifier & Coverage Condition)
-/

-- Failure 1: Missing `RightTotal modeRel` (non-surjective mode map) breaks common-answer
-- preservation, seriality preservation, and impossibility reflection.
theorem fail_commonAnswer_pres_without_modeRightTotal :
    let T : RelTransform Unit Unit Bool Unit := RelTransform.ofFun (fun _ => false) _root_.id
    let S₁ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
    let S₂ : RelSpec Bool Unit := ⟨fun m₂ _ => m₂ = false⟩
    ForwardRelPreserves T S₁ S₂ ∧
    LeftTotal T.modeRel ∧ LeftTotal T.ansRel ∧ RightTotal T.ansRel ∧
    ¬ RightTotal T.modeRel ∧
    HasCommonAnswer S₁ ∧ ¬ HasCommonAnswer S₂ ∧
    StrongNoCommonAnswer S₂ ∧ ¬ StrongNoCommonAnswer S₁ ∧
    Serial S₁ ∧ ¬ Serial S₂ := by
  let T : RelTransform Unit Unit Bool Unit := RelTransform.ofFun (fun _ => false) _root_.id
  let S₁ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
  let S₂ : RelSpec Bool Unit := ⟨fun m₂ _ => m₂ = false⟩
  refine ⟨?_, leftTotal_graphRel _, leftTotal_graphRel _, fun u => ⟨u, rfl⟩, ?_,
    ⟨(), fun _ => trivial⟩, ?_, ?_, ?_, fun _ => ⟨(), trivial⟩, ?_⟩
  · intro _ m₂ _ _ hm _ _
    exact hm.symm
  · intro hrt
    rcases hrt true with ⟨_, hm⟩
    cases hm
  · rintro ⟨_, hy⟩
    cases hy true
  · intro _
    exact ⟨true, fun h => by cases h⟩
  · intro hs
    rcases hs () with ⟨_, hnot⟩
    exact hnot trivial
  · intro hser
    rcases hser true with ⟨_, h⟩
    cases h

-- Failure 2: Missing `LeftTotal ansRel` breaks common-answer preservation,
-- seriality preservation, and impossibility reflection.
theorem fail_commonAnswer_pres_without_ansLeftTotal :
    let T : RelTransform Unit Bool Unit Unit := ⟨relId Unit, fun y₁ _ => y₁ = true⟩
    let S₁ : RelSpec Unit Bool := ⟨fun _ y₁ => y₁ = false⟩
    let S₂ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
    ForwardRelPreserves T S₁ S₂ ∧
    LeftTotal T.modeRel ∧ RightTotal T.modeRel ∧ RightTotal T.ansRel ∧
    ¬ LeftTotal T.ansRel ∧
    HasCommonAnswer S₁ ∧ ¬ HasCommonAnswer S₂ ∧
    StrongNoCommonAnswer S₂ ∧ ¬ StrongNoCommonAnswer S₁ ∧
    Serial S₁ ∧ ¬ Serial S₂ := by
  let T : RelTransform Unit Bool Unit Unit := ⟨relId Unit, fun y₁ _ => y₁ = true⟩
  let S₁ : RelSpec Unit Bool := ⟨fun _ y₁ => y₁ = false⟩
  let S₂ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
  refine ⟨?_, leftTotal_id Unit, rightTotal_id Unit, fun _ => ⟨true, rfl⟩, ?_,
    ⟨false, fun _ => rfl⟩, ?_, ?_, ?_, fun _ => ⟨false, rfl⟩, ?_⟩
  · intro _ _ y₁ _ _ hy hs
    have htf : true = false := hy.symm.trans hs
    cases htf
  · intro hlt
    rcases hlt false with ⟨_, hy⟩
    cases hy
  · rintro ⟨_, hy⟩
    exact hy ()
  · intro _
    exact ⟨(), _root_.id⟩
  · intro hs
    rcases hs false with ⟨_, hnot⟩
    exact hnot rfl
  · intro hser
    rcases hser () with ⟨_, hf⟩
    exact hf

-- Failure 3: Missing `LeftTotal modeRel` breaks common-answer reflection,
-- impossibility preservation, and seriality reflection.
theorem fail_commonAnswer_refl_without_modeLeftTotal :
    let T : RelTransform Bool Unit Unit Unit := ⟨fun m₁ _ => m₁ = true, relId Unit⟩
    let S₁ : RelSpec Bool Unit := ⟨fun m₁ _ => m₁ = true⟩
    let S₂ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
    BackwardRelReflects T S₁ S₂ ∧
    RightTotal T.modeRel ∧ LeftTotal T.ansRel ∧ RightTotal T.ansRel ∧
    ¬ LeftTotal T.modeRel ∧
    HasCommonAnswer S₂ ∧ ¬ HasCommonAnswer S₁ ∧
    StrongNoCommonAnswer S₁ ∧ ¬ StrongNoCommonAnswer S₂ ∧
    Serial S₂ ∧ ¬ Serial S₁ := by
  let T : RelTransform Bool Unit Unit Unit := ⟨fun m₁ _ => m₁ = true, relId Unit⟩
  let S₁ : RelSpec Bool Unit := ⟨fun m₁ _ => m₁ = true⟩
  let S₂ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
  refine ⟨?_, fun _ => ⟨true, rfl⟩, leftTotal_id Unit, rightTotal_id Unit, ?_,
    ⟨(), fun _ => trivial⟩, ?_, ?_, ?_, fun _ => ⟨(), trivial⟩, ?_⟩
  · intro m₁ _ _ _ hm _ _
    exact hm
  · intro hlt
    rcases hlt false with ⟨_, hm⟩
    cases hm
  · rintro ⟨_, hy⟩
    cases hy false
  · intro _
    exact ⟨false, fun h => by cases h⟩
  · intro hs
    rcases hs () with ⟨_, hnot⟩
    exact hnot trivial
  · intro hser
    rcases hser false with ⟨_, h⟩
    cases h

-- Failure 4: Missing `RightTotal ansRel` (non-surjective answer map) breaks
-- common-answer reflection, impossibility preservation, and seriality reflection.
theorem fail_commonAnswer_refl_without_ansRightTotal :
    let T : RelTransform Unit Unit Unit Bool := RelTransform.ofFun _root_.id (fun _ => false)
    let S₁ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
    let S₂ : RelSpec Unit Bool := ⟨fun _ y₂ => y₂ = true⟩
    BackwardRelReflects T S₁ S₂ ∧
    LeftTotal T.modeRel ∧ RightTotal T.modeRel ∧ LeftTotal T.ansRel ∧
    ¬ RightTotal T.ansRel ∧
    HasCommonAnswer S₂ ∧ ¬ HasCommonAnswer S₁ ∧
    StrongNoCommonAnswer S₁ ∧ ¬ StrongNoCommonAnswer S₂ ∧
    Serial S₂ ∧ ¬ Serial S₁ := by
  let T : RelTransform Unit Unit Unit Bool := RelTransform.ofFun _root_.id (fun _ => false)
  let S₁ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
  let S₂ : RelSpec Unit Bool := ⟨fun _ y₂ => y₂ = true⟩
  refine ⟨?_, leftTotal_graphRel _, fun u => ⟨u, rfl⟩, leftTotal_graphRel _, ?_,
    ⟨true, fun _ => rfl⟩, ?_, ?_, ?_, fun _ => ⟨true, rfl⟩, ?_⟩
  · intro _ _ _ y₂ _ hy hs
    have hft : false = true := hy.trans hs
    cases hft
  · intro hrt
    rcases hrt true with ⟨_, hy⟩
    cases hy
  · rintro ⟨_, hy⟩
    exact hy ()
  · intro _
    exact ⟨(), _root_.id⟩
  · intro hs
    rcases hs true with ⟨_, hnot⟩
    exact hnot rfl
  · intro hser
    rcases hser () with ⟨_, hf⟩
    exact hf

-- Failure 5: `RightTotal modeRel ∧ LeftTotal ansRel` fails to preserve global non-vacuity
-- (`HasAcceptablePair`) on nonempty carriers when `LeftTotal modeRel` is absent.
theorem fail_pairNonVacuity_pres_with_modeRightTotal_only :
    let T : RelTransform Bool Unit Unit Unit := ⟨fun m₁ _ => m₁ = true, relId Unit⟩
    let S₁ : RelSpec Bool Unit := ⟨fun m₁ _ => m₁ = false⟩
    let S₂ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
    ForwardRelPreserves T S₁ S₂ ∧
    RightTotal T.modeRel ∧ LeftTotal T.ansRel ∧
    ¬ LeftTotal T.modeRel ∧
    HasAcceptablePair S₁ ∧ ¬ HasAcceptablePair S₂ := by
  let T : RelTransform Bool Unit Unit Unit := ⟨fun m₁ _ => m₁ = true, relId Unit⟩
  let S₁ : RelSpec Bool Unit := ⟨fun m₁ _ => m₁ = false⟩
  let S₂ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
  refine ⟨?_, fun _ => ⟨true, rfl⟩, leftTotal_id Unit, ?_, ⟨false, (), rfl⟩, ?_⟩
  · intro m₁ _ _ _ hm _ hs
    have htf : true = false := hm.symm.trans hs
    cases htf
  · intro hlt
    rcases hlt false with ⟨_, hm⟩
    cases hm
  · rintro ⟨_, _, hf⟩
    exact hf

-- Failure 6: `RightTotal modeRel ∧ LeftTotal ansRel` preserves `Serial` yet fails
-- `FullNonVacuous` when target mode carrier is empty.
theorem fail_fullNonVacuous_pres_emptyTargetModes :
    let T : RelTransform Unit Unit Empty Unit := ⟨fun _ m₂ => Empty.elim m₂, relId Unit⟩
    let S₁ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
    let S₂ : RelSpec Empty Unit := ⟨fun m₂ _ => Empty.elim m₂⟩
    ForwardRelPreserves T S₁ S₂ ∧
    RightTotal T.modeRel ∧ LeftTotal T.ansRel ∧
    FullNonVacuous S₁ ∧ ¬ FullNonVacuous S₂ ∧
    Serial S₁ ∧ Serial S₂ := by
  let T : RelTransform Unit Unit Empty Unit := ⟨fun _ m₂ => Empty.elim m₂, relId Unit⟩
  let S₁ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
  let S₂ : RelSpec Empty Unit := ⟨fun m₂ _ => Empty.elim m₂⟩
  refine ⟨fun _ m₂ _ _ _ _ _ => Empty.elim m₂, fun m₂ => Empty.elim m₂, leftTotal_id Unit,
    ⟨⟨()⟩, fun _ => ⟨(), trivial⟩⟩, fun h => let ⟨⟨m₂⟩, _⟩ := h; Empty.elim m₂,
    fun _ => ⟨(), trivial⟩, fun m₂ => Empty.elim m₂⟩

-- Failure 7: Forward preservation with full bijective coverage does NOT reflect common answers,
-- does NOT preserve impossibility certificates, and does NOT reflect seriality.
theorem fail_forwardPreserves_does_not_reflect_even_with_bijection :
    let T : RelTransform Unit Unit Unit Unit := RelTransform.id Unit Unit
    let S₁ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
    let S₂ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
    ForwardRelPreserves T S₁ S₂ ∧
    LeftTotal T.modeRel ∧ RightTotal T.modeRel ∧
    LeftTotal T.ansRel ∧ RightTotal T.ansRel ∧
    ¬ BackwardRelReflects T S₁ S₂ ∧
    HasCommonAnswer S₂ ∧ ¬ HasCommonAnswer S₁ ∧
    StrongNoCommonAnswer S₁ ∧ ¬ StrongNoCommonAnswer S₂ ∧
    Serial S₂ ∧ ¬ Serial S₁ := by
  let T : RelTransform Unit Unit Unit Unit := RelTransform.id Unit Unit
  let S₁ : RelSpec Unit Unit := ⟨fun _ _ => False⟩
  let S₂ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
  refine ⟨fun _ _ _ _ _ _ hf => False.elim hf,
    leftTotal_id Unit, rightTotal_id Unit, leftTotal_id Unit, rightTotal_id Unit,
    fun hr => hr () () () () rfl rfl trivial,
    ⟨(), fun _ => trivial⟩, fun ⟨_, hy⟩ => hy (),
    fun _ => ⟨(), _root_.id⟩, fun hs => let ⟨_, hnot⟩ := hs (); hnot trivial,
    fun _ => ⟨(), trivial⟩, fun hs => let ⟨_, hf⟩ := hs (); hf⟩

-- Failure 8: `ForwardSerialSim` (`∀ m₂ ∃ m₁ ∀ y₁ ∃ y₂`) is strictly weaker than
-- `ForwardAnswerSim` (`∀ y₁ ∃ y₂ ∀ m₂ ∃ m₁`) and does NOT preserve common answers.
theorem fail_serialSim_does_not_preserve_commonAnswer :
    let T : RelTransform Bool Bool Bool Bool := ⟨relId Bool, fun _ _ => True⟩
    let S₁ : RelSpec Bool Bool := ⟨fun _ y₁ => y₁ = false⟩
    let S₂ : RelSpec Bool Bool := ⟨fun m₂ y₂ => m₂ = y₂⟩
    ForwardSerialSim T S₁ S₂ ∧
    LeftTotal T.modeRel ∧ RightTotal T.modeRel ∧
    LeftTotal T.ansRel ∧ RightTotal T.ansRel ∧
    HasCommonAnswer S₁ ∧ ¬ HasCommonAnswer S₂ ∧
    ¬ ForwardAnswerSim T S₁ S₂ ∧
    Serial S₁ ∧ Serial S₂ := by
  let T : RelTransform Bool Bool Bool Bool := ⟨relId Bool, fun _ _ => True⟩
  let S₁ : RelSpec Bool Bool := ⟨fun _ y₁ => y₁ = false⟩
  let S₂ : RelSpec Bool Bool := ⟨fun m₂ y₂ => m₂ = y₂⟩
  have hnotCA2 : ¬ HasCommonAnswer S₂ := by
    rintro ⟨y₂, hy₂⟩
    have h1 : false = y₂ := hy₂ false
    have h2 : true = y₂ := hy₂ true
    have hft : false = true := h1.trans h2.symm
    cases hft
  refine ⟨fun m₂ => ⟨m₂, rfl, fun _ _ => ⟨m₂, trivial, rfl⟩⟩,
    leftTotal_id Bool, rightTotal_id Bool, fun _ => ⟨false, trivial⟩, fun _ => ⟨false, trivial⟩,
    ⟨false, fun _ => rfl⟩, hnotCA2,
    fun hsim => hnotCA2 (preserve_commonAnswer_of_sim hsim ⟨false, fun _ => rfl⟩),
    fun _ => ⟨false, rfl⟩, fun m₂ => ⟨m₂, rfl⟩⟩

-- Failure 9: Empty-carrier boundaries strictly separate common-answer preservation
-- from seriality preservation.
theorem fail_emptyCarriers_separate_commonAnswer_and_serial :
    let T₁ : RelTransform Empty Empty Unit Empty :=
      ⟨fun m => Empty.elim m, fun y => Empty.elim y⟩
    let T₂ : RelTransform Unit Unit Empty Empty :=
      ⟨fun _ m => Empty.elim m, fun _ y => Empty.elim y⟩
    (∀ (S₁ : RelSpec Empty Empty) (S₂ : RelSpec Unit Empty),
      ForwardRelPreserves T₁ S₁ S₂ → HasCommonAnswer S₁ → HasCommonAnswer S₂) ∧
    ¬ (∀ (S₁ : RelSpec Empty Empty) (S₂ : RelSpec Unit Empty),
      ForwardRelPreserves T₁ S₁ S₂ → Serial S₁ → Serial S₂) ∧
    (∀ (S₁ : RelSpec Unit Unit) (S₂ : RelSpec Empty Empty),
      ForwardRelPreserves T₂ S₁ S₂ → Serial S₁ → Serial S₂) ∧
    ¬ (∀ (S₁ : RelSpec Unit Unit) (S₂ : RelSpec Empty Empty),
      ForwardRelPreserves T₂ S₁ S₂ → HasCommonAnswer S₁ → HasCommonAnswer S₂) := by
  let T₁ : RelTransform Empty Empty Unit Empty :=
    ⟨fun m => Empty.elim m, fun y => Empty.elim y⟩
  let T₂ : RelTransform Unit Unit Empty Empty :=
    ⟨fun _ m => Empty.elim m, fun _ y => Empty.elim y⟩
  refine ⟨fun _ _ _ ⟨y₁, _⟩ => Empty.elim y₁, ?_, fun _ _ _ _ m₂ => Empty.elim m₂, ?_⟩
  · intro h
    let S₁ : RelSpec Empty Empty := ⟨fun m => Empty.elim m⟩
    let S₂ : RelSpec Unit Empty := ⟨fun _ y => Empty.elim y⟩
    rcases h S₁ S₂ (fun m₁ => Empty.elim m₁) (fun m₁ => Empty.elim m₁) () with ⟨y₂, _⟩
    exact Empty.elim y₂
  · intro h
    let S₁ : RelSpec Unit Unit := ⟨fun _ _ => True⟩
    let S₂ : RelSpec Empty Empty := ⟨fun m => Empty.elim m⟩
    rcases h S₁ S₂ (fun _ m₂ => Empty.elim m₂) ⟨(), fun _ => trivial⟩ with ⟨y₂, _⟩
    exact Empty.elim y₂

-- Failure 10: Missing `RightTotal caseRel` in multi-case transfer breaks `PointwiseCommon`,
-- `HasCommonPolicy`, `CaseSerial`, and reflection of `HasCaseObstruction`.
theorem fail_caseTransform_without_caseRightTotal :
    let T : CaseRelTransform Unit Unit Unit Unit Bool Unit :=
      ⟨relId Unit, graphRel (fun _ => false), relId Unit⟩
    let S₁ : CaseRelSpec Unit Unit Unit := ⟨fun _ _ _ => True⟩
    let S₂ : CaseRelSpec Unit Bool Unit := ⟨fun _ x₂ _ => x₂ = false⟩
    CaseForwardPreserves T S₁ S₂ ∧
    RightTotal T.modeRel ∧ LeftTotal T.caseRel ∧ LeftTotal T.ansRel ∧
    ¬ RightTotal T.caseRel ∧
    PointwiseCommon S₁ ∧ ¬ PointwiseCommon S₂ ∧
    HasCommonPolicy S₁ ∧ ¬ HasCommonPolicy S₂ ∧
    CaseSerial S₁ ∧ ¬ CaseSerial S₂ ∧
    HasCaseObstruction S₂ ∧ ¬ HasCaseObstruction S₁ := by
  let T : CaseRelTransform Unit Unit Unit Unit Bool Unit :=
    ⟨relId Unit, graphRel (fun _ => false), relId Unit⟩
  let S₁ : CaseRelSpec Unit Unit Unit := ⟨fun _ _ _ => True⟩
  let S₂ : CaseRelSpec Unit Bool Unit := ⟨fun _ x₂ _ => x₂ = false⟩
  refine ⟨fun _ _ _ _ _ _ _ hx _ _ => hx.symm,
    rightTotal_id Unit, leftTotal_graphRel _, leftTotal_id Unit, ?_,
    fun _ => ⟨(), fun _ => trivial⟩, ?_,
    ⟨fun _ => (), fun _ _ => trivial⟩, ?_,
    fun _ _ => ⟨(), trivial⟩, ?_,
    ⟨true, fun _ => ⟨(), fun h => by cases h⟩⟩, ?_⟩
  · intro hrt
    rcases hrt true with ⟨_, hx⟩
    cases hx
  · intro hpw
    rcases hpw true with ⟨_, hy⟩
    cases hy ()
  · rintro ⟨g, hg⟩
    cases hg true ()
  · intro hser
    rcases hser () true with ⟨_, h⟩
    cases h
  · rintro ⟨x₁, hx₁⟩
    rcases hx₁ () with ⟨m₁, hnot⟩
    exact hnot trivial

-- Failure 11: Coverage cancellation fails without uniqueness, and pairwise impossibility
-- certificates are incomplete for `NoCommonAnswer`.
theorem fail_relComp_cancellation_and_pairwise_incompleteness :
    (∃ (R₁ : Unit → Bool → Prop) (R₂ : Bool → Unit → Prop),
      RightTotal R₁ ∧ LeftTotal (relComp R₁ R₂) ∧ ¬ LeftTotal R₂) ∧
    (∃ (R₁ : Unit → Bool → Prop) (R₂ : Bool → Unit → Prop),
      LeftTotal R₂ ∧ RightUnique R₂ ∧ RightTotal (relComp R₁ R₂) ∧ ¬ RightTotal R₁) ∧
    (let S : RelSpec (Fin 3) (Fin 3) := ⟨fun m y => m ≠ y⟩
      HasRefuter S ∧ StrongNoCommonAnswer S ∧ NoCommonAnswer S ∧
      IsIncompatSubfamily S Set.univ ∧ ∀ m₁ m₂ : Fin 3, ¬ IsPairIncompatCert S m₁ m₂) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ => True, fun b _ => b = true, fun _ => ⟨(), trivial⟩,
      fun _ => ⟨(), true, trivial, rfl⟩, fun hlt => ?_⟩
    rcases hlt false with ⟨_, h⟩
    cases h
  · refine ⟨fun _ b => b = true, fun _ _ => True, fun _ => ⟨(), trivial⟩,
      fun _ _ _ _ _ => rfl, fun _ => ⟨(), true, rfl, trivial⟩, fun hrt => ?_⟩
    rcases hrt false with ⟨_, h⟩
    cases h
  · let S : RelSpec (Fin 3) (Fin 3) := ⟨fun m y => m ≠ y⟩
    have href : HasRefuter S := ⟨_root_.id, fun y h => h rfl⟩
    refine ⟨href, strongNoCommonAnswer_of_hasRefuter href, noCommonAnswer_of_hasRefuter href,
      fun y => ⟨y, trivial, fun h => h rfl⟩, ?_⟩
    intro m₁ m₂ hpair
    rcases m₁ with ⟨a, ha⟩
    rcases m₂ with ⟨b, hb⟩
    by_cases h0 : a ≠ 0 ∧ b ≠ 0
    · exact hpair 0 ⟨fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
    · by_cases h1 : a ≠ 1 ∧ b ≠ 1
      · exact hpair 1 ⟨fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩
      · refine hpair 2 ⟨fun h => ?_, fun h => ?_⟩
        · have ha2 : a = 2 := congrArg Fin.val h
          omega
        · have hb2 : b = 2 := congrArg Fin.val h
          omega

end RelationalTransferCalculus

#print axioms RelationalTransferCalculus.RelTransform.id_comp
#print axioms RelationalTransferCalculus.RelTransform.comp_id
#print axioms RelationalTransferCalculus.RelTransform.comp_assoc
#print axioms RelationalTransferCalculus.RelTransform.converse_comp
#print axioms RelationalTransferCalculus.forwardRelPreserves_comp
#print axioms RelationalTransferCalculus.backwardRelReflects_comp
#print axioms RelationalTransferCalculus.forwardAnswerSim_comp
#print axioms RelationalTransferCalculus.forwardSerialSim_comp
#print axioms RelationalTransferCalculus.pushforwardSpec_galois
#print axioms RelationalTransferCalculus.pushforwardSpec_comp
#print axioms RelationalTransferCalculus.pullbackSpec_comp
#print axioms RelationalTransferCalculus.forwardRelPreserves_comp_iff_exists_mid
#print axioms RelationalTransferCalculus.preserve_commonAnswer
#print axioms RelationalTransferCalculus.reflect_commonAnswer
#print axioms RelationalTransferCalculus.preserve_strongNoCommonAnswer
#print axioms RelationalTransferCalculus.reflect_strongNoCommonAnswer
#print axioms RelationalTransferCalculus.transportRefuterForward_isRefuter
#print axioms RelationalTransferCalculus.transportRefuterBackward_isRefuter
#print axioms RelationalTransferCalculus.preserve_incompatSubfamily
#print axioms RelationalTransferCalculus.preserve_finsetIncompatCert_constructive
#print axioms RelationalTransferCalculus.preserve_finsetIncompatCert_classical
#print axioms RelationalTransferCalculus.preserve_serial
#print axioms RelationalTransferCalculus.reflect_serial
#print axioms RelationalTransferCalculus.preserve_hasAcceptablePair
#print axioms RelationalTransferCalculus.preserve_fullNonVacuous
#print axioms RelationalTransferCalculus.schema_preserve_commonAnswer_iff
#print axioms RelationalTransferCalculus.schema_reflect_commonAnswer_iff
#print axioms RelationalTransferCalculus.schema_preserve_noCommonAnswer_iff
#print axioms RelationalTransferCalculus.schema_preserve_serial_iff
#print axioms RelationalTransferCalculus.schema_preserve_hasAcceptablePair_iff
#print axioms RelationalTransferCalculus.schema_preserve_fullNonVacuous_iff
#print axioms RelationalTransferCalculus.schema_preserve_allAcceptable_iff
#print axioms RelationalTransferCalculus.directForwardReachable_preserves_invariants
#print axioms RelationalTransferCalculus.operationalReachability_ne_equivClosure_counterexample
#print axioms RelationalTransferCalculus.case_preserve_pointwiseCommon
#print axioms RelationalTransferCalculus.transportCommonPolicy_isCommonPolicy
#print axioms RelationalTransferCalculus.case_preserve_modeTaggedPolicy_constructive
#print axioms RelationalTransferCalculus.schema_case_preserve_pointwiseCommon_iff
#print axioms RelationalTransferCalculus.schema_case_preserve_serial_iff
#print axioms RelationalTransferCalculus.fail_commonAnswer_pres_without_modeRightTotal
#print axioms RelationalTransferCalculus.fail_commonAnswer_pres_without_ansLeftTotal
#print axioms RelationalTransferCalculus.fail_commonAnswer_refl_without_modeLeftTotal
#print axioms RelationalTransferCalculus.fail_commonAnswer_refl_without_ansRightTotal
#print axioms RelationalTransferCalculus.fail_pairNonVacuity_pres_with_modeRightTotal_only
#print axioms RelationalTransferCalculus.fail_fullNonVacuous_pres_emptyTargetModes
#print axioms RelationalTransferCalculus.fail_forwardPreserves_does_not_reflect_even_with_bijection
#print axioms RelationalTransferCalculus.fail_serialSim_does_not_preserve_commonAnswer
#print axioms RelationalTransferCalculus.fail_emptyCarriers_separate_commonAnswer_and_serial
#print axioms RelationalTransferCalculus.fail_caseTransform_without_caseRightTotal
#print axioms RelationalTransferCalculus.fail_relComp_cancellation_and_pairwise_incompleteness