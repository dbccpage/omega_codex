import Reasoning.RecoveredStructures

/-! Exact types of the declarations registered for OWE-4305 through OWE-4354. -/
universe u_1 u_2 u_3 u_4

-- OWE-4305 · DER-16520 · Two-history integer residual
example :
    ∀ (d11 d12 d22 : Int), OmegaCore.gellMannDecoherencePrimitiveDifference (d11 + d22 + 2 * d12) (d11 + d22) = 2 * d12 :=
  @Reasoning.RecoveredStructures.gellMannDecoherencePrimitiveDifference_eq_offdiagonal

example :
    ∀ (d11 d12 d22 : Int), OmegaCore.gellMannDecoherencePrimitiveDifference (d11 + d22 + 2 * d12) (d11 + d22) = 0 ↔ d12 = 0 :=
  @Reasoning.RecoveredStructures.gellMannDecoherencePrimitiveDifference_eq_zero_iff

example :
    ∀ (d11 d12 d22 : Int), OmegaCore.gellMannDecoherencePrimitiveDifference (d11 + d22 + 2 * d12) (d11 + d22) ≠ 0 ↔ d12 ≠ 0 :=
  @Reasoning.RecoveredStructures.gellMannDecoherencePrimitiveDifference_ne_zero_iff

-- OWE-4306 · DER-16521 · Cancellation of the two diagonal weights
example :
    ∀ (w1 w2 delta_int : Int), OmegaCore.interferencePrimitiveDifference w1 w2 delta_int = delta_int :=
  @Reasoning.RecoveredStructures.interferencePrimitiveDifference_eq

example :
    ∀ (w1 w2 delta_int : Int), delta_int ≠ 0 → OmegaCore.interferencePrimitiveDifference w1 w2 delta_int ≠ 0 :=
  @Reasoning.RecoveredStructures.interference_nonzero_of_delta_nonzero

-- OWE-4307 · DER-16522 · Unequal integer products give a nonzero defect
example :
    ∀ (w_ab marg_a marg_b total : Int),
      w_ab * total ≠ marg_a * marg_b → OmegaCore.productDefectPrimitiveDifference w_ab marg_a marg_b total ≠ 0 :=
  @Reasoning.RecoveredStructures.product_defect_nonzero_of_nonfactor

-- OWE-4308 · DER-16523 · Positive difference of two integer distance readings
example :
    ∀ (dist_orig dist_cptp : Int),
      dist_orig > dist_cptp → OmegaCore.cptpTraceNormPrimitiveDifference dist_orig dist_cptp ≠ 0 :=
  @Reasoning.RecoveredStructures.cptp_trace_norm_nonzero_of_residual

-- OWE-4309 · DER-16524 · Difference of unequal integer scores
example :
    ∀ (derived_score auth_sealed : Int),
      derived_score ≠ auth_sealed → OmegaCore.authorityNonPromotionPrimitiveDifference derived_score auth_sealed ≠ 0 :=
  @Reasoning.RecoveredStructures.authority_non_promotion_nonzero_of_unsealed

-- OWE-4310 · DER-16525 · Difference of ordered integer defect counts
example :
    ∀ (physical_defects repair_absorbed : Int),
      physical_defects > repair_absorbed →
        OmegaCore.thresholdRepairCapacityPrimitiveDifference physical_defects repair_absorbed ≠ 0 :=
  @Reasoning.RecoveredStructures.threshold_repair_nonzero_of_unabsorbed

-- OWE-4311 · DER-16526 · Difference of unequal integer holonomy readings
example :
    ∀ (flat_hol nonabelian_hol : Int),
      flat_hol ≠ nonabelian_hol → OmegaCore.holonomyCurvaturePrimitiveDifference flat_hol nonabelian_hol ≠ 0 :=
  @Reasoning.RecoveredStructures.holonomy_curvature_nonzero_of_nonabelian

-- OWE-4312 · DER-16527 · Difference of unequal integer projection readings
example :
    ∀ (phase_state classical_proj : Int),
      phase_state ≠ classical_proj → OmegaCore.classicalLimitPrimitiveDifference phase_state classical_proj ≠ 0 :=
  @Reasoning.RecoveredStructures.classical_limit_nonzero_of_unprojected

-- OWE-4313 · DER-16528 · Difference of unequal integer parity readings
example :
    ∀ (local_prod global_target : Int),
      local_prod ≠ global_target → OmegaCore.contextualityPrimitiveDifference local_prod global_target ≠ 0 :=
  @Reasoning.RecoveredStructures.contextuality_nonzero_of_parity_failure

-- OWE-4314 · DER-16400 · Setoid-valued delta descent and its obstruction
example :
    ∀ {α : Type u_1} {β : Type u_2} (P : OmegaCore.PrimitiveDifference α β) (S : Setoid β),
      (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ (x y : α), F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) ↔ P.DeltaCongruentMod S :=
  @Reasoning.QuotientFactors.deltaFactorMod_exists_iff_deltaCongruentMod

example :
    ∀ {α : Type u_1} {β : Type u_2} (P : OmegaCore.PrimitiveDifference α β) (S : Setoid β) {x x' y y' : α},
      P.ZeroRel x x' →
        P.ZeroRel y y' →
          ¬S.r (P.δ x y) (P.δ x' y') → ¬∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ (x y : α), F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y) :=
  @Reasoning.QuotientFactors.deltaFactorMod_no_factor_of_zeroRel_not_rel

-- OWE-4315 · DER-16530 · Coarsening the output relation of a delta
example :
    ∀ {α : Type u_1} {β : Type u_2} (P : OmegaCore.PrimitiveDifference α β) (S T : Setoid β),
      (∀ (a b : β), S.r a b → T.r a b) → P.DeltaCongruentMod S → P.DeltaCongruentMod T :=
  @Reasoning.RecoveredStructures.deltaCongruentMod_of_setoid_imp

example :
    ∀ {α : Type u_1} {β : Type u_2} (P : OmegaCore.PrimitiveDifference α β) (S T : Setoid β),
      (∀ (a b : β), S.r a b → T.r a b) →
        (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ (x y : α), F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) →
          ∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient T,
        ∀ (x y : α), F (P.classOf x) (P.classOf y) = Quotient.mk T (P.δ x y) :=
  @Reasoning.RecoveredStructures.deltaFactorMod_exists_of_setoid_imp

-- OWE-4316 · DER-16531 · Two Boolean readings on one residual class
open OmegaCore.PrimitiveDifference in
example (x y : Bool) : boolAllZeroNonconstant.classOf x = boolAllZeroNonconstant.classOf y :=
  classOf_eq_of_zero _ trivial

example :
    ¬OmegaCore.PrimitiveDifference.boolAllZeroNonconstant.DeltaCongruent :=
  @Reasoning.RecoveredStructures.boolAllZeroNonconstant_not_deltaCongruent

open OmegaCore.PrimitiveDifference in
example :
    ¬∃ F : boolAllZeroNonconstant.ResidualQuotient → boolAllZeroNonconstant.ResidualQuotient → Bool,
        ∀ (x y : Bool),
          F (OmegaCore.PrimitiveDifference.boolAllZeroNonconstant.classOf x)
              (OmegaCore.PrimitiveDifference.boolAllZeroNonconstant.classOf y) =
            OmegaCore.PrimitiveDifference.boolAllZeroNonconstant.δ x y :=
  @Reasoning.RecoveredStructures.boolAllZeroNonconstant_no_factorization

example :
    ¬∃ F : OmegaCore.PrimitiveDifference.boolAllZeroNonconstant.ResidualQuotient → Bool, ∀ (x : Bool), F (OmegaCore.PrimitiveDifference.boolAllZeroNonconstant.classOf x) = x :=
  @Reasoning.RecoveredStructures.boolAllZeroNonconstant_no_invariant_factorization

-- OWE-4317 · DER-16532 · Invariant descent under pairing and coarsening
example :
    ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} (P : OmegaCore.PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ),
      (∃ F : P.ResidualQuotient → Quotient S,
        ∀ (x : α), F (P.classOf x) = Quotient.mk S (φ x)) ↔ P.InvariantCongruentMod φ S :=
  @Reasoning.RecoveredStructures.invariantFactorMod_exists_iff_invariantCongruentMod

example :
    ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} (P : OmegaCore.PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ),
      (∀ (a b : γ), S.r a b → T.r a b) → P.InvariantCongruentMod φ S → P.InvariantCongruentMod φ T :=
  @Reasoning.RecoveredStructures.invariantCongruentMod_of_setoid_imp

example :
    ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} (P : OmegaCore.PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ),
      (∀ (a b : γ), S.r a b → T.r a b) →
        (∃ F : P.ResidualQuotient → Quotient S,
        ∀ (x : α), F (P.classOf x) = Quotient.mk S (φ x)) → ∃ F : P.ResidualQuotient → Quotient T,
        ∀ (x : α), F (P.classOf x) = Quotient.mk T (φ x) :=
  @Reasoning.RecoveredStructures.invariantFactorMod_exists_of_setoid_imp

example :
    ∀ {α : Type u_1} {β : Type u_2} {γ η : Type u_3} (P : OmegaCore.PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
      (S : Setoid γ) (T : Setoid η),
      (∃ F : P.ResidualQuotient → Quotient (OmegaCore.PrimitiveDifference.productSetoid S T),
        ∀ (x : α), F (P.classOf x) = Quotient.mk (OmegaCore.PrimitiveDifference.productSetoid S T) (φ x, ψ x)) ↔
        (∃ Fφ : P.ResidualQuotient → Quotient S,
        ∀ (x : α), Fφ (P.classOf x) = Quotient.mk S (φ x)) ∧ ∃ Fψ : P.ResidualQuotient → Quotient T,
        ∀ (x : α), Fψ (P.classOf x) = Quotient.mk T (ψ x) :=
  @Reasoning.RecoveredStructures.invariantFactorMod_pair_exists_iff_component_factors

-- OWE-4318 · DER-16533 · One descending component and an obstructed pair
example :
    ∀ {α : Type u_1} {β : Type u_2} {γ η : Type u_3} (P : OmegaCore.PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
      (S : Setoid γ) (T : Setoid η),
      P.InvariantCongruentMod φ S →
        ¬P.InvariantCongruentMod ψ T →
          (∃ F : P.ResidualQuotient → Quotient S,
        ∀ (x : α), F (P.classOf x) = Quotient.mk S (φ x)) ∧
            ¬∃ F : P.ResidualQuotient → Quotient (OmegaCore.PrimitiveDifference.productSetoid S T),
        ∀ (x : α), F (P.classOf x) = Quotient.mk (OmegaCore.PrimitiveDifference.productSetoid S T) (φ x, ψ x) :=
  @Reasoning.RecoveredStructures.localGreenGlobalRed_pair_mod_obstruction

example :
    ∀ {α : Type u_1} {β : Type u_2} {γ η : Type u_3} (P : OmegaCore.PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
      (S : Setoid γ) (T : Setoid η),
      P.InvariantCongruentMod φ S →
        ∀ {x y : α},
          P.ZeroRel x y →
            ¬T.r (ψ x) (ψ y) →
              (∃ F : P.ResidualQuotient → Quotient S,
        ∀ (x : α), F (P.classOf x) = Quotient.mk S (φ x)) ∧
                ¬∃ F : P.ResidualQuotient → Quotient (OmegaCore.PrimitiveDifference.productSetoid S T),
        ∀ (x : α), F (P.classOf x) = Quotient.mk (OmegaCore.PrimitiveDifference.productSetoid S T) (φ x, ψ x) :=
  @Reasoning.RecoveredStructures.localGreenGlobalRed_pair_mod_obstruction_of_witness

-- OWE-4319 · DER-16534 · Well-formedness of the two Challenge 3 regimes
example :
    Derivation.R2L.wf :=
  @Reasoning.RecoveredStructures.R2L_wf

example :
    Derivation.R2F.wf :=
  @Reasoning.RecoveredStructures.R2F_wf

-- OWE-4320 · DER-16535 · A strictly increasing natural sequence dominates its index
example :
    ∀ (f : Nat → Nat) (L : Nat), (∀ (i : Nat), i + 1 < L → f i < f (i + 1)) → ∀ (i : Nat), i < L → i ≤ f i :=
  @Reasoning.RecoveredStructures.index_le_strict_mono

example :
    ∀ (f : Nat → Nat), (∀ (j : Nat), f j < f (j + 1)) → ∀ (i : Nat), i ≤ f i :=
  @Reasoning.RecoveredStructures.index_le_of_strict

-- OWE-4321 · DER-16536 · Length of a bounded increasing prefix
example :
    ∀ (f : Nat → Nat) (L B : Nat), (∀ (i : Nat), i + 1 < L → f i < f (i + 1)) → (∀ (i : Nat), i < L → f i ≤ B) → L ≤ B + 1 :=
  @Reasoning.RecoveredStructures.strict_bounded_length

-- OWE-4322 · DER-16537 · Round bound for a supplied increasing measure
example :
    ∀ (f : Nat → Nat) (L n : Nat),
      (∀ (i : Nat), i + 1 < L → f i < f (i + 1)) → (∀ (i : Nat), i < L → f i ≤ n * (n - 1) / 2) → L ≤ n * (n - 1) / 2 + 1 :=
  @Reasoning.RecoveredStructures.no_supply_round_bound

-- OWE-4323 · DER-16538 · Extensional regimes after delta application
example :
    ∀ {r s : Derivation.Regime},
      Derivation.RegimeExt r s →
        ∀ (δ : List Derivation.Item), Derivation.OptExt (Derivation.applyDelta r δ) (Derivation.applyDelta s δ) :=
  @Reasoning.RecoveredStructures.applyDelta_ext

-- OWE-4324 · DER-16539 · Membership-extensional derivability and context formation
example :
    ∀ {r s : Derivation.Regime},
      Derivation.RegimeExt r s → ∀ (i : Derivation.Inst), Derivation.derivable r i ↔ Derivation.derivable s i :=
  @Reasoning.RecoveredStructures.derivable_ext

example :
    ∀ {r s : Derivation.Regime},
      Derivation.RegimeExt r s → ∀ (c : Derivation.Ctx), Derivation.wfCtx r c ↔ Derivation.wfCtx s c :=
  @Reasoning.RecoveredStructures.wfCtx_ext

-- OWE-4325 · DER-16540 · Collapse and separability under regime extensionality
example :
    ∀ {r s : Derivation.Regime},
      Derivation.RegimeExt r s → ∀ (d d' : Nat), Derivation.collapsed r d d' ↔ Derivation.collapsed s d d' :=
  @Reasoning.RecoveredStructures.collapsed_ext

example :
    ∀ {r s : Derivation.Regime},
      Derivation.RegimeExt r s → ∀ (d d' : Nat), Derivation.separable r d d' ↔ Derivation.separable s d d' :=
  @Reasoning.RecoveredStructures.separable_ext

-- OWE-4326 · DER-16541 · Cancellation of inverse form renamings
example :
    ∀ (r : Derivation.Regime) (σ : Derivation.DRen r.forms.length),
      Derivation.renameForms σ.g σ.f (Derivation.renameForms σ.f σ.g r) = r :=
  @Reasoning.RecoveredStructures.renameForms_gf

-- OWE-4327 · DER-16542 · Arity at a renamed form index
example :
    ∀ (φ g : Nat → Nat) (r : Derivation.Regime) {i : Nat},
      φ i < r.forms.length → g (φ i) = i → (Derivation.renameForms φ g r).forms.getD (φ i) 0 = r.forms.getD i 0 :=
  @Reasoning.RecoveredStructures.renameForms_arity

-- OWE-4328 · DER-16543 · Collapse depends only on data, forms, instances and rules
example :
    ∀ {r s : Derivation.Regime},
      r.forms = s.forms →
        r.data = s.data →
          r.insts = s.insts → r.rules = s.rules → ∀ (d d' : Nat), Derivation.collapsed r d d' ↔ Derivation.collapsed s d d' :=
  @Reasoning.RecoveredStructures.collapsed_congr

-- OWE-4329 · DER-16544 · Projection of a panel-extended replay
example :
    ∀ (h : List Represented.Event) (cw : NoOutside.CWorld),
      (NoOutside.replayC (List.map NoOutside.CEvent.base h) cw).base = Represented.replay h cw.base :=
  @Reasoning.RecoveredStructures.extension_retract_replay

-- OWE-4330 · DER-16545 · Projection of the empty-panel section
example :
    ∀ (w : Represented.World), (NoOutside.CWorld.mk w []).base = w :=
  @Reasoning.RecoveredStructures.retract_section

-- OWE-4331 · DER-16546 · Identity isomorphism for membership-equal regimes
example :
    ∀ (A B : Derivation.Regime),
      A.data = B.data →
        A.forms = B.forms →
          (∀ (i : Derivation.Inst), i ∈ A.insts ↔ i ∈ B.insts) →
            (∀ (f : Nat), f ∈ A.rules ↔ f ∈ B.rules) →
              (∀ (q : Nat × Nat), q ∈ A.reqs ↔ q ∈ B.reqs) →
                (∀ (q : Nat × Nat), q ∈ A.reqs → q.fst ≤ q.snd) →
                  (∀ (q : Nat × Nat), q ∈ B.reqs → q.fst ≤ q.snd) →
                    ∃ e : Derivation.Iso A B, e.dmap = id ∧ e.dinv = id ∧ e.fmap = id ∧ e.finv = id :=
  @Reasoning.RecoveredStructures.identity_iso_of_components

-- OWE-4332 · DER-16547 · Sorted endpoints under the requirement action
example :
    ∀ (f : Nat → Nat) (q : Nat × Nat), Derivation.mapReq f q = Derivation.sortPair (f q.fst, f q.snd) :=
  @Reasoning.RecoveredStructures.mapReq_eq_sortPair

example :
    ∀ (f : Nat → Nat) (a b : Nat),
      Derivation.sortPair (f (Derivation.sortPair (a, b)).fst, f (Derivation.sortPair (a, b)).snd) =
        Derivation.sortPair (f a, f b) :=
  @Reasoning.RecoveredStructures.sortPair_map_sortPair

-- OWE-4333 · DER-16548 · Represented symmetries of a factored face
example :
    ∀ {D : List Nat} {r q sigma : Nat → Nat},
      Compression.FactorsOn D r q →
        (∀ (x : Nat), x ∈ D → sigma x ∈ D) →
          ResidualClosure.InvariantUnderOn D r sigma → ResidualClosure.InvariantUnderOn D q sigma :=
  @Reasoning.RecoveredStructures.factorization_preserves_invariance

-- OWE-4334 · DER-16549 · Rule-free replay with a replacement rule field
example :
    ∀ {δ : List Derivation.Item} {r s : Derivation.Regime} (rs : List Nat),
      Derivation.applyDelta r δ = Option.some s →
        Derivation.applyDelta { data := r.data, forms := r.forms, insts := r.insts, rules := rs, reqs := r.reqs }
            (Derivation.dropRules δ) =
          Option.some { data := s.data, forms := s.forms, insts := s.insts, rules := rs, reqs := s.reqs } :=
  @Reasoning.RecoveredStructures.applyDelta_dropRules

-- OWE-4335 · DER-16550 · Rules persist through a successful delta
example :
    ∀ {δ : List Derivation.Item} {r s : Derivation.Regime},
      Derivation.applyDelta r δ = Option.some s → ∀ (g : Nat), g ∈ r.rules → g ∈ s.rules :=
  @Reasoning.RecoveredStructures.applyDelta_rules_mono

-- OWE-4336 · DER-16551 · Cancellation of datum renaming on ordered requirements
example :
    ∀ {f g : Nat → Nat},
      (∀ (x : Nat), g (f x) = x) →
        ∀ (r : Derivation.Regime),
          (∀ (q : Nat × Nat), q ∈ r.reqs → q.fst < q.snd) → Derivation.renameRegimeR g (Derivation.renameRegimeR f r) = r :=
  @Reasoning.RecoveredStructures.renameRegimeR_inv_pair

-- OWE-4337 · DER-16552 · Transport of a well-formed imposition step
example :
    ∀ {n : Nat} (σ : Derivation.DRen n) (r : Derivation.Regime),
      r.data = n →
        (∀ (q : Nat × Nat), q ∈ r.reqs → q.fst < q.snd ∧ q.snd < r.data) →
          ∀ {i j : Nat},
            i < j →
              j < r.data →
                Derivation.stepE (Derivation.renameRegimeR σ.f r)
                    (Derivation.Event.impose (Derivation.mapReq σ.f (i, j)).fst (Derivation.mapReq σ.f (i, j)).snd) =
                  Option.map (Derivation.renameRegimeR σ.f) (Derivation.stepE r (Derivation.Event.impose i j)) :=
  @Reasoning.RecoveredStructures.stepE_impose_rename

-- OWE-4338 · DER-16553 · Counting valid responses after renaming
example :
    ∀ {n : Nat} (σ : Derivation.DRen n) (r : Derivation.Regime),
      r.data = n →
        (∀ (p : Derivation.Inst), p ∈ r.insts → ∀ (a : Nat), a ∈ p.snd → a < r.data) →
          (∀ (q : Nat × Nat), q ∈ r.reqs → q.fst < q.snd ∧ q.snd < r.data) →
            ∀ {i j : Nat},
              i < r.data →
                j < r.data →
                  ∀ (p q : List Derivation.Item → Bool),
                    (∀ (δ : List Derivation.Item), p δ = Bool.true ↔ Derivation.validResponse r i j δ) →
                      (∀ (δ : List Derivation.Item),
                          q δ = Bool.true ↔ Derivation.validResponse (Derivation.renameRegimeR σ.f r) (σ.f i) (σ.f j) δ) →
                        ∀ (L : List (List Derivation.Item)),
                          List.countP q (List.map (fun δ => List.map (Derivation.mapItem (Derivation.padF n σ.f)) δ) L) =
                            List.countP p L :=
  @Reasoning.RecoveredStructures.validCount_rename

-- OWE-4339 · DER-16554 · Requirement preservation through delta and response
example :
    ∀ {r s : Derivation.Regime} {i j : Nat} {δ : List Derivation.Item},
      Derivation.respond r i j δ = Option.some s →
        (∀ (q : Nat × Nat), q ∈ r.reqs → q.fst < q.snd) → ∀ (q : Nat × Nat), q ∈ s.reqs → q.fst < q.snd :=
  @Reasoning.RecoveredStructures.respond_reqs_ordered

example :
    ∀ {δ : List Derivation.Item} {r s : Derivation.Regime}, Derivation.applyDelta r δ = Option.some s → s.reqs = r.reqs :=
  @Reasoning.RecoveredStructures.applyDelta_reqs

-- OWE-4340 · DER-16555 · Item count and new-form arity sum under renaming
example :
    ∀ (f : Nat → Nat) (δ : List Derivation.Item), (List.map (Derivation.mapItem f) δ).length = δ.length :=
  @Reasoning.RecoveredStructures.mapItem_length

example :
    ∀ (f : Nat → Nat) (δ : List Derivation.Item),
      Derivation.formAritySum (List.map (Derivation.mapItem f) δ) = Derivation.formAritySum δ :=
  @Reasoning.RecoveredStructures.formAritySum_map

-- OWE-4341 · DER-16556 · Edge reversal is an involution
example :
    ∀ (e : MSSN.AntimorphicInvolution.Edge),
      MSSN.AntimorphicInvolution.reverseEdge (MSSN.AntimorphicInvolution.reverseEdge e) = e :=
  @Reasoning.RecoveredStructures.edge_involution_law

-- OWE-4342 · DER-16557 · Empty path on the left of a reversed path
example :
    ∀ {u v : Nat} (p : MSSN.AntimorphicInvolution.Path u v),
      MSSN.AntimorphicInvolution.concatPath (MSSN.AntimorphicInvolution.reversePath (MSSN.AntimorphicInvolution.Path.nil v))
          (MSSN.AntimorphicInvolution.reversePath p) =
        MSSN.AntimorphicInvolution.reversePath p :=
  @Reasoning.RecoveredStructures.path_concatenation_contravariant_nil

-- OWE-4343 · DER-16558 · Reduction sequences from a normal form
example :
    ∀ {α : Type} [DecidableEq α] {R : List (SymbolGame.ConfluenceFlip.Rule α)} {w w' : List α},
      SymbolGame.ConfluenceFlip.IsNF R w → SymbolGame.ConfluenceFlip.StarStep R w w' → w' = w :=
  @Reasoning.RecoveredStructures.starStep_from_nf

-- OWE-4344 · DER-16559 · The two reductions of abc join at the normal form ac
example :
    SymbolGame.ConfluenceFlip.RedexStep SymbolGame.ConfluenceFlip.R_mut SymbolGame.ConfluenceFlip.s 0
      SymbolGame.ConfluenceFlip.r1_mut [SymbolGame.ConfluenceFlip.Symbol.a, SymbolGame.ConfluenceFlip.Symbol.c] :=
  @Reasoning.RecoveredStructures.step_r_mut_branch1

example :
    SymbolGame.ConfluenceFlip.RedexStep SymbolGame.ConfluenceFlip.R_mut SymbolGame.ConfluenceFlip.s 1
      SymbolGame.ConfluenceFlip.r2_mut [SymbolGame.ConfluenceFlip.Symbol.a, SymbolGame.ConfluenceFlip.Symbol.c] :=
  @Reasoning.RecoveredStructures.step_r_mut_branch2

example :
    SymbolGame.ConfluenceFlip.IsNF SymbolGame.ConfluenceFlip.R_mut
      [SymbolGame.ConfluenceFlip.Symbol.a, SymbolGame.ConfluenceFlip.Symbol.c] :=
  @Reasoning.RecoveredStructures.ac_is_nf_mut

example :
    SymbolGame.ConfluenceFlip.Joinable SymbolGame.ConfluenceFlip.R_mut
      [SymbolGame.ConfluenceFlip.Symbol.a, SymbolGame.ConfluenceFlip.Symbol.c]
      [SymbolGame.ConfluenceFlip.Symbol.a, SymbolGame.ConfluenceFlip.Symbol.c] :=
  @Reasoning.RecoveredStructures.confluence_flip_diamond

-- OWE-4345 · DER-16560 · An explicit collision for the modular teaching mixer
example :
    MSSN.Demo3Protocol.hashStep 0 0 0 = MSSN.Demo3Protocol.hashStep 1000000007 0 0 :=
  @Reasoning.RecoveredStructures.toy_hash_has_collision

-- OWE-4346 · DER-16561 · Strict fuel decrease for a valid model step
example :
    ∀ (s1 s2 : MSSN.Demo3Protocol.ExecutionState),
      MSSN.Demo3Protocol.validStepTransition s1 s2 → s2.remainingFuel < s1.remainingFuel :=
  @Reasoning.RecoveredStructures.fuel_strictly_decreases

-- OWE-4347 · DER-16562 · Exact fuel and step-index accounting along a valid trace
example :
    ∀ {first last : MSSN.Demo3Protocol.ExecutionState} {n : Nat},
      MSSN.Demo3Protocol.ValidTrace first n last → last.remainingFuel + n = first.remainingFuel :=
  @Reasoning.RecoveredStructures.trace_fuel_accounting

example :
    ∀ {s_init s_final : MSSN.Demo3Protocol.ExecutionState} {k : Nat},
      MSSN.Demo3Protocol.ValidTrace s_init k s_final → k ≤ s_init.remainingFuel :=
  @Reasoning.RecoveredStructures.execution_bounded_by_fuel

example :
    ∀ {first last : MSSN.Demo3Protocol.ExecutionState} {n : Nat},
      MSSN.Demo3Protocol.ValidTrace first n last → last.stepIndex = first.stepIndex + n :=
  @Reasoning.RecoveredStructures.valid_trace_step_index

example :
    ∀ {first last : MSSN.Demo3Protocol.ExecutionState} {n : Nat},
      first.remainingFuel = 0 → ¬MSSN.Demo3Protocol.ValidTrace first (n + 1) last :=
  @Reasoning.RecoveredStructures.no_step_from_zero_fuel

-- OWE-4348 · DER-16563 · Representative independence of rational division
example :
    ∀ {a a' b b' : ExactRat.Frac}, a.Eqv a' → b.Eqv b' → (a.mul b.inv).Eqv (a'.mul b'.inv) :=
  @Reasoning.RecoveredStructures.exact_rat_div_sound

-- OWE-4349 · DER-16564 · Cross-multiplication and operations on fraction classes
example : ExactRat.Frac.inv ExactRat.Frac.zero = ExactRat.Frac.zero := rfl

example :
    ∀ (a : ExactRat.Frac), a.Eqv a :=
  @Reasoning.RecoveredStructures.eqv_refl

example :
    ∀ {a b : ExactRat.Frac}, a.Eqv b → b.Eqv a :=
  @Reasoning.RecoveredStructures.eqv_symm

example :
    ∀ {a b c : ExactRat.Frac}, a.Eqv b → b.Eqv c → a.Eqv c :=
  @Reasoning.RecoveredStructures.eqv_trans

example :
    ∀ {a a' b b' : ExactRat.Frac}, a.Eqv a' → b.Eqv b' → (a.add b).Eqv (a'.add b') :=
  @Reasoning.RecoveredStructures.add_respects

example :
    ∀ {a a' : ExactRat.Frac}, a.Eqv a' → a.neg.Eqv a'.neg :=
  @Reasoning.RecoveredStructures.neg_respects

example :
    ∀ {a a' b b' : ExactRat.Frac}, a.Eqv a' → b.Eqv b' → (a.mul b).Eqv (a'.mul b') :=
  @Reasoning.RecoveredStructures.mul_respects

example :
    ∀ {a a' : ExactRat.Frac}, a.Eqv a' → a.inv.Eqv a'.inv :=
  @Reasoning.RecoveredStructures.inv_respects

example :
    ∀ {a a' : ExactRat.Frac}, a.Eqv a' → (a.Pos ↔ a'.Pos) :=
  @Reasoning.RecoveredStructures.pos_respects

-- OWE-4350 · DER-16565 · Rational multiplicative inverse at zero and away from zero
example :
    ∀ (x : ExactRat.QN), x ≠ 0 → x * x⁻¹ = 1 :=
  @Reasoning.RecoveredStructures.mul_inv_cancel

example :
    (0 : ExactRat.QN)⁻¹ = 0 :=
  @Reasoning.RecoveredStructures.inv_zero

-- OWE-4351 · DER-16566 · Positive cone and translation-invariant strict order
example :
    ∀ {x y : ExactRat.QN}, x.Pos → y.Pos → (x + y).Pos :=
  @Reasoning.RecoveredStructures.pos_add

example :
    ∀ {x y : ExactRat.QN}, x.Pos → y.Pos → (x * y).Pos :=
  @Reasoning.RecoveredStructures.pos_mul

example :
    ∀ (x : ExactRat.QN), x.Pos ∨ x = 0 ∨ (-x).Pos :=
  @Reasoning.RecoveredStructures.trichotomy

example :
    ∀ (x : ExactRat.QN), ¬(x.Pos ∧ (-x).Pos) :=
  @Reasoning.RecoveredStructures.not_pos_and_pos_neg

example :
    ¬ExactRat.QN.Pos 0 :=
  @Reasoning.RecoveredStructures.not_pos_zero

example :
    ∀ (x : ExactRat.QN), ¬x < x :=
  @Reasoning.RecoveredStructures.lt_irrefl

example :
    ∀ {x y z : ExactRat.QN}, x < y → y < z → x < z :=
  @Reasoning.RecoveredStructures.lt_trans

example :
    ∀ (x y : ExactRat.QN), x < y ∨ x = y ∨ y < x :=
  @Reasoning.RecoveredStructures.lt_trichotomy

example :
    ∀ {x y : ExactRat.QN}, 0 < x → 0 < y → 0 < x * y :=
  @Reasoning.RecoveredStructures.mul_pos

example :
    ∀ (x y z : ExactRat.QN), x + z < y + z ↔ x < y :=
  @Reasoning.RecoveredStructures.add_lt_add_right_iff

example :
    ∀ (x : ExactRat.QN), ¬(x.Pos ∧ x = 0) ∧ ¬(x = 0 ∧ (-x).Pos) ∧ ¬(x.Pos ∧ (-x).Pos) :=
  @Reasoning.RecoveredStructures.cone_exclusive

-- OWE-4352 · DER-16567 · Commutative ring laws on the fraction quotient
example :
    ∀ (x y : ExactRat.QN), x + y = y + x :=
  @Reasoning.RecoveredStructures.add_comm

example :
    ∀ (x y z : ExactRat.QN), x + y + z = x + (y + z) :=
  @Reasoning.RecoveredStructures.add_assoc

example :
    ∀ (x : ExactRat.QN), 0 + x = x :=
  @Reasoning.RecoveredStructures.zero_add

example :
    ∀ (x : ExactRat.QN), x + 0 = x :=
  @Reasoning.RecoveredStructures.add_zero

example :
    ∀ (x : ExactRat.QN), -x + x = 0 :=
  @Reasoning.RecoveredStructures.neg_add_cancel

example :
    ∀ (x : ExactRat.QN), x + -x = 0 :=
  @Reasoning.RecoveredStructures.add_neg_cancel

example :
    ∀ (x y : ExactRat.QN), x * y = y * x :=
  @Reasoning.RecoveredStructures.mul_comm

example :
    ∀ (x y z : ExactRat.QN), x * y * z = x * (y * z) :=
  @Reasoning.RecoveredStructures.mul_assoc

example :
    ∀ (x : ExactRat.QN), 1 * x = x :=
  @Reasoning.RecoveredStructures.one_mul

example :
    ∀ (x : ExactRat.QN), x * 1 = x :=
  @Reasoning.RecoveredStructures.mul_one

example :
    ∀ (x : ExactRat.QN), 0 * x = 0 :=
  @Reasoning.RecoveredStructures.zero_mul

example :
    ∀ (x : ExactRat.QN), x * 0 = 0 :=
  @Reasoning.RecoveredStructures.mul_zero

example :
    ∀ (x y z : ExactRat.QN), x * (y + z) = x * y + x * z :=
  @Reasoning.RecoveredStructures.mul_add

example :
    ∀ (x y z : ExactRat.QN), (x + y) * z = x * z + y * z :=
  @Reasoning.RecoveredStructures.add_mul

example :
    (0 : ExactRat.QN) ≠ 1 :=
  @Reasoning.RecoveredStructures.zero_ne_one

-- OWE-4353 · DER-16568 · Laplace determinants in dimensions one and two
example :
    ∀ (x : ExactRat.QN), ExactRat.det [[x]] = x :=
  @Reasoning.RecoveredStructures.det_one_by_one

example :
    ∀ (a b c d : ExactRat.QN), ExactRat.det [[a, b], [c, d]] = a * d - b * c :=
  @Reasoning.RecoveredStructures.det_two_by_two

-- OWE-4354 · DER-16569 · Absolute-value recursion on an integer list
example :
    OmegaCosmology.SymbolGame.expressivityNorm [] = 0 :=
  @Reasoning.RecoveredStructures.expressivityNorm_nil

example :
    ∀ (x : Int) (xs : List Int),
      OmegaCosmology.SymbolGame.expressivityNorm (x :: xs) = x.natAbs + OmegaCosmology.SymbolGame.expressivityNorm xs :=
  @Reasoning.RecoveredStructures.expressivityNorm_cons

example :
    ∀ (h : List Int), 0 ≤ OmegaCosmology.SymbolGame.expressivityNorm h :=
  @Reasoning.RecoveredStructures.expressivityNorm_nonneg

section
open Reasoning.RecoveredStructures

-- Each declaration above also has a positive check at its registered type.
-- The five altered types below must be rejected by the same declarations.
#check_failure (@deltaCongruentMod_of_setoid_imp :
  ∀ {α : Type u_1} {β : Type u_2} (P : OmegaCore.PrimitiveDifference α β) (S T : Setoid β),
    (∀ a b, T.r a b → S.r a b) → P.DeltaCongruentMod S → P.DeltaCongruentMod T)

#check_failure (@strict_bounded_length :
  ∀ (f : Nat → Nat) (L B : Nat), (∀ i, i < L → f i ≤ B) → L ≤ B + 1)

#check_failure (toy_hash_has_collision :
  MSSN.Demo3Protocol.hashStep 0 0 0 = MSSN.Demo3Protocol.hashStep 1000000008 0 0)

#check_failure (@mul_inv_cancel : ∀ x : ExactRat.QN, x * x⁻¹ = 1)

#check_failure (@det_two_by_two :
  ∀ a b c d : ExactRat.QN, ExactRat.det [[a, b], [c, d]] = a * d + b * c)
end
