import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FreeGeneratorsBelowMarks

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters)
open ProPGrothendieck.SurfaceGroupOuterActions.B (freeAlgebra_span_pow_induction exists_eq_X_pow_mul_of_coeff_eq map_freeAlgebra_lift_matrix constantCoeffAlgHom powerSeriesVariable)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X) {n : Type} [Fintype n] [DecidableEq n] {α : X.Q →* Matrix n n (PS p Unit)}
abbrev FramedMarkedGroup.markedHandleElement (c : Fin (M.N.n + 1)) (j : HandleIndex M.N.g) : X.Q := (M.ζ c)⁻¹ * M.a j * M.ζ c
variable (α) in
def markKillingDerivations : Submodule (PS p Unit) ((X.Q → Matrix n n (PS p Unit)) × (Fin (M.N.n + 1) → HandleIndex M.N.g → Matrix n n (PS p Unit))) where
  carrier := {x | IsFamilyDerivation α x.1 ∧ (∀ c, x.1 (M.x c) = 0) ∧ ∀ c j, x.1 (M.markedHandleElement c j) = powerSeriesVariable p • x.2 c j}
  zero_mem' := ⟨(derivationsAlongRep₂ α).zero_mem, by simp⟩
  add_mem' a b := ⟨(derivationsAlongRep₂ α).add_mem a.1 b.1, by simp [a.2.1, a.2.2, b.2.1, b.2.2]⟩
  smul_mem' r _ a := ⟨(derivationsAlongRep₂ α).smul_mem r a.1, by simp [a.2.1, a.2.2, smul_comm r]⟩
variable (f : IsIntegralFamily₂ α) (hq : α.comp M.q = α) {Y : HandleIndex M.N.g → Matrix n n ℂ_[p]} (hY : ∀ j, α (M.a j) = 1 + powerSeriesVariable p • (Y j).map PowerSeries.C)
include hq
theorem map_freeGeneratorBelowMark_and_frame_eq_one : (∀ c, α (M.freeGeneratorBelowMark c) = 1) ∧ ∀ c, α (M.ζ c) = 1 := by
  have e := fun i => (DFunLike.congr_fun hq (X.z i)).symm.trans (congrArg α (M.gen.2.2.2 i))
  exact ⟨fun c => (e _).trans (by simp), Fin.cases (by rw [frame_conjugator_zero, map_one]) fun c => by rw [zeta_succ_eq_generator]; exact (e _).trans (by simp)⟩
theorem map_markedHandleElement (c j) : α (M.markedHandleElement c j) = α (M.a j) := by
  have := congrArg α (show M.ζ c * M.markedHandleElement c j = M.a j * M.ζ c by simp [mul_assoc])
  rwa [map_mul, map_mul α (M.a j), (map_freeGeneratorBelowMark_and_frame_eq_one M hq).2, one_mul, mul_one] at this
theorem De_freeGenerator_eq_mark {D} (d : IsFamilyDerivation α D) (c) : D (M.freeGeneratorBelowMark c) = D (M.x c.succ) := by
  have a := congrArg α (zeta_succ_mul_mark_eq M c)
  have b := congrArg D (zeta_succ_mul_mark_eq M c)
  simp only [map_mul, map_freeGeneratorBelowMark_and_frame_eq_one M hq, one_mul] at a
  simp only [d.2, a, map_freeGeneratorBelowMark_and_frame_eq_one M hq, one_mul, mul_one] at b
  exact (add_left_cancel (b.trans (add_comm _ _))).symm
include hY
theorem De_markedHandleElement_eq {D} (d : IsFamilyDerivation α D) (c j) : D (M.markedHandleElement c j) = D (M.a j) + powerSeriesVariable p • ⁅-D (M.ζ c), (Y j).map PowerSeries.C⁆ := by
  have := congrArg D (show M.ζ c * M.markedHandleElement c j = M.a j * M.ζ c by simp [mul_assoc])
  rw [d.2, d.2 (M.a j), map_markedHandleElement M hq, (map_freeGeneratorBelowMark_and_frame_eq_one M hq).2, one_mul, mul_one, hY, ← eq_sub_iff_add_eq'] at this
  rw [this, Ring.lie_def]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, smul_sub, smul_neg]; abel
include f
theorem exists_eq_one_add_t_smul (q) : ∃ y, α q = 1 + powerSeriesVariable p • y := by
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have : (α q).map (constantCoeffAlgHom p) = 1 := mem_closed_submonoid_of_generators₂ X.pro X.fr (MonoidHom.mker ((constantCoeffAlgHom p).mapMatrix.toMonoidHom.comp α))
    (isClosed_singleton.preimage (continuous_matrix fun k l => (f k l 0).1))
    (forall_frame_index_of_cases M (fun j => show (α (M.a j)).map (constantCoeffAlgHom p) = 1 by ext; simp [hY, t0, one_apply, apply_ite (constantCoeffAlgHom p)]) (fun c => show (constantCoeffAlgHom p).mapMatrix (α _) = 1 by rw [(map_freeGeneratorBelowMark_and_frame_eq_one M hq).1, map_one])
      fun c => show (constantCoeffAlgHom p).mapMatrix (α _) = 1 by rw [← zeta_succ_eq_generator, (map_freeGeneratorBelowMark_and_frame_eq_one M hq).2, map_one]) q
  choose y hy using fun k l => (PowerSeries.X_dvd_iff (φ := (α q - 1) k l)).2 (show constantCoeffAlgHom p _ = 0 by
    rw [Matrix.sub_apply, map_sub, show constantCoeffAlgHom p (α q k l) = _ from congrFun (congrFun this k) l]; simp [one_apply, apply_ite (constantCoeffAlgHom p)])
  exact ⟨of y, sub_eq_iff_eq_add'.1 (Matrix.ext hy)⟩
theorem leading_term_commutator_sum_eq_zero {D} (d : IsFamilyDerivation α D) (z : ∀ c, D (M.x c) = 0) {ξ : _ → _} (e : ∀ j, D (M.a j) = powerSeriesVariable p • ξ j) : mu Y (fun j => (ξ j).map (constantCoeffAlgHom p)) + mu (fun j => (ξ j).map (constantCoeffAlgHom p)) Y = 0 := by
  obtain ⟨S, a⟩ := derivation_prod_eq_sq_smul (exists_eq_one_add_t_smul M f hq hY) d.2 _ _ fun i => exists_derivation_commutator_eq_sq_smul (exists_eq_one_add_t_smul M f hq hY) d.2 (hY (.inl i)) (hY (.inr i)) (e _) (e _)
  have b : D (List.ofFn M.freeGeneratorBelowMark).prod = 0 := List.prod_induction (D · = 0) (fun a b u v => by rw [d.2, u, v]; simp) (derivation_map_one d) (List.forall_mem_ofFn_iff.2 fun c => (De_freeGenerator_eq_mark M hq d c).trans (z _))
  rw [(familyDerivation_eq_zero_iff_of_mul_eq_one d (commutator_prod_mul_freeGeneratorBelowMark_eq_one M)).2 (by rw [d.2, b, z]; simp), eq_comm, smul_eq_zero_iff_right (pow_ne_zero 2 PowerSeries.X_ne_zero)] at a
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have c : ∀ j, (constantCoeffAlgHom p).mapMatrix ((Y j).map PowerSeries.C) = Y j := fun j => Matrix.ext fun _ _ => PowerSeries.constantCoeff_C _
  have := congrArg (constantCoeffAlgHom p).mapMatrix a
  rw [map_add, show (constantCoeffAlgHom p).mapMatrix (powerSeriesVariable p • S) = 0 by ext; simp [t0], add_zero] at this
  simp only [map_sum, map_add, map_sub, map_mul, c, map_zero] at this
  rw [mu, mu, ← Finset.sum_add_distrib]; exact this
theorem exists_leading_term_markedHandleElement {w m s} (h : M.CappedLeadingTerms w m s) (c j) : ∃ η : Matrix n n (PS p Unit), cw (ev w) α (M.markedHandleElement c j) = powerSeriesVariable p ^ (m + 1) • η ∧ η.map (constantCoeffAlgHom p) = FreeAlgebra.lift ℚ_[p] Y (s c j) := by
  have top : ∀ (L : PS p Unit →ₗ[ℚ_[p]] ℂ_[p]) (_ : ∀ a, L (powerSeriesVariable p ^ (m + 2) * a) = 0) k l (_ : Continuous fun q => L (α q k l)),
      ev w (fun q => L (α q k l)) (M.markedHandleElement c j) = L (powerSeriesVariable p ^ (m + 1) * FreeAlgebra.lift ℚ_[p] (fun j => (Y j).map PowerSeries.C) (s c j) k l) := fun L hL k l ct => by
    have e : ∀ s : List X.Q, ∃ P : Matrix n n (PS p Unit), ∀ y, IteratedDifference₂ s (fun q => L (α q k l)) y = L (powerSeriesVariable p ^ s.length * (P * α y) k l) := fun s => by
      induction s with
      | nil => exact ⟨1, fun y => by simp [IteratedDifference₂]⟩
      | cons a s j =>
        obtain ⟨P, j⟩ := j; obtain ⟨u, b⟩ := exists_eq_one_add_t_smul M f hq hY a
        refine ⟨P * u, fun y => ?_⟩
        simp only [IteratedDifference₂, j, map_mul, b, add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, add_sub_cancel_left, List.length_cons, pow_succ, mul_assoc]
    have := (h c j).2 _ ⟨ct, fun s u _ => funext fun y => by obtain ⟨P, j⟩ := e s; rw [j, u, hL]; rfl⟩
    rw [show (fun q => L (α q k l)) ∘ M.q = fun q => L (α q k l) from funext fun q => congrArg (fun x : Matrix n n _ => L (x k l)) (DFunLike.congr_fun hq q)] at this
    have a : ∀ x : MonoidAlgebra ℚ_[p] X.Q, (x.coeff.sum fun q c => c • L (α q k l)) = L (MonoidAlgebra.lift ℚ_[p] _ _ α x k l) := fun x => by
      simp [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply]
    rw [this, a, ← smul_eq_mul, ← Matrix.smul_apply]
    refine congrArg (fun M : Matrix n n _ => L (M k l)) ?_
    refine freeAlgebra_span_pow_induction (P := fun c x => MonoidAlgebra.lift ℚ_[p] _ _ α (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (M.a k) - 1)) x) = powerSeriesVariable p ^ c • FreeAlgebra.lift ℚ_[p] (fun j => (Y j).map PowerSeries.C) x)
      (by simp only [map_one, pow_zero, one_smul]) (fun _ => by simp only [map_zero, smul_zero]) (fun c x y a b => by simp only [map_add, a, b, smul_add])
      (fun c a x b => by simp only [map_smul, b, smul_comm a]) (fun c k x b => ?_) (h c j).1
    simp only [map_mul, b, FreeAlgebra.lift_ι_apply, map_sub, MonoidAlgebra.lift_of, map_one, hY, add_sub_cancel_left, smul_mul_smul_comm, pow_succ']
  choose U u v using fun k l => exists_eq_X_pow_mul_of_coeff_eq (f := cw (ev w) α (M.markedHandleElement c j) k l) (m := m + 1) fun i hi =>
    top ((PowerSeries.coeff i).restrictScalars ℚ_[p]) (fun a => PowerSeries.X_pow_dvd_iff.1 ⟨_, rfl⟩ i hi) k l (f k l (.single () i)).1
  refine ⟨of U, Matrix.ext u, .trans (Matrix.ext v) ((map_freeAlgebra_lift_matrix (constantCoeffAlgHom p) _ _).trans ?_)⟩
  exact congrArg (FreeAlgebra.lift ℚ_[p] · _) (funext fun j => Matrix.ext fun _ _ => PowerSeries.constantCoeff_C _)
theorem exists_eq_add_t_pow_smul [Nonempty n] (sc : ScalarCommutantNonzeroTrace Y) {W : Submodule (PS p Unit) _} (hW : ∀ l ∈ ClosedSurfaceCharacters p M.x, l.comp M.f = 1 → (fun y => zC p (l y).toAdd • α y) ∈ W) (m : ℕ) {D η} (d : (D, powerSeriesVariable p ^ m • η) ∈ markKillingDerivations M α) :
    ∃ E ∈ W, ∃ D', (D', η) ∈ markKillingDerivations M α ∧ D = E + powerSeriesVariable p ^ m • D' := by
  obtain ⟨d, z, e⟩ := d
  dsimp only at d z e
  have inj : ∀ k : ℕ, Function.Injective fun x : Matrix n n (PS p Unit) => powerSeriesVariable p ^ k • x := fun k => smul_right_injective _ (pow_ne_zero k PowerSeries.X_ne_zero)
  have a : ∀ j, D (M.a j) = powerSeriesVariable p • powerSeriesVariable p ^ m • η 0 j := fun j => by simpa [FramedMarkedGroup.markedHandleElement, frame_conjugator_zero] using e 0 j
  choose s V hs using fun c : Fin M.N.n => exists_eq_scalar_add_X_pow_smul sc.1 m (U := D (M.ζ c.succ)) fun j => ⟨η 0 j - η c.succ j, inj 1 (by
    have := De_markedHandleElement_eq M hq hY d c.succ j
    rw [e, a, neg_lie, smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq'] at this
    simp only [pow_one, smul_sub, ← this, Pi.smul_apply, add_sub_cancel_right])⟩
  choose l l1 l2 l3 l4 using fun c => exists_hom_killing_marks_of_values M 0 (Pi.single c 1)
  obtain ⟨D', d', u, v, w⟩ := exists_isFamilyDerivation_of_values M f (fun j => powerSeriesVariable p • η 0 j) 0 V
  have k : ∀ y, (∀ c, l c y = 1) → (∑ c, s c • fun y => zC p (l c y).toAdd • α y) y = 0 := fun y h => by simp [h]
  have la : ∀ c i, l c (X.z (M.e (.inl i))) = 1 := fun c i => frame_map_generator_eq M i ▸ DFunLike.congr_fun (l4 c rfl) _
  have o : D = (∑ c, s c • fun y => zC p (l c y).toAdd • α y) + powerSeriesVariable p ^ m • D' :=
    De_ext_of_eq_on_free_generators M f d ((derivationsAlongRep₂ α).add_mem (sum_mem fun c _ => (derivationsAlongRep₂ α).smul_mem _ (De_character_smul f (l1 c).1)) ((derivationsAlongRep₂ α).smul_mem _ d'))
      (fun j => by rw [Pi.add_apply, k _ fun _ => la _ _, a, Pi.smul_apply, u, zero_add, smul_comm])
      (fun j => by rw [Pi.add_apply, k _ fun _ => la _ _, De_freeGenerator_eq_mark M hq d, z, Pi.smul_apply, v]; simp)
      fun c => by simp [hs, w, l3, map_freeGeneratorBelowMark_and_frame_eq_one M hq, Pi.single_apply, apply_ite (zC p)]
  refine ⟨_, sum_mem fun c _ => W.smul_mem _ (hW _ (l1 c) (l4 c rfl)), D', ⟨d', fun c => inj m ?_, fun c j => inj m ?_⟩, o⟩
  · have := congrFun o (M.x c)
    rw [Pi.add_apply, k _ fun _ => (l1 _).2 _, z, zero_add] at this
    exact this.symm.trans (smul_zero _).symm
  · have := congrFun o (M.markedHandleElement c j)
    rw [Pi.add_apply, k _ fun _ => by simp [la], e, zero_add] at this
    exact this.symm.trans (smul_comm (powerSeriesVariable p) (powerSeriesVariable p ^ m) (η c j))
omit hq hY in
theorem markKillingDerivations_fg [Nonempty n] : (markKillingDerivations M α).FG :=
  have : IsNoetherianRing (PS p Unit) := inferInstanceAs (IsNoetherianRing (PowerSeries ℂ_[p]))
  Module.Finite.iff_fg.1 (.of_injective (((LinearMap.funLeft _ _ X.z).prodMap .id) ∘ₗ (markKillingDerivations M α).subtype) fun a b e =>
    Subtype.ext (Prod.ext (De_ext_of_eq_on_generators f a.2.1 b.2.1 (congrFun (congrArg Prod.fst e))) (congrArg Prod.snd e :)))
omit f hq hY
theorem markedLeadingTerms_of_input (si : SymbolsDifferByInnerDerivations) : MarkedLeadingTerms₂ := by
  intro p _ X M n _ _ _ α Y 𝒵 𝒲 b f hq hY cy hz D d z
  change ∀ j, α (M.a j) = 1 + powerSeriesVariable p • (Y j).map PowerSeries.C at hY
  generalize hS : Submodule.span (PS p Unit) (_ : Set (X.Q → Matrix n n (PS p Unit))) = S
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have t1 : powerSeriesVariable p ≠ 0 := PowerSeries.X_ne_zero
  have t2 : ∀ a, constantCoeffAlgHom p (PowerSeries.C a) = a := PowerSeries.constantCoeff_C
  have hs : ∀ l ∈ ClosedSurfaceCharacters p M.x, b ∨ l.comp M.f = 1 → (fun y => zC p (l y).toAdd • α y) ∈ submoduleSaturation S := fun l u v => ⟨1, one_ne_zero, hS ▸ Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨l, u, v, rfl⟩))⟩
  have dv := @exists_eq_add_t_pow_smul _ _ _ M _ _ _ _ f hq _ hY _ cy.1 _ fun l u v => hs l u (.inr v)
  let W := (submoduleSaturation S).comap (LinearMap.fst (PS p Unit) _ (Fin (M.N.n + 1) → HandleIndex M.N.g → Matrix n n (PS p Unit)))
  have key : markKillingDerivations M α ≤ W := Submodule.le_of_le_smul_of_le_jacobson_bot (I := .span {powerSeriesVariable p}) (markKillingDerivations_fg M f)
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.span_singleton_le_iff_mem]; exact fun u => by simpa [t0] using u.map (constantCoeffAlgHom p)) fun ⟨D, η⟩ x => by
    have a : ∀ j, D (M.a j) = powerSeriesVariable p • η 0 j := fun j => by simpa [FramedMarkedGroup.markedHandleElement, frame_conjugator_zero] using x.2.2 0 j
    have m := cy.2 _ (fun c => (-D (M.ζ c)).map (constantCoeffAlgHom p)) (leading_term_commutator_sum_eq_zero M f hq hY x.1 x.2.1 a) (by rw [frame_conjugator_zero, derivation_map_one (D := D) x.1]; ext; simp)
    rw [show (fun c j => (η 0 j).map (constantCoeffAlgHom p) + ⁅(-D (M.ζ c)).map (constantCoeffAlgHom p), Y j⁆) = fun c j => (η c j).map (constantCoeffAlgHom p) from funext₂ fun c j => by
      rw [smul_right_injective _ t1 (show powerSeriesVariable p • η c j = powerSeriesVariable p • _ from (x.2.2 c j).symm.trans ((De_markedHandleElement_eq M hq hY (D := D) x.1 c j).trans (by rw [a, ← smul_add])))]
      ext; simp [Ring.lie_def, mul_apply, t2]] at m
    obtain ⟨⟨E, θ⟩, ⟨y1, y2⟩, y3⟩ : ∃ y ∈ markKillingDerivations M α ⊓ W, (fun c j => (y.2 c j).map (constantCoeffAlgHom p)) = fun c j => (η c j).map (constantCoeffAlgHom p) := by
      generalize (fun c j => (η c j).map (constantCoeffAlgHom p)) = T at m
      induction m using Submodule.span_induction with
      | zero => exact ⟨0, zero_mem _, by ext; simp⟩
      | add _ _ _ _ u v => obtain ⟨y, u, rfl⟩ := u; obtain ⟨y', v, rfl⟩ := v; exact ⟨_, add_mem u v, by ext; simp⟩
      | smul r _ _ u => obtain ⟨y, u, rfl⟩ := u; exact ⟨_, Submodule.smul_mem _ (PowerSeries.C r) u, by ext; simp [t2]⟩
      | mem T u =>
        obtain ⟨u, v⟩ | ⟨s, u, rfl⟩ := u
        · choose s v using v
          choose l l1 l2 l3 using fun j => exists_hom_killing_marks_of_values M (Pi.single j 1) 0
          refine ⟨∑ j, (PowerSeries.C (s j) : PS p Unit) • (powerSeriesVariable p • fun y => zC p (l j y).toAdd • α y, fun c i => zC p (l j (M.markedHandleElement c i)).toAdd • α (M.markedHandleElement c i)), sum_mem fun j _ => Submodule.smul_mem _ _
            ⟨⟨(derivationsAlongRep₂ α).smul_mem _ (De_character_smul f (l1 j).1), fun c => by simp [(l1 j).2], fun _ _ => rfl⟩, (submoduleSaturation S).smul_mem _ (hs _ (l1 j) (.inl u))⟩, funext₂ fun c i => ?_⟩
          simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, map_markedHandleElement M hq, show ∀ j, l j (M.markedHandleElement c i) = l j (M.a i) by simp, l2, v,
            Pi.single_apply, apply_ite (zC p), map_one, map_zero, ite_smul, smul_ite, zero_smul, smul_zero, one_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          ext; simp [hY, t0, t2, one_apply, diagonal, apply_ite (constantCoeffAlgHom p)]
        obtain ⟨m, w, u, v⟩ := hz s u
        choose θ v1 v2 using exists_leading_term_markedHandleElement M f hq hY v
        obtain ⟨E, e, D', d', o⟩ := dv m (D := cw (ev w) α) (η := θ) ⟨(isFamilyDerivation_word_and_kills_marks M si f w).1, (isFamilyDerivation_word_and_kills_marks M si f w).2, fun c j => (v1 c j).trans (by rw [pow_succ', mul_smul]; rfl)⟩
        obtain ⟨r, r0, k⟩ := sub_mem (show cw (ev w) α ∈ submoduleSaturation S from ⟨1, one_ne_zero, hS ▸ Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨w, u, rfl⟩))⟩) e
        rw [o, add_sub_cancel_left, ← mul_smul] at k
        exact ⟨_, ⟨d', _, mul_ne_zero r0 (pow_ne_zero m t1), k⟩, funext₂ v2⟩
    choose μ hμ using fun c j k l => (PowerSeries.X_dvd_iff (φ := (η - θ) c j k l)).2 ((map_sub (constantCoeffAlgHom p) _ _).trans (sub_eq_zero.2 (congrFun₂ (congrFun₂ y3 c j) k l).symm))
    obtain ⟨F, e, D', d', o⟩ := dv 1 (D := D - E) (η := fun c j => of (μ c j)) (by
      rw [pow_one, show (powerSeriesVariable p • fun c j => of (μ c j)) = η - θ from funext₂ fun c j => (Matrix.ext (hμ c j)).symm]; exact sub_mem x y1)
    rw [← sub_add_cancel (D, η) (powerSeriesVariable p • (D', fun c j => of (μ c j)))]
    refine Submodule.add_mem_sup (show D - powerSeriesVariable p • D' ∈ submoduleSaturation S from ?_) (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) d')
    rw [sub_eq_iff_eq_add.1 o, pow_one, add_right_comm, add_sub_cancel_right]; exact add_mem e y2
  obtain ⟨s, s0, k⟩ := @key (powerSeriesVariable p • D, fun c j => D (M.markedHandleElement c j)) ⟨(derivationsAlongRep₂ α).smul_mem _ d, fun c => by simp [z], fun _ _ => rfl⟩
  exact ⟨_, mul_ne_zero s0 t1, by rw [mul_smul]; exact k⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
