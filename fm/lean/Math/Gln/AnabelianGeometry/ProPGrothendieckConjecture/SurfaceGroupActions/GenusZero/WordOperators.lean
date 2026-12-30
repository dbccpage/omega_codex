import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WordsKillLoops
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.DualOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.ExtendedJets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.HomomorphismAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part14

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
variable (X) in
abbrev polyFunctionEnd (N : ℕ) : Type := Module.End ℂ_[p] (evP (X := X) ⊤ N)
variable {N : ℕ}
def polyFunctionTranslation : X.Q →* polyFunctionEnd X N where
  toFun x := (rightTranslationHom₂ x).restrict fun f h => levelLoweringOperators_R0 x N f h
  map_one' := LinearMap.ext fun f => Subtype.ext (LinearMap.congr_fun rightTranslationHom₂.map_one f.1)
  map_mul' x y := LinearMap.ext fun f => Subtype.ext (LinearMap.congr_fun (rightTranslationHom₂.map_mul x y) f.1)
def polyFunctionWordOp (an : LogarithmConvergenceBounds₂) (w : FreeMagma X.E) : polyFunctionEnd X N where
  toFun f := ⟨wd w f, (ev_wd an w).pl ⊤ N f isOpen_univ f.2⟩
  map_add' f g := Subtype.ext ((ev_wd an w).add _ (mem_evS_of_unipotent an isOpen_univ f.2) _ (mem_evS_of_unipotent an isOpen_univ g.2))
  map_smul' c f := Subtype.ext ((ev_wd an w).smul c _ (mem_evS_of_unipotent an isOpen_univ f.2))
def wordCommutatorOp (an : LogarithmConvergenceBounds₂) (w : FreeMagma X.E) : polyFunctionEnd X N →ₗ[ℂ_[p]] polyFunctionEnd X N := LinearMap.mulRight _ (polyFunctionWordOp an w) - LinearMap.mulLeft _ (polyFunctionWordOp an w)
theorem wordCommutatorOp_apply (an : LogarithmConvergenceBounds₂) (w) (U : polyFunctionEnd X N) : wordCommutatorOp an w U = U * polyFunctionWordOp an w - polyFunctionWordOp an w * U := rfl
theorem truncatedEnd_TR (an : LogarithmConvergenceBounds₂) (w) (y x) (f : evP (X := X) ⊤ N) : (wordCommutatorOp an w (polyFunctionTranslation y) f).1 x = wd w (leftTranslationEnd₂ x f) y :=
  sub_eq_of_eq_add' (evOp_apply_mul_eq_translations an (ev_wd an w) f.2 x y)
def polyFunctionEndApply : polyFunctionEnd X N →ₗ[ℂ_[p]] evP (X := X) ⊤ N → X.F := ⟨⟨fun U f => U f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem isClosed_map_polyFunctionEndApply (an : LogarithmConvergenceBounds₂) (S : Submodule ℂ_[p] (polyFunctionEnd X N)) : IsClosed (S.map polyFunctionEndApply : Set (evP (X := X) ⊤ N → X.F)) ∧ ∀ U, polyFunctionEndApply U ∈ S.map polyFunctionEndApply ↔ U ∈ S := by
  have := finiteDimensional_evP (X := X) (V := ⊤) an isOpen_univ N
  have : FiniteDimensional ℂ_[p] (polyFunctionEnd X N) := Module.Finite.linearMap _ _ _ _
  have := Module.Finite.map (p := S) (f := polyFunctionEndApply)
  exact ⟨Submodule.closed_of_finiteDimensional _, fun U => ⟨fun ⟨V, a, b⟩ => (show V = U from LinearMap.ext fun f => Subtype.ext (congrFun b f)) ▸ a, fun a => ⟨_, a, rfl⟩⟩⟩
variable (M : MarkedLineFrame X)
abbrev translationSubOne (c : Fin M.k) : polyFunctionEnd X N := polyFunctionTranslation (M.z (.inl c)) - 1
abbrev translationAugmentationIdeal : Submodule ℂ_[p] (polyFunctionEnd X N) := Submodule.span _ (Set.range (translationSubOne M)) * (Algebra.adjoin ℂ_[p] (Set.range (translationSubOne M))).toSubmodule
theorem exists_frame_map_generator_eq (i) : ∃ c, M.f (M.B.z i) = M.z (.inl c) := ⟨M.e'.symm i, by rw [← M.e'.apply_symm_apply i, (M.gen.1 _).1, M.e'.apply_symm_apply]; rfl⟩
theorem translation_sub_linear_mem_augmentationIdeal (an : LogarithmConvergenceBounds₂) (l : Fin M.k → X.Q → ℂ_[p]) (h1 : ∀ d, Continuous (l d)) (h2 : ∀ d x y, l d (x * y) = l d x + l d y) (h3 : ∀ d c, l d (M.z (.inl c)) = if c = d then 1 else 0) (b) :
    polyFunctionTranslation (M.f b) - 1 - ∑ d, l d (M.f b) • translationSubOne M d ∈ translationAugmentationIdeal (N := N) M ^ 2 := by
  have a : translationAugmentationIdeal (N := N) M ^ 2 ≤ translationAugmentationIdeal M := by
    rw [span_mul_adjoin_pow_eq_augmentationFiltration, ← pow_one (translationAugmentationIdeal M), span_mul_adjoin_pow_eq_augmentationFiltration]; exact augmentationFiltration_le one_le_two
  have s : ∀ (U : polyFunctionEnd X N) (x : Fin M.k → ℂ_[p]), U - ∑ d, x d • translationSubOne M d ∈ translationAugmentationIdeal M ^ 2 → U ∈ translationAugmentationIdeal M := fun U x h => (sub_add_cancel U _ ▸ add_mem (a h) (Submodule.sum_mem _ fun d _ =>
    Submodule.smul_mem _ _ (by rw [← mul_one (translationSubOne M d)]; exact Submodule.mul_mem_mul (Submodule.subset_span ⟨d, rfl⟩) (one_mem (Algebra.adjoin _ _)))) :)
  refine mem_closed_submonoid_of_generators₂ M.B.pro M.B.fr ⟨⟨{b | polyFunctionTranslation (M.f b) - 1 - ∑ d, l d (M.f b) • translationSubOne M d ∈ translationAugmentationIdeal (N := N) M ^ 2}, fun {x y} u v => ?_⟩, ?_⟩ ?_ (fun i => ?_) b
  · have := add_mem (add_mem u v) (pow_two (translationAugmentationIdeal (N := N) M) ▸ Submodule.mul_mem_mul (s _ _ u) (s _ _ v))
    simp only [Set.mem_ofPred_eq, map_mul, h2, add_smul, Finset.sum_add_distrib]
    convert this using 1
    noncomm_ring
  · have : ∀ d, l d 1 = 0 := fun d => by simpa using h2 d 1 1
    simp [this]
  · have := M.con.2.1
    simp only [Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, ← (isClosed_map_polyFunctionEndApply an _).2, map_sub, map_sum, map_smul]
    refine (isClosed_map_polyFunctionEndApply an _).1.preimage (((continuous_pi fun f => continuous_pi fun x => f.2.1.comp ?_).sub continuous_const).sub ?_) <;> fun_prop
  · obtain ⟨c, e⟩ := exists_frame_map_generator_eq M i
    simp [-Function.comp_apply, e, h3]
theorem character_action_pow_div_eq_pow {a} (g : a ∈ X.G) (l : X.Q →* Multiplicative ℤ_[p]) (h : Continuous l) (c) (n : ℕ) :
    l (X.κ (a ^ n) (M.z (.inr c)) / M.z (.inr c)) = l (X.κ a (M.z (.inr c)) / M.z (.inr c)) ^ n := by
  have k : ∀ b, l (X.κ a (M.f b)) = l (M.f b) := mem_closed_subgroup_of_frame_generators ((l.comp ((X.κ a).toMonoidHom.comp M.f)).eqLocus (l.comp M.f))
    (isClosed_eq (h.comp ((X.con.2.2.comp (Continuous.prodMk_right a)).comp M.con.2.1)) (h.comp M.con.2.1)) fun i => by
      obtain ⟨d, rfl⟩ := M.e'.surjective i
      have := eq_mul_inv_of_mul_eq ((M.gen.1 d).2.2 (.ofAdd 1)).symm
      rw [(M.gen.1 d).2.1] at this
      change l (X.κ a (M.f _)) = l (M.f _)
      simp [this, geometric_action_fixes_loop M g]
  induction n with
  | zero => simp
  | succ n i =>
    obtain ⟨b, e⟩ := (M.lop (a ^ n) none).2 c
    have := k b
    rw [e, ← div_eq_mul_inv] at this
    rw [pow_succ (l _), ← i]
    erw [← this]
    simp [pow_succ']
theorem exists_sub_linear_mem_augmentationIdeal_sq (an : LogarithmConvergenceBounds₂) {a} (g : a ∈ X.G) (l : Fin M.k → X.Q →* Multiplicative ℤ_[p]) (h1 : ∀ d, Continuous (l d)) (h3 : ∀ d c, (l d (M.z (.inl c))).toAdd = if c = d then 1 else 0) (c) :
    ∃ U : polyFunctionEnd X N, wordCommutatorOp an (.of a) (polyFunctionTranslation (M.z (.inr c))) = U * polyFunctionTranslation (M.z (.inr c)) ∧ wordCommutatorOp an (.of a) (translationSubOne M c) = U * translationSubOne M c - translationSubOne M c * U ∧
      U - ∑ d, algebraMap ℚ_[p] ℂ_[p] (l d (X.κ a (M.z (.inr c)) / M.z (.inr c))).toAdd • translationSubOne M d ∈ translationAugmentationIdeal M ^ 2 := by
  have i : ∀ U : polyFunctionEnd X N, U * polyFunctionTranslation (M.z (.inr c))⁻¹ * polyFunctionTranslation (M.z (.inr c)) = U := fun U => by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  refine ⟨_, (i _).symm, ?_, ?_⟩
  · have z : wordCommutatorOp (N := N) an (.of a) (polyFunctionTranslation (M.x (some c))) = 0 := LinearMap.ext fun f => Subtype.ext (funext fun x => (truncatedEnd_TR ..).trans (wd_eq_zero_on_loop_of_Ig M _ (w := .of a) g _ _ ⟨_, rfl⟩))
    have e := eq_mul_inv_of_mul_eq ((M.gen.1 c).2.2 (.ofAdd 1)).symm
    rw [(M.gen.1 c).2.1, (M.gen.1 c).1] at e
    have j : polyFunctionTranslation (N := N) (M.z (.inr c)) * polyFunctionTranslation (M.z (.inr c))⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [wordCommutatorOp_apply, sub_eq_zero] at z
    rw [translationSubOne, show M.z (.inl c) = M.z (.inr c) * M.x (some c) * (M.z (.inr c))⁻¹ from e]
    simp only [wordCommutatorOp_apply, map_mul, mul_sub, sub_mul, ← mul_assoc, i, mul_one, one_mul]
    simp only [mul_assoc, j, mul_one]
    rw [← mul_assoc (polyFunctionWordOp _ _) (polyFunctionTranslation (M.x _)), ← z, mul_assoc]
    abel
  · choose b e using fun k : ℕ => (M.lop (a ^ p ^ k) none).2 c
    have x := fun k => Submodule.smul_mem _ ((p : ℂ_[p]) ^ k)⁻¹ (translation_sub_linear_mem_augmentationIdeal (N := N) M an (fun d q => algebraMap ℚ_[p] ℂ_[p] (l d q).toAdd)
      (fun d => (continuous_algebraMap _ _).comp (continuous_subtype_val.comp (continuous_toAdd.comp (h1 d)))) (by simp) (fun d c => by rw [h3]; split_ifs <;> simp) (b k))
    have n : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    refine ((isClosed_map_polyFunctionEndApply an _).2 _).1 ((isClosed_map_polyFunctionEndApply an _).1.mem_of_tendsto (b := atTop) ?_ (.of_forall fun k => ((isClosed_map_polyFunctionEndApply an _).2 _).2 (x k)))
    have y : ∀ k d, l d (M.f (b k)) = _ := fun k d => (congrArg _ ((e k).trans (div_eq_mul_inv _ _).symm)).trans (character_action_pow_div_eq_pow M g _ (h1 d) c _)
    simp only [smul_sub _ (polyFunctionTranslation _ - 1 : polyFunctionEnd X N), map_sub polyFunctionEndApply, y, Finset.smul_sum, smul_smul]
    refine Tendsto.sub (tendsto_pi_nhds.2 fun f => tendsto_pi_nhds.2 fun q => ?_) (by simp [n])
    convert ev_lim an a (mem_evS_of_unipotent an isOpen_univ (levelLoweringOperators_L0 q _ _ (levelLoweringOperators_R0 (M.z (.inr c))⁻¹ _ _ f.2))) (M.z (.inr c)) using 2
    · simp [e, polyFunctionEndApply, polyFunctionTranslation, mul_assoc]
    · exact truncatedEnd_TR ..
theorem eq_zero_of_mem_augmentationIdeal_pow {U : polyFunctionEnd X N} (h : U ∈ translationAugmentationIdeal M ^ N) : U = 0 := by
  have a : ∀ U ∈ Algebra.adjoin ℂ_[p] (Set.range (translationSubOne (N := N) M)), ∀ c (f : evP ⊤ N), IsKilledByIteratedDifferences ⊤ c f.1 → IsKilledByIteratedDifferences ⊤ c (U f).1 := fun U u c => by
    induction u using Algebra.adjoin_induction with
    | mem x u => obtain ⟨d, rfl⟩ := u; exact fun f h => (levelLoweringOperators_mono (levelLoweringOperators_R (M.z (.inl d))) zero_le_one c f h :)
    | algebraMap r => exact fun f h => (evP ⊤ c).smul_mem r h
    | add x y _ _ u v => exact fun f h => (evP ⊤ c).add_mem (u f h) (v f h)
    | mul x y _ _ u v => exact fun f h => u _ (v f h)
  have b : ∀ U ∈ translationAugmentationIdeal (N := N) M, ∀ c (f : evP ⊤ N), IsKilledByIteratedDifferences ⊤ (c + 1) f.1 → IsKilledByIteratedDifferences ⊤ c (U f).1 := fun U u c f h =>
    Submodule.mul_induction_on u (fun x u y v => Submodule.span_induction (by rintro _ ⟨d, rfl⟩; exact Pl_rightTranslation_sub_one (a y v _ f h) _) (evP ⊤ c).zero_mem
      (fun _ _ _ _ => (evP ⊤ c).add_mem) (fun r _ _ => (evP ⊤ c).smul_mem r) u) fun _ _ => (evP ⊤ c).add_mem
  have : ∀ n, ∀ U ∈ translationAugmentationIdeal (N := N) M ^ n, ∀ f : evP ⊤ N, IsKilledByIteratedDifferences ⊤ n f.1 → U f = 0 := fun n U u => by
    induction u using Submodule.pow_induction_on_right' with
    | algebraMap r => exact fun f h => by rw [show f = 0 from Subtype.ext (Pl_top_zero_iff_eq_zero.1 h), map_zero]
    | add x y i _ _ u v => exact fun f h => by rw [LinearMap.add_apply, u f h, v f h, add_zero]
    | mul_mem i x _ v m w => exact fun f h => v _ (b m w _ f h)
  exact LinearMap.ext fun f => this N U h f f.2
theorem lift_translationSubOne_apply (s : FreeAlgebra ℚ_[p] (Fin M.k)) (f : evP ⊤ N) : (FreeAlgebra.lift ℚ_[p] (translationSubOne M) s f).1 =
    rightDifferenceAction X (FreeAlgebra.lift ℚ_[p] (fun d => FreeAlgebra.ι ℚ_[p] (M.e (.inl d))) s) f := by
  induction s using FreeAlgebra.induction generalizing f with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 d => simp only [FreeAlgebra.lift_ι_apply, rightDifferenceAction_i]; rfl
  | mul a b i j => simp [i, j]
  | add a b i j => simp [i, j]
theorem wordOperators_of_analytic (an : LogarithmConvergenceBounds₂) (sa : FramedAlgebraDerivationBrackets) : SZ1 := fun p _ X M => by
  refine ⟨fun w c f _ => eval_word_loop_eq_zero M w c f, fun v w => ?_⟩
  choose a g b n h using fun d : {c // c ≠ M.o} => M.psh d d.2
  choose l h1 h2 using fun d => ProPGroupsOfCurves.exists_padic_character_of_isAbelianizationBasis (p := p) (γ := X.z) (fun A _ _ _ e => X.fr A (.of_card e)) fun i => if i = M.e (.inl d) then 1 else 0
  replace h2 : ∀ d c, (l d (M.z (.inl c))).toAdd = if c = d then 1 else 0 := fun d c => by simp [h2]
  let β : _ →ₙ* ℚ_[p] := FreeMagma.lift fun d => (b d : ℚ_[p])
  have G : ∀ u, HasGeometricLetter₂ (FreeMagma.map a u) ∧ β u ≠ 0 := fun u => by
    induction u using FreeMagma.recOnMul with
    | ih1 d => exact ⟨g d, by simpa [β] using n d⟩
    | ih2 x y i j => exact ⟨.inl i.1, map_mul β x y ▸ mul_ne_zero i.2 j.2⟩
  have k := sa ℂ_[p] (polyFunctionEnd X ((v * w).length + 1)) M.k M.o (translationSubOne M) (fun c => polyFunctionTranslation (M.z (.inr c))) (fun u => wordCommutatorOp an (FreeMagma.map a u)) _ rfl
    (fun d x y => by simp only [wordCommutatorOp_apply]; noncomm_ring) (fun x y => LinearMap.ext fun U => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, wordCommutatorOp_apply, map_mul, show ∀ x y : FreeMagma X.E, polyFunctionWordOp (N := (v * w).length + 1) an (x * y) = polyFunctionWordOp an y * polyFunctionWordOp an x - polyFunctionWordOp an x * polyFunctionWordOp an y from fun _ _ => rfl]
      noncomm_ring) (fun u => algebraMap _ _ (β u)) (by simp) _ (fun _ => Iff.rfl) (fun d c => by
      obtain ⟨U, u1, u2, u3⟩ := exists_sub_linear_mem_augmentationIdeal_sq M an (g d) l h1 h2 c
      refine ⟨U, u1, u2, ?_⟩
      convert u3 using 2
      · rfl
      simp only [show ∀ i, _ = _ from fun i => h d _ (h1 i) c, Function.comp_apply, show ∀ d c, (l d (X.z (M.e (.inl c)))).toAdd = _ from h2, sz1]
      have q : ∀ e, algebraMap ℚ_[p] ℂ_[p] (b d) • FreeAlgebra.lift ℂ_[p] (translationSubOne (N := (v * w).length + 1) M) (.ι _ e) =
        ∑ i, algebraMap ℚ_[p] ℂ_[p] (b d * if e = i then 1 else 0 : ℤ_[p]) • translationSubOne M i := fun e => by
          rw [Finset.sum_eq_single e (fun i _ n => by rw [if_neg n.symm, mul_zero]; exact smul_eq_zero_of_left (map_zero _) _) (by simp), if_pos rfl, mul_one, FreeAlgebra.lift_ι_apply]
      split_ifs
      exacts [q _, q _, (smul_eq_zero_of_right _ (map_zero _)).trans (Finset.sum_eq_zero fun _ _ => smul_eq_zero_of_left (map_zero _) _).symm]) (v * w)
  refine ⟨_, .single ⟨FreeMagma.map a (v * w), .inl ⟨(G v).1, (G w).1⟩⟩ 1, Sum.elim 0 (fun c => β (v * w) • FreeAlgebra.lift ℚ_[p] (fun d => FreeAlgebra.ι ℚ_[p] (M.e (.inl d)))
    (sz1 M.o (v * w) c)) ∘ M.e.symm, (G (v * w)).2, Sy_iff_ev_eq_rightDifferenceAction.2 fun f r i => ?_, by simp⟩
  rw [show (v * w).length - 1 + 2 = (v * w).length + 1 by have := (v * w).length_pos; omega] at r
  change f ∈ evP _ _ at r
  obtain ⟨i, rfl⟩ := M.e.surjective i
  have t := truncatedEnd_TR an (FreeMagma.map a (v * w)) (M.z i) 1 ⟨f, r⟩
  rw [show leftTranslationEnd₂ 1 f = f from funext fun y => congrArg f (one_mul y)] at t
  rw [ev, Finsupp.sum_single_index (by exact zero_smul _ _), one_smul]
  refine t.symm.trans ?_
  obtain ⟨U, u1, u2, u3⟩ := k (i.elim id id)
  obtain ⟨s1, s2⟩ := genusZero_SH_holds ℚ_[p] M.k M.o (v * w) (i.elim id id)
  obtain rfl := sub_eq_zero.1 (eq_zero_of_mem_augmentationIdeal_pow M u3)
  rw [← s2 ℂ_[p]] at u1 u2
  have A := Submodule.mem_map_of_mem (f := (FreeAlgebra.lift ℚ_[p] fun d => FreeAlgebra.ι ℚ_[p] (M.e (.inl d))).toLinearMap) s1
  rw [Submodule.map_pow, Submodule.map_span] at A
  replace A := levelLoweringOperators_A (X := X) (pow_le_pow_left' (Submodule.span_mono (by rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨M.e (.inl d), by simp⟩)) _ A)
  have z := fun x => levelLoweringOperators_kill (levelLoweringOperators_mul A (levelLoweringOperators_R x) le_rfl) r
  rcases i with c | c <;> dsimp only [Sum.elim_inl, Sum.elim_inr, id] at u1 u2 A z
  · have := levelLoweringOperators_kill (levelLoweringOperators_mul (levelLoweringOperators_R (M.z (.inl c))) A (add_comm _ _).le) r
    rw [map_sub, wordCommutatorOp_apply an _ 1, mul_one, one_mul, sub_self, sub_zero] at u2
    erw [u2]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, LinearMap.smul_apply, LinearMap.sub_apply (_ * _), Module.End.mul_apply]
    rw [show translationSubOne M _ _ = 0 from Subtype.ext ((congrArg (rightTranslationHom₂ (M.z (.inl c)) - 1 :) (lift_translationSubOne_apply M _ ⟨f, r⟩)).trans this), show FreeAlgebra.lift ℚ_[p] (translationSubOne M) _ (translationSubOne M c ⟨f, r⟩) = 0 from Subtype.ext ((lift_translationSubOne_apply ..).trans (z _)), sub_self, smul_zero, Function.comp_apply, M.e.symm_apply_apply]
    exact (congrFun (LinearMap.congr_fun (map_zero (rightDifferenceAction X)) f) 1).symm
  · erw [u1]
    have := z (M.z (.inr c))
    rw [mul_sub, mul_one, LinearMap.sub_apply, sub_eq_zero] at this
    simp only [smul_mul_assoc, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_smul, lift_translationSubOne_apply]
    erw [this]
    simp [-map_mul, -smul_eq_mul]
end ProPGrothendieck.SurfaceGroupOuterActions.K
