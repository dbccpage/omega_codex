import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.TwistDiagonalScaling
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FullContainment

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
open MumfordTateTateForms.LU (JGr)
open JetTheory (FunOf)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {j : ℕ} {R σ : Type} [CommRing R] [Fintype σ] {ν : ExponentialSizeIndexSets c.b} {X Y : ∀ j, Set (c.LevelRowIndex j)} {w : c.S.X (P v)}
  {N μ : ℕ → ℕ} {r : ∀ j, σ → c.LevelRowIndex j} {i a x : ℕ}
theorem fixed_of_pattern_invariant (Mo : More v) (p : ∀ u : ∀ j, (c.AffineMapsAtLevel j)ˣ, (∀ j, Pat (X j) (Y j) (u j).1.a ∧ (u j).1.b = 0) → c.S.ren (fun j => c.π j (u j)⁻¹) w = w)
    (q : ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (u : ∀ j, c.LevelAffineMap j (o.𝔞 j)), IsQuasiIsomorphism₂ (o.on (M := P v) fun j => tq v j (u j)) → (∀ j, Pat (X j) (Y j) (u j).a ∧ (u j).b = 0) →
      c.S.op (o.on (M := P v) fun j => tq v j (u j)) (c.S.cp 1 w) = c.S.cp 1 w) : Fxd (ν := ν) X Y (c.S.cp 1 (ind c.S w)) := fun h t z => by
  obtain ⟨O, f, e⟩ := Mo.one
  have u := fun j => (z j).2.1.map (Aff.lin (C := c.toRc.Co j))
  have b := (operator_laws.cp_iso _).1.injective ((e (fun j => .lin (t j)) w (.of_forall u)).2.symm.trans (q O (fun j => Aff.map (f j).toRingHom (.lin (t j)))
    (Mo.unit O _ (.of_forall fun j => (u j).map _)) fun j => ⟨(z j).2.map (f j).toRingHom, Matrix.map_zero _ (map_zero _)⟩))
  have a := op_ind (fun j => .lin (h j)) (quasiInvertible_of_isUnit (ι := P v) (θ := fun j => tq v j (.lin (t j))) (.of_forall fun j => isUnit_affineActionMatrix (u j))) w
  rw [p (fun j => PeriodBoundGradedLattices.unitOrOne₂ (.lin (h j))) (fun j => by rw [coe_toUnit_of_isUnit ((z j).1.1.map _)]; exact ⟨(z j).1, rfl⟩), b] at a
  exact (operator_on_copy_one (quasiInvertible_of_isUnit (ι := FrameProductIndex v) (θ := fun j => pq v (h j) (t j)) (.of_forall fun j => isUnit_shear_matrix_of_isUnit _ (z j).2.1)) _).trans (congrArg _ a)
theorem pattern_row_eq_single {Z Z' : Set (c.LevelRowIndex j)} {t : LevelMatrix₂ c j R} (p : Pat Zᶜ Z' t) {y} (m : y ∈ Z) : t y = Pi.single y 1 := funext fun y' => by
  have := not_not.1 (mt (p.2 y y') fun q => q.1 m)
  rw [Matrix.sub_apply, sub_eq_zero] at this
  rw [this, one_apply, Pi.single_apply]; exact if_congr eq_comm rfl rfl
theorem pattern_mem_of_ne_zero {Z : Set (c.LevelRowIndex j)} {t : LevelMatrix₂ c j R} (p : Pat Z Z t) {y y'} (m : y ∈ Z) (q : t y y' ≠ 0) : y' ∈ Z := by_contra fun z => z (p.2 y y' (by
  rwa [Matrix.sub_apply, one_apply_ne fun e => z (by rw [← e]; exact m), sub_zero])).2
theorem tens_tw {C : Type} {T : Mx g R} {u : R} {y : c.LevelRowIndex j} (h : Lt.Has ⟨0, a, x⟩ y.1) : (tens (C := C) T u).a y = Pi.single y (u ^ a) := by
  have e : ∀ r : LetterRow g δ, Lt.Has ⟨0, a, x⟩ r → r.1 = fun _ => none := fun r h => funext fun s => by simpa using h.2 s
  funext r'
  by_cases q : r' = y
  · simp [q, tens, Aff.lin, e _ h, show (y.1.2 : ℕ) = a from h.1]
  · rw [Pi.single_eq_of_ne q]
    exact by_contra fun n => have h' := (tens_ne n).2.1 h
      q (Prod.ext (Prod.ext ((e _ h').trans (e _ h).symm) (Fin.ext (h'.1.trans h.1.symm))) (tens_ne (y := ⟨0, 0, 0⟩) n).1.symm)
theorem pattern_twist {C : Type} {T : Mx g R} {u u' : R} (p : IsUnit (tens (J := c.J j) (δ := δ) (C := C) T u).a) (q : u ^ δ * u' = 1) :
    Pat (Set.range (ra c (p1 g δ 0 δ x) j))ᶜ Set.univ ((tens (C := C) T u).a * diagonalScalingOn Set.univ u') := ⟨p.mul (pattern_diagonalScalingOn _ (mul_eq_one_comm.1 q)).1, fun y y' z => ⟨by
  rintro ⟨α, rfl⟩
  refine z ?_
  rw [Matrix.sub_apply, diagonalScalingOn_univ, Matrix.mul_smul, mul_one, Matrix.smul_apply, tens_tw (x := 0) α.2, one_apply, Pi.single_apply]
  by_cases e : y' = ra c (p1 g δ 0 δ x) j α
  · rw [if_pos e, if_pos e.symm, smul_eq_mul, mul_comm, q, sub_self]
  · rw [if_neg e, if_neg (Ne.symm e), _root_.smul_zero, sub_self], trivial⟩⟩
variable (H : c.Regs) (I : c.WindowInRange v) (Mo : More v)
include H I Mo
theorem fixed_off {ν' B} (z : Inj r) : Fxd (ν := ν) (fun j => (Set.range (r j))ᶜ) Y (c.S.cp 1 (ind c.S (km v N ν' r B 1))) :=
  fixed_of_pattern_invariant Mo (fun u p => (cellPoint_fixed_of_identity_rows H I z).1 u (.of_forall fun j α => ⟨pattern_row_eq_single (p j).1 ⟨α, rfl⟩, congrFun (p j).2 _⟩))
    fun o u q p => (cellPoint_fixed_of_identity_rows H I z).2 o u q (.of_forall fun j α => ⟨pattern_row_eq_single (p j).1 ⟨α, rfl⟩, congrFun (p j).2 _⟩)
theorem fixed_full (d : IsPowerInCellRange (c := c) N) (z : Inj r) {B} (hB : ∀ α, B α) :
    Fxd (ν := ν) (fun j => Set.range (r j)) (fun j => Set.range (r j)) (c.S.cp 1 (ind c.S (km v N (fun _ => 1) r B 1))) := by
  have s : c.Sm' (rw' r B 1) 0 := small_of_bounded_function sl_one z (.of_forall fun _ _ => ⟨fun _ _ _ => rfl, fun _ => by simp⟩)
  rw [km, xm, xa_shift H I s (small_rows_atomShift sl_one z) cell_variable_property (.of_forall fun j α ω ω' e => by simpa [ce] using congrFun e α)]
  refine fixed_of_pattern_invariant Mo (fun u p => ?_) fun o u q p => xa_op q (fun t l =>
    (H.hon v I _ t l _ _ s).2.span o _ q ((sl_one (c := c)).2.mono fun j b α => ⟨fun y => (b _ y).trans_eq (by simp [Rc.LP]), by rw [(p j).2, vecMul_zero], ?_⟩)) small_cell₂
  · have f : ∀ᶠ j in c.UU, FunOf (ce N (fun _ => 1) r 1 j ∘ (c.π j (u j)).1) (ce N (fun _ => 1) r 1 j) :=
      (d.and (pos_N d)).mono fun j ⟨d, o⟩ ω ω' e => funext fun α => by
        haveI : NeZero (N j) := ⟨o.ne'⟩
        obtain ⟨ξ, e₁⟩ := coordinateVector_unit_action_eq_mulVec_add j (u j) ω
        obtain ⟨ξ', e₂⟩ := coordinateVector_unit_action_eq_mulVec_add j (u j) ω'
        have e := congrFun e
        simp only [Function.comp, ce, transformedResidue_one, e₁, e₂, Pi.one_apply, Nat.div_one, ← val_cast d, (ZMod.val_injective _).eq_iff] at e ⊢
        simp only [(p j).2, zero_mulVec, add_zero, mulVec, dotProduct, map_sum, map_mul]
        exact Finset.sum_congr rfl fun y _ => (_root_.em _).elim (fun z : (u j).1.a _ y = 0 => by simp [z]) fun z => let ⟨γ, w⟩ := pattern_mem_of_ne_zero (p j).1 ⟨α, rfl⟩ z; w ▸ congrArg _ (e γ)
    have w := rename_boxSum_of_small H I s s (small_cell₂ (N := N) (ν := fun _ => 1) (ρ := r) (h := 1)) u (.of_forall fun _ => rfl)
    have e := ren_pt (S := c.K.S) (ι := P v) (small_cell₂ (N := N) (ν := fun _ => 1) (ρ := r) (h := 1)) fun j => (c.π j (u j))⁻¹
    exact w.trans (congrArg (· ⊞₂ _) (eq_of_le ((parts_lemma124 small_cell₂ f).symm.trans (coneInner_comm _ _)).le (((c.K.S.rename_iso _).nrm_eq _).symm.trans (congrArg nrm e)).le))
  · rw [row_one, single_one_vecMul, pi_eq_sum_univ' (row _ _)]
    refine Submodule.sum_mem _ fun y _ => ?_
    by_cases z : y ∈ Set.range (r j)
    · obtain ⟨γ, rfl⟩ := z
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨γ, hB γ⟩, rfl, row_one _ _⟩)
    · rw [row, not_not.1 (mt ((p j).1.2 _ y) fun q => z q.2), _root_.zero_smul]; exact zero_mem _
variable {e : BoxSides c.b c.V} {s M : ℕ → ℕ} {y : CarrierSpace v e} (hC : 2 * c.h ≤ c.C) (T : Thin v e s) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam))
include hC T
omit H Mo in
theorem mem_family_const (w) : Fam e (cn c.S e w : CarrierSpace v e) := let ⟨Ψ, _⟩ := full_ex' (T.good hC I); (c.bk.into _ _ _ (c.bk.const Ψ _ (T.good hC I))).1
omit H Mo in
theorem mem_lowPart_of_mem (m : w ∈ K₁ v) : cn c.S e w ∈ Lo s e := have B := c.heightBound_admissible (s * c.τ ^ 3)
  ⟨mem_family_const I hC T w, c.g.hK.cp_mem _ _ _ _ B _ (c.g.hK.cp_mem _ _ _ _ B _ (ind_iso.2 _ B w (Rc.boundedElements_mono 1 ((T.ge I).mono fun j a =>
    (Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ a.2.2).trans a.2.1) (Nat.pow_le_pow_right a.2.2 (show 2 ≤ 3 by omega))).trans_eq (one_mul _).symm) _ m)))⟩
include L
theorem twist_carrier_property (d : IsPowerInCellRange (c := c) N) (q : w = k1 v N μ 0 δ x True ∨ w = k1 v N 1 i a x True) (m : w ∈ K₁ v) (C : Car s M w y) (α : At (c := c) s M) :
    ScalingRelation y (cn c.S e w) α := by
  refine ⟨C.1, mem_lowPart_of_mem I hC T m, ?_⟩
  obtain ⟨b, t, B, F, z⟩ := exF hC I T L α
  have J := jets hC
  rw [C.2 α, At.pl]
  rcases q with rfl | rfl
  · have f := fixed_copy_of_fixed_by_shears (z := α.z) (o := α.o) (Y := LetterSubset c) (h := θa c * sN false (LetterSubset c)) (t := aΩ c α.z * sR false (LetterSubset c)) α.E
      (fixed_off (N := N) (ν' := fun _ => μ) (B := fun _ => True) H I Mo (inj (p1_inj (i := 0) (a := δ) (x := x))))
    have u := fun j σ => IsUnit.of_mul_eq_one _ (F.b j σ)
    have p : Tame α.et (ρ v α.o (θa c * sN false (LetterSubset c)) (aΩ c α.z * sR false (LetterSubset c))) :=
      ((F.sc false (LetterSubset c)).mul (F.tw (θa c) F.B F.a)).congr (.of_forall fun j => (ρ_mul J (u j) isUnit_twist_scaling).symm)
    rw [cn, z _ _ (c.bk.const α.Ψ _ (T.good hC I)), f.2 F.S.1]
    refine (congrArg _ (f.1 p (.of_forall fun j => ⟨fun σ => pattern_twist (u j σ) (χd_mul true σ),
      pattern_twist (.of_mul_eq_one _ (F.a j).1) (by rw [← map_pow]; exact C_mul_C_not_eq_one true)⟩)).symm).trans ?_
    rw [← (α.E.act_mul _ _ (F.sc _ _) p).2, addCommGroup₂ α.E ((F.sc _ _).mul p) (t' := ρ v α.o (θa c) (aΩ c α.z)) (.of_forall fun j => ?_)]
    rw [← ρ_mul J (fun σ => (u j σ).mul (isUnit_twist_scaling σ)) isUnit_twist_scaling, mul_assoc, mul_assoc, show sN false (LetterSubset c) * sN true (LetterSubset c) = 1 from funext₂ fun j σ => diagonalScalingOn_mul_eq_one _ (χd_mul false σ),
      show sR false (LetterSubset c) * sR true (LetterSubset c) = 1 from funext fun j => diagonalScalingOn_mul_eq_one _ (C_mul_C_not_eq_one false), mul_one, mul_one]
  · have k := con_full (i := i) (a := a) (x := x) H I Mo d
    have ij := inj (c := c) (p1_inj (g := g) (δ := δ) (i := i) (a := a) (x := x))
    have o := fun X : ∀ j, Set (c.LevelRowIndex j) => Eventually.of_forall (f := c.UU) fun j => And.intro (fun σ => pattern_diagonalScalingOn (X j) (χd_mul (c := c) (j := j) true σ)) (pattern_diagonalScalingOn (X j) (C_mul_C_not_eq_one (n := n) (δ := δ) true))
    rw [(carrier_of_mem_of_forall_index hC I T L _ m k.1 k.2).2 α, At.pl, ← addCommGroup₂ α.E ((F.sc true fun j => (Set.range (ra c (p1 g δ i a x) j))ᶜ).mul (F.sc true fun j => Set.range (ra c (p1 g δ i a x) j)))
      (.of_forall fun j => ?_), (α.E.act_mul _ _ (F.sc _ _) (F.sc _ _)).2, (fixed_copy_of_fixed_by_shears (z := α.z) α.E (fixed_full H I Mo d ij fun _ => trivial)).1 (F.sc _ _) (o _),
      (fixed_copy_of_fixed_by_shears (z := α.z) α.E (fixed_off H I Mo ij)).1 (F.sc _ _) (o _)]
    rw [← ρ_mul J isUnit_twist_scaling isUnit_twist_scaling]
    congr 1
    · exact funext₂ fun _ _ => diagonalScalingOn_mul_compl _ _
    · exact funext fun _ => diagonalScalingOn_mul_compl _ _

end TranscendenceDegreeOne.E.Ca
