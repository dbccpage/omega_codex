import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.FiniteLocalHeckeRing
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace AdelicMatrixBounds
open ArithmeticGroupCohomology ArithmeticGroupCohomology.SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]

def EntriesValuationLe₃ (w : Pl F) (P : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (r : WithZero (Multiplicative ℤ)) : Prop :=
  ∀ a b, Valued.v (AutomorphicRepresentationsGL.ev w (P a b)) ≤ r
theorem EntriesValuationLe₃.mono {w : Pl F} {P : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {r s : WithZero (Multiplicative ℤ)}
    (h : EntriesValuationLe₃ w P r) (e : r ≤ s) : EntriesValuationLe₃ w P s := fun a b => (h a b).trans e
theorem EntriesValuationLe₃.mul {w : Pl F} {P Q : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {r s : WithZero (Multiplicative ℤ)}
    (h : EntriesValuationLe₃ w P r) (h' : EntriesValuationLe₃ w Q s) : EntriesValuationLe₃ w (P * Q) (r * s) := by
  intro a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul] <;> exact mul_le_mul' (h _ _) (h' _ _)
theorem EntriesValuationLe₃.add {w : Pl F} {P Q : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {r : WithZero (Multiplicative ℤ)}
    (h : EntriesValuationLe₃ w P r) (h' : EntriesValuationLe₃ w Q r) : EntriesValuationLe₃ w (P + Q) r := by
  intro a b
  rw [Matrix.add_apply, map_add]
  exact Valuation.map_add_le _ (h _ _) (h' _ _)
theorem EntriesValuationLe₃.sub {w : Pl F} {P Q : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {r : WithZero (Multiplicative ℤ)}
    (h : EntriesValuationLe₃ w P r) (h' : EntriesValuationLe₃ w Q r) : EntriesValuationLe₃ w (P - Q) r := by
  intro a b
  rw [Matrix.sub_apply, map_sub]
  exact Valuation.map_sub_le _ (h _ _) (h' _ _)
theorem bd_one (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ (X : Finset (Pl F)) (E : ℕ),
    (∀ w, Valued.v (AutomorphicRepresentationsGL.ev w x) ≤ WithZero.exp (E : ℤ)) ∧ ∀ w, w ∉ X → Valued.v (AutomorphicRepresentationsGL.ev w x) ≤ 1 := by
  have hx : Set.Finite {w : Pl F | ¬ Valued.v (AutomorphicRepresentationsGL.ev w x) ≤ 1} := by
    have := x.2
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun w hw => ?_
    exact fun h => hw (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F w |>.1 h)
  refine ⟨hx.toFinset, hx.toFinset.sup fun w => (WithZero.log (Valued.v (AutomorphicRepresentationsGL.ev w x))).toNat, fun w => ?_,
    fun w hw => ?_⟩
  · by_cases h : w ∈ hx.toFinset
    · by_cases h0 : Valued.v (AutomorphicRepresentationsGL.ev w x) = 0
      · rw [h0]; exact zero_le
      · have h1 : (WithZero.log (Valued.v (AutomorphicRepresentationsGL.ev w x))).toNat ≤
            hx.toFinset.sup fun w => (WithZero.log (Valued.v (AutomorphicRepresentationsGL.ev w x))).toNat :=
          Finset.le_sup (f := fun w => (WithZero.log (Valued.v (AutomorphicRepresentationsGL.ev w x))).toNat) h
        calc Valued.v (AutomorphicRepresentationsGL.ev w x) = WithZero.exp (WithZero.log (Valued.v (AutomorphicRepresentationsGL.ev w x))) := (WithZero.exp_log h0).symm
          _ ≤ _ := WithZero.exp_le_exp.2 (by omega)
    · have h1 : Valued.v (AutomorphicRepresentationsGL.ev w x) ≤ 1 := by simpa using h
      refine h1.trans ?_
      have := WithZero.exp_le_exp.2 (Int.natCast_nonneg (hx.toFinset.sup fun w => (WithZero.log (Valued.v (AutomorphicRepresentationsGL.ev w x))).toNat))
      simpa using this
  · simpa using hw
theorem bd_mat (P : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : ∃ (X : Finset (Pl F)) (E : ℕ),
    (∀ w, EntriesValuationLe₃ w P (WithZero.exp (E : ℤ))) ∧ ∀ w, w ∉ X → EntriesValuationLe₃ w P 1 := by
  choose X E h1 h2 using fun q : Fin 2 × Fin 2 => bd_one (P q.1 q.2)
  refine ⟨Finset.univ.biUnion X, Finset.univ.sup E, fun w a b => (h1 (a, b) w).trans ?_, fun w hw a b => ?_⟩
  · rw [WithZero.exp_le_exp]
    exact_mod_cast Finset.le_sup (f := E) (Finset.mem_univ (a, b))
  · exact h2 (a, b) w fun h => hw (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, h⟩)
end AdelicMatrixBounds
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace AdelicMatrixBounds
open ArithmeticGroupCohomology ArithmeticGroupCohomology.SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]
variable [IsCMField F]
theorem cP_cP₂ (w : Pl F) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem v_star' (w : Pl F) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : Valued.v (AutomorphicRepresentationsGL.ev (cP w) (star x)) = Valued.v (AutomorphicRepresentationsGL.ev w x) :=
  (UnitaryLift.cA F).val x w
theorem v_star (w : Pl F) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (cP w) x) := by
  have key : ∀ u, cP u = w → Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev u x) := by
    rintro u rfl; exact v_star' u x
  exact key _ (cP_cP₂ w)
theorem EntriesValuationLe₃.conj {w : Pl F} {P : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {r : WithZero (Multiplicative ℤ)}
    (h : EntriesValuationLe₃ (cP w) P r) : EntriesValuationLe₃ w Pᴴ r := by
  intro a b
  rw [Matrix.conjTranspose_apply, v_star]; exact h b a
theorem star_alg (a : F) : star (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star a) := (UnitaryLift.cA F).ext a
theorem ev_alg (w : Pl F) (a : F) : AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = (a : Fv w) := rfl
theorem map_conj (c : Matrix (Fin 2) (Fin 2) F) :
    (c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ = cᴴ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  refine Matrix.ext fun a b => ?_
  exact star_alg (c b a)
theorem conjTranspose_tmat_eq_neg (M : GLa F 2) {c : Matrix (Fin 2) (Fin 2) F} (h : cᴴ = -c) : (inverseCongruenceMatrix M c)ᴴ = -inverseCongruenceMatrix M c := by
  unfold inverseCongruenceMatrix
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, map_conj, h,
    Matrix.map_neg _ (map_neg _)]
  simp [Matrix.mul_assoc]
theorem valued_tmw_cP_swap_of_skew (M : GLa F 2) {c : Matrix (Fin 2) (Fin 2) F} (h : cᴴ = -c) (w : Pl F) (a b : Fin 2) :
    Valued.v (localTMatrix (cP w) M c a b) = Valued.v (localTMatrix w M c b a) := by
  have e : inverseCongruenceMatrix M c a b = -star (inverseCongruenceMatrix M c b a) := by
    have := congrFun (congrFun (conjTranspose_tmat_eq_neg M h) a) b
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
    rw [this, neg_neg]
  show Valued.v (AutomorphicRepresentationsGL.ev (cP w) (inverseCongruenceMatrix M c a b)) = Valued.v (AutomorphicRepresentationsGL.ev w (inverseCongruenceMatrix M c b a))
  rw [e, map_neg, Valuation.map_neg, v_star']
theorem map_eq_mul_tmat_mul_conjTranspose (M : GLa F 2) (c : Matrix (Fin 2) (Fin 2) F) :
    c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = M.val * inverseCongruenceMatrix M c * M.valᴴ := by
  have h1 : M.val * (M⁻¹).val = 1 := by simp
  have h2 : ((M⁻¹).val)ᴴ * M.valᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  unfold inverseCongruenceMatrix
  calc c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (M.val * (M⁻¹).val) * c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * (((M⁻¹).val)ᴴ * M.valᴴ) := by
        rw [h1, h2]; simp
    _ = _ := by simp only [Matrix.mul_assoc]
structure IntegralityBoundData (M : GLa F 2) (S X : Finset (Pl F)) (E : ℕ) : Prop where
  stable : ∀ w ∈ X, cP w ∈ X
  sub : S ⊆ X
  bM : ∀ w, EntriesValuationLe₃ w M.val (WithZero.exp (E : ℤ))
  bA : ∀ w, EntriesValuationLe₃ w (M⁻¹).val (WithZero.exp (E : ℤ))
  bH : ∀ w : Pl F, Valued.v (AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) 2⁻¹)) ≤ WithZero.exp (E : ℤ)
  iM : ∀ w, w ∉ X → EntriesValuationLe₃ w M.val 1
  iA : ∀ w, w ∉ X → EntriesValuationLe₃ w (M⁻¹).val 1
  iH : ∀ w : Pl F, w ∉ X → Valued.v (AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) 2⁻¹)) ≤ 1
theorem bd_ex (M : GLa F 2) (S : Finset (Pl F)) : ∃ X E, IntegralityBoundData M S X E := by
  obtain ⟨X1, E1, h1, h1'⟩ := bd_mat M.val
  obtain ⟨X2, E2, h2, h2'⟩ := bd_mat (M⁻¹).val
  obtain ⟨X3, E3, h3, h3'⟩ := bd_one (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) 2⁻¹)
  have mono : ∀ e : ℕ, e ≤ E1 + E2 + E3 → WithZero.exp (e : ℤ) ≤ WithZero.exp ((E1 + E2 + E3 : ℕ) : ℤ) :=
    fun e he => WithZero.exp_le_exp.2 (by exact_mod_cast he)
  refine ⟨(X1 ∪ X2 ∪ X3 ∪ S) ∪ (X1 ∪ X2 ∪ X3 ∪ S).image cP, E1 + E2 + E3, ?_⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w => (h1 w).mono (mono _ (by omega)),
    fun w => (h2 w).mono (mono _ (by omega)), fun w => (h3 w).trans (mono _ (by omega)), fun w hw => h1' w ?_,
    fun w hw => h2' w ?_, fun w hw => h3' w ?_⟩
  · rcases Finset.mem_union.1 hw with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      rw [cP_cP₂]; exact Finset.mem_union_left _ hu
  · simp [hw]
  all_goals
    intro h
    apply hw
    simp [h]
theorem IntegralityBoundData.iMH {M : GLa F 2} {S X : Finset (Pl F)} {E : ℕ} (h : IntegralityBoundData M S X E) {w : Pl F} (hw : w ∉ X) :
    cP w ∉ X := fun e => hw (by simpa [cP_cP₂] using h.stable _ e)
theorem skewLatticeGroup_bound {M : GLa F 2} {S X : Finset (Pl F)} {E : ℕ} (h : IntegralityBoundData M S X E)
    {c : Matrix (Fin 2) (Fin 2) F} (hc : ∀ w a b, Valued.v (localTMatrix w M c a b) ≤ 1) (a b : Fin 2) (w : Pl F) :
    Valued.v (c a b : Fv w) ≤ WithZero.exp (if w ∈ X then ((E + E : ℕ) : ℤ) else 0) := by
  have hT : EntriesValuationLe₃ w (inverseCongruenceMatrix M c) 1 := hc w
  by_cases hw : w ∈ X
  · have := (((h.bM w).mul hT).mul ((h.bM (cP w)).conj)) a b
    rw [← map_eq_mul_tmat_mul_conjTranspose] at this
    rw [if_pos hw]
    refine this.trans (le_of_eq ?_)
    rw [mul_one, ← WithZero.exp_add]; push_cast; rfl
  · have := (((h.iM w hw).mul hT).mul ((h.iM _ (h.iMH hw)).conj)) a b
    rw [← map_eq_mul_tmat_mul_conjTranspose] at this
    rw [if_neg hw]
    exact this.trans (by simp)
theorem skewLatticeGroup_fg {k : ℕ} (wl : Fin (k + 1) → Pl F) (M : GLa F 2)
    (U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv (wl 0)))) : AddGroup.FG (skewLatticeGroup wl M U₀) := by
  obtain ⟨X, E, h⟩ := bd_ex M ∅
  obtain ⟨s, hs⟩ := ArithmeticGroupCohomology.fractional_finitelyGenerated_holds F (fun w => if w ∈ X then ((E + E : ℕ) : ℤ) else 0)
    (X.finite_toSet.subset fun w hw => by
      by_contra e
      exact hw (if_neg e))
  have hmem : ∀ c : skewLatticeGroup wl M U₀, ∀ a b, c.1 a b ∈ AddSubgroup.closure (s : Set F) := fun c a b =>
    hs _ (skewLatticeGroup_bound h c.2.2.1 a b)
  have hfg : AddGroup.FG (AddSubgroup.closure (s : Set F)) :=
    (AddGroup.fg_iff_addSubgroup_fg _).2 ⟨s, rfl⟩
  have hfin : Module.Finite ℤ (AddSubgroup.closure (s : Set F)) := Module.Finite.iff_addGroup_fg.2 hfg
  let f : skewLatticeGroup wl M U₀ →+ (Fin 2 → Fin 2 → AddSubgroup.closure (s : Set F)) :=
    { toFun := fun c a b => ⟨c.1 a b, hmem c a b⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective f.toIntLinearMap := fun c c' e => by
    refine Subtype.ext (Matrix.ext fun a b => ?_)
    exact congrArg Subtype.val (congrFun (congrFun e a) b)
  exact Module.Finite.iff_addGroup_fg.1 (Module.Finite.of_injective f.toIntLinearMap hinj)
end AdelicMatrixBounds
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace AdelicMatrixBounds
open ArithmeticGroupCohomology ArithmeticGroupCohomology.SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]
theorem v_l_off {w : Pl F} {l : ℕ} (h : (l : 𝓞 F) ∉ w.asIdeal) : Valued.v (l : Fv w) = 1 := by
  have e := w.valuedAdicCompletion_eq_valuation (K := F) (l : 𝓞 F)
  have e2 : w.valuation F (algebraMap (𝓞 F) F (l : 𝓞 F)) = w.intValuation (l : 𝓞 F) := w.valuation_of_algebraMap _
  have e3 := IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.2 h
  have e4 := e.trans (e2.trans e3)
  simpa using e4
variable [IsCMField F]
section
variable {k l m : ℕ} {wl : Fin (k + 1) → Pl F} {M : GLa F 2} {U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv (wl 0)))}
  {κ₀ : Matrix (Fin 2) (Fin 2) (Fv (wl 0)) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))}
  {ρ : ∀ i, localIntegerSubring₂ (wl i) →+* ZMod (l ^ m)}
theorem int_of_mem {c : Matrix (Fin 2) (Fin 2) F} (h : c ∈ skewLatticeGroup wl M U₀) (w : Pl F) :
    EntriesInSubring₂ (localIntegerSubring₂ w) (localTMatrix w M c) := fun a b => mem_localIntegerSubring₂.2 (h.2.1 w a b)
theorem kap_add (hL : LocalCoordinateData (wl 0) l m U₀ κ₀) {c c' : Matrix (Fin 2) (Fin 2) F} (h : c ∈ skewLatticeGroup wl M U₀)
    (h' : c' ∈ skewLatticeGroup wl M U₀) : coordinateReductionTuple wl ρ κ₀ M (c + c') = coordinateReductionTuple wl ρ κ₀ M c + coordinateReductionTuple wl ρ κ₀ M c' := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [coordinateReductionTuple, if_true, Pi.add_apply]
    rw [localTMatrix_add]
    exact hL.add _ h.2.2 _ h'.2.2
  · simp only [coordinateReductionTuple, if_neg hi, Pi.add_apply]
    rw [localTMatrix_add]
    exact reduceMatrix_add _ (int_of_mem h _) (int_of_mem h' _)
theorem kap_zero (hL : LocalCoordinateData (wl 0) l m U₀ κ₀) : coordinateReductionTuple wl ρ κ₀ M 0 = 0 := by
  have h := kap_add (ρ := ρ) hL (skewLatticeGroup wl M U₀).zero_mem (skewLatticeGroup wl M U₀).zero_mem
  rw [add_zero] at h
  exact left_eq_add.1 h
theorem kap_nsmul (hL : LocalCoordinateData (wl 0) l m U₀ κ₀) {c : Matrix (Fin 2) (Fin 2) F} (h : c ∈ skewLatticeGroup wl M U₀) (n : ℕ) :
    coordinateReductionTuple wl ρ κ₀ M (n • c) = n • coordinateReductionTuple wl ρ κ₀ M c := by
  induction n with
  | zero => simpa using kap_zero hL
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, kap_add hL ((skewLatticeGroup wl M U₀).nsmul_mem h n) h, ih]
theorem kap_ker_of (hL : LocalCoordinateData (wl 0) l m U₀ κ₀) {h : Matrix (Fin 2) (Fin 2) F} (hh : h ∈ skewLatticeGroup wl M U₀) :
    coordinateReductionTuple wl ρ κ₀ M ((l ^ m : ℕ) • h) = 0 := by
  rw [kap_nsmul hL hh]
  funext i
  refine Matrix.ext fun a b => ?_
  simp [nsmul_eq_mul]
theorem tmw_map_nsmul (w : Pl F) (M : GLa F 2) (c : Matrix (Fin 2) (Fin 2) F) (n : ℕ) :
    localTMatrix w M (n • c) = n • localTMatrix w M c := by
  induction n with
  | zero => simpa using localTMatrix_zero w M
  | succ n ih => rw [succ_nsmul, succ_nsmul, localTMatrix_add, ih]
theorem kap_small (hL : LocalCoordinateData (wl 0) l m U₀ κ₀)
    (hlv : Valued.v (l : Fv (wl 0)) = WithZero.exp (-1 : ℤ))
    (hρ : ∀ i (x : localIntegerSubring₂ (wl i)), ρ i x = 0 ↔ Valued.v x.1 ≤ WithZero.exp (-(m : ℤ)))
    {c : Matrix (Fin 2) (Fin 2) F} (hc : c ∈ skewLatticeGroup wl M U₀) (h0 : coordinateReductionTuple wl ρ κ₀ M c = 0) (i : Fin (k + 1)) (a b : Fin 2) :
    Valued.v (localTMatrix (wl i) M c a b) ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases hi : i = 0
  · subst hi
    have h1 : κ₀ (localTMatrix (wl 0) M c) = 0 := by simpa [coordinateReductionTuple] using congrFun h0 0
    have h2 := hL.int _ ((hL.ker _ hc.2.2).1 h1) a b
    have e : Valued.v ((l : Fv (wl 0)) ^ m) = WithZero.exp (-(m : ℤ)) := by
      rw [map_pow, hlv, ← WithZero.exp_nsmul]; simp
    have hne : Valued.v ((l : Fv (wl 0)) ^ m) ≠ 0 := by rw [e]; exact WithZero.exp_ne_zero
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀] at h2
    rw [← e]
    exact (inv_mul_le_one₀ (zero_lt_iff.2 hne)).1 h2
  · have h1 : rM _ (ρ i) (localTMatrix (wl i) M c) = 0 := by simpa [coordinateReductionTuple, hi] using congrFun h0 i
    have h2 : rM _ (ρ i) (localTMatrix (wl i) M c) a b = 0 := by rw [h1]; rfl
    rw [reduceMatrix_apply (ρ i) (int_of_mem hc _)] at h2
    exact (hρ i ⟨_, int_of_mem hc _ a b⟩).1 h2
theorem kap_ker (hl : l.Prime) (hdeg : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w ∧ cP w ≠ w)
    (hall : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (wl i))
    (hwl0 : (l : 𝓞 F) ∈ (wl 0).asIdeal)
    (hρ : ∀ i (x : localIntegerSubring₂ (wl i)), ρ i x = 0 ↔ Valued.v x.1 ≤ WithZero.exp (-(m : ℤ)))
    (hL : LocalCoordinateData (wl 0) l m U₀ κ₀) {c : Matrix (Fin 2) (Fin 2) F} (hc : c ∈ skewLatticeGroup wl M U₀)
    (h0 : coordinateReductionTuple wl ρ κ₀ M c = 0) : ∃ h ∈ skewLatticeGroup wl M U₀, c = (l ^ m : ℕ) • h := by
  have hNF : ((l ^ m : ℕ) : F) ≠ 0 := by exact_mod_cast (pow_pos hl.pos m).ne'
  obtain ⟨h, hh⟩ : ∃ h, h = ((l ^ m : ℕ) : F)⁻¹ • c := ⟨_, rfl⟩
  have hc_eq : c = (l ^ m : ℕ) • h := by
    refine Matrix.ext fun a b => ?_
    simp only [hh, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [mul_inv_cancel_left₀ hNF]
  have hent : ∀ w a b, localTMatrix w M c a b = ((l ^ m : ℕ) : Fv w) * localTMatrix w M h a b := fun w a b => by
    have := congrFun (congrFun (tmw_map_nsmul w M h (l ^ m)) a) b
    rw [← hc_eq] at this
    rw [this, Matrix.smul_apply, nsmul_eq_mul]
  have hsk : hᴴ = -h := by
    rw [hh, conjTranspose_smul, hc.1, smul_neg]
    simp
  have hlw : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Valued.v ((l ^ m : ℕ) : Fv w) = WithZero.exp (-(m : ℤ)) :=
    fun w hw => by
      rw [Nat.cast_pow, map_pow, (hdeg w hw).1.2.2, ← WithZero.exp_nsmul]; simp
  have hsm := kap_small hL (hdeg _ hwl0).1.2.2 hρ hc h0
  have hint : ∀ w a b, Valued.v (localTMatrix w M h a b) ≤ 1 := fun w a b => by
    by_cases hw : (l : 𝓞 F) ∈ w.asIdeal
    · have hs : Valued.v (localTMatrix w M c a b) ≤ WithZero.exp (-(m : ℤ)) := by
        obtain ⟨i, e | e⟩ := hall w hw
        · subst e; exact hsm i a b
        · subst e; rw [valued_tmw_cP_swap_of_skew M hc.1]; exact hsm i b a
      rw [hent, map_mul, hlw w hw] at hs
      exact le_of_mul_le_mul_left (a := WithZero.exp (-(m : ℤ))) (by rw [mul_one]; exact hs) (zero_lt_iff.2 WithZero.exp_ne_zero)
    · have := hc.2.1 w a b
      rw [hent, map_mul, Nat.cast_pow, map_pow, v_l_off hw, one_pow, one_mul] at this
      exact this
  refine ⟨h, ⟨hsk, hint, ?_⟩, hc_eq⟩
  have h1 : κ₀ (localTMatrix (wl 0) M c) = 0 := by simpa [coordinateReductionTuple] using congrFun h0 0
  have h2 := (hL.ker _ hc.2.2).1 h1
  have hne : (l : Fv (wl 0)) ^ m ≠ 0 := fun e => by
    have := hlw _ hwl0
    rw [Nat.cast_pow, e, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have h3 : ((l : Fv (wl 0)) ^ m)⁻¹ • localTMatrix (wl 0) M c = localTMatrix (wl 0) M h := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.smul_apply, hent, smul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hne]
  rwa [h3] at h2
end
end AdelicMatrixBounds
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace AdelicMatrixBounds
open ArithmeticGroupCohomology ArithmeticGroupCohomology.SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]
variable [IsCMField F]
theorem EntriesValuationLe₃.smul {w : Pl F} {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {P : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {r s : WithZero (Multiplicative ℤ)}
    (hx : Valued.v (AutomorphicRepresentationsGL.ev w x) ≤ r) (h : EntriesValuationLe₃ w P s) : EntriesValuationLe₃ w (x • P) (r * s) := by
  intro a b
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_mul]
  exact mul_le_mul' hx (h a b)
theorem approxT {M : GLa F 2} {Y X : Finset (Pl F)} {E : ℕ} (h : IntegralityBoundData M Y X E) {T₀ : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
    (hsk : T₀ᴴ = -T₀) (hT : ∀ w, EntriesValuationLe₃ w T₀ 1) (p : ℕ) :
    ∃ c : Matrix (Fin 2) (Fin 2) F, cᴴ = -c ∧ (∀ w a b, Valued.v (localTMatrix w M c a b) ≤ 1) ∧
      ∃ Sm : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F), inverseCongruenceMatrix M c = T₀ + Sm ∧ ∀ w ∈ X, EntriesValuationLe₃ w Sm (WithZero.exp (-(p : ℤ))) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = M.val * T₀ * M.valᴴ := ⟨_, rfl⟩
  have hsk₀ : c₀ᴴ = -c₀ := by
    rw [hc₀, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hsk]
    simp [Matrix.mul_assoc]
  have hback : (M⁻¹).val * c₀ * ((M⁻¹).val)ᴴ = T₀ := by
    have h1 : (M⁻¹).val * M.val = 1 := by simp
    have h2 : M.valᴴ * ((M⁻¹).val)ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
    calc (M⁻¹).val * c₀ * ((M⁻¹).val)ᴴ = ((M⁻¹).val * M.val) * T₀ * (M.valᴴ * ((M⁻¹).val)ᴴ) := by
          rw [hc₀]; simp only [Matrix.mul_assoc]
      _ = T₀ := by rw [h1, h2]; simp
  choose d hd1 hd2 using fun a b => ArithmeticGroupCohomology.additiveStrongApproximation_holds F X (fun w => AutomorphicRepresentationsGL.ev w (c₀ a b)) (p + 3 * E)
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin 2) (Fin 2) F, D = Matrix.of d := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ Dp, Dp = D.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := ⟨_, rfl⟩
  obtain ⟨Hh, hHh⟩ : ∃ Hh, Hh = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) 2⁻¹ := ⟨_, rfl⟩
  have hH2 : Hh * 2 = 1 := by
    rw [hHh]
    have : (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) 2 := (map_ofNat _ 2).symm
    rw [this, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin 2) (Fin 2) F, c = (2⁻¹ : F) • (D - Dᴴ) := ⟨_, rfl⟩
  have hskc : cᴴ = -c := by
    rw [hc, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, star_inv₀, star_ofNat, ← neg_sub D, smul_neg]
  have hcm : c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = Hh • (Dp - Dpᴴ) := by
    rw [hDp, map_conj, hc, hHh]
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Dp - c₀ := ⟨_, rfl⟩
  have hδH : δᴴ = Dpᴴ + c₀ := by rw [hδ, conjTranspose_sub, hsk₀, sub_neg_eq_add]
  have hce : c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = c₀ + Hh • (δ - δᴴ) := by
    rw [hcm, hδH, hδ]
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (c₀ a b) * hH2
  have hT' : inverseCongruenceMatrix M c = T₀ + (M⁻¹).val * (Hh • (δ - δᴴ)) * ((M⁻¹).val)ᴴ := by
    unfold inverseCongruenceMatrix
    rw [hce, Matrix.mul_add, Matrix.add_mul, hback]
  have hδb : ∀ w ∈ X, EntriesValuationLe₃ w δ (WithZero.exp (-((p + 3 * E : ℕ) : ℤ))) := fun w hw a b => by
    rw [hδ, Matrix.sub_apply, map_sub, hDp, hD]
    exact hd1 a b w hw
  have hDi : ∀ w, w ∉ X → EntriesValuationLe₃ w Dp 1 := fun w hw a b => by
    rw [hDp, hD]
    exact hd2 a b w hw
  have hSm : ∀ w ∈ X, EntriesValuationLe₃ w ((M⁻¹).val * (Hh • (δ - δᴴ)) * ((M⁻¹).val)ᴴ) (WithZero.exp (-(p : ℤ))) := fun w hw => by
    have h1 := (hδb w hw).sub (hδb _ (h.stable w hw)).conj
    have h2 := ((h.bA w).mul (EntriesValuationLe₃.smul (hHh ▸ h.bH w) h1)).mul (h.bA (cP w)).conj
    refine h2.mono (le_of_eq ?_)
    rw [← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨c, hskc, fun w => ?_, _, hT', hSm⟩
  by_cases hw : w ∈ X
  · have h1 : (WithZero.exp (-(p : ℤ))) ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have h2 : EntriesValuationLe₃ w (inverseCongruenceMatrix M c) 1 := by
      rw [hT']
      exact (hT w).add ((hSm w hw).mono h1)
    exact h2
  · have h1 : EntriesValuationLe₃ w (c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) (1 * 1) := by
      rw [hcm]
      exact EntriesValuationLe₃.smul (hHh ▸ h.iH w hw) ((hDi w hw).sub (hDi _ (h.iMH hw)).conj)
    have h2 : EntriesValuationLe₃ w (inverseCongruenceMatrix M c) (1 * (1 * 1) * 1) := ((h.iA w hw).mul h1).mul (h.iA _ (h.iMH hw)).conj
    exact fun a b => (h2 a b).trans (by simp)
end AdelicMatrixBounds
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace AdelicMatrixBounds
open ArithmeticGroupCohomology ArithmeticGroupCohomology.SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]
variable [IsCMField F]
section
variable {k l m : ℕ} {wl : Fin (k + 1) → Pl F} {M : GLa F 2} {U₀ : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv (wl 0)))}
  {κ₀ : Matrix (Fin 2) (Fin 2) (Fv (wl 0)) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))}
  {ρ : ∀ i, localIntegerSubring₂ (wl i) →+* ZMod (l ^ m)}
def Wad (wl : Fin (k + 1) → Pl F) (W : ∀ i, Matrix (Fin 2) (Fin 2) (Fv (wl i))) : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  Matrix.of fun a b => ∑ i, AutomorphicRepresentationsGL.upd (wl i) 0 (W i a b)
theorem Wad_self (hinj : Function.Injective wl) (W : ∀ i, Matrix (Fin 2) (Fin 2) (Fv (wl i))) (i : Fin (k + 1))
    (a b : Fin 2) : AutomorphicRepresentationsGL.ev (wl i) (Wad wl W a b) = W i a b := by
  show AutomorphicRepresentationsGL.ev (wl i) (∑ j, AutomorphicRepresentationsGL.upd (wl j) 0 (W j a b)) = _
  rw [map_sum, Finset.sum_eq_single i]
  · exact AutomorphicRepresentationsGL.ev_update_self _ _ _
  · intro j _ hj
    rw [AutomorphicRepresentationsGL.ev_update_ne (fun e => hj (hinj e).symm)]; simp
  · simp
theorem Wad_off {w : Pl F} (h : ∀ i, w ≠ wl i) (W : ∀ i, Matrix (Fin 2) (Fin 2) (Fv (wl i))) (a b : Fin 2) :
    AutomorphicRepresentationsGL.ev w (Wad wl W a b) = 0 := by
  show AutomorphicRepresentationsGL.ev w (∑ j, AutomorphicRepresentationsGL.upd (wl j) 0 (W j a b)) = _
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [AutomorphicRepresentationsGL.ev_update_ne (h j)]; simp
theorem Wad_int (hinj : Function.Injective wl) (W : ∀ i, Matrix (Fin 2) (Fin 2) (Fv (wl i)))
    (hW : ∀ i a b, Valued.v (W i a b) ≤ 1) (w : Pl F) : EntriesValuationLe₃ w (Wad wl W) 1 := fun a b => by
  by_cases h : ∃ i, w = wl i
  · obtain ⟨i, rfl⟩ := h
    rw [Wad_self hinj]; exact hW i a b
  · rw [Wad_off fun i e => h ⟨i, e⟩]; simp
theorem skew_self (hinj : Function.Injective wl) (hconj : ∀ i j, wl i ≠ cP (wl j))
    (W : ∀ i, Matrix (Fin 2) (Fin 2) (Fv (wl i))) (i : Fin (k + 1)) (a b : Fin 2) :
    AutomorphicRepresentationsGL.ev (wl i) ((Wad wl W - (Wad wl W)ᴴ) a b) = W i a b := by
  have h0 : Valued.v (AutomorphicRepresentationsGL.ev (wl i) (star (Wad wl W b a))) = 0 := by
    rw [v_star, Wad_off (fun j e => hconj j i e.symm)]; simp
  rw [Matrix.sub_apply, map_sub, Wad_self hinj, Matrix.conjTranspose_apply, (Valuation.zero_iff _).1 h0, sub_zero]
theorem kap_onto (hl : l.Prime) (hinj : Function.Injective wl) (hconj : ∀ i j, wl i ≠ cP (wl j))
    (hρ : ∀ i (x : localIntegerSubring₂ (wl i)), ρ i x = 0 ↔ Valued.v x.1 ≤ WithZero.exp (-(m : ℤ)))
    (hL : LocalCoordinateData (wl 0) l m U₀ κ₀) (t : Fin (k + 1) → Matrix (Fin 2) (Fin 2) (ZMod (l ^ m))) :
    ∃ c ∈ skewLatticeGroup wl M U₀, coordinateReductionTuple wl ρ κ₀ M c = t := by
  have : NeZero (l ^ m) := ⟨(pow_pos hl.pos m).ne'⟩
  obtain ⟨B₀, hB, hκ⟩ := hL.surj (t 0)
  obtain ⟨W, hW0, hWi⟩ : ∃ W : ∀ i, Matrix (Fin 2) (Fin 2) (Fv (wl i)), W 0 = B₀ ∧
      ∀ i, i ≠ 0 → ∀ a b, W i a b = (((t i a b).val : ℕ) : Fv (wl i)) := by
    refine ⟨fun i => if h : i = 0 then h.symm ▸ B₀ else Matrix.of fun a b => (((t i a b).val : ℕ) : Fv (wl i)),
      by simp, fun i hi a b => ?_⟩
    simp [hi]
  have hWint : ∀ i a b, Valued.v (W i a b) ≤ 1 := fun i a b => by
    by_cases hi : i = 0
    · subst hi; rw [hW0]; exact hL.int _ hB a b
    · rw [hWi i hi]
      simpa using v_int (wl i) (((t i a b).val : ℕ) : ℤ)
  obtain ⟨X, E, h⟩ := bd_ex M (Finset.univ.image wl)
  have hsk : (Wad wl W - (Wad wl W)ᴴ)ᴴ = -(Wad wl W - (Wad wl W)ᴴ) := by
    rw [conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  have hT : ∀ w, EntriesValuationLe₃ w (Wad wl W - (Wad wl W)ᴴ) 1 := fun w =>
    (Wad_int hinj W hWint w).sub (Wad_int hinj W hWint _).conj
  obtain ⟨c, hcsk, hcint, Sm, hSm, hsmall⟩ := approxT h hsk hT (2 * m + 1)
  have hloc : ∀ i, ∃ S : Matrix (Fin 2) (Fin 2) (Fv (wl i)),
      (∀ a b, Valued.v (S a b) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) ∧ localTMatrix (wl i) M c = W i + S := fun i => by
    refine ⟨Sm.map (AutomorphicRepresentationsGL.ev (wl i)), fun a b => ?_, Matrix.ext fun a b => ?_⟩
    · have := hsmall (wl i) (h.sub (Finset.mem_image_of_mem _ (Finset.mem_univ _))) a b
      have e : -(2 * m + 1 : ℤ) = -((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e]; exact this
    · show AutomorphicRepresentationsGL.ev (wl i) (inverseCongruenceMatrix M c a b) = W i a b + AutomorphicRepresentationsGL.ev (wl i) (Sm a b)
      rw [hSm, Matrix.add_apply, map_add, skew_self hinj hconj]
  have hU : localTMatrix (wl 0) M c ∈ U₀ ∧ κ₀ (localTMatrix (wl 0) M c) = t 0 := by
    obtain ⟨S, hS, e⟩ := hloc 0
    obtain ⟨s1, s2⟩ := hL.small S hS
    rw [e, hW0]
    exact ⟨U₀.add_mem hB s1, by rw [hL.add _ hB _ s1, hκ, s2, add_zero]⟩
  refine ⟨c, ⟨hcsk, hcint, hU.1⟩, ?_⟩
  funext i
  by_cases hi : i = 0
  · subst hi
    simpa [coordinateReductionTuple] using hU.2
  · simp only [coordinateReductionTuple, if_neg hi]
    obtain ⟨S, hS, e⟩ := hloc i
    have hle : WithZero.exp (-(2 * m + 1 : ℤ)) ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.2 (by omega)
    have hle1 : WithZero.exp (-(m : ℤ)) ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have hWI : EntriesInSubring₂ (localIntegerSubring₂ (wl i)) (W i) := fun a b => mem_localIntegerSubring₂.2 (hWint i a b)
    have hSI : EntriesInSubring₂ (localIntegerSubring₂ (wl i)) S := fun a b => mem_localIntegerSubring₂.2 (((hS a b).trans hle).trans hle1)
    have key : ∀ (x : localIntegerSubring₂ (wl i)) (n : ℕ), x.1 = (n : Fv (wl i)) → ρ i x = n := fun x n e => by
      have : x = (n : localIntegerSubring₂ (wl i)) := Subtype.ext (by simpa using e)
      rw [this, map_natCast]
    rw [e, reduceMatrix_add (ρ i) hWI hSI]
    refine Matrix.ext fun a b => ?_
    rw [Matrix.add_apply, reduceMatrix_apply (ρ i) hWI, reduceMatrix_apply (ρ i) hSI, key ⟨W i a b, hWI a b⟩ _ (hWi i hi a b),
      (hρ i ⟨S a b, hSI a b⟩).2 ((hS a b).trans hle), add_zero, ZMod.natCast_zmod_val]
end
theorem lattSkew : ArithmeticGroupCohomology.SkewLatticeProperties := by
  intro F _ _ _ l m k wl M U₀ κ₀ ρ hl _ _ hdeg hover hall hinj hconj hρ hL
  exact ⟨skewLatticeGroup_fg wl M U₀, fun t => kap_onto hl hinj hconj hρ hL t, fun c hc c' hc' => kap_add hL hc hc',
    fun c hc => ⟨fun h0 => kap_ker hl hdeg hall (hover 0) hρ hL hc h0, by
      rintro ⟨h, hh, rfl⟩
      exact kap_ker_of hL hh⟩⟩
end AdelicMatrixBounds
end UniformisedCompactification
end
end
