import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.TwistedHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Transfer
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriBruhatDecomposition
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem mem_unitaryIwahori_iff (hs : ¬ Split v) {g : LocalOddUnitary n v} :
    g ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v ↔ g ∈ UnitaryLift.OddUnitaryIntegralPoints n v ∧ ∀ a b, ixE n b < ixE n a → ‖mat g a b‖ < 1 := by
  show inG g ∈ IwH n v ↔ _
  rw [ContractingHeckeOperators.iwahori_eq_comap_toGeneralLinear hs, Subgroup.mem_comap, SimpleTraceFormula.Iw.mem_I, SimpleTraceFormula.Iw.IsIwahoriElement₂, ← ContractingHeckeOperators.mem_integral_iff_toGeneralLinear_mem hs]
  refine and_congr Iff.rfl ⟨fun h a b l => ?_, fun h i j l => ?_⟩
  · have := h _ _ l
    rw [ContractingHeckeOperators.toGeneralLinear_val_apply] at this
    simp only [Equiv.symm_apply_apply] at this
    rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)]; exact this
  · rw [ContractingHeckeOperators.toGeneralLinear_val_apply, ← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)]; exact h _ _ (by simpa using l)
section st
variable (hs : ¬ Split v) [StarRing (Fv E (chosenPlaceAbove₂ v).1)] [NormedStarGroup (Fv E (chosenPlaceAbove₂ v).1)]
  (hc : ∀ x, star x = UnitaryLift.cL ((UnitaryLift.not_split_iff (chosenPlaceAbove₂ v)).1 hs) x)
include hc
theorem Ph_mem_Iw_iff_mem_iwahori {g : LocalOddUnitary n v} : UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc g ∈ UnitaryLift.UnitaryCasselmanShalika₂.UnitaryIwahori n (chosenPlaceAbove₂ v).1 ↔ g ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v := by
  rw [mem_unitaryIwahori_iff hs, UnitaryLift.UnitaryCasselmanShalika₂.mem_I, ← UnitaryLift.UnitaryCasselmanShalika₂.T.Ph_mem_KU_iff hs hc, UnitaryLift.UnitaryCasselmanShalika₂.mem_oddUnitaryIntegralSubgroup_iff]
  refine and_congr Iff.rfl ⟨fun h a b l => ?_, fun h i j l => ?_⟩
  · have := h a b (by rw [UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE, UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE]; have := Fin.lt_def.1 l; omega)
    rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)]
    exact (SymplecticTransfer.norm_lt_one_iff _).2 this
  · have := h i j (Fin.lt_def.2 (by rw [UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE, UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE] at l; omega))
    rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)] at this
    exact (SymplecticTransfer.norm_lt_one_iff _).1 this
theorem unitaryIwahori_eq_preimage : (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v : Set (LocalOddUnitary n v)) = UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc ⁻¹' (UnitaryLift.UnitaryCasselmanShalika₂.UnitaryIwahori n (chosenPlaceAbove₂ v).1 : Set _) :=
  Set.ext fun _ => (Ph_mem_Iw_iff_mem_iwahori hs hc).symm
theorem isOpen_iwahori₂ : IsOpen (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v : Set (LocalOddUnitary n v)) := by
  rw [unitaryIwahori_eq_preimage hs hc]; exact UnitaryLift.UnitaryCasselmanShalika₂.I_open.preimage (UnitaryLift.UnitaryCasselmanShalika₂.T.continuous_nonsplitUnitaryEquiv hs hc)
theorem isCompact_iwahori₂ : IsCompact (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v : Set (LocalOddUnitary n v)) := by
  have : (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v : Set (LocalOddUnitary n v)) = (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc).symm '' (UnitaryLift.UnitaryCasselmanShalika₂.UnitaryIwahori n (chosenPlaceAbove₂ v).1 : Set _) := by
    ext g; constructor
    · intro h; exact ⟨_, (Ph_mem_Iw_iff_mem_iwahori hs hc).2 h, by simp⟩
    · rintro ⟨x, hx, rfl⟩; exact (Ph_mem_Iw_iff_mem_iwahori hs hc).1 (by simpa using hx)
  rw [this]; exact UnitaryLift.UnitaryCasselmanShalika₂.I_cpt.image (UnitaryLift.UnitaryCasselmanShalika₂.T.continuous_Ph_symm hs hc)
theorem exists_iwahori_factorization₂ {k : LocalOddUnitary n v} (hk : k ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) : ∃ u ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v), u ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v ∧ ∃ l ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v,
    (∀ a b, ixE n a < ixE n b → mat l a b = 0) ∧ k = u * l := by
  obtain ⟨u, u1, u2, l, l1, l2, e⟩ := UnitaryLift.UnitaryCasselmanShalika₂.fact _ ((Ph_mem_Iw_iff_mem_iwahori hs hc).2 hk)
  refine ⟨(UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc).symm u, UnitaryLift.UnitaryCasselmanShalika₂.T.Ph_symm_mem_NG hs hc u1, (Ph_mem_Iw_iff_mem_iwahori hs hc).1 (by simpa using u2),
    (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc).symm l, (Ph_mem_Iw_iff_mem_iwahori hs hc).1 (by simpa using l1), fun a b h => ?_, ?_⟩
  · have z := l2 a b (by rw [UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE, UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE]; have := Fin.lt_def.1 h; omega)
    have y : mat (UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc ((UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace hs hc).symm l)) a b = 0 := by simpa using z
    rw [UnitaryLift.UnitaryCasselmanShalika₂.T.matrix_nonsplitUnitaryEquiv] at y
    exact UnitaryLift.semilocalEval_injective_of_not_split hs _ (by simpa using y)
  · rw [← map_mul, ← e]; simp
end st
theorem with_star (hs : ¬ Split v) {P : Prop}
    (H : ∀ (_ : StarRing (Fv E (chosenPlaceAbove₂ v).1)) (_ : NormedStarGroup (Fv E (chosenPlaceAbove₂ v).1)),
      (∀ x, star x = UnitaryLift.cL ((UnitaryLift.not_split_iff (chosenPlaceAbove₂ v)).1 hs) x) → P) : P := by
  have h := (UnitaryLift.not_split_iff (chosenPlaceAbove₂ v)).1 hs
  let i1 := UnitaryLift.UnitaryCasselmanShalika₂.T.starOf h
  let i2 : NormedStarGroup (Fv E (chosenPlaceAbove₂ v).1) := ⟨fun x => (UnitaryLift.norm_cL h x).le⟩
  exact H i1 i2 fun _ => rfl
theorem isOpen_iwahori_of_not_split (hs : ¬ Split v) : IsOpen (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v : Set (LocalOddUnitary n v)) :=
  with_star hs fun _ _ hc => isOpen_iwahori₂ hs hc
theorem isCompact_iwahori_of_not_split (hs : ¬ Split v) : IsCompact (SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v : Set (LocalOddUnitary n v)) :=
  with_star hs fun _ _ hc => isCompact_iwahori₂ hs hc
theorem exists_unipotent_mul_lower_of_mem_iwahori (hs : ¬ Split v) {k : LocalOddUnitary n v} (hk : k ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) : ∃ u ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v), u ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v ∧
    ∃ l ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v, (∀ a b, ixE n a < ixE n b → mat l a b = 0) ∧ k = u * l :=
  with_star hs fun _ _ hc => exists_iwahori_factorization₂ hs hc hk
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix)
open UnitaryLift.UnitaryCasselmanShalika₂ (sw)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
section gen
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem SG_apply₂ (i j : UnitaryLift.OddUnitaryIndex n) : OddFormMatrix n A i j = if j = sw i then 1 else 0 := by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [OddFormMatrix, UnitaryLift.EvenFormMatrix, sw, one_apply, eq_comm]
theorem SG_apply_eq_ite_row (i j : UnitaryLift.OddUnitaryIndex n) : OddFormMatrix n A i j = if i = sw j then 1 else 0 := by
  rw [SG_apply₂]; by_cases h : i = sw j
  · simp [h]
  · rw [if_neg (fun e => h (UnitaryLift.UnitaryCasselmanShalika₂.eq_indexSwap_comm₂.2 e)), if_neg h]
theorem form_mul_mul_form_apply₂ (X : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A) (i j) : (OddFormMatrix n A * X * OddFormMatrix n A) i j = X (sw i) (sw j) := by
  rw [mul_apply, Finset.sum_eq_single (sw j) (fun m _ h => by rw [SG_apply_eq_ite_row, if_neg h, mul_zero]) (by simp),
    SG_apply_eq_ite_row, if_pos rfl, mul_one, mul_apply, Finset.sum_eq_single (sw i) (fun m _ h => by
      rw [SG_apply₂, if_neg h, zero_mul]) (by simp), SG_apply₂, if_pos rfl, one_mul]
theorem star_m (x : MatrixAlgebraWithInvolution₂ n A) (a b) : (star x).m a b = star (x.m (sw b) (sw a)) := by
  show (OddFormMatrix n A * x.mᴴ * OddFormMatrix n A) a b = _
  rw [form_mul_mul_form_apply₂]; rfl
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem nm1 (hs : ¬ Split v) : ‖(1 : SemilocalCompletion v)‖ = 1 := by
  rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v), map_one, norm_one]
theorem norm_units_inv_of_not_split (hs : ¬ Split v) (x : (SemilocalCompletion v)ˣ) : ‖(x⁻¹).val‖ = ‖x.val‖⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← UnitaryLift.norm_mul_of_not_split hs, Units.inv_mul, nm1 hs]
theorem norm_units_pos_of_not_split (hs : ¬ Split v) (x : (SemilocalCompletion v)ˣ) : 0 < ‖x.val‖ := by
  rcases (norm_nonneg x.val).eq_or_lt with h | h
  · have := norm_units_inv_of_not_split hs x
    have e : ‖(x⁻¹).val‖ * ‖x.val‖ = 1 := by rw [← UnitaryLift.norm_mul_of_not_split hs, Units.inv_mul, nm1 hs]
    rw [← h, mul_zero] at e; exact absurd e zero_ne_one
  · exact h
theorem q_gt : 1 < UnitaryLift.residueCardAbove v := SymplecticTransfer.one_lt_residueCard₇ _
theorem norm_lower_entry_lt_one_of_mem_iwahori (hs : ¬ Split v) {g : LocalInvolutionMatrixUnits n v} (h : g ∈ IwH n v) (a b) (l : ixE n b < ixE n a) : ‖g.val.m a b‖ < 1 := by
  rw [ContractingHeckeOperators.iwahori_eq_comap_toGeneralLinear hs] at h
  have := (SimpleTraceFormula.Iw.mem_I.1 h).2 (ixE n a) (ixE n b) l
  rw [ContractingHeckeOperators.toGeneralLinear_val_apply] at this
  simp only [Equiv.symm_apply_apply] at this
  rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)]; exact this
theorem iwahori_ne_integralLevelSubgroup (hs : ¬ Split v) (hn : 1 ≤ n) : IwH n v ≠ IntegralLevelSubgroup n v := fun e => by
  let s0 : LocalInvolutionMatrixUnits n v := ⟨OddFormMatrix n (SemilocalCompletion v), OddFormMatrix n (SemilocalCompletion v), UnitaryLift.oddFormMatrix_mul_self, UnitaryLift.oddFormMatrix_mul_self⟩
  have h : s0 ∈ IntegralLevelSubgroup n v := by
    rw [ContractingHeckeOperators.integralLevelSubgroup_eq]
    exact UnitaryLift.mem_KA'.2 ⟨UnitaryLift.norm_oddFormMatrix_apply_le_one, UnitaryLift.norm_oddFormMatrix_apply_le_one⟩
  rw [← e] at h
  have := norm_lower_entry_lt_one_of_mem_iwahori hs h (.inl (.inr ⟨0, hn⟩)) (.inl (.inl ⟨0, hn⟩)) (by
    rw [Fin.lt_def]; simp [ixE]; omega)
  have k : s0.val.m (.inl (.inr ⟨0, hn⟩)) (.inl (.inl ⟨0, hn⟩)) = 1 := by
    show OddFormMatrix n (SemilocalCompletion v) _ _ = 1
    simp [SG_apply₂, sw]
  rw [k, nm1 hs] at this
  exact lt_irrefl _ this
theorem iwahori_ne_principalLevelSubgroup (hs : ¬ Split v) (hn : 1 ≤ n) {j : ℕ} (hj : 1 ≤ j) : IwH n v ≠ PrincipalLevelSubgroup n v j := fun e => by
  let a : UnitaryLift.OddUnitaryIndex n := .inl (.inl ⟨0, hn⟩)
  let b : UnitaryLift.OddUnitaryIndex n := .inl (.inr ⟨0, hn⟩)
  have ab : a ≠ b := by simp [a, b]
  have lab : ixE n a < ixE n b := by rw [Fin.lt_def]; simp [ixE, a, b]; omega
  have t1 : (transvection a b (1 : SemilocalCompletion v) * transvection a b (-1) : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) = 1 := by
    rw [transvection_mul_transvection_same _ _ ab]; simp
  have t2 : (transvection a b (-1 : SemilocalCompletion v) * transvection a b 1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) = 1 := by
    rw [transvection_mul_transvection_same _ _ ab]; simp
  let y : LocalInvolutionMatrixUnits n v := ⟨transvection a b 1, transvection a b (-1), t1, t2⟩
  have ent : ∀ (c : SemilocalCompletion v) (i k), ‖c‖ ≤ 1 → ‖(transvection a b c) i k‖ ≤ 1 := fun c i k hc => by
    rw [transvection, Matrix.add_apply, single_apply, one_apply]
    split_ifs with e1 e2 e2
    · exact absurd (e2.1.trans (e1.trans e2.2.symm)) ab
    · rw [add_zero, nm1 hs]
    · simpa using hc
    · simp
  have hy : y ∈ IwH n v := Subgroup.subset_closure ⟨UnitaryLift.mem_KA'.2 ⟨fun i k => ent 1 i k (nm1 hs).le, fun i k =>
    ent (-1) i k (by rw [norm_neg, nm1 hs])⟩, fun i k => by
      have e0 : (y.val.m - 1) i k = (single a b (1 : SemilocalCompletion v)) i k := by
        show (transvection a b (1 : SemilocalCompletion v) - 1) i k = _
        rw [transvection, add_sub_cancel_left]
      show ‖_‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ (if ixE n k < ixE n i then 1 else 0)
      rw [e0, single_apply]
      have qp : 0 ≤ (UnitaryLift.residueCardAbove v)⁻¹ := (inv_pos.2 (zero_lt_one.trans (q_gt (v := v)))).le
      split_ifs with h1 h2 h2
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd h2 (not_lt.2 lab.le)
      · rw [pow_zero, nm1 hs]
      · simpa using qp
      · simp⟩
  rw [e] at hy
  have sub : PrincipalLevelSubgroup n v j ≤ (SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) 1).comap (toH (chosenPlaceAbove₂ v)) := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨-, h2⟩ := hg
    refine (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos one_pos).2 fun i k => ?_
    have : ((toH (chosenPlaceAbove₂ v) g).val - 1) i k = evO (chosenPlaceAbove₂ v) ((g.val.m - 1) ((ixE n).symm i) ((ixE n).symm k)) := by
      rw [Matrix.sub_apply, ContractingHeckeOperators.toGeneralLinear_val_apply, Matrix.sub_apply, map_sub, Matrix.one_apply, Matrix.one_apply]
      simp [apply_ite (evO (chosenPlaceAbove₂ v))]
    rw [this, ← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v)]
    refine (h2 _ _).trans ?_
    have q := q_gt (v := v)
    exact pow_le_pow_of_le_one (inv_pos.2 (zero_lt_one.trans q)).le (inv_le_one_of_one_le₀ q.le) hj
  have := sub hy
  have c := ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos one_pos).1 this) (ixE n a) (ixE n b)
  have e1 : ((toH (chosenPlaceAbove₂ v) y).val - 1) (ixE n a) (ixE n b) = 1 := by
    rw [Matrix.sub_apply, ContractingHeckeOperators.toGeneralLinear_val_apply, one_apply_ne lab.ne, sub_zero]
    simp only [Equiv.symm_apply_apply]
    show evO (chosenPlaceAbove₂ v) ((transvection a b (1 : SemilocalCompletion v)) a b) = 1
    simp [transvection, ab]
  rw [e1, norm_one, pow_one] at c
  have q := q_gt (v := v)
  exact absurd c (not_le.2 (inv_lt_one_of_one_lt₀ q))
theorem exists_diagonal_norm_strictMono (hs : ¬ Split v) (hn : 1 ≤ n) {t : LocalInvolutionMatrixUnits n v} (h : Kind (IwH n v) t) :
    ∃ τ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ, t.val.m = diagonal (fun a => (τ a).val) ∧
      ∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖ := by
  rcases h with ⟨h, -⟩ | ⟨τ, h1, ⟨-, h2⟩ | ⟨⟨j, hj, e⟩, -⟩⟩
  · exact absurd h (iwahori_ne_integralLevelSubgroup hs hn)
  · exact ⟨τ, h1, h2⟩
  · exact absurd e (iwahori_ne_principalLevelSubgroup hs hn hj)
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat OddFormMatrix mG tA LocalCocharacter)
open UnitaryLift.UnitaryCasselmanShalika₂ (sw indexSwap_indexSwap)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryIwahoriSubgroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def sg (τ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ) (a : UnitaryLift.OddUnitaryIndex n) : (SemilocalCompletion v)ˣ := (star (τ (sw a)))⁻¹ * τ a
theorem star_normEntry_swap_mul (τ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ) (a) : star (sg τ (sw a)) * sg τ a = 1 := by
  simp only [sg, star_mul', star_inv, star_star, indexSwap_indexSwap]
  group
variable {t : LocalInvolutionMatrixUnits n v} {τ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ}
theorem inv_diag {u : LocalInvolutionMatrixUnits n v} {d : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hu : u.val.m = diagonal fun a => (d a).val) :
    (u⁻¹).val.m = diagonal fun a => ((d a)⁻¹).val := by
  have h : (u⁻¹).val = ((diagonal fun a => ((d a)⁻¹).val : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) : MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) :=
    Units.inv_eq_of_mul_eq_one_right (by
      show (u.val.m * (diagonal fun a => ((d a)⁻¹).val) : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (SemilocalCompletion v)) = 1
      rw [hu, diagonal_mul_diagonal]
      simp)
  exact h
theorem star_diag {u : LocalInvolutionMatrixUnits n v} {d : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hu : u.val.m = diagonal fun a => (d a).val) :
    (star u).val.m = diagonal fun a => (star (d (sw a))).val := by
  ext a b
  have : (star u).val.m a b = star (u.val.m (sw b) (sw a)) := star_m _ a b
  rw [this, hu]
  by_cases e : a = b
  · subst e; simp
  · rw [diagonal_apply_ne _ (fun h => e (by rw [← indexSwap_indexSwap a, ← h, indexSwap_indexSwap])), diagonal_apply_ne _ e, star_zero]
theorem nrm_m (ht : t.val.m = diagonal fun a => (τ a).val) :
    (twistedNorm₂ t).val.m = diagonal fun a => (sg τ a).val := by
  show ((star t)⁻¹).val.m * t.val.m = _
  rw [inv_diag (star_diag ht), ht, diagonal_mul_diagonal]
  rfl
theorem unitaryInclusion_unitaryNorm (ht : t.val.m = diagonal fun a => (τ a).val) : inG (nG t) = twistedNorm₂ t := by
  have hU : twistedNorm₂ t ∈ UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v)) := by
    show star (twistedNorm₂ t) * twistedNorm₂ t = 1
    refine Units.ext ?_
    show (star (twistedNorm₂ t)).val.m * (twistedNorm₂ t).val.m = 1
    rw [star_diag (nrm_m ht), nrm_m ht, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext a
    exact congrArg Units.val (star_normEntry_swap_mul τ a)
  exact Classical.epsilon_spec ((ContractingHeckeOperators.mem_unitarySubgroup_iff_mem_range _).1 hU)
theorem matrix_unitaryNorm_eq_diagonal (ht : t.val.m = diagonal fun a => (τ a).val) : mat (nG t) = diagonal fun a => (sg τ a).val := by
  rw [← nrm_m ht, ← unitaryInclusion_unitaryNorm ht]; rfl
theorem mat_inv {s : LocalOddUnitary n v} {σ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val) :
    mat s⁻¹ = diagonal fun a => ((σ a)⁻¹).val := inv_diag (u := s.1) hm
theorem mat_mul (g h : LocalOddUnitary n v) : mat (g * h) = mat g * mat h := rfl
theorem conj_m {s : LocalOddUnitary n v} {σ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val) (x : LocalOddUnitary n v) (a b) :
    mat (s⁻¹ * x * s) a b = ((σ a)⁻¹).val * mat x a b * (σ b).val := by
  rw [mat_mul, mat_mul, mat_inv hm, hm, mul_diagonal, diagonal_mul]
theorem mem_unitaryUnipotent_iff {x : LocalOddUnitary n v} : x ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) ↔ ∀ a b, ixE n b ≤ ixE n a → mat x a b = (1 : Matrix _ _ (SemilocalCompletion v)) a b := by
  refine (Subgroup.mem_subgroupOf.trans SymplecticTransfer.mem_unipotentRadicalGL).trans (forall₂_congr fun a b => imp_congr_left ?_)
  show UnitaryLift.UnitaryCasselmanShalika₂.pp a ≤ UnitaryLift.UnitaryCasselmanShalika₂.pp b ↔ _
  rw [UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE, UnitaryLift.UnitaryCasselmanShalika₂.Pg.pp_eq_sub_ixE, Fin.le_def]; omega
theorem diagonal_conj_mem_unitaryUnipotent {s : LocalOddUnitary n v} {σ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val) {x : LocalOddUnitary n v}
    (hx : x ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) : s⁻¹ * x * s ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) := mem_unitaryUnipotent_iff.2 fun a b l => by
  rw [conj_m hm, mem_unitaryUnipotent_iff.1 hx a b l]
  by_cases e : a = b
  · subst e; simp
  · simp [one_apply_ne e]
section nm
variable (hs : ¬ Split v)
include hs
theorem norm_inv_mul_mul_units (σ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ) (y : SemilocalCompletion v) (a b) :
    ‖((σ a)⁻¹).val * y * (σ b).val‖ = ‖(σ b).val‖ / ‖(σ a).val‖ * ‖y‖ := by
  rw [UnitaryLift.norm_mul_of_not_split hs, UnitaryLift.norm_mul_of_not_split hs, norm_units_inv_of_not_split hs]; field_simp
theorem norm_star_units (x : (SemilocalCompletion v)ˣ) : ‖(star x).val‖ = ‖x.val‖ := by rw [Units.coe_star, norm_star]
theorem norm_normEntry (a) : ‖(sg τ a).val‖ = ‖(τ a).val‖ / ‖(τ (sw a)).val‖ := by
  rw [sg, Units.val_mul, UnitaryLift.norm_mul_of_not_split hs, norm_units_inv_of_not_split hs, norm_star_units hs]; field_simp
theorem norm_normEntry_lt (h : ∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) {a b} (l : ixE n a < ixE n b) :
    ‖(sg τ a).val‖ < ‖(sg τ b).val‖ := by
  rw [norm_normEntry hs, norm_normEntry hs, div_lt_div_iff₀ (norm_units_pos_of_not_split hs _) (norm_units_pos_of_not_split hs _)]
  have l2 : ixE n (sw b) < ixE n (sw a) := by
    rw [UnitaryLift.UnitaryCasselmanShalika₂.indexEquiv_swap, UnitaryLift.UnitaryCasselmanShalika₂.indexEquiv_swap]; exact Fin.rev_lt_rev.2 l
  exact mul_lt_mul'' (h _ _ l) (h _ _ l2) (norm_units_pos_of_not_split hs _).le (norm_units_pos_of_not_split hs _).le
variable {s : LocalOddUnitary n v} {σ : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val)
  (hl : ∀ a b, ixE n a < ixE n b → ‖(σ a).val‖ < ‖(σ b).val‖)
include hm hl
theorem conj_low {l : LocalOddUnitary n v} (h1 : l ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v) (h2 : ∀ a b, ixE n a < ixE n b → mat l a b = 0) :
    s⁻¹ * l * s ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v := by
  obtain ⟨k1, k2⟩ := (mem_unitaryIwahori_iff hs).1 h1
  have b1 := UnitaryLift.mem_oddUnitaryIntegralPoints_iff.1 k1
  refine (mem_unitaryIwahori_iff hs).2 ⟨UnitaryLift.mem_oddUnitaryIntegralPoints_iff.2 fun a b => ?_, fun a b h => ?_⟩
  · rw [conj_m hm, norm_inv_mul_mul_units hs]
    rcases lt_trichotomy (ixE n a) (ixE n b) with e | e | e
    · rw [h2 a b e, norm_zero, mul_zero]; exact zero_le_one
    · obtain rfl := (ixE n).injective e
      rw [div_self (norm_units_pos_of_not_split hs _).ne', one_mul]; exact b1 _ _
    · have := (div_lt_one (norm_units_pos_of_not_split hs _)).2 (hl _ _ e)
      exact mul_le_one₀ this.le (norm_nonneg _) (b1 _ _)
  · rw [conj_m hm, norm_inv_mul_mul_units hs]
    have := (div_lt_one (norm_units_pos_of_not_split hs _)).2 (hl _ _ h)
    exact (mul_le_of_le_one_right (div_pos (norm_units_pos_of_not_split hs _) (norm_units_pos_of_not_split hs _)).le (b1 _ _)).trans_lt this
theorem N_I {x : LocalOddUnitary n v} (h1 : x ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) (h2 : s⁻¹ * x * s ∈ UnitaryLift.OddUnitaryIntegralPoints n v) : x ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v := by
  have b1 := UnitaryLift.mem_oddUnitaryIntegralPoints_iff.1 h2
  have r := mem_unitaryUnipotent_iff.1 h1
  refine (mem_unitaryIwahori_iff hs).2 ⟨UnitaryLift.mem_oddUnitaryIntegralPoints_iff.2 fun a b => ?_, fun a b h => ?_⟩
  · rcases le_or_gt (ixE n b) (ixE n a) with e | e
    · rw [r a b e, one_apply]; split_ifs
      · exact (nm1 hs).le
      · simp
    · have c := b1 a b
      rw [conj_m hm, norm_inv_mul_mul_units hs] at c
      have p := norm_units_pos_of_not_split hs (σ a); have p' := norm_units_pos_of_not_split hs (σ b)
      have := hl _ _ e
      have : ‖mat x a b‖ ≤ ‖(σ a).val‖ / ‖(σ b).val‖ := by
        rw [le_div_iff₀ p']
        rw [div_mul_eq_mul_div, div_le_iff₀ p] at c
        linarith
      exact this.trans ((div_le_one p').2 (hl _ _ e).le)
  · rw [r a b h.le, one_apply_ne (fun e => h.ne (by rw [e])), norm_zero]; exact zero_lt_one
end nm
theorem N_K_I (hs : ¬ Split v) {x : LocalOddUnitary n v} (h1 : x ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) (h2 : x ∈ UnitaryLift.OddUnitaryIntegralPoints n v) : x ∈ SphericalIntertwinerFunctionals.UnitaryIwahoriSubgroup₂ n v :=
  (mem_unitaryIwahori_iff hs).2 ⟨h2, fun a b h => by
    rw [mem_unitaryUnipotent_iff.1 h1 a b h.le, one_apply_ne (fun e => h.ne (by rw [e])), norm_zero]; exact zero_lt_one⟩
def mU (μ : LocalCocharacter n v) : UnitaryLift.OddUnitaryIndex n → (SemilocalCompletion v)ˣ := Sum.elim (Sum.elim (UnitaryLift.tU μ) fun i => star (UnitaryLift.tU μ i)⁻¹) fun _ => 1
theorem mat_mGt (μ : LocalCocharacter n v) : mat (mG (tA μ)) = diagonal fun a => (mU μ a).val := by
  rw [UnitaryLift.mat_oddLevi, UnitaryLift.cocharacterTorusElement_eq_diagonal]
  show fromBlocks (fromBlocks (diagonal _) 0 0 (diagonal fun i => ((UnitaryLift.tU μ i)⁻¹).val)ᴴ) 0 0 1 = _
  rw [diagonal_conjTranspose]
  ext ((i | i) | i) ((j | j) | j) <;> simp [mU, diagonal_apply, one_apply]
theorem norm_torusUniformizer (hs : ¬ Split v) (μ : LocalCocharacter n v) (i) : ‖(UnitaryLift.tU μ i).val‖ = UnitaryLift.residueCardAbove v ^ (-μ (chosenPlaceAbove₂ v) i) := by
  rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v), UnitaryLift.semilocalEval_cocharacterUnit, SymplecticTransfer.norm_unif_zpow]; rfl
theorem exists_nG_eq_mG_mul_isDiag (hs : ¬ Split v) (ht : t.val.m = diagonal fun a => (τ a).val) {e : UnitaryLift.OddUnitaryIndex n → ℤ}
    (he : ∀ a, ‖(τ a).val‖ = UnitaryLift.residueCardAbove v ^ (-e a)) {μ : LocalCocharacter n v}
    (hμ : ∀ i, μ (chosenPlaceAbove₂ v) i = e (.inl (.inl i)) - e (.inl (.inr i))) :
    ∃ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, (mat k).IsDiag ∧ nG t = mG (tA μ) * k := by
  have q0 : UnitaryLift.residueCardAbove v ≠ 0 := (zero_lt_one.trans (q_gt (v := v))).ne'
  have key : ∀ a, ‖(sg τ a).val‖ = ‖(mU μ a).val‖ := fun a => by
    rw [norm_normEntry hs, he, he]
    rcases a with (i | i) | i
    · show _ = ‖(UnitaryLift.tU μ i).val‖
      rw [norm_torusUniformizer hs, hμ, ← zpow_sub₀ q0]; congr 1; simp [sw]; ring
    · show _ = ‖(star (UnitaryLift.tU μ i)⁻¹).val‖
      rw [norm_star_units hs, norm_units_inv_of_not_split hs, norm_torusUniformizer hs, hμ, ← zpow_sub₀ q0, ← _root_.zpow_neg]; congr 1; simp [sw]; ring
    · show _ = ‖(1 : SemilocalCompletion v)‖
      rw [nm1 hs, ← zpow_sub₀ q0]; simp [sw]
  have mk : mat ((mG (tA μ))⁻¹ * nG t) = diagonal fun a => ((mU μ a)⁻¹ * sg τ a).val := by
    rw [mat_mul, mat_inv (mat_mGt μ), matrix_unitaryNorm_eq_diagonal ht, diagonal_mul_diagonal]; rfl
  refine ⟨(mG (tA μ))⁻¹ * nG t, UnitaryLift.mem_oddUnitaryIntegralPoints_iff.2 fun a b => ?_, ?_, by group⟩
  · rw [mk]
    by_cases c : a = b
    · subst c
      rw [diagonal_apply_eq, Units.val_mul, UnitaryLift.norm_mul_of_not_split hs, norm_units_inv_of_not_split hs, key, inv_mul_cancel₀ (norm_units_pos_of_not_split hs _).ne']
    · rw [diagonal_apply_ne _ c, norm_zero]; exact zero_le_one
  · rw [mk]; exact isDiag_diagonal _
end UnitaryBaseChange.UnitaryIwahoriSubgroup
end
end
