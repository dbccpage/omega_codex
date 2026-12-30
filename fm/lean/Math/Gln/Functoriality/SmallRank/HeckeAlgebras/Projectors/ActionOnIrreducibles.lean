import Gln.Functoriality.SmallRank.HeckeAlgebras.Projectors.CosetSums
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertSemigroup
import Gln.Functoriality.SmallRank.HeckeAlgebras.Projectors.CuspidalRegularFunctions
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Contraction
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
section
open scoped Topology Classical
open AutomorphicComparison (Rp)
open UnitaryBaseChange.LocA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} {J : Subgroup G1} {K : Subgroup H}
abbrev RestrictedRepAlong (j1 : G1 →* H) (M : Rp H) : Rp G1 := ⟨M.Y, M.π.comp j1⟩
def vectorStabiliser₂ (R : Rp G1) (y : R.Y) : Subgroup G1 where
  carrier := {g | R.π g y = y}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
variable (M : Rp H) {N : Submodule ℂ M.Y}
theorem iso_act (hs : Spl j1 p) (ho : IsOpen (J : Set G1)) (hc : IsCompact (J : Set G1)) (hN : IsIrreducibleSubrepresentation M N) {ρ : Rp G1}
    (hρ : OccursAlong j1 M N ρ) {e : G1 → ℂ} (he : IsFiniteCosetFunction J e) (c : ℂ) (h : ∀ y ∈ fx ρ J, Tq J ρ e y = c • y) {z} (hz : z ∈ N)
    (hzf : z ∈ fx (RestrictedRepAlong j1 M) J) : Tq J (RestrictedRepAlong j1 M) e z = c • z := by
  obtain ⟨sm, ir, j, j0, jN, jh⟩ := hρ
  let D : Submodule ℂ M.Y := Submodule.span ℂ {v | ∃ h r, p h = 1 ∧ v = M.π h (j r)}
  have DN : D ≤ N := Submodule.span_le.2 fun v ⟨h, r, _, e⟩ => by rw [e]; exact hN.2.1 h _ (jN r)
  have st : ∀ x, ∀ v ∈ D, M.π x v ∈ D := fun x v hv => by
    have : D ≤ D.comap (M.π x) := Submodule.span_le.2 fun v ⟨h, r, ph, e⟩ => by
      let a := p x
      let h' := (j1 a)⁻¹ * x * h
      have ph' : p h' = 1 := by simp [h', hs.pj, ph, a]
      have e1 : x * h = h' * j1 a := by
        rw [← hs.comm a h' ph']; simp only [h']; group
      refine Submodule.subset_span ⟨h', ρ.π a r, ph', ?_⟩
      rw [e, jh, ← Module.End.mul_apply, ← map_mul, e1, map_mul]; rfl
    exact this hv
  have D0 : D ≠ ⊥ := fun e0 => j0 (LinearMap.ext fun r => by
    have : j r ∈ D := Submodule.subset_span ⟨1, r, map_one _, by simp⟩
    rw [e0] at this
    simpa using this)
  have DN' : D = N := (hN.2.2 D DN st).resolve_left D0
  set R := RestrictedRepAlong j1 M with hR
  have key : ∀ z ∈ D, ∃ J' : Subgroup G1, J' ≤ J ∧ IsOpen (J' : Set G1) ∧ ∀ J'' : Subgroup G1, J'' ≤ J' → IsOpen (J'' : Set G1) →
      Tq J R e (Tq J'' R (ind J) z) = c • Tq J'' R (ind J) z := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨h', r, ph, rfl⟩ := hv
      refine ⟨J ⊓ vectorStabiliser₂ ρ r, inf_le_left, ?_, fun J'' le o => ?_⟩
      · rw [Subgroup.coe_inf]; exact ho.inter (sm r)
      let A : ρ.Y →ₗ[ℂ] R.Y := (M.π h') ∘ₗ j
      have hA : ∀ g y, A (ρ.π g y) = R.π g (A y) := fun g y => by
        show M.π h' (j (ρ.π g y)) = M.π (j1 g) (M.π h' (j y))
        rw [jh, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hs.comm g h' ph]
      have fa := fs_ind (le.trans inf_le_left) o hc
      have e1 := map_cosetSumOp fa A hA r
      have m : Tq J'' ρ (ind J) r ∈ fx ρ J := cosetSum_mem_fixed fa (fun k hk x => ind_left hk x) ((InertHeckeOperators.mem_fixedVectors_iff₄ ρ).2 fun k hk => (le hk).2)
      show Tq J R e (Tq J'' R (ind J) (A r)) = c • Tq J'' R (ind J) (A r)
      rw [← e1, ← map_cosetSumOp he A hA, h _ m, map_smul]
    | zero => exact ⟨J, le_rfl, ho, fun J'' _ _ => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨Ja, a1, a2, a3⟩ := ha
      obtain ⟨Jb, b1, b2, b3⟩ := hb
      refine ⟨Ja ⊓ Jb, inf_le_left.trans a1, by rw [Subgroup.coe_inf]; exact a2.inter b2, fun J'' le o => ?_⟩
      rw [map_add, map_add, a3 J'' (le.trans inf_le_left) o, b3 J'' (le.trans inf_le_right) o, smul_add]
    | smul t a _ ha =>
      obtain ⟨Ja, a1, a2, a3⟩ := ha
      refine ⟨Ja, a1, a2, fun J'' le o => ?_⟩
      rw [map_smul, map_smul, a3 J'' le o, smul_comm]
  obtain ⟨J', le, o, k⟩ := key z (DN' ▸ hz)
  have := k J' le_rfl o
  rw [cosetSumOp_indicator_eq_index_smul le o hc hzf, map_smul, smul_comm c] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (nc_pos_of_isOpen_of_isCompact le o hc).ne' : (nc J J' : ℂ) ≠ 0) this
theorem occurs_of_repIso {ρ ρ' : Rp G1} (h : OccursAlong j1 M N ρ) (i : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h' : ρ'.Good) : OccursAlong j1 M N ρ' := by
  obtain ⟨_, _, j, j0, jN, jh⟩ := h
  obtain ⟨e, he⟩ := i
  refine ⟨h'.1, h'.2, j ∘ₗ e.symm.toLinearMap, fun z => j0 (LinearMap.ext fun y => ?_), fun y => jN _, fun a y => ?_⟩
  · simpa using LinearMap.congr_fun z (e y)
  · have : e.symm (ρ'.π a y) = ρ.π a (e.symm y) := e.injective (by simp [he])
    simp [this, jh]
theorem fam (hs : Spl j1 p) (hM : IsSmoothAdmissibleUnitarisable M) (ho : IsOpen (J : Set G1)) (hc : IsCompact (J : Set G1)) (hK : IsOpen (K : Set H))
    (P : InertHeckeOperators.IsLocalProductDecomposition K J j1 p) (ρ₀ : Rp G1) (h₀ : ρ₀.Good) : ∃ (ι : Type) (_ : Fintype ι) (F : ι → Rp G1),
    (∀ i, (F i).Good ∧ SymplecticTransfer.Admis (F i).π ∧ ¬ AutomorphicRepresentationsGL.IsIsomorphicRep (F i) ρ₀) ∧ ∀ e, IsFiniteCosetFunction J e → (∀ i, ∀ y ∈ fx (F i) J, Tq J (F i) e y = 0) →
      ∀ N, IsIrreducibleSubrepresentation M N → ¬ OccursAlong j1 M N ρ₀ → ∀ z ∈ N, z ∈ fx M K → Tq J (RestrictedRepAlong j1 M) e z = 0 := by
  let I := {N : Submodule ℂ M.Y // IsIrreducibleSubrepresentation M N ∧ ¬ OccursAlong j1 M N ρ₀}
  let V : I → Submodule ℂ M.Y := fun N => N.1 ⊓ fx M K
  have fd : FiniteDimensional ℂ (fx M K) := by
    obtain ⟨W, w, h⟩ := hM.2.1.2 K hK
    exact Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => h y ((InertHeckeOperators.mem_fixedVectors_iff₄ M).1 hy)
  have le : (⨆ i, V i) ≤ fx M K := iSup_le fun i => inf_le_right
  have fdY : FiniteDimensional ℂ (⨆ i, V i : Submodule ℂ M.Y) := Submodule.finiteDimensional_of_le le
  have cp : IsCompactElement (⨆ i, V i) :=
    (Submodule.fg_iff_compact _).1 ((Submodule.fg_iff_finiteDimensional _).2 fdY)
  obtain ⟨s, hsub⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup (Submodule ℂ M.Y) cp V le_rfl
  choose Rho h1 h2 using fun i : I => (occ M i.1 i.2.1 hs hM).1
  refine ⟨s, inferInstance, fun i => Rho i.1, fun i => ⟨⟨(h1 _).1, (h1 _).2.1⟩, h2 _, fun iso => i.1.2.2 (occurs_of_repIso M (h1 _) iso h₀)⟩,
    fun e he hk N hN hn z hz hzf => ?_⟩
  have all : (⨆ i ∈ s, V i) ≤ LinearMap.ker (Tq J (RestrictedRepAlong j1 M) e) := iSup₂_le fun i hi v hv => by
    have := iso_act M hs ho hc i.2.1 (h1 i) he 0 (fun y hy => by rw [hk ⟨i, hi⟩ y hy, zero_smul]) hv.1 (P.mem_fx_comp_local M hv.2)
    rw [zero_smul] at this
    exact this
  exact all (hsub (le_iSup V ⟨N, hN, hn⟩ ⟨hz, hzf⟩))
theorem local_e (ho : IsOpen (J : Set G1)) (hc : IsCompact (J : Set G1)) {f : G1 → ℂ} (hl : ∀ k ∈ J, ∀ x, f (k * x) = f x)
    (hf : IsFiniteCosetFunction J f) {ρ₀ : Rp G1} (h₀ : ρ₀.Good) (a₀ : SymplecticTransfer.Admis ρ₀.π) (h1 : ∀ y ∈ fx ρ₀ J, Tq J ρ₀ f y = y) {ι : Type} [Fintype ι]
    (F : ι → Rp G1) (hF : ∀ i, (F i).Good ∧ SymplecticTransfer.Admis (F i).π ∧ ¬ AutomorphicRepresentationsGL.IsIsomorphicRep (F i) ρ₀) :
    ∃ e, (∀ k ∈ J, ∀ x, e (k * x) = e x) ∧ IsFiniteCosetFunction J e ∧ e ∈ LeftTranslateSpan f ∧ (∀ y ∈ fx ρ₀ J, Tq J ρ₀ e y = y) ∧
      ∀ i, ∀ y ∈ fx (F i) J, Tq J (F i) e y = 0 := by
  have fd : ∀ R : Rp G1, SymplecticTransfer.Admis R.π → FiniteDimensional ℂ (fx R J) := fun R hR => by
    obtain ⟨W, w, h⟩ := hR.2 J ho
    exact Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => h y ((InertHeckeOperators.mem_fixedVectors_iff₄ R).1 hy)
  have := fd ρ₀ a₀
  have := fun i => fd (F i) (hF i).2.1
  obtain ⟨r, r0, r1⟩ := exists_monoidAlgebra_id_on_and_zero_on h₀.2 (fun i => (hF i).1.2) (fun i => (hF i).2.2) (fx ρ₀ J) fun i => fx (F i) J
  obtain ⟨e, e1, e2, e3, e4⟩ := lft ho hc hl hf r
  refine ⟨e, e1, e2, e3, fun y hy => ?_, fun i y hy => ?_⟩
  · have a := r0 y hy
    have b := (e4 ρ₀ y hy).1 (by rw [h1 y hy, a]; exact hy)
    rw [b, h1 y hy, a]
  · exact (e4 (F i) y hy).2 (r1 i _ (cosetSum_mem_fixed hf hl hy))
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped Topology Classical
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
variable {Γ ι : Type} [Group Γ] {Gw : ι → Type} [∀ w, Group (Gw w)] {Jw : ∀ w, Subgroup (Gw w)}
  {i : ∀ w, Gw w →* Γ} {p : ∀ w, Γ →* Gw w} {K : Subgroup Γ}
def Th (p : ∀ w, Γ →* Gw w) (Jw : ∀ w, Subgroup (Gw w)) (e : ∀ w, Gw w → ℂ) (B : Γ → ℂ) (A T : Finset ι) (x : Γ) : ℂ :=
  B x * (∏ a ∈ A, e a (p a x)) * ∏ a ∈ T, ind (Jw a) (p a x)
structure Sys (i : ∀ w, Gw w →* Γ) (p : ∀ w, Γ →* Gw w) : Prop where
  pi : ∀ w s, p w (i w s) = s
  cr : ∀ a w s, a ≠ w → p a (i w s) = 1
variable {e : ∀ w, Gw w → ℂ} {B : Γ → ℂ} {A T : Finset ι} {w : ι}
theorem th_step (Y : Sys i p) (hB : ∀ w s x, B (i w s * x) = B x) (he : IsFiniteCosetFunction (Jw w) (e w)) (h1 : w ∉ A) (h2 : w ∉ T) :
    Th p Jw e B (insert w A) T = ∑ c ∈ he.fin.toFinset, e w c.out • fun x => Th p Jw e B A (insert w T) ((i w c.out)⁻¹ * x) := by
  funext x
  have pa : ∀ a (s : Gw w), a ≠ w → p a ((i w s)⁻¹ * x) = p a x := fun a s h => by simp [Y.cr a w s h]
  have pw : ∀ s : Gw w, p w ((i w s)⁻¹ * x) = s⁻¹ * p w x := fun s => by simp [Y.pi]
  have bb : ∀ s : Gw w, B ((i w s)⁻¹ * x) = B x := fun s => by rw [← map_inv, hB]
  have ea : ∀ s : Gw w, ∏ a ∈ A, e a (p a ((i w s)⁻¹ * x)) = ∏ a ∈ A, e a (p a x) := fun s =>
    Finset.prod_congr rfl fun a ha => by rw [pa a s fun h => h1 (h ▸ ha)]
  have et : ∀ s : Gw w, ∏ a ∈ T, ind (Jw a) (p a ((i w s)⁻¹ * x)) = ∏ a ∈ T, ind (Jw a) (p a x) := fun s =>
    Finset.prod_congr rfl fun a ha => by rw [pa a s fun h => h2 (h ▸ ha)]
  simp only [Finset.sum_apply, Pi.smul_apply, Th, Finset.prod_insert h1, Finset.prod_insert h2, smul_eq_mul, bb, ea, et, pw]
  rw [← cosetConvolution_indicator he (p w x), cosetConvolution_eq_sum₂ he, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring
theorem th_fs (Y : Sys i p) (hB : ∀ w s x, B (i w s * x) = B x) (he : ∀ w, IsFiniteCosetFunction (Jw w) (e w)) {S : Finset ι}
    (h0 : IsFiniteCosetFunction K (Th p Jw e B ∅ S)) : ∀ A T : Finset ι, Disjoint A T → A ∪ T = S → IsFiniteCosetFunction K (Th p Jw e B A T) := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro T _ h; rw [Finset.empty_union] at h; rwa [h]
  | insert w A hw ih =>
    intro T d h
    have h2 : w ∉ T := Finset.disjoint_left.1 d (Finset.mem_insert_self _ _)
    have f := ih (insert w T) (Finset.disjoint_insert_right.2 ⟨hw, (Finset.disjoint_insert_left.1 d).2⟩) (by
      rw [← h]; ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto)
    rw [th_step Y hB (he w) hw h2]
    exact fs_sum _ fun c _ => (f.left _).smul _
theorem th_act (M : Rp Γ) (Y : Sys i p) (hB : ∀ w s x, B (i w s * x) = B x) (he : ∀ w, IsFiniteCosetFunction (Jw w) (e w)) {S : Finset ι}
    (h0 : IsFiniteCosetFunction K (Th p Jw e B ∅ S)) {y} (hy : y ∈ fx M K) (C : ι → Prop)
    (hT : ∀ a, Tq (Jw a) (RestrictedRepAlong (i a) M) (e a) (Tq K M (Th p Jw e B ∅ S) y) = if C a then Tq K M (Th p Jw e B ∅ S) y else 0) :
    ∀ A T : Finset ι, Disjoint A T → A ∪ T = S →
      Tq K M (Th p Jw e B A T) y = if ∀ a ∈ A, C a then Tq K M (Th p Jw e B ∅ S) y else 0 := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro T _ h; rw [Finset.empty_union] at h; simp [h]
  | insert w A hw ih =>
    intro T d h
    have h2 : w ∉ T := Finset.disjoint_left.1 d (Finset.mem_insert_self _ _)
    have d' : Disjoint A (insert w T) := Finset.disjoint_insert_right.2 ⟨hw, (Finset.disjoint_insert_left.1 d).2⟩
    have u' : A ∪ insert w T = S := by
      rw [← h]; ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have f := th_fs Y hB he h0 A (insert w T) d' u'
    have I := ih (insert w T) d' u'
    have e1 : Tq K M (Th p Jw e B (insert w A) T) y = Tq (Jw w) (RestrictedRepAlong (i w) M) (e w) (Tq K M (Th p Jw e B A (insert w T)) y) := by
      rw [th_step Y hB (he w) hw h2, cosetSumOp_sum _ fun c _ => (f.left _).smul _, LinearMap.sum_apply,
        (he w).tq (he w).fin.toFinset fun c hc => (he w).fin.mem_toFinset.2 hc, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [cosetSumOp_smul (f.left _), LinearMap.smul_apply, cosetSumOp_left_translate f _ hy]; rfl
    rw [e1, I]
    by_cases c1 : ∀ a ∈ A, C a
    · rw [if_pos c1, hT w]
      by_cases c2 : C w
      · rw [if_pos c2, if_pos (by simpa [c2] using c1)]
      · rw [if_neg c2, if_neg (by simp [c2])]
    · rw [if_neg c1, map_zero, if_neg (by simp [c1])]
theorem side [Fintype ι] (M : Rp Γ) (Y : Sys i p) (hB : ∀ w s x, B (i w s * x) = B x) (he : ∀ w, IsFiniteCosetFunction (Jw w) (e w)) {g₀ : Γ}
    (hd : (UnitaryTraceComparison.dc K g₀).Finite) (h0 : Th p Jw e B ∅ Finset.univ = SimpleTraceFormula.doubleCosetIndicator₄ K g₀) :
    IsFiniteCosetFunction K (Th p Jw e B Finset.univ ∅) ∧ ∀ (N : Submodule ℂ M.Y) (y) (C : ι → Prop), IsIrreducibleSubrepresentation M N → y ∈ N → y ∈ fx M K →
      (∀ a, ∀ z ∈ N, z ∈ fx M K → Tq (Jw a) (RestrictedRepAlong (i a) M) (e a) z = if C a then z else 0) →
      Tq K M (Th p Jw e B Finset.univ ∅) y = if ∀ a, C a then hk M K g₀ y else 0 := by
  have f0 : IsFiniteCosetFunction K (Th p Jw e B ∅ Finset.univ) := h0 ▸ isFiniteCosetFunction_doubleCosetIndicator hd
  refine ⟨th_fs Y hB he f0 _ _ (by simp) (by simp), fun N y C hN hyN hy hT => ?_⟩
  have z : Tq K M (SimpleTraceFormula.doubleCosetIndicator₄ K g₀) y = hk M K g₀ y := cosetSumOp_doubleCosetIndicator hd y
  have zN : hk M K g₀ y ∈ N := by
    rw [← z, (isFiniteCosetFunction_doubleCosetIndicator hd).tq (isFiniteCosetFunction_doubleCosetIndicator hd).fin.toFinset fun c hc => (isFiniteCosetFunction_doubleCosetIndicator hd).fin.mem_toFinset.2 hc, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun c _ => N.smul_mem _ (hN.2.1 _ _ hyN)
  have zf : hk M K g₀ y ∈ fx M K := InertHeckeOperators.hecke_mem_fx M hy hd
  have := th_act M Y hB he f0 hy C (fun a => by rw [h0, z]; exact hT a _ zN zf) Finset.univ ∅ (by simp) (by simp)
  rw [this, h0, z]
  simp
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
  (L : FrameLevel₂ Z) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (u : Pl E) (t : (LocalisedAlgebra 𝔅 u)ˣ)
def DoubleCosetIndicatorLinear (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := if (∀ w, w ∉ S → w ≠ u → prW w x ∈ L.Jw w) ∧ prW u x ∈ DoubleCosetSet₃ (L.Jw u) t then 1 else 0
def DoubleCosetIndicatorHalf (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := if (∀ w ∈ W.W, w ∉ S → w ≠ u → prW w x ∈ L.Jw w) ∧ prW u x ∈ DoubleCosetSet₃ (L.Jw u) t then 1 else 0
def DoubleCosetIndicatorUnitary (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : ℂ := if (∀ v (hv : ¬ Split v), Z.prI hv g.1 ∈ L.Jv v) ∧ (∀ w ∈ W.W, w ∉ S → w ≠ u → prW w g.1 ∈ L.Jw w) ∧
  prW u g.1 ∈ DoubleCosetSet₃ (L.Jw u) t then 1 else 0
def pS : ∀ w : S, FiniteAdelicUnits₃ E 𝔅 →* (LocalisedAlgebra 𝔅 w.1)ˣ := fun w => prW w.1
def iS' (Z : Fr E n 𝔅) : ∀ w : S, (LocalisedAlgebra 𝔅 w.1)ˣ →* FiniteAdelicUnits₃ E 𝔅 := fun w => Z.inc w.1
def qS : ∀ w : S, FiniteAdelicUnitaryGroup₃ E 𝔅 →* (LocalisedAlgebra 𝔅 w.1)ˣ := fun w => LocB.pG w.1
def LevelAtPlaces₂ : ∀ w : S, Subgroup (LocalisedAlgebra 𝔅 w.1)ˣ := fun w => L.Jw w.1
variable {W S u}
def jS (Z : Fr E n 𝔅) (hS : ∀ w ∈ S, w ∈ W.W) : ∀ w : S, (LocalisedAlgebra 𝔅 w.1)ˣ →* FiniteAdelicUnitaryGroup₃ E 𝔅 := fun w => LocB.jG Z w.1 (W_spl (hS _ w.2))
theorem prod_ind {ι : Type} [Fintype ι] {G : ι → Type} [∀ a, Group (G a)] (J : ∀ a, Subgroup (G a)) (y : ∀ a, G a) :
    ∏ a, ind (J a) (y a) = if ∀ a, y a ∈ J a then 1 else 0 := by
  simp only [ind]; rw [Finset.prod_ite_zero]; simp
theorem ite_one_mul {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ∧ Q ↔ R) :
    (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if R then 1 else 0 := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q, ← h]
theorem localSystem_finiteAdelicUnits : Sys (iS' S Z) (pS (𝔅 := 𝔅) S) := ⟨fun w s => Z.inc_self _ _, fun a w s h => Z.inc_ne _ _ _ fun e => h (Subtype.ext e)⟩
theorem placeProj_splitInclusion_of_ne (hS : ∀ w ∈ S, w ∈ W.W) (a : Pl E) (ha : a ∈ W.W) (w : S) (s) (h : a ≠ w.1) : prW a (jS Z hS w s).1 = 1 :=
  LocB.localProj_splitEmbedding_of_ne Z (W_spl (hS _ w.2)) s a h fun e => W.disj _ (hS _ w.2) (e ▸ ha : cP w.1 ∈ W.W)
theorem localSystem_unitaryGroup (hS : ∀ w ∈ S, w ∈ W.W) : Sys (jS Z hS) (qS (𝔅 := 𝔅) S) :=
  ⟨fun w s => LocB.localProj_splitEmbedding Z (W_spl (hS _ w.2)) s, fun a w s h => placeProj_splitInclusion_of_ne hS a.1 (hS _ a.2) w s fun e => h (Subtype.ext e)⟩
theorem BH_iS_mul (hu : u ∉ S) (w : S) (s) (x) : DoubleCosetIndicatorLinear L S u t (iS' S Z w s * x) = DoubleCosetIndicatorLinear L S u t x := by
  have e : ∀ a, a ≠ w.1 → prW a (iS' S Z w s * x) = prW a x := fun a h => by
    rw [map_mul, show prW a (iS' S Z w s) = 1 from Z.inc_ne _ _ _ h, one_mul]
  have hw : u ≠ w.1 := fun h => hu (h ▸ w.2)
  refine if_congr ?_ rfl rfl
  rw [e u hw]
  refine and_congr_left fun _ => forall_congr' fun a => imp_congr_right fun h1 => imp_congr_right fun h2 => ?_
  rw [e a fun h => h1 (h ▸ w.2)]
theorem inertProjection_splitInclusion_eq_one {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : cP w ≠ w) (s) : Z.prI hv (LocB.jG Z w hw s).1 = 1 := by
  rw [← map_one (Z.prI hv)]
  refine pr_eq_of_prW_eq Z _ fun a ha => ?_
  rw [map_one]
  have c := conjPlace_eq_of_inert hv ha
  refine LocB.localProj_splitEmbedding_of_ne Z hw s a (fun e => hw (e ▸ c)) fun e => hw ?_
  rw [e, cPP] at c
  exact c.symm
theorem BG_jS_mul (hS : ∀ w ∈ S, w ∈ W.W) (huW : u ∈ W.W) (hu : u ∉ S) (w : S) (s) (x : FiniteAdelicUnitaryGroup₃ E 𝔅) :
    DoubleCosetIndicatorUnitary L W S u t (jS Z hS w s * x) = DoubleCosetIndicatorUnitary L W S u t x := by
  have e : ∀ a ∈ W.W, a ≠ w.1 → prW a (jS Z hS w s * x).1 = prW a x.1 := fun a ha h => by
    rw [Subgroup.coe_mul, map_mul, placeProj_splitInclusion_of_ne hS a ha w s h, one_mul]
  have hw : u ≠ w.1 := fun h => hu (h ▸ w.2)
  refine if_congr ?_ rfl rfl
  rw [e u huW hw]
  refine and_congr (forall_congr' fun v => forall_congr' fun hv => ?_) (and_congr
    (forall_congr' fun a => imp_congr_right fun h0 => imp_congr_right fun h1 => imp_congr_right fun h2 => ?_) Iff.rfl)
  · rw [Subgroup.coe_mul, map_mul, show Z.prI hv (jS Z hS w s).1 = 1 from inertProjection_splitInclusion_eq_one hv _ s, one_mul]
  · rw [e a h0 fun h => h1 (h ▸ w.2)]
theorem testFunction_eq_doubleCosetIndicator_H (hu : u ∉ S) (e) : Th (pS S) (LevelAtPlaces₂ L S) e (DoubleCosetIndicatorLinear L S u t) ∅ Finset.univ = SimpleTraceFormula.doubleCosetIndicator₄ L.J (Z.inc u t) := by
  funext x
  simp only [Th, Finset.prod_empty, mul_one, prod_ind, DoubleCosetIndicatorLinear, SimpleTraceFormula.doubleCosetIndicator₄, pS, LevelAtPlaces₂]
  refine ite_one_mul ⟨fun ⟨⟨h1, a', ha, b', hb, e⟩, h2⟩ => ?_, fun ⟨a, ha, b, hb, e⟩ => ?_⟩
  · refine ⟨Z.inc u a', (placeFactor_localAlgebra L u).iJ _ ha, (Z.inc u (a' * t))⁻¹ * x, (mem_J Z).2 fun w => ?_, by rw [map_mul]; group⟩
    by_cases c : w = u
    · subst c
      rw [map_mul, map_inv, Z.inc_self, e]
      simpa [mul_assoc] using hb
    · rw [map_mul, map_inv, Z.inc_ne _ _ _ c, inv_one, one_mul]
      by_cases m : w ∈ S
      · exact h2 ⟨w, m⟩
      · exact h1 w m c
  · have r : ∀ w, w ≠ u → prW w x ∈ L.Jw w := fun w c => by
      rw [e, map_mul, map_mul, Z.inc_ne _ _ _ c, mul_one]
      exact mul_mem ((mem_J Z).1 ha w) ((mem_J Z).1 hb w)
    refine ⟨⟨fun w _ c => r w c, prW u a, (mem_J Z).1 ha u, prW u b, (mem_J Z).1 hb u, ?_⟩, fun w => r _ fun c => hu (c ▸ w.2)⟩
    rw [e, map_mul, map_mul, Z.inc_self]
theorem splitInclusion_eq {w : Pl E} (hw : cP w ≠ w) : LocB.jG Z w hw = InertHeckeOperators.iS Z hw := MonoidHom.ext fun a => Subtype.ext rfl
theorem placeFactor_splitPlace (L : FrameLevel₂ Z) {w : Pl E} (hw : cP w ≠ w) : IsLocalProductDecomposition L.U (L.Jw w) (LocB.jG Z w hw) (LocB.pG w) := by
  rw [splitInclusion_eq]; exact placeFactor_splitUnitary L hw
theorem uni_st {b : FiniteAdelicUnitaryGroup₃ E 𝔅} {w : Pl E} (h : prW (cP w) b.1 ∈ L.Jw (cP w)) : prW w b.1 ∈ L.Jw w := by
  have := L.st (cP w) b.1⁻¹ (by rw [map_inv]; exact inv_mem h)
  rwa [LocB.uni_inv b.2, cPP] at this
theorem testFunction_eq_doubleCosetIndicator_G (hS : ∀ w ∈ S, w ∈ W.W) (huW : u ∈ W.W) (hu : u ∉ S) (e) :
    Th (qS S) (LevelAtPlaces₂ L S) e (DoubleCosetIndicatorUnitary L W S u t) ∅ Finset.univ = SimpleTraceFormula.doubleCosetIndicator₄ L.U (LocB.jG Z u (W_spl huW) t) := by
  have hc := W_spl huW
  have ne : ∀ w ∈ W.W, w ≠ u → ∀ s, prW w (LocB.jG Z u hc s).1 = 1 := fun w hw c s =>
    LocB.localProj_splitEmbedding_of_ne Z hc s w c fun e => W.disj _ huW (e ▸ hw : cP u ∈ W.W)
  funext x
  simp only [Th, Finset.prod_empty, mul_one, prod_ind, DoubleCosetIndicatorUnitary, SimpleTraceFormula.doubleCosetIndicator₄, qS, LevelAtPlaces₂]
  refine ite_one_mul ⟨fun ⟨⟨h0, h1, a', ha, b', hb, e⟩, h2⟩ => ?_, fun ⟨a, ha, b, hb, e⟩ => ?_⟩
  · have hW : ∀ w ∈ W.W, prW w ((LocB.jG Z u hc (a' * t))⁻¹ * x).1 ∈ L.Jw w := fun w hw => by
      by_cases c : w = u
      · subst c
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, LocB.localProj_splitEmbedding, e]
        simpa [mul_assoc] using hb
      · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ne w hw c, inv_one, one_mul]
        by_cases m : w ∈ S
        · exact h2 ⟨w, m⟩
        · exact h1 w hw m c
    refine ⟨LocB.jG Z u hc a', (placeFactor_splitPlace L hc).iJ _ ha, (LocB.jG Z u hc (a' * t))⁻¹ * x, ?_, by rw [map_mul]; group⟩
    refine Subgroup.mem_subgroupOf.2 (J_iff.2 ⟨fun w c => ?_, fun v hv => ?_⟩)
    · rcases (W.spec w).1 c with m | m
      · exact hW w m
      · exact uni_st L (hW _ m)
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inertProjection_splitInclusion_eq_one hv hc, inv_one, one_mul]
      exact h0 v hv
  · have ja := Subgroup.mem_subgroupOf.1 ha
    have jb := Subgroup.mem_subgroupOf.1 hb
    have ee : x.1 = a.1 * (LocB.jG Z u hc t).1 * b.1 := congrArg Subtype.val e
    have r : ∀ w ∈ W.W, w ≠ u → prW w x.1 ∈ L.Jw w := fun w hw c => by
      rw [ee, map_mul, map_mul, ne w hw c, mul_one]
      exact mul_mem ((mem_J Z).1 ja w) ((mem_J Z).1 jb w)
    refine ⟨⟨fun v hv => ?_, fun w hw _ c => r w hw c, prW u a.1, (mem_J Z).1 ja u, prW u b.1, (mem_J Z).1 jb u, ?_⟩,
      fun w => r _ (hS _ w.2) fun c => hu (c ▸ w.2)⟩
    · rw [ee, map_mul, map_mul, inertProjection_splitInclusion_eq_one hv hc, mul_one]
      exact mul_mem (prI_mem_Jv hv ja) (prI_mem_Jv hv jb)
    · rw [ee, map_mul, map_mul, LocB.localProj_splitEmbedding]
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open UnitaryBaseChange.LocA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
open AdelicMatching InertHeckeOperators
section tr
variable {G1 G2 : Type} [Group G1] [Group G2] (θ : G1 ≃* G2) {J : Subgroup G1} {J' : Subgroup G2} {f : G2 → ℂ}
theorem bij_q (hJ : J' = J.map θ.toMonoidHom) :
    Function.Bijective fun c : G1 ⧸ J => ((θ c.out : G2) : G2 ⧸ J') := by
  have mem : ∀ x, θ x ∈ J' ↔ x ∈ J := fun x => by
    rw [hJ]; exact ⟨fun ⟨a, ha, e⟩ => (θ.injective e : a = x) ▸ ha, fun h => ⟨x, h, rfl⟩⟩
  refine ⟨fun c c' h => ?_, fun d => ⟨((θ.symm d.out : G1) : G1 ⧸ J), ?_⟩⟩
  · have h' := QuotientGroup.eq.1 h
    rw [← map_inv, ← map_mul, mem] at h'
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
    exact QuotientGroup.eq.2 h'
  · obtain ⟨k, hk, e⟩ := out_mk J (θ.symm d.out)
    show ((θ ((θ.symm d.out : G1) : G1 ⧸ J).out : G2) : G2 ⧸ J') = d
    rw [e, map_mul, θ.apply_symm_apply]
    exact (QuotientGroup.eq.2 (by simpa using (mem k).2 hk) : ((d.out * θ k : G2) : G2 ⧸ J') = d.out).trans (QuotientGroup.out_eq' d)
theorem fs_tr (hJ : J' = J.map θ.toMonoidHom) (hf : IsFiniteCosetFunction J' f) : IsFiniteCosetFunction J fun x => f (θ x) := ⟨fun k hk x => by
    rw [map_mul, hf.ri _ (hJ ▸ ⟨k, hk, rfl⟩)], by
  refine (hf.fin.preimage (bij_q θ hJ).1.injOn).subset fun c hc => ?_
  show f (Quotient.out _) ≠ 0
  rw [apply_out_of_right_invariant hf.ri]; exact hc⟩
theorem cosetSumOp_comp_mulEquiv (hJ : J' = J.map θ.toMonoidHom) (hf : IsFiniteCosetFunction J' f) (σ : Rp G2) {z} (hz : z ∈ fx σ J') :
    Tq J ⟨σ.Y, σ.π.comp θ.toMonoidHom⟩ (fun x => f (θ x)) z = Tq J' σ f z := by
  rw [(fs_tr θ hJ hf).cosetSumOp_apply, hf.cosetSumOp_apply, ← finsum_comp (g := fun d : G2 ⧸ J' => f d.out • σ.π d.out z) _ (bij_q θ hJ)]
  refine finsum_congr fun c => ?_
  exact (apply_out_of_right_invariant (K := J') (s := fun x => f x • σ.π x z) (fun k hk x => by
    rw [hf.ri k hk, map_mul, Module.End.mul_apply, (InertHeckeOperators.mem_fixedVectors_iff₄ σ).1 hz k hk]) _).symm
end tr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem tgB (w : Pl E) : IsTopologicalRing (LocalisedAlgebra 𝔅 w) :=
  have : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  IsModuleTopology.isTopologicalRing (Fv E w) _
attribute [local instance] tgB
theorem isCompact_level₂ (L : FrameLevel₂ Z) (w : Pl E) : IsCompact (L.Jw w : Set (LocalisedAlgebra 𝔅 w)ˣ) :=
  (Z.K_cpt w).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (L.op w).1) (L.op w).2
theorem e_at (L : FrameLevel₂ Z) {MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {MH : Rp (FiniteAdelicUnits₃ E 𝔅)} (hG : IsSmoothAdmissibleUnitarisable MG) (hH : IsSmoothAdmissibleUnitarisable MH) {w : Pl E} (hw : cP w ≠ w)
    {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} (h₀ : ρ.Good) (a₀ : SymplecticTransfer.Admis ρ.π) {f : (LocalisedAlgebra 𝔅 w)ˣ → ℂ} (hl : ∀ k ∈ L.Jw w, ∀ x, f (k * x) = f x)
    (hf : IsFiniteCosetFunction (L.Jw w) f) (h1 : ∀ y ∈ fx ρ (L.Jw w), Tq (L.Jw w) ρ f y = y) :
    ∃ e, (∀ k ∈ L.Jw w, ∀ x, e (k * x) = e x) ∧ IsFiniteCosetFunction (L.Jw w) e ∧ e ∈ LeftTranslateSpan f ∧
      (∀ N, IsIrreducibleSubrepresentation MH N → ∀ z ∈ N, z ∈ fx MH L.J → Tq (L.Jw w) (RestrictedRepAlong (Z.inc w) MH) e z = if IsUnitsLocalComponent MH N w ρ then z else 0) ∧
      ∀ N, IsIrreducibleSubrepresentation MG N → ∀ z ∈ N, z ∈ fx MG L.U →
        Tq (L.Jw w) (RestrictedRepAlong (LocB.jG Z w hw) MG) e z = if IsSplitLocalComponent₂ MG N w ρ then z else 0 := by
  have ho := (L.op w).1
  have hc := isCompact_level₂ L w
  have oH := (level_isOpen_and_isCompact L).1
  have oG : IsOpen (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := (level_isOpen_and_isCompact L).1.preimage continuous_subtype_val
  obtain ⟨ι₁, _, F₁, f1, k1⟩ := fam MH (LocB.localSplitting_finiteAdelicUnits Z w) hH ho hc oH (placeFactor_localAlgebra L w) ρ h₀
  obtain ⟨ι₂, _, F₂, f2, k2⟩ := fam MG (LocB.localSplitting_unitary_split Z hw) hG ho hc oG (placeFactor_splitPlace L hw) ρ h₀
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := local_e ho hc hl hf h₀ a₀ h1 (Sum.elim F₁ F₂) (by rintro (i | i); exacts [f1 i, f2 i])
  refine ⟨e, e1, e2, e3, fun N hN z hz hzf => ?_, fun N hN z hz hzf => ?_⟩
  · by_cases c : IsUnitsLocalComponent MH N w ρ
    · rw [if_pos c]
      simpa using iso_act MH (LocB.localSplitting_finiteAdelicUnits Z w) ho hc hN ((LocB.localComponent_units_iff_occurs Z MH N w ρ).1 c) e2 1
        (fun y hy => by rw [e4 y hy, one_smul]) hz ((placeFactor_localAlgebra L w).mem_fx_comp_local MH hzf)
    · rw [if_neg c]
      exact k1 e e2 (fun i => e5 (.inl i)) N hN (fun h => c ((LocB.localComponent_units_iff_occurs Z MH N w ρ).2 h)) z hz hzf
  · by_cases c : IsSplitLocalComponent₂ MG N w ρ
    · rw [if_pos c]
      simpa using iso_act MG (LocB.localSplitting_unitary_split Z hw) ho hc hN ((LocB.localComponent_unitary_iff_occurs Z MG N hw ρ).1 c) e2 1
        (fun y hy => by rw [e4 y hy, one_smul]) hz ((placeFactor_splitPlace L hw).mem_fx_comp_local MG hzf)
    · rw [if_neg c]
      exact k2 e e2 (fun i => e5 (.inr i)) N hN (fun h => c ((LocB.localComponent_unitary_iff_occurs Z MG N hw ρ).2 h)) z hz hzf
def glE {w : Pl E} (hw : w ∉ Z.SB) : (LocalisedAlgebra 𝔅 w)ˣ ≃* GLv (Fin (2 * n + 1)) w := Units.mapEquiv (Z.ψ w hw).toRingEquiv.toMulEquiv
theorem frameEquiv_apply₂ {w : Pl E} (hw : w ∉ Z.SB) (x) : glE hw x = Z.gl hw x := rfl
theorem gl_cont {w : Pl E} (hw : w ∉ Z.SB) : Continuous (glE (Z := Z) hw) := by
  have : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  have : IsModuleTopology (Fv E w) (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w)) :=
    inferInstanceAs (IsModuleTopology (Fv E w) (Fin (2 * n + 1) → Fin (2 * n + 1) → Fv E w))
  exact Units.continuous_map (IsModuleTopology.continuous_of_linearMap (Z.ψ w hw).toLinearMap)
theorem gl_cont' {w : Pl E} (hw : w ∉ Z.SB) : Continuous (glE (Z := Z) hw).symm := by
  have : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  have : IsModuleTopology (Fv E w) (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w)) :=
    inferInstanceAs (IsModuleTopology (Fv E w) (Fin (2 * n + 1) → Fin (2 * n + 1) → Fv E w))
  exact Units.continuous_map (IsModuleTopology.continuous_of_linearMap (Z.ψ w hw).symm.toLinearMap)
def HasCuspidalTranslates {w : Pl E} (hw : w ∉ Z.SB) (f : (LocalisedAlgebra 𝔅 w)ˣ → ℂ) : Prop := ∀ e ∈ LeftTranslateSpan f, ∀ (C : ℂ) (y₀ : (LocalisedAlgebra 𝔅 w)ˣ)
  (i : GLv (Fin (2 * n + 1)) w → (LocalisedAlgebra 𝔅 w)ˣ), (∀ g, Z.gl hw (i g) = g) → SimpleTraceFormula.CuspLoc fun g => C * e (y₀ * i g)
theorem cs_of {w : Pl E} (hw : w ∉ Z.SB) {f : GLv (Fin (2 * n + 1)) w → ℂ}
    (hP : ∀ (s : Finset (GLv (Fin (2 * n + 1)) w)) (a : GLv (Fin (2 * n + 1)) w → ℂ), SimpleTraceFormula.CuspLoc fun g => ∑ h ∈ s, a h * f (h * g)) :
    HasCuspidalTranslates (Z := Z) hw fun x => f (glE hw x) := fun e he C y₀ i hi => by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 he
  let θ : (LocalisedAlgebra 𝔅 w)ˣ → GLv (Fin (2 * n + 1)) w := fun h => glE hw (h * y₀)
  have inj : Function.Injective θ := fun a b h => mul_right_cancel ((glE hw).injective h)
  have := hP (c.support.image θ) fun h' => C * c (Function.invFun θ h')
  convert this using 2 with g
  rw [Finset.sum_image inj.injOn, Finsupp.sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e1 : θ h * g = glE hw (h * (y₀ * i g)) := by
    rw [← mul_assoc, map_mul (glE hw) _ (i g), frameEquiv_apply₂ hw (i g), hi]
  rw [Function.leftInverse_invFun inj h, e1]
  simp [mul_assoc]
theorem admis_tr {w : Pl E} (hw : w ∉ Z.SB) {σ : Rp (GLv (Fin (2 * n + 1)) w)} {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} (hs : SymplecticTransfer.Smooth σ.π)
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (Z.pull hw σ)) (ha : SymplecticTransfer.Admis ρ.π) : SymplecticTransfer.Admis σ.π := by
  refine ⟨hs, fun J hJ => ?_⟩
  obtain ⟨e, he⟩ := h
  obtain ⟨Wd, wf, wh⟩ := ha.2 (J.comap (glE (Z := Z) hw).toMonoidHom) (hJ.preimage (gl_cont hw))
  refine ⟨Wd.map e.toLinearMap, inferInstance, fun y hy => ?_⟩
  refine ⟨e.symm y, wh _ fun j hj => ?_, by simp⟩
  refine e.injective ?_
  rw [he]
  simp only [LinearEquiv.apply_symm_apply]
  exact hy _ hj
theorem f_cusp (sco : SimpleTraceFormula.SupercuspidalCoefficients) (L : FrameLevel₂ Z) {w : Pl E} (hw : w ∉ Z.SB) {σ : Rp (GLv (Fin (2 * n + 1)) w)} {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ}
    (hσ : AutomorphicRepresentationsGL.SC σ) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (Z.pull hw σ)) (ha : SymplecticTransfer.Admis ρ.π) :
    ∃ f : (LocalisedAlgebra 𝔅 w)ˣ → ℂ, (∀ k ∈ L.Jw w, ∀ x, f (k * x) = f x) ∧ IsFiniteCosetFunction (L.Jw w) f ∧
      (∀ y ∈ fx ρ (L.Jw w), Tq (L.Jw w) ρ f y = y) ∧ HasCuspidalTranslates hw f := by
  let θ := glE (Z := Z) hw
  let J' := (L.Jw w).map θ.toMonoidHom
  have oJ : IsOpen (J' : Set (GLv (Fin (2 * n + 1)) w)) := by
    have : (J' : Set (GLv (Fin (2 * n + 1)) w)) = θ.symm ⁻¹' (L.Jw w : Set (LocalisedAlgebra 𝔅 w)ˣ) := Set.ext fun x =>
      ⟨fun ⟨a, ha, e⟩ => by
        show θ.symm x ∈ L.Jw w
        rw [← e]; simpa using ha, fun h => ⟨θ.symm x, h, by simp⟩⟩
    rw [this]
    exact (L.op w).1.preimage (gl_cont' hw)
  have lk : J' ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := fun x ⟨a, ha, e⟩ => by
    rw [← e]; exact (Z.K_spl w hw a).1 ((L.op w).2 ha)
  obtain ⟨f, a, b, c, d⟩ := projector_cuspidal sco E w (2 * n + 1) σ J' (by omega) hσ (admis_tr hw hσ.2.1.1 h ha) oJ lk
  refine ⟨fun x => f (θ x), fun k hk x => ?_, fs_tr θ rfl b, fun y hy => ?_, cs_of hw d⟩
  · show f (θ (k * x)) = f (θ x)
    rw [map_mul]; exact a _ ⟨k, hk, rfl⟩ _
  · obtain ⟨e, he⟩ := h
    have m : e y ∈ fx σ J' := (InertHeckeOperators.mem_fixedVectors_iff₄ σ).2 fun j ⟨a, ha, q⟩ => by
      rw [← q]
      have := he a y
      rw [(InertHeckeOperators.mem_fixedVectors_iff₄ ρ).1 hy a ha] at this
      exact this.symm
    have := map_cosetSumOp (R := ρ) (R' := Z.pull hw σ) (fs_tr θ rfl b) e.toLinearMap he y
    exact e.injective (this.trans ((cosetSumOp_comp_mulEquiv θ rfl b σ m).trans (c _ m)))
end UnitaryBaseChange.CosetSumOperator
end
end
section
open Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics UnitaryBaseChange.LocalDoubleCosetMatching
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ}
def m0 (N : ℕ) : Fin N → ℤ := fun i => -(i : ℤ)
def o0 (N : ℕ) : Fin N → ℤ := fun i => (i : ℤ)
variable (v) in
theorem Iw_eq_IwS : AutomorphicRepresentationsGL.Iw v N = OrderedIwahoriSubgroup v (o0 N) := by
  ext g
  rw [SimpleTraceFormula.Iw.mem_I, mem_orderedIwahoriSubgroup_iff]
  unfold SimpleTraceFormula.Iw.IsIwahoriElement₂
  refine and_congr_right' (forall₂_congr fun a b => ?_)
  rw [SymplecticTransfer.norm_lt_one_iff]
  refine imp_congr_left ?_
  simp only [o0, Nat.cast_lt, Fin.val_fin_lt]
theorem iwahori_factorisation_congruence (ℓ : ℕ) {j : GL (Fin N) (Fv F v)} (hj : j ∈ OrderedIwahoriSubgroup v (o0 N))
    (h : ∀ a c, m0 N c < m0 N a → ‖j.val a c‖ ≤ (qv v)⁻¹ ^ ℓ) :
    ∃ n ∈ OrderedIwahoriSubgroup v (o0 N) ⊓ unipotentRadicalGL (m0 N) (Fv F v), ∃ m ∈ OrderedIwahoriSubgroup v (o0 N) ⊓ weightLeviGL v (m0 N),
      ∃ n' ∈ OrderedIwahoriSubgroup v (o0 N) ⊓ unipotentRadicalGL (-m0 N) (Fv F v), n ∈ PrincipalCongruenceSubgroupGL v (Fin N) ℓ ∧ j = n * m * n' := by
  have hμ : ∀ a b, o0 N a ≤ o0 N b → m0 N b ≤ m0 N a := fun a b e => by simp only [o0, m0] at *; omega
  refine iwahori_factorisation_congruence₂ (J := OrderedIwahoriSubgroup v (o0 N)) (r := 1) (fun g hg => hg.1) (fun g hg a b e => hg.2 a b (by
      by_contra h'; have := hμ a b (by omega); omega)) (fun u hu hur => ⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩,
      fun a b e => ?_⟩) (fun p hp l el el' => ⟨mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩, fun a b e => ?_⟩) hj
    (pow_le_one₀ (inv_residueCard_pos₂ v).le qv_inv_le_one₂) h
  · have : u.val a b = (u.val - 1) a b + (1 : Matrix (Fin N) (Fin N) (Fv F v)) a b := by simp
    rw [this]; exact norm_add_le_of_le_local (hur a b) (IsIntegralMatrix₃.one a b)
  · rw [(mem_unipotentRadicalGL.1 hu).det, norm_one]
  · rw [(mem_unipotentRadicalGL.1 hu) a b (hμ b a e.le), one_apply_ne (by rintro rfl; omega), norm_zero]
    exact (inv_residueCard_pos₂ v).le
  · rw [el]; exact (norm_levM_le _ _ a b).trans ((mem_integralGLSubgroup.1 hp.1).1 a b)
  · rw [el']; exact (norm_levM_le _ _ a b).trans ((mem_integralGLSubgroup.1 hp.1).2 a b)
  · rw [el]; exact (norm_levM_le _ _ a b).trans (hp.2 a b e)
theorem lt_of_m0 {x y : Fin N} (h : m0 N y < m0 N x) : x < y := by
  simp only [m0] at h
  exact Fin.lt_def.2 (by omega)
theorem norm_tau (k : ℤ) : ‖(unif v ^ k : (Fv F v)ˣ).val‖ = qv v ^ (-k) := norm_unif_zpow v k
theorem norm_tau_inv (k : ℤ) : ‖((unif v ^ k : (Fv F v)ˣ)⁻¹).val‖ = qv v ^ k := by
  rw [← _root_.zpow_neg, norm_tau, neg_neg]
theorem tau_le {a : Fin N → ℤ} (ha : StrictAnti a) {x y : Fin N} (h : m0 N y < m0 N x) :
    ‖(unif v ^ a x : (Fv F v)ˣ).val‖ * ‖((unif v ^ a y : (Fv F v)ˣ)⁻¹).val‖ ≤ (qv v)⁻¹ := by
  have h1 := ha (lt_of_m0 h)
  have hq := one_lt_residueCard₇ v
  rw [norm_tau, norm_tau_inv, ← zpow_add₀ (residueCard_pos₃ v).ne', ← _root_.zpow_neg_one]
  exact zpow_le_zpow_right₀ hq.le (by omega)
theorem tau_mono {a : Fin N → ℤ} (ha : StrictAnti a) {x y : Fin N} (h : m0 N y < m0 N x) :
    ‖(unif v ^ a x : (Fv F v)ˣ).val‖ ≤ ‖(unif v ^ a y : (Fv F v)ˣ).val‖ := by
  have h1 := ha (lt_of_m0 h)
  rw [norm_tau, norm_tau]
  exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)
theorem ctxI {a : Fin N → ℤ} (ha : StrictAnti a) : Ctx (AutomorphicRepresentationsGL.Iw v N) (m0 N) (fun i => unif v ^ a i) := by
  rw [Iw_eq_IwS]
  refine ⟨fun g hg => hg.1, ?_, fun ℓ j hj h => iwahori_factorisation_congruence ℓ hj h, fun n hn => (Subgroup.mem_inf.1 (dgI_conj_mem_orderedIwahori_inf_radGL _
    (fun x y h => tau_mono ha h) hn)).1, fun n hn => ?_, fun x y h => tau_le ha h, fun x y e => ?_⟩
  · rw [← Iw_eq_IwS]; exact SimpleTraceFormula.Iw.I_cpt
  · have hτ : ∀ x y, (-m0 N) y < (-m0 N) x → ‖((unif v ^ a x : (Fv F v)ˣ)⁻¹).val‖ ≤ ‖((unif v ^ a y : (Fv F v)ˣ)⁻¹).val‖ := fun x y h => by
      have h1 := ha (lt_of_m0 (x := y) (y := x) (by simpa using h))
      rw [norm_tau_inv, norm_tau_inv]
      exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le h1.le
    have h := dgI_conj_mem_orderedIwahori_inf_radGL (o := o0 N) (μ := -m0 N) (fun i => (unif v ^ a i : (Fv F v)ˣ)⁻¹) hτ hn
    rw [← dgI_inv, inv_inv] at h
    exact (Subgroup.mem_inf.1 h).1
  · have : x = y := by
      simp only [m0, neg_inj] at e
      exact Fin.ext (by omega)
    rw [this]
theorem iwahori_act_inv : Act (AutomorphicRepresentationsGL.Iw v N) (m0 N) (fun x => x⁻¹) where
  anti x y := mul_inv_rev x y
  invol x := inv_inv x
  cont := continuous_inv
  memN _ n hn hl := ⟨inv_mem hn, inv_mem hl⟩
  memN' _ n hn hl := ⟨inv_mem hn, inv_mem hl⟩
theorem diag_unit {m : GL (Fin N) (Fv F v)} (hK : m ∈ IntegralGLSubgroup v (Fin N)) (hm : m ∈ weightLeviGL v (m0 N)) (i : Fin N) :
    ‖m.val i i‖ = 1 := by
  have hne : ∀ x y : Fin N, x ≠ y → m0 N x ≠ m0 N y := fun x y h e => h (by
    simp only [m0, neg_inj] at e
    exact Fin.ext (by omega))
  have h1 : (m.val * (m⁻¹).val) i i = 1 := by rw [← Units.val_mul]; simp
  rw [mul_apply, Finset.sum_eq_single i (fun c _ hc => by
    rw [mem_weightLeviGL.1 hm i c (hne _ _ hc.symm), zero_mul]) (by simp)] at h1
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one] at h2
  have a1 : ‖m.val i i‖ ≤ 1 := (mem_integralGLSubgroup.1 hK).1 i i
  have a2 : ‖(m⁻¹).val i i‖ ≤ 1 := (mem_integralGLSubgroup.1 hK).2 i i
  nlinarith [norm_nonneg (m.val i i), norm_nonneg ((m⁻¹).val i i)]
theorem pReg : IwahoriDoubleCosetSeparable := by
  rintro F _ _ v n a ha g ⟨j₁, h₁, j₂, h₂, rfl⟩
  obtain ⟨y, hy, m, hm, e⟩ := claimA (ctxI ha) iwahori_act_inv h₁ h₂
  obtain ⟨mI, mL⟩ := Subgroup.mem_inf.1 hm
  have hK : m ∈ IntegralGLSubgroup v (Fin n) := SimpleTraceFormula.Iw.I_le mI
  have e1 : (j₁ * SymplecticTransfer.tμ _ v a * j₂).val.charpoly = (dgI (fun i => unif v ^ a i) * m).val.charpoly := by
    have h := Matrix.charpoly_units_conj y⁻¹ (j₁ * SymplecticTransfer.tμ _ v a * j₂).val
    rw [← Matrix.coe_units_inv, inv_inv] at h
    rw [← h, ← e]
    exact congrArg Matrix.charpoly rfl
  have hne : ∀ x y : Fin n, x ≠ y → m0 n x ≠ m0 n y := fun x y h e => h (by
    simp only [m0, neg_inj] at e
    exact Fin.ext (by omega))
  have e2 : (dgI (fun i => unif v ^ a i) * m).val =
      diagonal fun i => (unif v ^ a i : (Fv F v)ˣ).val * m.val i i := by
    ext x z
    rw [Units.val_mul, show (dgI fun i => unif v ^ a i).val = diagonal fun i => (unif v ^ a i : (Fv F v)ˣ).val from rfl,
      diagonal_mul]
    by_cases h : x = z
    · subst h; simp
    · rw [mem_weightLeviGL.1 mL x z (hne _ _ h), diagonal_apply_ne _ h, mul_zero]
  rw [e1, e2, Matrix.charpoly_of_isUpperTriangular _ (blockTriangular_diagonal _)]
  simp only [diagonal_apply_eq]
  refine (separable_prod_X_sub_C_iff).2 fun x z h => ?_
  have h2 : ‖(unif v ^ a x : (Fv F v)ˣ).val * m.val x x‖ = ‖(unif v ^ a z : (Fv F v)ˣ).val * m.val z z‖ := congrArg norm h
  rw [norm_mul, norm_mul, diag_unit hK mL, diag_unit hK mL, mul_one, mul_one, norm_tau, norm_tau] at h2
  have := zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' h2
  exact ha.injective (by omega)
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
  (L : FrameLevel₂ Z) {W : UnitaryTraceComparison.Half E} {S : Finset (Pl E)} {u : Pl E} (t : (LocalisedAlgebra 𝔅 u)ˣ) (e : ∀ w : S, (LocalisedAlgebra 𝔅 w.1)ˣ → ℂ)
def HeckeProjectorTestFunction (W : UnitaryTraceComparison.Half E) (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := DoubleCosetIndicatorHalf L W S u t x * ∏ a : S, e a (prW a.1 x)
theorem thH (hS : ∀ w ∈ S, w ∈ W.W) (huW : u ∈ W.W) (x) : Th (pS S) (LevelAtPlaces₂ L S) e (DoubleCosetIndicatorLinear L S u t) Finset.univ ∅ x =
    if ∀ w ∉ W.W, prW w x ∈ L.Jw w then HeckeProjectorTestFunction L t e W x else 0 := by
  simp only [Th, Finset.prod_empty, mul_one, HeckeProjectorTestFunction, pS]
  by_cases c : ∀ w ∉ W.W, prW w x ∈ L.Jw w
  · rw [if_pos c]
    congr 1
    refine if_congr ⟨fun ⟨a, b⟩ => ⟨fun w _ h1 h2 => a w h1 h2, b⟩, fun ⟨a, b⟩ => ⟨fun w h1 h2 => ?_, b⟩⟩ rfl rfl
    by_cases m : w ∈ W.W
    · exact a w m h1 h2
    · exact c w m
  · rw [if_neg c, DoubleCosetIndicatorLinear, if_neg fun ⟨a, _⟩ => c fun w m => a w (fun h => m (hS _ h)) (fun h => m (h ▸ huW)), zero_mul]
theorem thG (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : Th (qS S) (LevelAtPlaces₂ L S) e (DoubleCosetIndicatorUnitary L W S u t) Finset.univ ∅ g =
    if ∀ v (hv : ¬ Split v), Z.prI hv g.1 ∈ L.Jv v then HeckeProjectorTestFunction L t e W g.1 else 0 := by
  simp only [Th, Finset.prod_empty, mul_one, HeckeProjectorTestFunction]
  by_cases c : ∀ v (hv : ¬ Split v), Z.prI hv g.1 ∈ L.Jv v
  · rw [if_pos c]
    congr 1
    exact if_congr ⟨fun h => h.2, fun h => ⟨c, h⟩⟩ rfl rfl
  · rw [if_neg c, DoubleCosetIndicatorUnitary, if_neg fun h => c h.1, zero_mul]
theorem dcL {G : Type} [Group G] {J : Subgroup G} {s k z : G} (hk : k ∈ J) : k * z ∈ DoubleCosetSet₃ J s ↔ z ∈ DoubleCosetSet₃ J s :=
  ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨k * a, mul_mem hk ha, b, hb, by rw [e]; group⟩⟩
theorem dcR {G : Type} [Group G] {J : Subgroup G} {s k z : G} (hk : k ∈ J) : z * k ∈ DoubleCosetSet₃ J s ↔ z ∈ DoubleCosetSet₃ J s :=
  ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by rw [← mul_assoc, ← e]; group⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k, mul_mem hb hk, by rw [e]; group⟩⟩
theorem BW_mul_left_of_mem {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J) (x) : DoubleCosetIndicatorHalf L W S u t (j * x) = DoubleCosetIndicatorHalf L W S u t x := by
  refine if_congr ?_ rfl rfl
  rw [map_mul, dcL ((mem_J Z).1 hj u)]
  refine and_congr_left fun _ => forall_congr' fun w => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [map_mul, Subgroup.mul_mem_cancel_left _ ((mem_J Z).1 hj w)]
theorem BW_mul_right_of_mem {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J) (x) : DoubleCosetIndicatorHalf L W S u t (x * j) = DoubleCosetIndicatorHalf L W S u t x := by
  refine if_congr ?_ rfl rfl
  rw [map_mul, dcR ((mem_J Z).1 hj u)]
  refine and_congr_left fun _ => forall_congr' fun w => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [map_mul, Subgroup.mul_mem_cancel_right _ ((mem_J Z).1 hj w)]
theorem FF_congr_of_prW_eq (hS : ∀ w ∈ S, w ∈ W.W) (huW : u ∈ W.W) {x y : FiniteAdelicUnits₃ E 𝔅} (h : ∀ w ∈ W.W, prW w x = prW w y) :
    HeckeProjectorTestFunction L t e W x = HeckeProjectorTestFunction L t e W y := by
  have a : DoubleCosetIndicatorHalf L W S u t x = DoubleCosetIndicatorHalf L W S u t y := by
    refine if_congr ?_ rfl rfl
    rw [h u huW]
    exact and_congr_left fun _ => forall_congr' fun w => imp_congr_right fun m => imp_congr_right fun _ => imp_congr_right fun _ => by rw [h w m]
  rw [HeckeProjectorTestFunction, HeckeProjectorTestFunction, a]
  congr 1
  exact Finset.prod_congr rfl fun a _ => by rw [h _ (hS _ a.2)]
theorem heckeProjectorTestFunction_biInvariant (h1 : ∀ w : S, ∀ k ∈ L.Jw w.1, ∀ x, e w (k * x) = e w x) (h2 : ∀ w, IsFiniteCosetFunction (L.Jw w.1) (e w)) {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J)
    (x) : HeckeProjectorTestFunction L t e W (j * x) = HeckeProjectorTestFunction L t e W x ∧ HeckeProjectorTestFunction L t e W (x * j) = HeckeProjectorTestFunction L t e W x := by
  constructor
  · rw [HeckeProjectorTestFunction, HeckeProjectorTestFunction, BW_mul_left_of_mem L t hj]
    congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [map_mul, h1 a _ ((mem_J Z).1 hj _)]
  · rw [HeckeProjectorTestFunction, HeckeProjectorTestFunction, BW_mul_right_of_mem L t hj]
    congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [map_mul, (h2 a).ri _ ((mem_J Z).1 hj _)]
theorem fin_of {W : UnitaryTraceComparison.Half E} {P F : FiniteAdelicUnits₃ E 𝔅 → ℂ} (hP : IsFiniteCosetFunction L.J P) (h : ∀ x, P x = if ∀ w ∉ W.W, prW w x ∈ L.Jw w then F x else 0)
    (dep : ∀ x y, (∀ w ∈ W.W, prW w x = prW w y) → F x = F y) :
    ∃ X : Finset (FiniteAdelicUnits₃ E 𝔅), ∀ y, F y ≠ 0 → ∃ x ∈ X, ∀ w ∈ W.W, prW w (x⁻¹ * y) ∈ L.Jw w := by
  refine ⟨hP.fin.toFinset.image fun c => c.out, fun y hy => ?_⟩
  obtain ⟨y', hy'⟩ := Z.glue (fun w => if w ∈ W.W then prW w y else 1) ((Z.ae y).mono fun w h => by
    by_cases m : w ∈ W.W
    · simpa [m] using h
    · simp [m, one_mem])
  have d : ∀ w ∈ W.W, prW w y' = prW w y := fun w m => by rw [hy']; simp [m]
  have p0 : P y' ≠ 0 := by
    rw [h, if_pos fun w m => by rw [hy']; simp [m, one_mem], dep _ _ d]
    exact hy
  obtain ⟨k, hk, q⟩ := out_mk L.J y'
  refine ⟨((y' : FiniteAdelicUnits₃ E 𝔅 ⧸ L.J)).out, Finset.mem_image.2 ⟨_, hP.fin.mem_toFinset.2 (by
    show P (Quotient.out _) ≠ 0
    rw [q, hP.ri k hk]; exact p0), rfl⟩, fun w m => ?_⟩
  rw [q, map_mul, map_inv, map_mul, ← d w m]
  simpa using inv_mem ((mem_J Z).1 hk w)
theorem reg_of (hu : u ∉ Z.SB) (hI : L.Jw u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu)) {a : Fin (2 * n + 1) → ℤ} (ha : StrictAnti a)
    (ht : Z.gl hu t = SymplecticTransfer.tμ _ u a) {x : (LocalisedAlgebra 𝔅 u)ˣ} (hx : x ∈ DoubleCosetSet₃ (L.Jw u) t) : (Z.gl hu x).val.charpoly.Separable := by
  obtain ⟨p, hp, q, hq, e⟩ := hx
  rw [hI] at hp hq
  exact pReg E u _ a ha _ ⟨_, hp, _, hq, by rw [e, map_mul, map_mul, ht]⟩
theorem cuspLoc_heckeProjectorTestFunction (hu : u ∉ S) (a₀ : S) (hw : a₀.1 ∉ Z.SB) {f} (hc : HasCuspidalTranslates hw f) (he : e a₀ ∈ LeftTranslateSpan f) (y : FiniteAdelicUnits₃ E 𝔅)
    (i : GLv (Fin (2 * n + 1)) a₀.1 → (LocalisedAlgebra 𝔅 a₀.1)ˣ) (hi : ∀ g, Z.gl hw (i g) = g) :
    SimpleTraceFormula.CuspLoc fun g => HeckeProjectorTestFunction L t e W (y * Z.inc a₀.1 (i g)) := by
  have pr : ∀ (s : (LocalisedAlgebra 𝔅 a₀.1)ˣ) (a : Pl E), a ≠ a₀.1 → prW a (y * Z.inc a₀.1 s) = prW a y := fun s a h => by
    rw [map_mul, Z.inc_ne _ _ _ h, mul_one]
  have bw : ∀ s, DoubleCosetIndicatorHalf L W S u t (y * Z.inc a₀.1 s) = DoubleCosetIndicatorHalf L W S u t y := fun s => by
    refine if_congr ?_ rfl rfl
    rw [pr s u fun h => hu (h ▸ a₀.2)]
    exact and_congr_left fun _ => forall_congr' fun w => imp_congr_right fun _ => imp_congr_right fun m => imp_congr_right fun _ => by
      rw [pr s w fun h => m (h ▸ a₀.2)]
  have key : ∀ s, HeckeProjectorTestFunction L t e W (y * Z.inc a₀.1 s) =
      (DoubleCosetIndicatorHalf L W S u t y * ∏ a ∈ Finset.univ.erase a₀, e a (prW a.1 y)) * e a₀ (prW a₀.1 y * s) := fun s => by
    rw [HeckeProjectorTestFunction, bw, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
      Finset.prod_congr rfl fun a ha => by rw [pr s a.1 fun h => (Finset.mem_erase.1 ha).1 (Subtype.ext h)], map_mul, Z.inc_self]
    ring
  simp only [key]
  exact hc _ he _ _ i hi
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open CosetSumOperator AdelicMatching InertHeckeOperators
attribute [local instance] tgB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem f_plain (L : FrameLevel₂ Z) (w : Pl E) (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) : ∃ f : (LocalisedAlgebra 𝔅 w)ˣ → ℂ, (∀ k ∈ L.Jw w, ∀ x, f (k * x) = f x) ∧
    IsFiniteCosetFunction (L.Jw w) f ∧ ∀ y ∈ fx ρ (L.Jw w), Tq (L.Jw w) ρ f y = y := by
  have ho := (L.op w).1
  have hc := isCompact_level₂ L w
  have fi := fs_ind le_rfl ho hc
  have np : (nc (L.Jw w) (L.Jw w) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (nc_pos_of_isOpen_of_isCompact le_rfl ho hc).ne'
  refine ⟨(nc (L.Jw w) (L.Jw w) : ℂ)⁻¹ • ind (L.Jw w), fun k hk x => ?_, fi.smul _, fun y hy => ?_⟩
  · simp [ind_left hk]
  · rw [cosetSumOp_smul fi, LinearMap.smul_apply, cosetSumOp_indicator_eq_index_smul le_rfl ho hc hy, smul_smul, inv_mul_cancel₀ np, one_smul]
theorem proj : ExistsTypeProjector := fun _ _ _ _ sco E _ _ _ n 𝔅 _ _ _ _ _ A Z hE hn W u c MG MH hG hH huW hu L hLu hK S ρ huS hcS hρ hcu a ha => by
  have hS : ∀ w ∈ S, w ∈ W.W := fun w h => (hρ w h).1
  have hsp : ∀ w : S, cP w.1 ≠ w.1 := fun w => W_spl (hS _ w.2)
  have hc : cP u ≠ u := W_spl huW
  have hf : ∀ w : S, ∃ f : (LocalisedAlgebra 𝔅 w.1)ˣ → ℂ, (∀ k ∈ L.Jw w.1, ∀ x, f (k * x) = f x) ∧ IsFiniteCosetFunction (L.Jw w.1) f ∧
      (∀ y ∈ fx (ρ w.1) (L.Jw w.1), Tq (L.Jw w.1) (ρ w.1) f y = y) ∧ ∀ m : w.1 ∈ c, ∃ hb : w.1 ∉ Z.SB, HasCuspidalTranslates hb f := fun w => by
    by_cases m : w.1 ∈ c
    · obtain ⟨hb, σ, hσ, hi⟩ := hcu w.1 m
      obtain ⟨f, f1, f2, f3, f4⟩ := f_cusp sco L hb hσ hi (hρ _ w.2).2.2
      exact ⟨f, f1, f2, f3, fun _ => ⟨hb, f4⟩⟩
    · obtain ⟨f, f1, f2, f3⟩ := f_plain L w.1 (ρ w.1)
      exact ⟨f, f1, f2, f3, fun h => absurd h m⟩
  choose f f1 f2 f3 f4 using hf
  have he := fun w : S => e_at L hG hH (hsp w) (hρ _ w.2).2.1 (hρ _ w.2).2.2 (f1 w) (f2 w) (f3 w)
  choose e e1 e2 e3 eH eG using he
  obtain ⟨t, ht⟩ : ∃ t : (LocalisedAlgebra 𝔅 u)ˣ, Z.gl hu t = SymplecticTransfer.tμ _ u a := ⟨(glE hu).symm (SymplecticTransfer.tμ _ u a), (glE hu).apply_symm_apply _⟩
  have Hs := side (Jw := LevelAtPlaces₂ L S) (K := L.J) (g₀ := Z.inc u t) (B := DoubleCosetIndicatorLinear L S u t) (e := e) MH (localSystem_finiteAdelicUnits (Z := Z)) (BH_iS_mul L t huS) e2 (finite_dc_level _) (testFunction_eq_doubleCosetIndicator_H L t huS e)
  have Gs := side (Jw := LevelAtPlaces₂ L S) (K := L.U) (g₀ := LocB.jG Z u hc t) (B := DoubleCosetIndicatorUnitary L W S u t) (e := e) MG (localSystem_unitaryGroup hS) (BG_jS_mul L t hS huW huS) e2
    (finG Sf.isClosed_unitarySubgroupOfUnits _) (testFunction_eq_doubleCosetIndicator_G L t hS huW huS e)
  have dp := fun x y (h : ∀ w ∈ W.W, prW w x = prW w y) => FF_congr_of_prW_eq L t e hS huW h
  obtain ⟨X, hX⟩ := fin_of L Hs.1 (thH L t e hS huW) dp
  choose tv htv using hK
  let τ : LevelTestFunction L W :=
    { t := fun v => if hv : ¬ Split v then tv v hv else 1
      kind := fun v hv => by simp only [dif_pos hv]; exact htv v hv
      F := HeckeProjectorTestFunction L t e W
      dep := dp
      inv := fun j hj x => heckeProjectorTestFunction_biInvariant L t e e1 e2 hj x
      fin := ⟨X, hX⟩ }
  have eqH : τ.φ₀ = Th (pS S) (LevelAtPlaces₂ L S) e (DoubleCosetIndicatorLinear L S u t) Finset.univ ∅ := funext fun x => (thH L t e hS huW x).symm
  have eqG : τ.f₀ = Th (qS S) (LevelAtPlaces₂ L S) e (DoubleCosetIndicatorUnitary L W S u t) Finset.univ ∅ := funext fun x => (thG L t e x).symm
  have oU : IsOpen (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := (level_isOpen_and_isCompact L).1.preimage continuous_subtype_val
  have cU : IsCompact (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := Sf.isClosed_unitarySubgroupOfUnits.isClosedEmbedding_subtypeVal.isCompact_preimage (level_isOpen_and_isCompact L).2
  refine ⟨τ, ⟨⟨huW, hu, fun y hy => ?_⟩, fun w m => ?_⟩, fun μ h1 h2 g g1 g2 N hN y hy => ?_, fun μ h1 h2 x x1 x2 N hN y hy => ?_⟩
  · have : DoubleCosetIndicatorHalf L W S u t y ≠ 0 := fun z => hy (by show HeckeProjectorTestFunction L t e W y = 0; rw [HeckeProjectorTestFunction, z, zero_mul])
    have : prW u y ∈ DoubleCosetSet₃ (L.Jw u) t := by
      by_contra n
      exact this (if_neg fun h => n h.2)
    exact reg_of L t hu hLu ha ht this
  · obtain ⟨hb, hcs⟩ := f4 ⟨w, hcS m⟩ m
    exact ⟨hS _ (hcS m), hb, fun y i hi => cuspLoc_heckeProjectorTestFunction L t e huS ⟨w, hcS m⟩ hb hcs (e3 _) y i hi⟩
  · have := h1
    have := Sf.locallyCompactGroup_finiteAdelicUnitaryGroup (E := E) (𝔅 := 𝔅)
    have et : prW u g.1 = t := (glE hu).injective (g2.trans ht.symm)
    have eg : LocB.jG Z u hc t = g := by rw [← et]; exact LocB.jG_prW_eq_self_of_trivial_away Z hc g g1
    rw [eqG, integralOp_eq_smul_cosetSumOp (μ := μ) oU cU hG.1 Gs.1 hy.2, Gs.2 N y (fun a => IsSplitLocalComponent₂ MG N a.1 (ρ a.1)) hN hy.1 hy.2
      fun a z hz hzf => eG a N hN z hz hzf, eg]
    by_cases q : ∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w)
    · rw [if_pos fun a => q _ a.2, if_pos q]
    · rw [if_neg fun h => q fun w m => h ⟨w, m⟩, if_neg q, smul_zero]
  · have := h1
    have := Sf.locallyCompactGroup_finiteAdelicUnits (E := E) (𝔅 := 𝔅)
    have et : prW u x = t := (glE hu).injective (x2.trans ht.symm)
    have ex : Z.inc u t = x := by rw [← et]; exact LocB.localInclusion_localProj Z x1
    rw [eqH, integralOp_eq_smul_cosetSumOp (μ := μ) (level_isOpen_and_isCompact L).1 (level_isOpen_and_isCompact L).2 hH.1 Hs.1 hy.2, Hs.2 N y (fun a => IsUnitsLocalComponent MH N a.1 (ρ a.1)) hN hy.1 hy.2
      fun a z hz hzf => eH a N hN z hz hzf, ex]
    by_cases q : ∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)
    · rw [if_pos fun a => q _ a.2, if_pos q]
    · rw [if_neg fun h => q fun w m => h ⟨w, m⟩, if_neg q, smul_zero]
end UnitaryBaseChange
end
end
