import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.AlgebraicForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (M' : ModAtEveryPrime X) (U1 : Subgroup (padicAbsGaloisGroup p))

def isAlgebraicFormOnOpenAtEveryPrime (c : Fin M'.h → ℂ_[p]) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U →
    ∀ v ∈ M'.V, form c (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c (M'.ab v)
variable {A M' U1}

theorem isAlgebraicFormOnOpen_zero₉_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p))) : isAlgebraicFormOnOpenAtEveryPrime A M' U1 0 :=
  ⟨U1, hU1, le_rfl, fun u _ v _ => by simp only [form_zero_left₂, padicAbsGalois_smul_def, map_zero, mul_zero]⟩

theorem isAlgebraicFormOnOpen_add₉_atEveryPrime (c c' : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) (hc' : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c') :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 (c + c') := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨U', hU', hUl', hUe'⟩ := hc'
  refine ⟨U ⊓ U', hU.inter hU', inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  rw [form_add_left₂, form_add_left₂, hUe u (Subgroup.mem_inf.mp hu).1 v hv, hUe' u (Subgroup.mem_inf.mp hu).2 v hv]
  simp only [padicAbsGalois_smul_def, map_add, mul_add]

theorem isAlgebraicFormOnOpen_ratCast_smul_atEveryPrime (q : ℚ) (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 ((q : ℂ_[p]) • c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  refine ⟨U, hU, hUl, fun u hu v hv => ?_⟩
  rw [form_smul_left₂, form_smul_left₂, hUe u hu v hv]
  simp only [padicAbsGalois_smul_def, map_mul, map_ratCast]
  ring

theorem weight_one_of_isAlgebraicFormOnOpen₇_atEveryPrime (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) : M'.FormHasWeight 1 c := by
  obtain ⟨U, hU, -, hUe⟩ := hc
  refine ⟨(U ⊓ A.G1).comap (padicInertiaSubgroup p).subtype, ?_, ?_, isHom_form_abelianisation_atEveryPrime M' c, ?_⟩
  · exact (hU.inter A.G1_open).preimage continuous_subtype_val
  · intro τ hτ
    exact (A.mem τ).mpr (Subgroup.mem_inf.mp hτ).2
  · intro σ hσ u hu
    have hG : (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∈ A.G1 := (A.mem _).mp σ.2
    let s : A.G1 := ⟨_, hG⟩
    have hres : A.ρ1 s = X.ρ σ := A.res σ s rfl
    have hs : (s : padicAbsGaloisGroup p) ∈ U := (Subgroup.mem_inf.mp hσ).1
    have e := hUe s hs u u.2
    rw [hres] at e
    show form c (M'.ab (X.ρ σ u)) = _
    rw [e, zpow_one]
    rfl

end

end AbsoluteGrothendieck.CrossedProductExtension.W72.Sex

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M' : ModAtEveryPrime X} {U1 : Subgroup (padicAbsGaloisGroup p)}

theorem exists_open_subgroup_inv_mul_action_mem₂_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V) (w : X.F) :
    ∃ Uw : Subgroup (padicAbsGaloisGroup p), IsOpen (Uw : Set (padicAbsGaloisGroup p)) ∧ Uw ≤ U1 ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ Uw → w⁻¹ * A.ρ1 u w ∈ M'.V := by
  let S : Set A.G1 := {s | w⁻¹ * A.ρ1 s w ∈ M'.V}
  have hc : Continuous fun s : A.G1 => w⁻¹ * A.ρ1 s w :=
    continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const))
  have hS : IsOpen S := (M'.ex.1).preimage hc
  have hO : IsOpen ((Subtype.val : A.G1 → padicAbsGaloisGroup p) '' S) := A.G1_open.isOpenMap_subtype_val S hS
  have h1 : (1 : padicAbsGaloisGroup p) ∈ (U1 : Set (padicAbsGaloisGroup p)) ∩ ((Subtype.val : A.G1 → padicAbsGaloisGroup p) '' S) :=
    ⟨U1.one_mem, ⟨1, by
      show w⁻¹ * A.ρ1 1 w ∈ M'.V
      rw [A.ρ_one, MulAut.one_apply, inv_mul_cancel]; exact M'.V.one_mem, rfl⟩⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU1.inter hO) h1
  refine ⟨N.toSubgroup, N.isOpen, fun g hg => (hN hg).1, fun u hu => ?_⟩
  obtain ⟨s, hs, e⟩ := (hN hu).2
  obtain rfl : s = u := Subtype.ext e
  exact hs
variable {V : Subgroup X.F} {hsym : ∀ v ∈ V, ∃ y : SymAtEveryPrime M' M', y.Conj v}

theorem isAlgebraicFormOnOpen_formPullback_conj₆_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) (w : V) (c : Fin M'.h → ℂ_[p])
    (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) : isAlgebraicFormOnOpenAtEveryPrime A M' U1 (formPullback (conjLatticeMapAtEveryPrime M' V hsym w) c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨Uw, hUw, hUwl, hUwe⟩ := exists_open_subgroup_inv_mul_action_mem₂_atEveryPrime hU1 hU1m (w : X.F)
  refine ⟨U ⊓ Uw, hU.inter hUw, inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  have hu1 := (Subgroup.mem_inf.mp hu).1
  have hu2 := (Subgroup.mem_inf.mp hu).2
  have hv' : A.ρ1 u v ∈ M'.V := hU1m u (hUl hu1) v hv
  have hwv : (w : X.F) * v * (w : X.F)⁻¹ ∈ M'.V := (hnorm w w.2 v).mp hv
  rw [formPullback_form, formPullback_form, conjLatticeMap_abelianisation_atEveryPrime w _ hv', conjLatticeMap_abelianisation_atEveryPrime w v hv, ← hUe u hu1 _ hwv]
  congr 1
  have ht := hUwe u hu2
  set t := (w : X.F)⁻¹ * A.ρ1 u w with ht_def
  have e1 : A.ρ1 u ((w : X.F) * v * (w : X.F)⁻¹) = (w : X.F) * (t * A.ρ1 u v * t⁻¹) * (w : X.F)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ht_def]
    group
  have htx : t * A.ρ1 u v * t⁻¹ ∈ M'.V := M'.V.mul_mem (M'.V.mul_mem ht hv') (M'.V.inv_mem ht)
  rw [e1, ← conjLatticeMap_abelianisation_atEveryPrime (hsym := hsym) w _ hv', ← conjLatticeMap_abelianisation_atEveryPrime (hsym := hsym) w _ htx, isHom_apply_conj₂ (isHom_and_surjective_abelianisation_atEveryPrime M').1 ht hv']

theorem actionClosedPredicate_isAlgebraicFormOnOpen₇_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) [(M'.V.subgroupOf V).Normal] :
    actionClosedPredicate (conjQuotientFormActionAtEveryPrime hsym hnorm) (isAlgebraicFormOnOpenAtEveryPrime A M' U1) where
  zero := isAlgebraicFormOnOpen_zero₉_atEveryPrime hU1
  add := isAlgebraicFormOnOpen_add₉_atEveryPrime
  rat := isAlgebraicFormOnOpen_ratCast_smul_atEveryPrime
  act g x hx := by
    induction g using QuotientGroup.induction_on with
    | H v =>
      rw [conjQuotientFormAction_mk_atEveryPrime]
      exact isAlgebraicFormOnOpen_formPullback_conj₆_atEveryPrime hU1 hU1m hnorm v⁻¹ x hx

end

end AbsoluteGrothendieck.CrossedProductExtension.W72.Sex

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {π : M'.B →ₗ[ℤ_[p]] M.B}

theorem isAlgebraicFormOnOpen_formPullback_coord_atEveryPrime {k : ℕ} (A : ArithAtEveryPrime X) (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (z : PtAtEveryPrime M) (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) {U1 : Subgroup (padicAbsGaloisGroup p)} (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V) (j : Fin (M.d + 1)) :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 (formPullback π (z.c j)) := by
  obtain ⟨Uz, hUz, hUze⟩ := hz
  refine ⟨Uz ⊓ U1, hUz.inter hU1, inf_le_right, fun u hu v hv => ?_⟩
  have hv' := hU1m u (Subgroup.mem_inf.mp hu).2 v hv
  have hvM : v ∈ M.V := ((hVk v).mp hv).1
  rw [formPullback_form, formPullback_form, ← hπ _ hv', ← hπ _ hv]
  exact (hUze u (Subgroup.mem_inf.mp hu).1 v hvM).2 j

end

end AbsoluteGrothendieck.CrossedProductExtension.W72.Sex

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_common_open_subgroup_form_equivariant₂_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M' : ModAtEveryPrime X} {U1 : Subgroup (padicAbsGaloisGroup p)}
    (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p))) {N : ℕ} (c : Fin N → Fin M'.h → ℂ_[p])
    (hc : ∀ l, isAlgebraicFormOnOpenAtEveryPrime A M' U1 (c l)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U →
      ∀ v ∈ M'.V, ∀ l, form (c l) (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (c l) (M'.ab v) := by
  classical
  suffices H : ∀ s : Finset (Fin N), ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M'.V, ∀ l ∈ s,
        form (c l) (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (c l) (M'.ab v) by
    obtain ⟨U, hU, hUl, hUe⟩ := H Finset.univ
    exact ⟨U, hU, hUl, fun u hu v hv l => hUe u hu v hv l (Finset.mem_univ l)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨U1, hU1, le_rfl, fun u _ v _ l hl => absurd hl (Finset.notMem_empty l)⟩
  | insert a s ha ih =>
    obtain ⟨U, hU, hUl, hUe⟩ := ih
    obtain ⟨Ua, hUa, -, hUae⟩ := hc a
    refine ⟨U ⊓ Ua, hU.inter hUa, inf_le_left.trans hUl, fun u hu v hv l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hUae u (Subgroup.mem_inf.mp hu).2 v hv
    · exact hUe u (Subgroup.mem_inf.mp hu).1 v hv l hl

end

end AbsoluteGrothendieck.CrossedProductExtension.W72.Sex

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology

noncomputable section

theorem step_exists_main_atEveryPrime (p : ℕ) [Fact p.Prime] : StepEx_Top_atEveryPrime p := by
  classical
  intro hEx hEmb hPairStatement X A M z hz k
  obtain ⟨homM, -⟩ := isHom_and_surjective_abelianisation_atEveryPrime M
  have hV'open : IsOpen (modPPowKernelSubgroup M.V M.ab homM k : Set X.F) := isOpen_pPowDivisibleSubgroup homM k M.ex.1
  obtain ⟨M', hM'V, hM'full⟩ := (hEx.2.2.2 X).1 _ hV'open
  have hVk : M.IsModPowerKernel k M'.V := fun v => by rw [hM'V]; exact mem_pPowDivisibleSubgroup homM k v
  have hle : M'.V ≤ M.V := by rw [hM'V]; exact pPowDivisibleSubgroup_le homM k
  obtain ⟨-, -, -, hπex, -⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨π, hπ⟩ := hπex M' hle hM'full
  obtain ⟨-, -, hyp534, -, hspan⟩ := (hEx.2.2.2 X).2.2 M'
  obtain ⟨z1, hz1⟩ := hyp534 A hM'full
  obtain ⟨U1, hU1, hU1e⟩ := hz1
  have hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V :=
    fun u hu v hv => (hU1e u hu v hv).1
  have hnorm : ∀ v ∈ M.V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V := by
    intro v hv w; rw [hM'V]; exact mem_pPowDivisibleSubgroup_iff_conj_mem homM k hv w
  have hsym : ∀ v ∈ M.V, ∃ y : SymAtEveryPrime M' M', y.Conj v := fun v hv => (hPairStatement.2 X M').1 v hM'full (hnorm v hv)
  haveI hN : (M'.V.subgroupOf M.V).Normal :=
    ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact (hnorm g g.2 n).mp hn⟩
  haveI : Finite (M.V ⧸ M'.V.subgroupOf M.V) := by
    refine Subgroup.quotient_finite_of_isOpen' M.V _ M.ex.1 ?_
    rw [Subgroup.coe_subgroupOf]
    exact M'.ex.1.preimage continuous_subtype_val
  letI : Fintype (M.V ⧸ M'.V.subgroupOf M.V) := Fintype.ofFinite _
  have hC := actionClosedPredicate_isAlgebraicFormOnOpen₇_atEveryPrime (A := A) (hsym := hsym) hU1 hU1m hnorm
  have hzP : ∀ i, isAlgebraicFormOnOpenAtEveryPrime A M' U1 (z1.c i) := fun i => ⟨U1, hU1, le_rfl, fun u hu v hv => (hU1e u hu v hv).2 i⟩
  have hPW : ∀ x, isAlgebraicFormOnOpenAtEveryPrime A M' U1 x → x ∈ Submodule.span ℂ_[p] (Set.range z1.c) :=
    fun x hx => (hspan z1).1 x (weight_one_of_isAlgebraicFormOnOpen₇_atEveryPrime x hx)
  obtain ⟨c, ι, hcι, hcli, hcP, hcA⟩ := exists_stable_basis_block_matrices hC z1.c z1.c_ind hzP hPW (fun j => formPullback π (z.c j))
    (linearIndependent_formPullback₄_atEveryPrime hVk hπ z) (isAlgebraicFormOnOpen_formPullback_coord_atEveryPrime A hVk hπ z hz hU1 hU1m) (fun g j => conjQuotientFormAction_formPullback₃_atEveryPrime (hsym := hsym) hVk hπ hnorm z g j)
  obtain ⟨G'⟩ := hEx.2.1 (M'.d + 1)
  obtain ⟨φ, hφn, hφio, hφθ⟩ := exists_gaussField_isometric_embedding hEmb z.G G' ι
  let z' : PtAtEveryPrime M' := ⟨c, fun l => weight_one_of_isAlgebraicFormOnOpen₇_atEveryPrime _ (hcP l), hcli, G'⟩
  let s : StepAtEveryPrime z z' :=
    { k := k, hV := hVk, π := π, hπ := hπ, ι := ι
      hc := fun j a => by
        show form (c (ι j)) a = _
        rw [hcι j, formPullback_form]
      φ := φ, φ_norm := hφn, mapCompEmbedding := hφio, φ_θ := hφθ }
  refine ⟨M', z', s, rfl, hM'full, ?_, fun _ => ?_⟩
  · obtain ⟨U, hU, hUl, hUe⟩ := exists_common_open_subgroup_form_equivariant₂_atEveryPrime hU1 c hcP
    exact ⟨U, hU, fun u hu v hv => ⟨hU1m u (hUl hu) v hv, fun j => hUe u hu v hv j⟩⟩
  · intro v hv
    obtain ⟨y, hy⟩ := hsym v hv
    obtain ⟨A0, A0', h1, h2, h3, h4, hblk, heq⟩ := hcA (QuotientGroup.mk ((⟨v, hv⟩ : M.V)⁻¹))
    refine ⟨y, A0, hy, ⟨h1, ⟨A0', h2, h3, h4⟩, fun l a => ?_⟩, hblk⟩
    have e1 : ∀ x : ℂ_[p], (1 : padicAbsGaloisGroup p) • x = x := fun x => one_smul _ x
    show form (c l) (y.q a) = chi p y.σ * ∑ j, A0 l j * y.σ • form (c j) a
    rw [hy.1, chi_padicAbsGaloisGroup_one, one_mul, symmetry_eq_conjLatticeMap_atEveryPrime (hsym := hsym) ⟨v, hv⟩ y hy a]
    simp only [e1]
    have e2 := heq l
    rw [conjQuotientFormAction_mk_atEveryPrime, inv_inv] at e2
    rw [← formPullback_form, e2, form_sum_left₂]
    simp only [form_smul_left₂]

end

end AbsoluteGrothendieck.CrossedProductExtension.W72.Sex

end
