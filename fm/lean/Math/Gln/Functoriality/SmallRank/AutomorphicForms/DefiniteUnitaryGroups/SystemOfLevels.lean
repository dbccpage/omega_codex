import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.WeightedOrbitSums
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.ExistenceClauses
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.Landherr
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
section

open scoped Classical NumberField TensorProduct DefiniteUnitaryGroup
open MulAction NumberField
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section
open UnitarySimilitudeShimura.AdelicSimilitudeGroup UnitarySimilitudeShimura.Hk
section top
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ : Subgroup Γ}

variable (Γ) in
def OpenCompactSubgroups : Set (Subgroup Γ) := {L | IsOpen (L : Set Γ) ∧ IsCompact (L : Set Γ)}

theorem mem_openCompactSubgroups_of_isOpen_of_le {L M : Subgroup Γ} (hL : L ∈ OpenCompactSubgroups Γ) (hM : IsOpen (M : Set Γ)) (h : M ≤ L) : M ∈ OpenCompactSubgroups Γ :=
  ⟨hM, hL.2.of_isClosed_subset (Subgroup.isClosed_of_isOpen M hM) h⟩

theorem openCompactSubgroups_levelSystem (f1 : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → IsCompact (K : Set Γ) →
      ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b)
    (f2 : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → IsCompact (K : Set Γ) →
      ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) (hne : (OpenCompactSubgroups Γ).Nonempty) : Sys Δ (OpenCompactSubgroups Γ) where
  inf L hL M hM := mem_openCompactSubgroups_of_isOpen_of_le hL (by
    rw [Subgroup.coe_inf]
    exact hL.1.inter hM.1) inf_le_left
  cj g L hL := by
    have e : (cg g L : Set Γ) = (fun l => g * l * g⁻¹) '' (L : Set Γ) := by
      ext l
      rw [SetLike.mem_coe, mem_cg]
      constructor
      · intro h
        exact ⟨_, h, by group⟩
      · rintro ⟨y, hy, rfl⟩
        have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
        show g⁻¹ * (g * y * g⁻¹) * g ∈ L
        rw [e]
        exact hy
    have hc : Continuous fun l : Γ => g⁻¹ * l * g := by fun_prop
    have hc' : Continuous fun l : Γ => g * l * g⁻¹ := by fun_prop
    refine ⟨?_, e ▸ hL.2.image hc'⟩
    have e' : (cg g L : Set Γ) = (fun l : Γ => g⁻¹ * l * g) ⁻¹' (L : Set Γ) := by
      ext l
      rw [SetLike.mem_coe, mem_cg]
      rfl
    rw [e']
    exact hL.1.preimage hc
  idx L hL M hM := UnitarySimilitudeShimura.HS.fin_idx hL.2 hM.1
  orb L hL := by
    obtain ⟨X, hX⟩ := f1 L hL.1 hL.2
    refine Finite.of_surjective (α := X) (fun a => Quotient.mk'' ((a.1 : Γ) : Γ ⧸ L)) fun ω => ?_
    induction ω using Quotient.inductionOn' with
    | h t =>
      induction t using QuotientGroup.induction_on with
      | H x =>
        obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX x
        refine ⟨⟨a, ha⟩, Quotient.eq''.2 (orbitRel_apply.2 ⟨⟨γ⁻¹, Δ.inv_mem hγ⟩, ?_⟩)⟩
        show ((γ⁻¹ * (γ * a * b) : Γ) : Γ ⧸ L) = (a : Γ ⧸ L)
        refine QuotientGroup.eq.2 ?_
        have : (γ⁻¹ * (γ * a * b))⁻¹ * a = b⁻¹ := by group
        rw [this]
        exact L.inv_mem hb
  finiteStabilizer L hL t := by
    induction t using QuotientGroup.induction_on with
    | H x =>
      have := (f2 L hL.1 hL.2 x).to_subtype
      refine Finite.of_injective (β := {b | b ∈ L ∧ x * b * x⁻¹ ∈ Δ})
        (fun d => ⟨x⁻¹ * (d.1 : Γ) * x, ?_, ?_⟩) fun d d' h => ?_
      · have h1 : (((d.1 : Γ) * x : Γ) : Γ ⧸ L) = (x : Γ ⧸ L) := d.2
        have h2 := QuotientGroup.eq.1 h1
        have := L.inv_mem h2
        convert this using 1
        group
      · have : x * (x⁻¹ * (d.1 : Γ) * x) * x⁻¹ = d.1 := by group
        rw [this]
        exact d.1.2
      · have h1 := congrArg Subtype.val h
        have h2 : (d.1 : Γ) = d'.1 := by simpa using h1
        exact Subtype.ext (Subtype.ext h2)
  ne := hne

theorem stab_fin {K₀ : Subgroup Γ} (hK₀ : IsOpen (K₀ : Set Γ))
    (h0 : ∀ x, {b | b ∈ K₀ ∧ x * b * x⁻¹ ∈ Δ}.Finite) (K : Subgroup Γ) (hK : IsCompact (K : Set Γ)) (x : Γ) :
    {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite := by
  have := UnitarySimilitudeShimura.HS.fin_idx hK hK₀
  let Sx := {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}
  let g : K ⧸ K₀.subgroupOf K → Γ := fun q =>
    if h : ∃ b : K, (b : Γ) ∈ Sx ∧ (b : K ⧸ K₀.subgroupOf K) = q then (h.choose : Γ) else 1
  refine (Set.finite_iUnion fun q => (h0 x).image fun t => g q * t).subset fun b hb => ?_
  have h : ∃ b' : K, (b' : Γ) ∈ Sx ∧ (b' : K ⧸ K₀.subgroupOf K) = ((⟨b, hb.1⟩ : K) : K ⧸ K₀.subgroupOf K) :=
    ⟨⟨b, hb.1⟩, hb, rfl⟩
  refine Set.mem_iUnion.2 ⟨((⟨b, hb.1⟩ : K) : K ⧸ K₀.subgroupOf K),
    (g ((⟨b, hb.1⟩ : K) : K ⧸ K₀.subgroupOf K))⁻¹ * b, ⟨?_, ?_⟩, mul_inv_cancel_left _ _⟩
  · have e : g ((⟨b, hb.1⟩ : K) : K ⧸ K₀.subgroupOf K) = (h.choose : Γ) := dif_pos h
    rw [e]
    have h1 := QuotientGroup.eq.1 (h.choose_spec.2)
    exact h1
  · have e : g ((⟨b, hb.1⟩ : K) : K ⧸ K₀.subgroupOf K) = (h.choose : Γ) := dif_pos h
    rw [e]
    have h2 := h.choose_spec.1.2
    have := Δ.mul_mem (Δ.inv_mem h2) hb.2
    convert this using 1
    group
end top

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end
section

open scoped Classical NumberField TensorProduct Matrix Topology ComplexConjugate DefiniteUnitaryGroup
open MulAction NumberField
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section
open UnitarySimilitudeShimura.AdelicSimilitudeGroup UnitarySimilitudeShimura.Hk
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {A : UnitaryTraceComparison.Arch N (E := E) B}

theorem openCompact_levelSystem (hN : 0 < N) (hD : Datum B N C S) (F : DefiniteUnitaryGroup.Frame N B C S) : Sys (RationalPoints B C) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) := by
  have FF := DefiniteUnitaryGroup.tFacts _ _ _ _ _ F
  have := FF.top
  have nf : DefiniteUnitaryGroup.ReducedNormProperties N E B := DefiniteUnitaryGroup.reducedNormStatement_holds N E B hN hD.central hD.dim
  have hpos : 0 < Module.finrank E B := by rw [hD.dim]; positivity
  have : Nonempty (Fin (Module.finrank E B)) := ⟨⟨0, hpos⟩⟩
  refine openCompactSubgroups_levelSystem (fun K hK _ => DefiniteUnitaryGroup.cls_fin (Module.finBasis E B) C K hK) (fun K _ hKc x => ?_)
    ⟨F.K, FF.K_open, FF.K_cpt⟩
  exact stab_fin FF.K_open (fun x => (DefiniteUnitaryGroup.tFin N E B C S F hN hD nf FF).2 x) K hKc x


theorem hermitianForm_add_left₂ (l : UnitaryBaseChange.HighestWeightDatum A) (x x' y : l.κ → ℂ) :
    formH l (x + x') y = formH l x y + formH l x' y := by
  rw [← conj_invariantHermitianForm l y (x + x'), invariantHermitianForm_add, map_add, conj_invariantHermitianForm, conj_invariantHermitianForm]

theorem hermitianForm_smul_left (l : UnitaryBaseChange.HighestWeightDatum A) (x y : l.κ → ℂ) (c : ℂ) :
    formH l (c • x) y = conj c * formH l x y := by
  rw [← conj_invariantHermitianForm l y, invariantHermitianForm_smul, map_mul, conj_invariantHermitianForm]

theorem act_mem_SFa (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) (g : FiniteAdelicUnitaryGroup₄ B C)
    {F : FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ} (hF : F ∈ UnitaryBaseChange.AlgebraicAutomorphicForms C l) : act UnitaryBaseChange.t1 g F ∈ UnitaryBaseChange.AlgebraicAutomorphicForms C l := by
  have hsub : UnitaryBaseChange.AlgebraicAutomorphicForms C l ≤ (UnitaryBaseChange.AlgebraicAutomorphicForms C l).comap (act UnitaryBaseChange.t1 g) := by
    refine Submodule.span_le.2 fun F hF => ?_
    obtain ⟨h1, U, hU, hU'⟩ := hF
    refine Submodule.subset_span ⟨fun γ x => ?_, cg g U, ?_, fun u hu => ?_⟩
    · rw [act_trivial_apply, act_trivial_apply, mul_assoc, h1]
    · have e' : (cg g U : Set (FiniteAdelicUnitaryGroup₄ B C)) = (fun y : FiniteAdelicUnitaryGroup₄ B C => g⁻¹ * y * g) ⁻¹' (U : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
        ext y
        rw [SetLike.mem_coe, mem_cg]
        rfl
      rw [e']
      exact hU.preimage (by fun_prop)
    · show act UnitaryBaseChange.t1 u (act UnitaryBaseChange.t1 g F) = act UnitaryBaseChange.t1 g F
      rw [← Module.End.mul_apply, ← map_mul, show u * g = g * (g⁻¹ * u * g) by group, map_mul,
        Module.End.mul_apply, hU' _ (mem_cg.1 hu)]
  exact hsub hF

def finiteAdelicAction (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) : FiniteAdelicUnitaryGroup₄ B C →* Module.End ℂ (UnitaryBaseChange.AlgebraicAutomorphicForms C l) where
  toFun g := (act UnitaryBaseChange.t1 g).restrict (p := UnitaryBaseChange.AlgebraicAutomorphicForms C l) (q := UnitaryBaseChange.AlgebraicAutomorphicForms C l) fun _ hF => act_mem_SFa tg l g hF
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

theorem coe_rep_apply_eq_act (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) (g : FiniteAdelicUnitaryGroup₄ B C) (F : UnitaryBaseChange.AlgebraicAutomorphicForms C l) :
    ((finiteAdelicAction tg l g F : UnitaryBaseChange.AlgebraicAutomorphicForms C l) : FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) = act UnitaryBaseChange.t1 g F := rfl

def fS (l : UnitaryBaseChange.HighestWeightDatum A) (F F' : UnitaryBaseChange.AlgebraicAutomorphicForms C l) : FiniteAdelicUnitaryGroup₄ B C → ℂ := fun x => formH l (F.1 x) (F'.1 x)

theorem fS_mem (hN : 0 < N) (hD : Datum B N C S) (Fr : DefiniteUnitaryGroup.Frame N B C S) (l : UnitaryBaseChange.HighestWeightDatum A)
    (F F' : UnitaryBaseChange.AlgebraicAutomorphicForms C l) : fS l F F' ∈ sm (openCompact_levelSystem hN hD Fr) := by
  have FF := DefiniteUnitaryGroup.tFacts _ _ _ _ _ Fr
  obtain ⟨-, U, hU, hU'⟩ := equivariant_and_smooth_of_mem_SFa l F.2
  obtain ⟨-, U', hU2, hU2'⟩ := equivariant_and_smooth_of_mem_SFa l F'.2
  refine ⟨U ⊓ U' ⊓ Fr.K, mem_openCompactSubgroups_of_isOpen_of_le ⟨FF.K_open, FF.K_cpt⟩ (by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]; exact (hU.inter hU2).inter FF.K_open) inf_le_right,
    (mem_doubleCosetFunctions _).2 ⟨fun a ha x => ?_, fun γ hγ x => ?_⟩⟩
  · simp only [fS]
    rw [← act_trivial_apply a F.1 x, ← act_trivial_apply a F'.1 x, hU' a ha.1.1, hU2' a ha.1.2]
  · rw [← DefiniteUnitaryGroup.range_jG_eq_rationalPoints] at hγ
    obtain ⟨γ', rfl⟩ := hγ
    simp only [fS]
    rw [(equivariant_and_smooth_of_mem_SFa l F.2).1, (equivariant_and_smooth_of_mem_SFa l F'.2).1, invariantHermitianForm_unitary_mulVec]


theorem fS_real (hN : 0 < N) (hD : Datum B N C S) (Fr : DefiniteUnitaryGroup.Frame N B C S) (l : UnitaryBaseChange.HighestWeightDatum A) (F : UnitaryBaseChange.AlgebraicAutomorphicForms C l) :
    ∃ R : ℝ, 0 ≤ R ∧ I (RationalPoints B C) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l F F) = R ∧ (R = 0 → F = 0) := by
  obtain ⟨L, hL, hAF⟩ := fS_mem hN hD Fr l F F
  have e : fS l F F = fun x => (((formH l (F.1 x) (F.1 x)).re : ℝ) : ℂ) := by
    funext x
    exact Complex.ext (by simp [fS]) (by simp [fS, (invariantHermitianForm_self_re_nonneg l _).2])
  rw [e] at hAF ⊢
  obtain ⟨R, h1, h2, h3⟩ := mean_real (openCompact_levelSystem hN hD Fr) hL _ (fun x => (invariantHermitianForm_self_re_nonneg l _).1) hAF
  refine ⟨R, h1, by rw [I_eq (openCompact_levelSystem hN hD Fr) hL hAF, h2], fun h => Subtype.ext (funext fun x => ?_)⟩
  by_contra hx
  have := invariantHermitianForm_self_re_pos l _ hx
  rw [h3 h x] at this
  exact lt_irrefl _ this

@[reducible] def coreS (hN : 0 < N) (hD : Datum B N C S) (Fr : DefiniteUnitaryGroup.Frame N B C S) (l : UnitaryBaseChange.HighestWeightDatum A) :
    InnerProductSpace.Core ℂ (UnitaryBaseChange.AlgebraicAutomorphicForms C l) where
  inner F F' := I (RationalPoints B C) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l F F')
  conj_inner_symm F F' := by
    rw [I_conj (openCompact_levelSystem hN hD Fr) (fS_mem hN hD Fr l F' F)]
    congr 1
    funext x
    exact conj_invariantHermitianForm l _ _
  re_inner_nonneg F := by
    obtain ⟨R, h1, h2, -⟩ := fS_real hN hD Fr l F
    show 0 ≤ (I (RationalPoints B C) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l F F)).re
    rw [h2]
    exact h1
  add_left F F' F'' := by
    have e := I_add (openCompact_levelSystem hN hD Fr) (fS_mem hN hD Fr l F F'') (fS_mem hN hD Fr l F' F'')
    rw [← e]
    congr 1
    funext x
    exact hermitianForm_add_left₂ l _ _ _
  smul_left F F' c := by
    have e := I_mul (openCompact_levelSystem hN hD Fr) (conj c) (fS_mem hN hD Fr l F F')
    rw [← e]
    congr 1
    funext x
    exact hermitianForm_smul_left l _ _ _
  definite F h := by
    obtain ⟨R, h1, h2, h3⟩ := fS_real hN hD Fr l F
    have h' : I (RationalPoints B C) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l F F) = 0 := h
    rw [h2] at h'
    exact h3 (by exact_mod_cast h')

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end
section

open scoped Classical NumberField TensorProduct Matrix Topology DefiniteUnitaryGroup
open NumberField
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems
noncomputable section
open UnitarySimilitudeShimura UnitarySimilitudeShimura.AdelicSimilitudeGroup UnitarySimilitudeShimura.Hk UnitarySimilitudeShimura.HS UnitaryFormsExistence
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {A : UnitaryTraceComparison.Arch N (E := E) B}

theorem constA_of_irr (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) {P : Submodule ℂ (UnitaryBaseChange.AlgebraicAutomorphicForms C l)}
    (hP : Irr (finiteAdelicAction tg l) P) : UnitaryBaseChange.ConstA l (P.map (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype) := by
  refine ⟨Submodule.map_subtype_le _ _, fun h => hP.1 ?_, ?_, fun π' h1 h2 => ?_⟩
  · exact Submodule.map_injective_of_injective (Submodule.injective_subtype _) (h.trans (Submodule.map_bot _).symm)
  · rintro g _ ⟨v, hv, rfl⟩
    exact ⟨finiteAdelicAction tg l g v, hP.2.1 g v hv, rfl⟩
  · have hle : π'.comap (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype ≤ P := fun v hv => by
      obtain ⟨w, hw, e⟩ := h1 hv
      rwa [show v = w from Subtype.ext e.symm]
    have hst : IsStableSubmodule₁₂ (finiteAdelicAction tg l) (π'.comap (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype) := fun g v hv => h2 g _ hv
    have e : (π'.comap (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype).map (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype = π' := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.2 (h1.trans (Submodule.map_subtype_le _ _))
    rcases hP.2.2 _ hle hst with h | h
    · left; rw [← e, h, Submodule.map_bot]
    · right; rw [← e, h]

theorem soft3 (h2 : HyperspecialFrameExists) : FormsLeSupConstituents := by
  intro E _ _ B _ _ _ _ _ N C S A hU hO h1 hD l F hF
  obtain ⟨Fr, -⟩ := h2 E B N C S A hU hO h1 hD
  have hN : 0 < N := by omega
  have FF := DefiniteUnitaryGroup.tFacts _ _ _ _ _ Fr
  have tg := FF.top
  have hpos : 0 < Module.finrank E B := by rw [hD.dim]; positivity
  have hoc : Fr.K ∈ OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C) := ⟨FF.K_open, FF.K_cpt⟩
  have lev : ∀ v : UnitaryBaseChange.AlgebraicAutomorphicForms C l, ∃ L ∈ OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C), v ∈ subgroupFixedVectors L (finiteAdelicAction tg l) := fun v => by
    obtain ⟨-, U, hU', hUf⟩ := equivariant_and_smooth_of_mem_SFa l v.2
    exact ⟨U ⊓ Fr.K, mem_openCompactSubgroups_of_isOpen_of_le hoc (by rw [Subgroup.coe_inf]; exact hU'.inter FF.K_open) inf_le_right,
      mem_subgroupFixedVectors₂.2 fun a ha => Subtype.ext (hUf a ha.1)⟩
  obtain ⟨K', hK', hFv⟩ := lev ⟨F, hF⟩
  obtain ⟨n, P, hP, -, hfix⟩ := dec_core (coreS hN hD Fr l) (finiteAdelicAction tg l) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C))
    (fun g x y => by
      show I (RationalPoints B C) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l (finiteAdelicAction tg l g x) (finiteAdelicAction tg l g y)) = I (RationalPoints B C) (OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l x y)
      have e : fS l (finiteAdelicAction tg l g x) (finiteAdelicAction tg l g y) = rt (FiniteAdelicUnitaryGroup₄ B C) g (fS l x y) := funext fun z => by
        simp only [fS, coe_rep_apply_eq_act, act_trivial_apply, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rightTranslation_apply_apply]
      rw [e, invariantIntegral_rightTranslation (openCompact_levelSystem hN hD Fr) g (fS_mem hN hD Fr l x y)])
    lev
    (fun L hL => by
      have := finiteDimensional_fixedAlgebraicForms l L hL.1 hpos
      let φ : subgroupFixedVectors L (finiteAdelicAction tg l) →ₗ[ℂ] FixedAlgebraicForms C l L :=
        { toFun := fun x => ⟨x.1.1, x.1.2, fun u hu => congrArg Subtype.val (mem_subgroupFixedVectors₂.1 x.2 u hu)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact Module.Finite.of_injective φ fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : FixedAlgebraicForms C l L => (z : FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) h)))
    (fun L hL M hM => UnitarySimilitudeShimura.HS.fin_idx hL.2 hM.1) hK'
  rw [hfix K' le_rfl] at hFv
  have hmem : (⟨F, hF⟩ : UnitaryBaseChange.AlgebraicAutomorphicForms C l) ∈ ⨆ i, P i :=
    (iSup_mono (fun i => inf_le_left) : (⨆ i, P i ⊓ subgroupFixedVectors K' (finiteAdelicAction tg l)) ≤ ⨆ i, P i) hFv
  have hmap : F ∈ (⨆ i, P i).map (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype := ⟨_, hmem, rfl⟩
  rw [Submodule.map_iSup] at hmap
  have hle : (⨆ i, (P i).map (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype) ≤ sSup {π | UnitaryBaseChange.ConstA l π} :=
    iSup_le fun i => le_sSup (s := {π | UnitaryBaseChange.ConstA l π}) (constA_of_irr tg l (hP i))
  exact hle hmap

end
end TameTaylorWilesSystems

end
section

open AutomorphyLiftingStatement DefiniteUnitaryGroup

namespace TameTaylorWilesSystems
theorem soft2 : HyperspecialFrameExists := by
  intro E _ _ B _ _ _ _ _ N C S A un ho _ D
  obtain ⟨F, -⟩ := UnitaryBaseChange.LandherrOddDegree.mkFrame (B := B) C (N := N) ho.pos ho un D.central D.dim D.spl D.div D.split
    (J0 := 1) Matrix.transpose_one (one_mul 1)
  refine ⟨F, fun w hw => ?_⟩
  have hS : w ∉ S := fun h => (D.spl w h).1 hw
  have H := tFacts N E B C S F
  refine ⟨F.ψ w hS, fun x hx => ?_, fun g => ?_⟩
  · rw [← F.O_spl w hS] at hx ⊢
    have := F.stab w x hx
    rwa [hw] at this
  · rw [← F.O_spl w hS, Subgroup.mem_inf, H.mem_K]
    refine ⟨fun h => ⟨h.2, h.1 w⟩, fun h => ⟨fun u => ?_, h.1⟩⟩
    by_cases e : u = w
    · exact e ▸ h.2
    · rw [mem_Gv'.1 h.1 u e (by rwa [hw])]; exact one_mem _
theorem soft3' : FormsLeSupConstituents := soft3 soft2
theorem soft4'' : UnitaryDatumConstruction₂.ConstituentContainingType := localJacquetLanglands_of_type soft2
end TameTaylorWilesSystems
end
