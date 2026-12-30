import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.MultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.ProductGroupRepresentations
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LevelFixedVectors
section abs
variable {H G V U : Type} [Group H] [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (τ : Representation ℂ H V) (j : G →* H) (σ : Representation ℂ G U)
def Irr (σ : Representation ℂ G U) : Prop := ∀ W : Submodule ℂ U, (∀ h, ∀ ξ ∈ W, σ h ξ ∈ W) → W = ⊥ ∨ W = ⊤
def Split : Prop := ∀ y : V, ∃ (m : ℕ) (ι : Fin m → U →ₗ[ℂ] V) (q : Fin m → V →ₗ[ℂ] U),
  (∀ a g u, ι a (σ g u) = τ (j g) (ι a u)) ∧ (∀ a g y, q a (τ (j g) y) = σ g (q a y)) ∧ ∑ a, ι a (q a y) = y
variable {τ j σ}
theorem sect (hs : Irr σ) : ∀ (m : ℕ) (q : Fin m → V →ₗ[ℂ] U) (D : Submodule ℂ V), (∀ a g y, q a (τ (j g) y) = σ g (q a y)) →
    (∀ g, ∀ y ∈ D, τ (j g) y ∈ D) → D ≠ ⊥ → (∀ y ∈ D, (∀ a, q a y = 0) → y = 0) →
    ∃ ψ : U →ₗ[ℂ] V, Function.Injective ψ ∧ (∀ u, ψ u ∈ D) ∧ ∀ g u, ψ (σ g u) = τ (j g) (ψ u) := by
  intro m
  induction m with
  | zero =>
    intro q D _ _ hD h
    obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    exact (y0 (h y hy fun a => a.elim0)).elim
  | succ m ih =>
    intro q D hq hi hD h
    by_cases hb : D ⊓ LinearMap.ker (q (Fin.last m)) = ⊥
    · let f : D →ₗ[ℂ] U := q (Fin.last m) ∘ₗ D.subtype
      have fi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy => by
        have : y.1 ∈ D ⊓ LinearMap.ker (q (Fin.last m)) := ⟨y.2, hy⟩
        rw [hb, Submodule.mem_bot] at this
        exact Subtype.ext this
      have fs : Function.Surjective f := by
        rcases hs (LinearMap.range f) (by
          rintro g _ ⟨y, rfl⟩
          exact ⟨⟨τ (j g) y.1, hi g _ y.2⟩, hq _ g y.1⟩) with e | e
        · obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
          have : f ⟨y, hy⟩ ∈ LinearMap.range f := ⟨_, rfl⟩
          rw [e, Submodule.mem_bot] at this
          exact (y0 (congrArg Subtype.val (fi (this.trans (map_zero f).symm)))).elim
        · exact LinearMap.range_eq_top.1 e
      let e := LinearEquiv.ofBijective f ⟨fi, fs⟩
      refine ⟨D.subtype ∘ₗ e.symm.toLinearMap, ?_, fun u => (e.symm u).2, fun g u => ?_⟩
      · exact (Subtype.val_injective).comp e.symm.injective
      · have : e.symm (σ g u) = ⟨τ (j g) (e.symm u).1, hi g _ (e.symm u).2⟩ := by
          rw [LinearEquiv.symm_apply_eq]
          show σ g u = q (Fin.last m) (τ (j g) (e.symm u).1)
          rw [hq]
          congr 1
          exact (e.apply_symm_apply u).symm
        show (e.symm (σ g u)).1 = _
        rw [this]; rfl
    · obtain ⟨ψ, a, b, c⟩ := ih (fun a => q a.castSucc) (D ⊓ LinearMap.ker (q (Fin.last m))) (fun a g y => hq _ g y)
        (fun g y hy => ⟨hi g y hy.1, by
          show q _ _ = 0
          rw [hq, show q (Fin.last m) y = 0 from hy.2, map_zero]⟩) hb
        (fun y hy h' => h y hy.1 fun a => by
          induction a using Fin.lastCases with
          | last => exact hy.2
          | cast a => exact h' a)
      exact ⟨ψ, a, fun u => (b u).1, c⟩
def ActionSpan (τ : Representation ℂ H V) (j : G →* H) : Submodule ℂ (Module.End ℂ V) := Submodule.span ℂ (Set.range fun g => τ (j g))
theorem rep_mul_mem_Csp {T : Module.End ℂ V} (hT : T ∈ ActionSpan τ j) (g : G) : τ (j g) * T ∈ ActionSpan τ j := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact Submodule.subset_span ⟨g * h, by simp⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
theorem mul_comm_of_mem_Csp {T : Module.End ℂ V} (hT : T ∈ ActionSpan τ j) {A : Module.End ℂ V} (h : ∀ g, A * τ (j g) = τ (j g) * A) :
    A * T = T * A := by
  induction hT using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact h g
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
theorem pure (hs : Irr σ) (sp : Split τ j σ) {y : V} (y0 : y ≠ 0) {u₀ : U} (u0 : u₀ ≠ 0) :
    ∃ T ∈ ActionSpan τ j, ∃ ψ : U →ₗ[ℂ] V, (∀ g u, ψ (σ g u) = τ (j g) (ψ u)) ∧ T y = ψ u₀ ∧ ψ u₀ ≠ 0 := by
  obtain ⟨m, ι, q, h1, h2, h3⟩ := sp y
  let D : Submodule ℂ V := (ActionSpan τ j).map (LinearMap.applyₗ y)
  have key : ∀ T ∈ ActionSpan τ j, ∑ a, ι a (q a (T y)) = T y := fun T hT => by
    induction hT using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      conv_rhs => rw [← h3]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [h2, h1]
    | zero => simp
    | add x y' _ _ hx hy => simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx => simp only [LinearMap.smul_apply, map_smul, ← Finset.smul_sum, hx]
  have one : (1 : Module.End ℂ V) ∈ ActionSpan τ j := Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨ψ, a, b, c⟩ := sect hs m q D h2 (by
      rintro g _ ⟨T, hT, rfl⟩
      exact ⟨_, rep_mul_mem_Csp hT g, rfl⟩)
    (fun e => y0 (by
      have : y ∈ D := ⟨1, one, rfl⟩
      rw [e, Submodule.mem_bot] at this; exact this))
    (by
      rintro _ ⟨T, hT, rfl⟩ h
      have := key T hT
      simp only [LinearMap.applyₗ_apply_apply] at h ⊢
      rw [← this]
      simp [h])
  obtain ⟨T, hT, e⟩ := b u₀
  exact ⟨T, hT, ψ, c, e, fun z => u0 (a (z.trans (map_zero ψ).symm))⟩
theorem line (sp : Split τ j σ) {y : V} {u₀ : U} {K : Subgroup G} (hy : ∀ k ∈ K, τ (j k) y = y)
    (hl : ∀ u, (∀ k ∈ K, σ k u = u) → ∃ c : ℂ, u = c • u₀) :
    ∃ ψ : U →ₗ[ℂ] V, (∀ g u, ψ (σ g u) = τ (j g) (ψ u)) ∧ ψ u₀ = y := by
  obtain ⟨m, ι, q, h1, h2, h3⟩ := sp y
  have : ∀ a, ∃ c : ℂ, q a y = c • u₀ := fun a => hl _ fun k hk => by rw [← h2, hy k hk]
  choose c hc using this
  refine ⟨∑ a, c a • ι a, fun g u => ?_, ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h1]
  · conv_rhs => rw [← h3]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hc, map_smul]
theorem alg_eqv {f : U →ₗ[ℂ] V} (hf : ∀ g u, f (σ g u) = τ (j g) (f u)) (z : MonoidAlgebra ℂ G) (u : U) :
    f (σ.asAlgebraHom z u) = τ.asAlgebraHom (MonoidAlgebra.mapDomain j z) (f u) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy => simp [MonoidAlgebra.mapDomain_add, hx, hy]
  | single h c => simp [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, hf]
theorem alg_eqv' {f : V →ₗ[ℂ] U} (hf : ∀ g y, f (τ (j g) y) = σ g (f y)) (z : MonoidAlgebra ℂ G) (y : V) :
    f (τ.asAlgebraHom (MonoidAlgebra.mapDomain j z) y) = σ.asAlgebraHom z (f y) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy => simp [MonoidAlgebra.mapDomain_add, hx, hy]
  | single h c => simp [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, hf]
end abs
section tensor
variable {H P V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {G U : P → Type} [∀ w, Group (G w)]
  [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
  (τ : Representation ℂ H V) (j : ∀ w, G w →* H) (σ : ∀ w, Representation ℂ (G w) (U w)) (u₀ : ∀ w, U w)
def IsPureVectorAt (w : P) (Y : V) : Prop := ∃ ψ : U w →ₗ[ℂ] V, (∀ g u, ψ (σ w g u) = τ (j w g) (ψ u)) ∧ ψ (u₀ w) = Y
variable {τ j σ u₀}
theorem tensor (comm : ∀ u w, u ≠ w → ∀ a b, j u a * j w b = j w b * j u a) (hs : ∀ w, Irr (σ w))
    (sp : ∀ w, Split τ (j w) (σ w)) (u0 : ∀ w, u₀ w ≠ 0) (S : Finset P) {Y₀ : V} (y0 : Y₀ ≠ 0) :
    ∃ Y, Y ≠ 0 ∧ (∀ w ∈ S, IsPureVectorAt τ j σ u₀ w Y) ∧ ∀ h : H, (∀ w ∈ S, ∀ g, h * j w g = j w g * h) → τ h Y₀ = Y₀ → τ h Y = Y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Y₀, y0, by simp, fun _ _ h => h⟩
  | insert w S hw ih =>
    obtain ⟨Y, Y0, h1, h2⟩ := ih
    obtain ⟨T, hT, ψ, a, b, c⟩ := pure (hs w) (sp w) Y0 (u0 w)
    refine ⟨T Y, b ▸ c, fun u hu => ?_, fun h hh e => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ⟨ψ, a, b.symm⟩
      · obtain ⟨ψ', a', b'⟩ := h1 u hu
        have ne : u ≠ w := fun e => hw (e ▸ hu)
        refine ⟨T ∘ₗ ψ', fun g x => ?_, by simp [b']⟩
        have : τ (j u g) * T = T * τ (j u g) := mul_comm_of_mem_Csp hT fun g' => by
          rw [← map_mul, ← map_mul, comm u w ne]
        have := LinearMap.congr_fun this (ψ' x)
        simp only [Module.End.mul_apply] at this
        simp only [LinearMap.comp_apply, a', this]
    · have : τ h * T = T * τ h := mul_comm_of_mem_Csp hT fun g => by
        rw [← map_mul, ← map_mul, hh w (Finset.mem_insert_self _ _)]
      have := LinearMap.congr_fun this Y
      simp only [Module.End.mul_apply] at this
      rw [this, h2 h (fun u hu => hh u (Finset.mem_insert_of_mem hu)) e]
end tensor
end LevelFixedVectors
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LevelFixedVectors
section spl
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1}
theorem split_of (hs : LocA.Spl j1 p) (M : Rp H) (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) (ρ : Rp G1)
    (ir : SymplecticTransfer.Irred ρ.π) (j : ρ.Y →ₗ[ℂ] M.Y) (j0 : j ≠ 0) (jN : ∀ y, j y ∈ N) (jh : ∀ a y, j (ρ.π a y) = M.π (j1 a) (j y)) :
    Split (LocA.invariantSubrepresentation₂ M N hN.2.1) j1 ρ.π := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  let τ := LocA.invariantSubrepresentation₂ M N hN.2.1
  let ipN : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ := (ip.comp N.subtype).compl₂ N.subtype
  have pd : LocalHarmonicAnalysis.PD ipN := ⟨fun x hx => i1 x.1 (by simpa using hx), fun x y => i2 x.1 y.1⟩
  have inv : ∀ g x y, ipN (τ g x) (τ g y) = ipN x y := fun g x y => i3 g x.1 y.1
  obtain ⟨-, h2⟩ := LocalHarmonicAnalysis.smoothFlathProperty_holds _ _ _ _ hs.fl2 N τ ipN (LocA.sub_adm M N hN hM) (LocA.sub_irr M N hN) pd inv
  have hT : (LinearMap.codRestrict N j jN) ∈ LocalHarmonicAnalysis.AlgebraicIntertwiners ρ.π τ j1 := fun g u => Subtype.ext (jh g u)
  have ne : LocalHarmonicAnalysis.AlgebraicIntertwiners ρ.π τ j1 ≠ ⊥ := fun e => j0 (by
    rw [e, Submodule.mem_bot] at hT
    ext y; simpa using congrArg Subtype.val (LinearMap.congr_fun hT y))
  obtain ⟨ipU, ipH, pk⟩ := h2 ρ.Y ρ.π ir ne
  intro y
  obtain ⟨m, ι, q, -, a, -, b, c⟩ := pk.split {y}
  exact ⟨m, fun i => (ι i).1, q, fun i g u => (ι i).2 g u, a, c y (by simp)⟩
theorem sub_alg (M : Rp H) (N : Submodule ℂ M.Y) (h : ∀ g, ∀ y ∈ N, M.π g y ∈ N) (r : MonoidAlgebra ℂ H) (y : N) :
    ((LocA.invariantSubrepresentation₂ M N h).asAlgebraHom r y).1 = M.π.asAlgebraHom r y.1 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y' hx hy => simp [hx, hy]
  | single g c => simp [Representation.asAlgebraHom_single]; rfl
end spl
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
abbrev inc (w : Pl E) : GLv (Fin 2) w →* GLTwoFiniteAdelic E := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion (n := 1) w
abbrev cpt (v : Pl E) (x : GLTwoFiniteAdelic E) : GLv (Fin 2) v := SimpleTraceFormula.cp v (e0 E (1 + 1) x)
theorem cpt_mul (v : Pl E) (x y : GLTwoFiniteAdelic E) : cpt v (x * y) = cpt v x * cpt v y := by
  simp only [cpt, map_mul]
theorem cpt_inv (v : Pl E) (x : GLTwoFiniteAdelic E) : cpt v x⁻¹ = (cpt v x)⁻¹ := by
  simp only [cpt, map_inv]
theorem cpt_inc (w : Pl E) (a) : cpt w (inc w a) = a := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.prw_placeInclusion w a
theorem cpt_inc_ne {u w : Pl E} (h : u ≠ w) (a) : cpt u (inc w a) = 1 := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.cp_placeInclusion h a
theorem projPGLTwo_inc (w : Pl E) (a) : projPGLTwo E (inc w a) = localToAdelicPGL w a := by
  show Matrix.ProjGenLinGroup.mk (e0 E (1 + 1) (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.placeInclusion w a)) = _
  rw [UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_placeInclusion]; rfl
theorem phi_heckeT (v : Pl E) : phi (projPGLTwo E) (heckeT v) = ArithmeticGroupCohomology.dbl ℂ (localToAdelicPGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (UnitaryTraceFormula.tk v 2 1) := by
  have e : ∀ h, projPGLTwo E ((e0 E (1 + 1)).symm.toMulEquiv.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL v) h) = localToAdelicPGL v h := fun h => by
    show Matrix.ProjGenLinGroup.mk (e0 E (1 + 1) ((e0 E (1 + 1)).symm _)) = _
    rw [ContinuousMulEquiv.apply_symm_apply]; rfl
  unfold heckeT ArithmeticGroupCohomology.dbl
  by_cases hf : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (UnitaryTraceFormula.tk v 2 1 : GLv (Fin 2) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin 2))).Finite
  · refine (AddMonoidHom.map_finsum_mem _ (phi (projPGLTwo E)).toAddMonoidHom hf).trans ?_
    exact finsum_mem_congr rfl fun h _ => by
      show phi (projPGLTwo E) _ = _
      rw [phi_single, e]
  · rw [finsum_mem_eq_zero_of_infinite, finsum_mem_eq_zero_of_infinite, map_zero]
    all_goals
      refine fun hfin => hf (hfin.subset fun h hh => ⟨hh, ?_⟩)
      simp [Function.mem_support]
theorem inc_lev {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (w : Pl E) {a} (ha : a ∈ J w) : inc w a ∈ (levelWithCentre J).K := by
  show projPGLTwo E (inc w a) ∈ prodSubgroupPGL J
  rw [projPGLTwo_inc]
  refine ⟨ArithmeticGroupCohomology.localToAdelicGL w a, Subgroup.mem_iInf.2 fun u => ?_, rfl⟩
  show ArithmeticGroupCohomology.localComponentGL u (ArithmeticGroupCohomology.localToAdelicGL w a) ∈ J u
  have e1 : ArithmeticGroupCohomology.localToAdelicGL w a = e0 E (1 + 1) (inc w a) := (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_placeInclusion w a).symm
  have e2 : ArithmeticGroupCohomology.localComponentGL u (ArithmeticGroupCohomology.localToAdelicGL w a) = cpt u (inc w a) := by rw [e1]; rfl
  rw [e2]
  by_cases h : u = w
  · subst h; rwa [cpt_inc]
  · rw [cpt_inc_ne h]; exact one_mem _
theorem lev_loc {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {x : GLTwoFiniteAdelic E} (hx : x ∈ (levelWithCentre J).K) (v : Pl E) :
    ∃ b ∈ J v, ∃ c : (Fv E v)ˣ, cpt v x = b * GeneralLinearGroup.scalar (Fin 2) c := by
  obtain ⟨b, hb, e⟩ := (show projPGLTwo E x ∈ prodSubgroupPGL J from hx)
  obtain ⟨z, hz, e'⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff'.1 e
  have h1 := GeneralLinearGroup.map_center_le (AutomorphicRepresentationsGL.ev v) hz
  have h2 : GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z ∈ Subgroup.center (GL (Fin 2) (Fv E v)) := h1
  rw [GeneralLinearGroup.center_eq_range_scalar] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨ArithmeticGroupCohomology.localComponentGL v b, (Subgroup.mem_iInf.1 hb v), c, ?_⟩
  show GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (e0 E (1 + 1) x) = _
  rw [hc]
  have : e0 E (1 + 1) x = b * z := e'.symm
  rw [this, map_mul]; rfl
theorem scal_fix (Pi : Cusp E (Fin 2)) (hW : ModularityOverCMFields.W0 Pi) (v : Pl E) (c : (Fv E v)ˣ) (y) :
    (Pi.loc v).π (GeneralLinearGroup.scalar (Fin 2) c) y = y := by
  have h := (LocalHarmonicAnalysis.locAll.1 E 2 Pi v).2.2.2.2.2.1 _ hW.2.2 c
  have e : ((AutomorphicRepresentationsGL.Hecke.one E).loc v) c = 1 := Classical.epsilon_spec (p := fun f : (Fv E v)ˣ →* ℂˣ => ∀ x, f x = (AutomorphicRepresentationsGL.Hecke.one E).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x)) ⟨1, fun x => rfl⟩ c
  rw [h, e]; simp
theorem lev_fix {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (Pi : Cusp E (Fin 2)) (hW : ModularityOverCMFields.W0 Pi) {x : GLTwoFiniteAdelic E} (hx : x ∈ (levelWithCentre J).K) (v : Pl E)
    {y} (hy : ∀ z ∈ J v, (Pi.loc v).π z y = y) : (Pi.loc v).π (cpt v x) y = y := by
  obtain ⟨b, hb, c, e⟩ := lev_loc hx v
  rw [e, map_mul, Module.End.mul_apply, scal_fix Pi hW, hy b hb]
theorem fix_all (F : Subgroup (GLTwoFiniteAdelic E)) (S₀ : Finset (Pl E))
    (T : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) → x ∈ F) (S₁ : Finset (Pl E)) :
    ∀ x, (∀ v ∈ S₁, inc v (cpt v x) ∈ F) → (∀ v ∉ S₁, (v ∈ S₀ → cpt v x = 1) ∧ cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) → x ∈ F := by
  induction S₁ using Finset.induction_on with
  | empty =>
    intro x _ h
    exact T x (fun v hv => (h v (by simp)).1 hv) fun v => (h v (by simp)).2
  | insert w S hw ih =>
    intro x h1 h2
    have hc : ∀ v, v ≠ w → cpt v ((inc w (cpt w x))⁻¹ * x) = cpt v x := fun v hv => by
      rw [cpt_mul, cpt_inv, cpt_inc_ne hv, inv_one, one_mul]
    have hw1 : cpt w ((inc w (cpt w x))⁻¹ * x) = 1 := by
      rw [cpt_mul, cpt_inv, cpt_inc, inv_mul_cancel]
    have := ih ((inc w (cpt w x))⁻¹ * x) (fun v hv => by
        rw [hc v (fun e => hw (e ▸ hv))]
        exact h1 v (Finset.mem_insert_of_mem hv)) fun v hv => by
      by_cases e : v = w
      · subst e; rw [hw1]; exact ⟨fun _ => rfl, one_mem _⟩
      · rw [hc v e]; exact h2 v (by simp [e, hv])
    have h3 := F.mul_mem (h1 w (Finset.mem_insert_self _ _)) this
    rwa [mul_inv_cancel_left] at h3
end LevelFixedVectors
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LevelFixedVectors
section ss
variable {G : Type} [Group G] {M : Rp G}
theorem fin_vec (h : IsSemisimpleRepresentation₂ M) (F : Finset (Submodule ℂ M.Y)) (hF : ∀ N ∈ F, IsIrreducibleSubrepresentation M N) : ∀ y ∈ ⨆ N ∈ F, N, y ≠ 0 →
    ∃ N ∈ F, ∃ e : Module.End ℂ M.Y, Eqv M e ∧ ∃ y' ∈ N, y' ≠ 0 ∧ e y' = e y ∧ ∀ v ∈ N, e v = 0 → v = 0 := by
  induction F using Finset.induction_on with
  | empty => intro y hy y0; simp at hy; exact (y0 hy).elim
  | insert N₀ F hn ih =>
    intro y hy y0
    rw [Finset.iSup_insert] at hy
    by_cases hc : y ∈ ⨆ N ∈ F, N
    · obtain ⟨N, hN, r⟩ := ih (fun N h => hF N (Finset.mem_insert_of_mem h)) y hc y0
      exact ⟨N, Finset.mem_insert_of_mem hN, r⟩
    · obtain ⟨n₀, hn₀, c, hc', rfl⟩ := Submodule.mem_sup.1 hy
      have inv : IsInvariantSubmodule M (⨆ N ∈ F, N) := IsInvariantSubmodule.iSup fun N => IsInvariantSubmodule.iSup fun hN => (hF N (Finset.mem_insert_of_mem hN)).2.1
      obtain ⟨p, a, b, c2⟩ := h.1 _ inv
      have ec : (1 - p) c = 0 := by simp [c2 c hc']
      have ee : (1 - p) (n₀ + c) = (1 - p) n₀ := by rw [map_add, ec, add_zero]
      have n0 : n₀ ≠ 0 := fun e => hc (by simpa [e] using hc')
      have e0' : (1 - p) n₀ ≠ 0 := fun e => hc (by
        have : n₀ = p n₀ := by simpa [sub_eq_zero] using e
        rw [this]
        exact add_mem (b _) hc')
      have hN₀ := hF N₀ (Finset.mem_insert_self _ _)
      have nz : N₀.map (1 - p) ≠ ⊥ := fun e => e0' (by
        have : (1 - p) n₀ ∈ N₀.map (1 - p) := ⟨n₀, hn₀, rfl⟩
        rw [e, Submodule.mem_bot] at this; exact this)
      exact ⟨N₀, Finset.mem_insert_self _ _, 1 - p, a.equivariant_one_sub, n₀, hn₀, n0, ee.symm, irr_inj hN₀ a.equivariant_one_sub nz⟩
theorem eqv_alg {e : Module.End ℂ M.Y} (a : Eqv M e) (t : MonoidAlgebra ℂ G) (v : M.Y) :
    e (M.π.asAlgebraHom t v) = M.π.asAlgebraHom t (e v) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c => simp [Representation.asAlgebraHom_single, a g]
theorem inv_alg {N : Submodule ℂ M.Y} (hN : IsInvariantSubmodule M N) (t : MonoidAlgebra ℂ G) {v : M.Y} (hv : v ∈ N) : M.π.asAlgebraHom t v ∈ N := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  | single g c =>
    rw [Representation.asAlgebraHom_single]
    exact N.smul_mem c (hN g v hv)
theorem inherit {N : Submodule ℂ M.Y} (hN : IsInvariantSubmodule M N) {e : Module.End ℂ M.Y} (a : Eqv M e) {y y' : M.Y} (hy' : y' ∈ N) (ee : e y' = e y)
    (inj : ∀ v ∈ N, e v = 0 → v = 0) (t : MonoidAlgebra ℂ G) (θ : ℂ) (h : M.π.asAlgebraHom t y = θ • y) :
    M.π.asAlgebraHom t y' = θ • y' := by
  have := inj (M.π.asAlgebraHom t y' - θ • y') (sub_mem (inv_alg hN t hy') (N.smul_mem θ hy')) (by
    rw [map_sub, map_smul, eqv_alg a, ee, ← eqv_alg a, h, map_smul, sub_self])
  exact sub_eq_zero.1 this
end ss
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem inv_part (u : GLTwoHarmonicDatum E) {Z} (hZ : u.d.g.π.IrrSub Z) : IsInvariantSubmodule u.M (part u.d.g u.i Z) := fun x y hy p _ => by
  rw [u.harm.eqv]; exact hZ.1.2 _ _ (hy p trivial)
theorem semisimple_module_M (u : GLTwoHarmonicDatum E) : IsSemisimpleRepresentation₂ u.M := ss u.glTwoFiniteAdelicGroupProperty u.harm.hm
theorem ex_N (u : GLTwoHarmonicDatum E) {y : u.M.Y} (y0 : y ≠ 0) : ∃ Z, u.d.g.π.IrrSub Z ∧ ∃ N, IsIrreducibleSubrepresentation u.M N ∧ N ≤ part u.d.g u.i Z ∧
    ∃ e : Module.End ℂ u.M.Y, Eqv u.M e ∧ ∃ y' ∈ N, y' ≠ 0 ∧ e y' = e y ∧ ∀ v ∈ N, e v = 0 → v = 0 := by
  let A : Set (Submodule ℂ u.M.Y) := {N | IsIrreducibleSubrepresentation u.M N ∧ ∃ Z, u.d.g.π.IrrSub Z ∧ N ≤ part u.d.g u.i Z}
  have top : sSup A = ⊤ := top_unique (by
    rw [← u.harm.span]
    refine iSup₂_le fun Z hZ => ?_
    refine ((semisimple_module_M u).span (inv_part u hZ)).trans (iSup_le fun N => le_sSup ⟨N.2.1, Z, hZ, N.2.2⟩))
  have hy : y ∈ sSup A := by rw [top]; trivial
  obtain ⟨F, hF, hyF⟩ := Submodule.mem_sSup_iff_exists_finset.1 hy
  obtain ⟨N, hN, r⟩ := fin_vec (semisimple_module_M u) F (fun N h => (hF h).1) y hyF y0
  obtain ⟨h1, Z, hZ, h2⟩ := hF hN
  exact ⟨Z, hZ, N, h1, h2, r⟩
def HasLocalComponentMaps₂ (u : GLTwoHarmonicDatum E) (Pi : Cusp E (Fin 2)) (N : Submodule ℂ u.M.Y) : Prop := ∀ w, ∃ j : (Pi.loc w).Y →ₗ[ℂ] u.M.Y, j ≠ 0 ∧ (∀ y, j y ∈ N) ∧
  ∀ a y, j ((Pi.loc w).π a y) = u.M.π (inc w a) (j y)
theorem hasLocalComponentMaps_of_irreducible₂ (u : GLTwoHarmonicDatum E) {Zs Pi} (hc : u.d.cor Zs Pi) {N} (hN : IsIrreducibleSubrepresentation u.M N) (hZ : N ≤ part u.d.g u.i Zs) : HasLocalComponentMaps₂ u Pi N := fun w => by
  obtain ⟨j, a, b, c⟩ := u.glTwoCompatibility.loc Zs Pi hc N hN ⟨1, fun y hy => ⟨hZ hy, fun h => h, fun x => rfl⟩⟩ w
  refine ⟨j, a, b, fun g y => ?_⟩
  have := c (inc w g) (fun v hv => cpt_inc_ne hv g) y
  rwa [show SimpleTraceFormula.cp w (e0 E (1 + 1) (inc w g)) = g from cpt_inc w g] at this
theorem split_of_hasLocalComponentMaps₂ (u : GLTwoHarmonicDatum E) {Pi : Cusp E (Fin 2)} {N} (hN : IsIrreducibleSubrepresentation u.M N) (hL : HasLocalComponentMaps₂ u Pi N) (w : Pl E) :
    Split (LocA.invariantSubrepresentation₂ u.M N hN.2.1) (inc w) (Pi.loc w).π := by
  obtain ⟨j, a, b, c⟩ := hL w
  exact split_of (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.spl u.d w) u.M N hN u.harm.hm _ (LocalHarmonicAnalysis.locAll.1 E 2 Pi w).1.1.2 j a b c
theorem iso_one {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {M : Rp (GLTwoFiniteAdelic E)} {y : M.Y} (h : IsIsotypicVector (levelWithCentre J) M y) {x} (hx : x ∈ (levelWithCentre J).K) : M.π x y = y := by
  have e : (levelWithCentre J).χ ⟨x, hx⟩ = 1 := rfl
  have := h ⟨x, hx⟩
  rw [e] at this
  simpa using this
theorem iso_of {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {M : Rp (GLTwoFiniteAdelic E)} {y : M.Y} (h : ∀ x ∈ (levelWithCentre J).K, M.π x y = y) : IsIsotypicVector (levelWithCentre J) M y := fun x => by
  have e : (levelWithCentre J).χ x = 1 := rfl
  rw [e, h x.1 x.2]
  simp
theorem loc_vec (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {Pi : Cusp E (Fin 2)} {N} (hN : IsIrreducibleSubrepresentation u.M N) (hL : HasLocalComponentMaps₂ u Pi N)
    {Y} (hY : Y ∈ N) (Y0 : Y ≠ 0) (hI : IsIsotypicVector (levelWithCentre J) u.M Y) (w : Pl E) : ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z ∈ J w, (Pi.loc w).π z y = y) ∧
      ∀ z (s : ℂ), u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc w) z) Y = s • Y → (Pi.loc w).π.asAlgebraHom z y = s • y := by
  obtain ⟨m, ι, q, h1, h2, h3⟩ := split_of_hasLocalComponentMaps₂ u hN hL w ⟨Y, hY⟩
  obtain ⟨a, ha⟩ : ∃ a, q a ⟨Y, hY⟩ ≠ 0 := by
    by_contra hh
    have hh' : ∀ a, q a ⟨Y, hY⟩ = 0 := fun a => by
      by_contra h'
      exact hh ⟨a, h'⟩
    have : (⟨Y, hY⟩ : N) = 0 := by rw [← h3]; simp [hh']
    exact Y0 (congrArg Subtype.val this)
  refine ⟨_, ha, fun z hz => ?_, fun z s e => ?_⟩
  · rw [← h2]
    congr 1
    exact Subtype.ext (iso_one hI (inc_lev w hz))
  · rw [← alg_eqv' (h2 a), ← map_smul]
    congr 1
    exact Subtype.ext ((sub_alg _ _ _ _ _).trans e)
theorem pure_vec (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) {Pi : Cusp E (Fin 2)} (hW : ModularityOverCMFields.W0 Pi)
    (y : ∀ w, (Pi.loc w).Y) (hy : ∀ w, y w ≠ 0 ∧ ∀ z ∈ J w, (Pi.loc w).π z (y w) = y w) {N} (hN : IsIrreducibleSubrepresentation u.M N) (hL : HasLocalComponentMaps₂ u Pi N) :
    ∃ Y ∈ N, Y ≠ 0 ∧ IsIsotypicVector (levelWithCentre J) u.M Y ∧ ∀ w z (s : ℂ), (Pi.loc w).π.asAlgebraHom z (y w) = s • y w →
      u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc w) z) Y = s • Y := by
  have sp := split_of_hasLocalComponentMaps₂ u hN hL
  have hs : ∀ w, Irr (Pi.loc w).π := fun w => (LocalHarmonicAnalysis.locAll.1 E 2 Pi w).1.1.2.2
  obtain ⟨Y₀, hY₀, Y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  have hU : (e0 E (1 + 1)).symm ⁻¹' {h | u.M.π h Y₀ = Y₀} ∈ 𝓝 (1 : SimpleTraceFormula.GF E (1 + 1)) :=
    ((u.harm.hm.1 Y₀).preimage (e0 E (1 + 1)).symm.continuous).mem_nhds (by simp)
  obtain ⟨S, V, hV, hSV⟩ := u.d.hS.nhd _ hU
  let S₀ : Finset (Pl E) := S ∪ hJ.2.toFinset
  have comm : ∀ a w, a ≠ w → ∀ (g : GLv (Fin 2) a) (g' : GLv (Fin 2) w), inc a g * inc w g' = inc w g' * inc a g := fun a w h g g' =>
    ((UnitaryTraceFormula.MatrixAlgebraLatticeDatum.spl u.d w).comm g' (inc a g) (cpt_inc_ne h.symm g)).symm
  obtain ⟨Y, YN, h1, h2⟩ := tensor (τ := LocA.invariantSubrepresentation₂ u.M N hN.2.1) (j := fun w => inc w) (σ := fun w => (Pi.loc w).π) (u₀ := y)
    comm hs sp (fun w => (hy w).1) S₀ (Y₀ := ⟨Y₀, hY₀⟩) (fun e => Y0 (congrArg Subtype.val e))
  have tail : ∀ x, (∀ v ∈ S₀, cpt v x = 1) → (∀ v, cpt v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) → u.M.π x Y.1 = Y.1 := fun x a b => by
    refine congrArg Subtype.val (h2 x (fun w hw g => ((UnitaryTraceFormula.MatrixAlgebraLatticeDatum.spl u.d w).comm g x (a w hw)).symm) (Subtype.ext ?_))
    have := hSV (e0 E (1 + 1) x) (fun v hv => ?_) fun v _ => b v
    · have h' : u.M.π x Y₀ = Y₀ := by simpa using this
      exact h'
    · show cpt v x ∈ V v
      rw [a v (Finset.mem_union_left _ hv)]
      exact mem_of_mem_nhds (hV v)
  have pr : ∀ w, IsPureVectorAt (LocA.invariantSubrepresentation₂ u.M N hN.2.1) (fun w => inc w) (fun w => (Pi.loc w).π) y w Y := fun w => by
    by_cases hw : w ∈ S₀
    · exact h1 w hw
    · have hJw : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
        by_contra e
        exact hw (Finset.mem_union_right _ (by simpa using e))
      refine line (sp w) (K := SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (fun k hk => Subtype.ext (tail _ (fun v hv => ?_) fun v => ?_)) fun u' hu' => ?_
      · exact cpt_inc_ne (show v ≠ w from fun e => hw (e ▸ hv)) k
      · by_cases e : v = w
        · subst e; rwa [cpt_inc]
        · rw [cpt_inc_ne e]; exact one_mem _
      · exact QuaternionJacquetLanglands.Fl.sph_line (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E 2 Pi w).1.1 (y w) u' (hy w).1 (fun z hz => (hy w).2 z (hJw ▸ hz)) hu'
  have lf : ∀ w a, (Pi.loc w).π a (y w) = y w → u.M.π (inc w a) Y.1 = Y.1 := fun w a h => by
    obtain ⟨ψ, a1, b1⟩ := pr w
    have := a1 a (y w)
    rw [h, b1] at this
    exact (congrArg Subtype.val this).symm
  let F : Subgroup (GLTwoFiniteAdelic E) := { carrier := {h | u.M.π h Y.1 = Y.1}
                                              mul_mem' := fun {a b} ha hb => by
                                                show u.M.π (a * b) Y.1 = Y.1
                                                rw [map_mul, Module.End.mul_apply, show u.M.π b Y.1 = Y.1 from hb, show u.M.π a Y.1 = Y.1 from ha]
                                              one_mem' := by show u.M.π 1 Y.1 = Y.1; simp
                                              inv_mem' := fun {a} ha => by
                                                show u.M.π a⁻¹ Y.1 = Y.1
                                                conv_lhs => rw [← show u.M.π a Y.1 = Y.1 from ha]
                                                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl }
  refine ⟨Y.1, Y.2, fun e => YN (Subtype.ext e), iso_of fun x hx => ?_, fun w z s e => ?_⟩
  · have fin := Filter.eventually_cofinite.1 (u.d.hS.ae (e0 E (1 + 1) x))
    refine fix_all F S₀ tail (S₀ ∪ fin.toFinset) x (fun v _ => lf v _ (lev_fix Pi hW hx v (hy v).2)) fun v hv => ?_
    simp only [Finset.mem_union, not_or] at hv
    exact ⟨fun h => (hv.1 h).elim, by simpa using hv.2⟩
  · obtain ⟨ψ, a1, b1⟩ := pr w
    have := alg_eqv (τ := u.M.π) (j := inc w) (σ := (Pi.loc w).π) (f := N.subtype ∘ₗ ψ) (fun g x => congrArg Subtype.val (a1 g x)) z (y w)
    rw [e, map_smul] at this
    simp only [LinearMap.comp_apply, b1, Submodule.subtype_apply] at this
    exact this.symm
end LevelFixedVectors
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LevelFixedVectors
section hk
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {r : ℕ} (z : CentralDirections S r)
theorem heckeAction_zero₂ (c : Frm G Gf ι) : heckeAction₂ 0 c = 0 := by
  funext x; simp [heckeAction₂]
theorem heckeAction_add₂ (s t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : heckeAction₂ (s + t) c = heckeAction₂ s c + heckeAction₂ t c := by
  funext x; simp [heckeAction₂]
theorem heckeAction_sub₂ (s t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) : heckeAction₂ (s - t) c = heckeAction₂ s c - heckeAction₂ t c := by
  funext x; simp [heckeAction₂]
theorem heckeAction_single_apply (h : Gf) (a : ℂ) (c : Frm G Gf ι) (x) : heckeAction₂ (MonoidAlgebra.single h a) c x = a • c (x.1, x.2 * h) :=
  ArithmeticGroupCohomology.transl_single _ _ _ _
theorem heck_zero_form (t : MonoidAlgebra ℂ Gf) : heckeAction₂ t (0 : Frm G Gf ι) = 0 := by
  funext x
  show ArithmeticGroupCohomology.transl _ t (0 : Gf → Finset ι → ℂ) x.2 = 0
  rw [map_zero]; rfl
theorem bas_lin {c c' : Frm G Gf ι} (s : ℂ) (h : z.Bas c) (h' : z.Bas c') : z.Bas (s • c + c') := fun j x =>
  ⟨by simp [Matrix.mulVec_add, Matrix.mulVec_smul, (h j x).1, (h' j x).1], fun t => by
    simp [(h j x).2 t, (h' j x).2 t]⟩
theorem phiModuleDegree_lin {c c' : Frm G Gf ι} {k : ℕ} (s : ℂ) (h : HasDegree₂ k c) (h' : HasDegree₂ k c') : HasDegree₂ k (s • c + c') := fun x P hP => by
  simp [h x P hP, h' x P hP]
theorem bas_zero : z.Bas (0 : Frm G Gf ι) := fun j x => ⟨by simp, fun t => rfl⟩
theorem bas_heck_of_bas {c : Frm G Gf ι} (h : z.Bas c) (t : MonoidAlgebra ℂ Gf) : z.Bas (heckeAction₂ t c) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => rw [heckeAction_zero₂]; exact bas_zero z
  | add s t hs ht =>
    rw [heckeAction_add₂]
    have := bas_lin z 1 hs ht
    rwa [one_smul] at this
  | single g a =>
    refine fun j x => ⟨?_, fun t => ?_⟩
    · rw [heckeAction_single_apply, Matrix.mulVec_smul, (h j (x.1, x.2 * g)).1, smul_zero]
    · rw [heckeAction_single_apply, heckeAction_single_apply]
      exact congrArg (a • ·) ((h j (x.1, x.2 * g)).2 t)
theorem phiModuleDegree_heck {c : Frm G Gf ι} {k : ℕ} (h : HasDegree₂ k c) (t : MonoidAlgebra ℂ Gf) : HasDegree₂ k (heckeAction₂ t c) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => rw [heckeAction_zero₂]; exact fun x P _ => rfl
  | add s t hs ht =>
    rw [heckeAction_add₂]
    have := phiModuleDegree_lin 1 hs ht
    rwa [one_smul] at this
  | single g a =>
    intro x P hP
    rw [heckeAction_single_apply]
    show a • c _ P = 0
    rw [h _ P hP, smul_zero]
end hk
section lev
variable {Gf : Type} [Group Gf] {T : Type} [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ Gf} (a : L.Act T)
theorem ideal_hecke {i : MonoidAlgebra ℂ Gf} (h : i ∈ L.ideal) : i ∈ L.hecke := fun x _ => L.ideal.mul_mem_left x h
theorem iso_kill {M : Rp Gf} {y : M.Y} (h : IsIsotypicVector L M y) {x : MonoidAlgebra ℂ Gf} (hx : x ∈ L.ideal) : M.π.asAlgebraHom x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simp [Representation.asAlgebraHom_single, h k]
  | zero => simp
  | add x y' _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
theorem iso_congr {M : Rp Gf} {y : M.Y} (h : IsIsotypicVector L M y) {x x' : MonoidAlgebra ℂ Gf} (hx : x - x' ∈ L.ideal) :
    M.π.asAlgebraHom x y = M.π.asAlgebraHom x' y := by
  have := iso_kill h hx
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
theorem act_prod : ∀ {n : ℕ} (A : Fin n → MonoidAlgebra ℂ Gf) (B : Fin n → T), (∀ j, A j ∈ L.hecke ∧ A j - a.op (B j) ∈ L.ideal) →
    (List.ofFn A).prod ∈ L.hecke ∧ (List.ofFn A).prod - a.op (List.ofFn B).prod ∈ L.ideal := by
  intro n
  induction n with
  | zero =>
    intro A B _
    have := a.alg 1
    simp only [map_one] at this
    simp only [List.ofFn_zero, List.prod_nil]
    refine ⟨one_mem _, ?_⟩
    have h := L.ideal.neg_mem this
    rwa [neg_sub] at h
  | succ n ih =>
    intro A B h
    simp only [List.ofFn_succ, List.prod_cons]
    obtain ⟨h1, h2⟩ := ih (fun j => A j.succ) (fun j => B j.succ) fun j => h j.succ
    refine ⟨mul_mem (h 0).1 h1, ?_⟩
    set y := (List.ofFn fun j : Fin n => A j.succ).prod
    set c := (List.ofFn fun j : Fin n => B j.succ).prod
    have e : A 0 * y - a.op (B 0 * c) = (A 0 - a.op (B 0)) * y + a.op (B 0) * (y - a.op c) - (a.op (B 0 * c) - a.op (B 0) * a.op c) := by
      noncomm_ring
    rw [e]
    exact sub_mem (add_mem (h1 _ (h 0).2) (L.ideal.mul_mem_left _ h2)) (a.mul _ _)
theorem comm_act (x b : T) {τ : MonoidAlgebra ℂ Gf} (he : τ - a.op b ∈ L.ideal) : a.op x * τ - τ * a.op x ∈ L.ideal := by
  have e : a.op x * τ - τ * a.op x = a.op x * (τ - a.op b) - (τ - a.op b) * a.op x + (a.op (b * x) - a.op b * a.op x) -
      (a.op (x * b) - a.op x * a.op b) := by
    rw [mul_comm b x]; noncomm_ring
  rw [e]
  exact sub_mem (add_mem (sub_mem (L.ideal.mul_mem_left _ he) (a.mem x _ he)) (a.mul _ _)) (a.mul _ _)
theorem theta_prod (θ : T →ₐ[ℂ] ℂ) : ∀ {n : ℕ} (B : Fin n → T), (∀ j, θ (B j) ≠ 0) → θ (List.ofFn B).prod ≠ 0 := by
  intro n
  induction n with
  | zero => intro B _; simp
  | succ n ih =>
    intro B h
    simp only [List.ofFn_succ, List.prod_cons, map_mul]
    exact mul_ne_zero (h 0) (ih _ fun j => h j.succ)
end lev
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem phi_inc (w : Pl E) (z : MonoidAlgebra ℂ (GLv (Fin 2) w)) :
    phi (projPGLTwo E) (MonoidAlgebra.mapDomain (inc w) z) = MonoidAlgebra.mapDomain (localToAdelicPGL w) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, hx, hy, MonoidAlgebra.mapDomain_add]
  | single h c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, phi_single, projPGLTwo_inc]
theorem form_mono {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (u : GLTwoHarmonicDatum E) (hle : (compactLevel (E := E) J).K ≤ (levelWithCentre J).K) {c}
    (h : Form u.S u.Γ (levelWithCentre J) c) : Form u.S u.Γ (compactLevel J) c :=
  ⟨⟨h.1.eqK, h.1.inv, fun k x => by
    have := h.1.lev ⟨k.1, hle k.2⟩ x
    have e : (levelWithCentre J).χ ⟨k.1, hle k.2⟩ = 1 := rfl
    have e' : (compactLevel J).χ k = 1 := rfl
    rw [e] at this
    rw [e']
    exact this⟩, h.2⟩
end LevelFixedVectors
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LevelFixedVectors
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem eig_exact (hCalc : Calc) (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} {T : Type} [CommRing T] [Algebra ℂ T]
    {a : (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).Act T} {k cl} (hC : ClMap u.Γ u.z (rationalToAdelicPGL E) (projPGLTwo E) a k cl) {η}
    (hF : Form u.S u.Γ (levelWithCentre J) η) (hB : u.z.Bas η) (hD : HasDegree₂ k η) (hd : dExt u.S η = 0) {t' : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)}
    (ht' : t' ∈ (levelWithCentre J).hecke) {t : T} (hm : MonoidAlgebra.mapDomain (projPGLTwo E) t' = a.op t) (θ : ℂ)
    (hx : t • cl η = algebraMap ℂ T θ • cl η) : IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ t' η - θ • η) := by
  obtain ⟨c1, c2, -, -⟩ := hCalc _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.Γ (levelWithCentre J)
  obtain ⟨-, -, -, -, -, -, -, hk, -, -⟩ := c2 η hF
  obtain ⟨f1, f2, -, -⟩ := hk t' ht'
  have hb' := bas_heck_of_bas u.z hB t'
  have hg' := phiModuleDegree_heck hD t'
  have hd' : dExt u.S (heckeAction₂ t' η) = 0 := by rw [f2, hd, heck_zero_form]
  obtain ⟨l1, l2, -⟩ := c1 η (heckeAction₂ t' η) (-θ) hF f1
  have hdl : dExt u.S ((-θ) • η + heckeAction₂ t' η) = 0 := by rw [l2, hd, hd']; simp
  have e0' : cl ((-θ) • η + heckeAction₂ t' η) = 0 := by
    rw [hC.lin η _ (-θ) hF hB hD hd f1 hb' hg' hd', hC.hk η t t' hF hB hD hd hm, hx, map_neg, neg_smul, neg_add_cancel]
  obtain ⟨β, b1, -, b3⟩ := (hC.ker _ l1 (bas_lin u.z _ hB hb') (phiModuleDegree_lin _ hD hg') hdl).1 e0'
  refine ⟨β, b1, b3.trans ?_⟩
  rw [neg_smul, sub_eq_neg_add]
theorem a2out : A2outOf := by
  rintro ⟨hIn, hDeRh, hPoincareLemmaSymmetricSpace, hRes, hAcy, hInjC, hEx, hCmp, hCuspsExistGLTwo, hLevelAveragingGLTwo, hTemperedL2EigenfunctionIsCuspidal, hEis2, hDegreeRangeGLTwo, hWt2, hArch2, hCore2, hD1, hD2, -, -, -, -⟩
    E _ _ J hJ T _ _ a θ k x x0 hx ⟨v₀, t₀, s₀, hsph, hθ, hs₀⟩ hne
  obtain ⟨hEP, hStar, hCalc, hFlow, hSmoo, -, -, hHRepC, -⟩ := id hIn
  obtain ⟨groupStructure₂, lgf, ⟨u⟩⟩ := hEx E
  obtain ⟨h, hH, -, -, -, -, -, -, -⟩ := hHRepC hEP hCalc hSmoo _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.δ u.w u.d.g 1 u.M u.i u.I u.w1 u.glTwoSmoothness u.harm
  obtain ⟨hO, hCp, hle, hleK, ⟨π, hQ⟩, pr, hpr⟩ := hLevelAveragingGLTwo hCalc E u J hJ
  obtain ⟨cl, hC⟩ := hDeRh hCalc hPoincareLemmaSymmetricSpace hRes hAcy _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.lie.star u.Γ _ u.z (PGq E) (PGa E) T (rationalToAdelicPGL E) (projPGLTwo E) π
    (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)) a hQ k
  obtain ⟨η, hF, hB, hD, hd, rfl⟩ := hC.surj x
  have hp := hQ.ps
  obtain ⟨a', ha'⟩ := act_lift _ hp a
  have hE : ∀ t, IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ (a'.op t) η - θ t • η) := fun t =>
    eig_exact hCalc u hC hF hB hD hd (a'.mem t) (ha' t) (θ t) (hx t)
  have hNE : ¬ IsExactForm₂ u.S u.Γ (levelWithCentre J) η := by
    rintro ⟨β, hβ, e⟩
    obtain ⟨p1, p2, p3, -, -, -, -, -⟩ := hpr β (form_mono u hle hβ)
    obtain ⟨-, -, -, -, -, -, p7, -⟩ := hpr η (form_mono u hle hF)
    exact x0 ((hC.ker η hF hB hD hd).2 ⟨pr β, p1, p2, by rw [p3, e, p7 hF hB]⟩)
  have sph : ∀ {v : Pl E} {t : T}, SphTwo a v t → heckeT v ∈ (levelWithCentre J).hecke ∧ heckeT v - a'.op t ∈ (levelWithCentre J).ideal := fun {v t} hs => by
    have e : heckeT v - a'.op t ∈ (levelWithCentre J).ideal := mem_of_phi _ hp (by
      rw [map_sub, phi_heckeT, ha']
      have := (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).ideal.neg_mem hs.2
      rwa [neg_sub] at this)
    refine ⟨?_, e⟩
    have := add_mem (ideal_hecke e) (a'.mem t)
    rwa [sub_add_cancel] at this
  obtain ⟨C, hCu⟩ := hCuspsExistGLTwo hD1 hD2 E u
  obtain ⟨n, χ, hχ, hEis⟩ := hEis2 hCalc hFlow hAcy hRes E u C hCu J hJ
  have hj : ∀ j, ∃ v t, SphTwo a v t ∧ θ t ≠ eisEv (χ j) v := fun j => hne (χ j) (hχ j).1 (hχ j).2
  choose vj tj hsj hθj using hj
  let A : Fin n → MonoidAlgebra ℂ (GLTwoFiniteAdelic E) := fun j => heckeT (vj j) - algebraMap ℂ _ (eisEv (χ j) (vj j))
  let B : Fin n → T := fun j => tj j + algebraMap ℂ T (-eisEv (χ j) (vj j))
  have hAB : ∀ j, A j ∈ (levelWithCentre J).hecke ∧ A j - a'.op (B j) ∈ (levelWithCentre J).ideal := fun j => by
    obtain ⟨s1, s2⟩ := sph (hsj j)
    refine ⟨sub_mem s1 ((levelWithCentre J).hecke.algebraMap_mem _), ?_⟩
    have e : A j - a'.op (B j) = (heckeT (vj j) - a'.op (tj j)) - (a'.op (B j) - (a'.op (tj j) + a'.op (algebraMap ℂ T (-eisEv (χ j) (vj j))))) -
        (a'.op (algebraMap ℂ T (-eisEv (χ j) (vj j))) - algebraMap ℂ _ (-eisEv (χ j) (vj j))) := by
      simp only [A, map_neg]; abel
    rw [e]
    exact sub_mem (sub_mem s2 (a'.add _ _)) (a'.alg _)
  obtain ⟨τ1, τ2⟩ := act_prod a' A B hAB
  have sne : θ (List.ofFn B).prod ≠ 0 := theta_prod θ B fun j => by
    simp only [B, map_add, AlgHom.commutes]
    exact sub_ne_zero.2 (hθj j)
  have hEx2 : IsExactForm₂ u.S u.Γ (levelWithCentre J) (heckeAction₂ (List.ofFn A).prod η - θ (List.ofFn B).prod • η) := by
    have e : heckeAction₂ (List.ofFn A).prod η = heckeAction₂ (a'.op (List.ofFn B).prod) η := by
      obtain ⟨-, c2, -, -⟩ := hCalc _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.Γ (levelWithCentre J)
      obtain ⟨-, -, -, -, -, -, -, -, hid, -⟩ := c2 η hF
      have := hid _ τ2
      rwa [heckeAction_sub₂, sub_eq_zero] at this
    rw [e]; exact hE _
  obtain ⟨sv1, sv2⟩ := sph hsph
  obtain ⟨y, y0, yI, yD, yB, yE⟩ := hCore2 hIn hPoincareLemmaSymmetricSpace hCmp hAcy hLevelAveragingGLTwo hTemperedL2EigenfunctionIsCuspidal hCuspsExistGLTwo hD1 hD2 E u h hH J hJ T a'.op θ (List.ofFn A).prod
    (θ (List.ofFn B).prod) v₀ t₀ s₀ η k (fun x => ⟨a'.mem x, comm_act a' x _ τ2⟩) τ1 sne hsph.1
    (by
      have := (levelWithCentre J).ideal.neg_mem sv2
      rwa [neg_sub] at this) hθ hs₀ (hEis vj fun j => (hsj j).1) hF hB hD hd hNE hE hEx2
  have hr := hDegreeRangeGLTwo hEP hStar hCalc hHRepC E u h hH y k y0 yD yB
  obtain ⟨Z, hZ, N, hN, hNZ, e, ea, y', hy', y'0, ee, inj⟩ := ex_N u y0
  obtain ⟨Pi, hc⟩ := u.glTwoCompatibility.ex Z hZ
  have yI' : IsIsotypicVector (levelWithCentre J) u.M y' := fun g => by
    have := inherit hN.2.1 ea hy' ee inj (MonoidAlgebra.single g.1 1) ((levelWithCentre J).χ g : ℂ) (by simpa using yI g)
    simpa using this
  have hW := hWt2 E u h hH J hJ Z Pi y' hc y'0 (fun p => hNZ hy' p trivial) yI'
  refine ⟨hr, Pi, hW, fun w => ?_⟩
  obtain ⟨yw, a1, a2, a3⟩ := loc_vec u hN (hasLocalComponentMaps_of_irreducible₂ u hc hN hNZ) hy' y'0 yI' w
  refine ⟨yw, a1, a2, fun t z hz => a3 z (θ t) ?_⟩
  rw [← iso_congr yI' (x := a'.op t) (x' := MonoidAlgebra.mapDomain (inc w) z) (mem_of_phi _ hp (by rw [map_sub, ha', phi_inc]; exact hz))]
  exact inherit hN.2.1 ea hy' ee inj _ _ (yE t)
theorem cuspFormToClassOfInputs_holds : CuspFormToClassOfInputs := by
  rintro ⟨hIn, hDeRh, hPoincareLemmaSymmetricSpace, hRes, hAcy, hInjC, hEx, hCmp, hCuspsExistGLTwo, hLevelAveragingGLTwo, hTemperedL2EigenfunctionIsCuspidal, hEis2, hDegreeRangeGLTwo, hWt2, hArch2, hCore2, hD1, hD2, -, -, -, -⟩
    E _ _ J hJ T _ _ a Pi y hW hy
  obtain ⟨hEP, hStar, hCalc, hFlow, hSmoo, -, -, hHRepC, -⟩ := id hIn
  obtain ⟨groupStructure₂, lgf, ⟨u⟩⟩ := hEx E
  obtain ⟨h, hH, -, -, -, -, hIso, hHk, -⟩ := hHRepC hEP hCalc hSmoo _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.δ u.w u.d.g 1 u.M u.i u.I u.w1 u.glTwoSmoothness u.harm
  obtain ⟨hO, hCp, hle, hleK, ⟨π, hQ⟩, -⟩ := hLevelAveragingGLTwo hCalc E u J hJ
  obtain ⟨Zs, y0, k, hc, y00, hZ, hD, hB⟩ := hArch2 hEP hCalc hHRepC E u h hH Pi hW
  obtain ⟨cl, hC⟩ := hDeRh hCalc hPoincareLemmaSymmetricSpace hRes hAcy _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.lie.star u.Γ _ u.z (PGq E) (PGa E) T (rationalToAdelicPGL E) (projPGLTwo E) π
    (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)) a hQ k
  have hp := hQ.ps
  obtain ⟨a', ha'⟩ := act_lift _ hp a
  have hZi := (u.glTwoCompatibility.irr Zs Pi hc).1
  let Yc : Submodule ℂ u.M.Y := Submodule.span ℂ (Set.range fun x => u.M.π x y0)
  have invY : IsInvariantSubmodule u.M Yc := fun g v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      exact Submodule.subset_span ⟨g * x, by simp⟩
    | zero => simp
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | smul c p _ hp => rw [map_smul]; exact Yc.smul_mem c hp
  have hy0 : y0 ∈ Yc := Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨N, hNY, hN⟩ := (semisimple_module_M u).2 Yc invY fun e => y00 (by rw [e, Submodule.mem_bot] at hy0; exact hy0)
  have good : ∀ m ∈ Yc, m ∈ part u.d.g u.i Zs ∧ HasDegree₂ k (h m) ∧ u.z.Bas (h m) := fun m hm => by
    induction hm using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      refine ⟨inv_part u hZi x y0 fun p _ => hZ p, fun g P hP => ?_, fun j g => ⟨?_, fun t => ?_⟩⟩
      · rw [hH.eqv]; exact hD _ P hP
      · rw [hH.eqv]; exact (hB j _).1
      · rw [hH.eqv, hH.eqv]; exact (hB j (g.1, g.2 * x)).2 t
    | zero =>
      rw [map_zero]
      exact ⟨zero_mem _, fun _ _ _ => rfl, bas_zero u.z⟩
    | add p q _ _ hp hq =>
      refine ⟨add_mem hp.1 hq.1, ?_, ?_⟩
      · rw [map_add]
        have := phiModuleDegree_lin 1 hp.2.1 hq.2.1
        rwa [one_smul] at this
      · rw [map_add]
        have := bas_lin u.z 1 hp.2.2 hq.2.2
        rwa [one_smul] at this
    | smul c p _ hp =>
      refine ⟨Submodule.smul_mem _ c hp.1, ?_, ?_⟩
      · rw [map_smul]
        have := phiModuleDegree_lin (c' := 0) c hp.2.1 (fun _ _ _ => rfl)
        rwa [add_zero] at this
      · rw [map_smul]
        have := bas_lin u.z (c' := 0) c hp.2.2 (bas_zero u.z)
        rwa [add_zero] at this
  have hNZ : N ≤ part u.d.g u.i Zs := fun m hm => (good m (hNY hm)).1
  obtain ⟨Y, YN, Y0, YI, YE⟩ := pure_vec u hJ hW y hy hN (hasLocalComponentMaps_of_irreducible₂ u hc hN hNZ)
  obtain ⟨-, gD, gB⟩ := good Y (hNY YN)
  have hF : Form u.S u.Γ (levelWithCentre J) (h Y) := (hIso (levelWithCentre J) Y).1 YI
  have hd := (hH.cl Y).1
  obtain ⟨C, hCu⟩ := hCuspsExistGLTwo hD1 hD2 E u
  refine ⟨k, cl (h Y), fun e => ?_, fun t w z s hz hs => ?_⟩
  · obtain ⟨β, b1, -, b3⟩ := (hC.ker _ hF gB gD hd).1 e
    exact Y0 (hInjC hIn _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty u.δ u.w u.d.g 1 u.M u.i u.I u.w1 u.glTwoSmoothness u.harm h hH (levelWithCentre J) (KfTwo E) 1 C hCu.dec hQ.opn hleK Y YI ⟨β, b1, b3⟩)
  · have e1 := hC.hk (h Y) t (a'.op t) hF gB gD hd (ha' t)
    have e2 : u.M.π.asAlgebraHom (a'.op t) Y = s • Y := by
      rw [iso_congr YI (x := a'.op t) (x' := MonoidAlgebra.mapDomain (inc w) z) (mem_of_phi _ hp (by rw [map_sub, ha', phi_inc]; exact hz))]
      exact YE w z s hs
    rw [← hHk, e2, map_smul] at e1
    have e3 := hC.lin (h Y) (h Y) (s - 1) hF gB gD hd hF gB gD hd
    have e4 : (s - 1) • h Y + h Y = s • h Y := by rw [sub_smul, one_smul, sub_add_cancel]
    rw [e4, e1, map_sub, map_one, sub_smul, one_smul, sub_add_cancel] at e3
    exact e3
end LevelFixedVectors
end LocallySymmetricDeRham
end
end
section
noncomputable section
namespace LocallySymmetricDeRham
theorem a2outOf_holds : A2outOf := LevelFixedVectors.a2out
theorem cuspFormToClassOfInputs_holds₂ : CuspFormToClassOfInputs := LevelFixedVectors.cuspFormToClassOfInputs_holds
end LocallySymmetricDeRham
end
end
