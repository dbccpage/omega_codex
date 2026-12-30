import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
namespace Model
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

theorem on_jFin (h : GLv v n) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v h : G K n) :=
  have ⟨a, _, c⟩ := (adelicAnalysis_aux_three_holds K n).jF v h
  ⟨a, fun w hw => c w (by simpa using hw)⟩

theorem eq_jFin {y : G K n} (hy : IsTrivialOffPlaces {v} y) : y = finitePlaceEmbedding v (gv v y) := by
  obtain ⟨a, b, c⟩ := (adelicAnalysis_aux_three_holds K n).jF v (gv v y)
  refine (adelicAnalysis_aux_three_holds K n).ext _ _ (hy.1.trans a.symm) fun w => ?_
  by_cases e : w = v
  · subst e; exact b.symm
  · rw [c w e]; exact hy.2 w (by simpa using e)

theorem self_mem (φ : G K n → ℂ) : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simp⟩

theorem lev_one {M : (Ad K)ˣ} {φ : G K n → ℂ} (h : Lev Set.univ M φ) : Lev {v} M φ :=
  fun y g hy => h y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩

theorem localComponent_idele_val_ne_zero (M : (Ad K)ˣ) : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero

open scoped Matrix.Norms.Operator in
theorem basis : ∀ U ∈ 𝓝 (1 : GLv v n), ∃ M : (Ad K)ˣ, PrincipalCongruenceSubgroup₉ v n (pv v M.val) ⊆ U := fun U hU => by
  have C := adelicAnalysis_aux_three_holds K n
  have t := (C.cont.2.2 v).tendsto 1
  rw [map_one] at t
  obtain ⟨ε, M, ε0, -, h⟩ := C.nhd' _ (t hU)
  refine ⟨M, fun κ hκ => ?_⟩
  obtain ⟨a, b, c⟩ := C.jF v κ
  have := h (finitePlaceEmbedding v κ) ⟨by rw [a]; simpa using ε0.le, fun w hw => absurd (Set.mem_univ w) hw, fun w => by
    by_cases e : w = v
    · subst e; rw [b]; exact hκ
    · rw [c w e]; exact ⟨one_mem _, fun _ _ => by simp⟩⟩
  rwa [Set.mem_preimage, b] at this

variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem exists_ne {π : Representation ℂ (GLv v n) V} (h : π.IsIrreducible) : ∃ x : V, x ≠ 0 := by
  by_contra! z
  obtain ⟨a, b, ab⟩ := exists_pair_ne (Subrepresentation π)
  exact ab (Subrepresentation.ext (Submodule.ext fun x => by rw [z x]; simp))

theorem smooth {π : Representation ℂ (GLv v n) V} {x : V} (h : {h | π h x = x} ∈ 𝓝 1) : SmoothVector π x :=
  Subgroup.isOpen_of_mem_nhds
    { carrier := {h | π h x = x}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : π a x = x) (hb : π b x = x) => show π (a * b) x = x by rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} (ha : π a x = x) => show π a⁻¹ x = x by
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] } h

theorem span_top {π : Representation ℂ (GLv v n) V} (h : π.IsIrreducible) {x : V} (hx : x ≠ 0) : Submodule.span ℂ (Set.range fun g => π g x) = ⊤ := by
  let W : Subrepresentation π := ⟨Submodule.span ℂ (Set.range fun g => π g x), fun g y hy => by
    have : Submodule.span ℂ (Set.range fun g => π g x) ≤ (Submodule.span ℂ (Set.range fun g => π g x)).comap (π g) :=
      Submodule.span_le.2 (by rintro _ ⟨g', rfl⟩; exact Submodule.subset_span ⟨g * g', by simp⟩)
    exact this hy⟩
  rcases eq_bot_or_eq_top W with e | e
  · have : x ∈ W.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    rw [e] at this
    exact absurd this hx
  · exact congrArg Subrepresentation.toSubmodule e

variable [AdeleTopologyProperties K] {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i : V →ₗ[ℂ] G K f.n → ℂ} (c : IsComponent f π i)
include c
theorem inj : Function.Injective i := (injective_iff_map_eq_zero i).2 fun x hx => by_contra fun e => (c.cl x e).1.ne hx

theorem range {x : V} (hx : x ≠ 0) : LinearMap.range i = spn {v} (i x) := by
  rw [LinearMap.range_eq_map, ← span_top c.irr hx, Submodule.map_span, spn]
  congr 1
  ext ψ
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨_, on_jFin h, funext (c.comm h x)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨gv v y, rfl⟩, funext fun g => by rw [c.comm, ← eq_jFin hy]⟩

theorem level {x : V} {t : v.adicCompletion K} (hx : x ≠ 0) (ht : t ≠ 0) :
    ∃ (S : Finset (Pl K)) (M : (Ad K)ˣ), IsModulus₂ S M ∧ Lev Set.univ M (i x) ∧ ‖pv v M.val‖ < 1 ∧ ‖pv v M.val‖ ≤ ‖t‖ ∧ IsSimpleVector v M (i x) := by
  obtain ⟨_, -, M₁, -, l₁⟩ := c.cl x hx
  obtain ⟨M₂, h₂⟩ : ∃ M₂ : (Ad K)ˣ, ‖pv v M₂.val‖ ≤ ‖t‖ := by
    rcases le_total ‖t‖ 1 with h | h
    · obtain ⟨M, -, e⟩ := s_LocalZetaFunction_modulusWithGivenComponent K v t ht h
      exact ⟨M, by rw [e]⟩
    · exact ⟨1, by simpa using h⟩
  obtain ⟨S, M, -, md, le, lt⟩ := s_LocalZetaFunction_St_mod K {v} M₁ M₂
  have l : Lev Set.univ M (i x) := fun y g hy => l₁ y g ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (le u).1⟩⟩
  refine ⟨S, M, md, l, lt v (by simp), (le v).2.trans h₂, lev_one l, fun ψ hψ ψ0 => ?_⟩
  obtain ⟨x', rfl⟩ : ψ ∈ LinearMap.range i := range c hx ▸ hψ.1
  rw [← range c (x := x') (by rintro rfl; exact ψ0 (map_zero _))]
  exact ⟨x, rfl⟩

theorem adm : IsAdmissible π := by
  refine ⟨fun x => ?_, fun U => ?_⟩
  · by_cases hx : x = 0
    · exact smooth (univ_mem' fun h => show π h x = x by rw [hx, map_zero])
    obtain ⟨_, -, M, -, l⟩ := c.cl x hx
    have lj := (s_LocalZetaFunction_levelIffLocalLevel K v f.n M _).1 (lev_one l)
    exact smooth (mem_of_superset (Proofs₂.BigCellSupportInduction.kl_nhd (adelic_analysis_basis_statement K) _ (localComponent_idele_val_ne_zero M))
      fun κ hκ => inj c (funext fun g => (c.comm κ x g).trans (lj κ hκ g)))
  · obtain ⟨x, hx⟩ := exists_ne c.irr
    obtain ⟨M, hM⟩ := basis _ U.mem_nhds_one
    have := s_WhittakerRays_St_adm1 K f (i x) {v} M (c.cl x hx)
    have le : (Submodule.span ℂ {x | ∀ h ∈ U, π h x = x}).map i ≤ Submodule.span ℂ {ψ | ψ ∈ spn {v} (i x) ∧ Lev (({v} : Finset (Pl K)) : Set (Pl K)) M ψ} := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨range c hx ▸ ⟨y, rfl⟩, ?_⟩
      rw [Finset.coe_singleton]
      exact (s_LocalZetaFunction_levelIffLocalLevel K v f.n M _).2 fun κ hκ g => by rw [← c.comm, hy κ (hM hκ)]
    have := Submodule.finiteDimensional_of_le le
    exact (Submodule.equivMapOfInjective i (inj c) _).symm.finiteDimensional

end Model

theorem s_model (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_model K := fun _ _ _ _ _ _ _ c =>
  ⟨have ⟨x, hx⟩ := Model.exists_ne c.irr
   have ⟨_, s, _⟩ := c.cl x hx
   s.mono fun _ ⟨a, h, _⟩ => ⟨a, h⟩,
   Model.inj c, fun _ => Model.range c, fun _ _ => Model.level c, Model.basis, Model.adm c⟩

end GeneralLinearForms.GodementJacquetLocalFactors
