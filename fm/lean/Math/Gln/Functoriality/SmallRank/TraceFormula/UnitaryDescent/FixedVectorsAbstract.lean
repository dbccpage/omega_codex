import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LocalData
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertSemigroup
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.FixedVectorTrace₂
open AdelicMatching InertHeckeOperators UnitaryDescentAscent
section occ
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} {M : Rp H}
  {N : Submodule ℂ M.Y} {ρ : Rp G1}
theorem sch_of_occ (hs : LocA.Spl j1 p) (hM : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) (h : LocA.OccursAlong j1 M N ρ) : IsSchurIrreducible ρ := by
  obtain ⟨⟨ρ₀, o, ad⟩, u⟩ := LocA.occ M N hN hs hM
  obtain ⟨e, he⟩ := u ρ ρ₀ h o
  refine ⟨h.2.1, fun T hT => ?_⟩
  have k : ∀ g x, e.symm (ρ₀.π g x) = ρ.π g (e.symm x) := fun g x => e.injective (by simp [he])
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.schur_adm ad o.2.1 (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) (fun g x => by
    simp [k, hT, he])
  exact ⟨c, fun x => e.injective (by simpa using hc (e x))⟩
theorem le_isotypic_top_of_occurs {J : Subgroup H} {Jv : Subgroup G1} {q : H →* G1} (P : IsLocalProductDecomposition J Jv j1 q) (hN : IsIrreducibleSubrepresentation M N)
    (h : LocA.OccursAlong j1 M N ρ) : N ≤ up M j1 (⊤ : Submodule ℂ ρ.Y) := by
  obtain ⟨-, -, j, j0, jN, jh⟩ := h
  exact le_up P hN (j := j) jh j0 jN
end occ
variable {G Γ : Type} [Group G] [Group Γ] {M : Rp G} {N : Submodule ℂ M.Y} {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ}
  {J : Subgroup G} {Jv : Subgroup Γ}
theorem up_bot {y : M.Y} (h : y ∈ up M i (⊥ : Submodule ℂ σ.Y)) : y = 0 :=
  up_le (X := ⊥) (fun j _ u hu => by simp [show u = 0 from hu]) h
theorem fx_ne_bot_of_inf_fx_ne_bot (P : IsLocalProductDecomposition J Jv i p) (hσ : IsSchurIrreducible σ) (le : N ≤ up M i (⊤ : Submodule ℂ σ.Y)) (h : N ⊓ fx M J ≠ ⊥) :
    fx σ Jv ≠ ⊥ := fun e => by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨Λ, L⟩ := lift (M := M) (i := i) hσ
  have := L.mem_isotypic_fixed_of_fixed P (le hy.1) hy.2
  rw [e] at this
  exact y0 (up_bot this)
theorem gen_ne_of {X : Type} {Λs : Set X} {s : X → Γ} {χ : X → ℂ} (hσ : IsSchurIrreducible σ) (le : N ≤ up M i (⊤ : Submodule ℂ σ.Y))
    (hv : Fin' Jv) {V : Submodule ℂ M.Y} (hV : V ≤ restrictedGenHeckeEigenspace M i Jv Λs s χ) (h : N ⊓ V ≠ ⊥) : gen σ Jv Λs s χ ≠ ⊥ := fun e => by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨Λ, L⟩ := lift (M := M) (i := i) hσ
  have := (L.gen hv (le hy.1)).2 (hV hy.2)
  rw [e] at this
  exact y0 (up_bot this)
theorem fin_of (P : IsLocalProductDecomposition J Jv i p) (sur : Function.Surjective i) (hv : Fin' Jv) : Fin' J := fun g => by
  obtain ⟨t, rfl⟩ := sur g
  refine ((hv t).image fun d => ((i d.out : G) : G ⧸ J)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨_, ⟨p u, P.pJ _ hu, rfl⟩, ?_⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Jv (p u * t)
  have c2 := (P.comm t _ (P.p1 u)).eq
  simp only [hk, map_mul]
  rw [QuotientGroup.eq, show u * i t = i (p u) * ((i (p u))⁻¹ * u * i t) by group, ← c2]
  simpa [mul_assoc] using mul_mem (inv_mem (P.iJ _ k.2)) (mul_mem (inv_mem (P.iJ _ (P.pJ _ hu))) hu)
theorem gen_iso {ρ : Rp G} {X : Type} {Λs : Set X} {s : X → Γ} {χ : X → ℂ} (P : IsLocalProductDecomposition J Jv i p) (sur : Function.Surjective i)
    (hv : Fin' Jv) {y : ρ.Y} (hy : y ∈ gen (rs ρ i) Jv Λs s χ) : y ∈ gen ρ J Λs (fun x => i (s x)) χ := by
  have hJ := fin_of P sur hv
  rw [mem_gen hv] at hy
  rw [mem_gen hJ]
  have f : y ∈ fx ρ J := mem_fx_iff₂.2 fun k hk => by
    obtain ⟨t, rfl⟩ := sur k
    have : t ∈ Jv := by simpa [P.pi] using P.pJ _ hk
    exact mem_fx_iff₂.1 hy.1 t this
  exact ⟨f, fun x hx => (nil_loc ρ hJ P hv f).2 (hy.2 x hx)⟩
theorem schur_restrict_iff_of_surjective {ρ : Rp G} (sur : Function.Surjective i) : IsSchurIrreducible (rs ρ i) ↔ IsSchurIrreducible ρ := by
  have a : ∀ W : Submodule ℂ ρ.Y, (∀ g, ∀ y ∈ W, ρ.π (i g) y ∈ W) ↔ ∀ g, ∀ y ∈ W, ρ.π g y ∈ W := fun W =>
    ⟨fun h g => by obtain ⟨t, rfl⟩ := sur g; exact h t, fun h g => h _⟩
  have b : ∀ T : Module.End ℂ ρ.Y, (∀ g x, T (ρ.π (i g) x) = ρ.π (i g) (T x)) ↔ ∀ g x, T (ρ.π g x) = ρ.π g (T x) := fun T =>
    ⟨fun h g => by obtain ⟨t, rfl⟩ := sur g; exact h t, fun h g => h _⟩
  constructor
  · rintro ⟨⟨n, h⟩, s⟩
    exact ⟨⟨n, fun W hW => h W ((a W).2 hW)⟩, fun T hT => s T ((b T).2 hT)⟩
  · rintro ⟨⟨n, h⟩, s⟩
    exact ⟨⟨n, fun W hW => h W ((a W).1 hW)⟩, fun T hT => s T ((b T).1 hT)⟩
theorem finrank_fx_eq_of_iso {ρ ρ' : Rp G} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (J : Subgroup G) : Module.finrank ℂ (fx ρ J) = Module.finrank ℂ (fx ρ' J) := by
  obtain ⟨e, he⟩ := h
  refine LinearEquiv.finrank_eq (e.submoduleMap (fx ρ J) ≪≫ₗ LinearEquiv.ofEq _ _ ?_)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_fx_iff₂.2 fun k hk => by
      show ρ'.π k (e x) = e x
      rw [← he, mem_fx_iff₂.1 hx k hk]
  · intro hy
    refine ⟨e.symm y, mem_fx_iff₂.2 fun k hk => e.injective ?_, by simp⟩
    rw [he]; simpa using mem_fx_iff₂.1 hy k hk
end UnitaryBaseChange.FixedVectorTrace₂
