import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.Existence
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.PlaceDegree
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.ArtinSchreierPicard.FunctionFieldMap
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂

variable {k F : Type} [Field k] [Field F] [Algebra k F]

section
variable {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) [IsDomain (ArtinSchreierRing l k)]

def Phi : ArtinSchreierFunctionField l k →+* F := IsFractionRing.lift (psi_inj hA)

theorem Phi_alg (a : ArtinSchreierRing l k) : Phi hA (algebraMap _ _ a) = psi (k := k) l Y w hA.2.2.2.2.2.2 a :=
  IsFractionRing.lift_algebraMap _ _

theorem Phi_k (c : k) : Phi hA (algebraMap k _ c) = algebraMap k F c := by
  rw [IsScalarTower.algebraMap_apply k (ArtinSchreierRing l k) (ArtinSchreierFunctionField l k), Phi_alg, AdjoinRoot.algebraMap_eq',
    RingHom.comp_apply, psi, AdjoinRoot.lift_of, coe_eval₂RingHom, Polynomial.algebraMap_apply, eval₂_C]
  rfl

theorem phi_artinSchreierBaseCoord : Phi hA (ArtinSchreierBaseCoord l k) = Y := by
  rw [ArtinSchreierBaseCoord, Phi_alg, psi, AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_X]

theorem Phi_s : Phi hA (ArtinSchreierRoot l k) = w := by
  rw [ArtinSchreierRoot, Phi_alg, psi, AdjoinRoot.lift_root]

theorem Phi_surj : Function.Surjective (Phi hA) := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k ({Y, w} : Set F) := hA.2.2.2.2.2.1 ▸ IntermediateField.mem_top
  let E : IntermediateField k F :=
    { carrier := Set.range (Phi hA)
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ _ _⟩
      algebraMap_mem' := fun c => ⟨_, Phi_k hA c⟩ }
  have hle : IntermediateField.adjoin k ({Y, w} : Set F) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl)
    · exact ⟨_, phi_artinSchreierBaseCoord hA⟩
    · exact ⟨_, Phi_s hA⟩
  exact hle hx

def eqv : ArtinSchreierFunctionField l k ≃+* F := RingEquiv.ofBijective (Phi hA) ⟨(Phi hA).injective, Phi_surj hA⟩

def pb (V : HPlace k F) : HPlace k (ArtinSchreierFunctionField l k) :=
  ⟨V.1.comap (Phi hA), fun c => by rw [ValuationSubring.mem_comap, Phi_k]; exact V.2.1 c, fun h => V.2.2 (by
    rw [eq_top_iff]; intro x _
    obtain ⟨y, rfl⟩ := Phi_surj hA x
    have : y ∈ V.1.comap (Phi hA) := h ▸ ValuationSubring.mem_top _
    exact this)⟩

theorem pb_injective₂ (V V' : HPlace k F) (h : pb hA V = pb hA V') : V = V' := by
  apply Subtype.ext; ext x
  obtain ⟨y, rfl⟩ := Phi_surj hA x
  have := congrArg (fun P : HPlace k (ArtinSchreierFunctionField l k) => y ∈ P.1) h
  simpa [pb, ValuationSubring.mem_comap] using this

def pf (P : HPlace k (ArtinSchreierFunctionField l k)) : HPlace k F :=
  ⟨P.1.comap (eqv hA).symm.toRingHom, fun c => by
    rw [ValuationSubring.mem_comap]
    have : (eqv hA).symm (algebraMap k F c) = algebraMap k _ c := by
      rw [RingEquiv.symm_apply_eq]; exact (Phi_k hA c).symm
    change (eqv hA).symm (algebraMap k F c) ∈ P.1
    rw [this]; exact P.2.1 c, fun h => P.2.2 (by
    rw [eq_top_iff]; intro x _
    have : eqv hA x ∈ P.1.comap (eqv hA).symm.toRingHom := h ▸ ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this
    simpa using this)⟩

theorem pullback_pushforward_place_eq (P : HPlace k (ArtinSchreierFunctionField l k)) : pb hA (pf hA P) = P := by
  apply Subtype.ext; ext x
  change (eqv hA).symm (Phi hA x) ∈ P.1 ↔ x ∈ P.1
  have : (eqv hA).symm (Phi hA x) = x := (eqv hA).symm_apply_apply x
  rw [this]
end

theorem artinSchreier_model_po_holds : ModelStatement.ArtinSchreierUniquePole₂ := by
  intro l k F _ _ _ Y w hA
  haveI : Fact l.Prime := ⟨hA.1⟩
  haveI := hA.2.2.1
  haveI := hA.2.2.2.1
  haveI : IsDomain (ArtinSchreierRing l k) := artinSchreier_ring_isDomain l k hA.2.1
  obtain ⟨P, hP, huniq⟩ := L4_Inf l k hA.2.1
  have hmem : ∀ V : HPlace k F, Y ∈ V.1 ↔ ArtinSchreierBaseCoord l k ∈ (pb hA V).1 := fun V => by
    change _ ↔ Phi hA (ArtinSchreierBaseCoord l k) ∈ V.1
    rw [phi_artinSchreierBaseCoord]
  refine ⟨pf hA P, ?_, fun V hV => pb_injective₂ hA _ _ ?_⟩
  · show Y ∉ (pf hA P).1
    rw [hmem, pullback_pushforward_place_eq]; exact hP
  · rw [pullback_pushforward_place_eq]; exact huniq _ (by rwa [← hmem])
end PadicSections.G.ArtinSchreierPicard.FunctionFieldMap
