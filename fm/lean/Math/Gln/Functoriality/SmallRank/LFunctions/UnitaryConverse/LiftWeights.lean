import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.RegroupedProducts
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Elimination
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.UnramifiedFamilies
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.V
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift UnitaryLift.Wh
open Matrix
section lift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem toGL_val' (w : Ov v) (g : LocalOddUnitary n v) (a b) : (toGL w g).val a b = evO w (M g a b) := rfl
open Classical in
def singleTerm₂ (w : Ov v) (c : Fv E w.1) : SemilocalCompletion v := mkA (Pi.single w c)
@[simp] theorem evalPlaceAbove_single_self (w : Ov v) (c) : evO w (singleTerm₂ w c) = c := by simp [singleTerm₂]
theorem evalPlaceAbove_single_of_ne {w u : Ov v} (h : u ≠ w) (c) : evO u (singleTerm₂ w c) = 0 := by simp [singleTerm₂, h]
def cw (w : Ov v) : Fv E w.1 →+* Fv E (cO w).1 := cL rfl
theorem ev_cs (w : Ov v) (x : SemilocalCompletion v) : evO (cO w) (star x) = cw w (evO w x) := semilocalEval_conjPlaceOver_star w x
theorem lift (hs : Split v) (w : Ov v) : Function.Surjective (toGL (n := n) w) := fun h => by
  have ne : ∀ c, evO w (star (singleTerm₂ w c)) = 0 := fun c =>
    (semilocalEval_star _ _).trans ((congrArg _ (evalPlaceAbove_single_of_ne ((split_iff' w).1 hs) c)).trans (map_zero _))
  let X : MM n (SemilocalCompletion v) := of fun a b => singleTerm₂ w (h.val a b) + star (singleTerm₂ w (h⁻¹.val b.rev a.rev))
  have e1 : ∀ a b, evO w (X a b) = h.val a b := fun a b => by rw [show X a b = _ + _ from rfl, map_add, ne, evalPlaceAbove_single_self, add_zero]
  have e2 : ∀ a b, evO w (sig X a b) = h⁻¹.val a b := fun a b => by
    rw [show sig X a b = star (_ + _) from rfl, star_add, star_star, map_add, ne, evalPlaceAbove_single_self, zero_add, Fin.rev_rev, Fin.rev_rev]
  have e3 : ∀ a b, evO w ((X * sig X) a b) = (1 : Matrix _ _ _) a b := fun a b => by
    simp only [mul_apply, map_sum, map_mul, e1, e2]; rw [← mul_apply, Units.mul_inv]
  refine ⟨mkM X (Matrix.ext fun a b => localAlgebra_ext fun u => ?_), Units.ext (Matrix.ext fun a b => by
    rw [toGL_val', M_mk, e1])⟩
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · simp [e3, one_apply, apply_ite (evO u)]
  · rw [show X * sig X = sig (X * sig X) by rw [sig_mul, sig_sig], sig_apply, ev_cs, e3]
    by_cases z : a = b
    · rw [z, one_apply_eq, one_apply_eq, map_one, map_one]
    · rw [one_apply_ne z, one_apply_ne (by simpa [eq_comm] using z), map_zero, map_zero]
end lift
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

def progressionBasePoint (l : AutomorphicTensorProduct.ArithProgressionWeights k) (n : ℕ) (w : AutomorphicRepresentationsGL.CP k) : ℤ := -l.c w.1.embedding - n * l.st w.1.embedding
def sW (l : AutomorphicTensorProduct.ArithProgressionWeights k) (w : AutomorphicRepresentationsGL.CP k) : ℕ := l.st w.1.embedding

theorem repIso_of_iso_same_model {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} (hs : Split v) (w : Ov v)
    {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ρ ρ' : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))}
    (h : IsIsomorphicViaPlace w 𝒲 ρ) (h' : IsIsomorphicViaPlace w 𝒲 ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨T, i, r, c⟩ := h
  obtain ⟨T', i', r', c'⟩ := h'
  let e : ρ.Y ≃ₗ[ℂ] ρ'.Y := (LinearEquiv.ofInjective T i).trans
    ((LinearEquiv.ofEq _ _ (r.trans r'.symm)).trans (LinearEquiv.ofInjective T' i').symm)
  have he : ∀ y, T' (e y) = T y := fun y => by
    have := (LinearEquiv.ofInjective T' i').apply_symm_apply
      (LinearEquiv.ofEq _ _ (r.trans r'.symm) (LinearEquiv.ofInjective T i y))
    exact congrArg Subtype.val this
  refine ⟨e, fun g y => ?_⟩
  obtain ⟨g, rfl⟩ := lift hs w g
  apply i'
  rw [he, c, c', he]

theorem wt_of (l : AutomorphicTensorProduct.ArithProgressionWeights k) (hl : ∀ φ, 1 ≤ l.st φ) {τ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))}
    (h : ∀ w : AutomorphicRepresentationsGL.CP k, τ.inf w.1.embedding = AutomorphicRepresentationsGL.ms (apL n (progressionBasePoint l n w) (sW l w)) ∧
      τ.inf (ComplexEmbedding.conjugate w.1.embedding) = AutomorphicRepresentationsGL.ms (-apL n (progressionBasePoint l n w) (sW l w))) : τ.Wt (l.a n) := by
  intro φ
  refine ⟨fun i j hij => ?_, ?_⟩
  · have h1 : ((1 : ℕ) : ℤ) ≤ l.st φ := by exact_mod_cast hl φ
    have h2 : ((i : ℕ) : ℤ) ≤ j := by exact_mod_cast hij
    simp only [AutomorphicTensorProduct.ArithProgressionWeights.a]
    have : (0 : ℤ) ≤ ((l.st φ : ℤ) - 1) := by simpa using h1
    nlinarith
  · let w : AutomorphicRepresentationsGL.CP k := ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩
    have hr : ∀ i : Fin (2 * n + 1), AutomorphicRepresentationsGL.rhoB (2 * n + 1) i = (n : ℂ) - (i : ℕ) := fun i => by
      simp only [AutomorphicRepresentationsGL.rhoB]; push_cast; ring
    have hm : InfinitePlace.mk w.1.embedding = InfinitePlace.mk φ := InfinitePlace.mk_embedding _
    rcases InfinitePlace.mk_eq_iff.1 hm with e | e
    · have e1 : w.1.embedding = φ := e
      have := (h w).1
      rw [e1] at this
      rw [this]
      refine Multiset.map_congr rfl fun i _ => ?_
      simp only [apL, progressionBasePoint, sW, AutomorphicTensorProduct.ArithProgressionWeights.a, e1, hr]
      push_cast; ring
    · have e1 : ComplexEmbedding.conjugate w.1.embedding = φ := e
      have := (h w).2
      rw [e1] at this
      rw [this]
      have hc : l.c φ = -l.c w.1.embedding := by rw [← e1, l.c_conj]
      have hs : l.st φ = l.st w.1.embedding := by rw [← e1, l.st_conj]
      rw [← Multiset.map_univ_val_equiv (Fin.revPerm (n := 2 * n + 1)), Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      have : ((Fin.rev i : Fin (2 * n + 1)) : ℕ) + (i : ℕ) = 2 * n := by
        have := Fin.val_rev i; have := i.2; omega
      have h3 : (((Fin.rev i : Fin (2 * n + 1)) : ℕ) : ℂ) = 2 * n - (i : ℕ) := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast this
      simp only [Function.comp, Fin.revPerm_apply, Pi.neg_apply, apL, progressionBasePoint, sW, AutomorphicTensorProduct.ArithProgressionWeights.a, hr, hc, hs]
      push_cast
      rw [h3]; ring

theorem cl_of {κ : ℝ} {ψ : UnramifiedTraceCharacter k} {m : BorelRadicalQuotientMeasure k n} {σ0 : Sigma0 ψ n κ} {σ 𝒲 z}
    {τ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))} {w : Pl k} {c : LocalHarmonicAnalysis.LinkedSegments.Cl (WeilDeligneTheory.ptV k w)}
    (hT : InT m σ0 σ 𝒲 z) (hw : w ∈ σ0.S1) (hs : ∀ v, Split v → ∀ w : Ov v, IsIsomorphicViaPlace w (𝒲 v) (τ.loc w.1))
    (h0 : LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k w) (σ0.τ0 w) = c) : AutomorphicTensorProduct.localComponentClass τ w = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ (z w)) c := by
  have sp : Split (orb w) := (split_iff (atO w)).2 fun e => σ0.sp w hw (by
    show cP w ∈ σ0.S1
    rw [show cP w = w from e]; exact hw)
  have r := repIso_of_iso_same_model sp (atO w) (hs _ sp (atO w)) (hT.2.2.2.2 w hw)
  subst h0
  exact (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso r).trans (BaseChangeAndInduction.tw_nu (x := WeilDeligneTheory.ptV k w) (z w) (σ0.τ0 w)).symm
end UnitaryConverseTheorem.V
