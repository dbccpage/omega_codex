import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupFrame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

section Map
variable {R R' : Type} [CommRing R] [CommRing R'] {Fn : Type} [FunLike Fn R R'] [RingHomClass Fn R R'] (f : Fn)

theorem hat_map (v : WildPrime D.K) (y : Mat (k + k + 1) R) (a c : Fin (k + k + 1 + 1)) :
    f (hat k v y a c) = hat k v (y.map f) a c := by
  unfold hat; split_ifs <;> simp

theorem map_upperRightBlock_apply (v : WildPrime D.K) (y : Mat (k + k + 1) R) (i l : Fin (k + 1)) :
    f (upperRightBlock₆ k v y i l) = upperRightBlock₆ k v (y.map f) i l := by simp only [upperRightBlock₆, Matrix.of_apply, hat_map]
theorem map_upperLeftBlock_apply (v : WildPrime D.K) (y : Mat (k + k + 1) R) (i l : Fin (k + 1)) :
    f (upperLeftBlock₃ k v y i l) = upperLeftBlock₃ k v (y.map f) i l := by simp only [upperLeftBlock₃, Matrix.of_apply, hat_map]
theorem blkV'_map (v : WildPrime D.K) (y : Mat (k + k + 1) R) (i l : Fin (k + 1)) :
    f (lowerRightBlock₃ k v y i l) = lowerRightBlock₃ k v (y.map f) i l := by simp only [lowerRightBlock₃, Matrix.of_apply, hat_map]
theorem sgn_map (v : WildPrime D.K) : f (sgn v : R) = sgn v := by unfold sgn; split_ifs <;> simp

end Map

section Core
variable (S : D.K.Lev)

theorem mem_wCore_of {r : Ser O (WCo D k)}
    (h : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O (WCo D k) →ₐ[O] B) [IsLocalHom f],
      WPt k S (Sol.of fun s => f (Ser.X O (.inl s))) (f (Ser.X O (.inr .beta))) (f (Ser.X O (.inr .tau)))
        (fun v g => .of fun i l => f (Ser.X O (.inr (.b v g i l)))) → f r = 0) : r ∈ wCore O k S := by
  unfold wCore Ser.cut
  simp only [Submodule.mem_iInf, RingHom.mem_ker]
  intro B _ _ _ f _ hf
  exact h B f hf

theorem tautologicalSolution_map {B : Type} [CommRing B] {Fn : Type} [FunLike Fn (Ser O (WCo D k)) B]
    [RingHomClass Fn (Ser O (WCo D k)) B] (f : Fn) :
    (tautologicalSolution₂ O k).map f = Sol.of fun s => f (Ser.X O (.inl s)) := by
  rw [tautologicalSolution₂, Sol.of_map]; rfl

theorem eX_mem (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1)) :
    upperRightBlock₆ k v.1 ((tautologicalSolution₂ O k).c v.1 g).y i l - βW O k * Ser.X O (.inr (.b v g i l)) ∈ wCore O k S := by
  refine mem_wCore_of S fun B _ _ _ f _ hW => ?_
  have h := congrFun (congrFun (hW.X v g) i) l
  rw [← tautologicalSolution_map] at h
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h
  rw [map_sub, map_mul, map_upperRightBlock_apply]
  exact sub_eq_zero.2 h

theorem eV_mem (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1)) :
    lowerRightBlock₃ k v.1 ((tautologicalSolution₂ O k).c v.1 g).y i l - upperLeftBlock₃ k v.1 ((tautologicalSolution₂ O k).c v.1 g).y i l -
      sgn v.1 * τW O k * Ser.X O (.inr (.b v g i l)) ∈ wCore O k S := by
  refine mem_wCore_of S fun B _ _ _ f _ hW => ?_
  have h := congrFun (congrFun (hW.V v g) i) l
  rw [← tautologicalSolution_map] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h
  rw [map_sub, map_sub, map_mul, map_mul, map_upperLeftBlock_apply, blkV'_map, sgn_map]
  unfold τW
  have h' : lowerRightBlock₃ k v.1 (((tautologicalSolution₂ O k).c v.1 g).y.map f) i l = upperLeftBlock₃ k v.1 (((tautologicalSolution₂ O k).c v.1 g).y.map f) i l +
      sgn v.1 * f (Ser.X O (.inr .tau)) * f (Ser.X O (.inr (.b v g i l))) := h
  rw [h']; ring

theorem solutionInclusion_mem_wCore {r : 𝒰 O D.K (k + k + 1)} (hr : r ∈ sols O _ S) : solutionInclusion O k r ∈ wCore O k S := by
  refine mem_wCore_of S fun B _ _ _ f _ hW => ?_
  have := Rep.local_comp f (solutionInclusion O k)
  have : sols O _ S ≤ RingHom.ker (f.comp (solutionInclusion O k)) := by
    refine (sols_le_ker _).2 ?_
    convert hW.sol using 1
    rw [uS, Sol.of_map]
    congr 1
    funext s
    simp [solutionInclusion_X_eq]
  exact this hr

end Core

section Pt
variable {S : D.K.Lev} {b₀ : ℕ} {B : Type} [CommRing B] [Algebra O B] [IsCNL B]
  (ψ : Ser O (Option (WCo D k)) →ₐ[O] B) [IsLocalHom ψ]
  (hψ : (wAll O k S b₀).map (incl O (WCo D k)) ≤ RingHom.ker ψ)

theorem blowupTautSolution_map_eq : (blowupTautSolution O k).map ψ = (tautologicalSolution₂ O k).map (ψ.comp (incl O (WCo D k))) := by
  rw [blowupTautSolution, tautologicalSolution₂, Sol.of_map, Sol.of_map]
  congr 1
  funext s
  simp [incl_X]

include hψ

theorem pt_wCore {r : Ser O (WCo D k)} (hr : r ∈ wCore O k S) : ψ (incl O _ r) = 0 :=
  hψ (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left hr))

theorem pt_isSol : IsSol S ((blowupTautSolution O k).map ψ) := by
  have := Rep.local_comp ψ ((incl O (WCo D k)).comp (solutionInclusion O k))
  have key : sols O _ S ≤ RingHom.ker (ψ.comp ((incl O (WCo D k)).comp (solutionInclusion O k))) := fun r hr => by
    rw [RingHom.mem_ker]
    exact pt_wCore ψ hψ (solutionInclusion_mem_wCore S hr)
  have := (sols_le_ker _).1 key
  convert this using 1
  rw [uS, Sol.of_map, blowupTautSolution, Sol.of_map]
  congr 1
  funext s
  simp [solutionInclusion_X_eq, incl_X]

theorem pt_blk (r : B) (hr : (blk D b₀).Eqn O ((blowupTautSolution O k).map ψ).toLoc r) : r = 0 := by
  have le : ((blk D b₀).ideal O (tautologicalSolution₂ O k).toLoc).map (ψ.comp (incl O (WCo D k))) ≤ ⊥ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hψ (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right hx))
  rw [Cond.map_ideal] at le
  have : r ∈ (blk D b₀).ideal O ((tautologicalSolution₂ O k).toLoc.map (ψ.comp (incl O (WCo D k)))) := by
    refine Ideal.subset_span ?_
    rw [blowupTautSolution_map_eq] at hr
    exact hr
  simpa using le this

theorem pt_X (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1)) :
    upperRightBlock₆ k v.1 (((blowupTautSolution O k).map ψ).c v.1 g).y i l =
      ψ (Ser.X O (some (.inr .beta))) * ψ (Ser.X O (some (.inr (.b v g i l)))) := by
  have h := pt_wCore ψ hψ (eX_mem S v g i l)
  unfold βW at h
  simp only [map_sub, map_mul, incl_X] at h
  have e2 : upperRightBlock₆ k v.1 (((blowupTautSolution O k).map ψ).c v.1 g).y i l =
      ψ (incl O _ (upperRightBlock₆ k v.1 ((tautologicalSolution₂ O k).c v.1 g).y i l)) := by
    rw [blowupTautSolution_map_eq]
    exact (map_upperRightBlock_apply (ψ.comp (incl O (WCo D k))) v.1 _ i l).symm
  rw [e2]
  exact sub_eq_zero.1 h

theorem pt_V (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1)) :
    lowerRightBlock₃ k v.1 (((blowupTautSolution O k).map ψ).c v.1 g).y i l = upperLeftBlock₃ k v.1 (((blowupTautSolution O k).map ψ).c v.1 g).y i l +
      sgn v.1 * ψ (Ser.X O (some (.inr .tau))) * ψ (Ser.X O (some (.inr (.b v g i l)))) := by
  have h := pt_wCore ψ hψ (eV_mem S v g i l)
  unfold τW at h
  simp only [map_sub, map_mul, incl_X] at h
  have s := sgn_map (ψ.comp (incl O (WCo D k))) (R := Ser O (WCo D k)) v.1
  simp only [AlgHom.comp_apply] at s
  rw [s] at h
  have e : upperLeftBlock₃ k v.1 (((blowupTautSolution O k).map ψ).c v.1 g).y i l =
      ψ (incl O _ (upperLeftBlock₃ k v.1 ((tautologicalSolution₂ O k).c v.1 g).y i l)) := by
    rw [blowupTautSolution_map_eq]
    exact (map_upperLeftBlock_apply (ψ.comp (incl O (WCo D k))) v.1 _ i l).symm
  have e' : lowerRightBlock₃ k v.1 (((blowupTautSolution O k).map ψ).c v.1 g).y i l =
      ψ (incl O _ (lowerRightBlock₃ k v.1 ((tautologicalSolution₂ O k).c v.1 g).y i l)) := by
    rw [blowupTautSolution_map_eq]
    exact (blkV'_map (ψ.comp (incl O (WCo D k))) v.1 _ i l).symm
  rw [e, e']
  linear_combination h

end Pt
end ArtinAllFieldsProofs.TwoFlagLocus.B
