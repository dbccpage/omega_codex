import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.LatticeMatrixRankOne
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice

section LinearAlgebra₂
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] {n : ℕ}

theorem comb_mulVec {v : Fin n → E} {A : Matrix (Fin n) (Fin n) F} {Tm : E →ₗ[F] E}
    (hT : ∀ i, Tm (v i) = ∑ k, A k i • v k) (x : Fin n → F) :
    Fintype.linearCombination F v ((A - 1).mulVec x) =
      Tm (Fintype.linearCombination F v x) - Fintype.linearCombination F v x := by
  have h1 : Fintype.linearCombination F v (A.mulVec x) = Tm (Fintype.linearCombination F v x) := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, hT, Matrix.mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, h1]

theorem comb_inj {v : Fin n → E} (li : LinearIndependent F v) :
    Function.Injective (Fintype.linearCombination F v) := by
  refine (injective_iff_map_eq_zero _).2 fun x h => funext fun i => ?_
  exact Fintype.linearIndependent_iff.1 li x (by simpa [Fintype.linearCombination_apply] using h) i

theorem rank_le_one {v : Fin n → E} {A : Matrix (Fin n) (Fin n) F} {Tm : E →ₗ[F] E} {S Wf : Submodule F E}
    (li : LinearIndependent F v) (hs : Submodule.span F (Set.range v) = S)
    (hT : ∀ i, Tm (v i) = ∑ k, A k i • v k) (hW : ∀ w ∈ Wf, Tm w = w)
    (hr : Module.finrank F S ≤ Module.finrank F ↥(Wf ⊓ S) + 1) : (A - 1).rank ≤ 1 := by
  set ps := Fintype.linearCombination F v with hps
  have hinj : Function.Injective ps := comb_inj li
  have hrange : LinearMap.range ps = S := by
    rw [hps, Fintype.range_linearCombination, hs]
  have hn : Module.finrank F S = n := by
    rw [← hs, finrank_span_eq_card li, Fintype.card_fin]
  set P := Wf.comap ps with hP
  have hPk : P ≤ LinearMap.ker (A - 1).mulVecLin := by
    intro x hx
    have hx' : ps x ∈ Wf := hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    apply hinj
    rw [map_zero, hps, comb_mulVec hT, ← hps, hW _ hx', sub_self]
  have hmap : P.map ps = Wf ⊓ S := by
    rw [hP, Submodule.map_comap_eq, hrange, inf_comm]
  have h1 : Module.finrank F ↥(Wf ⊓ S) ≤ Module.finrank F P := by
    rw [← hmap]
    exact Submodule.finrank_map_le ps P
  have h2 : Module.finrank F P ≤ Module.finrank F (LinearMap.ker (A - 1).mulVecLin) :=
    Submodule.finrank_mono hPk
  have h3 := LinearMap.finrank_range_add_finrank_ker (A - 1).mulVecLin
  rw [Module.finrank_fin_fun] at h3
  have h4 : (A - 1).rank = Module.finrank F (LinearMap.range (A - 1).mulVecLin) := rfl
  omega

theorem sq_zero {v : Fin n → E} {A : Matrix (Fin n) (Fin n) F} {Tm : E →ₗ[F] E} {S Wf : Submodule F E}
    (li : LinearIndependent F v) (hs : Submodule.span F (Set.range v) = S)
    (hT : ∀ i, Tm (v i) = ∑ k, A k i • v k) (hW : ∀ w ∈ Wf, Tm w = w)
    (hU : ∀ x ∈ S, Tm x - x ∈ Wf) : (A - 1) ^ 2 = 0 := by
  have hinj := comb_inj li
  have hmem : ∀ x, Fintype.linearCombination F v x ∈ S := fun x => by
    rw [← hs, ← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self _ x
  rw [sq]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
  rw [← Matrix.mulVec_mulVec]
  apply hinj
  have h1 : Fintype.linearCombination F v ((A - 1).mulVec x) ∈ Wf := by
    rw [comb_mulVec hT]
    exact hU _ (hmem x)
  rw [map_zero, comb_mulVec hT, hW _ h1, sub_self]
end LinearAlgebra₂

variable {M : ℕ} (hM : 1 ≤ M) {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {n u : ℕ}

theorem g0_one (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {t0 : Qb} {p : MoretBaillyTheory.PlaceOverPoint₂ t0} {g : DworkFamily.GK}
    (hd : MoretBaillyTheory.DecOn p g Set.univ id) (ht : g DworkFamily.tt = DworkFamily.tt) : MonodromyElementData (M := M) n u g 1 1 1 := by
  refine ⟨fun x => hd.2 x (Set.mem_univ x), ⟨0, by have := hp.n3; omega, by simp⟩, fun z _ => ?_, one_pow _, ?_⟩
  · have : Fact (1 < M + 1) := ⟨by have := hp.three; omega⟩
    simp [ZMod.val_one]
  · simp [DworkFamily.kc, ht]

theorem act_basis (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) {g : DworkFamily.GK} {σ : G}
    {a : ZMod (M + 1)} {z : Qb} (hg : MonodromyElementData (M := M) n u g σ a z) :
    ∃ v : Fin n → V l (xK hM) (M - 1), LinearIndependent (Ql l) v ∧
      Submodule.span (Ql l) (Set.range v) = SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) ∧
      ∀ i, pb l (aG hM g) (M - 1) (v i) = ∑ k, (DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val k i • v k := by
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  have h2 := (symmetrisedLatticeFree_holds₂ l j (symmetrySystem_genericFibre₂ hM l hp hl (M - 1))).2 b
  refine ⟨fun i => (b i : V l (xK hM) (M - 1)), h2.1, h2.2, fun i => ?_⟩
  have h4 := (latticeMatrixMultiplicativity_holds₂ l b b).2.2.1 _ (lin3G hM l j hp hl hg (M - 1)).1 i
  have e : ∀ k, (DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val k i =
      (((mxB l b (pb l (aG hM g) (M - 1))).val k i : Ol l) : Ql l) := fun k => by
    unfold integralMonodromy₂
    rw [mat_eq hM hp hl h0 hb]
    rfl
  refine h4.trans (Finset.sum_congr rfl fun k _ => ?_)
  exact congrArg (fun c : Ql l => c • (b k : V l (xK hM) (M - 1))) (e k).symm
end DworkFamily.DworkPicardLefschetz.LatticeMatrixRankOne

namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice

theorem picardLefschetzEllAdicOfCore_holds : PicardLefschetzEllAdicOfCore := by
  intro hc l _ j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨W, hW, hr⟩ := hc l j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨v, li, hs, hT⟩ := LatticeMatrixRankOne.act_basis hM hp hl h0 (LatticeMatrixRankOne.g0_one hp hd hg)
  exact LatticeMatrixRankOne.rank_le_one li hs hT hW hr

theorem picardLefschetzOfVanishingSubspace_holds : PicardLefschetzOfVanishingSubspace := by
  intro hc l _ j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨W, hW, hr, hU⟩ := hc l j M hM n u hp hl h0 t0 p g ht hd hg
  obtain ⟨v, li, hs, hT⟩ := LatticeMatrixRankOne.act_basis hM hp hl h0 (LatticeMatrixRankOne.g0_one hp hd hg)
  exact ⟨LatticeMatrixRankOne.rank_le_one li hs hT hW hr, LatticeMatrixRankOne.sq_zero li hs hT hW hU⟩
end DworkFamily.DworkPicardLefschetz
