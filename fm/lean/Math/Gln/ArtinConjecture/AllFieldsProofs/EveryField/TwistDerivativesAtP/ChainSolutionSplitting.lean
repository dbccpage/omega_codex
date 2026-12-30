import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ChainSolutionTriangular
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockLowerReindexed
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.SummandMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {D : Setting p} {n : ℕ}
  {B : Type} [CommRing B] [IsCNL B] [PComplete p B]

theorem isPl_sub_of_t_eq_zero {T : D.K.Lev} {P : Pl D Empty n B} (s : IsPlainSolution 0 D.F B T P) (m : ∀ a, P.co a ∈ maximalIdeal B)
    (j : Fin n) (hj : P.t j = 0) : IsPlainSolution 0 D.F B T (P.sub 0 j) :=
  s.sub (isAssociativeExponents_zero.units m) (by omega) fun i hi => by
    have : i = j := Fin.ext (by
      rcases hi with h | h
      · omega
      · simpa using h)
    rw [this, hj]

theorem c3_kRep_sub_apply (k : Kind O D) {T : D.K.Lev} {P : Pl D Empty n B} (s : IsPlainSolution 0 D.F B T P)
    {j : ℕ} (hj : j ≤ n) (s' : IsPlainSolution 0 D.F B T (P.sub 0 j)) (g : D.K.G) (a b : Fin (j + 1)) :
    c3_kRep k (c3_rep s') g a b = c3_kRep k (c3_rep s) g (sh 0 a) (sh 0 b) := by
  rw [c3_kRep_apply, c3_kRep_apply]
  unfold Kind.rep
  split_ifs
  · show (P.sub 0 j).toSol.mat g⁻¹ b a = P.toSol.mat g⁻¹ (sh 0 b) (sh 0 a)
    rw [show (P.sub 0 j).toSol = P.toSol.sub 0 j from rfl, c3_sub_mat _ hj]
    rfl
  · show (P.sub 0 j).toSol.mat g a b = P.toSol.mat g (sh 0 a) (sh 0 b)
    rw [show (P.sub 0 j).toSol = P.toSol.sub 0 j from rfl, c3_sub_mat _ hj]
    rfl

theorem c3_Xi_kRep_split (k : Kind O D) {T S' : D.K.Lev} (l : T ≤ S') (tame : (MC.tames T).Nonempty)
    {P : Pl D Empty n B} (s : IsPlainSolution 0 D.F B T P) (m : ∀ a, P.co a ∈ maximalIdeal B) (hp : ((p : ℕ) : B) ∈ nonunits B)
    (j : Fin n) (hj : P.t j = 0) (jj : L.Blk.Unr p →+* B) :
    ∃ Z, Associated (MC.Xi D.B k.t jj (c3_kRep k (c3_rep s)) S')
      (MC.Xi D.B k.t jj (c3_kRep k (c3_rep (isPl_sub_of_t_eq_zero s m j hj))) S' * Z) := by
  have hk : j.1 ≤ n := j.2.le
  have he : ∀ a : Fin (j.1 + 1), ((sh 0 a : Fin (n + 1))).1 = a.1 := c3_sh_val hk
  have hs := (c3_small_kRep k (c3_small_rep s m hp tame)).mono l
  have hs₁ := (c3_small_kRep k (c3_small_rep (isPl_sub_of_t_eq_zero s m j hj) (Pl.sub_mem m (by omega)) hp tame)).mono l
  have e₁ := c3_kRep_sub_apply k s hk (isPl_sub_of_t_eq_zero s m j hj)
  by_cases hd : k.dual
  · have tri : c3TriL (c := j.1) (c3_kRep k (c3_rep s)) := by
      unfold c3_kRep; rw [if_pos hd]; exact dual_blockLowerTriangular (c3_rep_tri s j hj)
    exact ⟨_, c3_Xi_blockL2 D.B k.t jj he tri e₁ hs hs₁⟩
  · have tri : IsBlockUpperTriangularRep (c := j.1) (c3_kRep k (c3_rep s)) := by
      unfold c3_kRep; rw [if_neg hd]; exact c3_rep_tri s j hj
    exact ⟨_, c3_Xi_block2 D.B k.t jj he tri e₁ hs hs₁⟩
end ArtinAllFieldsProofs.KuranishiAtP
