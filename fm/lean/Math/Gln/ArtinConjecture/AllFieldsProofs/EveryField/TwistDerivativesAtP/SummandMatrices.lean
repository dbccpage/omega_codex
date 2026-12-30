import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.SimpleResidualRoot
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ChainSolutionTriangular
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockUpperReindexed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem c3_sub_mat {B : Type} [CommRing B] (P : RankInduction₂.Sol D.K n B) {k : ℕ} (hk : k ≤ n) (g : D.K.G) :
    (P.sub 0 k).mat g = (P.mat g).submatrix (sh 0) (sh 0) := by
  show toMat (blockParameter₂ 0 k P.t) ((P.x g).y.submatrix (sh 0) (sh 0)) = _
  exact Summands₂.toMat_sub (by omega) _

theorem c3_sh_val {k : ℕ} (hk : k ≤ n) (a : Fin (k + 1)) : (sh 0 a : Fin (n + 1)).1 = a.1 := by
  rw [Summands₂.sh_val (by omega), zero_add]

theorem universal_map_summand_eq_sub {c k : ℕ} (h : c + k ≤ n) : (uP O D Empty k).map (subSolutionHom O D n c k) = (uP O D Empty n).sub c k := by
  rw [subSolutionHom, Pl.map_hom]
  have m := Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n)
  generalize uP O D Empty n = P at m
  rintro (a | a | ⟨g, i, j⟩)
  · exact Summands₂.sub_mem (P := P.toSol) (fun a => m (.inl a)) h a
  · exact a.elim
  · rw [Pl.co, ← Summands₂.submatrix_block_one h]; exact m (.inr (.inr (g, sh c i, sh c j)))

variable {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem c3_comp_sub_mat (x : Tay E (PlainUniversalRingEmpty O D n) R) {k : ℕ} (hk : k ≤ n) (g : D.K.G) :
    (x.comp (subSolutionHom O D n 0 k)).sol.mat g = (x.sol.mat g).submatrix (sh 0) (sh 0) := by
  have e1 : (x.comp (subSolutionHom O D n 0 k)).sol = ((uP O D Empty n).sub 0 k).map x.f := by
    rw [← universal_map_summand_eq_sub (by omega)]
    exact Pl.co_inj.2 fun a => by simp only [Tay.sol, Tay.comp_f, Pl.co_map]; rfl
  rw [e1]
  calc ((((uP O D Empty n).sub 0 k).map x.f).toSol.mat g) = ((((uP O D Empty n).sub 0 k).toSol.mat g).map x.f.toRingHom) :=
        toSol_mat_map _ _ _
    _ = ((((uP O D Empty n).toSol.mat g).submatrix (sh 0) (sh 0)).map x.f.toRingHom) := by
        rw [show ((uP O D Empty n).sub 0 k).toSol = (uP O D Empty n).toSol.sub 0 k from rfl, c3_sub_mat _ hk]
    _ = (((uP O D Empty n).toSol.mat g).map x.f.toRingHom).submatrix (sh 0) (sh 0) := (Matrix.submatrix_map _ _ _ _).symm
    _ = (x.sol.mat g).submatrix (sh 0) (sh 0) := by rw [← toSol_mat_map]; rfl
end ArtinAllFieldsProofs.KuranishiAtP
