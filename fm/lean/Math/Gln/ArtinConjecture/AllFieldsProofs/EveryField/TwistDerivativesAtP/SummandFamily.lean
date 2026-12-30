import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ChainSolutionSplitting
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.UniversalQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem c3_sub_family {S T : D.K.Lev} (k : Kind O D) (lT : S ≤ T) (tame : (MC.tames T).Nonempty)
    (x : Tay E (PlainUniversalRingEmpty O D n) R) [IsLocalHom x.pt] (l : plainSolutionIdeal O 0 D.F S ≤ x.ker) (j : Fin n) (t : x.sol.t j = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra O B) (_ : PComplete p B) (y : Tay E B R) (_ : IsLocalHom y.pt)
      (ρ : MatRep D.K.G (Fin (n + 1)) B) (ρ₁ : MatRep D.K.G (Fin (j.1 + 1)) B), MC.Small T ρ ∧ MC.Small T ρ₁ ∧
      (∀ g, (ρ g).map y.f = k.rep x.sol.mat g) ∧ (∀ g, (ρ₁ g).map y.f = k.rep (x.comp (subSolutionHom O D n 0 j)).sol.mat g) ∧
      (∀ {R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (g : D.K.G), (ρ g).map (y.map f).f = k.rep (x.map f).sol.mat g) ∧
      (∀ {R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (g : D.K.G),
        (ρ₁ g).map (y.map f).f = k.rep ((x.map f).comp (subSolutionHom O D n 0 j)).sol.mat g) ∧
      ∀ S' : D.K.Lev, T ≤ S' → ∀ jj : L.Blk.Unr p →+* B, ∃ Z, Associated (MC.Xi D.B k.t jj ρ S') (MC.Xi D.B k.t jj ρ₁ S' * Z) := by
  set I := plainSolutionIdeal O (0 : Exp Empty n) D.F S ⊔ Ideal.span {(uP O D Empty n).t j} with hI
  have lI : I ≤ x.ker := sup_le l ((Ideal.span_le).2 (Set.singleton_subset_iff.2 t))
  obtain ⟨B, i1, i2, i3, i4, y, hy, P, s, m, hp, e0, ef, ht⟩ := exists_pair_over_quotient_ideal lT x I le_sup_left lI
  have hj : P.t j = 0 := ht j (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hk : j.1 ≤ n := j.2.le
  have s₁ := isPl_sub_of_t_eq_zero s m j hj
  refine ⟨B, i1, i2, i3, i4, y, hy, c3_kRep k (c3_rep s), c3_kRep k (c3_rep s₁),
    c3_small_kRep k (c3_small_rep s m hp tame), c3_small_kRep k (c3_small_rep s₁ (Pl.sub_mem m (by omega)) hp tame),
    fun g => ?_, fun g => ?_, fun f g => ?_, fun f g => ?_, fun S' lS jj => c3_Xi_kRep_split k lS tame s m hp j hj jj⟩
  · rw [c3_kRep_apply]
    have h1 : ∀ g, (c3_rep s g).map y.f.toRingHom = x.sol.mat g := fun g => by
      rw [← e0, c3_rep_apply]
      exact (toSol_mat_map _ _ _).symm
    calc (k.rep (fun g => c3_rep s g) g).map y.f = k.rep (fun g => (c3_rep s g).map y.f.toRingHom) g :=
          c3_rep_map k _ _ g
      _ = k.rep x.sol.mat g := by simp only [h1]
  · rw [c3_kRep_apply]
    have h1 : ∀ g, (c3_rep s₁ g).map y.f.toRingHom = (x.comp (subSolutionHom O D n 0 j)).sol.mat g := fun g => by
      rw [c3_comp_sub_mat x hk, ← e0, c3_rep_apply, show (P.sub 0 j).toSol = P.toSol.sub 0 j from rfl,
        c3_sub_mat _ hk, ← Matrix.submatrix_map]
      exact congrArg (fun M => M.submatrix (sh 0) (sh 0)) (toSol_mat_map y.f.toRingHom P g).symm
    calc (k.rep (fun g => c3_rep s₁ g) g).map y.f = k.rep (fun g => (c3_rep s₁ g).map y.f.toRingHom) g :=
          c3_rep_map k _ _ g
      _ = k.rep (x.comp (subSolutionHom O D n 0 j)).sol.mat g := by simp only [h1]
  · rw [c3_kRep_apply]
    have h1 : ∀ g, (c3_rep s g).map (y.map f).f.toRingHom = (x.map f).sol.mat g := fun g => by
      rw [← ef f, c3_rep_apply]
      exact (toSol_mat_map _ _ _).symm
    calc (k.rep (fun g => c3_rep s g) g).map (y.map f).f = k.rep (fun g => (c3_rep s g).map (y.map f).f.toRingHom) g :=
          c3_rep_map k _ _ g
      _ = k.rep (x.map f).sol.mat g := by simp only [h1]
  · rw [c3_kRep_apply]
    have h1 : ∀ g, (c3_rep s₁ g).map (y.map f).f.toRingHom = ((x.map f).comp (subSolutionHom O D n 0 j)).sol.mat g := fun g => by
      rw [c3_comp_sub_mat (x.map f) hk, ← ef f, c3_rep_apply, show (P.sub 0 j).toSol = P.toSol.sub 0 j from rfl,
        c3_sub_mat _ hk, ← Matrix.submatrix_map]
      exact congrArg (fun M => M.submatrix (sh 0) (sh 0)) (toSol_mat_map (y.map f).f.toRingHom P g).symm
    calc (k.rep (fun g => c3_rep s₁ g) g).map (y.map f).f = k.rep (fun g => (c3_rep s₁ g).map (y.map f).f.toRingHom) g :=
          c3_rep_map k _ _ g
      _ = k.rep ((x.map f).comp (subSolutionHom O D n 0 j)).sol.mat g := by simp only [h1]
end ArtinAllFieldsProofs.KuranishiAtP
