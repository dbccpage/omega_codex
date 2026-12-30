import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ChainSolutionRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem c3_pair {S : D.K.Lev} {Es : Scal O} {R : ArtinLocalAlgebra Es.κ} (k : Kind O D) {T : D.K.Lev} (lT : S ≤ T)
    (tame : (MC.tames T).Nonempty) (x : Tay Es (PlainUniversalRingEmpty O D n) R) [IsLocalHom x.pt] (l : plainSolutionIdeal O 0 D.F S ≤ x.ker) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra O B) (_ : PComplete p B) (y : Tay Es B R) (_ : IsLocalHom y.pt)
      (ρ : MatRep D.K.G (Fin (n + 1)) B), MC.Small T ρ ∧ (∀ g, (ρ g).map y.f = k.rep x.sol.mat g) ∧
        ∀ {R' : ArtinLocalAlgebra Es.κ} (f : R →ₐ[Es.κ] R') (g : D.K.G), (ρ g).map (y.map f).f = k.rep (x.map f).sol.mat g := by
  have h : Std D (0 : Exp Empty n) D.F := ⟨isAssociativeExponents_zero, Or.inr rfl⟩
  set I := plainSolutionIdeal O (0 : Exp Empty n) D.F S with hI
  have ne : I ≠ ⊤ := fun e => by
    have h1 : (1 : PlainUniversalRingEmpty O D n) ∈ x.ker := l (by rw [e]; exact Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  haveI : Fact (I ≠ ⊤) := ⟨ne⟩
  haveI : IsCNL (PlainUniversalRingEmpty O D n ⧸ I) := h.isCNL_quotient_plainSolutionIdeal₂
  haveI : IsLocalHom (Ideal.Quotient.mkₐ O I) := RankInduction₂.Rep.localMkₐ
  have hf0 : ∀ a ∈ I, x.f a = 0 := fun a ha => l ha
  have hpt : ∀ a ∈ I, x.pt a = 0 := fun a ha => by
    have h2 := x.res a
    rw [hf0 a ha, map_zero] at h2
    exact (FaithfulSMul.algebraMap_injective Es.Λ Es.κ) (by rw [← h2, map_zero])
  let fq : PlainUniversalRingEmpty O D n ⧸ I →ₐ[O] R := Ideal.Quotient.liftₐ I x.f hf0
  let pq : PlainUniversalRingEmpty O D n ⧸ I →ₐ[O] Es.Λ := Ideal.Quotient.liftₐ I x.pt hpt
  have hfq : ∀ a, fq (Ideal.Quotient.mk I a) = x.f a := fun a => rfl
  have hpq : ∀ a, pq (Ideal.Quotient.mk I a) = x.pt a := fun a => rfl
  let y : Tay Es (PlainUniversalRingEmpty O D n ⧸ I) R := ⟨fq, pq, fun b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [hfq, hpq, x.res],
    let ⟨M, hM, hm⟩ := x.fin
    ⟨M, hM, fun b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [hfq]
      exact hm a⟩⟩
  have hy : IsLocalHom y.pt := ⟨fun b hb => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (isUnit_of_map_unit x.pt a hb).map (Ideal.Quotient.mk I)⟩
  have hp : ((p : ℕ) : PlainUniversalRingEmpty O D n ⧸ I) ∈ nonunits _ := fun hu => by
    have h3 := hu.map y.pt
    rw [map_natCast] at h3
    exact (IsLocalRing.mem_maximalIdeal _).1 (PComplete.mem_maximalIdeal p Es.Λ) h3
  haveI : PComplete p (PlainUniversalRingEmpty O D n ⧸ I) := .of_mem (maximalIdeal _) hp
  have s : IsPlainSolution 0 D.F (PlainUniversalRingEmpty O D n ⧸ I) S ((uP O D Empty n).map (Ideal.Quotient.mkₐ O I)) :=
    (h.plainSolutionIdeal_le (Ideal.Quotient.mkₐ O I)).1 fun a ha => by
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact ha
  have s' := s.mono lT
  have key0 : ((uP O D Empty n).map (Ideal.Quotient.mkₐ O I)).map y.f = x.sol :=
    Pl.co_inj.2 fun a => by simp only [Tay.sol, Pl.co_map]; rfl
  have key : ∀ {R' : ArtinLocalAlgebra Es.κ} (f : R →ₐ[Es.κ] R'), ((uP O D Empty n).map (Ideal.Quotient.mkₐ O I)).map (y.map f).f = (x.map f).sol :=
    fun f => Pl.co_inj.2 fun a => by simp only [Tay.sol, Pl.co_map]; rfl
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, y, hy, c3_kRep k (c3_rep s'),
    c3_small_kRep k (c3_small_rep s' (Pl.uP_mem _) hp tame), fun g => ?_, fun f g => ?_⟩
  · rw [c3_kRep_apply]
    have h1 : ∀ g, (c3_rep s' g).map y.f.toRingHom = x.sol.mat g := fun g => by
      rw [← key0, c3_rep_apply, Pl.map_toSol]
      exact (c3_sol_mat_map y.f.toRingHom _ g).symm
    calc (k.rep (fun g => c3_rep s' g) g).map y.f = k.rep (fun g => (c3_rep s' g).map y.f.toRingHom) g :=
          c3_rep_map k y.f.toRingHom _ g
      _ = k.rep x.sol.mat g := by simp only [h1]
  · rw [c3_kRep_apply]
    have h1 : ∀ g, (c3_rep s' g).map (y.map f).f.toRingHom = (x.map f).sol.mat g := fun g => by
      rw [← key f, c3_rep_apply, Pl.map_toSol]
      exact (c3_sol_mat_map (y.map f).f.toRingHom _ g).symm
    calc (k.rep (fun g => c3_rep s' g) g).map (y.map f).f = k.rep (fun g => (c3_rep s' g).map (y.map f).f.toRingHom) g :=
          c3_rep_map k (y.map f).f.toRingHom _ g
      _ = k.rep (x.map f).sol.mat g := by simp only [h1]

theorem exists_pair_over_quotient_ideal {S : D.K.Lev} {Es : Scal O} {R : ArtinLocalAlgebra Es.κ} {T : D.K.Lev} (lT : S ≤ T)
    (x : Tay Es (PlainUniversalRingEmpty O D n) R) [IsLocalHom x.pt] (I : Ideal (PlainUniversalRingEmpty O D n)) (hI : plainSolutionIdeal O 0 D.F S ≤ I) (l : I ≤ x.ker) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra O B) (_ : PComplete p B) (y : Tay Es B R) (_ : IsLocalHom y.pt)
      (P : Pl D Empty n B) (s : IsPlainSolution 0 D.F B T P), (∀ a, P.co a ∈ maximalIdeal B) ∧ ((p : ℕ) : B) ∈ nonunits B ∧
        P.map y.f = x.sol ∧ (∀ {R' : ArtinLocalAlgebra Es.κ} (f : R →ₐ[Es.κ] R'), P.map (y.map f).f = (x.map f).sol) ∧
        ∀ i, (uP O D Empty n).t i ∈ I → P.t i = 0 := by
  have h : Std D (0 : Exp Empty n) D.F := ⟨isAssociativeExponents_zero, Or.inr rfl⟩
  have ne : I ≠ ⊤ := fun e => by
    have h1 : (1 : PlainUniversalRingEmpty O D n) ∈ x.ker := l (by rw [e]; exact Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  haveI : Fact (I ≠ ⊤) := ⟨ne⟩
  haveI : Nontrivial (PlainUniversalRingEmpty O D n ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ne
  haveI : IsCNL (PlainUniversalRingEmpty O D n ⧸ plainSolutionIdeal O (0 : Exp Empty n) D.F S) := h.isCNL_quotient_plainSolutionIdeal₂
  haveI : IsCNL (PlainUniversalRingEmpty O D n ⧸ I) := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective hI)
  haveI : IsLocalHom (Ideal.Quotient.mkₐ O I) := RankInduction₂.Rep.localMkₐ
  have hf0 : ∀ a ∈ I, x.f a = 0 := fun a ha => l ha
  have hpt : ∀ a ∈ I, x.pt a = 0 := fun a ha => by
    have h2 := x.res a
    rw [hf0 a ha, map_zero] at h2
    exact (FaithfulSMul.algebraMap_injective Es.Λ Es.κ) (by rw [← h2, map_zero])
  let fq : PlainUniversalRingEmpty O D n ⧸ I →ₐ[O] R := Ideal.Quotient.liftₐ I x.f hf0
  let pq : PlainUniversalRingEmpty O D n ⧸ I →ₐ[O] Es.Λ := Ideal.Quotient.liftₐ I x.pt hpt
  have hfq : ∀ a, fq (Ideal.Quotient.mk I a) = x.f a := fun a => rfl
  have hpq : ∀ a, pq (Ideal.Quotient.mk I a) = x.pt a := fun a => rfl
  let y : Tay Es (PlainUniversalRingEmpty O D n ⧸ I) R := ⟨fq, pq, fun b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [hfq, hpq, x.res],
    let ⟨M, hM, hm⟩ := x.fin
    ⟨M, hM, fun b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [hfq]
      exact hm a⟩⟩
  have hy : IsLocalHom y.pt := ⟨fun b hb => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (isUnit_of_map_unit x.pt a hb).map (Ideal.Quotient.mk I)⟩
  have hp : ((p : ℕ) : PlainUniversalRingEmpty O D n ⧸ I) ∈ nonunits _ := fun hu => by
    have h3 := hu.map y.pt
    rw [map_natCast] at h3
    exact (IsLocalRing.mem_maximalIdeal _).1 (PComplete.mem_maximalIdeal p Es.Λ) h3
  haveI : PComplete p (PlainUniversalRingEmpty O D n ⧸ I) := .of_mem (maximalIdeal _) hp
  have s : IsPlainSolution 0 D.F (PlainUniversalRingEmpty O D n ⧸ I) S ((uP O D Empty n).map (Ideal.Quotient.mkₐ O I)) :=
    (h.plainSolutionIdeal_le (Ideal.Quotient.mkₐ O I)).1 fun a ha => by
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hI ha
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, y, hy, _, s.mono lT, Pl.uP_mem _, hp,
    Pl.co_inj.2 fun a => by simp only [Tay.sol, Pl.co_map]; rfl,
    fun f => Pl.co_inj.2 fun a => by simp only [Tay.sol, Pl.co_map]; rfl, fun i hi => ?_⟩
  show Ideal.Quotient.mkₐ O I ((uP O D Empty n).t i) = 0
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact hi
end ArtinAllFieldsProofs.KuranishiAtP
