import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Riesz.Main
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.RieszTower.InductionTower
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.RieszFreeness.FreeBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.RieszFiniteness.CompactPieces
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.RieszInclusion.NullHomotopy
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] (V : An.Places p D.K)

variable {V} in
abbrev pieces {𝒱 : Weight N} (Q : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱) (k : V.ι → ℤ) (j : ∀ (i : StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1) : LocalModuleFamily N R V :=
  fun i u => .of (Q u).ρ (k u) (j i u) 0

inductive IsRieszModule : LocalModuleFamily N R V → Prop
  | alg (𝒱 k) (j : ∀ i : StageIndex₂, _) : IsRieszModule fun i => V.alg 𝒱 k (j i)
  | crit (𝒱 k) (j : ∀ i : StageIndex₂, _) (w : StageRingProduct R) : 2 ≤ N → IsRieszModule fun i => V.crit 𝒱 k (j i) (w i)
  | piece {𝒱} (Q : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱) (k j) : 2 ≤ N → (∀ u (f : Crit (V.𝒦 u) (V.s u) 𝒱), (.X : (NormalClosureIntegers (V.𝒦 u))[X]) • f ∈ (Q u).lo) →
      (∀ u, ∃ T, (Q u).hi = Crit.fil _ 𝒱 T) → IsRieszModule (pieces Q k j)

variable {V} {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* A} {M : LocalModuleFamily N R V} {r : V.ι → Fin N → StageRingProduct R} {c : ℕ}

theorem incl_op (good : ∀ i, V.Good (M i)) (a) :
    ArtinAllFields.OperatorCalculus.Htpy ((cx V y x).map (X := ind M) (Y := ind M) (fun i => one.map (V.op (M i) 0 (r · · i) a)) ≫ (cx V y x).map (incl M r)) 0 := by
  have e := (cx V y x).map_comp (X := ind M) (Y := ind M) (Z := test M r) (fun i => one.map (V.op (M i) 0 (r · · i) a)) (incl M r)
  refine e ▸ ArtinAllFieldsProofs.RieszNullHomotopy.cx_map_nullHomotopic_of_forall V y x _ fun i => ?_
  show Nonempty (Homotopy (one.map (V.op (M i) 0 (r · · i) a) ≫ (V.ops (M i) 0 (r · · i)).incl Finset.univ.toList) 0)
  rw [← Places.Good.ops_U 0 (r · · i) (good i) a]
  exact ArtinAllFieldsProofs.RieszNullHomotopy.U_incl_null _ (Finset.mem_toList.2 (Finset.mem_univ a))

theorem piece_free {K : PField p} [FiniteDimensional ℚ_[p] K] {s} {𝒱 : Weight N} (Q : Piece K s 𝒱) (h : ∀ f, (.X : (NormalClosureIntegers K)[X]) • f ∈ Q.lo) (nil : IsNilpotent (p : A))
    (k) (j : NormalClosureIntegers K →+* A) : Module.Free A (LocalMonoidModule.of Q.ρ k j 0).M := by
  obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  have mx : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ir
  have pu : ¬IsUnit (p : NormalClosureIntegers K) := fun hu => by
    have le : ‖((1 : NormalClosureIntegers K) : PadicAlgCl p)‖ ≥ 1 := by simp
    have le' := NormalClosureIntegers.dvd_iff.1 (isUnit_iff_dvd_one.1 hu)
    rw [Subring.coe_natCast, Pow.norm_p p (PadicAlgCl p)] at le'
    exact (Pow.inv_p_lt p).not_ge (le.trans le')
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : NormalClosureIntegers K) ≠ 0) ir
  have n0 : n ≠ 0 := by
    rintro rfl
    exact pu (IsUnit.of_mul_eq_one u.val (hu.trans (pow_zero ϖ)))
  obtain ⟨e, he⟩ := nil
  have reg : ∀ m : Q.M, Polynomial.C ϖ • m = 0 → m = 0 := fun m hm => by
    have hp0 : p • m = 0 := by
      obtain ⟨c, hc⟩ : ϖ ∣ (p : NormalClosureIntegers K) :=
        (dvd_pow_self ϖ n0).trans (Units.dvd_mul_right.1 (dvd_of_eq hu.symm))
      rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X], ← Polynomial.C_eq_natCast, hc, mul_comm, Polynomial.C_mul, mul_smul, hm, smul_zero]
    rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X]] at hp0
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine (Submodule.Quotient.mk_eq_zero _).2 (Q.sat f.1 ?_)
    have : ((p : (NormalClosureIntegers K)[X]) • f).1 ∈ Q.lo := (Submodule.Quotient.mk_eq_zero (Q.lo.comap Q.hi.subtype)).1 hp0
    rwa [Submodule.coe_smul, Nat.cast_smul_eq_nsmul] at this
  have hX : ∀ m : Q.M, (.X : (NormalClosureIntegers K)[X]) • m = 0 := fun m => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact (Submodule.Quotient.mk_eq_zero (Q.lo.comap Q.hi.subtype)).2 (h f.1)
  refine ArtinAllFieldsProofs.RieszFreeBaseChange.free_of_regular mx reg hX j (n := n * e) ?_
  rw [pow_mul, ← hu, mul_pow, map_mul, map_pow, map_natCast, he, zero_mul]

variable (hp : 2 < p) (ok : y.Ok)
include hp ok

theorem IsRieszModule.isTower (h : IsRieszModule V M) : IsTower V.set (ind M) := by
  have nil (i : StageIndex₂) : IsNilpotent (p : R i.1) := (ok.ring i.1).nil
  cases h with
  | alg 𝒱 k j =>
    exact ArtinAllFieldsProofs.RieszInductionTower.isTower_ind V _ (fun i => V.good_alg 𝒱 k (j i) (nil i)) fun i u => inferInstanceAs (Module.Free (R i.1) ((Emb p (V.𝒦 u) → 𝒱.d) → R i.1))
  | crit 𝒱 k j w hN =>
    refine ArtinAllFieldsProofs.RieszInductionTower.isTower_ind V _ (fun i => V.good_crit 𝒱 k (j i) hp (nil i) (w i)) fun i u => ?_
    let _ := (Polynomial.eval₂RingHom (j i u) (w i)).toAlgebra
    obtain ⟨ι, b, h⟩ := Crit.exists_basis (V.𝒦 u) (V.s u) 𝒱 hp
    exact .of_basis (h (R i.1) (nil i)).choose
  | piece Q k j hN hX hT =>
    exact ArtinAllFieldsProofs.RieszInductionTower.isTower_ind V _ (fun i => ArtinAllFieldsProofs.RieszInductionTower.good_pieces V Q k (j i) hp (nil i)) fun i u => piece_free (Q u) (hX u) (nil i) (k u) (j i u)

theorem IsRieszModule.isFin (h : IsRieszModule V M) (hr : ∀ u a, r u a ∣ p ^ c) : ∃ b, D.IsFin y (p ^ b) ((D.blkWild y (blk N V)).obj (test M r)) := by
  have nil : ∀ n, IsNilpotent (p : R n) := fun n => (ok.ring n).nil
  have le : V.set ⊆ ArtinAllFields.Cx.wild p D.K := Set.range_subset_iff.2 fun u => (BlockExistence.isCpl V u).wild p
  have hx : ∀ (i : StageIndex₂) u a, r u a i ∣ (p : R i.1) ^ c := fun i u a => by
    obtain ⟨d, hd⟩ := hr u a
    exact ⟨d i, by simpa using congrFun hd i⟩
  suffices H : IsTower V.set (test M r) ∧ ∃ b, IsSlope p V.set (p ^ b) (test M r) by
    obtain ⟨t, b, sl⟩ := H
    exact ⟨b, .blk (blk N V) (test M r) b le t sl⟩
  cases h with
  | alg 𝒱 k j =>
    exact ⟨Sh.IsTest.isTower D (Places.isTest_alg V 𝒱 k 0 nil j fun i u a => r u a i), 0, by
      rw [pow_zero]; exact Places.isSlope_alg V 𝒱 k 0 nil j fun i u a => r u a i⟩
  | crit 𝒱 k j w hN =>
    exact ⟨Sh.IsTest.isTower D (Places.isTest_crit V 𝒱 k 0 nil j w (fun i u a => r u a i) hp),
      Places.isSlope_crit V 𝒱 k 0 nil j w (fun i u a => r u a i) hp hN hx⟩
  | piece Q k j hN hX _ =>
    have fr : ∀ (i : StageIndex₂) u, Module.Free (R i.1) (LocalMonoidModule.of (Q u).ρ (k u) (j i u) 0).M := fun i u =>
      piece_free (Q u) (hX u) (nil i.1) (k u) (j i u)
    have good : ∀ i : StageIndex₂, V.Good (pieces Q k j i) := fun i =>
      ⟨fun u => LocalMonoidModule.isAct_of _ _ _ (ArtinAllFieldsProofs.RieszFinitePieces.isAct_rho hp (Q u)),
        fun u => basis_lev.mem_iff.1 <| LocalMonoidModule.smooth_of (k u) (j i u) 0 (nil _) (ArtinAllFieldsProofs.RieszFinitePieces.smooth_rho hp (Q u))⟩
    obtain ⟨z, cp⟩ := ArtinAllFieldsProofs.RieszFinitePieces.cpt_pieces hp V Q k j fr
    exact ⟨Sh.IsTest.isTower D (SmallSlope.isTest_cones 0 (fun i u a => r u a i) good fr
        (fun u => (ArtinAllFieldsProofs.RieszFinitePieces.piece_mod hp (Q u) (k u)).mono fun _ h i w => h (j i u) 0 w) Finset.univ.toList),
      SmallSlope.isSlope_test 0 (fun i u a => r u a i) good (a := ⟨1, hN⟩) cp hx⟩

theorem IsRieszModule.lift (h : IsRieszModule V M) (hr : ∀ u a, r u a ∣ p ^ c) (ae : FactorsThroughGerm x) [IsLocalRing A] [IsNoetherianRing A] [ArtinSoluble.PComplete p A]
    {Q : Type} [CommRing Q] [IsLocalRing Q] [IsArtinianRing Q] (f : A →+* Q) (un : IsUnit (p : Q)) (e : D.Ops N S R →₀ Q) (d : ℤ) :
    let ε i := Finsupp.linearCombination Q (fun T => hmap ((op V y (f.comp x) T).app (test M r)) i) e
    (∀ i > d, ε i = 0) → ∀ v, ∃ (k : ℕ) (w : _), hmap ((cx V y (f.comp x)).map (incl M r)) d w = (ε d ^ k) v := by
  have nil (n) : IsNilpotent (p : R n) := (ok.ring n).nil
  obtain ⟨good, a, z, cp⟩ : (∀ i, V.Good (M i)) ∧ ∃ (a : Fin N) (z : _), SmallSlope.Cpt M a z := by
    cases h with
    | alg 𝒱 k j => exact ⟨fun i => V.good_alg 𝒱 k (j i) (nil _), 0, 0, fun _ u => ⟨_, fun _ => SmallSlope.HasRankLeModulo.pi (α := Emb p (V.𝒦 u) → 𝒱.d) _⟩⟩
    | crit 𝒱 k j w hN => exact ⟨fun i => V.good_crit 𝒱 k (j i) hp (nil _) (w i), ⟨1, hN⟩, SmallSlope.cpt_crit V 𝒱 k hp nil j w⟩
    | piece P k j hN hX => exact ⟨fun i => ArtinAllFieldsProofs.RieszInductionTower.good_pieces V P k (j i) hp (nil _), ⟨1, hN⟩,
        ArtinAllFieldsProofs.RieszFinitePieces.cpt_pieces hp V P k j fun i u => piece_free (P u) (hX u) (nil _) (k u) (j i u)⟩
  exact (RieszTheory.lifts_test V (RieszTheory.isFredholmWord_cx V y f ok (Set.range_subset_iff.2 fun u => (BlockExistence.isCpl V u).wild p) ae (ArtinSoluble.PComplete.mem_maximalIdeal (p := p) (A := A)) un) (RieszTheory.aux_condition_complex_operator V y _)
    (fun _ => ArtinAllFieldsProofs.RieszNullHomotopy.cx_map_nullHomotopic_of_forall V y _) good cp hr).1 e d

end ArtinAllFields.EF.An.Find
