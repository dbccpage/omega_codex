import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.GaloisWeilCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev} {W A Λ : Type} [CommRing W] [EF.IsScal p W] [CommRing A] [CommRing Λ] [Algebra ℤ_[p] Λ]

def wp (v : D.B.PrimesAboveP D.K.K) : RankInduction₂.WildPrime D.K := ⟨D.K.prime (D.B.place v.emb), by
  rw [Gal.Wild, ← D.K.mover_smul, ← inv_inv (D.K.mover _), ← D.B.place_mul]; exact D.B.place_mem _⟩

variable (𝔫) in
theorem exists_std (v : D.B.PrimesAboveP D.K.K) : ∃ (U : Std 𝔫) (u : U.ι), U.pr u = v ∧ ∀ u', u' = u := by
  obtain ⟨P, π, e, c, h⟩ := BlockExistence.exists_isCpl_under_fld 𝔫 v.emb
  obtain ⟨ϖ, f, un⟩ := exists_isUnif v.K
  exact ⟨⟨Unit, fun _ => v, ⟨fun _ => _, fun _ _ _ => rfl⟩, fun _ => π, fun _ => c.1, fun _ => c.2, fun _ => c.3, fun _ => ϖ, _, fun _ => un, _, fun _ => rfl,
    fun _ m => (congrArg (𝔫.pl · m) e.symm).trans (𝔫.gen_const _ m), fun _ => h⟩, (), rfl, fun _ => rfl⟩

namespace Std
variable (U : Std 𝔫)

theorem set_le : U.V.set ⊆ ArtinAllFields.Cx.wild p 𝔫.K := Set.range_subset_iff.2 fun u => (BlockExistence.isCpl U.V u).wild p

theorem q_eq (u) : U.q u = p ^ (wp (U.pr u)).1.place.resDeg D.K.G := by
  obtain ⟨x, -, e⟩ := BlockExistence.exists_inducedPlace 𝔫 D.B (wp (U.pr u)).2
  refine (BlockExistence.q_eq U.V 𝔫.X u).trans ?_
  rw [← show 𝔫.pl (wp (U.pr u)).1 0 = U.V.pl u from U.pl_eq u 0, ← e, BlockExistence.resDeg_eq 𝔫, Num.pl, 𝔫.gen_const]
  exact (ArtinSoluble.C.Zeta.FunctionalEquation₂.absNorm_eq (F := 𝔫.fld) (v := D.B.toZ.inducedPlace x)).trans (by rw [D.B.toZ.char_inducedPlace])

variable (𝒱 : Weight (n + 1)) (y : Datum (n + 1) Λ S) (f : Λ →+* A)

def k (u : U.ι) : ℤ := cond (U.s u) 𝒱.shift 𝒱.low
def units (u : U.ι) (i : Fin (n + 1)) : Aˣ := (root (y.δ i) (U.s u) (𝒱.wt i) f (wp (U.pr u)).1)⁻¹
def HasUnramifiedWeights : Prop := ∀ u i, IsUnr (y.δ i) (U.s u) (𝒱.wt i) f (D.B.place (U.pr u).emb)

variable {U 𝒱 y f} in
theorem HasUnramifiedWeights.isOrd [Algebra ℤ_[p] A] [IsSt p A] (h : U.HasUnramifiedWeights 𝒱 y f) (zp : ∀ a, algebraMap ℤ_[p] A a = f (algebraMap _ _ a)) (j m) :
    U.V.IsOrd 𝒱 (U.k 𝒱) j 𝔫.X (fun i => 𝔫.chr ((y.map f).δ i) m) (U.units 𝒱 y f) := by
  have := ArtinSoluble.PComplete.of_isNilpotent (IsSt.nil (p := p) (R := A))
  have pl (u) : 𝔫.pl (wp (U.pr u)).1 0 = U.V.pl u := U.pl_eq u 0
  refine BlockExistence.isOrd_of U.V 𝔫.X 𝒱 (fun u => ?_) j _ (fun u i => root (y.δ i) (U.s u) (𝒱.wt i) f (wp (U.pr u)).1) fun u i => ?_
  · rw [← pl, (𝔫.stagePlace_wild _ 0).2.1, show U.V.s u = Gal.up (wp (U.pr u)).1 from (U.s_eq u).trans (up_eq _).symm, Gal.up, decide_eq_true_iff]
  obtain ⟨x, -, e⟩ := BlockExistence.exists_inducedPlace 𝔫 D.B (wp (U.pr u)).2
  refine BlockExistence.chr_unr 𝔫 e (pl u) (U.set_le ⟨u, rfl⟩) _ _ _ _ (fun γ => ?_) m
  have k (a) (s : ℤ) : ((y.map f).δ i a ^ s).val = f (y.δ i a ^ s).val := congrArg Units.val ((Units.map f.toMonoidHom).map_zpow (y.δ i a) s).symm
  simp only [zp, k]
  exact ⟨fun m => (f.map_mul ..).symm.trans ((h u i).move (D.K.prime_place _).symm _ γ.1.2 m), fun e => e ▸ (f.map_mul ..).symm⟩

variable [IsLocalRing Λ]

def permutedOrdinaryRoots (σ : Equiv.Perm (Fin (n + 1))) (u : U.ι) (a : Fin (n + 1)) : StageRingProduct (TruncatedStageRing Λ) := fun i => U.V.ordRoots 𝒱 (U.units 𝒱 y (algebraMap Λ (TruncatedStageRing Λ i.1))) u (σ a)

theorem permutedOrdinaryRoots_dvd_pow (σ) : ∃ c : ℕ, ∀ u a, U.permutedOrdinaryRoots 𝒱 y σ u a ∣ p ^ c := by
  have := U.fin
  obtain ⟨c, h⟩ := Finite.exists_le fun a : U.ι × Fin (n + 1) => (wp (U.pr a.1)).1.place.resDeg D.K.G * (𝒱.hw a.2 + a.2.rev)
  exact ⟨c, fun u a => pi_dvd_iff.2 fun i => Units.mul_right_dvd.2 (by rw [show U.V.q u = _ from U.q_eq u, Nat.cast_pow, ← pow_mul]; exact pow_dvd_pow _ (h (u, σ a)))⟩
end Std

variable (W D) in
structure StandardTie where
  𝔫 : Sh.Num D.K
  U : Std 𝔫
  idx : U.ι ≃ EveryFieldAutomorphy.InV D
  idx_eq : ∀ u, (wp (U.pr u)).1 = (idx u).1.1
  𝒱 : Weight (2 * D.b + 1)
  wt : 𝒱.wt = D.h
  j : ∀ u, NormalClosureIntegers (U.pr u).K →+* W
  agree : ∀ u u' a a', a.1 = a'.1 → j u a = j u' a'
  fr : ∀ n (S : D.K.Lev), RankInduction₂.Frame W n S

namespace StandardTie
variable (t : StandardTie D W)

abbrev toTie : RankInduction₂.ComplexChoices W D := ⟨t.𝔫, ⟨t.U.V, t.idx, fun u => t.idx_eq u ▸ t.U.pl_eq u, fun u => t.idx_eq u ▸ (t.U.s_eq u).trans (up_eq _).symm,
  fun u y h => (t.U.π_eq u y).trans (by rw [h, D.B.mem_E₀.1 (t.U.pr u).emb_mem]), fun u => ⟨_, t.idx_eq u, rfl, t.U.π_eq u⟩, t.𝒱, t.wt⟩, t.j, t.agree, t.fr⟩

theorem onto (𝔱 : RankInduction₂.ComplexChoices W D) : ∃ t : StandardTie D W, t.toTie = 𝔱 := by
  choose v a b c using 𝔱.V.eqCompletion
  obtain ⟨𝔫, ⟨⟨ι, pl, 𝒦, π, cont, onto, ker, ϖ, q, unif, s⟩, idx, pl_eq, s_eq, _, _, 𝒱, wt⟩, j, agree, fr⟩ := 𝔱
  dsimp only at v a b c
  obtain rfl : 𝒦 = fun u => (v u).K := funext b
  exact ⟨⟨𝔫, ⟨ι, v, pl, π, cont, onto, ker, ϖ, q, unif, s, fun u => (s_eq u).trans (a u ▸ up_eq _), fun u => a u ▸ pl_eq u, c⟩, idx, a, 𝒱, wt, j, agree, fr⟩, rfl⟩

theorem mem_V {v : D.B.PrimesAboveP D.K.K} : D.B.place v.emb ∈ D.V ↔ ∃ u, t.U.pr u = v := by
  refine ⟨fun h => ⟨t.idx.symm ⟨wp v, BlockExistence.mem_V (D.K.prime_place _) h⟩, ?_⟩, fun ⟨u, e⟩ => e ▸ BlockExistence.mem_V ((t.idx_eq u).trans (D.K.prime_place _).symm) (t.idx u).2⟩
  rw [← Base.PrimesAboveP.prime_of_embedding_eq (t.U.pr _)]
  exact (BlockExistence.prime_iff.1 ((t.idx_eq _).trans (congrArg (·.1.1) (t.idx.apply_symm_apply _))).symm).trans (Base.PrimesAboveP.prime_of_embedding_eq v)

variable [Algebra ℤ_[p] W]

theorem sh_eq (a : Fin D.N) : (RankInduction₂.sh 0 a : Fin (2 * D.b + 1)) = a := Fin.ext ((RankInduction₂.InductionComplexes.sh_val (zero_add _).le a).trans (zero_add _))

theorem hasUnramifiedWeights_of_le_ker {g : RankInduction₂.𝕋 (OO W) D.K (2 * D.b) →+* A} (rel : RankInduction₂.rel₀ _ _ S ⊔ RankInduction₂.relWt _ _ (RankInduction₂.blk D 0) ≤ RingHom.ker g) : t.U.HasUnramifiedWeights t.𝒱 (t.fr _ S).y (pt _ g) := fun u i => by
  refine IsUnr.move (fun γ a b => ?_) ((D.K.prime_place _).trans (t.idx_eq u).symm)
  have := RankInduction₂.InductionComplexes.weights t.toTie (zero_add _).le (t.fr _ S) rel u i ⟨⟨γ, a⟩, ArtinSoluble.Place.I_le_D _ b⟩ b
  rw [sh_eq, ← t.wt] at this
  replace this : Units.map (pt (t.fr _ S) g).toMonoidHom ((t.fr _ S).y.δ i (S.loc (t.idx u).1.1.place γ)) =
    Units.map (pt (t.fr _ S) g).toMonoidHom (Units.map (algebraMap ℤ_[p] _).toMonoidHom (ArtinSoluble.eps p γ ^ (cond (t.U.s u) 1 (-1) * t.𝒱.wt i))) := Units.ext this
  refine congrArg Units.val (?_ : Units.map (pt (t.fr _ S) g).toMonoidHom _ = 1)
  generalize Units.map (pt (t.fr _ S) g).toMonoidHom = f at this
  rw [unr, f.map_mul, f.map_zpow, this]; cases t.U.s u <;> simp

theorem roots_eq (i) : (fun u a => t.toTie.roots (2 * D.b) 0 S i u (a - 1)) = (t.U.permutedOrdinaryRoots t.𝒱 (t.fr _ S).y (.subRight 1) · · i) := by
  funext u a
  refine congrArg (fun z => t.U.V.ordRoots t.𝒱 z u (a - 1)) (funext₂ fun u a => ?_)
  simp only [Std.units, root, unr, t.idx_eq, sh_eq, t.wt, MonoidHom.map_mul, MonoidHom.map_zpow, mul_inv]
  rw [zpow_neg _ (D.h a), inv_inv]; rfl

end ArtinAllFields.EF.An.Find.StandardTie
