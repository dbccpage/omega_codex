import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.GaloisWeilCharacters
import Gln.ArtinConjecture.AllFields.EveryField.BaseField
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {u : D.B.PrimesAboveP D.K.K}
open Gal (toMat triangularAlgebraMul)

namespace ParallelLocusPoints
theorem toMat_tr (t : Fin n → R) (y) : toMat t yᵀ * Matrix.diagonal (Gal.wt t · 0) = Matrix.diagonal (Gal.wt t · 0) * (toMat t y)ᵀ := by
  have e {i k} (l : i ≤ k) : Gal.wt t k 0 = Gal.wt t k i * Gal.wt t i 0 := by rw [Gal.wt_mul, Gal.cst_of_btw t (.inr ⟨i.zero_le, l⟩), one_mul]
  ext i k
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Gal.toMat_apply, Matrix.transpose_apply]
  obtain l | l := le_total i k <;> rw [e l, Gal.wt_of_le t l] <;> ring

theorem asHom_eq {M N : Type} [Monoid M] [Monoid N] {f : M → N} (one : f 1 = 1) (mul : ∀ a b, f (a * b) = f a * f b) : ⇑(asHom f) = f := by
  have h : ∃ φ : M →* N, ⇑φ = f := ⟨⟨⟨f, one⟩, mul⟩, rfl⟩
  rw [asHom, dif_pos h]; exact h.choose_spec

variable (u)
def wp : RankInduction₂.WildPrime D.K := ⟨D.K.prime (D.B.place u.emb), by simpa [Gal.Wild, ← D.K.mover_smul] using D.B.place_mem u.emb⟩
def mv : D.K.G := ⟨_, D.K.mover_mem (D.B.place u.emb)⟩
def toDec : u.K.fixingSubgroup →ₜ* Gal.Dec (wp u).1 where
  toMonoidHom := ((MulAut.conj (mv u)).toMonoidHom.comp (D.B.loc D.K.K u.emb).toMonoidHom).codRestrict _ fun s => by
    have := (Place.conj_mem_D_smul (g := D.K.mover (D.B.place u.emb))).2 (An.Find.dec_mem (F := D.K) D.B u.emb s).1
    rw [D.K.mover_smul] at this
    first | exact this | exact ⟨this, Subtype.property _⟩
  continuous_toFun := ((continuous_const.mul (D.B.loc D.K.K u.emb).continuous).mul continuous_const).subtype_mk _
theorem toDec_val (s) : (toDec u s).1.1 = D.K.mover (D.B.place u.emb) * D.B.dec u.emb s * (D.K.mover (D.B.place u.emb))⁻¹ := rfl
theorem eps_toDec (s) : D.K.ε (toDec u s).1 = fixingCyclotomicCharacter s := by
  change eps p (toDec u s).1.1 = _
  rw [toDec_val, map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact D.B.eps_dec
theorem toDec_mem {s : u.K.fixingSubgroup} (h : HasDeg s.1 0) : (toDec u s).1.1 ∈ (wp u).1.place.I := by
  rw [toDec_val]; change _ ∈ (D.K.prime _).place.I
  rw [← D.K.mover_smul, Place.conj_mem_I_smul]; exact D.B.dec_mem_I.2 h
theorem integer_coe_mem_coefficients (a : An.NormalClosureIntegers u.K) : ((a : PadicAlgCl p) : ℂ_[p]) ∈ CompletedUnramifiedIntegers p u.K := by
  have m (σ : Emb p u.K) (x) : algebraMap _ ℂ_[p] (σ x) ∈ C.Rec.CompletedUnramifiedField p u.K :=
    subset_closure (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom ℚ_[p] _ _).comp σ, x, rfl⟩))
  let B : Subalgebra ℚ_[p] (PadicAlgCl p) := ⟨((C.Rec.CompletedUnramifiedField p u.K).comap (algebraMap _ ℂ_[p])).toSubsemiring, fun r => m u.K.val (algebraMap _ _ r)⟩
  have : Algebra.IsAlgebraic ℚ_[p] B := .of_injective B.val Subtype.val_injective
  have : IntermediateField.normalClosure ℚ_[p] u.K _ ≤ Algebra.IsAlgebraic.toIntermediateField B := iSup_le fun σ => by rintro _ ⟨x, rfl⟩; exact m σ x
  exact ⟨this a.2.1, a.2.2⟩
theorem anti : StrictAnti D.h := fun _ _ l => by have := D.h_gap l; have := D.two_le_κ; omega
end ParallelLocusPoints

variable [Fact (7 ≤ p)] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))}
namespace ParallelLocusPoint
open ParallelLocusPoints
variable (z : ParallelLocusPoint 𝔣 𝔫 𝔓)
instance : IsLocalHom z.s := z.loc
instance : IsLocalHom z.g := ⟨fun a u => .of_map (plainDataHom (OO W) D _) a (z.loc.1 _ u)⟩

theorem par_eq : ((RankInduction₂.uT (OO W) D.K _).map z.g).toPar = z.sol.toPar :=
  congrArg (fun P => P.toPar.map z.s) (RankInduction₂.Dat.map_hom (O := OO W) (RankInduction₂.Rep.dat_mem (P := (uP (OO W) D Empty (2 * D.b)).toSol) fun a => LocalAtP.Pl.uP_mem' (.inl a)))
theorem g_δ (v g i) : z.g ((RankInduction₂.uT (OO W) D.K _).δ v g i) = z.sol.δ v g i := congrArg (·.δ v g i) z.par_eq
theorem g_alg (a : OO W) : z.g (algebraMap _ _ a) = algebraMap _ _ a := (z.s.comp (plainDataHom _ D _)).commutes a
theorem scalars_eq (a) : An.scalars z.g a = MC.const W _ a := z.g_alg _

theorem consts [Ints p W] [Fits p W] [Big D W] : An.Consts z.g Ints.e := by
  refine ⟨Ints.inj, Fits.e_witt, fun v a => ⟨Big.j v ⟨((a : PadicAlgCl p) : ℂ_[p]), ?_⟩, Big.e_j _ _⟩, fun a b e => ?_⟩
  · exact integer_coe_mem_coefficients v a
  · rw [scalars_eq, z.z2]; exact congrArg _ (Ints.inj (p := p) (e.trans (Fits.e_witt (p := p) (O := W) (algebraMap (Z2 p) (L.Op.Witt p) a)).symm))

variable {z₀ : ParallelLocusPoint 𝔣 𝔫 𝔓} (h : z₀.IsGen)
include h
theorem isPlain_sol : LocalAtP.IsPlainSolution 0 D.F z.R S z.sol := (LocalAtP.Lo.std.plainSolutionIdeal_le z.s).1 (le_sup_left.trans (h.sol.trans z.val.1))
theorem eqn {r} (e : (RankInduction₂.blk D 0).Eqn (OO W) z.sol.toLoc r) : r = 0 :=
  ((LocalAtP.Lo.ideal_le_ker z.s).1 (le_sup_right.trans (h.sol.trans z.val.1))).le (Ideal.subset_span e)
theorem g_w : z.g (RankInduction₂.uT (OO W) D.K _).w = 0 := (congrArg (·.w) z.par_eq).trans (z.eqn h .w)
theorem rel : RankInduction₂.rel₀ _ _ S ⊔ RankInduction₂.relWt _ _ (RankInduction₂.blk D 0) ≤ RingHom.ker z.g := sup_le (fun _ m => z.val.1 (h.simple.rel m)) <| Ideal.span_le.2 <| by
  rintro _ ⟨v, g, i, k, a, b, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, g_δ, RankInduction₂.epow, g_alg]; exact z.eqn h (.wt v g i k a b)

theorem x_eq (g) : (z.sol.x g).y = z.sol.r g := by rw [(z.isPlain_sol h).x]
theorem x_one : (z.sol.x 1).y = 1 := (z.x_eq h 1).trans ((z.isPlain_sol h).junk _ (.inr (.inl rfl)))
theorem x_mul (a b) : (z.sol.x (a * b)).y = triangularAlgebraMul z.sol.t (z.sol.x a).y (z.sol.x b).y := by
  simp only [z.x_eq h, (z.isPlain_sol h).mul_K D.K_le_F, LocalAtP.Pl.mul, LocalAtP.dmul_zero_exp_eq_omul]

theorem rep_apply (dual g) : z.rep dual g = toMat z.sol.t (cond dual (z.sol.x g⁻¹).yᵀ (z.sol.x g).y) := by
  refine congrFun (asHom_eq ?_ fun a b => ?_) g
  · simp [z.x_one h]
  · cases dual <;> simp [z.x_mul h, Gal.orderMul_transpose, Gal.toMat_orderMul]

theorem small (dual) {T : D.K.Lev} (l : S ≤ T) (ne : (tames T).Nonempty) : MC.Small T (z.rep dual) := by
  have s := z.isPlain_sol h
  refine ⟨MatRep.IsRep.mono (S := S.set) ⟨PComplete.mem_maximalIdeal p _, fun i k => ?_, fun g m => ?_⟩ l, fun g i k => ?_, ne⟩
  · simp only [z.rep_apply h, z.x_eq h]
    cases dual
    exacts [(IsCont.const _).mul (s.cont_K D.K_le_F i k), (IsCont.const _).mul ((s.cont_K D.K_le_F k i).comp (continuous_inv (G := D.K.G)) :)]
  · show z.rep dual g = 1
    have e := (z.x_eq h g).trans (s.unr g m)
    have e' : (z.sol.x g⁻¹).y = 1 := by simpa [z.x_one h, e] using (z.x_mul h g g⁻¹).symm
    rw [z.rep_apply h, e, e']; simp
  · rw [z.rep_apply h, ← Gal.toMat_one z.sol.t, Matrix.sub_apply, Gal.toMat_apply, Gal.toMat_apply, ← mul_sub]
    refine Ideal.mul_mem_left _ _ ?_
    cases dual
    · exact LocalAtP.Pl.uP_mem z.s (.inl (.x g (.y i k)))
    · rw [← Matrix.transpose_one]; exact LocalAtP.Pl.uP_mem z.s (.inl (.x g⁻¹ (.y k i)))

theorem chars_eq (dual i s) : An.chars 𝔣 z.g u dual i s = z.sol.δ (wp u) (toDec u (cond dual s⁻¹ s)) (if An.inP u = dual then i.rev else i) := by
  rw [← g_δ, ← (RingHom.sub_mem_ker_iff z.g).1 (z.rel h (Ideal.mem_sup_left (𝔣.δ _ _ _))), toDec_val,
    show (wp u).1.place = _ from (D.K.mover_smul _).symm, S.loc_smul (D.K.mover_mem _)]; rfl

theorem δ_one (v i) : z.sol.δ v 1 i = 1 := by
  have m : z.sol.δ v 1 i - 1 ∈ maximalIdeal _ := LocalAtP.Pl.uP_mem z.s (.inl (.loc (.par (.δ v 1 i))))
  exact mul_left_cancel₀ (a := z.sol.δ v 1 i) (fun e => by simp [e] at m) (by rw [← (z.isPlain_sol h).δ_mul, mul_one, mul_one])

theorem class_fn (φ : Gal.Mat (2 * D.b) z.R → R) (one : φ 1 = 1) (mul : ∀ a b, φ (triangularAlgebraMul z.sol.t a b) = φ a * φ b) (s) :
    φ (z.sol.x (D.B.loc D.K.K u.emb s)).y = φ (z.sol.c (wp u) (toDec u s)).y := by
  let f : D.K.G →* R := ⟨⟨fun g => φ (z.sol.x g).y, by rw [z.x_one h, one]⟩, fun a b => by simp only [z.x_mul h, mul]⟩
  obtain ⟨y, e⟩ := ((LocalAtP.Lo.std (D := D)).1.units (P := z.sol) (LocalAtP.Pl.uP_mem z.s)).j (wp u)
  have k := congrArg φ ((z.isPlain_sol h).frame (wp u) (toDec u s))
  replace e := congrArg φ e
  simp only [LocalAtP.Pl.mul, LocalAtP.dmul_zero_exp_eq_omul, mul, one, ← z.x_eq h] at e k
  refine Eq.trans ?_ ((IsUnit.of_mul_eq_one _ e).mul_left_cancel ((mul_comm ..).trans k))
  exact isConj_iff_eq.1 (f.map_isConj (isConj_iff.2 ⟨mv u, rfl⟩))

theorem det_loc (s) : (toMat z.sol.t (z.sol.x (D.B.loc D.K.K u.emb s)).y).det = ∏ i, z.sol.δ (wp u) (toDec u s) i := by
  rw [z.class_fn h (fun y => (toMat z.sol.t y).det) (by simp) (by simp [Gal.toMat_orderMul])]
  have tri (i k) (o : Gal.Out (Gal.up (wp u).1) i k) : toMat z.sol.t (z.sol.c (wp u) (toDec u s)).y i k = 0 := mul_eq_zero_of_right _ (z.eqn h (.tri _ _ i k o))
  trans ∏ i, toMat z.sol.t (z.sol.c (wp u) (toDec u s)).y i i
  · generalize Gal.up (wp u).1 = b at tri
    cases b
    exacts [Matrix.det_of_lowerTriangular _ fun i k l => tri i k l, Matrix.det_of_upperTriangular fun i k l => tri i k l]
  · exact Finset.prod_congr rfl fun i _ => by rw [Gal.toMat_apply, Gal.wt_self, one_mul]; exact sub_eq_zero.1 (z.eqn h (.chr ..))

theorem diag_loc (f : z.R →+* R) (t : ∀ j, f (z.sol.t j) = 0) (g i) : f (cpt (z.rep !An.inP u) u g i i) = f (An.chars 𝔣 z.g u (!An.inP u) i g) := by
  rw [z.chars_eq h, if_neg (by simp), ← sub_eq_zero.1 (z.eqn h (.chr ..)), ← z.class_fn h (fun y => f (y i i)) (by simp)]
  · change f (z.rep _ (D.B.loc D.K.K u.emb g) i i) = _
    rw [z.rep_apply h, Gal.toMat_apply, Gal.wt_self, one_mul]
    cases An.inP u <;> simp
  · intro a b
    rw [Gal.orderMul_apply, map_sum, Fintype.sum_eq_single i, Gal.cst_of_btw _ (.inl ⟨le_rfl, le_rfl⟩), one_mul, map_mul]
    intro m ne
    have : i.1 < 2 * D.b + 1 := i.2
    have : m.1 < 2 * D.b + 1 := m.2
    have := Fin.val_ne_of_ne ne
    rw [map_mul, map_mul, Gal.cst, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨min i.1 m.1, by omega⟩), zero_mul, zero_mul]
    rw [if_pos (by simp only; omega), t]

theorem hasWeights_at_point (hu : D.B.place u.emb ∈ D.V) (dual) : An.HasCrystallineWeights 𝔣 z.g u dual D.h := by
  refine ⟨anti, fun i k => ?_, fun i s d => ?_⟩
  · have := D.two_le_κ
    obtain l | rfl | l := lt_trichotomy i k <;> first | omega | (have := D.h_gap l; omega)
  have v : wp u ∈ RankInduction₂.DistinguishedWildPrimes D := by
    change (D.K.prime _).place ∈ D.V
    rw [← D.K.mover_smul]; exact (D.isStable_V.smul_mem_iff (D.K_le_F (D.K.mover_mem _))).2 hu
  have w (i : Fin (2 * D.b + 1)) : (RankInduction₂.blk D 0).wt (wp u) i = some ((if An.inP u then 1 else -1) * D.h i) := LocalAtP.Lo.blk_wt.2 ⟨⟨v, by omega, by omega⟩, by
    rw [show Gal.up (wp u).1 = _ from An.Find.up_eq u, show D.h i = D.κ * (D.b - i.val) from rfl]; push_cast; ring⟩
  rw [z.chars_eq h, sub_eq_zero.1 (z.eqn h (.wt _ _ _ _ (w _) ?_)), RankInduction₂.epow, eps_toDec, scalars_eq, ← padicIntHom_unique (f := (Pat.ultraLimitHom W).comp (algebraMap ℤ_[p] (Pat.StageIndex₂ → W)))]
  · refine congrArg (fun x : ℤ_[p]ˣ => MC.const W z.R (algebraMap ℤ_[p] W x)) ?_
    cases dual <;> cases An.inP u <;> simp [D.h_rev]
  · cases dual <;> simpa using toDec_mem u d

theorem IsGen.isog (dual) : ∃ P : Matrix _ _ z₀.R, P.det ≠ 0 ∧ ∀ g, z₀.rep dual g * P = P * (cond dual (dualRep (z₀.rep false)) (z₀.rep false)) g := by
  cases dual
  · exact ⟨1, by simp⟩
  refine ⟨.diagonal (Gal.wt z₀.sol.t · 0), ?_, fun g => ?_⟩
  · rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_
    split
    exacts [fun e => h.t j (h.ker.le e), one_ne_zero]
  · change _ = _ * (z₀.rep false g⁻¹)ᵀ
    rw [z₀.rep_apply h, z₀.rep_apply h]; exact toMat_tr ..
end ParallelLocusPoint

end ArtinAllFields.EF.Companions₂
