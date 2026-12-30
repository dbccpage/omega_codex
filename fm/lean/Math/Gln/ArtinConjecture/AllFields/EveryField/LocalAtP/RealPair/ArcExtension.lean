import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Ratios
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericParallelBlock
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.TriangularDeformation
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open Lo (TriangularComponentFamily)
open Summands₂ (sm)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n k b m : ℕ} {S : D.K.Lev} {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  {V : ℕ → Ideal (𝔹 O D)} {y : Tay E (𝔹 O D) R} {v : WildPrime D.K} {𝔠 : Cond D.K}

def nb {B : Type} [CommRing B] (P : Blk D B) : TriangularComponentFamily D (2 * D.b) B := fun v g => if m : v ∈ DistinguishedWildPrimes D then tw v (P.c ⟨v, m⟩ g) else 1
variable (y) in
abbrev yb : TriangularComponentFamily D (2 * D.b) R := nb ((uB O D).map y.f)

theorem link_yb_of_parB_le_ker (par : parallelBlockIdeal O D ≤ y.ker) (m : v ∈ DistinguishedWildPrimes D) : Link v (yb y) := fun g => by
  have m' := (Lo.base_mem_VV_iff v).2 m
  have e (i k) := (RingHom.sub_mem_ker_iff y.f).1 (par (Ideal.subset_span ⟨⟨v, m⟩, ⟨_, m'⟩, g, Lo.pull v g, rfl, Lo.pull_iff.1 rfl, i, k, .inr rfl⟩))
  by_cases u : up v.1 <;> simp only [nb, dif_pos m, dif_pos m', tw, pl, Lo.up_base, u, if_true, if_false, Bool.false_eq_true] at e ⊢ <;> ext i k
  exacts [e i k, e k i]

variable (b v) in
structure Ext (C : Loc D.K n E.Λ) (X : TriangularComponentFamily D (2 * D.b) R) (Y : TriangularComponentFamily D n R) : Prop where
  hom : Hom E.Λ v 1 (Y v)
  res : ∀ g i k, R.r (Y v g i k) = algebraMap _ _ (nrm C v g i k)
  blk : ∀ g, sm b _ (Y v g) = X v g
  low : ∀ g (i k : Fin (n + 1)), k ≤ i → k.1 < b ∨ b + 2 * D.b < i.1 → Y v g i k = algebraMap _ _ (nrm C v g i k)

def Hom.toHom {B : Type} [CommRing B] [Algebra E.Λ B] {Y : _ → Mat n B} (h : Hom E.Λ v 1 Y) (u : up v.1) : Dec v.1 →* Mat n B :=
  ⟨⟨Y, h.one⟩, by simpa only [opMul, if_pos u, omul_one_eq_mul] using h.mul⟩

section
variable {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (l : IsLocalHom z) (fl : IsFlaggedDatum D.F (locAt z)) (le : b + 2 * D.b ≤ n) (pt : y.pt = z.comp (blockP O D n b)) (a : IsArc m y)

theorem sols_const (ge : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ RingHom.ker z) : Sols S D.F (Form.base E.κ) (Lo.cj _ z) z := ⟨rfl, (le_sup_left.trans ge).trans (Lo.ker_le_cj_ker z)⟩

include le pt
include a in
theorem uB_map_eq_of_eq_yb {X : TriangularComponentFamily D _ R} (h : ∀ v ∈ DistinguishedWildPrimes D, ∀ g, X v g = yb y v g) :
    (uB O D).map y.f = ⟨y.f (uB O D).w, fun v g i => algebraMap _ _ ((locAt z).δ v g (sh b i)), fun v g => tw v.1 (X v g)⟩ :=
  Blk.ext rfl (funext₃ fun v g i => (a.δ v g i).trans (congrArg _ (by rw [pt]; exact congrArg (·.δ v g i) (map_block le z))))
    (funext₂ fun v g => by simp only [h v v.2, nb, dif_pos v.2, tw_tw])

include fl
theorem yb_map_eq_sm_nrm_map (m : v ∈ DistinguishedWildPrimes D) (g) : (yb y v g).map R.r = (sm b _ (nrm (locAt z) v g)).map (algebraMap _ _) := by
  have e := congrArg (tw v) (fl.block le ⟨v, m⟩ g)
  rw [tw_tw, ← map_block le, ← pt] at e
  rw [← e, yb, nb, dif_pos m, tw_map, tw_map]
  exact congrArg (tw v) (Matrix.ext fun _ _ => y.res _)

include l a
theorem hom_yb_of_mem (m : v ∈ DistinguishedWildPrimes D) : Hom E.Λ v 1 (yb y v) := by
  have : IsLocalHom y.pt := pt ▸ loc_comp l _
  obtain ⟨B, f, _, _, _, e⟩ := y.exists_ring
  have h := (blks_le_ker_iff_isBlk f).1 fun r m => Subtype.ext ((e r).trans (a.blk m))
  have c (g) : ((uB O D).map y.f).c ⟨v, m⟩ g = B.val.mapMatrix (((uB O D).map f).c ⟨v, m⟩ g) := Matrix.ext fun _ _ => (e _).symm
  have u : IsUnit (yb y v 1).det := Lat.unit_iff_r.2 (by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, yb_map_eq_sm_nrm_map fl le pt m, (hom_nrm fl.pl v).one, Summands₂.submatrix_block_one le]; simp)
  unfold yb nb at u ⊢
  generalize (uB O D).map f = P at h c
  simp only [dif_pos m, c] at u ⊢
  refine hom_tw.2 ⟨?_, fun _ _ => by rw [h.mul, map_mul, omul_one_eq_mul], fun i k => (Lat.cont_iff B).1 (h.cont ⟨v, m⟩ i k)⟩
  simp only [tw, apply_ite Matrix.det, Matrix.det_transpose, ite_self] at u
  exact ((Matrix.isUnit_iff_isUnit_det _).2 u).mul_left_cancel (by rw [← map_mul, ← h.mul, mul_one, mul_one])

variable (av : (uP O D Empty n).Avoids O 1 (RingHom.ker z)) (par : parallelBlockIdeal O D ≤ y.ker)
include av par
theorem exists_Y : ∃ Y, ∀ v ∈ DistinguishedWildPrimes D, Link v Y ∧ Ext b v (locAt z) (yb y) Y := by
  have key (v) (m : v ∈ DistinguishedWildPrimes D) (u : up v.1) : ∃ Y, Ext b v (locAt z) (yb y) Y := by
    have h : Hom E.Λ v 1 (nrm (locAt z) v) := fl.hom (B := E.Λ) v 1
    obtain ⟨Y, c, r, s, low⟩ := Real.exists_ext le (h.toHom u) (fun g i k l => (fl.low v g i k l.le).trans (if_neg l.ne')) h.cont
      (fun g i k => by
        show (nrm (locAt z) v g - 1) i k ∈ _
        rw [nrm, tw, if_pos u]
        show (locAt z).co (.c v g (.y i k)) ∈ _
        rw [Rep.loc_co_map]; exact fun h => Pl.uP_mem' (O := O) (J := Empty) (.inl (.loc (.c v g (.y i k)))) (l.1 _ h))
      (fun i k l => (av v l.ne).imp fun g h (e : nrm (locAt z) v g i i = _ * nrm (locAt z) v g k k) => h (by
        rw [fl.low v g i i le_rfl, fl.low v g k k le_rfl, if_pos rfl, if_pos rfl] at e
        simpa [epow, sub_eq_zero] using e))
      ((hom_yb_of_mem l fl le pt a m).toHom u) (hom_yb_of_mem l fl le pt a m).cont fun g i k => congrFun₂ (yb_map_eq_sm_nrm_map fl le pt m g) i k
    refine ⟨Function.update (0 : TriangularComponentFamily D n R) v Y, ?_, ?_, ?_, ?_⟩ <;> rw [Function.update_self]
    exacts [⟨Y.map_one, by simp [opMul, u, omul_one_eq_mul], c⟩, r, fun g => Matrix.ext (s g), low]
  choose! Y h using key
  refine ⟨fun v g => Y (base D v) _ (pl v g), fun v m => ?_⟩
  have h := h _ ((Lo.base_mem_VV_iff v).2 m) (Lo.up_base v)
  have c := link_nrm fl.pl (Lo.carry_spec v).1
  exact ⟨fun g => link_base (Lo.base_base v) (fun v => Y v v) _, h.hom.pl, fun g => by rw [c]; exact h.res _, fun g => (h.blk _).trans (link_yb_of_parB_le_ker par m g).symm,
    fun g => by rw [c]; exact h.low _⟩

theorem exists_parallelPartIdeal_le_ker (ge : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ RingHom.ker z) (sp : Space D.F (Sols S D.F · · z)) (t : ∀ j, (locAt z).t j ≠ 0) (mem : V m ≤ y.ker) :
    ∃ x : Tay E _ R, x.pt = z ∧ parallelPartIdeal V S m n b ≤ x.ker ∧ x.sol.w = y.f (uB O D).w := by
  obtain ⟨Y, h⟩ := exists_Y l fl le pt a av par
  obtain ⟨x, s, -, e⟩ := sp.lift (R' := Form.base E.κ) (f := R.r) (sols_const ge) Lo.r_onto
    (fl.isPlLoc (w := y.f (uB O D).w) (fun v m => (h v m).2.hom) fun v m _ => (h v m).1) (by
      refine (near_map (R' := Form.base E.κ) R.r).trans ?_
      rw [(IsNilpotent.map ⟨_, (a.len m).2 le_rfl⟩ R.r).eq_zero]
      exact fl.const (fun j => by rw [if_neg (t j)]; exact map_one R.r) fun v m g => Matrix.ext ((h v m).2.res g))
  refine ⟨x, s.pt, s.parallelPartIdeal_le_ker l ?_, congrArg (·.w) e⟩
  rw [e]
  exact ⟨fl.tri fun v m => (h v m).2.low, le, y, mem, (uB_map_eq_of_eq_yb le pt a fun v m => (h v m).2.blk).trans (block_near le (funext fun j => Summands₂.blockParameter_eq le _ j)).symm⟩
end

theorem subBlock_mul_of_lower_zero {B : Type} [CommRing B] (x y : Mat (n + n + 1) B) (h : ∀ a b, y (ix 1 a) (ix 0 b) = 0) : sm 0 n (x * y) = sm 0 n x * sm 0 n y := by
  have e : sh 0 = ix (n := n) 0 := by ext; simp [ix]
  ext i k
  simp only [sm, e, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← ixE.sum_comp, Fintype.sum_prod_type]; simp [ixE, h]

variable {z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ} (l : IsLocalHom z) (f : Fine S n b (RingHom.ker z))
include l f

abbrev halfArc {w : R} (J : IsJetRing k w) {X Y} (h : ∀ v ∈ DistinguishedWildPrimes D, Link v Y ∧ Ext (R := R) b v (locAt z) X Y) : Arc k D.F (locAt z) where
  isFlaggedDatum₂ := .of l std_zero_F f.ge
  tied := .of f.ge le_rfl rfl f.t
  jt := J
  V v g := sm 0 n (Y v g)
  o := 0
  hom v m := by
    have h := (h v m).2
    refine ⟨by rw [h.hom.one, Summands₂.submatrix_block_one (by omega)], fun g g' => ?_, fun _ _ => h.hom.cont _ _⟩
    rw [h.hom.mul, omul_one_eq_mul, omul_one_eq_mul]
    refine subBlock_mul_of_lower_zero _ _ fun x y => ?_
    have := halfIndex_cases 1 x; have := halfIndex_cases 0 y; have := f.seg.le
    rw [h.low _ _ _ (by omega) (by omega), (Tied.of f.ge le_rfl rfl f.t).c v m, if_neg one_ne_zero, map_zero]
  link v m _ g := congrArg (sm 0 n) ((h v m).1 g)
  res v m g _ _ := (h v m).2.res g _ _
  coc := by simp
  cont _ _ _ _ := .const 0

variable (A : Arc k D.F (locAt z))
theorem fits : A.Fits (Loose S · · z) (Sols S D.F · · z) :=
  ⟨⟨D.K.G, D.K_le_F, space_loose l (space_sols (loc_comp l _) std_zero_K_G f.all), fun _ m => link_base (base_eq_of_carry m) _⟩, space_sols l std_zero_F f.par,
    fun _ _ s => Sols.loose l std_zero_F s⟩

omit l f [IsScal p O] in
theorem bd_first (pos : 0 < k) {w e : R} (h : w ^ (k + 1) = 0) (d : w ^ k ∣ e) : Form.Bd k k ⟨0, !![w, 0; 0, 0], !![e, 0; 0, 0]⟩ ∧ Form.Bd k k ⟨0, !![w, 0; 0, 0], 0⟩ := by
  constructor <;> refine .of_dvd pos (by simp) w h ?_ ?_ <;> simp [Fin.forall_fin_two, d]

theorem exists_pt (pos : 0 < k) : ∃ x : A.Pt A.U (Sols S D.F · · z), x.co = ⟨0, !![A.w, 0; 0, 0], 0⟩ := by
  have ok := (bd_first pos A.jt.pow dvd_rfl).2.ok
  obtain ⟨x, s, -, e⟩ := (space_sols l std_zero_F f.par).lift (R' := Form.base E.κ) (f := A.U.r) (sols_const f.ge) Lo.r_onto (A.isPlLoc le_rfl ok (.inl rfl))
    ((A.loc_map (R' := Form.base E.κ) A.U.r).trans (.trans (congrArg _ (by simp [TwoLegCoordinates.map, ← Matrix.ext_iff, A.jt.r_w])) A.loc_zero))
  exact ⟨⟨_, x, ok, s, e⟩, rfl⟩

end ArtinAllFields.EF.LocalAtP.RealPair
