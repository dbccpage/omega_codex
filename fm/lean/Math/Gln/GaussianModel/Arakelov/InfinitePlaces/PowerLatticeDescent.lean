import Gln.GaussianModel.Arakelov.InfinitePlaces.StabiliserSymmetry
import Gln.GaussianModel.Arakelov.Eigenspaces.DiagonalBlocks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Matrix GaussianFoundations.Laurent Filter Topology GaussianVarieties Setting Ground MulOpposite
open QuaternionForms (VField v)
open Arakelov.Transfer (Ruler Fibre Germ Spare toeplitz toeplitz_mul toeplitz_one branch spread tame rational widen pascal)
open Arakelov.Eigen hiding twist twist_mat
open GaussianVarieties.Transfer (cube)
open RankTwoForms.Planes (Adm)
open Fintype (card)
open scoped GaussianCohomology
variable [Ground] [Plain] [Current.Divisible τ] [Algebra Qbar ℂ] {E ν Λ σ J : Type} [VField E] [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype Λ] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [Fintype J] {ε : ℝ} {U : Ruler} {𝔓 : Current.Infinite τ germs E} (𝕊 : PlaceSymmetryFamily 𝔓 J) (𝔖 : Scene J Λ U)

theorem term_mem (t) (h : Transfer.Allowed U.free t) : (pascal Qbar ν Λ U).Mem fun u => Transfer.value t (U.w u) :=
  fun _ p => ⟨t, h, .of_forall fun _ => (Transfer.gap_self ..).trans_le (mul_nonneg p.le (Nat.cast_nonneg _))⟩

theorem exists_glue {A α : Type} [Ring A] [Fintype α] {p : α → A} (h : CompleteOrthogonalIdempotents p) (d : α → Aˣ) (c : ∀ k l, Commute (p k) (d l)) :
    ∃ w : Aˣ, w = ∑ k, p k * d k ∧ w⁻¹.1 = ∑ k, p k * (d k)⁻¹.1 ∧ ∀ k, SemiconjBy (p k) w (d k) := by
  classical
  have one (d : α → Aˣ) (c : ∀ k l, Commute (p k) (d l)) : (∑ k, p k * d k) * ∑ k, p k * (d k)⁻¹.1 = 1 := by
    simp [Finset.sum_mul_sum, (c ..).symm.mul_mul_mul_comm, h.mul_eq, h.complete]
  exact ⟨⟨_, _, one d c, one (d ·)⁻¹ (c · · |>.units_inv_right)⟩, rfl, rfl, fun k => by simp [SemiconjBy, Finset.mul_sum, ← mul_assoc, h.mul_eq, ← (c k k).eq]⟩

theorem slow_le {I : Type} {n w : I → ℕ} {x : I → ℂ} (h : Slow n w x) (B : ℕ) (pos : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ a, K * n a ≤ B * N → w a ≤ B * N → ‖x a‖ ≤ Real.exp (ε * N) := by
  obtain ⟨S, fin, h⟩ := h
  obtain ⟨D, le⟩ := exists_norm_le fin
  have small (c : ℝ) := (eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const (show 0 < ε / 3 by positivity))
  obtain ⟨k, p, l⟩ := (small (D * B)).exists
  obtain ⟨c, ⟨C, few⟩, cost⟩ := h k p
  filter_upwards [small (D * C * B)] with K ⟨q, m⟩
  filter_upwards [small (D * C)] with N ⟨r, o⟩ a x y
  have exp (c : ℕ) : (c : ℝ) ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  replace x : (n a : ℝ) ≤ B * N / K := (le_div_iff₀' (by positivity)).2 (mod_cast x)
  grw [le _ _ (cost a), few a, y]; push_cast
  grw [exp C, show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]]
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; push_cast
  grw [x, Nat.cast_div_le, ← add_thirds ε, ← add_le_add_three l m o]; exact le_of_eq (by push_cast; field_simp; ring)

namespace PlaceSymmetryFamily

abbrev num (j) := (algebraMap Qbar ℂ).comp (𝕊.gal j : Qbar →+* Qbar)
class Even : Prop where
  norm (j c) : ‖𝕊.num j c‖ = ‖algebraMap Qbar ℂ c‖

variable (E ν) in
abbrev M := ∀ j, Matrix (ν × (Λ → Fin (𝔖.b j))) (ν × (Λ → Fin (𝔖.b j))) Eᵐᵒᵖ

def mat (A : Mats Λ ν U) : M E ν 𝔖 := fun j => (twist 𝔓.real.legs (𝕊.gal j)).mat 𝔖.legs ((𝔖.link j).place Λ ν) ((𝔖.link j).place Λ ν) (A <| 𝔖.link j ·)
def sub (Y : ∀ u, Submodule Qbar (ν × (Λ → Fin (U.w u)) → Qbar)) (j) := value 𝔓 (𝕊.num j) 𝔖.legs ((𝔖.link j).place Λ ν) (Y <| 𝔖.link j ·)
variable (ν) in
def scalar : F →+* M E ν 𝔖 := .pi fun j => ((Matrix.scalar _).comp 𝔓.real.coef).comp (𝕊.act j)
theorem scalar_apply (y j) : 𝕊.scalar ν 𝔖 y j = diagonal fun _ => 𝔓.real.coef (𝕊.act j y) := rfl

def hom : 𝔖.adm ν →+* M E ν 𝔖 := .mk' ⟨⟨(𝕊.mat 𝔖 ·), funext fun _ => by simp [mat, Action.mat, place_one]⟩, fun a b => funext fun j => 
    ((twist 𝔓.real.legs (𝕊.gal j)).mat_mul ((𝔖.link j).place Λ ν) ((𝔖.link j).place Λ ν) ((𝔖.link j).place Λ ν) (a.2 j) (b.2 j)).symm⟩
  fun a b => funext fun j => Action.mat_add _ _ _ (a.2 j) (b.2 j)

variable {𝔖} {A B : Mats Λ ν U}

theorem mat_eq (h : A ∈ 𝔖.adm ν) (j) : 𝕊.mat 𝔖 A j = 𝔓.mat 𝔖.legs ((𝔖.link j).place Λ ν) ((𝔖.link j).place Λ ν) fun i => (A (𝔖.link j i)).map (𝕊.num j) :=
  (twist_mat _ _ _ _ _ (h j)).trans (𝔓.real_mat (entries_map (h j) _))
theorem mat_mul (h : A ∈ 𝔖.adm ν) (k : B ∈ 𝔖.adm ν) : 𝕊.mat 𝔖 A * 𝕊.mat 𝔖 B = 𝕊.mat 𝔖 (A * B) := ((𝕊.hom 𝔖).map_mul ⟨A, h⟩ ⟨B, k⟩).symm
theorem mat_add (h : A ∈ 𝔖.adm ν) (k : B ∈ 𝔖.adm ν) : 𝕊.mat 𝔖 (A + B) = 𝕊.mat 𝔖 A + 𝕊.mat 𝔖 B := (𝕊.hom (ν := ν) 𝔖).map_add ⟨A, h⟩ ⟨B, k⟩
theorem mat_neg (h : A ∈ 𝔖.adm ν) : 𝕊.mat 𝔖 (-A) = -𝕊.mat 𝔖 A := (𝕊.hom (ν := ν) 𝔖).map_neg ⟨A, h⟩
@[simp] theorem mat_one : 𝕊.mat 𝔖 (1 : Mats Λ ν U) = 1 := (𝕊.hom 𝔖).map_one
theorem commute_mat (A : Mats Λ ν U) (y) : Commute (𝕊.scalar ν 𝔖 y) (𝕊.mat 𝔖 A) := by ext1 j; ext; simp [scalar_apply, mat, Action.mat, commute_twist]

theorem le_v_mat (h : A ∈ 𝔖.adm ν) {j p q} {c : ℝ} (l : ∀ᶠ i in τ.𝒰, ∀ x y, ‖𝕊.num j (A (𝔖.link j i) (p.1, x) (q.1, y))‖ ≤ Real.exp (c * τ.N i)) : (-c : ℝ) ≤ v (𝕊.mat 𝔖 A j p q).unop := by
  rw [𝕊.mat_eq h, Current.Infinite.mat, map_apply, transpose_apply, Action.mat, map_apply]; simp only [← transpose_map]
  rw [mat_map, Transfer.mat_exact ((𝔖.link j).place Λ ν) (𝔖.link j).equiv (by simp), Arakelov.Legs.mapRing_eq, map_ofMatrix]
  exact 𝔓.le_v _ fun _ m => atMost_of_le ((l.and m).mono fun _ ⟨l, _, _, e⟩ => by rw [← e, neg_neg]; exact l ..)

theorem sub_im (h : A ∈ 𝔖.adm ν) (idem : A * A = A) (j) : 𝕊.sub 𝔖 (im <| A ·) j = im (𝕊.mat 𝔖 A j) := by
  rw [𝕊.mat_eq h]
  refine le_antisymm (fun x m => ⟨x, ?_⟩) (range_le_value 𝔓 𝔖.legs ((𝔖.link j).place Λ ν) ((𝔖.link j).place Λ ν) (moderate_map (h j) _))
  have := value_congr (𝔓 := 𝔓) (l := 𝔖.legs) (P := (𝔖.link j).place Λ ν) (Q := (𝔖.link j).place Λ ν) (Y := fun i => im (A (𝔖.link j i))) (moderate_map (h j) (𝕊.gal j))
    (moderate_map ((𝔖.adm ν).one_mem j) _) (.of_forall (by rintro _ _ ⟨y, rfl⟩; simp [← Pi.mul_apply, idem])) x m
  rwa [← 𝕊.mat_eq (one_mem _), mat_one, Pi.one_apply, vecMul_one] at this

theorem mat_boole (x : ν) (j) : 𝕊.mat 𝔖 (fun _ => diagonal fun p => if p.1 = x then 1 else 0) j = diagonal fun p => if p.1 = x then 1 else 0 := by
  ext p q
  have one := congr($(𝕊.mat_one (𝔖 := 𝔖) (ν := ν)) j p q)
  have fst (i y) : ((𝔖.link j).equiv (L := Λ) i (p, y)).1 = p.1 := rfl
  simp only [mat, Action.mat, map_apply, Transfer.mat_exact ((𝔖.link j).place Λ ν) (𝔖.link j).equiv (by simp)] at one ⊢
  by_cases h : p.1 = x
  · exact .trans (by congr 2; ext; simp [diagonal_apply, one_apply, fst, h]) (one.trans (by simp [diagonal_apply, one_apply, h]))
  · exact .trans (congrArg _ (.trans (congrArg _ (by ext; simp [diagonal_apply, fst, h])) (map_zero _))) (by simp [diagonal_apply, h])

variable (𝔖 ν) in
structure Base extends Fall 𝕊.emb ν fun j => Λ → Fin (𝔖.b j) where
  scalar_mem (y) : 𝕊.scalar ν 𝔖 y ∈ ops ℱ
  isSub (Y) : (pascal Qbar ν Λ U).Mem Y → IsSub ℱ (𝕊.sub 𝔖 Y)
  β : ℕ+
  width (j) : 𝔖.b j = β * 𝕊.q j

theorem nonempty_base {β : ℕ+} (h : ∀ j, 𝔖.b j = β * 𝕊.q j) : Nonempty (𝕊.Base ν 𝔖) := by
  have plain := 𝔖.plain
  obtain @⟨b, _⟩ := 𝔖
  obtain rfl : b = fun j => (β * 𝕊.q j : ℕ) := funext h
  exact (𝕊.base ν _ _ plain).elim fun 𝔉 k => ⟨𝔉, k.1, k.2, β, h⟩

variable {𝕊} (𝒟 : 𝕊.Base ν 𝔖)

def Base.ring : Subring (Mats Λ ν U) where
  carrier := {A | A ∈ 𝔖.adm ν ∧ 𝕊.mat 𝔖 A ∈ ops 𝒟.ℱ}
  zero_mem' := ⟨zero_mem _, Set.mem_of_eq_of_mem (𝕊.hom 𝔖).map_zero (zero_mem _)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  neg_mem' h := ⟨neg_mem h.1, by rw [𝕊.mat_neg h.1]; exact neg_mem h.2⟩
  add_mem' h k := ⟨add_mem h.1 k.1, by rw [𝕊.mat_add h.1 k.1]; exact add_mem h.2 k.2⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1, 𝕊.mat_mul h.1 k.1 ▸ mul_mem h.2 k.2⟩

theorem Base.idem_mem (h : A ∈ 𝔖.adm ν) (idem : A * A = A) (a : (pascal Qbar ν Λ U).Mem (im <| A ·)) (b : (pascal Qbar ν Λ U).Mem (Eigen.ker <| A ·)) : A ∈ 𝒟.ring := by
  have sq := (𝕊.mat_mul h h).trans (congrArg _ idem)
  have k {K ι : Type} [Ring K] [Fintype ι] [DecidableEq ι] {x : Matrix ι ι K} (e : x * x = x) : (1 - x).vecMulLinear.range = x.vecMulLinear.ker :=
    le_antisymm (by rintro _ ⟨y, rfl⟩; simp [sub_mul, e]) fun y m => ⟨y, by simpa [vecMul_sub] using m⟩
  exact ⟨h, mem_of_idem sq ((𝒟.isSub _ a).of_eq (𝕊.sub_im h idem)) ((𝒟.isSub _ (b.of_eq fun u => (k (congrFun idem u)).symm)).of_eq fun j =>
    (𝕊.sub_im (sub_mem (one_mem _) h) (IsIdempotentElem.one_sub idem) j).trans (by rw [sub_eq_add_neg, 𝕊.mat_add (one_mem _) (neg_mem h), mat_one, 𝕊.mat_neg h, ← sub_eq_add_neg]; exact k (congrFun sq j)))⟩

end PlaceSymmetryFamily

variable {𝕊} [even : 𝕊.Even] {𝔖 : Scene J (Spare ⊕ σ) U} (𝒟 : 𝕊.Base ν 𝔖) (𝔣 : Fibre Qbar σ ν) {g : Germ Qbar σ ν}

theorem basis_mem (mem : g ∈ 𝔣.regular) (k : ℕ) : wide (fun u => toeplitz _ (basis 𝔣 (g ^ (U.w u / k)))) ∈ 𝔖.adm ν := by
  simpa only [← map_mul, Pi.mul_def, toeplitz_mul] using! mul_mem (toeplitz_mem 𝔖 (M := 𝔣.vandermonde.submatrix (Fintype.equivFin ν) id) fun _ _ => 𝔣.exists_inverse.1 ..) (power_mem 𝔖 (𝔣.tame mem) k)

theorem widen_map {w} {A : Matrix (ν × (σ → Fin w)) _ Qbar} {Y Z : Submodule Qbar _} (h : ∀ y ∈ Y, y ᵥ* A ∈ Z) : ∀ y ∈ widen Y, y ᵥ* spread A ∈ widen Z :=
  fun _ m p t => Set.mem_of_eq_of_mem (Transfer.sliced_spread ..) (h _ (m p t))

theorem PlaceSymmetryFamily.sub_map {A B : Mats σ ν U} (a : wide A ∈ 𝔖.adm ν) (b : wide B ∈ 𝔖.adm ν) (one : A * B = 1) (Y : ∀ u, Submodule _ _) (j) :
    𝕊.sub 𝔖 (fun u => widen ((Y u).map (A u).vecMulLinear)) j = (𝕊.sub 𝔖 (widen <| Y ·) j).map (𝕊.mat 𝔖 (wide A) j).vecMulLinear := by
  have k {A : Mats σ ν U} {Y Z : ∀ u, Submodule Qbar _} (a : wide A ∈ 𝔖.adm ν) (h : ∀ u, ∀ y ∈ Y u, y ᵥ* A u ∈ Z u) :
      ∀ x ∈ 𝕊.sub 𝔖 (widen <| Y ·) j, x ᵥ* 𝕊.mat 𝔖 (wide A) j ∈ 𝕊.sub 𝔖 (widen <| Z ·) j := by
    rw [𝕊.mat_eq a]; exact value_map (P := (𝔖.link j).place _ ν) (Q := (𝔖.link j).place _ ν) (moderate_map (a j) _) (.of_forall fun _ => widen_map (h _))
  refine le_antisymm (fun x m => ?_) (Submodule.map_le_iff_le_comap.2 ?_)
  refine ⟨x ᵥ* 𝕊.mat 𝔖 (wide B) j, ?_, ?_⟩
  · exact k (Y := fun u => (Y u).map (A u).vecMulLinear) (Z := Y) b (by rintro _ _ ⟨y, m, rfl⟩; simpa [← Pi.mul_apply, one]) x m
  · simp [← Pi.mul_apply, 𝕊.mat_mul b a, ← map_mul, show B * A = 1 from funext (mul_eq_one_comm.1 <| congrFun one ·)]
  · exact k (Y := Y) (Z := fun u => (Y u).map (A u).vecMulLinear) a fun _ y m => ⟨y, m, rfl⟩

theorem PlaceSymmetryFamily.Base.blocks_mem (mem : g ∈ 𝔣.regular) (unit : IsUnit g) {k K : ℕ} (pK : 0 < K) (N : U → _) : letI M (u) := basis 𝔣 (g ^ (U.w u / k))
    (∀ u, M u * N u = 1) → wide (fun u => toeplitz _ (M u)) ∈ 𝔖.adm ν → wide (fun u => toeplitz _ (N u)) ∈ 𝔖.adm ν → wide (fun u => blocks (N u) K _ * toeplitz _ (M u)) ∈ 𝒟.ring := by
  let M (u) := basis 𝔣 (g ^ (U.w u / k))
  intro (MN : ∀ u, M u * N u = 1) a b
  have NM (u) := mul_eq_one_comm.1 (MN u)
  let A : (Mats σ ν U)ˣ := ⟨fun u => toeplitz _ (N u), fun u => toeplitz _ (M u), funext (by simp [toeplitz_mul, NM, toeplitz_one]), funext (by simp [toeplitz_mul, MN, toeplitz_one])⟩
  let π : ((σ → ℕ) → Qbar) →+* Mats σ ν U := .pi fun _ => (diagonalRingHom ..).comp (.pi fun p => Pi.evalRingHom _ (cellOf K p))
  have lt {w} (p : ν × (σ → Fin w)) (j) : cellOf K p j < K := (cellOf_lt pK ..).2 (by simp [pK.ne'])
  have cells (R : Subring _) (h : ∀ j, ∀ t ≤ K, (fun _ => below K _ j t) ∈ R) (l : σ → Fin K) : π (fun c => if c = (l · |>.1) then 1 else 0) ∈ R := by
    convert (R.comap π).prod_mem (t := .univ) fun j _ => (R.comap π).sub_mem (x := fun c => if c j < l j + 1 then 1 else 0) (y := fun c => if c j < l j then 1 else 0) (h j _ (l j).2) (h j _ (l j).2.le) using 0
    refine iff_of_eq (congrArg (π · ∈ R) (funext fun c => ?_))
    simp only [funext_iff, ← Fintype.prod_boole, Finset.prod_apply]; congr! 1; dsimp; split_ifs <;> first | omega | simp
  have low (j t) : wide (fun _ => below K _ j t) ∈ 𝒟.ring := by
    suffices e : ∀ u, wide (fun _ => below K _ j t) u = Transfer.letter (U.w u) (.rem (ν := ν) (.inr j) (fun _ => 0) (t / K)) from
      𝒟.idem_mem (wide_mem fun _ => .const (Adm.const 1) fun _ _ _ => by rw [below, diagonal_apply]; split_ifs <;> simp) (by rw [← map_mul]; simp +contextual [Pi.mul_def, below])
        ((term_mem (.range _) (Transfer.Letter.allowed (.inr j) 0 (t / K))).of_eq fun u => congrArg im (e u).symm) ((term_mem (.ker _) (Transfer.Letter.allowed (.inr j) 0 (t / K))).of_eq fun u => congrArg Eigen.ker (e u).symm)
    intro u
    refine ext_iff_vecMul.2 fun x => (Transfer.sliced _ _).injective (funext₂ fun p q => ((congrFun (Transfer.sliced_spread ..) q).trans ?_).trans (Transfer.vecMul_zero ..).symm)
    simp [below, vecMul_diagonal, cellOf_lt pK]; rfl
  have moved (j t) (le : t ≤ K) : wide (conj A fun _ => below K _ j t) ∈ 𝒟.ring := by
    have adm : wide (conj A fun _ => below K _ j t) ∈ 𝔖.adm ν := by rw [conj_apply, map_mul, map_mul]; exact mul_mem (mul_mem b (low j t).1) a
    refine 𝒟.idem_mem adm (by rw [← map_mul, ← map_mul]; simp +contextual [Pi.mul_def, below, -conj_apply]) ?_ ?_
    · refine (Transfer.mem_rational.1 (𝔣.cell_mem (U := U) (b := (if · = j then t / K else 1)) (fun _ => by positivity) {()} (fun _ => mem) (fun _ => unit) fun _ =>
        ⟨1 / k, by positivity, ((tendsto_nat_floor_mul_div_atTop (by positivity)).comp U.big).congr fun u => show _ = ((U.w u / k : ℕ) / U.w u : ℝ) by simp [inv_mul_eq_div, Nat.floor_div_eq_div]⟩)).of_eq
        fun u => .trans (congrArg widen ?_) (Transfer.range_spread _).symm
      rw [Finset.prod_singleton, ← im_basis _ _ fun _ => U.part_le (by split_ifs; exacts [div_le_one_of_le₀ (by simpa) (by simp), le_rfl]) u, conj_apply, mul_assoc, Pi.mul_apply, Transfer.range_mul (A.1 u),
        (A.1 u).vecMulLinear.range_eq_top.2 (vecMul_surjective_iff_exists_left_inverse.2 ⟨_, congrFun A.inv_mul u⟩), Submodule.map_top]
      refine congrArg (fun d => im (diagonal d * _)) (funext fun p => if_congr ?_ rfl rfl)
      rw [cellOf_lt pK]; exact ⟨fun h => by simpa using! h j, fun h _ => by split_ifs with e; exacts [e ▸ h, by simp]⟩
    · refine (Transfer.mem_rational.1 (Transfer.high_mem (Pi.single j (t / K)))).of_eq fun u => .trans (congrArg widen (Submodule.ext fun x => ?_)) (Transfer.ker_spread _).symm
      have keep (M : Matrix ν ν _) (x) (h : x ᵥ* below K (U.w u) j t = 0) : x ᵥ* toeplitz _ M ᵥ* below K _ j t = 0 := by rw [vecMul_vecMul, ← below_mul, ← vecMul_vecMul, h, zero_vecMul]
      trans x ᵥ* below K _ j t = 0
      · simp [funext_iff, below, vecMul_diagonal, cellOf_lt pK, Pi.single_apply, Ruler.part, apply_ite Nat.ceil]
        exact forall₂_congr fun _ _ => ⟨fun h => by simpa using h j, fun h _ => by split_ifs with e; exacts [e ▸ h, nofun]⟩
      refine ⟨fun h => show x ᵥ* (toeplitz (U.w u) (N u) * below K (U.w u) j t * toeplitz (U.w u) (M u)) = 0 by rw [← vecMul_vecMul, ← vecMul_vecMul, keep _ _ h, zero_vecMul], fun h => ?_⟩
      simpa [toeplitz_mul, NM, toeplitz_one] using keep (M u) (x ᵥ* toeplitz _ (N u)) (by simpa [A, mul_assoc, toeplitz_mul, MN, toeplitz_one] using congrArg (· ᵥ* toeplitz _ (N u)) (LinearMap.mem_ker.1 h))
  have rat : wide (fun u => blocks (N u) K _ * toeplitz _ (M u)) ∈ 𝒟.ring := by
    convert (𝒟.ring.comap wide).sum_mem (t := .univ) fun l _ => mul_mem (cells _ (fun j t _ => low j t) l) (Subring.mem_comap.1 (cells ((𝒟.ring.comap wide).comap (conj A)) moved l)) using 0
    simp only [conj_apply, ← mul_assoc, ← Finset.sum_mul]
    refine iff_of_eq (congrArg (wide · ∈ 𝒟.ring) (funext fun u => congrArg (· * _) (Matrix.ext fun p q => ?_)))
    rw [Finset.sum_apply, Matrix.sum_apply, Fintype.sum_eq_single (⟨_, lt q ·⟩)] <;> simp [π, blocks, A]
    exact fun _ ne h => (ne (by simp [h])).elim
  exact rat

set_option maxHeartbeats 500000 in
theorem PlaceSymmetryFamily.Base.exists_lattice (mem : g ∈ 𝔣.regular) (unit : IsUnit g) (k : ℕ) (e : GaussianFoundations.Site ↪ GaussianFoundations.Site) (pos : 0 < ε) :
    ∃ d A : (PlaceSymmetryFamily.M E ν 𝔖)ˣ, A = 𝕊.mat 𝔖 (wide fun u => toeplitz _ (basis 𝔣 (g ^ (U.w u / k)))) ∧ (d * A).1 ∈ ops 𝒟.ℱ ∧
      (∃ B, wide B ∈ 𝔖.adm ν ∧ (fun u => toeplitz _ (basis 𝔣 (g ^ (U.w u / k))) : Mats σ ν U) * B = 1) ∧
      (∀ y, Lies (Set.range e)ᶜ y → Commute (𝕊.scalar ν 𝔖 y) d) ∧ ∀ j p q, (-(𝕊.q j * (3 * ε)) : ℝ) ≤ v (d.1 j p q).unop ⊓ v (d⁻¹.1 j p q).unop := by
  obtain ⟨V, W, hW, one⟩ := 𝔣.exists_inverse
  obtain ⟨g', inv⟩ := unit.exists_right_inv
  let M (u) := basis 𝔣 (g ^ (U.w u / k))
  let N (u) := diagonal (branch · (g' ^ (U.w u / k))) * W.submatrix id (Fintype.equivFin ν)
  have MN (u) : M u * N u = 1 := by rw [← Matrix.mul_assoc, basis_mul, ← mul_pow, inv]; simp [basis, ← submatrix_mul _ _ _ _ _ Function.bijective_id, one]
  have NM (u) := mul_eq_one_comm.1 (MN u)
  have a : wide (fun u => toeplitz _ (M u)) ∈ 𝔖.adm ν := by
    simpa only [← map_mul, Pi.mul_def, toeplitz_mul] using! mul_mem (toeplitz_mem 𝔖 (M := 𝔣.vandermonde.submatrix (Fintype.equivFin ν) id) fun _ _ => V ..) (power_mem 𝔖 (𝔣.tame mem) k)
  have b : wide (fun u => toeplitz _ (N u)) ∈ 𝔖.adm ν := by
    simpa only [← map_mul, Pi.mul_def, toeplitz_mul] using! mul_mem (power_mem 𝔖 (𝔣.tame (𝔣.inv_mem mem inv)) k) (toeplitz_mem 𝔖 (M := W.submatrix id (Fintype.equivFin ν)) fun _ _ => hW ..)
  have adm {M : U → _} (h : wide (fun u => toeplitz _ (M u)) ∈ 𝔖.adm ν) (K) : wide (fun u => blocks (M u) K _) ∈ 𝔖.adm ν := fun j => (h j).mono fun _ p q => by
    simp only [wide_apply, spread, submatrix_apply, kroneckerMap_apply, blocks, of_apply]; split_ifs; exacts [.inr ⟨p, q, rfl⟩, .inl (by simp)]
  let s (g : Germ Qbar σ ν) (x) := Real.log ‖algebraMap Qbar ℂ (g.constantCoeff x)‖ * (𝒟.β / k)
  have bound {g f x} (m : g ∈ 𝔣.regular) (unit : IsUnit g) (t : f ∈ tame Qbar σ) (j) : ∀ᶠ K in atTop, ∀ {M : U → _} p q, wide (fun u => toeplitz _ (M u)) ∈ 𝔖.adm ν →
      (∀ u, M u p.1 q.1 = f * branch x (g ^ (U.w u / k))) → (-(𝕊.q j * (s g x + ε) + 𝕊.q j * ε) : ℝ) ≤ v (𝕊.mat 𝔖 (wide fun u => blocks (M u) K _) j p q).unop := by
    have ne := (Pi.isUnit_iff.1 (unit.map MvPowerSeries.constantCoeff) x).ne_zero
    have slow := slow_coeff t ((tame ..).mul_mem (Transfer.IsTame.map (𝔣.tame m) (Pi.evalRingHom _ x)) (Transfer.isTame_monomial 0 (g.constantCoeff x)⁻¹)) (by simp [ne])
    refine (slow_le (ε := 𝕊.q j * ε) (slow.map (𝕊.num j)) ((card σ + 1) * 𝔖.b j) (by positivity)).mono fun K h M p q m e => 𝕊.le_v_mat (adm m K) ?_
    filter_upwards [τ.tendsto_N.eventually h, (((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 𝔖.b j / k) (by positivity)).comp (tendsto_natCast_atTop_atTop.comp τ.tendsto_N)).const_mul
      (Real.log ‖algebraMap Qbar ℂ (g.constantCoeff x)‖)).eventually_le_const (u := 𝕊.q j * (s g x + ε)) (lt_of_eq_of_lt (b := 𝕊.q j * s g x) (by simp [s, 𝒟.width]; ring) (by simpa))] with i h l y z
    rw [wide_apply, spread, submatrix_apply, kroneckerMap_apply, one_apply, blocks, of_apply, toeplitz_apply]; erw [e]
    generalize Transfer.spareSplitEquiv _ (p.1, y) = y, Transfer.spareSplitEquiv _ (q.1, z) = z
    split_ifs with _ same le <;> try (simp [Real.exp_nonneg]; done)
    simp only [mul_assoc _ (𝔖.b j), ← (𝔖.link j).eq] at h
    rw [add_mul, Real.exp_add]
    refine le_trans (congrArg _ ?_).le (norm_mul_le_of_le (a₁ := 𝕊.num j (g.constantCoeff x) ^ (U.w (𝔖.link j i) / k)) ?_ (h (cube _ z.2.2 - cube _ y.2.2, U.w (𝔖.link j i) / k) ?_
      ((Nat.div_le_self ..).trans (Nat.le_mul_of_pos_left _ (by simp)))))
    · rw [← map_pow (𝕊.num j), ← map_mul (𝕊.num j)]; congr 1
      simp [mul_pow, ← mul_assoc f, ← map_pow MvPowerSeries.C, -map_pow, map_pow (branch _), mul_left_comm (_ ^ _), ne]; rfl
    · rw [norm_pow, even.norm, ← Real.rpow_natCast, Real.rpow_def_of_pos (by simpa)]
      grw [← l]; simp [mul_assoc, (τ.N_pos i).ne', (𝔖.link j).eq, div_mul_eq_mul_div, ← Nat.floor_div_eq_div (K := ℝ)]
    rw [Finsupp.degree_eq_sum, Finset.mul_sum, add_one_mul]
    refine le_add_right (Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_)
    have a := Nat.lt_div_mul_add (a := K * z.2.2 t) (z.2.2 t).pos; have b := Nat.div_mul_le_self (K * y.2.2 t) (U.w (𝔖.link j i))
    rw [show _ / _ = _ / _ from congrFun same t] at b; simp [Nat.mul_sub]; omega
  obtain ⟨K, pK, small⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun j => eventually_all.2 fun x => eventually_all.2 fun y =>
    (bound (x := x) mem unit (V y x) j).and (bound (x := x) (𝔣.inv_mem mem inv) (.of_mul_eq_one_right _ inv) (hW x y) j)).exists
  choose y lies within using fun x => 𝕊.scale (lt_add_of_pos_right (-s g x) pos) e
  have inverse (x) : s g' x = -s g x := by simp [s, eq_inv_of_mul_eq_one_right (a := g.constantCoeff x) (b := g'.constantCoeff x) (by simpa using congr(($inv).constantCoeff x))]
  let Θ : (PlaceSymmetryFamily.M E ν 𝔖)ˣ := ⟨fun j => diagonal fun p => 𝔓.real.coef (𝕊.act j (y p.1)), fun j => diagonal fun p => op (Ring.inverse (𝔓.real.coef (𝕊.act j (y p.1))).unop),
    funext fun j => by simp [← diagonal_one, ← unop_inj, Ring.inverse_mul_cancel _ (within _ j).unit], funext fun j => by simp [← diagonal_one, ← unop_inj, Ring.mul_inverse_cancel _ (within _ j).unit]⟩
  refine ⟨Θ * ⟨𝕊.mat 𝔖 (wide fun u => blocks (N u) K _), 𝕊.mat 𝔖 (wide fun u => blocks (M u) K _), ?_, ?_⟩, ⟨_, 𝕊.mat 𝔖 (wide fun u => toeplitz _ (N u)), (𝕊.mat_mul a b).trans ?_, (𝕊.mat_mul b a).trans ?_⟩,
    rfl, ?_, ⟨_, b, funext fun u => (by simpa [toeplitz_mul, toeplitz_one] using congrArg (toeplitz (U.w u)) <| MN u)⟩, fun x l => .mul_right (funext fun j => ?_) (𝕊.commute_mat ..), fun j p q => le_inf ?_ ?_⟩
  iterate 4 simp only [𝕊.mat_mul, adm a, adm b, ← map_mul]; simp [Pi.mul_def, blocks_mul, toeplitz_mul, MN, NM, blocks_one, toeplitz_one, ← Pi.one_def]
  · have := (𝒟.blocks_mem 𝔣 mem unit pK N MN a b).2
    rw [mul_assoc, Units.val_mul, Units.val_mul, Units.val_mk, Units.val_mk, 𝕊.mat_mul (adm b K) a, ← map_mul, Pi.mul_def (fun u => blocks (N u) K _)]
    refine Subring.mul_mem _ ?_ this; clear this
    have e (x : ν) (w) : Transfer.letter w (of fun a b => .inr (if a = x ∧ b = x then 1 else 0)) = diagonal fun p : ν × (Spare ⊕ σ → _) => if p.1 = x then (1 : Qbar) else 0 := by
      ext; simp only [Transfer.letter, comp_apply, map_apply, of_apply, Sum.elim_inr, Matrix.smul_apply, one_apply, diagonal_apply, Prod.ext_iff, smul_eq_mul]; grind
    have adm (x) : (fun u => Transfer.letter (U.w u) (of fun a b => .inr (if a = x ∧ b = x then 1 else 0))) ∈ 𝔖.adm ν := fun j => ((𝔖.link j).generic 𝔓.real 𝔖.legs).adm _
    have allowed (x : ν) (a b) (c : Qbar) (h : (Sum.inr (if a = x ∧ b = x then 1 else 0) : (Spare ⊕ σ) × Qbar × ℝ ⊕ _) = .inr c) : U.free ∨ c = 0 ∨ c = 1 := by clear * - h; grind
    have one (x) := (𝒟.idem_mem (adm x) (by simp +contextual [Pi.mul_def, e]) (term_mem (.range _) (allowed x)) (term_mem (.ker _) (allowed x))).2
    simp only [e] at one
    refine Set.mem_of_eq_of_mem ?_ ((ops 𝒟.ℱ).sum_mem (t := .univ) fun x _ => mul_mem (𝒟.scalar_mem (y x)) (one x))
    ext j p q; simp [𝕊.mat_boole, Θ, PlaceSymmetryFamily.scalar_apply, Matrix.sum_apply, diagonal_apply]
  · simp [Θ, PlaceSymmetryFamily.scalar_apply, ← map_mul, (Apart.commute ⟨_, lies _, l⟩).eq]
  · simp only [Units.val_mul, Pi.mul_apply, Θ, diagonal_mul]; exact le_v_times ((small j p.1 _).2 p q b fun _ => (diagonal_mul ..).trans (mul_comm ..)) (within _ j).le (by rw [inverse]; nlinarith [show (0 : ℝ) < 𝕊.q j by simp])
  · simp only [_root_.mul_inv_rev, Units.val_mul, Pi.mul_apply, Θ, Units.inv_mk, mul_diagonal]; exact le_v_times (within _ j).inv ((small j q.1 _).1 p q a fun _ => mul_diagonal ..)

variable {α : Type} [Fintype α] [DecidableEq α]

def Towers (S : Set GaussianFoundations.Site) (t : α → R) : Prop := (∀ a, Lies S (t a)) ∧ ∀ H : ℕ, ∃ p : (α → Fin (H + 1)) → R, CompleteOrthogonalIdempotents p ∧ (∀ k, Lies S (p k)) ∧
  ∀ a, (∀ k, p (k + Pi.single a 1) * t a = t a * p k) ∧ ‖∑ k with k a = 0, p k‖ ≤ 1 / (H + 1)

include 𝒟 in
theorem PlaceSymmetryFamily.Base.exists_fall {g : α → Germ Qbar σ ν} (mem : ∀ a, g a ∈ 𝔣.regular) (unit : ∀ a, IsUnit (g a)) (Q : ℕ) {e : GaussianFoundations.Site ↪ GaussianFoundations.Site} {S t} (tower : Towers S (t : α → R))
    (off : S ⊆ (Set.range e)ᶜ) : ∃ 𝔉 : Fall 𝕊.emb ν fun j => Spare ⊕ σ → Fin (𝔖.b j), (∀ y, Lies (S ∪ .range e)ᶜ y → 𝕊.scalar ν 𝔖 y ∈ ops 𝔉.ℱ) ∧
      (∀ a T, wide T ∈ 𝔖.adm ν → (∀ u z, T u * toeplitz _ (basis 𝔣 z) = toeplitz _ (basis 𝔣 (z * g a ^ (U.w u / Q)))) → 𝕊.mat 𝔖 (wide T) * 𝕊.scalar ν 𝔖 (germs.const (t a)) ∈ ops 𝔉.ℱ) ∧
        ∀ Y : ∀ u, Submodule _ _, (∀ z ∈ 𝔣.regular, IsUnit z → (rational Qbar σ ν U).Mem fun u => (Y u).map (toeplitz _ (basis 𝔣 (z ^ (U.w u / Q)))).vecMulLinear) →
          IsSub 𝔉.ℱ (𝕊.sub 𝔖 (widen <| Y ·)) := by
  choose p all lies step using tower.2
  choose d A eq ops back comm small using fun (H : ℕ) (k : α → Fin (H + 1)) =>
    𝒟.exists_lattice 𝔣 (prod_mem (t := .univ) fun a _ => pow_mem (mem a) (k a)) (.prod_univ_iff.2 (unit · |>.pow _)) Q e (Nat.one_div_pos_of_nat (n := H))
  obtain ⟨c, hc⟩ : ∃ c : R →+* PlaceSymmetryFamily.M E ν 𝔖, ∀ x, 𝕊.scalar ν 𝔖 (germs.const x) = c x := ⟨(𝕊.scalar ν 𝔖).comp germs.const, fun _ => rfl⟩
  have diag (x j) : c x j = diagonal fun _ => 𝔓.real.coef (germs.const x) := by rw [← hc, PlaceSymmetryFamily.scalar_apply, 𝕊.const]
  have still {x} (l : Lies S x) (H k) : Commute (c x) (d H k) := hc x ▸ comm H k _ (germs.const.lies_iff.2 (l.mono off))
  have level (x) := hc x ▸ 𝒟.scalar_mem (germs.const x)
  have sum (H) : ∑ k, c (p H k) = 1 := ((all H).map c).complete
  choose w val inv semi using fun H => exists_glue ((all H).map c) (d H) fun k => still (lies H k) H
  have tiny {ε : ℝ} (p : 0 < ε) (C : ℝ) := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).eventually_le_const (u := ε) (by simpa)
  have := 𝒟.neBot
  refine ⟨⟨atTop.bind fun H => 𝒟.ℱ.map (turn (w H)), ⟨fun h => (eventually_bind.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ => eventually_const.1⟩, fun ε pos => eventually_bind.2 ?_⟩,
    fun y l ε pos => eventually_bind.2 (.of_forall fun H => ?_), fun a T adm next ε pos => eventually_bind.2 ?_, fun Y rat ε pos => eventually_bind.2 (.of_forall fun H =>
      isSub_turn (sum H) (semi H) (fun _ => level _) (ops H) (fun k j => ?_) (fun k => ?_) ε pos)⟩
  · filter_upwards [eventually_all.2 fun j => tiny (half_pos pos) (𝕊.q j * 3)] with H l
    have near {j} {x : _ → PlaceSymmetryFamily.M E ν 𝔖} (h : ∀ k a b, (-(𝕊.q j * (3 * (1 / (H + 1)))) : ℝ) ≤ v (x k j a b).unop) : Near (ε / 2) ((∑ k, (c ∘ p H) k * x k) j) :=
      .mono (.of_le (by positivity) fun a b => by
        simp only [Finset.sum_apply, Matrix.sum_apply, Finset.unop_sum, Pi.mul_apply, Function.comp, diag, diagonal_mul]
        exact QuaternionForms.le_v_sum fun k _ => le_v_times (t := 0) (h k a b) (𝔓.const _) (add_zero _).ge) ((mul_assoc ..).ge.trans (l j))
    refine eventually_map.2 ((𝒟.near _ (half_pos pos)).mono fun r h j => (h j).elim fun X h => ⟨.map (Pi.evalMonoidHom _ j) (w H)⁻¹ * X, ?_, ?_, fun y => ?_⟩)
    · exact add_halves ε ▸ (inv H ▸ near fun k a b => (le_inf_iff.1 (small H k j a b)).2 : Near _ ((w H)⁻¹.1 j)).mul h.1
    · exact add_halves ε ▸ h.2.1.mul (val H ▸ near fun k a b => (le_inf_iff.1 (small H k j a b)).1 : Near _ ((w H).1 j))
    exact .trans (SemiconjBy.mul_left (Units.mk_semiconjBy _ _) (h.2.2 y).symm).symm rfl
  · refine (𝒟.scalar_mem y ε pos).mono fun r => .imp fun x h j => ?_
    have : Commute (𝕊.scalar ν 𝔖 y) (w H) := val H ▸ .sum_right _ _ _ fun k _ =>
      .mul_right (hc _ ▸ (Apart.commute ⟨S, germs.const.lies_iff.2 (lies H k), l.mono (by simp)⟩).symm.map _ : Commute _ (c _)) (comm H k y (l.mono (by simp)))
    grw [turn_apply, ← (w H).inv_mul_cancel_left (𝕊.scalar ν 𝔖 y), ← this.eq, ← mul_assoc, Pi.mul_apply, Pi.mul_apply, ← sub_mul, ← mul_sub, GaussianCohomology.mrank_mul_le_left, GaussianCohomology.mrank_mul_le_right, h j]
  · filter_upwards [eventually_all.2 fun j => tiny (half_pos pos) (card (ν × (Spare ⊕ σ → Fin (𝔖.b j))))] with H l
    refine (eventually_turn (T := 𝕊.mat 𝔖 (wide T)) (sum H) (semi H) (fun _ => level _) (ops H) (level (t a)) (fun k => ⟨hc _ ▸ 𝕊.commute_mat .., still (tower.1 a) H k⟩)
      (s := {k | k a = 0}) ((add_right_surjective (Pi.single a 1)).forall.2 fun k ne => ⟨k, by simp only [← map_mul, step], ?_⟩) (half_pos pos)).mono fun r => .imp fun y h j => ?_
    · rw [eq, eq, 𝕊.mat_mul adm (basis_mem 𝔣 (prod_mem fun a _ => pow_mem (mem a) _) Q), ← map_mul]
      simp only [Pi.mul_def, next, ← mul_pow]; rw [← Fintype.prod_pi_mulSingle' a (g a), ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun b _ => ?_]
      obtain rfl | n := eq_or_ne b a; swap; simp [n]
      simp [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 fun h : k b = _ => by simp [h] at ne), pow_succ]
    grw [hc, h j, ← map_sum, diag, GaussianCohomology.mrank_diagonal, GaussianCohomology.Neumann.norm_map, GaussianCohomology.Neumann.norm_map, (step H a).2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, l j, add_halves]
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x ᵥ* c (p H k) j, by simp only [vecMulLinear_apply, vecMul_vecMul]; congr 1; ext; simpa [diag, ← unop_inj] using! (𝔓.commute ..).eq⟩
  have m := prod_mem (t := .univ) fun a _ => pow_mem (mem a) (k a); have u := IsUnit.prod_univ_iff.2 fun a => (unit a).pow (k a)
  obtain ⟨B, adm, one⟩ := back H k
  exact (𝒟.isSub _ (Transfer.mem_rational.1 (rat _ m u))).of_eq fun j => eq H k ▸ 𝕊.sub_map (basis_mem 𝔣 m Q) adm one Y j

end Arakelov.Arch
