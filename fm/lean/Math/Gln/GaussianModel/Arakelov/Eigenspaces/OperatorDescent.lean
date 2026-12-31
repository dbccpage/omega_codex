import Gln.GaussianModel.Arakelov.Transfer.CellValues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter
open Arakelov.Transfer (gap size sizes gap_comm gap_self gap_of_le range_eq_ker range_mul)
open GaussianVarieties.Transfer (Term)
variable {𝔽 F J α ι : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [Ring F] [Norm F] [Neumann F] [Fintype ι] [DecidableEq ι]

section
variable {M N : Type} [AddCommGroup M] [Module 𝔽 M] [FinDim 𝔽 M] [AddCommGroup N] [Module 𝔽 N] [FinDim 𝔽 N] (Y Z : Submodule 𝔽 M) (f g : M →ₗ[𝔽] N)

theorem gap_map : gap size (Y.map f) (Z.map g) ≤ gap size Y Z + 2 * linearMapRealRank (f - g) := by
  refine (sizes.triangle _ (Z.map f) _).trans (add_le_add ?_ ?_) <;> unfold gap
  · rw [← Submodule.map_sup]
    linarith [realModuleDim_inf_ker_add_map f Y, realModuleDim_inf_ker_add_map f Z, realModuleDim_inf_ker_add_map f (Y ⊔ Z),
      sizes.mono (inf_le_inf_right f.ker (le_sup_left (a := Y) (b := Z))), sizes.mono (inf_le_inf_right f.ker (le_sup_right (a := Y) (b := Z)))]
  have k (f g : M →ₗ[𝔽] N) : size (Z.map f ⊔ Z.map g) ≤ size (Z.map g) + linearMapRealRank (f - g) := (le_add_of_nonneg_right realModuleDim_nonneg).trans <| sizes.le
    (sup_le (by rintro _ ⟨x, m, rfl⟩; exact Submodule.mem_sup.2 ⟨_, ⟨x, m, rfl⟩, _, ⟨x, rfl⟩, by simp⟩) le_sup_left) le_rfl
  have := k g f; rw [sup_comm, ← neg_sub, linearMapRealRank_neg] at this; linarith [k f g]

theorem gap_ker : gap size f.ker g.ker ≤ 2 * linearMapRealRank (f - g) := by
  have k (Y : Submodule 𝔽 M) (l : Y ⊓ (f - g).ker ≤ f.ker ⊓ g.ker) : size Y ≤ size (f.ker ⊓ g.ker) + linearMapRealRank (f - g) :=
    (realModuleDim_inf_ker_add_map (f - g) Y).ge.trans (add_le_add (sizes.mono l) (sizes.mono LinearMap.map_le_range))
  unfold gap; linarith [sizes.add f.ker g.ker, k f.ker fun _ => by simp +contextual, k g.ker fun _ => by simp +contextual]
end

abbrev im (x : Matrix ι ι 𝔽) := x.vecMulLinear.range
abbrev ker (x : Matrix ι ι 𝔽) := x.vecMulLinear.ker

def inner (y : F) : F := (Neumann.regular y).choose

section
variable (r : F →+* Matrix ι ι 𝔽) (y z : F)

theorem inner_spec : r y * r (inner y) * r y = r y := by rw [← map_mul, ← map_mul]; exact congrArg r (Neumann.regular y).choose_spec
theorem ker_inner : ker (r (1 - inner y * y)) = im (r y) := by rw [map_sub, map_one, map_mul]; exact range_eq_ker (inner_spec r y)
theorem im_inner : im (r (1 - y * inner y)) = ker (r y) := le_antisymm (by rintro _ ⟨x, rfl⟩; simp [sub_mul, inner_spec])
  fun x (m : x ᵥ* _ = 0) => ⟨x, by simp [vecMul_sub, ← vecMul_vecMul, m]⟩

theorem exists_join : ∃ a b, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : F →+* Matrix ι ι 𝔽), ker (r (1 - (a * y + b * z))) = im (r y) ⊔ im (r z) := by
  let e := 1 - inner z * z
  refine ⟨e * inner (y * e), (1 - e * inner (y * e) * y) * inner z, fun r => ?_⟩
  rw [← ker_inner r z, ← Submodule.comap_map_eq, ← range_mul, ← map_mul, ← im, ← ker_inner, ← LinearMap.ker_comp, ← vecMulLinear_mul, ← map_mul]
  unfold ker e; congr 3; noncomm_ring
end

variable {κ : J → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] (ℱ : Filter (∀ j, F →+* Matrix (κ j) (κ j) 𝔽))

def IsOp (x : ∀ j, Matrix (κ j) (κ j) 𝔽) : Prop := ∀ ε > 0, ∀ᶠ r in ℱ, ∃ y, ∀ j, mrank (x j - r j y) ≤ ε
def IsSub (Y : ∀ j, Submodule 𝔽 (κ j → 𝔽)) : Prop := ∀ ε > 0, ∀ᶠ r in ℱ, ∃ y, ∀ j, gap size (Y j) (im (r j y)) ≤ ε

def ops : Subring (∀ j, Matrix (κ j) (κ j) 𝔽) where
  carrier := {x | IsOp ℱ x}
  zero_mem' _ p := .of_forall fun _ => ⟨0, by simp [p.le]⟩
  one_mem' _ p := .of_forall fun _ => ⟨1, by simp [p.le]⟩
  neg_mem' h ε p := (h ε p).mono fun _ ⟨y, h⟩ => ⟨-y, fun j => by rw [map_neg, Pi.neg_apply, ← neg_sub', mrank_neg]; exact h j⟩
  add_mem' h k ε p := ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ ⟨⟨y, h⟩, z, k⟩ => ⟨y + z, fun j => by
    grw [map_add, Pi.add_apply, add_sub_add_comm, mrank_add_le, h, k, add_halves]⟩
  mul_mem' {a b} h k ε p := ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun r ⟨⟨y, h⟩, z, k⟩ => ⟨y * z, fun j => by
    grw [map_mul, Pi.mul_apply, ← sub_add_sub_cancel _ (r j y * b j), ← sub_mul, ← mul_sub, mrank_add_le, mrank_mul_le_left (_ - _), mrank_mul_le_right, h, k, add_halves]⟩

variable {ℱ} {x a b a' b' : ∀ j, Matrix (κ j) (κ j) 𝔽} {Y Z : ∀ j, Submodule 𝔽 (κ j → 𝔽)}

theorem map_map (Y : Submodule 𝔽 (ι → 𝔽)) (x y : Matrix ι ι 𝔽) : (Y.map x.vecMulLinear).map y.vecMulLinear = Y.map (x * y).vecMulLinear := by ext; simp
theorem gap_conj (Y) {x y u : Matrix ι ι 𝔽} (h : x * u = 1) : gap size (.map x.vecMulLinear Y) (im (u * y * x)) ≤ gap size Y (im y) := by
  grw [im, range_mul, range_mul, LinearMap.range_eq_top.2 (vecMul_surjective_iff_exists_left_inverse.2 ⟨_, h⟩), Submodule.map_top, gap_map]; simp
theorem lrank_sub (x y : Matrix ι ι 𝔽) : linearMapRealRank (x.vecMulLinear - y.vecMulLinear) = mrank (x - y) := congrArg linearMapRealRank (LinearMap.ext fun _ => (vecMul_sub ..).symm)

namespace IsSub
theorem of_eq (h : IsSub ℱ Y) (e : ∀ j, Y j = Z j) : IsSub ℱ Z := funext e ▸ h

theorem limit (h : ∀ ε > 0, ∃ Z, IsSub ℱ Z ∧ ∀ j, gap size (Y j) (Z j) ≤ ε) : IsSub ℱ Y := fun ε p => have ⟨Z, h, k⟩ := h _ (half_pos p)
  (h _ (half_pos p)).mono fun _ => .imp fun _ h j => by grw [sizes.triangle _ (Z j), k, h, add_halves]

protected theorem ker (h : x ∈ ops ℱ) : IsSub ℱ (ker <| x ·) := fun ε p => (h _ (half_pos p)).mono fun _ ⟨y, h⟩ => ⟨1 - y * inner y, fun j => by
  grw [im_inner, gap_ker, lrank_sub, h]; linarith⟩

theorem top : IsSub ℱ fun _ => ⊤ := (IsSub.ker (zero_mem _)).of_eq fun _ => by ext; simp

theorem map (h : IsSub ℱ Y) (k : x ∈ ops ℱ) : IsSub ℱ fun j => (Y j).map (x j).vecMulLinear := fun ε p =>
  ((h (ε / 3) (by positivity)).and (k (ε / 3) (by positivity))).mono fun _ ⟨⟨y, h⟩, z, k⟩ => ⟨y * z, fun j => by
    grw [map_mul, im, range_mul, gap_map, lrank_sub, h, k]; linarith⟩

protected theorem im (h : x ∈ ops ℱ) : IsSub ℱ (im <| x ·) := (top.map h).of_eq fun _ => Submodule.map_top _
theorem bot : IsSub ℱ fun _ => ⊥ := (IsSub.ker (one_mem _)).of_eq fun _ => by ext; simp

theorem sup (h : IsSub ℱ Y) (k : IsSub ℱ Z) : IsSub ℱ fun j => Y j ⊔ Z j := fun ε p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun r ⟨⟨y, h⟩, z, k⟩ => by
  obtain ⟨a, b, e⟩ := exists_join (𝔽 := 𝔽) y z
  generalize 1 - (a * y + b * z) = c at e
  exact ⟨1 - c * inner c, fun j => by grw [im_inner, e, sizes.sup, h, k, add_halves]⟩

theorem inf (h : IsSub ℱ Y) (k : IsSub ℱ Z) : IsSub ℱ fun j => Y j ⊓ Z j := fun ε p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun r ⟨⟨y, h⟩, z, k⟩ => by
  simp only [← ker_inner _ z] at k; generalize 1 - inner z * z = z at k
  exact ⟨(1 - y * z * inner (y * z)) * y, fun j => by
    grw [map_mul, im, range_mul, ← im, im_inner, map_mul, ker, vecMulLinear_mul, LinearMap.ker_comp, Submodule.map_comap_eq, sizes.inf, h, k, add_halves]⟩

theorem iSup [Finite α] {Y : α → ∀ j, Submodule 𝔽 (κ j → 𝔽)} (h : ∀ a, IsSub ℱ (Y a)) : IsSub ℱ fun j => ⨆ a, Y a j := by
  simpa [← iSup_apply] using SupClosed.iSup_mem (s := {Y | IsSub ℱ Y}) (fun _ a _ b => sup a b) bot h

theorem term {x : α → ∀ j, Matrix (κ j) (κ j) 𝔽} (h : ∀ a, x a ∈ ops ℱ) : ∀ t : Term α, IsSub ℱ fun j => t.eval fun a => (x a j).vecMulLinear
  | .top => top
  | .bot => bot
  | .ker a => .ker (h a)
  | .range a => .im (h a)
  | .sup s t => (term h s).sup (term h t)
  | .inf s t => (term h s).inf (term h t)
end IsSub

theorem mem_of_solves (h : IsSub ℱ Y) (k : IsSub ℱ Z) (ha : a ∈ ops ℱ) (hb : b ∈ ops ℱ) (ha' : a' ∈ ops ℱ) (hb' : b' ∈ ops ℱ)
    (all : ∀ j, (Y j).map (a j).vecMulLinear ⊔ (Z j).map (a' j).vecMulLinear = ⊤) (e : ∀ j, Y j ≤ ker ((a * x - b) j)) (e' : ∀ j, Z j ≤ ker ((a' * x - b') j)) : x ∈ ops ℱ := by
  intro ε p
  have p : 0 < ε / 12 := by positivity
  have half {Y a b} (h : IsSub ℱ Y) (ha : a ∈ ops ℱ) (hb : b ∈ ops ℱ) (e : ∀ j, Y j ≤ ker ((a * x - b) j)) :
      ∀ᶠ r in ℱ, ∃ y z, ∀ j, gap size ((Y j).map (a j).vecMulLinear) (im (r j y)) ≤ ε / 4 ∧ mrank (r j y * x j - r j z) ≤ ε / 4 := by
    filter_upwards [h _ p, ha _ p, hb _ p] with r ⟨y, h⟩ ⟨s, ha⟩ ⟨t, hb⟩
    refine ⟨y * s, y * t, fun j => ⟨by grw [map_mul, im, range_mul, gap_map, lrank_sub, h, ha]; linarith, ?_⟩⟩
    have := gap_map (Y j) (im (r j y)) ((a * x - b) j).vecMulLinear ((a * x - b) j).vecMulLinear
    rw [LinearMap.le_ker_iff_map.1 (e j), gap_of_le bot_le, ← range_mul] at this
    replace : mrank (r j y * (a * x - b) j) ≤ ε / 12 := le_trans (by simpa using! this) (h j)
    grw [show r j (y * s) * x j - r j (y * t) = r j y * (a * x - b) j + r j y * (b j - r j t - (a j - r j s) * x j) by simp; noncomm_ring,
      mrank_add_le, this, mrank_mul_le_right, mrank_sub_le, mrank_mul_le_left, ha, hb]; linarith
  filter_upwards [half h ha hb e, half k ha' hb' e'] with r ⟨y, s, h⟩ ⟨z, t, k⟩
  obtain ⟨c, d, join⟩ := exists_join (𝔽 := 𝔽) y z
  refine ⟨c * s + d * t, fun j => ?_⟩
  have := (sizes.sup ..).trans (add_le_add (h j).1 (k j).1)
  rw [all, ← join, gap_comm, gap_of_le le_top, size, realModuleDim_top, ← realDim_ker_add_lrank (r j (1 - (c * y + d * z))).vecMulLinear, add_sub_cancel_left, ← mrank] at this
  grw [show x j - r j (c * s + d * t) = r j (1 - (c * y + d * z)) * x j + (r j c * (r j y * x j - r j s) + r j d * (r j z * x j - r j t)) by simp; noncomm_ring,
    mrank_add_le, mrank_mul_le_left, this, mrank_add_le, mrank_mul_le_right, mrank_mul_le_right, (h j).2, (k j).2]; linarith

theorem inv_mem {u : (∀ j, Matrix (κ j) (κ j) 𝔽)ˣ} (h : u.1 ∈ ops ℱ) : u⁻¹.1 ∈ ops ℱ := mem_of_solves .top .bot h (one_mem _) h h
  (fun j => eq_top_iff.2 fun v _ => Submodule.mem_sup_left ⟨v ᵥ* u⁻¹.1 j, trivial, by simpa using congr(v ᵥ* $u.inv_mul j)⟩) (fun _ _ => by simp) (by simp)

theorem mem_of_inverse (ha : a ∈ ops ℱ) (l : a * x ∈ ops ℱ) (r : x * a ∈ ops ℱ) (e : x * a * x = x) : x ∈ ops ℱ :=
  mem_of_solves .top .top ha l (sub_mem (one_mem _) r) (zero_mem _) (fun j => eq_top_iff.2 fun v _ =>
    Submodule.mem_sup.2 ⟨_, ⟨v ᵥ* x j, trivial, rfl⟩, _, ⟨v, trivial, rfl⟩, by simp [vecMul_sub]⟩) (fun _ _ => by simp) fun _ _ => by rw [sub_mul, e]; simp

theorem mem_of_idem (idem : x * x = x) (h : IsSub ℱ (im <| x ·)) (k : IsSub ℱ (ker <| x ·)) : x ∈ ops ℱ :=
  have e (j) : x j * x j = x j := congrFun idem j
  mem_of_solves h k (one_mem _) (one_mem _) (one_mem _) (zero_mem _) (fun j => eq_top_iff.2 fun v _ =>
    Submodule.mem_sup.2 ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, _, ⟨v - v ᵥ* x j, by simp [sub_vecMul, e], rfl⟩, by simp⟩) (by rintro j _ ⟨v, rfl⟩; simp [vecMul_sub, e]) (by simp)

def turn (v : (∀ j, Matrix (κ j) (κ j) 𝔽)ˣ) (r : ∀ j, F →+* Matrix (κ j) (κ j) 𝔽) (j) :=
  (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (Units.map (Pi.evalMonoidHom _ j) v⁻¹))).comp (r j)
theorem turn_apply (v) (r : ∀ j, F →+* Matrix (κ j) (κ j) 𝔽) (j y) : turn v r j y = v⁻¹.1 j * r j y * v.1 j := rfl

variable [Fintype α] {p : α → ∀ j, Matrix (κ j) (κ j) 𝔽} {v : (∀ j, Matrix (κ j) (κ j) 𝔽)ˣ} {d A : α → (∀ j, Matrix (κ j) (κ j) 𝔽)ˣ}

theorem turn_mul {r : ∀ j, F →+* _} {u : (∀ j, Matrix (κ j) (κ j) 𝔽)ˣ} {j y s} (h : r j y * u.1 j = u.1 j * s) : turn v r j y * (v⁻¹ * u).1 j = (v⁻¹ * u).1 j * s := by
  rw [turn_apply, mul_assoc, ← Pi.mul_apply, Units.val_mul, Units.mul_inv_cancel_left, mul_assoc, h, ← mul_assoc]; rfl

variable (sum : ∑ k, p k = 1) (semi : ∀ k, SemiconjBy (p k) v (d k)) (level : ∀ k, p k ∈ ops ℱ) (mem : ∀ k, (d k * A k).1 ∈ ops ℱ)
include sum semi level mem

theorem eventually_turn {T t} (ht : t ∈ ops ℱ) (comm : ∀ k, Commute (p k) T ∧ Commute t (d k)) {s : Finset α} (next : ∀ k ∉ s, ∃ l, p k * t = t * p l ∧ T * A l = A k) {ε} (pos : 0 < ε) :
    ∀ᶠ r in ℱ.map (turn v), ∃ y, ∀ j, mrank ((T * t) j - r j y) ≤ mrank ((∑ k ∈ s, p k) j) + ε := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x = v * (T * t) * v⁻¹.1 := exists_eq
  have good : ∑ k ∈ sᶜ, p k * x ∈ ops ℱ := sum_mem fun k m => by
    obtain ⟨l, step, next⟩ := next k (by simpa using m)
    convert mul_mem (mem k) (mul_mem (inv_mem (mem l)) (mul_mem ht (level l))) using 1
    simp only [hx, ← mul_assoc, (semi _).eq]
    simp only [mul_assoc, (comm _).1.left_comm]
    rw [← mul_assoc (p k), step, mul_assoc, (semi l).units_inv_right.eq, (comm l).2.units_inv_right.left_comm]; simp [mul_assoc, ← next]
  refine (good _ pos).mono fun r => .imp fun y h j => ?_
  rw [turn_apply, show T * t = v⁻¹.1 * x * v by simp [hx, mul_assoc], Pi.mul_apply, Pi.mul_apply, ← sub_mul, ← mul_sub]
  grw [mrank_mul_le_left, mrank_mul_le_right, ← one_mul x, ← sum, ← s.sum_add_sum_compl, add_mul, Pi.add_apply, add_sub_assoc, mrank_add_le, Pi.mul_apply, mrank_mul_le_left, Finset.sum_mul, h j]

theorem isSub_turn (stable : ∀ k j, (Y j).map (p k j).vecMulLinear ≤ Y j) (h : ∀ k, IsSub ℱ fun j => (Y j).map ((A k).1 j).vecMulLinear) : IsSub (ℱ.map (turn v)) Y := fun ε pos => by
  have back (j) : (⨆ k, ((Y j).map ((A k).1 j).vecMulLinear).map (((d k * A k)⁻¹.1 * p k) j).vecMulLinear).map (v.1 j).vecMulLinear = Y j := by
    rw [Submodule.map_iSup, iSup_congr (g := fun k => (Y j).map (p k j).vecMulLinear) fun k => by
      rw [map_map, map_map, ← Pi.mul_apply, ← Pi.mul_apply, show (A k).1 * ((d k * A k)⁻¹.1 * p k * v) = p k by simp [mul_assoc, (semi k).eq]]]
    refine le_antisymm (iSup_le (stable · j)) fun x m => Set.mem_of_eq_of_mem ?_ (Submodule.sum_mem_iSup (f := (x ᵥ* p · j)) fun k => ⟨x, m, rfl⟩)
    rw [← vecMul_sum, ← Finset.sum_apply, sum, Pi.one_apply, vecMul_one]
  rw [eventually_map]
  refine (IsSub.iSup (fun k => (h k).map (mul_mem (inv_mem (mem k)) (level k))) ε pos).mono fun r => .imp fun y h j => ?_
  rw [turn_apply, ← back]; exact (gap_conj _ (by rw [← Pi.mul_apply, v.mul_inv, Pi.one_apply])).trans (h j)

end Arakelov.Eigen
