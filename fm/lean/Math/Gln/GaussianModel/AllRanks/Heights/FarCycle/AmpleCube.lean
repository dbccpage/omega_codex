import Gln.GaussianModel.AllRanks.Heights.FarCycle.SiteForms
import Gln.GaussianModel.AllRanks.Heights.FarCycle.LinearRelations
import Gln.GaussianModel.AllRanks.Heights.FarCycle.LinearFormProducts

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Lower Finset Real
open scoped Pointwise

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] [NumberField 𝕂] {𝔢 : 𝕂 →+* GaussianFoundations.Motives.Qbar} {m D : ℕ} {t : Fin (m + 1) → 𝕂} {r : ℝ}

theorem mem_pair_pow {G : Type*} [Monoid G] {u v : G} {e : ℕ} : v ∈ ({1, u} : Set G) ^ e ↔ ∃ i ≤ e, u ^ i = v := by
  refine ⟨fun h => ?_, fun ⟨i, l, e⟩ => Set.pow_subset_pow_right (by simp) l (e ▸ Set.pow_mem_pow (by simp))⟩
  induction e generalizing v with
  | zero => simp_all
  | succ e ih =>
    obtain ⟨a, m, _, rfl | rfl, rfl⟩ := h <;> obtain ⟨i, l, rfl⟩ := ih m
    exacts [⟨i, by lia, by simp⟩, ⟨i + 1, by lia, pow_succ ..⟩]

theorem pair_square {G : Type*} [Monoid G] (u : G) (e : ℕ) : ({1, u} : Set G) ^ e * {1, u} ^ e ⊆ {1, u} ^ e * {1, u ^ e} := fun v h => by
  obtain ⟨i, l, rfl⟩ := mem_pair_pow.1 (pow_add ({1, u} : Set G) .. ▸ h)
  obtain k | k := le_total i e
  · exact ⟨_, mem_pair_pow.2 ⟨i, k, rfl⟩, 1, by simp⟩
  · exact ⟨_, mem_pair_pow.2 ⟨i - e, by lia, rfl⟩, u ^ e, by simp, pow_sub_mul_pow u k⟩

def linSpan : Set (MvRationalFunctions 𝕂 (Fin m))ˣ →* Submodule 𝕂 (MvRationalFunctions 𝕂 (Fin m)) :=
  ⟨⟨fun U => .span 𝕂 (Units.coeHom _ '' U), by simp [Submodule.one_eq_span]⟩, fun _ _ => by simp only [Set.image_mul, Submodule.span_mul_span]⟩

theorem linSpan_range {α : Type*} (u : α → (MvRationalFunctions 𝕂 (Fin m))ˣ) : linSpan (.range u) = .span 𝕂 (.range fun a => (u a).1) :=
  congrArg (Submodule.span 𝕂) (Set.range_comp Units.val u).symm

open Classical in
def formUnit (t : Fin (m + 1) → 𝕂) : (MvRationalFunctions 𝕂 (Fin m))ˣ := if h : form t = 0 then 1 else .mk0 _ h

theorem val_formUnit (z : t ≠ 0) : formUnit t = form t := by rw [formUnit, dite_eq_right (form_ne_zero z), Units.val_mk0]

variable (𝕂) in
def coords (m : ℕ) : Fin (m + 1) → (MvRationalFunctions 𝕂 (Fin m))ˣ := Fin.cons 1 Base.coordUnit

theorem linSpan_coords : linSpan (.range (coords 𝕂 m)) = LinearMap.range form := by
  rw [linSpan_range, form, Fintype.range_linearCombination]; congr! 3 with j; cases j using Fin.cases <;> rfl

namespace Base
variable (C : Base W 𝔢 (Fin m))

theorem ev_formUnit (z : t ≠ 0) (i) : ∀ᶠ k in C.𝒱 i, C.ev (formUnit t) k = C.siteAt k t := val_formUnit z ▸ C.ev_form i t

variable [NeZero m]

theorem size_forms {l : Multiset (Fin (m + 1) → 𝕂)} (z : 0 ∉ l) (δ : Pos) (i) : (C.scal δ i (l.map formUnit).prod).Size (l.card * δ) 0 := by
  induction l using Multiset.induction with
  | empty => simpa using .one
  | cons t l ih =>
    rw [Multiset.mem_cons, not_or] at z
    simpa [add_one_mul, add_comm δ.1] using (C.size_scal δ i (z := formUnit t) (by
      filter_upwards [C.ev_formUnit (Ne.symm z.1) i, C.eventually_height_siteAt_le_unit i t] with k e l; rwa [e])).mul (ih z.2)

def Nearly (r : ℝ) (X Y : Sys C.Φ) : Prop := ∃ P, (∀ i, (C.height i).Size P 3 0) ∧ Sys.Covers C.k r⁻¹ (X * P) Y

structure IsCube (r : ℝ) (x y : Fin m → InvertibleMatrixClass C.Φ) (A : Sys C.Φ) : Prop where
  size_pair (j i) : (C.height i).Size (pairSys C.k (x j)) (3 * r) 0
  size (i) : (C.height i).Size A (3 * m * r) 0
  square : C.Nearly r (A * ∏ j, pairSys C.k (x j)) (A * A)
  axis (j) : C.Nearly r A (pairSys C.k (y j))
  tilt (j i) : ∀ Λ ≥ 0, |tiltHt Λ (C.emb i (y j).graph) - min Λ (r * Pi.single (M := fun _ => ℝ) j 1 i)| ≤ 1

theorem size_pair {δ x z} {s : ℝ} (h : C.Im δ x z) (p : 0 < s) (size : ∀ i, (C.scal δ i z).Size (2 * s) 0) :
    ∀ᶠ β in 𝓝[>] 0, ∀ i, (C.height i).Size (pairSys C.k (x β)) (3 * s) 0 := (h.eventually_tilt p).mono fun β h i =>
  C.cost_size_of_tiltedHeight_sys_le (over_pairSys C.rich _) fun Λ l => by
    simpa [cost_sys_pairSys_eq_graph C.rich, abs_of_nonneg l] using show tiltHt Λ (C.emb i (x β).graph) ≤ 3 * s by linarith [le_of_abs_le (h i Λ l), (size i).tilt_le l]

variable {l : Fin (m + 1) → Multiset (Fin (m + 1) → 𝕂)} (card : ∀ j, (l j).card = D) (nonzero : ∀ j, 0 ∉ l j)
  (indep : ∀ v : Fin (m + 1) → _, (∀ j, v j ∈ l j) → LinearIndependent 𝕂 (v : Fin (m + 1) → Fin (m + 1) → 𝕂))
include card nonzero indep

theorem coords_le (t : ℕ) : linSpan (.range (coords 𝕂 m) ^ (D * t + m * D)) ≤ linSpan ((Set.range fun j => ((l j).map formUnit).prod) ^ t * .range (coords 𝕂 m) ^ (m * D)) := by
  simp only [map_mul, map_pow]
  have one : linSpan (.range (coords 𝕂 m)) ^ (D + m * D) ≤ linSpan (.range fun j => ((l j).map formUnit).prod) * linSpan (.range (coords 𝕂 m)) ^ (m * D) := by
    refine (macaulay (fun t => (formUnit t).1) _ (l := l) (fun v h => ?_) (by simp [card, add_mul, add_comm])).trans (iSup₂_le fun j d => iSup_le fun e => ?_)
    · rw [linSpan_coords, ← Submodule.map_top, ← (indep v h).span_eq_top_of_card_eq_finrank (by simp), Submodule.map_span, ← Set.range_comp]
      exact congrArg _ (congrArg _ (funext fun j => val_formUnit (ne_of_mem_of_not_mem (h j) (nonzero j))))
    · rw [show d = m * D by have := card j; lia]; gcongr
      exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, ⟨j, rfl⟩, by rw [map_multiset_prod, Multiset.map_map]; rfl⟩)
  induction t with
  | zero => simp
  | succ t ih => grw [mul_add_one, add_assoc, pow_add, one, mul_left_comm, ← pow_add, ih, ← mul_assoc, ← pow_succ']

theorem exists_cube (pos : 0 < D) (one : 1 ≤ r) : ∃ (δ : Pos) (e : ℕ) (x y A : _), δ.1 * e = r / D ∧ C.IsCube r x y A ∧
    ∀ j i, (InvertibleMatrixClass.emb (C.emb i) (x j) / C.scal δ i ((((l j.succ).map formUnit).prod / ((l 0).map formUnit).prod) ^ e)).Size 1 0 := by
  have span := coords_le card nonzero indep
  have size j := C.size_forms (nonzero j)
  obtain ⟨F, eq⟩ : ∃ F : Fin (m + 1) → _, ∀ j, ((l j).map formUnit).prod = F j := ⟨_, fun _ => rfl⟩
  simp only [eq, card] at span size ⊢
  have fin {U : Set (MvRationalFunctions 𝕂 (Fin m))ˣ} (f : U.Finite) (k : ℕ) : (U ^ k).Finite := k.rec Set.finite_one fun _ h => h.mul f
  let U : Set (MvRationalFunctions 𝕂 (Fin m))ˣ := ∏ j : Fin m, {1, F j.succ / F 0}
  have sub : {(F 0)⁻¹} * .range F ⊆ U := by
    rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
    convert Set.finsetProd_mem_finsetProd univ (fun j : Fin m => {1, F j.succ / F 0}) (fun i => if j = i.succ then F i.succ / F 0 else 1) fun _ _ => by split <;> simp
    cases j using Fin.cases <;> simp [div_eq_inv_mul, (Fin.succ_ne_zero _).symm]
  obtain ⟨c, small⟩ := C.exists_small (fin (Set.finite_range (coords 𝕂 m)) (m * D)) (Set.range_nonempty _).pow
  obtain ⟨t, t0, few⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (r / D * c)).eventually_le_const one_pos)).exists
  have f := (fin (Set.finite_range F) t).mul (fin (Set.finite_range (coords 𝕂 m)) (m * D))
  obtain ⟨c', dom⟩ := C.dom_of_subset_span f ((Set.range_nonempty _).pow.mul (Set.range_nonempty _).pow) (fin (Set.finite_range _) _)
    fun y h => span t (Submodule.subset_span ⟨y, h, rfl⟩)
  obtain ⟨k, k0, fine⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (r / D / t * c')).eventually_le_const one_pos)).exists
  obtain ⟨δ, e⟩ : ∃ δ : Pos, δ = r / D / t / k := ⟨⟨_, by positivity⟩, rfl⟩
  choose a im using C.exists_imitation δ
  obtain ⟨G, g, small⟩ := small δ
  have A := (Spanned.prod (s := univ) fun j : Fin m => .pair (im (F j.succ / F 0))).pow (t * k)
  obtain ⟨X, x⟩ := C.exists_spanned δ (fin f k) ((Set.range_nonempty _).pow.mul (Set.range_nonempty _).pow).pow
  obtain ⟨Y, y⟩ := C.exists_spanned δ (fin ((fin (Set.finite_range (coords 𝕂 m)) (D * t + m * D)).union f) k) (Set.range_nonempty _).pow.inl.pow
  have step := x.below (A.mul (g.pow k)) ((F 0)⁻¹ ^ (t * k)) <| by
    rw [mul_pow, ← pow_mul]; rintro _ ⟨u, h, v, h', rfl⟩
    exact ⟨_, Set.pow_subset_pow_left sub (mul_pow {(F 0)⁻¹} (Set.range F) _ ▸ Set.mul_mem_mul (Set.pow_mem_pow rfl) h), v, h', mul_assoc ..⟩
  have axis j := ((((Spanned.pair (im (coordUnit j ^ (D * t * k)))).below y 1 (by
    rintro _ (rfl | rfl) <;> rw [one_mul]
    · exact Set.one_mem_pow (.inl (Set.one_mem_pow ⟨0, rfl⟩))
    · exact pow_mul (coordUnit (𝕂 := 𝕂) j) .. ▸ Set.pow_mem_pow (.inl (Set.pow_subset_pow_right (s := .range (coords 𝕂 m)) ⟨0, rfl⟩ le_self_add (Set.pow_mem_pow ⟨j.succ, rfl⟩))))).trans
      (dom x y)).trans step).trans (C.below_mul (s := k * (δ * c)) (small.mono fun β h i => by simpa using C.size_prod (S := range k) fun _ => h i))
  have square := (A.mul A).below (A.mul (.prod (s := univ) fun j : Fin m => .pair (im ((F j.succ / F 0) ^ (t * k))))) 1 <| by
    simp only [one_mul, ← prod_pow, ← prod_mul_distrib]; exact Set.finsetProd_subset_finsetProd _ _ _ fun _ _ => pair_square _ _
  have ratio (j : Fin m) i : (C.scal δ i (F j.succ / F 0)).Size (2 * (D * δ)) 0 := by simpa [two_mul] using (size j.succ δ i).div (size 0 δ i)
  have inv := inv_pos.2 (one_pos.trans_le one)
  obtain ⟨β, near, s₁, s₂, ⟨P, p, square⟩, axis, tilt⟩ := ((eventually_all.2 fun j : Fin m => im ((F j.succ / F 0) ^ (t * k)) 1 one_pos).and <|
    (eventually_all.2 fun j : Fin m => C.size_pair (im ((F j.succ / F 0) ^ (t * k))) (one_pos.trans_le one) fun i =>
    map_pow (C.scal δ i) .. ▸ ((ratio j i).pow _).mono (le_of_eq (by push_cast [e]; field)) (by simp)).and <|
    (eventually_all.2 fun j => C.size_pair (im _) (mul_pos (mod_cast pos) δ.2) (ratio j)).and <| (square _ inv).and <| (eventually_all.2 fun j => axis j _ inv).and <|
    eventually_all.2 fun j => (im (coordUnit j ^ (D * t * k))).eventually_tilt one_pos).exists
  replace inv := inv_le_one_of_one_le₀ one
  refine ⟨δ, t * k, _, _, _, by push_cast [e]; field, ⟨s₁, fun i => ?_, ⟨P, fun i => (p i).mono (by linarith) le_rfl, by simpa only [Pi.mul_apply, Finset.prod_apply] using square⟩,
    fun j => (axis j).imp fun P => .imp_left fun p i => (p i).mono ?_ le_rfl, fun j i Λ l => ?_⟩, near⟩
  · simpa using (C.size_prod (S := range (t * k)) fun _ => C.size_prod (S := univ) (s₂ · i)).mono (t := 3 * m * r) (le_of_eq (by simp [e]; field)) le_rfl
  · simpa only [C.tilt_scal _ _ _ _ l, show δ.1 * (D * t * k : ℕ) = r by push_cast [e]; field] using tilt j i Λ l
  · rw [show δ.1 * c' = r / D / t * c' / k by rw [e]; ring, show k * (δ.1 * c) = r / D * c / t by rw [e]; field]; linarith

end Base
end Grand.FarCycle
