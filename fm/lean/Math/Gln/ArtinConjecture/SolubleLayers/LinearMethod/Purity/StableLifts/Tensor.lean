import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.StableLifts.SimpleZero
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Coordinates
noncomputable section
namespace ArtinSoluble.L.Purity₂.StableLifts
open PreBlocks
set_option linter.unusedSectionVars false
variable {k Γ ι E : Type} [Field k] [CharZero k] [Group Γ] [AddCommGroup E] [Module k E] {B : Blocks k Γ} {N M L : Subgroup Γ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {f : B.Pt → k} {T : Set B.S} {x y e W : B.Pt} {φ ψ : B.X → k} {G : B.Mat} {s s' : B.S}
  {D D' : B.X → B.Pt}

variable (N M T) in
def EquivariantTensors : Submodule k (B.X → B.Pt) where
  carrier := {D | (∀ r, B.IsCol N 1 (B.slot r) (D r)) ∧ B.VanishesOutsideSlots T D ∧ ∀ l ∈ M, ∀ r, D (l • r) = tr l (D r)}
  zero_mem' := ⟨fun _ => .zero, fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' a b := ⟨fun r => (a.1 r).add (b.1 r), a.2.1.add b.2.1, fun l m r => congrArg₂ (· + ·) (a.2.2 l m r) (b.2.2 l m r)⟩
  smul_mem' c _ a := ⟨fun r => (a.1 r).smul c, a.2.1.smul c, fun l m r => congrArg (c • ·) (a.2.2 l m r)⟩
theorem mem_equivariantTensors_of_top (h : D ∈ EquivariantTensors N ⊤ T) : D ∈ EquivariantTensors N M T := ⟨h.1, h.2.1, fun l _ => h.2.2 l trivial⟩
def pt : (B.X → B.Pt) →ₗ[k] B.Pt := ⟨⟨fun D r => D r r, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] theorem pt_apply (r) : pt D r = D r r := rfl
theorem pt_inv (h : D ∈ EquivariantTensors N M T) : Inv M (pt D) := fun l m r => by simp [h.2.2 l m, tr]
variable (N) in
def gen : (B.X → k) →ₗ[k] B.Pt →ₗ[k] B.X → B.Pt := .mk₂ k (fun φ e r => φ r • cut (orb N (B.slot r)) e)
  (fun _ _ _ => funext fun _ => add_smul _ _ _) (fun _ _ _ => funext fun _ => mul_smul _ _ _) (fun _ _ _ => funext fun _ => by simp) fun c _ _ => funext fun _ => by simp [smul_comm c]
theorem gen_apply (r) : gen N φ e r = φ r • cut (orb N (B.slot r)) e := rfl
@[simp] theorem pt_gen : pt (gen N φ e) = φ • e := funext fun r => by simp [gen_apply, mem_orb_self]
theorem gen_mem (ga : Galois N ⊤) (le : N ≤ M) (sa : Sat T) (h : s ∈ T ∧ B.IsRow M 1 s φ ∧ B.IsCol M 1 s e) : gen N φ e ∈ EquivariantTensors N M T :=
  ⟨fun _ => (cut_col h.2.2.mem ((col_inv h.2.2).mono le) _).smul _, fun r n => by simp [gen_apply, h.2.1.on.mono (sa.orb h.1) r n], fun l m r => by
    change _ = φ r • tr l (cut (orb N (B.slot r)) e)
    rw [gen_apply, ← cut_tr ga, (col_inv h.2.2).tr_eq m, row_inv h.2.1 l m, B.slot_smul]⟩
theorem col_tr (ga : Galois N ⊤) (h : B.IsCol N 1 s e) (g : Γ) : B.IsCol N 1 (g • s) (tr g e) := by
  rw [← cut_eq h.on, ← cut_tr ga]; exact cut_col (B.cols_tr g _ h.mem) ((col_inv h).tr ga trivial) _

variable (N M G) in
def Eqv : Prop := ∀ g ∈ M, ∀ s e φ, B.IsCol N 1 s e → Inv N φ → G (g • s) (tr g e) (tr g φ) = G s e φ
theorem eqv_self (h : Inv N G) : Eqv N N G := fun g m s _ _ a b => by rw [h g m, b.tr_eq m, (col_inv a).tr_eq m]
theorem Eqv.of_top (h : Eqv N ⊤ G) : Eqv N M G := fun g _ => h g trivial
theorem Eqv.act (h : Eqv N M G) (le : N ≤ M) (m : D ∈ EquivariantTensors N M T) (i : Inv M ψ) : Inv M fun r => ψ r + G (B.slot r) (D r) ψ := fun l j r => by
  simp only [← h l j _ _ ψ (m.1 r) (i.mono le), i.tr_eq j, m.2.2 l j, B.slot_smul, i l j]
variable (N G) in
def loc : B.Mat := fun s => G s ∘ₗ cut (orb N s)
theorem Eqv.gen (h : Eqv N M G) (ga : Galois N ⊤) (le : N ≤ M) (a : B.IsRow M 1 s φ) (b : B.IsCol M 1 s e) (i : Inv M ψ) (r) :
    G (B.slot r) (gen N φ e r) ψ = φ r * loc N G s e ψ := by
  by_cases o : B.slot r ∈ orb M s
  · obtain ⟨l, j, o⟩ := o
    simp [loc, gen_apply, ← h l j _ _ ψ (cut_col b.mem ((col_inv b).mono le) s) (i.mono le), i.tr_eq j, ← cut_tr ga, (col_inv b).tr_eq j, o]
  · simp [gen_apply, a.on r o]
theorem lifts_loc (l : B.Lifts N 1 T f x G) : B.Lifts N 1 T f x (loc N G) := fun n s φ e ok => by
  simpa only [loc, LinearMap.comp_apply, cut_eq (ok _).2.2.on] using l n s φ e ok
theorem Eqv.stable (h : Eqv N ⊤ G) (ga : Galois N ⊤) : B.Stable N (loc N G) :=
  ⟨fun g s e m φ a b => by simpa [loc, cut_tr ga] using h g trivial s _ φ (cut_col m a s) b, fun s e _ φ a _ o => by
    have : cut (orb N s) e = 0 := funext fun r => (em _).elim (fun i => by
      obtain ⟨l, m, q⟩ := orb_symm i; rw [cut_in i, ← a l m]; exact o _ (by simp [B.slot_smul, q])) (cut_out (T := orb N s) r)
    simp [loc, this]⟩

theorem cosets (N M : Subgroup Γ) [N.FiniteIndex] (V : Type) [AddCommGroup V] : ∃ (ι : Type) (_ : Fintype ι) (q : ι → Γ), (∀ i, q i ∈ M) ∧ (∃ i, q i ∈ N) ∧
    ∀ u : Γ → V, (∀ g, ∀ n ∈ N, u (g * n) = u g) → ∀ l ∈ M, ∑ i, u (l * q i) = ∑ i, u (q i) := by
  have := Fintype.ofFinite (M ⧸ N.subgroupOf M)
  refine ⟨_, this, fun i => i.out, fun i => i.out.2, ⟨↑(1 : M), ?_⟩, fun u h l m => Fintype.sum_bijective _ (MulAction.bijective (⟨l, m⟩ : M)) _ _ fun i => ?_⟩
  · obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf M) 1
    simp only [e, one_mul]; exact n.2
  · obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf M) ((⟨l, m⟩ : M) • i.out)
    rw [MulAction.Quotient.mk_smul_out] at e
    simp only [e]; exact (h _ _ n.2).symm

theorem average [N.FiniteIndex] (ga : Galois N ⊤) (le : N ≤ M) (h : B.IsCol N 1 s y) :
    ∃ e, B.IsCol M 1 s e ∧ ∀ S : Submodule k B.Pt, (∀ l ∈ M, l • s = s → tr l y - y ∈ S) → cut (orb N s) e - y ∈ S := by
  classical
  obtain ⟨ι, _, q, m, ⟨i₀, h₀⟩, sum⟩ := cosets N M B.V
  let c := fun i => if q i • s ∈ orb N s then (1 : k) else 0
  have ne : ∑ i, c i ≠ 0 := by simp [c]; exact ⟨i₀, _, h₀, rfl⟩
  refine ⟨(∑ i, c i)⁻¹ • ∑ i, tr (q i) y, .smul ⟨sum_mem fun i _ => B.cols_tr _ _ h.mem, eig_one.2 fun l j r => ?_, fun r n => ?_⟩ _, fun S k => ?_⟩
  · simpa [tr, mul_smul] using (sum (fun g => y (g⁻¹ • l • r)) (fun g n j => by simp [mul_smul, col_inv h _ (inv_mem j)]) l j).symm
  · simp [fun i => (col_tr ga h (q i)).on r fun o => n (orb_subset ⟨_, m i, rfl⟩ (orb_mono le o))]
  rw [← S.smul_mem_iff ne, map_smul, smul_sub, smul_inv_smul₀ ne, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  have t := col_tr ga h (q i)
  simp only [c]; split_ifs with o
  · obtain ⟨n, j, e⟩ := orb_symm o
    rw [cut_eq (t.of_mem o).on, one_smul, ← (col_inv t).tr_eq j, ← tr_mul]
    exact k _ (mul_mem (le j) (m i)) ((mul_smul _ _ _).trans e)
  · simp [show cut (orb N s) (tr (q i) y) = 0 from funext fun r => (em _).elim (fun j => (cut_in j).trans (t.on r fun l => o (orb_subset j (orb_symm l)))) (cut_out r)]

theorem null_conj (ga : Galois N ⊤) (le : N ≤ M) (g : Γ) (r) : B.null N 1 r ≤ B.null M 1 (g • r) :=
  sup_le_sup (B.commonKernel_smul g r).ge (Submodule.span_mono fun _ ⟨e, c, l, i, f, eq⟩ => ⟨_, B.cols_tr g e c, _, le (ga.2 g trivial l i),
    by simp [B.slot_smul, mul_smul, f], by simp [eq, tr, mul_smul]⟩)

theorem exists_equivariantTensor_of_move [N.FiniteIndex] (ga : Galois N ⊤) (hx : x ∈ pts B ⊤) (hy : y ∈ pts B ⊤) (on : B.VanishesOutsideSlots T (y - x)) : ∃ D ∈ EquivariantTensors N ⊤ T, (∀ r, y r = x r → D r = 0) ∧
    ∀ {M f z}, N ≤ M → B.IsForm M 1 f → Inv M z → f (x + pt D + z) = f (y + z) := by
  classical
  have hd := Inv.sub hy hx
  obtain ⟨_, m, nl⟩ := exists_mem_dirs_sub_mem_null (L := N) .one (hd.mono le_top) on
  obtain ⟨n, s, φ, e, ok, rfl⟩ := exists_sum_row_smul_col_of_mem_dirs m
  obtain ⟨C, hC, eC⟩ : ∃ C ∈ EquivariantTensors N N (.univ : Set B.S), ∑ i, φ i • e i = pt C :=
    ⟨∑ i, gen N (φ i) (e i), sum_mem fun i _ => gen_mem ga le_rfl (fun _ _ => .rfl) ⟨trivial, (ok i).2⟩, by simp⟩
  obtain ⟨ι, _, q, -, ⟨i₀, -⟩, sum⟩ := cosets N ⊤ B.V
  have : Nonempty ι := ⟨i₀⟩
  let D : B.X → B.Pt := fun r => (if y r = x r then 0 else (Fintype.card ι : k)⁻¹) • ∑ i, tr (q i) (C ((q i)⁻¹ • r))
  have z : ∀ r, y r = x r → D r = 0 := fun r e => by simp [D, e]
  have m : D ∈ EquivariantTensors N ⊤ T := by
    refine ⟨fun r => .smul ((B.colSpace N 1 _).sum_mem fun i _ => show B.IsCol _ _ _ _ by simpa [B.slot_smul] using col_tr ga (hC.1 ((q i)⁻¹ • r)) (q i)) _,
      fun r n => z r (sub_eq_zero.1 (on r n)), fun l j r => funext fun a => ?_⟩
    have := sum (fun g => C (g⁻¹ • l • r) (g⁻¹ • a)) (fun g n j => by simp [mul_smul, hC.2.2 _ (inv_mem j), tr]) l j
    simp [-ite_smul, D, tr, hx l j, hy l j, ← this, mul_smul]
  refine ⟨D, m, z, fun {M f w} le h hw => h.null _ _ (((Inv.add hx (pt_inv m)).mono le_top).add hw) ((Inv.mono hy le_top).add hw) fun r => ?_⟩
  by_cases e : y r = x r
  · simp [z r e, e]
  have : ∀ i, y r - x r - C ((q i)⁻¹ • r) ((q i)⁻¹ • r) ∈ B.null M 1 r := fun i => by
    have := null_conj ga le (q i) ((q i)⁻¹ • r) (nl ((q i)⁻¹ • r))
    rwa [eC, smul_inv_smul, hd _ trivial] at this
  convert Submodule.smul_mem _ (-(Fintype.card ι : k)⁻¹) (sum_mem (t := .univ) fun i _ => this i) using 1
  simp [D, e, tr, ← Nat.cast_smul_eq_nsmul k, smul_sub]; abel

variable (M T) in
structure Bas where
  n : ℕ
  v : Fin n → B.X
  δ : Fin n → B.X → k
  mem : ∀ j, B.slot (v j) ∈ T
  row : ∀ j, B.IsRow M 1 (B.slot (v j)) (δ j)
  eq : ∀ i j, δ j (v i) = if i = j then 1 else 0
  surj : ∀ r, B.slot r ∈ T → ∃ j, r ∈ orb M (v j)

theorem exists_bas (M : Subgroup Γ) [M.FiniteIndex] (T : Set B.S) : Nonempty (Bas M T) := by
  classical
  obtain ⟨n, v, m, inj, surj⟩ := B.exists_row_reps M {r | B.slot r ∈ T}
  exact ⟨n, v, fun j r => if r ∈ orb M (v j) then 1 else 0, m, fun j => ⟨fun l i r => by simp [smul_mem_orb i],
    fun r n => if_neg fun ⟨l, i, e⟩ => n ⟨l, i, by rw [← e, B.slot_smul]⟩⟩, fun i j => if_congr ⟨inj i j, fun e => e ▸ mem_orb_self⟩ rfl rfl, surj⟩

variable (M G D ψ) in
def Ker : Prop := Inv M ψ ∧ ∀ r, ψ r + G (B.slot r) (D r) ψ = 0
theorem Ker.on (h : Ker M ψ G D) (o : B.VanishesOutsideSlots T D) : B.VanishesOutsideSlots T ψ := fun r n => by simpa [o r n] using h.2 r

namespace Bas
variable (A : Bas M T)
variable (G) in
def mat : (B.X → B.Pt) →ₗ[k] Matrix (Fin A.n) (Fin A.n) k :=
  ⟨⟨fun D => .of fun i j => G (B.slot (A.v i)) (D (A.v i)) (A.δ j), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
theorem mat_apply (i j) : A.mat G D i j = G (B.slot (A.v i)) (D (A.v i)) (A.δ j) := rfl
variable (G D) in
def det : k := (1 + A.mat G D).det

theorem pol {U} : Pol U (A.det G) := fun a _ b _ c _ α β => by
  simp only [det, map_add, map_smul, Matrix.det_apply']
  rw [← Finset.sum_fn]
  have C := (Algebra.adjoin k {α, β}).algebraMap_mem
  refine sum_mem fun σ _ => mul_mem (C _) ?_
  rw [← Finset.prod_fn]
  exact prod_mem fun i _ => add_mem (C _) (add_mem (add_mem (C _) (mul_mem (Algebra.subset_adjoin (.inl rfl)) (C _))) (mul_mem (Algebra.subset_adjoin (.inr rfl)) (C _)))

theorem expand (sa : Sat T) (i : Inv M ψ) (o : B.VanishesOutsideSlots T ψ) : ∑ j, ψ (A.v j) • A.δ j = ψ := funext fun r => by
  by_cases m : B.slot r ∈ T
  · obtain ⟨j, l, k, rfl⟩ := A.surj r m; simp [i l k, row_inv (A.row _) l k, A.eq]
  · simp [o r m, (A.row _).on.mono (sa.orb (A.mem _)) r m]
theorem expand' (sa : Sat T) (i : Inv M ψ) (o : B.VanishesOutsideSlots T ψ) (p : (B.X → k) →ₗ[k] k) : ∑ j, p (A.δ j) * ψ (A.v j) = p ψ := by
  simpa [mul_comm] using congrArg p (A.expand sa i o)

variable (h : Eqv N M G) (ga : Galois N ⊤) (le : N ≤ M) (sa : Sat T)
include h ga le sa

theorem det_eq_zero (m : D ∈ EquivariantTensors N M T) : A.det G D = 0 ↔ ∃ ψ ≠ 0, Ker M ψ G D := by
  have mv : ∀ {ψ : B.X → k}, Inv M ψ → B.VanishesOutsideSlots T ψ → ∀ i, (1 + A.mat G D).mulVec (ψ ∘ A.v) i = ψ (A.v i) + G (B.slot (A.v i)) (D (A.v i)) ψ := fun a b i => by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← A.expand' sa a b]; rfl
  have z : ∀ {ψ : B.X → k}, Inv M ψ → B.VanishesOutsideSlots T ψ → (∀ i, ψ (A.v i) = 0) → ψ = 0 := fun a b z => by simpa [z] using (A.expand sa a b).symm
  rw [det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨c, n, e⟩ => ?_, fun ⟨ψ, n, e⟩ => ⟨ψ ∘ A.v, fun k => n (z e.1 (e.on m.2.1) (congrFun k)), funext fun i => (mv e.1 (e.on m.2.1) i).trans (e.2 _)⟩⟩
  obtain ⟨ψ, a, b, rfl⟩ : ∃ ψ, Inv M ψ ∧ B.VanishesOutsideSlots T ψ ∧ ψ ∘ A.v = c :=
    ⟨∑ j, c j • A.δ j, .sum fun j _ => (row_inv (A.row j)).smul _, fun r n => by simp [(A.row _).on.mono (sa.orb (A.mem _)) r n], by ext; simp [A.eq]⟩
  exact ⟨ψ, fun k => n (k ▸ rfl), a, congrFun (z (h.act le m a) (fun r n => by simp [b r n, m.2.1 r n]) fun i => (mv a b i).symm.trans (congrFun e i))⟩

theorem mat_gen (a : B.IsRow M 1 s φ) (b : B.IsCol M 1 s e) : A.mat G (gen N φ e) = .vecMulVec (φ ∘ A.v) fun j => loc N G s e (A.δ j) :=
  Matrix.ext fun _ j => h.gen ga le a b (row_inv (A.row j)) _

theorem affine (a : B.IsRow M 1 s φ) (b : B.IsCol M 1 s e) (D) (t : k) : A.det G (D + t • gen N φ e) = A.det G D + t * (A.det G (D + gen N φ e) - A.det G D) := by
  simpa [det, A.mat_gen h ga le sa a b] using (Lin.IsForm.det 1 1).affine (A.mat G D) (φ ∘ A.v) (fun j => loc N G s e (A.δ j)) t

theorem det_sum {n} {s : Fin n → B.S} {φ : Fin n → B.X → k} {e : Fin n → B.Pt} (ok : ∀ i, s i ∈ T ∧ B.IsRow M 1 (s i) (φ i) ∧ B.IsCol M 1 (s i) (e i)) :
    A.det G (∑ i, gen N (φ i) (e i)) = (1 + Matrix.of fun i j => loc N G (s i) (e i) (φ j)).det := by
  rw [det, map_sum]
  convert Matrix.det_one_add_mul_comm (.of fun a i => φ i (A.v a)) (.of fun i j => loc N G (s i) (e i) (A.δ j)) using 3 <;> ext i j
  · simp [A.mat_gen h ga le sa (ok _).2.1 (ok _).2.2, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  · exact (A.expand' sa (row_inv (ok j).2.1) ((ok j).2.1.on.mono (sa.orb (ok j).1)) (loc N G (s i) (e i))).symm

theorem eval [N.FiniteIndex] (hf : B.IsForm M 1 f) (hx : Inv M x) (l : B.Lifts M 1 T f x (loc N G)) (m : D ∈ EquivariantTensors N M T) : f (x + pt D) = f x * A.det G D := by
  choose e he av using fun j => average ga le (m.1 (A.v j))
  have ok := fun j => And.intro (A.mem j) (And.intro (A.row j) (he j))
  have m' := sum_mem (t := .univ) fun j _ => gen_mem ga le sa (ok j)
  have ev : ∀ j, (∑ i, gen N (A.δ i) (e i)) (A.v j) = cut (orb N (B.slot (A.v j))) (e j) := by simp [gen_apply, A.eq]
  have l : f (x + pt (∑ i, gen N (A.δ i) (e i))) = f x * A.det G (∑ i, gen N (A.δ i) (e i)) := by simpa [A.det_sum h ga le sa ok] using l _ _ _ _ ok
  generalize ∑ i, gen N (A.δ i) (e i) = C at m' ev l
  rw [← hf.null _ _ (hx.add (pt_inv m')) (hx.add (pt_inv m)) fun r => ?_, l, det, det]
  · congr 3; ext i j
    have := av i ((G (B.slot (A.v i))).flip (A.δ j)).ker fun l a b => by
      simpa [b, (row_inv (A.row j)).tr_eq a, sub_eq_zero] using h l a _ _ _ (m.1 (A.v i)) ((row_inv (A.row j)).mono le)
    simpa [mat_apply, ev, sub_eq_zero] using this
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
  by_cases o : B.slot r ∈ T
  · obtain ⟨j, l, i, rfl⟩ := A.surj r o
    rw [pt_inv m l i, pt_inv m' l i, pt_apply, ev]
    exact B.null_le .one i _ (av j ((B.null M 1 (A.v j)).comap (.proj (A.v j))) fun l a b =>
      Submodule.mem_sup_right (Submodule.subset_span ⟨_, (m.1 (A.v j)).mem, l⁻¹, inv_mem a, inv_smul_eq_iff.2 b.symm, by simp [tr]⟩))
  · simp [m.2.1 r o, m'.2.1 r o]
end Bas

theorem zero_iff (h : Eqv N N G) (ga : Galois N ⊤) (sa : Sat T) (hf : B.IsForm N 1 f) (hx : Inv N x) (ne : f x ≠ 0) (l : B.Lifts N 1 T f x G) (m : D ∈ EquivariantTensors N N T) :
    f (x + pt D) = 0 ↔ ∃ ψ ≠ 0, Ker N ψ G D := by
  have := hf.finite
  obtain ⟨A⟩ := exists_bas N T
  rw [A.eval h ga le_rfl sa hf hx (lifts_loc l) m, mul_eq_zero_iff_left ne, A.det_eq_zero h ga le_rfl sa m]

theorem move (h : Eqv N ⊤ G) (ga : Galois N ⊤) (sa : Sat T) (hf : B.IsForm N 1 f) (hx : x ∈ pts B ⊤) (hy : y ∈ pts B ⊤) (on : B.VanishesOutsideSlots T (y - x)) (nx : f x ≠ 0) (ny : f y ≠ 0)
    (l : B.Lifts N 1 T f x G) : ∃ R : Module.End k (B.X → k), Eqv N ⊤ (fun s => (G s).compl₂ R) ∧ ∀ M, N ≤ M → (∀ ψ, Inv M ψ → Inv M (R ψ) ∧ ∀ r, y r = x r → R ψ r = ψ r) ∧
      ∀ g, B.IsForm M 1 g → B.Lifts M 1 T g x (loc N G) → B.Lifts M 1 T g y (loc N fun s => (G s).compl₂ R) := by
  have := hf.finite
  obtain ⟨D, m, z, same⟩ := exists_equivariantTensor_of_move ga hx hy on
  let I : Submodule k (B.X → k) := ⟨⟨⟨{ψ | Inv N ψ}, Inv.add⟩, Inv.zero⟩, fun c _ h => Inv.smul h c⟩
  have : FiniteDimensional k I := by
    obtain ⟨n, v, -, -, h⟩ := B.exists_row_reps N .univ
    exact .of_injective (LinearMap.funLeft k k v ∘ₗ I.subtype) fun a b e => Subtype.ext (funext fun r => (h r trivial).elim fun i o =>
      (Inv.eq a.2 o).trans ((congrFun e i).trans (Inv.eq b.2 o).symm))
  obtain ⟨P, eP⟩ : ∃ P : Module.End k (B.X → k), ∀ ψ, P ψ = fun r => ψ r + G (B.slot r) (D r) ψ := ⟨1 + LinearMap.pi fun r => G (B.slot r) (D r), fun _ => rfl⟩
  have ker : (P ∘ₗ I.subtype).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun ψ e => Subtype.ext <| by_contra fun n => ny (by
    have := (zero_iff h.of_top ga sa hf (Inv.mono hx le_top) nx l (mem_equivariantTensors_of_top m)).2 ⟨ψ, n, ψ.2, congrFun ((eP _).symm.trans e)⟩
    simpa [this] using (same le_rfl hf .zero).symm)
  obtain ⟨R, RP⟩ : ∃ R : Module.End k (B.X → k), ∀ ψ, Inv N ψ → R (P ψ) = ψ :=
    (LinearMap.exists_leftInverse_of_injective _ ker).elim fun R e => ⟨I.subtype ∘ₗ R, fun ψ i => congrArg Subtype.val (DFunLike.congr_fun e (⟨ψ, i⟩ : I))⟩
  have surj : ∀ φ, Inv N φ → ∃ ψ, Inv N ψ ∧ P ψ = φ := fun φ i =>
    (LinearMap.surjective_of_injective (f := P.restrict (p := I) (q := I) fun ψ i => by rw [eP]; exact h.of_top.act le_rfl (mem_equivariantTensors_of_top m) i)
      (fun _ _ e => LinearMap.ker_eq_bot.1 ker (congrArg Subtype.val e)) ⟨φ, i⟩).elim fun ψ e => ⟨ψ, ψ.2, congrArg Subtype.val e⟩
  have pr : ∀ φ, Inv N φ → Inv N (R φ) ∧ (∀ g : Γ, R (tr g φ) = tr g (R φ)) ∧ ∀ r, y r = x r → R φ r = φ r := fun φ j => by
    obtain ⟨ψ, i, rfl⟩ := surj φ j
    rw [RP ψ i]
    refine ⟨i, fun g => (congrArg R (funext <| (MulAction.surjective g).forall.2 fun r => ?_)).trans (RP _ (i.tr ga trivial)), fun r e => by simp [eP, z r e]⟩
    simp [eP, B.slot_smul, m.2.2 g trivial, h g trivial _ _ _ (m.1 r) i, tr]
  have h' : Eqv N ⊤ fun s => (G s).compl₂ R := fun g j s e φ a b => by simpa [(pr φ b).2.1] using h g j s e _ a (pr φ b).1
  refine ⟨R, h', fun M le => ⟨fun ψ i => ⟨fun l j r => ?_, (pr ψ (i.mono le)).2.2⟩, fun g hg l n s φ e ok => ?_⟩⟩
  · simpa [i.tr_eq j, tr] using congrFun ((pr ψ (i.mono le)).2.1 l) (l • r)
  have := hg.finite
  obtain ⟨A⟩ := exists_bas M T
  have ev : ∀ C ∈ EquivariantTensors N M T, g (y + pt C) = g x * A.det G (D + C) := fun C k => by
    rw [← same le hg (pt_inv k), add_assoc, ← map_add, A.eval h.of_top ga le sa hg (Inv.mono hx le_top) l (add_mem (mem_equivariantTensors_of_top m) k)]
  have e0 := ev 0 (zero_mem _)
  have e1 := ev _ (sum_mem (t := .univ) fun j _ => gen_mem ga le sa (ok j))
  simp only [map_sum, pt_gen, map_zero, add_zero] at e0 e1
  rw [e0, e1, ← A.det_sum h'.of_top ga le sa ok, mul_right_comm, mul_assoc, Bas.det, Bas.det, Bas.det, ← Matrix.det_mul, add_mul, one_mul, map_add, ← add_assoc]
  generalize ∑ i, gen N (φ i) (e i) = C
  congr 3; ext i j
  have := A.expand' sa (h.of_top.act le (mem_equivariantTensors_of_top m) (row_inv (A.row j))) (fun r n => by simp [m.2.1 r n, (A.row j).on.mono (sa.orb (A.mem _)) r n]) (G (B.slot (A.v i)) (C (A.v i)) ∘ₗ R)
  rw [← eP, LinearMap.comp_apply, RP _ ((row_inv (A.row j)).mono le)] at this
  simpa [Matrix.mul_apply, Bas.mat_apply, Matrix.one_apply, A.eq] using this.symm

end ArtinSoluble.L.Purity₂.StableLifts
