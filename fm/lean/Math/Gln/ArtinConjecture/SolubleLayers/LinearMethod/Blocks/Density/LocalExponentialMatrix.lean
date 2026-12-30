import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.TameFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.LieAlgebras
open Filter Topology Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars
variable {C n ι : Type} [NormedField C] [Fintype n] [DecidableEq n]

section Algebra
open Classical
variable {A B : Matrix n n C} {S : Set n}

def dS (S : Set n) (A : Matrix n n C) : C := (A.toSquareBlockProp (· ∈ S)).det

theorem Maps.det (h : Maps A S S) : dS S A * dS Sᶜ A = A.det := by rw [twoBlockTriangular_det A (· ∈ S) h, dS, dS]; congr!
@[simp] theorem dS_one_eq_one : dS S (1 : Matrix n n C) = 1 := by rw [dS, toSquareBlockProp, toBlock_one_self, det_one]
omit [DecidableEq n] in
theorem Maps.block (h : Maps B S S) (P : n → Prop) : (A * B).toBlock P (· ∈ S) = A.toBlock P (· ∈ S) * B.toBlock (· ∈ S) (· ∈ S) := by
  rw [toBlock_mul_eq_add _ (· ∈ S), show B.toBlock (· ∉ S) (· ∈ S) = 0 from Matrix.ext fun a b => h a a.2 b b.2]; simp
theorem Maps.subspaceDet_mul (h : Maps B S S) : dS S (A * B) = dS S A * dS S B := by simp only [dS, toSquareBlockProp, h.block, det_mul]
omit [Fintype n] in
theorem maps_diag (d : n → C) : Maps (diagonal d) S S := fun _ a _ b => diagonal_apply_ne _ fun e => a (e ▸ b)
theorem Maps.cancel (h : Maps (A * B) S S) (k : Maps B S S) (d : B.det ≠ 0) : Maps A S S := fun a ha b hb =>
  congrFun (eq_zero_of_vecMul_eq_zero (v := fun b : {b // b ∈ S} => A a b) (left_ne_zero_of_mul (k.det.trans_ne d))
    (funext fun c => (congrFun₂ (k.block (A := A) (· ∉ S)) ⟨a, ha⟩ c).symm.trans (h a ha c c.2))) ⟨b, hb⟩

theorem coord_mem {W : Submodule C (n → C)} {d : n → C} (hd : Function.Injective d) (h : ∀ v ∈ W, diagonal d *ᵥ v ∈ W) {v} (hv : v ∈ W)
    {a} (z : v a ≠ 0) : Pi.single a 1 ∈ W := by
  have (J : Finset n) : (fun c => (∏ b ∈ J, (d c - d b)) * v c) ∈ W := by
    induction J using Finset.cons_induction with
    | empty => simpa
    | cons b J _ ih =>
      convert sub_mem (h _ ih) (W.smul_mem (d b) ih) using 2
      simp only [Finset.prod_cons, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  rw [← W.smul_mem_iff (s := (∏ b ∈ {a}ᶜ, (d a - d b)) * v a) (by simp [z, Finset.prod_eq_zero_iff, sub_eq_zero, hd.eq_iff])]
  convert this {a}ᶜ using 2 with c
  by_cases e : c = a <;> simp [e, Finset.prod_eq_zero_iff, sub_eq_zero, hd.eq_iff]

theorem isUnit_mat {A : ι → Matrix n n C} : IsUnit A ↔ ∀ i, (A i).det ≠ 0 := by simp [Pi.isUnit_iff, isUnit_iff_isUnit_det]

def Red (g : Set (ι → Matrix n n C)) (i : ι) : Prop :=
  ∃ W : Submodule C (n → C), (∃ v ∈ W, v ≠ 0) ∧ (∃ v, v ∉ W) ∧ ∀ Z ∈ g, ∀ v ∈ W, Z i *ᵥ v ∈ W

theorem Red.conj {g g' : Set (ι → Matrix n n C)} {i} (h : Red g i) (e : A * B = 1) (k : ∀ Z' ∈ g', ∃ Z ∈ g, A * Z' i = Z i * A) : Red g' i := by
  obtain ⟨W, ⟨v, a, z⟩, ⟨w, b⟩, h⟩ := h
  refine ⟨W.comap A.mulVecLin, ⟨B *ᵥ v, by simpa [e], fun q => z (by simpa [e] using congr(A *ᵥ $q))⟩, ⟨B *ᵥ w, by simpa [e]⟩, fun Z' m v hv => ?_⟩
  obtain ⟨Z, m, e⟩ := k Z' m
  simpa [e] using h Z m _ hv

theorem IsVectorFunctionOver.dS {X : Type} {𝒜 : Subalgebra C (X → C)} {A : X → Matrix n n C} (h : IsVectorFunctionOver 𝒜 A) (S) : IsVectorFunctionOver 𝒜 fun x => dS S (A x) :=
  .det fun a b => h.entry a.1 b.1
end Algebra

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] {α : Chars G C}
include hp

theorem exists_mul_eq_mul_diagonal {X : Chars G C → Matrix n n C} (h : IsVectorFunctionOver (germ G C) X) {d : n → C} (hd : Function.Injective d) (e : X 1 = diagonal d) :
    ∃ Q : Chars G C → Matrix n n C, IsVectorFunctionOver (germ G C) Q ∧ Q 1 = 1 ∧ ∀ᶠ χ in tiny G C, ∃ d, Function.Injective d ∧ X χ * Q χ = Q χ * diagonal d := by
  have hq : IsVectorFunctionOver (germ G C) fun χ => (X χ).charpoly := by
    simp only [charpoly, det_apply', charmatrix_apply]
    refine .sum _ fun s => (IsVectorFunctionOver.const _).mul ?_
    rw [← Finset.prod_fn]
    exact Finset.prod_induction _ (IsVectorFunctionOver (germ G C)) (fun _ _ => .mul) (.const 1) fun a _ =>
      (IsVectorFunctionOver.const _).sub ((h.entry _ _).map (Algebra.linearMap C (Polynomial C)))
  have ne (a) : ∏ b ∈ Finset.univ.erase a, (d a - d b) ≠ 0 := by simp [Finset.prod_eq_zero_iff, sub_eq_zero, hd.eq_iff]
  have q1 : (X 1).charpoly = Lagrange.nodal .univ d := by rw [e, charpoly_diagonal]; rfl
  choose f hf f1 root using fun a => hensel hq (d := d a) (q1 ▸ Lagrange.eval_nodal_at_node (Finset.mem_univ a))
    (by rw [q1, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ a), Lagrange.eval_nodal]; exact ne a)
  refine ⟨fun χ => .of fun b a => (f a χ • 1 - X χ).adjugate b a * (∏ b ∈ Finset.univ.erase a, (d a - d b))⁻¹,
    .matrix fun b a => ((((hf a).smul (.const 1)).sub h).adjugate.entry b a).mul (.const _), ?_, ?_⟩
  · ext b a
    by_cases k : b = a <;> simp [e, f1, smul_one_eq_diagonal, k, ne]
    rw [k, one_apply_eq]
  filter_upwards [eventually_all.2 root, eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2 fun k : a ≠ b =>
    ((hf a).sub (hf b)).tendsto.eventually_ne (b₂ := 0) (by simpa [f1, sub_eq_zero, hd.eq_iff] using k)] with χ root inj
  refine ⟨(f · χ), fun a b e => by_contra fun k => inj a b k (sub_eq_zero.2 e), ?_⟩
  ext b a
  have := mul_adjugate (f a χ • 1 - X χ)
  rw [show (f a χ • 1 - X χ).det = 0 by simpa [eval_charpoly, smul_one_eq_diagonal] using root a, zero_smul, sub_mul, sub_eq_zero] at this
  rw [mul_diagonal, Matrix.mul_apply]
  simp only [of_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [← Matrix.mul_apply, ← this]; simp; ring

variable [IsAlgClosed C] [IsMulTorsionFree G]

structure Step (r : Rad C) (x x' α : Chars G C) (M : ℕ) (E A : Chars G C → Matrix n n C) : Prop where
  mem : (x' / x) ^ M ∈ bl G r
  sc : IsVectorFunctionOver (hol G r) A
  dv : DividesAlphaFree r α fun χ => (A χ).det
  eq : ∃ c : ℕ → ℕ → n → Cˣ, ∀ (m k j : ℕ) χ, χ = x ^ (m + M) * x' ^ k * α ^ j → χ ∈ bl G r →
    A χ * E χ = E (χ * (x' / x) ^ M) * diagonal fun a => (c m k a : C)

omit hp in
theorem pt_shift {H : Type} [CommGroup H] {x x' α χ : H} {M m k j : ℕ} (h : χ = x ^ (m + M) * x' ^ k * α ^ j) :
    χ * (x' / x) ^ M = x ^ m * x' ^ (k + M) * α ^ j := by
  rw [h, div_pow, ← mul_div_assoc, div_eq_iff_eq_mul, pow_add, pow_add]; simp only [mul_assoc, mul_comm, mul_left_comm]

theorem Step.comp {r x x' M N} {E A B : Chars G C → Matrix n n C} (b : Step r x x' α N E B) (a : Step r x x' α M E A) :
    Step r x x' α (M + N) E fun χ => B (χ * (x' / x) ^ M) * A χ := by
  obtain ⟨c, hc⟩ := a.eq; obtain ⟨d, hd⟩ := b.eq
  refine ⟨pow_add (x' / x) M N ▸ mul_mem a.mem b.mem, (b.sc.right a.mem).mul a.sc, by simpa using (b.dv.right a.mem).mul a.dv,
    fun m k => d m (k + M) * c (m + N) k, fun m k j χ e h => ?_⟩
  rw [add_comm M, ← add_assoc] at e
  rw [mul_assoc, hc _ _ _ _ e h, ← mul_assoc, hd _ _ _ _ (pt_shift e) (mul_mem h a.mem)]
  simp [mul_assoc, pow_add]

structure Loc (x : n → Chars G C) (α : Chars G C) (E : Chars G C → ι → Matrix n n C) (g : Chars G C → Set (ι → Matrix n n C)) : Prop where
  unit : ∀ᶠ χ in tiny G C, ∀ τ σ (m k j : ℕ), χ = x τ ^ m * x σ ^ k * α ^ j →
    IsUnit (E χ) ∧ ∀ d, ∃ Z ∈ g χ, Z * E χ = E χ * fun _ => diagonal d
  col : ∀ i, ∃ E' : Chars G C → Matrix n n C, IsVectorFunctionOver (germ G C) E' ∧ E' 1 = E 1 i ∧
    ∀ σ, ∀ᶠ q in nr, ∀ a, ∀ ρ ≠ σ, E' (x σ ^ q.1 * α ^ q.2) a ρ = E (x σ ^ q.1 * α ^ q.2) i a ρ
  ext : ∀ᶠ r in atBot, ∀ χ ∈ bl G r, ∀ Z ∈ g χ, ∃ s, IsVectorFunctionOver (hol G r) s ∧ s χ = Z ∧ ∀ ψ ∈ bl G r, s ψ ∈ g ψ
  shift : ∀ τ σ, τ ≠ σ → ∀ᶠ r in atBot, ∀ᶠ M in dv, ∃ A : Chars G C → ι → Matrix n n C, (∀ i, Step r (x τ) (x σ) α M (E · i) (A · i)) ∧
    ∀ χ ∈ bl G r, IsUnit (A χ) → ∀ Z ∈ g (χ * (x σ / x τ) ^ M), ∃ Z' ∈ g χ, A χ * Z' = Z * A χ

theorem eventually_pow_mul_pow_mem_characterBall (x x' α : Chars G C) (r) : ∀ᶠ M in dv, 0 < M ∧ ∀ m k j, M ∣ m → M ∣ k → M ∣ j → x ^ m * x' ^ k * α ^ j ∈ bl G r := by
  filter_upwards [(eventually_gt_atTop 0).filter_mono divisibleFilter_le_atTop, eventually_pow_mem_characterBall x r, eventually_pow_mem_characterBall x' r, eventually_pow_mem_characterBall α r] with M h a b c
  refine ⟨h, ?_⟩
  rintro _ _ _ ⟨m, rfl⟩ ⟨k, rfl⟩ ⟨j, rfl⟩
  simp only [pow_mul]; exact mul_mem (mul_mem (pow_mem a _) (pow_mem b _)) (pow_mem c _)

namespace Loc
variable [Fintype ι] {x : n → Chars G C} {E : Chars G C → ι → Matrix n n C} {g} (L : Loc x α E g) {i j : ι}
include L

theorem conj {Q P : Chars G C → ι → Matrix n n C} (hQ : IsVectorFunctionOver (germ G C) Q) (hP : IsVectorFunctionOver (germ G C) P) (e : ∀ᶠ χ in tiny G C, Q χ * P χ = 1) :
    Loc x α (fun χ => P χ * E χ) fun χ => (P χ * · * Q χ) '' g χ := by
  have e' : ∀ᶠ χ in tiny G C, ∀ Y, Q χ * (P χ * Y) = Y := e.mono fun _ h Y => by rw [← mul_assoc, h, one_mul]
  refine ⟨?_, fun i => ?_, ?_, fun τ σ ne => ?_⟩
  · filter_upwards [L.unit, e, e'] with χ u e e' τ σ m k j h
    obtain ⟨u, t⟩ := u τ σ m k j h
    exact ⟨.mul (isUnit_mat.2 fun i => det_ne_zero_of_left_inverse (congrFun e i)) u, fun d =>
      let ⟨Z, m, h⟩ := t d; ⟨_, ⟨Z, m, rfl⟩, by simp only [mul_assoc, e', h]⟩⟩
  · obtain ⟨E', a, b, c⟩ := L.col i
    exact ⟨_, (hP.app i).mul a, by simp [b], fun σ => (c σ).mono fun q h a ρ ne => by simp [Matrix.mul_apply, h _ ρ ne]⟩
  · filter_upwards [L.ext, hQ.small, hP.small] with r h a b χ m
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨s, c, rfl, k⟩ := h χ m Z hZ
    exact ⟨_, (b.mul c).mul a, rfl, fun ψ m => ⟨_, k ψ m, rfl⟩⟩
  filter_upwards [L.shift τ σ ne, hQ.small, hP.small, eventually_characterBall_forall e, eventually_characterBall_forall e'] with r h a b e e'
  filter_upwards [h, eventually_pow_mem_characterBall (x σ / x τ) r] with M ⟨A, s, k⟩ y
  refine ⟨fun χ => P (χ * (x σ / x τ) ^ M) * A χ * Q χ, fun i => ⟨y, (((b.app i).right y).mul (s i).sc).mul (a.app i), ?_, ?_⟩, ?_⟩
  · have d (χ) (m : χ ∈ bl G r) : (Q χ i).det * (P χ i).det = 1 := by simpa using congr(($(e χ m) i).det)
    have a := IsVectorFunctionOver.det (a.app i).entry; have b := IsVectorFunctionOver.det (b.app i).entry
    simpa using (((DividesAlphaFree.one.of_dvd b a fun χ m => (mul_comm _ _).trans (d χ m)).right y).mul (s i).dv).mul (DividesAlphaFree.one.of_dvd a b d)
  · refine (s i).eq.imp fun c h m k j χ q mem => ?_
    have : Q χ i * (P χ i * E χ i) = E χ i := congrFun (e' χ mem (E χ)) i
    simp only [Pi.mul_apply, mul_assoc, this, h m k j χ q mem]
  rintro χ m u _ ⟨Z, hZ, rfl⟩
  obtain ⟨Z', h, q⟩ := k χ m (isUnit_mat.2 fun i z => isUnit_mat.1 u i (by simp [z])) Z hZ
  refine ⟨_, ⟨Z', h, rfl⟩, ?_⟩
  simp only [mul_assoc, e' χ m, e' _ (mul_mem m y)]
  rw [← mul_assoc (A χ), q, mul_assoc]

theorem unit_nr (τ) : ∀ᶠ q in nr, IsUnit (E (x τ ^ q.1 * α ^ q.2)) ∧
    ∀ d, ∃ Z ∈ g (x τ ^ q.1 * α ^ q.2), Z * E (x τ ^ q.1 * α ^ q.2) = E (x τ ^ q.1 * α ^ q.2) * fun _ => diagonal d :=
  ((nr_tiny (x τ) α).eventually L.unit).mono fun q h => h τ τ q.1 0 q.2 (by simp)

theorem sec {Z} (h : Z ∈ g 1) : ∃ s, IsVectorFunctionOver (germ G C) s ∧ s 1 = Z ∧ ∀ᶠ χ in tiny G C, s χ ∈ g χ :=
  have := nonempty_rad p C
  let ⟨r, k⟩ := L.ext.exists; (k 1 (one_mem _) Z h).imp fun _ k => ⟨k.1.toGerm, k.2.1, (tiny_mem r).mono k.2.2⟩

theorem tame_of_diag (one : E 1 i = 1) (dg : ∀ᶠ χ in tiny G C, ∃ Z ∈ g χ, ∃ d, Function.Injective d ∧ Z i = diagonal d)
    (red : ∀ᶠ r in atBot, ∃ᶠ χ in gen G r, Red (g χ) i) : ∃ τ, Tame fun m j => (E (x τ ^ m * α ^ j) i).det := by
  classical
  have := nonempty_rad p C
  obtain ⟨r, red, dg, ext, sh⟩ := (red.and ((eventually_characterBall_forall dg).and (L.ext.and (eventually_all.2 fun τ => eventually_all.2 fun σ =>
    eventually_imp_distrib_left.2 (L.shift τ σ))))).exists
  let Inv (χ) (S : Set n) := ∀ Z ∈ g χ, Maps (Z i) S S
  have all {S} (h : ∃ᶠ χ in gen G r, Inv χ S) : ∀ χ ∈ bl G r, Inv χ S := fun χ m Z hZ a ha b hb => by
    obtain ⟨s, hs, rfl, k⟩ := ext χ m Z hZ
    exact ((hs.app i).entry a b).eq_zero ((h.and_eventually (gen_mem G r)).mono fun ψ h => h.1 _ (k ψ h.2) a ha b hb) m
  have co {χ} (m : χ ∈ bl G r) {W : Submodule C (n → C)} (h : ∀ Z ∈ g χ, ∀ v ∈ W, Z i *ᵥ v ∈ W) :
      (∀ v ∈ W, ∀ a, v a ≠ 0 → Pi.single a 1 ∈ W) ∧ Inv χ {a | Pi.single a 1 ∈ W} := by
    obtain ⟨Z, hZ, d, hd, e⟩ := dg χ m
    have := fun v hv a => coord_mem (v := v) (a := a) hd (e ▸ h Z hZ) hv
    exact ⟨this, fun Z hZ a ha b hb => by_contra fun z => ha (this _ (h Z hZ _ hb) a (by simpa using z))⟩
  obtain ⟨S, hS⟩ : ∃ S : Set n, ∃ᶠ χ in gen G r, ((∃ a, a ∈ S) ∧ ∃ a, a ∉ S) ∧ Inv χ S := by
    refine frequently_exists.1 ((red.and_eventually (gen_mem G r)).mono ?_)
    rintro χ ⟨⟨W, ⟨v, a, z⟩, ⟨w, b⟩, h⟩, m⟩
    refine ⟨_, ⟨(Function.ne_iff.1 z).imp ((co m h).1 v a), ?_⟩, (co m h).2⟩
    by_contra! k
    exact b (by rw [pi_eq_sum_univ' w]; exact sum_mem fun a _ => W.smul_mem _ (k a))
  obtain ⟨⟨τ, hτ⟩, σ, hσ⟩ := hS.exists.choose_spec.1
  obtain ⟨M, ⟨A, st, tr⟩, M0, mem⟩ := ((sh τ σ fun e => hσ (e ▸ hτ)).and (eventually_pow_mul_pow_mem_characterBall (x τ) (x σ) α r)).exists
  have y := (st i).mem
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm n, ∀ᶠ χ in gen G r, ∀ b, A χ i (s b) b ≠ 0 := by
    obtain ⟨χ, z, m⟩ := ((st i).dv.ne.and (gen_mem G r)).exists
    rw [det_apply'] at z
    obtain ⟨s, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    exact ⟨s, eventually_all.2 fun b => ((st i).sc.entry _ _).gen_ne m (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) b (by simp))⟩
  have next {S} (h : ∀ χ ∈ bl G r, Inv χ S) : (∀ χ ∈ bl G r, Inv χ (s '' S)) ∧ ∀ χ ∈ bl G r, Maps (A χ i) S (s '' S) := by
    suffices k : ∀ᶠ χ in gen G r, Inv (χ * (x σ / x τ) ^ M) (s '' S) ∧ Maps (A χ i) S (s '' S) from
      ⟨all ((gen_right (inv_mem y) k).frequently.mono fun _ k => by simpa using k.1),
        fun χ m a ha b hb => ((st i).sc.entry a b).eq_zero (k.frequently.mono fun _ k => k.2 a ha b hb) m⟩
    filter_upwards [hs, gen_mem G r, eventually_all.2 fun i => (st i).dv.ne] with χ hs m u
    let W := (Pi.spanSubset C S).map (A χ i).mulVecLin
    obtain ⟨c, inv⟩ := co (mul_mem m y) (W := W) (by
      rintro Z hZ _ ⟨v, hv, rfl⟩
      obtain ⟨Z', hZ', e⟩ := tr χ m (isUnit_mat.2 u) Z hZ
      refine ⟨Z' i *ᵥ v, Pi.mem_spanSubset_iff.2 fun a ha => Finset.sum_eq_zero fun b _ => ?_, by simpa using congr($e i *ᵥ v)⟩
      exact mul_eq_zero.2 ((em (b ∈ S)).imp (h χ m Z' hZ' a ha b) (Pi.mem_spanSubset_iff.1 hv b)))
    have mp : Maps (A χ i) S {a | Pi.single a 1 ∈ W} := fun a ha b hb => by_contra fun z =>
      ha (c _ ⟨Pi.single b 1, Submodule.subset_span ⟨b, hb, by simp⟩, rfl⟩ a (by simpa using z))
    rw [show s '' S = {a | Pi.single a 1 ∈ W} from Set.eq_of_subset_of_ncard_le
      (Set.image_subset_iff.2 fun b hb => by_contra fun k => hs b (mp _ k b hb)) (by
        rw [Set.ncard_image_of_injective _ s.injective, ← Pi.dim_spanSubset (R := C), ← Pi.dim_spanSubset (R := C)]
        exact (Submodule.finrank_mono (t := W) (Submodule.span_le.2 (by rintro _ ⟨a, h, rfl⟩; simpa using h))).trans (Submodule.finrank_map_le ..))]
    exact ⟨inv, mp⟩
  have iter (k : ℕ) : (∀ χ ∈ bl G r, Inv χ (⇑(s ^ k) '' S)) ∧
      ∃ B, Step r (x τ) (x σ) α (M * k) (E · i) B ∧ ∀ χ ∈ bl G r, Maps (B χ) S (⇑(s ^ k) '' S) := by
    induction k with
    | zero =>
      rw [pow_zero, Equiv.Perm.coe_one, Set.image_id]
      exact ⟨all (hS.mono fun _ h => h.2), fun _ => 1, ⟨by simp, .const _, by simpa using DividesAlphaFree.one, 1, by simp⟩, fun _ _ => maps_diag _⟩
    | succ k ih =>
      obtain ⟨h, B, b, mp⟩ := ih
      rw [pow_succ', Equiv.Perm.coe_mul, Set.image_comp]
      exact ⟨(next h).1, _, (st i).comp b, fun χ m => ((next h).2 _ (mul_mem m b.mem)).mul (mp χ m)⟩
  obtain ⟨-, B, b, mp⟩ := iter (orderOf s)
  rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, Set.image_id] at mp
  obtain ⟨E', hE, e1, col⟩ := L.col i
  rw [one] at e1
  have start : ∀ᶠ q in nr, Maps (E (x τ ^ q.1 * α ^ q.2) i) S S := by
    filter_upwards [L.unit_nr τ, col τ, (nr_tiny (x τ) α).eventually ((tiny_mem r).and
      (eventually_all.2 fun a => (hE.entry a a).tendsto.eventually_ne (b₂ := 0) (by simp [e1])))] with q
    generalize x τ ^ q.1 * α ^ q.2 = χ
    rintro ⟨u, t⟩ col ⟨m, z⟩
    replace u := (isUnit_mat.1 u i).isUnit
    refine Maps.cancel (B := (E χ i)⁻¹) (by rw [mul_nonsing_inv _ u]; exact maps_diag _) (fun a ha b hb => ?_) (by simpa using u)
    obtain ⟨Z, hZ, e⟩ := t (Pi.single a 1)
    have := all (hS.mono fun _ h => h.2) χ m Z hZ a ha b hb
    rw [← mul_nonsing_inv_cancel_right _ (Z i) u, show Z i * E χ i = E χ i * diagonal (Pi.single a 1) from congrFun e i, Matrix.mul_apply] at this
    simpa [Pi.single_apply, ← col a a fun e => ha (e ▸ hτ), z] using this
  have same {T : Set n} {σ} (h : σ ∉ T) : ∀ᶠ q in nr, dS T (E' (x σ ^ q.1 * α ^ q.2)) = dS T (E (x σ ^ q.1 * α ^ q.2) i) :=
    (col σ).mono fun q e => congrArg Matrix.det (Matrix.ext fun a b => e a b fun k => h (k ▸ b.2))
  obtain ⟨c, hc⟩ := b.eq
  have t1 : Tame fun m j => dS S (E (x τ ^ m * α ^ j) i) := by
    refine tame_of_shift (Nat.mul_pos M0 (orderOf_pos s)) b.mem (b.dv.of_dvd (b.sc.dS S) (b.sc.dS Sᶜ) fun χ m => (mp χ m).det) .one
      (fun m k => (dS S (diagonal fun a => (c m k a : C)))⁻¹) (fun χ v => Maps (E χ i) S S ∧ v = dS S (E χ i)) ?_ (hE.dS S) (by simp [e1])
      ((same hσ).mono fun q e v h => h.2.trans e.symm) (start.mono fun _ h => ⟨h, rfl⟩)
    rintro m k j dm dk dj χ e _ ⟨h, rfl⟩
    have mem : χ ∈ bl G r := e ▸ mem _ _ _ (dvd_of_mul_right_dvd (dm.add dvd_rfl)) (dvd_of_mul_right_dvd dk) (dvd_of_mul_right_dvd dj)
    have z : (diagonal fun a => (c m k a : C)).det ≠ 0 := by simp [Finset.prod_eq_zero_iff]
    refine ⟨Maps.cancel (hc m k j χ e mem ▸ (mp χ mem).mul h) (maps_diag _) z, ?_⟩
    rw [div_one, mul_assoc, ← h.subspaceDet_mul, hc m k j χ e mem, (maps_diag _).subspaceDet_mul, mul_comm,
      mul_inv_cancel_right₀ (left_ne_zero_of_mul ((maps_diag _).det.trans_ne z))]
  refine ⟨τ, (t1.mul (.germ (hE.dS Sᶜ) (by simp [e1]) (x τ) α)).congr ?_⟩
  filter_upwards [start, same (T := Sᶜ) (not_not.2 hτ)] with q h e
  rw [e, h.det]

variable [Nontrivial n]

theorem unit_one : IsUnit (E 1) ∧ ∀ d, ∃ Z ∈ g 1, Z * E 1 = E 1 * fun _ => diagonal d :=
  at_one L.unit (Classical.arbitrary n) (Classical.arbitrary n) 0 0 0 (by simp)

theorem tame_of_red (red : ∀ᶠ r in atBot, ∃ᶠ χ in gen G r, Red (g χ) i) : ∃ τ, Tame fun m j => (E (x τ ^ m * α ^ j) i).det := by
  obtain ⟨d⟩ : Nonempty (n ↪ C) := ⟨((Fintype.equivFin n).toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding C)⟩
  have u := (isUnit_mat.1 L.unit_one.1 i).isUnit
  obtain ⟨Z, hZ, e⟩ := L.unit_one.2 d
  obtain ⟨s, hs, rfl, mem⟩ := L.sec hZ
  obtain ⟨Q, hQ, q1, dg⟩ : ∃ Q : Chars G C → Matrix n n C, IsVectorFunctionOver (germ G C) Q ∧ Q 1 = E 1 i ∧
      ∀ᶠ χ in tiny G C, ∃ d, Function.Injective d ∧ s χ i * Q χ = Q χ * diagonal d := by
    obtain ⟨Q, hQ, q1, dg⟩ := exists_mul_eq_mul_diagonal ((IsVectorFunctionOver.const (E 1 i)⁻¹).mul ((hs.app i).mul (.const (E 1 i)))) d.injective
      (by rw [show s 1 i * E 1 i = E 1 i * diagonal d from congrFun e i, nonsing_inv_mul_cancel_left _ _ u])
    exact ⟨_, (IsVectorFunctionOver.const (E 1 i)).mul hQ, by simp [q1], dg.mono fun χ => Exists.imp fun d h => ⟨h.1, by
      simp only [mul_assoc, ← h.2, mul_nonsing_inv_cancel_left _ _ u]⟩⟩
  rw [← q1] at u
  have z := ((IsVectorFunctionOver.det hQ.entry).tendsto.eventually_ne u.ne_zero).mono fun _ h => h.isUnit
  obtain ⟨τ, t⟩ := (L.conj (Q := fun χ _ => Q χ) (P := fun χ _ => (Q χ)⁻¹) (.pi fun _ => hQ) (.pi fun _ => hQ.matInv u.ne_zero)
    (z.mono fun χ h => funext fun _ => mul_nonsing_inv _ h)).tame_of_diag (i := i) (by simp only [Pi.mul_apply, ← q1, nonsing_inv_mul _ u])
    (by
      filter_upwards [z, dg, mem] with χ z ⟨d, a, b⟩ m
      exact ⟨_, ⟨_, m, rfl⟩, d, a, by simp only [Pi.mul_apply, mul_assoc, b, nonsing_inv_mul_cancel_left _ _ z]⟩)
    (by
      filter_upwards [red, eventually_characterBall_forall z] with r h z
      refine (h.and_eventually (gen_mem G r)).mono fun χ h => h.1.conj (mul_nonsing_inv _ (z χ h.2)) ?_
      rintro _ ⟨Z, m, rfl⟩
      exact ⟨Z, m, by simp only [Pi.mul_apply, mul_assoc, mul_nonsing_inv_cancel_left _ _ (z χ h.2)]⟩)
  exact ⟨τ, ((Tame.germ (.det hQ.entry) u.ne_zero (x τ) α).mul t).congr (((nr_tiny (x τ) α).eventually z).mono fun q z => by
    rw [← det_mul, Pi.mul_apply, mul_nonsing_inv_cancel_left _ _ z])⟩

theorem tame_of_link (τ : n) (onto : ∀ Y, ∃ Z ∈ g 1, Z j = Y)
    (link : ∀ᶠ q in nr, ∃ l : n → n → C, (∀ a, l a a = 1) ∧ (∀ a b, l a b * l b a = 1) ∧ ∀ Z ∈ g (x τ ^ q.1 * α ^ q.2), ∀ Y,
      Z * E (x τ ^ q.1 * α ^ q.2) = E (x τ ^ q.1 * α ^ q.2) * Y → ∀ a b, a ≠ b → Y i a b = l a b * Y j a b) :
    ∃ N > 0, Tame fun m k => ((E (x τ ^ m * α ^ k) i).det / (E (x τ ^ m * α ^ k) j).det) ^ (N : ℕ) := by
  obtain ⟨l, link⟩ := Filter.skolem.1 link
  suffices h : ∀ ρ, Tame fun m k => (E (x τ ^ m * α ^ k) i).det / (E (x τ ^ m * α ^ k) j).det * ∏ a, l (m, k) a ρ by
    refine ⟨Fintype.card n + Fintype.card n, by simp [Fintype.card_pos], ((Tame.prod .univ h).mul (.prod .univ h)).congr (link.mono fun q h => ?_)⟩
    have : (∏ b, ∏ a, l q a b) * ∏ b, ∏ a, l q a b = 1 := by
      nth_rw 1 [Finset.prod_comm]; simp only [← Finset.prod_mul_distrib, h.2.1, Finset.prod_const_one]
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm, this, Finset.prod_const, mul_one, pow_add]; rfl
  intro ρ
  let Rel (χ) (v : C) := ∃ l : n → C, l ρ = 1 ∧ (∀ Z ∈ g χ, ∀ Y, Z * E χ = E χ * Y → ∀ a ≠ ρ, Y i a ρ = l a * Y j a ρ) ∧
    v = (E χ i).det / (E χ j).det * ∏ a, l a
  have start := link.mono fun q h => show Rel (x τ ^ q.1 * α ^ q.2) _ from ⟨(l q · ρ), h.1 ρ, fun Z m Y e a => h.2.2 Z m Y e a ρ, rfl⟩
  obtain ⟨U, hU, fin⟩ : ∃ U, IsVectorFunctionOver (germ G C) U ∧ ∀ σ, ρ ≠ σ → ∀ᶠ q in nr, ∀ v, Rel (x σ ^ q.1 * α ^ q.2) v → v = U (x σ ^ q.1 * α ^ q.2) := by
    choose E' hE e1 col using L.col
    choose Z hZ zj using fun a => onto (E 1 j * single a ρ 1 * (E 1 j)⁻¹)
    choose s hs s1 mem using fun a => L.sec (hZ a)
    have u := isUnit_mat.1 L.unit_one.1 j
    let K (k χ) : Matrix n n C := .of fun b a => ((if a = ρ then 1 else s a χ k) * E' k χ) b ρ
    have hK (k) : IsVectorFunctionOver (germ G C) fun χ => (K k χ).det := .det fun b a =>
      (IsVectorFunctionOver.mul (s := fun χ => if a = ρ then 1 else s a χ k) (by split_ifs; exacts [.const _, (hs a).app k]) (hE k)).entry b ρ
    have k1 : (K j 1).det ≠ 0 := by
      convert u using 2; ext b a
      by_cases e : a = ρ <;> simp [K, e, e1, s1, zj, u]
    refine ⟨_, (hK i).mul ((hK j).inv k1), fun σ ne => ?_⟩
    filter_upwards [L.unit_nr σ, eventually_all.2 (col · σ),
      (nr_tiny (x σ) α).eventually ((eventually_all.2 mem).and ((hK j).tendsto.eventually_ne k1))] with q
    generalize x σ ^ q.1 * α ^ q.2 = χ
    rintro ⟨u, -⟩ col ⟨mem, z⟩ _ ⟨l, l1, h, rfl⟩
    choose Y hY using fun a => u.dvd (a := s a χ * E χ)
    let T (k) : Matrix n n C := .of fun b a => (if a = ρ then 1 else Y a k) b ρ
    have e (k) : K k χ = E χ k * T k := by
      ext b a
      have : (if a = ρ then 1 else s a χ k) * E χ k = E χ k * if a = ρ then 1 else Y a k := by
        split_ifs; exacts [by simp, congrFun (hY a) k]
      simpa only [K, T, of_apply, Matrix.mul_apply, col k _ ρ ne] using congrFun₂ this b ρ
    have : (T i).det = (diagonal l * T j).det := by
      rw [twoBlockTriangular_det (T i) (· = ρ) (by simp +contextual [T]), twoBlockTriangular_det (_ * _) (· = ρ) (by simp +contextual [T])]
      congr 2 <;> ext ⟨b, hb⟩ ⟨a, ha⟩
      · simp [toSquareBlockProp, T, ha, hb, l1]
      · simpa [toSquareBlockProp, T, ha] using h _ (mem a) _ (hY a) b hb
    have := isUnit_mat.1 u j
    rw [eq_mul_inv_iff_mul_eq₀ z]; simp only [e, det_mul, ‹(T i).det = _›, det_diagonal]; field_simp
  obtain ⟨σ, ne⟩ := exists_ne ρ
  have u1 : U 1 ≠ 0 := by
    obtain ⟨N, -, h⟩ := nr_iff.1 ((fin σ ne.symm).and (start.and link))
    obtain ⟨a, b, -, c, -⟩ := h 0 0 (dvd_zero _) (dvd_zero _)
    simp only [pow_zero, mul_one] at a b
    simp [← a _ b, isUnit_mat.1 L.unit_one.1, Finset.prod_eq_zero_iff, fun a => left_ne_zero_of_mul_eq_one (c a ρ)]
  obtain rfl | ρτ := eq_or_ne ρ τ
  swap; · exact (Tame.germ hU u1 (x τ) α).congr (((fin τ ρτ).and start).mono fun q h => (h.1 _ h.2).symm)
  have := nonempty_rad p C
  obtain ⟨r, sh, un⟩ := ((L.shift ρ σ ne.symm).and (eventually_characterBall_forall L.unit)).exists
  obtain ⟨M, ⟨A, st, tr⟩, M0, mem⟩ := (sh.and (eventually_pow_mul_pow_mem_characterBall (x ρ) (x σ) α r)).exists
  choose c hc using fun i => (st i).eq
  refine tame_of_shift M0 (st i).mem (st i).dv (st j).dv (fun m k => ((c j m k ρ : C) / c i m k ρ) ^ Fintype.card n) Rel ?_ hU u1 (fin σ ne.symm) start
  rintro m k t dm dk dt χ e _ ⟨l, l1, h, rfl⟩
  replace mem : χ ∈ bl G r := e ▸ mem _ _ _ (dm.add dvd_rfl) dk dt
  have u := (un χ mem _ _ _ _ _ e).1
  have u' := (un _ (mul_mem mem (st i).mem) _ _ _ _ _ (pt_shift e)).1
  replace hc : A χ * E χ = E (χ * (x σ / x ρ) ^ M) * fun i => diagonal fun a => (c i m k a : C) := funext fun i => hc i m k t χ e mem
  have z (i) : ∏ a, (c i m k a : C) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  have d (i) : (A χ i).det * (E χ i).det = (E (χ * (x σ / x ρ) ^ M) i).det * ∏ a, (c i m k a : C) := by simpa using congr(($hc i).det)
  refine ⟨fun a => l a * (c i m k a / c j m k a) * (c j m k ρ / c i m k ρ), by simp [l1], fun Z hZ Y e a ha => ?_, ?_⟩
  · obtain ⟨Z', hZ', e'⟩ := tr χ mem (isUnit_mat.2 fun i => left_ne_zero_of_mul ((d i).trans_ne (mul_ne_zero (isUnit_mat.1 u' i) (z i)))) Z hZ
    obtain ⟨Y', hY⟩ := u.dvd (a := Z' * E χ)
    have : (Y * fun i => diagonal fun a => (c i m k a : C)) = (fun i => diagonal fun a => (c i m k a : C)) * Y' := u'.mul_left_cancel (by
      rw [← mul_assoc, ← e, mul_assoc, ← hc, ← mul_assoc, ← e', mul_assoc, hY, ← mul_assoc, hc, mul_assoc])
    have q (i) : Y i a ρ = c i m k a * Y' i a ρ / c i m k ρ := eq_div_of_mul_eq (by simp) (by simpa using congr($this i a ρ))
    rw [q, q, h Z' hZ' Y' hY a ha]; field_simp
  · rw [mul_assoc, ← mul_assoc (_ / _), div_mul_div_comm, d, d, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_div_distrib, Finset.card_univ]
    ring

end Loc
end ArtinSoluble.L.Blk.Dens
