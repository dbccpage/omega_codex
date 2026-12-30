import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Filter Function IsLocalRing
namespace ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
variable (Λ : Type) {A M M' ι κ P : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing A] [Algebra Λ A] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']

def Bdd (x : ι → M) : Prop := ∃ B : Submodule Λ M, B.FG ∧ ∀ i, x i ∈ B
def TendsToZeroInFinite (l : Filter ι) (x : ι → M) : Prop := ∃ B : Submodule Λ M, B.FG ∧ ∀ n : ℕ, ∀ᶠ i in l, x i ∈ maximalIdeal Λ ^ n • B
def fs (x : ι → M) : M := Classical.epsilon (FSum Λ x)

variable {Λ} {l : Filter ι} {x x' : ι → M} {a b : ι → A} {y z : M} {B : Submodule Λ M}

theorem Bdd.map (h : Bdd Λ x) (f : M →ₗ[Λ] M') : Bdd Λ fun i => f (x i) := let ⟨_, a, b⟩ := h; ⟨_, a.map f, fun i => Submodule.mem_map_of_mem (b i)⟩
theorem bdd_alg (c : ι → Λ) : Bdd Λ fun i => algebraMap Λ A (c i) := .map ⟨⊤, Module.Finite.fg_top, fun _ => trivial⟩ (Algebra.linearMap Λ A)

namespace TendsToZeroInFinite
theorem of_eq (h : TendsToZeroInFinite Λ l x) (e : ∀ i, x' i = x i) : TendsToZeroInFinite Λ l x' := funext e ▸ h
theorem zero (h : ∀ᶠ i in l, x i = 0) : TendsToZeroInFinite Λ l x := ⟨⊥, Submodule.fg_bot, by simpa⟩
theorem map (h : TendsToZeroInFinite Λ l x) (f : M →ₗ[Λ] M') : TendsToZeroInFinite Λ l fun i => f (x i) :=
  let ⟨_, a, b⟩ := h; ⟨_, a.map f, fun n => (b n).mono fun _ m => by rw [← Submodule.map_smul'']; exact Submodule.mem_map_of_mem m⟩
theorem add (h : TendsToZeroInFinite Λ l x) (k : TendsToZeroInFinite Λ l x') : TendsToZeroInFinite Λ l fun i => x i + x' i :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := k; ⟨_, a.sup c, fun n => ((b n).and (d n)).mono fun _ m => by rw [Submodule.smul_sup]; exact Submodule.add_mem_sup m.1 m.2⟩
theorem smul (h : TendsToZeroInFinite Λ l x) (c : ι → Λ) : TendsToZeroInFinite Λ l fun i => c i • x i := h.imp fun _ h => ⟨h.1, fun n => (h.2 n).mono fun _ => Submodule.smul_mem _ _⟩
theorem comp (h : TendsToZeroInFinite Λ l x) {f : κ → ι} {l'} (t : Tendsto f l' l) : TendsToZeroInFinite Λ l' fun i => x (f i) := h.imp fun _ h => ⟨h.1, fun n => t.eventually (h.2 n)⟩
theorem sum {x : κ → ι → M} (h : ∀ k, TendsToZeroInFinite Λ l (x k)) (s : Finset κ) : TendsToZeroInFinite Λ l fun i => ∑ k ∈ s, x k i :=
  (Finset.sum_induction (s := s) x (TendsToZeroInFinite Λ l) (fun _ _ => add) (zero (by simp)) fun k _ => h k).of_eq (by simp)
theorem const_mul (h : TendsToZeroInFinite Λ l a) (c : A) : TendsToZeroInFinite Λ l fun i => c * a i := h.map (.mulLeft Λ c)
theorem mul_of (h : TendsToZeroInFinite Λ l a) {C : Submodule Λ A} (fg : C.FG) (k : ∀ᶠ i in l, b i ∈ C) : TendsToZeroInFinite Λ l fun i => a i * b i :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul fg, fun n => ((b n).and k).mono fun _ m => by rw [← smul_mul_assoc]; exact Submodule.mul_mem_mul m.1 m.2⟩
theorem mul (h : TendsToZeroInFinite Λ l a) (k : Bdd Λ b) : TendsToZeroInFinite Λ l fun i => a i * b i := let ⟨_, a, b⟩ := k; h.mul_of a (.of_forall b)
theorem mem {c : ι → Λ} (h : TendsToZeroInFinite Λ l c) (n : ℕ) : ∀ᶠ i in l, c i ∈ maximalIdeal Λ ^ n := let ⟨_, _, b⟩ := h; (b n).mono fun _ m => (Ideal.mul_le_inf m).1
theorem smul_bdd {c : ι → Λ} (h : TendsToZeroInFinite Λ l c) (k : Bdd Λ x) : TendsToZeroInFinite Λ l fun i => c i • x i :=
  k.imp fun _ k => ⟨k.1, fun n => (h.mem n).mono fun i m => Submodule.smul_mem_smul m (k.2 i)⟩

theorem both (h : TendsToZeroInFinite Λ cofinite x) : ∃ B : Submodule Λ M, B.FG ∧ (∀ i, x i ∈ B) ∧ ∀ n : ℕ, ∀ᶠ i in cofinite, x i ∈ maximalIdeal Λ ^ n • B := by
  obtain ⟨B, a, b⟩ := h
  refine ⟨_, a.sup (Submodule.fg_span ((eventually_cofinite.1 (b 0)).image x)), fun i => ?_, fun n => (b n).mono fun _ m => Submodule.smul_mono le_rfl le_sup_left m⟩
  by_cases m : x i ∈ B
  exacts [Submodule.mem_sup_left m, Submodule.mem_sup_right (Submodule.subset_span ⟨i, by simpa, rfl⟩)]

theorem pi [Fintype P] {I : P → Type} {x : ∀ v, I v → A} (h : ∀ v, TendsToZeroInFinite Λ cofinite (x v)) : TendsToZeroInFinite Λ cofinite fun α : ∀ v, I v => ∏ v, x v (α v) := by
  have (u) (s : Finset P) : TendsToZeroInFinite Λ (cofinite.comap (eval u)) fun α : ∀ v, I v => x u (α u) * ∏ v ∈ s, x v (α v) := by
    induction s using Finset.cons_induction with
    | empty => exact ((h u).comp tendsto_comap).of_eq (by simp)
    | cons v s n ih => exact (ih.mul ((h v).both.imp fun _ k => ⟨k.1, fun α => k.2.1 (α v)⟩)).of_eq fun _ => by rw [Finset.prod_cons]; ring
  choose B a b using fun u => this u {u}ᶜ
  refine ⟨_, Submodule.fg_iSup B a, fun n => ?_⟩
  rw [← coprodᵢ_cofinite]
  exact eventually_iSup.2 fun u => (b u n).mono fun α m => by dsimp only; rw [Fintype.prod_eq_mul_prod_compl u]; exact Submodule.smul_mono le_rfl (le_iSup B u) m
end TendsToZeroInFinite

theorem sum_sub_mem {s t : Finset ι} (le : s ⊆ t) (h : ∀ i ∉ s, x i ∈ B) : ∑ i ∈ t, x i - ∑ i ∈ s, x i ∈ B := by
  rw [← Finset.sum_sdiff_eq_sub le]; exact sum_mem fun i m => h i (Finset.mem_sdiff.1 m).2

theorem familySum_linearMap (h : FSum Λ x y) (f : M →ₗ[Λ] M') : FSum Λ (fun i => f (x i)) (f y) := (TendsToZeroInFinite.map h f).of_eq (by simp)

theorem fs_equiv (e : κ ≃ ι) (x : ι → M) : fs Λ (fun k => x (e k)) = fs Λ x := by
  have {ι κ : Type} (e : κ ≃ ι) {x : ι → M} {y} (h : FSum Λ x y) : FSum Λ (fun k => x (e k)) y :=
    (TendsToZeroInFinite.comp h (tendsto_finset_image_atTop_atTop e.apply_symm_apply)).of_eq fun s => by rw [Finset.sum_image e.injective.injOn]
  exact congrArg Classical.epsilon (funext fun y => propext ⟨fun h => by simpa using this e.symm h, this e⟩)

variable [IsNoetherianRing Λ]

theorem TendsToZeroInFinite.unique [l.NeBot] (h : TendsToZeroInFinite Λ l fun i => y - x i) (k : TendsToZeroInFinite Λ l fun i => z - x i) : y = z := by
  obtain ⟨B, a, b⟩ : TendsToZeroInFinite Λ l fun _ => y - z := (h.add (k.map (-.id))).of_eq (by simp)
  simp only [eventually_const] at b
  have := Module.Finite.iff_fg.2 a
  exact sub_eq_zero.1 (congrArg Subtype.val (IsHausdorff.haus' (I := maximalIdeal Λ) (⟨y - z, by simpa using b 0⟩ : B) fun n =>
    SModEq.zero.2 ((Submodule.mem_smul_top_iff ..).2 (b n))))

theorem fs_eq (h : FSum Λ x y) : fs Λ x = y := TendsToZeroInFinite.unique (Classical.epsilon_spec (p := FSum Λ x) ⟨y, h⟩) h

theorem fs_single (i : ι) (h : ∀ j ≠ i, x j = 0) : fs Λ x = x i :=
  fs_eq (TendsToZeroInFinite.zero ((eventually_ge_atTop {i}).mono fun s m => by rw [Finset.sum_eq_single_of_mem i (by simpa using m) fun j _ => h j, sub_self]))

@[simp] theorem fs_zero : fs Λ (fun _ : ι => (0 : M)) = 0 := fs_eq (TendsToZeroInFinite.zero (by simp))

variable [IsAdicComplete (maximalIdeal Λ) Λ]

theorem complete [Module.Finite Λ M] : IsAdicComplete (maximalIdeal Λ) M := ArtinSoluble.CA.isAdicComplete_of_finite _

theorem fs_spec (fg : B.FG) (h : ∀ n : ℕ, ∀ᶠ i in cofinite, x i ∈ maximalIdeal Λ ^ n • B) : FSum Λ x (fs Λ x) ∧
    ∀ (n : ℕ) (s : Finset ι), (∀ i ∉ s, x i ∈ maximalIdeal Λ ^ n • B) → fs Λ x - ∑ i ∈ s, x i ∈ maximalIdeal Λ ^ n • B := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ n : ℕ, ∀ᶠ s in atTop, y - ∑ i ∈ s, x i ∈ maximalIdeal Λ ^ n • B := by
    choose s hs using fun n => (eventually_cofinite.1 (h n)).exists_finset
    have mono {m n} (le : m ≤ n) : s m ⊆ s n := fun i k => (hs n i).2 fun h => (hs m i).1 k (Submodule.smul_mono_left (Ideal.pow_le_pow_right le) h)
    have key {n t} (le : s n ⊆ t) := sum_sub_mem (x := x) (B := maximalIdeal Λ ^ n • B) le fun i k => not_not.1 (mt (hs n i).2 k)
    have := Module.Finite.iff_fg.2 fg
    obtain ⟨y, hy⟩ := (complete (Λ := Λ) (M := B)).prec' (fun n => ⟨_, Submodule.smul_le_right (key (mono n.zero_le))⟩) fun le => .symm (by
      simpa [SModEq.sub_mem, Submodule.mem_smul_top_iff] using key (mono le))
    simp only [SModEq.sub_mem, Submodule.mem_smul_top_iff, Submodule.coe_sub] at hy
    exact ⟨y + ∑ i ∈ s 0, x i, fun n => (eventually_ge_atTop (s n)).mono fun t le => by convert neg_mem (add_mem (key le) (hy n)) using 1; abel⟩
  rw [fs_eq ⟨B, fg, hy⟩]
  refine ⟨⟨B, fg, hy⟩, fun n s k => ?_⟩
  obtain ⟨t, a, b⟩ := ((hy n).and (eventually_ge_atTop s)).exists
  simpa using add_mem a (sum_sub_mem b k)

theorem fs_mem (fg : B.FG) (h : ∀ n : ℕ, ∀ᶠ i in cofinite, x i ∈ maximalIdeal Λ ^ n • B) (m : ∀ i, x i ∈ B) : fs Λ x ∈ B := by
  simpa [m] using (fs_spec fg h).2 0 ∅

theorem fs_smul_mem {c : ι → Λ} (h : TendsToZeroInFinite Λ cofinite c) (fg : B.FG) (m : ∀ i, x i ∈ B) : (fs Λ fun i => c i • x i) ∈ B :=
  fs_mem fg (fun n => (h.mem n).mono fun i k => Submodule.smul_mem_smul k (m i)) fun i => B.smul_mem _ (m i)

theorem TendsToZeroInFinite.fsum (h : TendsToZeroInFinite Λ cofinite x) : FSum Λ x (fs Λ x) := let ⟨_, a, b⟩ := h; (fs_spec a b).1
theorem fs_map (h : TendsToZeroInFinite Λ cofinite x) (f : M →ₗ[Λ] M') : fs Λ (fun i => f (x i)) = f (fs Λ x) := fs_eq (familySum_linearMap h.fsum f)
theorem fs_mul (h : TendsToZeroInFinite Λ cofinite a) (c : A) : fs Λ (fun i => c * a i) = c * fs Λ a := fs_map h (.mulLeft Λ c)
theorem fs_add (h : TendsToZeroInFinite Λ cofinite x) (k : TendsToZeroInFinite Λ cofinite x') : fs Λ (fun i => x i + x' i) = fs Λ x + fs Λ x' :=
  fs_eq ((TendsToZeroInFinite.add h.fsum k.fsum).of_eq fun _ => by rw [Finset.sum_add_distrib]; abel)
theorem fs_sum {x : κ → ι → M} (h : ∀ k, TendsToZeroInFinite Λ cofinite (x k)) (s : Finset κ) : fs Λ (fun i => ∑ k ∈ s, x k i) = ∑ k ∈ s, fs Λ (x k) :=
  fs_eq ((TendsToZeroInFinite.sum (fun k => (h k).fsum) s).of_eq fun _ => by rw [Finset.sum_comm, Finset.sum_sub_distrib])

theorem fs_prod {x : ι × κ → M} (h : TendsToZeroInFinite Λ cofinite x) : (fs Λ fun i => fs Λ fun k => x (i, k)) = fs Λ x := by
  obtain ⟨B, a, b⟩ := h
  refine fs_eq ⟨B, a, fun n => ?_⟩
  obtain ⟨E, hE⟩ := (eventually_cofinite.1 (b n)).exists_finset
  filter_upwards [eventually_ge_atTop (E.image Prod.fst)] with s le
  have all := (fs_spec a b).2 n (s ×ˢ E.image Prod.snd) fun i => not_imp_comm.1 fun m => Finset.product_subset_product_left le (Finset.subset_product ((hE i).2 m))
  have row (i) := (fs_spec a fun n => (Prod.mk_right_injective i).tendsto_cofinite.eventually (b n)).2 n (E.image Prod.snd)
    fun k => not_imp_comm.1 fun m => Finset.mem_image_of_mem Prod.snd ((hE (i, k)).2 m)
  simpa [Finset.sum_product] using sub_mem all (sum_mem (t := s) fun i _ => row i)

theorem fs_assoc (h : TendsToZeroInFinite Λ cofinite a) {m : ι → κ → Λ} (hm : ∀ i, TendsToZeroInFinite Λ cofinite (m i)) {D : κ → A} (hD : Bdd Λ D) :
    (fs Λ fun i => a i * fs Λ fun k => m i k • D k) = fs Λ fun k => (fs Λ fun i => m i k • a i) * D k := by
  have N : TendsToZeroInFinite Λ cofinite fun q : ι × κ => m q.1 q.2 • (a q.1 * D q.2) := by
    obtain ⟨B, fg, mB, b⟩ := h.both
    obtain ⟨C, fg', mC⟩ := hD
    refine ⟨_, fg.mul fg', fun n => ((eventually_cofinite.1 (b n)).biUnion fun i _ => (eventually_cofinite.1 ((hm i).mem n)).image (Prod.mk i)).subset
      fun q ne => Set.mem_biUnion (x := q.1) (fun k => ne (Submodule.smul_mem (maximalIdeal Λ ^ n • (B * C)) _ ?_))
        ⟨q.2, fun k => ne (Submodule.smul_mem_smul k (Submodule.mul_mem_mul (mB _) (mC _))), rfl⟩⟩
    rw [← smul_mul_assoc]; exact Submodule.mul_mem_mul k (mC _)
  have := (fs_prod N).trans ((fs_prod (N.comp (Equiv.prodComm κ ι).injective.tendsto_cofinite)).trans (fs_equiv (.prodComm κ ι) fun q => m q.1 q.2 • (a q.1 * D q.2))).symm
  convert this using 3
  · rw [← fs_mul ((hm _).smul_bdd hD)]; simp
  · rw [mul_comm, ← fs_mul (h.smul _)]; simp [mul_comm]

theorem nul_cofinite_ite_single (i : ι) (y : M) : TendsToZeroInFinite Λ cofinite fun j => if j = i then y else 0 := .zero ((eventually_cofinite_ne i).mono fun _ h => if_neg h)

theorem fs_fibre (h : TendsToZeroInFinite Λ cofinite a) (f : ι → κ) : (fs Λ fun k => fs Λ fun i => if k = f i then a i else 0) = fs Λ a := by
  have e (i) := fs_single (Λ := Λ) (x := fun k => if k = f i then (1 : A) else 0) (f i) fun _ h => if_neg h
  simpa [e] using (fs_assoc h (fun i => nul_cofinite_ite_single (f i) 1) (bdd_alg 1)).symm

theorem fs_closed (h : TendsToZeroInFinite Λ cofinite x) (m : ∀ i, x i ∈ B) : fs Λ x ∈ B := by
  simpa [(Submodule.Quotient.mk_eq_zero B).2 (m _)] using (fs_map h B.mkQ).symm

theorem fs_pi [Fintype P] {I : P → Type} {x : ∀ v, I v → A} (h : ∀ v, TendsToZeroInFinite Λ cofinite (x v)) : (fs Λ fun α : ∀ v, I v => ∏ v, x v (α v)) = ∏ v, fs Λ (x v) := by
  have t : Tendsto (Fintype.piFinset (δ := I)) (.pi fun _ => atTop) atTop := tendsto_atTop.2 fun s =>
    (eventually_pi fun v => eventually_ge_atTop (s.image (· v))).mono fun _ k α m => Fintype.mem_piFinset.2 fun v => k v (Finset.mem_image_of_mem _ m)
  refine (TendsToZeroInFinite.comp (TendsToZeroInFinite.pi h).fsum t).unique ?_
  simp only [← Finset.prod_univ_sum]
  induction (Finset.univ : Finset P) using Finset.cons_induction with
  | empty => exact .zero (by simp)
  | cons v s n ih =>
    have k := TendsToZeroInFinite.comp (h v).fsum (tendsto_eval_pi (fun v => (atTop : Filter (Finset (I v)))) v)
    have ⟨_, a, b⟩ := k
    exact (((ih.const_mul (fs Λ (x v))).add (k.const_mul (∏ v ∈ s, fs Λ (x v)))).add
      ((ih.mul_of a ((b 0).mono fun _ m => Submodule.smul_le_right m)).const_mul (-1))).of_eq fun _ => by simp only [Finset.prod_cons]; ring

variable (Λ A ι) in
def bdd : Submodule A (ι → A) where
  carrier := {D | Bdd Λ D}
  zero_mem' := ⟨⊥, Submodule.fg_bot, by simp⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, fun i => Submodule.add_mem_sup (b i) (d i)⟩
  smul_mem' c _ h := Bdd.map h (.mulLeft Λ c)

end ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
