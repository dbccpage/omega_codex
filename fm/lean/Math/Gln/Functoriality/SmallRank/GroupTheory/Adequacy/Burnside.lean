import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section

open scoped Matrix Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.BurnsideAndUltralimits
variable {m : ℕ} {A : Type} [Field A] [IsAlgClosed A]

theorem schur_gen (hm : 0 < m) {H : Subgroup (GL (Fin m) A)}
    (h : ∀ V : Submodule A (Fin m → A), (∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (X : Matrix (Fin m) (Fin m) A) (e : ∀ g ∈ H, X * g.val = g.val * X) : ∃ a : A, X = a • 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine ⟨a, ?_⟩
  have hev : (X - a • 1) *ᵥ v = 0 := by
    have := hv.apply_eq_smul
    simp only [Matrix.toLin'_apply] at this
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, this]
  have st : ∀ g ∈ H, ∀ w ∈ LinearMap.ker (Matrix.toLin' (X - a • 1)),
      g.val *ᵥ w ∈ LinearMap.ker (Matrix.toLin' (X - a • 1)) := fun g hg w hw => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, show (X - a • 1) * g.val = g.val * (X - a • 1) by
      simp [sub_mul, mul_sub, e g hg], ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  rcases h _ st with h1 | h1
  · exfalso
    have : v ∈ LinearMap.ker (Matrix.toLin' (X - a • 1)) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hev
    rw [h1] at this
    exact hv.2 (by simpa using this)
  · have h2 := LinearMap.ker_eq_top.1 h1
    exact sub_eq_zero.1 (Matrix.toLin'.injective (h2.trans (map_zero _).symm))

theorem burnside_span_eq_top_of_irreducible (hm : 0 < m) {H : Subgroup (GL (Fin m) A)}
    (h : ∀ V : Submodule A (Fin m → A), (∀ g ∈ H, ∀ v ∈ V, g.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) = ⊤ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Subalgebra A (Module.End A (Fin m → A)) :=
    Algebra.adjoin A ((fun g : GL (Fin m) A => Matrix.toLin' g.val) '' (H : Set (GL (Fin m) A)))
  have hS : ∀ g ∈ H, Matrix.toLin' g.val ∈ S := fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩
  have : IsSimpleModule S (Fin m → A) := by
    refine (isSimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    rcases h (V.restrictScalars A) (fun g hg v hv => V.smul_mem ⟨_, hS g hg⟩ hv) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  have : Module.Finite (Module.End S (Fin m → A)) (Fin m → A) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have key : ∀ f : Module.End A (Fin m → A), f ∈ S := fun f => by
    obtain ⟨s, hs⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := S) (M := Fin m → A)
      { toFun := f, map_add' := f.map_add, map_smul' := fun c v => by
          obtain ⟨a, ha⟩ := schur_gen hm h (LinearMap.toMatrix' (c.restrictScalars A)) fun g hg => by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
            exact LinearMap.ext fun v => c.map_smul ⟨_, hS g hg⟩ v
          have hc : ∀ v, c v = a • v := fun v => by
            have := congrArg (fun Z => Matrix.toLin' Z v) ha
            simpa using this
          simp [hc] }
    have : f = s := LinearMap.ext fun v => (LinearMap.congr_fun hs v).symm
    exact this ▸ s.2
  refine eq_top_iff.2 fun X _ => ?_
  have hmul : ∀ g ∈ H, ∀ Y ∈ Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))),
      g.val * Y ∈ Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) :=
    fun g hg Y hY => by
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g', hg', rfl⟩ := hx
                  exact Submodule.subset_span ⟨_, H.mul_mem hg hg', by simp⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have h1 : (1 : Matrix (Fin m) (Fin m) A) ∈
      Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) :=
    Submodule.subset_span ⟨1, H.one_mem, by simp⟩
  have h2 : ∀ f ∈ S, ∀ Y ∈ Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))),
      LinearMap.toMatrix' f * Y ∈
        Submodule.span A ((fun g : GL (Fin m) A => g.val) '' (H : Set (GL (Fin m) A))) := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; simpa using hmul g hg
    | algebraMap a => intro Y hY; simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ a hY
    | add x y _ _ a b => intro Y hY; rw [map_add, add_mul]; exact add_mem (a Y hY) (b Y hY)
    | mul x y _ _ a b => intro Y hY; rw [LinearMap.toMatrix'_mul, mul_assoc]; exact a _ (b Y hY)
  simpa using h2 _ (key (Matrix.toLin' X)) 1 h1

end AutomorphyLifting.Q.BurnsideAndUltralimits

namespace AutomorphyLifting.Q

theorem propBurn : BurnsideIrreducibleSpans := by
  intro n l _ H h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · exact BurnsideAndUltralimits.burnside_span_eq_top_of_irreducible hn h

end AutomorphyLifting.Q
end
end
section

noncomputable section
namespace AutomorphyLifting.Q
namespace WeightBlockTraceIdentities

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem entry_zero_of_comm {d : ι → K} {y : Matrix ι ι K}
    (hy : y * Matrix.diagonal d = Matrix.diagonal d * y) {i j : ι} (hij : d i ≠ d j) : y i j = 0 := by
  have h := congrFun (congrFun hy i) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simp only [Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have h2 : (d i - d j) * y i j = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hij
  · exact h1

theorem comm_of_entries {d : ι → K} {y : Matrix ι ι K} (h : ∀ i j, d i ≠ d j → y i j = 0) :
    y * Matrix.diagonal d = Matrix.diagonal d * y := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : d i = d j
  · rw [hij, mul_comm]
  · rw [h i j hij]; simp

theorem eigenprojector_mul_apply_of_eq {d : ι → K} {μ : K} (M : Matrix ι ι K) {i j : ι} (h : d i = μ) :
    (eigenspaceProjector₂ d μ * M) i j = M i j := by
  classical
  unfold eigenspaceProjector₂
  rw [Matrix.diagonal_mul]; simp [h]

theorem eigenprojector_mul_apply_of_ne {d : ι → K} {μ : K} (M : Matrix ι ι K) {i j : ι} (h : d i ≠ μ) :
    (eigenspaceProjector₂ d μ * M) i j = 0 := by
  classical
  unfold eigenspaceProjector₂
  rw [Matrix.diagonal_mul]; simp [h]

theorem mul_eigenprojector_apply_of_eq {d : ι → K} {μ : K} (M : Matrix ι ι K) {i j : ι} (h : d j = μ) :
    (M * eigenspaceProjector₂ d μ) i j = M i j := by
  classical
  unfold eigenspaceProjector₂
  rw [Matrix.mul_diagonal]; simp [h]

theorem mul_eigenprojector_apply_of_ne {d : ι → K} {μ : K} (M : Matrix ι ι K) {i j : ι} (h : d j ≠ μ) :
    (M * eigenspaceProjector₂ d μ) i j = 0 := by
  classical
  unfold eigenspaceProjector₂
  rw [Matrix.mul_diagonal]; simp [h]

theorem eigenprojector_comm_of_comm_diagonal {d : ι → K} (μ : K) {a : Matrix ι ι K}
    (ha : a * Matrix.diagonal d = Matrix.diagonal d * a) : eigenspaceProjector₂ d μ * a = a * eigenspaceProjector₂ d μ := by
  ext i j
  by_cases hi : d i = μ <;> by_cases hj : d j = μ
  · rw [eigenprojector_mul_apply_of_eq _ hi, mul_eigenprojector_apply_of_eq _ hj]
  · rw [eigenprojector_mul_apply_of_eq _ hi, mul_eigenprojector_apply_of_ne _ hj, entry_zero_of_comm ha (by rw [hi]; exact fun h => hj h.symm)]
  · rw [eigenprojector_mul_apply_of_ne _ hi, mul_eigenprojector_apply_of_eq _ hj, entry_zero_of_comm ha (by rw [hj]; exact hi)]
  · rw [eigenprojector_mul_apply_of_ne _ hi, mul_eigenprojector_apply_of_ne _ hj]

theorem eigenprojector_mul_self (d : ι → K) (μ : K) : eigenspaceProjector₂ d μ * eigenspaceProjector₂ d μ = eigenspaceProjector₂ d μ := by
  ext i j
  by_cases hi : d i = μ
  · rw [eigenprojector_mul_apply_of_eq _ hi]
  · rw [eigenprojector_mul_apply_of_ne _ hi]
    have := eigenprojector_mul_apply_of_ne (d := d) (μ := μ) (1 : Matrix ι ι K) (i := i) (j := j) hi
    rw [mul_one] at this; exact this.symm

theorem trace_eigenprojector_mul (d : ι → K) (μ : K) (M : Matrix ι ι K) [DecidableEq K] :
    (eigenspaceProjector₂ d μ * M).trace = ∑ i ∈ Finset.univ.filter (fun i => d i = μ), M i i := by
  rw [Matrix.trace, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply]
  by_cases hi : d i = μ
  · rw [eigenprojector_mul_apply_of_eq _ hi, if_pos hi]
  · rw [eigenprojector_mul_apply_of_ne _ hi, if_neg hi]

theorem trace_split (d : ι → K) (M : Matrix ι ι K) [DecidableEq K] :
    M.trace = ∑ μ ∈ Finset.univ.image d, (eigenspaceProjector₂ d μ * M).trace := by
  simp only [trace_eigenprojector_mul]
  rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem d (Finset.mem_univ i))]
  rfl

def weightedHadamard (w : ι → ι → K) (z : Matrix ι ι K) : Matrix ι ι K := Matrix.of fun i j => w i j * z i j

theorem weightedHadamard_poly_mem {d : ι → K} {L : Submodule K (Matrix ι ι K)}
    (hL : ∀ z ∈ L, Matrix.diagonal d * z * Matrix.diagonal (fun i => (d i)⁻¹) ∈ L)
    {z : Matrix ι ι K} (hz : z ∈ L) (q : Polynomial K) :
    weightedHadamard (fun i j => q.eval (d i / d j)) z ∈ L := by
  refine Polynomial.induction_on q ?_ ?_ ?_
  · intro a
    have : weightedHadamard (fun i j => (Polynomial.C a).eval (d i / d j)) z = a • z := by
      ext i j; simp [weightedHadamard]
    rw [this]; exact L.smul_mem a hz
  · intro p q hp hq
    have : weightedHadamard (fun i j => (p + q).eval (d i / d j)) z
        = weightedHadamard (fun i j => p.eval (d i / d j)) z + weightedHadamard (fun i j => q.eval (d i / d j)) z := by
      ext i j; simp [weightedHadamard, add_mul]
    rw [this]; exact L.add_mem hp hq
  · intro n a h
    have : weightedHadamard (fun i j => (Polynomial.C a * Polynomial.X ^ (n + 1)).eval (d i / d j)) z
        = Matrix.diagonal d * weightedHadamard (fun i j => (Polynomial.C a * Polynomial.X ^ n).eval (d i / d j)) z
          * Matrix.diagonal (fun i => (d i)⁻¹) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [weightedHadamard, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_succ, div_eq_mul_inv]
      ring
    rw [this]; exact hL _ h

theorem exists_cut {d : ι → K} (hd : ∀ i, d i ≠ 0) {L : Submodule K (Matrix ι ι K)}
    (hL : ∀ z ∈ L, Matrix.diagonal d * z * Matrix.diagonal (fun i => (d i)⁻¹) ∈ L)
    {z : Matrix ι ι K} (hz : z ∈ L) :
    ∃ c ∈ L, (∀ i j, d i = d j → c i j = z i j) ∧ (∀ i j, d i ≠ d j → c i j = 0) := by
  classical
  set S : Finset K := ((Finset.univ : Finset (ι × ι)).image fun a => d a.1 / d a.2).erase 1 with hS
  set q : Polynomial K := ∏ l ∈ S, (Polynomial.X - Polynomial.C l) with hq
  have hq1 : q.eval 1 ≠ 0 := by
    rw [hq, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro l hl
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hl).symm
  refine ⟨(q.eval 1)⁻¹ • weightedHadamard (fun i j => q.eval (d i / d j)) z,
    L.smul_mem _ (weightedHadamard_poly_mem hL hz q), ?_, ?_⟩
  · intro i j hij
    simp only [Matrix.smul_apply, weightedHadamard, Matrix.of_apply, smul_eq_mul, hij, div_self (hd j)]
    rw [← mul_assoc, inv_mul_cancel₀ hq1, one_mul]
  · intro i j hij
    have hmem : d i / d j ∈ S := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
      intro h
      exact hij ((div_eq_one_iff_eq (hd j)).mp h)
    have h0 : q.eval (d i / d j) = 0 := by
      rw [hq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    simp [weightedHadamard, h0]

end WeightBlockTraceIdentities
end AutomorphyLifting.Q
end
end
section

noncomputable section
namespace AutomorphyLifting.Q
namespace WeightBlockTraceIdentities

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem polar_step [CharZero K] {m : K} {u v : Matrix ι ι K} (h1 : m * (u ^ 2).trace = u.trace ^ 2)
    (h2 : m * (v ^ 2).trace = v.trace ^ 2) (h3 : m * ((u + v) ^ 2).trace = (u + v).trace ^ 2)
    (hu : u.trace = 0) : m * (u * v).trace = 0 := by
  have e : (u + v) ^ 2 = u ^ 2 + u * v + v * u + v ^ 2 := by noncomm_ring
  rw [e, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm v u,
    Matrix.trace_add, hu] at h3
  rw [hu] at h1
  have h4 : (2 : K) * (m * (u * v).trace) = 0 := by linear_combination h3 - h1 - h2
  exact (mul_eq_zero.mp h4).resolve_left two_ne_zero

theorem ne_of_trace_eigenprojector_eq_zero [CharZero K] {d : ι → K} {μ : K} (h : (eigenspaceProjector₂ d μ).trace = 0) (i : ι) :
    d i ≠ μ := by
  classical
  intro hi
  have e : (eigenspaceProjector₂ d μ).trace = ((Finset.univ.filter fun i => d i = μ).card : K) := by
    have := trace_eigenprojector_mul d μ (1 : Matrix ι ι K)
    rw [mul_one] at this
    rw [this]; simp
  rw [e, Nat.cast_eq_zero, Finset.card_eq_zero] at h
  have : i ∈ Finset.univ.filter fun i => d i = μ := by simp [hi]
  rw [h] at this
  simp at this

theorem trace_block_zero [CharZero K] {d : ι → K} {L : Submodule K (Matrix ι ι K)}
    (hS : ∀ y ∈ L, y * Matrix.diagonal d = Matrix.diagonal d * y →
      ∀ μ : K, (eigenspaceProjector₂ d μ).trace * ((eigenspaceProjector₂ d μ * y) ^ 2).trace = (eigenspaceProjector₂ d μ * y).trace ^ 2)
    {x y : Matrix ι ι K} (hx : x ∈ L) (hxc : x * Matrix.diagonal d = Matrix.diagonal d * x)
    (hxn : IsNilpotent x) (hy : y ∈ L) (hyc : y * Matrix.diagonal d = Matrix.diagonal d * y) (μ : K) :
    (eigenspaceProjector₂ d μ * (x * y)).trace = 0 := by
  classical
  have hPx := eigenprojector_comm_of_comm_diagonal μ hxc
  have huv : (eigenspaceProjector₂ d μ * x) * (eigenspaceProjector₂ d μ * y) = eigenspaceProjector₂ d μ * (x * y) := by
    rw [mul_assoc, ← mul_assoc x, ← hPx, mul_assoc, ← mul_assoc, eigenprojector_mul_self]
  have hnil : IsNilpotent (eigenspaceProjector₂ d μ * x) := (Commute.isNilpotent_mul_left (show Commute (eigenspaceProjector₂ d μ) x from hPx) hxn)
  have htr : (eigenspaceProjector₂ d μ * x).trace = 0 := by
    have := Matrix.isNilpotent_trace_of_isNilpotent hnil
    exact this.eq_zero
  have hsum : (x + y) * Matrix.diagonal d = Matrix.diagonal d * (x + y) := by
    rw [add_mul, mul_add, hxc, hyc]
  have h3 := hS (x + y) (L.add_mem hx hy) hsum μ
  rw [mul_add] at h3
  have key := polar_step (hS x hx hxc μ) (hS y hy hyc μ) h3 htr
  rw [huv] at key
  rcases mul_eq_zero.mp key with h0 | h0
  · have hz : eigenspaceProjector₂ d μ * (x * y) = 0 := by
      ext i j
      rw [eigenprojector_mul_apply_of_ne _ (ne_of_trace_eigenprojector_eq_zero h0 i)]; rfl
    rw [hz]; simp
  · exact h0

theorem trace_cen_zero [CharZero K] {d : ι → K} {L : Submodule K (Matrix ι ι K)}
    (hS : ∀ y ∈ L, y * Matrix.diagonal d = Matrix.diagonal d * y →
      ∀ μ : K, (eigenspaceProjector₂ d μ).trace * ((eigenspaceProjector₂ d μ * y) ^ 2).trace = (eigenspaceProjector₂ d μ * y).trace ^ 2)
    {x y : Matrix ι ι K} (hx : x ∈ L) (hxc : x * Matrix.diagonal d = Matrix.diagonal d * x)
    (hxn : IsNilpotent x) (hy : y ∈ L) (hyc : y * Matrix.diagonal d = Matrix.diagonal d * y) :
    (x * y).trace = 0 := by
  classical
  rw [trace_split d]
  exact Finset.sum_eq_zero fun μ _ => trace_block_zero hS hx hxc hxn hy hyc μ

end WeightBlockTraceIdentities

theorem propS1 : PropS1 := by
  intro ι K _ _ _ _ _ d L hd hL hS x hx hxc hxn z hz
  obtain ⟨c, hc, hc1, hc2⟩ := WeightBlockTraceIdentities.exists_cut hd hL hz
  have h0 := WeightBlockTraceIdentities.trace_cen_zero hS hx hxc hxn hc (WeightBlockTraceIdentities.comm_of_entries hc2)
  rw [← h0, Matrix.trace, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : d i = d j
  · rw [hc1 j i hij.symm]
  · rw [WeightBlockTraceIdentities.entry_zero_of_comm hxc hij, zero_mul, zero_mul]

end AutomorphyLifting.Q

end
end
section

noncomputable section
namespace AutomorphyLifting.Q
namespace WeightBlockTraceIdentities

open scoped Kronecker

section Gen
variable {α β R : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommRing R]

theorem submatrix_mul_of_vanish_off_range {f : β → α} (hf : Function.Injective f) (M N : Matrix α α R)
    (hM : ∀ b, ∀ a, a ∉ Set.range f → M (f b) a = 0) :
    (M * N).submatrix f f = M.submatrix f f * N.submatrix f f := by
  ext b c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective f hf _ _ (fun a ha => by rw [hM b a ha, zero_mul])
    (fun _ => rfl)).symm

theorem submatrix_pow_of_vanish_off_range {f : β → α} (hf : Function.Injective f) (M : Matrix α α R)
    (hM : ∀ b, ∀ a, a ∉ Set.range f → M (f b) a = 0) (n : ℕ) :
    (M ^ n).submatrix f f = (M.submatrix f f) ^ n := by
  induction n with
  | zero => simp [Matrix.submatrix_one _ hf]
  | succ n ih => rw [pow_succ', submatrix_mul_of_vanish_off_range hf _ _ hM, ih, pow_succ']

theorem trace_eq_trace_submatrix {f : β → α} (hf : Function.Injective f) (M : Matrix α α R)
    (hM : ∀ a, a ∉ Set.range f → M a a = 0) : M.trace = (M.submatrix f f).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_of_injective f hf _ _ (fun a ha => hM a ha) (fun _ => rfl)).symm

theorem charmatrix_submatrix_of_injective {f : β → α} (hf : Function.Injective f) (M : Matrix α α R) :
    (Matrix.charmatrix M).submatrix f f = Matrix.charmatrix (M.submatrix f f) := by
  ext1 i j
  by_cases h : i = j
  · subst h; simp [Matrix.charmatrix_apply]
  · have h' : f i ≠ f j := fun e => h (hf e)
    simp [Matrix.charmatrix_apply, h, h']

theorem charpoly_split (M : Matrix α α R) (p : α → Prop) [DecidablePred p]
    (h : ∀ a, ¬p a → ∀ b, p b → M a b = 0) :
    M.charpoly = (Matrix.toSquareBlockProp M p).charpoly *
      (Matrix.toSquareBlockProp M fun a => ¬p a).charpoly := by
  have h' : ∀ a, ¬p a → ∀ b, p b → Matrix.charmatrix M a b = 0 := by
    intro a ha b hb
    have hab : a ≠ b := fun e => ha (e ▸ hb)
    rw [Matrix.charmatrix_apply_ne _ _ _ hab, h a ha b hb]; simp
  have e := Matrix.twoBlockTriangular_det (Matrix.charmatrix M) p h'
  have e1 : ∀ q : α → Prop, [DecidablePred q] → Matrix.toSquareBlockProp (Matrix.charmatrix M) q =
      Matrix.charmatrix (Matrix.toSquareBlockProp M q) := fun q _ =>
    charmatrix_submatrix_of_injective Subtype.val_injective M
  rw [e1, e1] at e
  exact e

end Gen

section Ad
variable {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

theorem adMat_submatrix {β : Type} [Fintype β] [DecidableEq β] {v : β → ι} (hv : Function.Injective v)
    (g : Matrix ι ι R) :
    (adMat g).submatrix (Prod.map v v) (Prod.map v v) = adMat (g.submatrix v v) := by
  ext a b
  simp [adMat, hv.eq_iff]

theorem adMat_add (g h : Matrix ι ι R) : adMat (g + h) = adMat g + adMat h := by
  ext a b
  simp only [adMat, Matrix.of_apply, Matrix.add_apply]
  ring

theorem adMat_smul (c : R) (g : Matrix ι ι R) : adMat (c • g) = c • adMat g := by
  ext a b
  simp only [adMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem adMat_one₂ : adMat (1 : Matrix ι ι R) = 0 := by
  ext a b
  simp only [adMat, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2, eq_comm]

theorem adMat_map_ringHom (f : R →+* S) (g : Matrix ι ι R) : (adMat g).map f = adMat (g.map f) := by
  ext a b
  simp only [adMat, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul]
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2]

theorem adMat_kronecker (Y : Matrix ι ι R) : adMat Y = Y ⊗ₖ (1 : Matrix ι ι R) - (1 : Matrix ι ι R) ⊗ₖ Y.transpose := by
  ext a b
  simp [adMat, Matrix.one_apply]

theorem trace_adMat_sq (Y : Matrix ι ι R) :
    ((adMat Y) ^ 2).trace = 2 * ((Fintype.card ι : R) * (Y ^ 2).trace) - 2 * Y.trace ^ 2 := by
  rw [adMat_kronecker]
  have e : ∀ A B : Matrix (ι × ι) (ι × ι) R, (A - B) ^ 2 = A * A - A * B - B * A + B * B := by
    intro A B; noncomm_ring
  rw [e, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_kronecker, mul_one, one_mul,
    Matrix.trace_one, Matrix.trace_transpose, ← Matrix.transpose_mul, pow_two]
  ring

end Ad

end WeightBlockTraceIdentities
end AutomorphyLifting.Q
end
end
section

noncomputable section
namespace AutomorphyLifting.Q
namespace WeightBlockTraceIdentities

set_option linter.unusedSectionVars false

variable {β K : Type} [Fintype β] [DecidableEq β] [Field K]

def expSeriesTail (Y : Matrix β β K) : Matrix β β (PowerSeries K) :=
  Matrix.of fun i j => PowerSeries.mk fun m => ((m + 1).factorial : K)⁻¹ * (Y ^ (m + 1)) i j

theorem exp_series_eq_one_add_expSeriesTail (Y : Matrix β β K) :
    expSeriesMatrix Y = 1 + (PowerSeries.X : PowerSeries K) • expSeriesTail Y := by
  ext i j m
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    by_cases h : i = j
    · subst h; simp [expSeriesMatrix]
    · simp [expSeriesMatrix, h]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    have : (PowerSeries.coeff (m + 1)) ((1 : Matrix β β (PowerSeries K)) i j) = 0 := by
      by_cases h : i = j
      · subst h; simp [PowerSeries.coeff_one]
      · simp [h]
    rw [this, zero_add]
    simp [expSeriesMatrix, expSeriesTail]

theorem expSeriesTail_map_constantCoeff (Y : Matrix β β K) : (expSeriesTail Y).map (PowerSeries.constantCoeff (R := K)) = Y := by
  ext i j
  simp [expSeriesTail, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem adMat_smul_exp_series (c : K) (Y : Matrix β β K) :
    adMat (PowerSeries.C c • expSeriesMatrix Y) = (PowerSeries.C c * PowerSeries.X) • adMat (expSeriesTail Y) := by
  rw [adMat_smul, exp_series_eq_one_add_expSeriesTail, adMat_add, adMat_one₂, zero_add, adMat_smul, smul_smul]

theorem adMat_pow_eq_zero_of_exp_series {c : K} (hc : c ≠ 0) {Y : Matrix β β K} {r : ℕ}
    (h : (adMat (PowerSeries.C c • expSeriesMatrix Y)) ^ r = 0) : (adMat Y) ^ r = 0 := by
  rw [adMat_smul_exp_series, smul_pow] at h
  have hx : (PowerSeries.C c * PowerSeries.X : PowerSeries K) ^ r ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero ?_ PowerSeries.X_ne_zero)
    simpa using hc
  have h0 : (adMat (expSeriesTail Y)) ^ r = 0 := by
    refine Matrix.ext fun a b => ?_
    have := congrFun (congrFun h a) b
    rw [Matrix.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hx
  have h1 := congrArg (RingHom.mapMatrix (PowerSeries.constantCoeff (R := K))) h0
  rw [map_pow, map_zero, RingHom.mapMatrix_apply, adMat_map_ringHom, expSeriesTail_map_constantCoeff] at h1
  exact h1

theorem trace_of_nil [CharZero K] {Y : Matrix β β K} (h : IsNilpotent (adMat Y)) :
    (Fintype.card β : K) * (Y ^ 2).trace = Y.trace ^ 2 := by
  have h2 : IsNilpotent ((adMat Y) ^ 2) := h.pow_of_pos two_ne_zero
  have h3 : ((adMat Y) ^ 2).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent h2).eq_zero
  rw [trace_adMat_sq] at h3
  have h4 : (2 : K) * ((Fintype.card β : K) * (Y ^ 2).trace - Y.trace ^ 2) = 0 := by
    linear_combination h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left two_ne_zero)

theorem not_dvd_charpoly {γ : Type} [Fintype γ] [DecidableEq γ] {A : Matrix γ γ (PowerSeries K)}
    (w : γ → K) (hw : ∀ a, w a ≠ 0)
    (hA : A.map (PowerSeries.constantCoeff (R := K)) = Matrix.diagonal w) :
    ¬ (Polynomial.X ∣ A.charpoly) := by
  intro h
  rw [Polynomial.X_dvd_iff] at h
  have h1 : A.det = 0 := by rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero]
  have h2 := congrArg (PowerSeries.constantCoeff (R := K)) h1
  rw [RingHom.map_det, map_zero, RingHom.mapMatrix_apply, hA, Matrix.det_diagonal] at h2
  exact (Finset.prod_ne_zero_iff.mpr fun a _ => hw a) h2

end WeightBlockTraceIdentities
end AutomorphyLifting.Q
end
end
section

noncomputable section
namespace AutomorphyLifting.Q
namespace WeightBlockTraceIdentities

set_option linter.unusedSectionVars false

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem exp_series_apply_eq_zero_of_ne {d : ι → K} {y : Matrix ι ι K}
    (hy : y * Matrix.diagonal d = Matrix.diagonal d * y) {i j : ι} (hij : d i ≠ d j) :
    expSeriesMatrix y i j = 0 := by
  have h : ∀ m, (y ^ m) i j = 0 := fun m =>
    entry_zero_of_comm (Commute.pow_left (show Commute y (Matrix.diagonal d) from hy) m).eq hij
  ext m
  simp [expSeriesMatrix, h]

theorem gM_apply (d : ι → K) (y : Matrix ι ι K) (i j : ι) :
    ((Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y) i j = PowerSeries.C (d i) * expSeriesMatrix y i j := by
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul]

theorem gM_map (d : ι → K) (y : Matrix ι ι K) :
    ((Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y).map (PowerSeries.constantCoeff (R := K))
      = Matrix.diagonal d := by
  ext i j
  rw [Matrix.map_apply, gM_apply, map_mul]
  have h : PowerSeries.constantCoeff (R := K) (expSeriesMatrix y i j) = (1 : Matrix ι ι K) i j := by
    simp [expSeriesMatrix, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem adMat_apply_eq_zero_of_block_diagonal {R : Type} [CommRing R] {d : ι → K} {g : Matrix ι ι R}
    (hg : ∀ i j, d i ≠ d j → g i j = 0) {a b : ι × ι}
    (h : ¬ ((a.2 = b.2 ∧ d a.1 = d b.1) ∨ (a.1 = b.1 ∧ d b.2 = d a.2))) : adMat g a b = 0 := by
  have t1 : g a.1 b.1 * (if a.2 = b.2 then (1 : R) else 0) = 0 := by
    split_ifs with h2
    · rw [hg _ _ (fun e => h (Or.inl ⟨h2, e⟩)), zero_mul]
    · rw [mul_zero]
  have t2 : (if a.1 = b.1 then (1 : R) else 0) * g b.2 a.2 = 0 := by
    split_ifs with h2
    · rw [hg _ _ (fun e => h (Or.inr ⟨h2, e⟩)), mul_zero]
    · rw [zero_mul]
  simp only [adMat, Matrix.of_apply, t1, t2, sub_zero]

theorem adMat_diagonal_apply {R : Type} [CommRing R] (d : ι → R) (a b : ι × ι) :
    adMat (Matrix.diagonal d) a b = if a = b then d a.1 - d a.2 else 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [adMat, Matrix.diagonal_apply, h1, h2, eq_comm]

theorem adMat_diagonal_mul_exp_series_pow_cenDim_apply {d : ι → K} {y : Matrix ι ι K}
    (hy : y * Matrix.diagonal d = Matrix.diagonal d * y)
    (hdvd : Polynomial.X ^ cenDim d ∣ (adMat ((Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y)).charpoly)
    (a b : ι × ι) (ha : d a.1 = d a.2) (hb : d b.1 = d b.2) :
    ((adMat ((Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y)) ^ cenDim d) a b = 0 := by
  classical
  set g := (Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y with hgdef
  set A := adMat g with hAdef
  have hg : ∀ i j, d i ≠ d j → g i j = 0 := fun i j h => by
    rw [hgdef, gM_apply, exp_series_apply_eq_zero_of_ne hy h, mul_zero]
  let p : ι × ι → Prop := fun a => d a.1 = d a.2
  have hoff1 : ∀ a, ¬p a → ∀ b, p b → A a b = 0 := by
    intro a ha b hb
    refine adMat_apply_eq_zero_of_block_diagonal hg ?_
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ha (show d a.1 = d a.2 by rw [h1, h2]; exact hb)
    · exact ha (show d a.1 = d a.2 by rw [h1, ← h2]; exact hb)
  have hoff2 : ∀ a, p a → ∀ b, ¬p b → A a b = 0 := by
    intro a ha b hb
    refine adMat_apply_eq_zero_of_block_diagonal hg ?_
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hb (show d b.1 = d b.2 by rw [← h1, ← h2]; exact ha)
    · exact hb (show d b.1 = d b.2 by rw [← h1, h2]; exact ha)
  have hT : ¬ (Polynomial.X ∣ (Matrix.toSquareBlockProp A fun a => ¬p a).charpoly) := by
    refine not_dvd_charpoly (fun a => d a.1.1 - d a.1.2) (fun a => sub_ne_zero.mpr a.2) ?_
    refine Matrix.ext fun a b => ?_
    have e : ((Matrix.toSquareBlockProp A fun a => ¬p a).map
        (PowerSeries.constantCoeff (R := K))) a b = (A.map (PowerSeries.constantCoeff (R := K))) a.1 b.1 := rfl
    rw [e, hAdef, adMat_map_ringHom, hgdef, gM_map, adMat_diagonal_apply]
    by_cases h : a = b
    · subst h; simp
    · have h' : a.1 ≠ b.1 := fun e => h (Subtype.ext e)
      simp [h, h']
  rw [charpoly_split A p hoff1] at hdvd
  have hSd := Polynomial.prime_X.pow_dvd_of_dvd_mul_right _ hT hdvd
  have hcard : Fintype.card {a // p a} = cenDim d := by
    unfold cenDim
    rw [Fintype.card_subtype]
  have hpS : (Matrix.toSquareBlockProp A p).charpoly = Polynomial.X ^ cenDim d :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_X_pow _) (Matrix.charpoly_monic _) hSd
      (by rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_X_pow, hcard])
  have hCH := Matrix.aeval_self_charpoly (Matrix.toSquareBlockProp A p)
  rw [hpS, map_pow, Polynomial.aeval_X] at hCH
  have hsub := submatrix_pow_of_vanish_off_range (f := (Subtype.val : {a // p a} → ι × ι)) Subtype.val_injective A
    (fun b a ha => hoff2 b.1 b.2 a (fun h => ha ⟨⟨a, h⟩, rfl⟩)) (cenDim d)
  have e := congrFun (congrFun hsub ⟨a, ha⟩) ⟨b, hb⟩
  rw [show (A.submatrix Subtype.val Subtype.val : Matrix {a // p a} {a // p a} _) = Matrix.toSquareBlockProp A p from rfl, hCH] at e
  exact e

end WeightBlockTraceIdentities
end AutomorphyLifting.Q
end
end
section

noncomputable section
namespace AutomorphyLifting.Q
namespace WeightBlockTraceIdentities

set_option linter.unusedSectionVars false

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem exp_series_submatrix {d : ι → K} {y : Matrix ι ι K} {μ : K}
    (hy : y * Matrix.diagonal d = Matrix.diagonal d * y) (i j : {i // d i = μ}) [DecidableEq K] :
    expSeriesMatrix y i.1 j.1 = expSeriesMatrix (y.submatrix Subtype.val Subtype.val : Matrix {i // d i = μ} {i // d i = μ} K) i j := by
  have hM : ∀ (b : {i // d i = μ}) (a : ι), a ∉ Set.range (Subtype.val : {i // d i = μ} → ι) →
      y b.1 a = 0 := fun b a ha =>
    entry_zero_of_comm hy (by rw [b.2]; exact fun h => ha ⟨⟨a, h.symm⟩, rfl⟩)
  ext m
  have h := congrFun (congrFun (submatrix_pow_of_vanish_off_range Subtype.val_injective y hM m) i) j
  simp only [expSeriesMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
  rw [← h]
  rfl

theorem block_nil [DecidableEq K] {d : ι → K} {y : Matrix ι ι K} (hd : ∀ i, d i ≠ 0)
    (hy : y * Matrix.diagonal d = Matrix.diagonal d * y)
    (hdvd : Polynomial.X ^ cenDim d ∣ (adMat ((Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y)).charpoly)
    {μ : K} {i0 : ι} (hi0 : d i0 = μ) :
    IsNilpotent (adMat (y.submatrix Subtype.val Subtype.val : Matrix {i // d i = μ} {i // d i = μ} K)) := by
  have hμ : μ ≠ 0 := hi0 ▸ hd i0
  set g := (Matrix.diagonal d).map PowerSeries.C * expSeriesMatrix y with hgdef
  have hg : ∀ i j, d i ≠ d j → g i j = 0 := fun i j h => by
    rw [hgdef, gM_apply, exp_series_apply_eq_zero_of_ne hy h, mul_zero]
  let v : {i // d i = μ} → ι := Subtype.val
  have hv : Function.Injective v := Subtype.val_injective
  have hφ : Function.Injective (Prod.map v v) := hv.prodMap hv
  have hM : ∀ b, ∀ a, a ∉ Set.range (Prod.map v v) → adMat g (Prod.map v v b) a = 0 := by
    intro b a ha
    refine adMat_apply_eq_zero_of_block_diagonal hg ?_
    have hb1 : d b.1.1 = μ := b.1.2
    have hb2 : d b.2.1 = μ := b.2.2
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have e1 : d a.1 = μ := by rw [← h2]; exact hb1
      have e2 : d a.2 = μ := by
        have : b.2.1 = a.2 := h1
        rw [← this]; exact hb2
      exact ha ⟨(⟨a.1, e1⟩, ⟨a.2, e2⟩), rfl⟩
    · have e1 : d a.1 = μ := by
        have : b.1.1 = a.1 := h1
        rw [← this]; exact hb1
      have e2 : d a.2 = μ := by rw [h2]; exact hb2
      exact ha ⟨(⟨a.1, e1⟩, ⟨a.2, e2⟩), rfl⟩
  have hpow := submatrix_pow_of_vanish_off_range hφ (adMat g) hM (cenDim d)
  have hz : ((adMat g) ^ cenDim d).submatrix (Prod.map v v) (Prod.map v v) = 0 := by
    refine Matrix.ext fun a b => ?_
    exact adMat_diagonal_mul_exp_series_pow_cenDim_apply hy hdvd _ _ (a.1.2.trans a.2.2.symm) (b.1.2.trans b.2.2.symm)
  rw [hz, adMat_submatrix hv] at hpow
  have hsub : g.submatrix v v = PowerSeries.C μ • expSeriesMatrix (y.submatrix v v) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.submatrix_apply, hgdef, gM_apply, Matrix.smul_apply, smul_eq_mul]
    have : d (v i) = μ := i.2
    rw [this, exp_series_submatrix hy i j]
  rw [hsub] at hpow
  exact ⟨cenDim d, adMat_pow_eq_zero_of_exp_series hμ hpow.symm⟩

theorem trace_ids [DecidableEq K] {d : ι → K} {y : Matrix ι ι K}
    (hy : y * Matrix.diagonal d = Matrix.diagonal d * y) (μ : K) :
    (eigenspaceProjector₂ d μ).trace = (Fintype.card {i // d i = μ} : K) ∧
    ((eigenspaceProjector₂ d μ * y) ^ 2).trace =
      ((y.submatrix Subtype.val Subtype.val : Matrix {i // d i = μ} {i // d i = μ} K) ^ 2).trace ∧
    (eigenspaceProjector₂ d μ * y).trace =
      (y.submatrix Subtype.val Subtype.val : Matrix {i // d i = μ} {i // d i = μ} K).trace := by
  let v : {i // d i = μ} → ι := Subtype.val
  have hv : Function.Injective v := Subtype.val_injective
  have hN : (eigenspaceProjector₂ d μ * y).submatrix v v = y.submatrix v v := by
    refine Matrix.ext fun i j => ?_
    exact eigenprojector_mul_apply_of_eq _ i.2
  have hout : ∀ a, a ∉ Set.range v → d a ≠ μ := fun a ha h => ha ⟨⟨a, h⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := trace_eigenprojector_mul d μ (1 : Matrix ι ι K)
    rw [mul_one] at h
    rw [h, Fintype.card_subtype]
    simp
  · rw [trace_eq_trace_submatrix hv, submatrix_pow_of_vanish_off_range hv, hN]
    · intro b a ha
      rw [eigenprojector_mul_apply_of_eq _ b.2]
      exact entry_zero_of_comm hy (by rw [b.2]; exact fun h => hout a ha h.symm)
    · intro a ha
      rw [pow_two, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun c _ => by rw [eigenprojector_mul_apply_of_ne _ (hout a ha), zero_mul]
  · rw [trace_eq_trace_submatrix hv, hN]
    intro a ha
    exact eigenprojector_mul_apply_of_ne _ (hout a ha)

end WeightBlockTraceIdentities

theorem propS0 : PropS0 := by
  intro ι K _ _ _ _ _ d y hd hy hdvd μ
  classical
  by_cases hμ : ∃ i, d i = μ
  · obtain ⟨i0, hi0⟩ := hμ
    obtain ⟨e1, e2, e3⟩ := WeightBlockTraceIdentities.trace_ids hy μ
    rw [e1, e2, e3]
    exact WeightBlockTraceIdentities.trace_of_nil (WeightBlockTraceIdentities.block_nil hd hy hdvd hi0)
  · have hz : eigenspaceProjector₂ d μ * y = 0 := by
      refine Matrix.ext fun i j => ?_
      exact WeightBlockTraceIdentities.eigenprojector_mul_apply_of_ne _ (fun h => hμ ⟨i, h⟩)
    rw [hz]
    simp

end AutomorphyLifting.Q

end
end
section

open scoped Matrix Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.BurnsideAndUltralimits
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [Field k]

theorem semis_of_basis (s : Matrix ι ι k) (b : Module.Basis ι k (ι → k)) (d : ι → k)
    (h : ∀ i, s *ᵥ b i = d i • b i) : IsDiagonalisableMatrix s := by
  let X : Matrix ι ι k := (Pi.basisFun k ι).toMatrix b
  let Y : Matrix ι ι k := b.toMatrix (Pi.basisFun k ι)
  have h1 : X * Y = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have h2 : Y * X = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hX : ∀ i j, X i j = b j i := fun i j => by simp [X, Module.Basis.toMatrix_apply]
  have e : s * X = X * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, hX]
    have := congrFun (h j) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [mul_comm, ← this]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hX]
  refine ⟨⟨X, Y, h1, h2⟩, d, ?_⟩
  change s = X * Matrix.diagonal d * Y
  rw [← e, mul_assoc, h1, mul_one]

theorem semis_of_pow [IsAlgClosed k] (s : Matrix ι ι k) {b : ℕ} (hb : (b : k) ≠ 0) (h : s ^ b = 1) :
    IsDiagonalisableMatrix s := by
  classical
  have hss : Module.End.IsSemisimple (Matrix.toLin' s) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ b - Polynomial.C 1)
    · exact (Polynomial.separable_X_pow_sub_C 1 hb one_ne_zero).squarefree
    · simp [← Matrix.toLin'_pow, h, Module.End.one_eq_id]
  have htop : ⨆ μ, Module.End.eigenspace (Matrix.toLin' s) μ = ⊤ := by
    have := Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' s)
    simpa only [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using this
  let B : Set (ι → k) := {v | ∃ μ : k, s *ᵥ v = μ • v}
  have hspan : Submodule.span k B = ⊤ := by
    refine eq_top_iff.2 (htop ▸ iSup_le fun μ v hv => Submodule.subset_span ⟨μ, ?_⟩)
    simpa using Module.End.mem_eigenspace_iff.1 hv
  obtain ⟨c, hc, hs, hli⟩ := exists_linearIndependent k B
  let bb : Module.Basis c k (ι → k) := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hs, hspan])
  have : Finite c := Module.Finite.finite_basis bb
  have : Fintype c := Fintype.ofFinite c
  have hcard : Fintype.card ι = Fintype.card c := by
    rw [← Module.finrank_eq_card_basis bb, Module.finrank_fintype_fun_eq_card]
  let e : ι ≃ c := Fintype.equivOfCardEq hcard
  have hb' : ∀ i, ∃ μ : k, s *ᵥ bb.reindex e.symm i = μ • bb.reindex e.symm i := fun i => by
    have : bb.reindex e.symm i = ((e i : c) : ι → k) := by simp [bb]
    rw [this]
    exact hc (e i).2
  choose d hd using hb'
  exact semis_of_basis s (bb.reindex e.symm) d hd

theorem pow_card_of_nilp (x : Matrix ι ι k) (h : IsNilpotent x) : x ^ Fintype.card ι = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : x.charpoly = Polynomial.X ^ Fintype.card ι := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly x
  rw [h2] at h3
  simpa using h3

theorem nilp_of_pow {p : ℕ} [Fact p.Prime] [CharP k p] (u : Matrix ι ι k) (a : ℕ) (h : u ^ p ^ a = 1) :
    IsNilpotent (u - 1) := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact ⟨1, Subsingleton.elim _ _⟩
  · refine ⟨p ^ a, ?_⟩
    rw [sub_pow_char_pow_of_commute p a (Commute.one_right u), h, one_pow, sub_self]

theorem jordan_field [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (g : GL ι k)
    (hg : IsOfFinOrder g) :
    ∃ x y : ℤ, g = g ^ x * g ^ y ∧ IsDiagonalisableMatrix (g ^ x).val ∧ IsDiagonalisableMatrix (g ^ (-x)).val ∧
      ((g ^ y).val - 1) ^ Fintype.card ι = 0 ∧ (g ^ y = 1 → ¬ p ∣ orderOf g) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, b, hb, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg.orderOf_pos.ne' p hp.ne_one
  have cop : Nat.Coprime (p ^ a) b := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)
  have bez : (1 : ℤ) = (p ^ a : ℕ) * Nat.gcdA (p ^ a) b + b * Nat.gcdB (p ^ a) b := by
    have := Nat.gcd_eq_gcd_ab (p ^ a) b
    rwa [cop, Nat.cast_one] at this
  set X := Nat.gcdA (p ^ a) b
  set Y := Nat.gcdB (p ^ a) b
  have hord : g ^ ((p ^ a * b : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hm, pow_orderOf_eq_one]
  have hb0 : (b : k) ≠ 0 := fun e => hb ((CharP.cast_eq_zero_iff k p b).1 e)
  have hgx : (g ^ ((p ^ a : ℕ) * X)) ^ b = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show ((p ^ a : ℕ) : ℤ) * X * b = ((p ^ a * b : ℕ) : ℤ) * X by
      push_cast; ring, zpow_mul, hord, one_zpow]
  have hgx' : (g ^ (-((p ^ a : ℕ) * X))) ^ b = 1 := by
    rw [zpow_neg, inv_pow, hgx, inv_one]
  have hgy : (g ^ (b * Y)) ^ p ^ a = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show (b : ℤ) * Y * ((p ^ a : ℕ) : ℤ) = ((p ^ a * b : ℕ) : ℤ) * Y by
      push_cast; ring, zpow_mul, hord, one_zpow]
  have val : ∀ (w : GL ι k) (c : ℕ), w ^ c = 1 → w.val ^ c = 1 := fun w c h => by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have hsum : g = g ^ ((p ^ a : ℕ) * X) * g ^ (b * Y) := by
    rw [← zpow_add, ← bez, zpow_one]
  refine ⟨(p ^ a : ℕ) * X, b * Y, hsum, semis_of_pow _ hb0 (val _ _ hgx),
    semis_of_pow _ hb0 (val _ _ hgx'),
    pow_card_of_nilp _ (nilp_of_pow (p := p) _ a (val _ _ hgy)), fun h1 hd => ?_⟩
  rw [h1, mul_one] at hsum
  have h2 : g ^ b = 1 := by
    conv_lhs => rw [hsum]
    exact hgx
  exact hb (hd.trans (orderOf_dvd_of_pow_eq_one h2))

end AutomorphyLifting.Q.BurnsideAndUltralimits
end
end
section

open scoped Matrix Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.BurnsideAndUltralimits
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]

def matrixLimitRingHom (π : (∀ j, k j) →+* K) : (∀ j, Matrix ι ι (k j)) →+* Matrix ι ι K :=
  π.mapMatrix.comp (Matrix.piRingEquiv (ι := ℕ) (n := ι) (β := k)).symm.toRingHom

theorem matrixLimitRingHom_apply (π : (∀ j, k j) →+* K) (a : ∀ j, Matrix ι ι (k j)) (i i' : ι) :
    matrixLimitRingHom π a i i' = π fun j => a j i i' := rfl

theorem limit_matrix_eq_matrixLimitRingHom (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) :
    limitMatrix₃ π g = matrixLimitRingHom π fun j => (g j).val := rfl

theorem limit_matrix_mul (π : (∀ j, k j) →+* K) (g h : ∀ j, GL ι (k j)) :
    limitMatrix₃ π (fun j => g j * h j) = limitMatrix₃ π g * limitMatrix₃ π h := by
  rw [limit_matrix_eq_matrixLimitRingHom, limit_matrix_eq_matrixLimitRingHom, limit_matrix_eq_matrixLimitRingHom, ← map_mul]; rfl

theorem limit_matrix_one (π : (∀ j, k j) →+* K) : limitMatrix₃ π (fun j => (1 : GL ι (k j))) = 1 := by
  rw [limit_matrix_eq_matrixLimitRingHom]; exact map_one (matrixLimitRingHom π)

def limitGLOfRingHom (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) : GL ι K :=
  ⟨limitMatrix₃ π g, limitMatrix₃ π fun j => (g j)⁻¹,
    by rw [← limit_matrix_mul]; simp only [mul_inv_cancel]; exact limit_matrix_one π,
    by rw [← limit_matrix_mul]; simp only [inv_mul_cancel]; exact limit_matrix_one π⟩

theorem semis_lim (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) (h : ∀ j, IsDiagonalisableMatrix (g j).val) :
    IsDiagonalisableMatrix (limitMatrix₃ π g) := by
  choose X d e using h
  refine ⟨limitGLOfRingHom π X, fun i => π fun j => d j i, ?_⟩
  have hd : Matrix.diagonal (fun i => π fun j => d j i) = matrixLimitRingHom π fun j => Matrix.diagonal (d j) := by
    ext i i'
    rw [matrixLimitRingHom_apply]
    by_cases hii : i = i'
    · subst hii; simp
    · have : (fun j => Matrix.diagonal (d j) i i') = 0 := funext fun j => Matrix.diagonal_apply_ne _ hii
      rw [this, map_zero, Matrix.diagonal_apply_ne _ hii]
  rw [hd, show (limitGLOfRingHom π X).val = matrixLimitRingHom π (fun j => (X j).val) from rfl,
    show ((limitGLOfRingHom π X)⁻¹).val = matrixLimitRingHom π (fun j => ((X j)⁻¹).val) from rfl, ← map_mul, ← map_mul, limit_matrix_eq_matrixLimitRingHom]
  exact congrArg (matrixLimitRingHom π) (funext e)

theorem unip_lim (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) {N : ℕ}
    (h : ∀ j, ((g j).val - 1) ^ N = 0) : Unip (limitMatrix₃ π g) := by
  refine ⟨N, ?_⟩
  have e : limitMatrix₃ π g - 1 = matrixLimitRingHom π ((fun j => (g j).val) - 1) := by
    rw [map_sub, map_one]; rfl
  have z : ((fun j => (g j).val) - 1) ^ N = (0 : ∀ j, Matrix ι ι (k j)) :=
    funext fun j => by simpa using h j
  rw [e, ← map_pow, z, map_zero]

variable {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

theorem exists_seq (hU : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (hS : ∀ j, (1 : GL ι (k j)) ∈ S j)
    (h : GL ι K) (hh : h ∈ upGrp U π S) :
    ∃ g : ∀ j, GL ι (k j), (∀ j, g j ∈ S j) ∧ limitMatrix₃ π g = h.val := by
  obtain ⟨a, ha, e⟩ := hh
  have : ∀ j, ∃ g : GL ι (k j), g ∈ S j ∧
      (a j ∈ coordS (S j) → (fun ij : ι × ι => g.val ij.1 ij.2) = a j) := by
    intro j
    by_cases c : a j ∈ coordS (S j)
    · obtain ⟨g, hg, hga⟩ := c
      exact ⟨g, hg, fun _ => hga⟩
    · exact ⟨1, hS j, fun x => (c x).elim⟩
  choose g hg hga using this
  refine ⟨g, hg, ?_⟩
  have h1 : LarsenPinkRootElements.LarsenPinkInequality₂.lv π (fun j (ij : ι × ι) => (g j).val ij.1 ij.2) = LarsenPinkRootElements.LarsenPinkInequality₂.lv π a :=
    (LarsenPinkRootElements.LarsenPinkInequality₂.ultralimitVec_eq_iff hU _ _).2 (ha.mono fun j x => hga j x)
  ext i i'
  exact congrFun (h1.trans e.symm) (i, i')

theorem lim_mem (S : ∀ j, Set (GL ι (k j))) (g : ∀ j, GL ι (k j)) (hg : ∀ j, g j ∈ S j) :
    limitGLOfRingHom π g ∈ upGrp U π S :=
  ⟨fun j ij => (g j).val ij.1 ij.2, Eventually.of_forall fun j => ⟨g j, hg j, rfl⟩, rfl⟩

theorem eq_one_ev (hU : LarsenPinkRootElements.IsUltraproduct U π) (g : ∀ j, GL ι (k j)) (h : limitMatrix₃ π g = 1) :
    ∀ᶠ j in (U : Filter ℕ), g j = 1 := by
  have h1 : limitMatrix₃ π g = limitMatrix₃ π (fun j => (1 : GL ι (k j))) := h.trans (limit_matrix_one π).symm
  have h2 : ∀ i i', ∀ᶠ j in (U : Filter ℕ), (g j).val i i' = (1 : GL ι (k j)).val i i' :=
    fun i i' => (LarsenPinkRootElements.LarsenPinkInequality₂.pi_eq hU _ _).1 (congrFun (congrFun h1 i) i')
  have h3 := eventually_all.2 fun i => eventually_all.2 (h2 i)
  exact h3.mono fun j x => Units.ext (Matrix.ext x)

def JordanD (r : ℕ → ℕ) (S : ∀ j, Subgroup (GL ι (k j))) : Prop :=
  ∀ j, ∀ g ∈ S j, ∃ x y : ℤ, g = g ^ x * g ^ y ∧ IsDiagonalisableMatrix (g ^ x).val ∧ IsDiagonalisableMatrix (g ^ (-x)).val ∧
    ((g ^ y).val - 1) ^ Fintype.card ι = 0 ∧ (g ^ y = 1 → ¬ r j ∣ orderOf g)

theorem up_jordan (hU : LarsenPinkRootElements.IsUltraproduct U π) {r : ℕ → ℕ} {S : ∀ j, Subgroup (GL ι (k j))} (hJ : JordanD r S) :
    JordanC (upGrp U π fun j => (S j : Set (GL ι (k j)))) := by
  intro h hh
  obtain ⟨g, hg, e⟩ := exists_seq hU _ (fun j => (S j).one_mem) h hh
  have hJ' := fun j => hJ j (g j) (hg j)
  choose x y h1 h2 h3 h4 h5 using hJ'
  refine ⟨limitGLOfRingHom π fun j => g j ^ x j, lim_mem _ _ fun j => (S j).zpow_mem (hg j) _,
    limitGLOfRingHom π fun j => g j ^ y j, lim_mem _ _ fun j => (S j).zpow_mem (hg j) _, ?_, ?_,
    semis_lim π _ h2, unip_lim π _ h4⟩
  · apply Units.ext
    change h.val = limitMatrix₃ π _ * limitMatrix₃ π _
    rw [← e, ← limit_matrix_mul]
    exact congrArg (limitMatrix₃ π) (funext h1)
  · apply Units.ext
    change limitMatrix₃ π _ * limitMatrix₃ π _ = limitMatrix₃ π _ * limitMatrix₃ π _
    rw [← limit_matrix_mul, ← limit_matrix_mul]
    exact congrArg (limitMatrix₃ π) (funext fun j => ((Commute.refl (g j)).zpow_zpow _ _).eq)

theorem up_order (hU : LarsenPinkRootElements.IsUltraproduct U π) {r : ℕ → ℕ} {S : ∀ j, Subgroup (GL ι (k j))} (hJ : JordanD r S)
    (h1 : ∀ a : Matrix ι ι K, IsDiagonalisableMatrix a → Unip a → a = 1)
    (h2 : ∀ a b : Matrix ι ι K, a * b = b * a → IsDiagonalisableMatrix a → IsDiagonalisableMatrix b → IsDiagonalisableMatrix (a * b))
    (g : ∀ j, GL ι (k j)) (hg : ∀ j, g j ∈ S j) (hs : IsDiagonalisableMatrix (limitMatrix₃ π g)) :
    ∀ᶠ j in (U : Filter ℕ), ¬ r j ∣ orderOf (g j) := by
  have hJ' := fun j => hJ j (g j) (hg j)
  choose x y a1 a2 a3 a4 a5 using hJ'
  have e1 : limitMatrix₃ π (fun j => g j ^ (-x j)) * limitMatrix₃ π g = limitMatrix₃ π (fun j => g j ^ y j) := by
    rw [← limit_matrix_mul]
    refine congrArg (limitMatrix₃ π) (funext fun j => ?_)
    calc g j ^ (-x j) * g j = g j ^ (-x j) * (g j ^ x j * g j ^ y j) := by rw [← a1 j]
      _ = g j ^ y j := by rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have e2 : limitMatrix₃ π (fun j => g j ^ (-x j)) * limitMatrix₃ π g = limitMatrix₃ π g * limitMatrix₃ π (fun j => g j ^ (-x j)) := by
    rw [← limit_matrix_mul, ← limit_matrix_mul]
    exact congrArg (limitMatrix₃ π) (funext fun j => ((Commute.refl (g j)).zpow_left _).eq)
  have hu : IsDiagonalisableMatrix (limitMatrix₃ π fun j => g j ^ y j) := e1 ▸ h2 _ _ e2 (semis_lim π _ a3) hs
  have := h1 _ hu (unip_lim π _ a4)
  exact (eq_one_ev hU _ this).mono fun j e => a5 j e

end AutomorphyLifting.Q.BurnsideAndUltralimits
end
end
section

open scoped Matrix Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q

theorem propU2_of (h1b : JordanDecompositionUnipotents) : PropU2 := by
  intro ι _ _ l _ K _ _ U π S hU hfin _
  have : IsAlgClosed K := LarsenPinkRootElements.Big.alg_closed hU
  have hJ : BurnsideAndUltralimits.JordanD l S := fun j g hg => by
    have : Finite (S j) := hfin j
    have hf : IsOfFinOrder g := (S j).subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : S j))
    exact BurnsideAndUltralimits.jordan_field (p := l j) g hf
  obtain ⟨e1, e2, -⟩ := h1b ι ι K
  exact ⟨BurnsideAndUltralimits.up_jordan hU hJ, fun g hg hs => BurnsideAndUltralimits.up_order hU hJ e1 e2 g hg hs⟩

end AutomorphyLifting.Q

end
end
section

open scoped Matrix
open Filter LarsenPinkRootElements.LarsenPinkInequality₂

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.UltralimitCocycles

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
  {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

def entrywiseLimit (π : (∀ j, k j) →+* K) (a : ∀ j, Matrix ι ι (k j)) : Matrix ι ι K :=
  Matrix.of fun i i' => π fun j => a j i i'

theorem mlim_const_one : entrywiseLimit π (fun _ => (1 : Matrix ι ι _)) = 1 := by
  ext i i'
  by_cases e : i = i'
  · subst e
    simp only [entrywiseLimit, Matrix.of_apply, Matrix.one_apply_eq]
    exact map_one π
  · simp only [entrywiseLimit, Matrix.of_apply, Matrix.one_apply_ne e]
    exact map_zero π

theorem mlim_pointwise_mul (a b : ∀ j, Matrix ι ι (k j)) :
    entrywiseLimit π (fun j => a j * b j) = entrywiseLimit π a * entrywiseLimit π b := by
  ext i i'
  simp only [entrywiseLimit, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply]

theorem mlim_eq_iff_eventually_eq (h : LarsenPinkRootElements.IsUltraproduct U π) (a b : ∀ j, Matrix ι ι (k j)) :
    entrywiseLimit π a = entrywiseLimit π b ↔ ∀ᶠ j in (U : Filter ℕ), a j = b j := by
  simp only [← Matrix.ext_iff, entrywiseLimit, Matrix.of_apply, pi_eq h, eventually_all]

theorem mlim_surjective (h : LarsenPinkRootElements.IsUltraproduct U π) (y : Matrix ι ι K) : ∃ a, entrywiseLimit π a = y := by
  choose c hc using h.1
  exact ⟨fun j => Matrix.of fun i i' => c (y i i') j, by ext i i'; exact hc _⟩

theorem det_mlim (a : ∀ j, Matrix ι ι (k j)) : (entrywiseLimit π a).det = π fun j => (a j).det := by
  have : (fun j => (a j).det) = (Matrix.of fun i i' j => a j i i').det :=
    funext fun j => ((Pi.evalRingHom k j).map_det (Matrix.of fun i i' j => a j i i')).symm
  rw [this, π.map_det]; rfl

def entrywiseLimitGL (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) : GL ι K where
  val := entrywiseLimit π fun j => (g j).val
  inv := entrywiseLimit π fun j => (g j)⁻¹.val
  val_inv := by
    rw [← mlim_pointwise_mul]
    simp only [Units.mul_inv]
    exact mlim_const_one
  inv_val := by
    rw [← mlim_pointwise_mul]
    simp only [Units.inv_mul]
    exact mlim_const_one

theorem entrywiseLimitGL_mul (g g' : ∀ j, GL ι (k j)) :
    entrywiseLimitGL π (fun j => g j * g' j) = entrywiseLimitGL π g * entrywiseLimitGL π g' :=
  Units.ext (mlim_pointwise_mul _ _)

theorem entrywiseLimitGL_one : entrywiseLimitGL π (fun _ => (1 : GL ι _)) = 1 :=
  Units.ext mlim_const_one

theorem entrywiseLimitGL_inv (g : ∀ j, GL ι (k j)) : entrywiseLimitGL π (fun j => (g j)⁻¹) = (entrywiseLimitGL π g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← entrywiseLimitGL_mul]
  simp only [inv_mul_cancel]
  exact entrywiseLimitGL_one

theorem entrywiseLimitGL_eq_iff (h : LarsenPinkRootElements.IsUltraproduct U π) (g g' : ∀ j, GL ι (k j)) :
    entrywiseLimitGL π g = entrywiseLimitGL π g' ↔ ∀ᶠ j in (U : Filter ℕ), g j = g' j := by
  rw [Units.ext_iff]
  refine (mlim_eq_iff_eventually_eq h _ _).trans (eventually_congr (Eventually.of_forall fun j => ?_))
  exact Units.ext_iff.symm

theorem entrywiseLimitGL_surjective (h : LarsenPinkRootElements.IsUltraproduct U π) (x : GL ι K) : ∃ g, entrywiseLimitGL π g = x := by
  obtain ⟨a, ha⟩ := mlim_surjective h x.val
  obtain ⟨b, hb⟩ := mlim_surjective h x⁻¹.val
  have e : ∀ᶠ j in (U : Filter ℕ), a j * b j = 1 :=
    (mlim_eq_iff_eventually_eq h (fun j => a j * b j) fun _ => 1).1 (by
      rw [mlim_pointwise_mul, ha, hb, mlim_const_one]; exact x.mul_inv)
  have : ∀ j, ∃ g : GL ι (k j), a j * b j = 1 → g.val = a j := fun j => by
    by_cases c : a j * b j = 1
    · exact ⟨⟨a j, b j, c, mul_eq_one_comm.1 c⟩, fun _ => rfl⟩
    · exact ⟨1, fun x => (c x).elim⟩
  choose g hg using this
  refine ⟨g, Units.ext (Eq.trans ?_ ha)⟩
  exact (mlim_eq_iff_eventually_eq h _ _).2 (e.mono fun j x => hg j x)

theorem entrywiseLimitGL_mem_upGrp_iff (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (g : ∀ j, GL ι (k j)) :
    entrywiseLimitGL π g ∈ upGrp U π S ↔ ∀ᶠ j in (U : Filter ℕ), g j ∈ S j := by
  have : entrywiseLimitGL π g ∈ upGrp U π S ↔
      lv π (fun j (ij : ι × ι) => (g j).val ij.1 ij.2) ∈ st U π fun j => coordS (S j) := Iff.rfl
  rw [this, mem_st h]
  refine eventually_congr (Eventually.of_forall fun j => ?_)
  constructor
  · rintro ⟨g', hg', e⟩
    have : g' = g j := Units.ext (Matrix.ext fun i i' => congrFun e (i, i'))
    rwa [← this]
  · exact fun x => ⟨_, x, rfl⟩

theorem up_coord (h : LarsenPinkRootElements.IsUltraproduct U π) (X : ∀ j, Set (GL ι (k j))) :
    coordS (upGrp U π X) = stGrp U π X := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · rintro ⟨a, ha, rfl⟩
    have : ∀ j, ∃ g : GL ι (k j), a j ∈ coordS (X j) →
        g ∈ X j ∧ (fun ij : ι × ι => g.val ij.1 ij.2) = a j := fun j => by
      by_cases c : a j ∈ coordS (X j)
      · obtain ⟨g, hg, e⟩ := c
        exact ⟨g, fun _ => ⟨hg, e⟩⟩
      · exact ⟨1, fun x => (c x).elim⟩
    choose g hg using this
    refine ⟨entrywiseLimitGL π g, (entrywiseLimitGL_mem_upGrp_iff h _ _).2 (ha.mono fun j x => (hg j x).1), ?_⟩
    exact (ultralimitVec_eq_iff h (fun j (ij : ι × ι) => (g j).val ij.1 ij.2) a).2 (ha.mono fun j x => (hg j x).2)

end AutomorphyLifting.Q.UltralimitCocycles
end
end
section

open scoped Matrix
open Filter LarsenPinkRootElements.LarsenPinkInequality₂

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.UltralimitCocycles

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
  {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

def upSub (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Subgroup (GL ι (k j))) : Subgroup (GL ι K) where
  carrier := upGrp U π fun j => (S j : Set (GL ι (k j)))
  mul_mem' := fun {x y} hx hy => by
    obtain ⟨a, rfl⟩ := entrywiseLimitGL_surjective h x
    obtain ⟨b, rfl⟩ := entrywiseLimitGL_surjective h y
    rw [← entrywiseLimitGL_mul, entrywiseLimitGL_mem_upGrp_iff h]
    filter_upwards [(entrywiseLimitGL_mem_upGrp_iff h _ _).1 hx, (entrywiseLimitGL_mem_upGrp_iff h _ _).1 hy] with j h1 h2
    exact (S j).mul_mem h1 h2
  one_mem' := by
    rw [← entrywiseLimitGL_one (π := π), entrywiseLimitGL_mem_upGrp_iff h]
    exact Eventually.of_forall fun j => (S j).one_mem
  inv_mem' := fun {x} hx => by
    obtain ⟨a, rfl⟩ := entrywiseLimitGL_surjective h x
    rw [← entrywiseLimitGL_inv, entrywiseLimitGL_mem_upGrp_iff h]
    exact ((entrywiseLimitGL_mem_upGrp_iff h _ _).1 hx).mono fun j h1 => (S j).inv_mem h1

theorem normalisesSet_upGrp (h : LarsenPinkRootElements.IsUltraproduct U π) (S T : ∀ j, Set (GL ι (k j))) (hn : ∀ j, NormalisesSet (S j) (T j)) :
    NormalisesSet (upGrp U π S) (upGrp U π T) := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := entrywiseLimitGL_surjective h x
  obtain ⟨b, rfl⟩ := entrywiseLimitGL_surjective h y
  rw [← entrywiseLimitGL_inv, ← entrywiseLimitGL_mul, ← entrywiseLimitGL_mul, entrywiseLimitGL_mem_upGrp_iff h]
  filter_upwards [(entrywiseLimitGL_mem_upGrp_iff h _ _).1 hx, (entrywiseLimitGL_mem_upGrp_iff h _ _).1 hy] with j h1 h2
  exact hn j _ h1 _ h2

theorem span_pick {F : Type} [Field F] (S : Set (GL ι F)) (hs : SpanAll S) :
    ∃ v : ι × ι → GL ι F, (∀ p, v p ∈ S) ∧ LinearIndependent F fun p => (v p).val := by
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent F ((fun g : GL ι F => g.val) '' S)
  have htop : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → Matrix ι ι F)) := by
    rw [Subtype.range_coe, hsp, hs]
  let B := Module.Basis.mk hli htop
  let e := (Matrix.stdBasis F ι ι).indexEquiv B
  have : ∀ p, ∃ g : GL ι F, g ∈ S ∧ g.val = (e p).1 := fun p => by
    obtain ⟨g, hg, x⟩ := hb (e p).2
    exact ⟨g, hg, x⟩
  choose v hv hve using this
  refine ⟨v, hv, ?_⟩
  have e1 : (fun p => (v p).val) = Subtype.val ∘ e := funext hve
  rw [e1]
  exact hli.comp e e.injective

theorem comb_lim {r : Type} [Fintype r] (c : r → ∀ j, k j) (v : r → ∀ j, Matrix ι ι (k j)) :
    entrywiseLimit π (fun j => ∑ p, c p j • v p j) = ∑ p, π (c p) • entrywiseLimit π (v p) := by
  ext i i'
  simp only [entrywiseLimit, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← map_mul,
    ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply]

theorem linearIndependent_entrywiseLimitGL (h : LarsenPinkRootElements.IsUltraproduct U π) {r : Type} [Fintype r] (v : r → ∀ j, GL ι (k j))
    (hl : ∀ j, LinearIndependent (k j) fun p => (v p j).val) :
    LinearIndependent K fun p => (entrywiseLimitGL π (v p)).val := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  choose d hd using fun p => h.1 (c p)
  have e : ∀ᶠ j in (U : Filter ℕ), ∑ p, d p j • (v p j).val = 0 := by
    refine (mlim_eq_iff_eventually_eq h (fun j => ∑ p, d p j • (v p j).val) fun _ => 0).1 ?_
    rw [comb_lim d fun p j => (v p j).val]
    have z : entrywiseLimit π (fun _ => (0 : Matrix ι ι _)) = 0 := by
      ext i i'
      exact map_zero π
    rw [z, ← hc]
    exact Finset.sum_congr rfl fun p _ => by rw [hd]; rfl
  rw [← hd p, h.2]
  exact e.mono fun j x => Fintype.linearIndependent_iff.1 (hl j) _ x p

theorem span_up (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (hs : ∀ j, SpanAll (S j)) :
    SpanAll (upGrp U π S) := by
  choose v hv hl using fun j => span_pick (S j) (hs j)
  have hli := linearIndependent_entrywiseLimitGL h (fun p j => v j p) hl
  have hc : Fintype.card (ι × ι) = Module.finrank K (Matrix ι ι K) := by
    simp [Module.finrank_matrix]
  have := hli.span_eq_top_of_card_eq_finrank' hc
  rw [SpanAll, eq_top_iff, ← this]
  refine Submodule.span_mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨_, (entrywiseLimitGL_mem_upGrp_iff h _ _).2 (Eventually.of_forall fun j => hv j p), rfl⟩

end AutomorphyLifting.Q.UltralimitCocycles
end
end
section

open scoped Matrix
open Filter LarsenPinkRootElements.LarsenPinkInequality₂

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q.UltralimitCocycles

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
  {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

theorem mlim_mulVec_lv (a : ∀ j, Matrix ι ι (k j)) (w : ∀ j, ι → k j) :
    entrywiseLimit π a *ᵥ lv π w = lv π fun j => a j *ᵥ w j := by
  funext i
  simp only [Matrix.mulVec, dotProduct, entrywiseLimit, Matrix.of_apply, lv, ← map_mul, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply]

theorem limit_vector_add (a b : ∀ j, ι → k j) : lv π (fun j => a j + b j) = lv π a + lv π b :=
  funext fun i => map_add π (fun j => a j i) fun j => b j i

theorem limit_vector_sub (a b : ∀ j, ι → k j) : lv π (fun j => a j - b j) = lv π a - lv π b :=
  funext fun i => map_sub π (fun j => a j i) fun j => b j i

theorem limit_vector_zero : lv π (fun _ => (0 : ι → _)) = 0 :=
  funext fun _ => map_zero π

theorem det_inv_lim (g : ∀ j, GL ι (k j)) :
    (π fun j => ((g j).val.det)⁻¹) = ((entrywiseLimitGL π g).val.det)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have : (entrywiseLimitGL π g).val.det = π fun j => (g j).val.det := det_mlim _
  rw [this, ← map_mul]
  refine Eq.trans (congrArg π (funext fun j => ?_)) (map_one π)
  exact inv_mul_cancel₀ ((Matrix.isUnits_det_units (g j)).ne_zero)

theorem det_affine_matrix_val {F : Type} [Field F] (g : GL ι F) (w : ι → F) : (affineBlockMatrix g.val w).det = 1 := by
  have : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  simp [affineBlockMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Fin.prod_univ_two, this]

def affineGLOfDet {F : Type} [Field F] (g : GL ι F) (w : ι → F) : GL (ι ⊕ Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (affineBlockMatrix g.val w) (by rw [det_affine_matrix_val]; exact one_ne_zero)

theorem affineGLOfDet_val {F : Type} [Field F] (g : GL ι F) (w : ι → F) : (affineGLOfDet g w).val = affineBlockMatrix g.val w := rfl

theorem mlim_affM (g : ∀ j, GL ι (k j)) (w : ∀ j, ι → k j) :
    entrywiseLimit π (fun j => affineBlockMatrix (g j).val (w j)) = affineBlockMatrix (entrywiseLimitGL π g).val (lv π w) := by
  ext x y
  rcases x with i | p <;> rcases y with i' | q
  · rfl
  · by_cases e : q = 0
    · simp [entrywiseLimit, affineBlockMatrix, e, lv]
    · simp only [entrywiseLimit, affineBlockMatrix, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, e, if_false]
      exact map_zero π
  · exact map_zero π
  · have : ∀ (F : Type) [Field F] (d : F), Matrix.diagonal ![1, d] p q =
        if p = q then (if p = 0 then 1 else d) else 0 := fun F _ d => by
      fin_cases p <;> fin_cases q <;> simp
    simp only [entrywiseLimit, affineBlockMatrix, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, this]
    by_cases e : p = q
    · by_cases e' : p = 0
      · simp only [e, if_true]
        simp only [← e, e', if_true]
        exact map_one π
      · simp only [e, if_true]
        simp only [← e, e', if_false]
        exact det_inv_lim g
    · simp only [e, if_false]
      exact map_zero π

theorem aff_up (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (c : ∀ j, GL ι (k j) → ι → k j)
    (c' : GL ι K → ι → K) (hc : ∀ g, c' (entrywiseLimitGL π g) = lv π fun j => c j (g j)) :
    upGrp U π (fun j => affSet (S j) (c j)) = affSet (upGrp U π S) c' := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, rfl⟩ := entrywiseLimitGL_surjective h x
    have hb := (entrywiseLimitGL_mem_upGrp_iff h _ _).1 hx
    have : ∀ j, ∃ g : GL ι (k j), b j ∈ affSet (S j) (c j) →
        g ∈ S j ∧ (b j).val = affineBlockMatrix g.val (c j g) := fun j => by
      by_cases e : b j ∈ affSet (S j) (c j)
      · obtain ⟨g, hg, x⟩ := e
        exact ⟨g, fun _ => ⟨hg, x⟩⟩
      · exact ⟨1, fun x => (e x).elim⟩
    choose a ha using this
    refine ⟨entrywiseLimitGL π a, (entrywiseLimitGL_mem_upGrp_iff h _ _).2 (hb.mono fun j x => (ha j x).1), ?_⟩
    rw [hc, ← mlim_affM]
    exact (mlim_eq_iff_eventually_eq h _ _).2 (hb.mono fun j x => (ha j x).2)
  · rintro ⟨g, hg, e⟩
    obtain ⟨a, rfl⟩ := entrywiseLimitGL_surjective h g
    have hx : x = entrywiseLimitGL π fun j => affineGLOfDet (a j) (c j (a j)) := by
      refine Units.ext (e.trans ?_)
      rw [hc, ← mlim_affM]
      rfl
    rw [hx, entrywiseLimitGL_mem_upGrp_iff h]
    exact ((entrywiseLimitGL_mem_upGrp_iff h _ _).1 hg).mono fun j x => ⟨_, x, rfl⟩

theorem exists_lim (h : LarsenPinkRootElements.IsUltraproduct U π) (c : ∀ j, GL ι (k j) → ι → k j) :
    ∃ c' : GL ι K → ι → K, ∀ g, c' (entrywiseLimitGL π g) = lv π fun j => c j (g j) := by
  choose r hr using fun x : GL ι K => entrywiseLimitGL_surjective (π := π) h x
  refine ⟨fun x => lv π fun j => c j (r x j), fun g => ?_⟩
  refine (ultralimitVec_eq_iff h _ _).2 (((entrywiseLimitGL_eq_iff h _ _).1 (hr (entrywiseLimitGL π g))).mono fun j x => ?_)
  rw [x]

theorem isCoc_upGrp (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (c : ∀ j, GL ι (k j) → ι → k j)
    (c' : GL ι K → ι → K) (hc : ∀ g, c' (entrywiseLimitGL π g) = lv π fun j => c j (g j))
    (hcoc : ∀ j, IsCoc (S j) (c j)) : IsCoc (upGrp U π S) c' := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := entrywiseLimitGL_surjective h x
  obtain ⟨b, rfl⟩ := entrywiseLimitGL_surjective h y
  rw [← entrywiseLimitGL_mul, hc, hc, hc]
  have : (entrywiseLimitGL π a).val *ᵥ (lv π fun j => c j (b j)) = lv π fun j => (a j).val *ᵥ c j (b j) :=
    mlim_mulVec_lv _ _
  rw [this, ← limit_vector_add]
  refine (ultralimitVec_eq_iff h _ _).2 ?_
  filter_upwards [(entrywiseLimitGL_mem_upGrp_iff h _ _).1 hx, (entrywiseLimitGL_mem_upGrp_iff h _ _).1 hy] with j h1 h2
  exact hcoc j _ h1 _ h2

theorem cob_down (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (c : ∀ j, GL ι (k j) → ι → k j)
    (c' : GL ι K → ι → K) (hc : ∀ g, c' (entrywiseLimitGL π g) = lv π fun j => c j (g j))
    (hb : IsCob (upGrp U π S) c') : ∀ᶠ j in (U : Filter ℕ), IsCob (S j) (c j) := by
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, rfl⟩ := ultralimitVec_surjective h v
  have key : ∀ᶠ j in (U : Filter ℕ), ∀ g : GL ι (k j), g ∈ S j → c j g = g.val *ᵥ w j - w j := by
    refine LarsenPinkRootElements.Big.ev_all fun a => LarsenPinkRootElements.Big.ev_imp fun ha => ?_
    have := hv (entrywiseLimitGL π a) ((entrywiseLimitGL_mem_upGrp_iff h _ _).2 ha)
    have e : (entrywiseLimitGL π a).val *ᵥ lv π w = lv π fun j => (a j).val *ᵥ w j := mlim_mulVec_lv _ _
    rw [hc, e, ← limit_vector_sub] at this
    exact (ultralimitVec_eq_iff h _ _).1 this
  exact key.mono fun j x => ⟨w j, x⟩

end AutomorphyLifting.Q.UltralimitCocycles
end
end
section

open scoped Matrix
open Filter

noncomputable section
namespace AutomorphyLifting.Q
open CharactersWithLocalConditions AutomorphyLiftingStatement UltralimitCocycles

theorem propU0 : PropU0 := by
  intro l _ U hl
  obtain ⟨K, _, π, h⟩ := LarsenPinkRootElements.Big.exists_UP (fun j => kl (l j)) U
  refine ⟨K, inferInstance, π, h, LarsenPinkRootElements.Big.alg_closed h, charZero_of_inj_zero fun n hn => ?_⟩
  rw [← map_natCast π n, h.2] at hn
  by_contra hne
  obtain ⟨j, h1, h2⟩ := (hn.and (hl.eventually_gt_atTop n)).exists
  have h3 : (n : kl (l j)) = 0 := by simpa using h1
  have h4 := (CharP.cast_eq_zero_iff (kl (l j)) (l j) n).1 h3
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h4) (by omega)

theorem propU1 : PropU1 := by
  intro ι _ _ k _ K _ U π h
  refine ⟨up_coord h, fun S => ⟨upSub h S, rfl⟩, normalisesSet_upGrp h, span_up h, fun S c hcoc => ?_⟩
  obtain ⟨c', hc⟩ := exists_lim h c
  refine ⟨c', isCoc_upGrp h S c c' hc hcoc, aff_up h S c c' hc, ?_, cob_down h S c c' hc⟩
  exact aff_up h S (fun _ => 0) 0 fun g => limit_vector_zero.symm

end AutomorphyLifting.Q

end
end
