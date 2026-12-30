import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.OrderedSubdivision
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.GeneratorSets

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace ArtinGaloisProofs.FanOrdering
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def psum {n : ℕ} (u : Fin n → E) (i : Fin n) : E := ∑ j ∈ Finset.Iic i, u j

def tl {n : ℕ} (t : Fin n → ℝ) (j : Fin n) : ℝ := ∑ i ∈ Finset.Ici j, t i

def dt {n : ℕ} (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  c i - (if h : i.val + 1 < n then c ⟨i.val + 1, h⟩ else 0)

theorem sum_psum {n : ℕ} (u : Fin n → E) (t : Fin n → ℝ) :
    ∑ i, t i • psum u i = ∑ j, tl t j • u j := by
  simp only [psum, tl, Finset.smul_sum, Finset.sum_smul]
  exact Finset.sum_comm' (fun i j => by simp)

theorem strictAnti_tl_of_pos {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) : StrictAnti (tl t) := by
  intro a b hab
  unfold tl
  refine Finset.sum_lt_sum_of_subset (fun i hi => ?_) (Finset.mem_Ici.2 le_rfl) (fun h => ?_) (ht a)
    (fun j _ _ => (ht j).le)
  · exact Finset.mem_Ici.2 (hab.le.trans (Finset.mem_Ici.1 hi))
  · exact absurd (Finset.mem_Ici.1 h) (not_le.2 hab)

theorem tl_pos_of_pos {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (j : Fin n) : 0 < tl t j :=
  Finset.sum_pos (fun i _ => ht i) ⟨j, Finset.mem_Ici.2 le_rfl⟩

theorem tl_dt_eq_self {n : ℕ} (c : Fin n → ℝ) : ∀ j, tl (dt c) j = c j := by
  suffices h : ∀ m, ∀ j : Fin n, n - j.val = m → tl (dt c) j = c j from fun j => h _ j rfl
  intro m
  induction m with
  | zero => intro j hj; have := j.isLt; omega
  | succ m ih =>
    intro j hj
    by_cases hl : j.val + 1 < n
    · have hs : Finset.Ici j = insert j (Finset.Ici ⟨j.val + 1, hl⟩) := by
        ext i
        simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      have hn : j ∉ Finset.Ici (⟨j.val + 1, hl⟩ : Fin n) := by
        simp [Fin.le_iff_val_le_val]
      rw [tl, hs, Finset.sum_insert hn, ← tl, ih _ (by simp only; omega)]
      simp [dt, hl]
    · have hs : Finset.Ici j = {j} := by
        ext i
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
        have := i.isLt
        omega
      rw [tl, hs, Finset.sum_singleton]
      simp [dt, hl]

theorem mem_openConeOfTuple {n : ℕ} (u : Fin n → E) (c : Fin n → ℝ) (hc : StrictAnti c) (hp : ∀ j, 0 < c j) :
    ∑ j, c j • u j ∈ ArtinGalois.OpenConeFanExistence.openConeOfTuple (psum u) := by
  refine ⟨dt c, fun i => ?_, ?_⟩
  · unfold dt
    split_ifs with h
    · exact sub_pos.2 (hc (show i < ⟨i.val + 1, h⟩ from Fin.lt_iff_val_lt_val.2 (Nat.lt_succ_self _)))
    · simpa using hp i
  · rw [sum_psum]
    simp only [tl_dt_eq_self]

theorem mem_closure_openConeOfTuple {n : ℕ} (u : Fin n → E) (c : Fin n → ℝ) (hc : Antitone c) (hp : ∀ j, 0 ≤ c j) :
    ∑ j, c j • u j ∈ closure (ArtinGalois.OpenConeFanExistence.openConeOfTuple (psum u)) := by
  let f : ℝ → E := fun ε => ∑ j, (c j + ε * ((n : ℝ) - (j.val : ℝ))) • u j
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = ∑ j, c j • u j := by simp [f]
  rw [← h0]
  refine mem_closure_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε (hε : 0 < ε) => mem_openConeOfTuple u _ ?_ ?_)
  · intro a b hab
    have h1 := hc hab.le
    have h2 : (a.val : ℝ) < b.val := by exact_mod_cast hab
    nlinarith [mul_pos hε (sub_pos.2 h2)]
  · intro j
    have : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    nlinarith [hp j, mul_pos hε (sub_pos.2 this)]

theorem exists_sort {n : ℕ} (c : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n), Antitone (c ∘ σ) := by
  refine ⟨Tuple.sort (fun j => -c j), fun a b h => ?_⟩
  have := Tuple.monotone_sort (fun j => -c j) h
  simp only [Function.comp_apply] at this ⊢
  linarith

theorem perm_eq_of_strictAnti {n : ℕ} {C : Fin n → ℝ} (hC : StrictAnti C) (π : Fin n → Fin n)
    (hπ : Function.Bijective π) (h : StrictAnti (C ∘ π)) : π = id := by
  have hm : StrictMono π := fun a b hab => lt_of_not_ge fun hle => absurd (h hab) (not_lt.2 (hC.antitone hle))
  exact (hm.range_inj strictMono_id).1 (by rw [hπ.2.range_eq, Set.range_id])

theorem det_psum {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) (u : Fin n → E) :
    b0.det (psum u) = b0.det u := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hT : b0.toMatrix (psum u) =
      b0.toMatrix u * Matrix.of (fun j i : Fin n => if j ≤ i then (1 : ℝ) else 0) := by
    ext k i
    simp only [Module.Basis.toMatrix_apply, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      psum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have hU : (Matrix.of (fun j i : Fin n => if j ≤ i then (1 : ℝ) else 0)).IsUpperTriangular := by
    intro i j h
    simp only [id] at h
    simp [not_le.2 h]
  rw [hT, Matrix.det_mul, Matrix.det_of_isUpperTriangular hU]
  simp

theorem det_swap {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) (u : Fin n → E) {p q : Fin n} (h : p ≠ q) :
    b0.det (u ∘ Equiv.swap p q) = - b0.det u := by
  rw [AlternatingMap.map_perm, Equiv.Perm.sign_swap h]
  simp

theorem psum_succ {n : ℕ} (u : Fin n → E) {i j : Fin n} (h : i.val = j.val + 1) :
    psum u i = psum u j + u i := by
  have hs : Finset.Iic i = insert i (Finset.Iic j) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  have hn : i ∉ Finset.Iic j := by rw [Finset.mem_Iic, Fin.le_iff_val_le_val]; omega
  unfold psum
  rw [hs, Finset.sum_insert hn, add_comm]

theorem psum_zero {n : ℕ} (u : Fin n → E) {i : Fin n} (h : i.val = 0) : psum u i = u i := by
  have hs : Finset.Iic i = {i} := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  unfold psum
  rw [hs, Finset.sum_singleton]

theorem psum_swap {n : ℕ} (u : Fin n → E) {p q i : Fin n} (hq : q.val = p.val + 1) (hi : i ≠ p) :
    psum (u ∘ Equiv.swap p q) i = psum u i := by
  unfold psum
  rcases lt_or_gt_of_ne hi with h | h
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Iic.1 hj
    rw [Fin.le_iff_val_le_val] at hj'
    rw [Fin.lt_iff_val_lt_val] at h
    simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro e; rw [Fin.ext_iff] at e; omega
    · intro e; rw [Fin.ext_iff] at e; omega
  · refine Equiv.Perm.sum_comp _ _ _ (fun j hj => ?_)
    simp only [Set.mem_setOf_eq] at hj
    simp only [Finset.coe_Iic, Set.mem_Iic]
    by_contra hc
    rw [Fin.lt_iff_val_lt_val] at h
    rw [Fin.le_iff_val_le_val] at hc
    refine hj (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
    · intro e; rw [Fin.ext_iff] at e; omega
    · intro e; rw [Fin.ext_iff] at e; omega

end ArtinGaloisProofs.FanOrdering
