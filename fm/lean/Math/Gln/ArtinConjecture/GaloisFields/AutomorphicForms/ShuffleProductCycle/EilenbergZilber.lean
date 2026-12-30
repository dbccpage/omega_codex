import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.ShufflePathSign
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

theorem affineSimplexMap_face {F : Type} [AddCommGroup F] [Module ℝ F] {m : ℕ} (V : Fin (m + 2) → F) (j : Fin (m + 2))
    (u : Fin m → ℝ) : affineSimplexMap V (face j u) = affineSimplexMap (V ∘ j.succAbove) u := by
  induction j using Fin.cases with
  | zero =>
    simp only [face, Fin.cases_zero, affineSimplexMap, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
      Fin.succAbove_zero]
    rw [sub_smul, one_smul, Finset.sum_smul]
    have : ∀ i : Fin m, u i • (V i.succ.succ - V 0) = u i • (V i.succ.succ - V (0 : Fin (m + 1)).succ) +
        u i • (V (0 : Fin (m + 1)).succ - V 0) := fun i => by rw [← smul_add]; congr 1; abel
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
    abel
  | succ k =>
    simp only [face, Fin.cases_succ, affineSimplexMap, Function.comp_apply, Fin.succ_succAbove_zero]
    rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same, zero_smul, zero_add]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.insertNth_apply_succAbove, Fin.succ_succAbove_succ]

theorem getD_ofFn {W : Type} [Zero W] {n : ℕ} (τ : Fin (n + 1) → W) (k : Fin (n + 1)) :
    (List.ofFn τ).getD k 0 = τ k := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]

section
variable {W E : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]

theorem curvedCell_ofFn (G : W × W → E) {n : ℕ} (τ : Fin (n + 1) → W × W) (u : Fin n → ℝ) :
    curvedCell G (List.ofFn τ) u = G (affineSimplexMap (fun k => (τ k).1) u, affineSimplexMap (fun k => (τ k).2) u) := by
  unfold curvedCell
  simp only [getD_ofFn]

theorem affineCell_ofFn (G : W × W → E) {n : ℕ} (τ : Fin (n + 1) → W × W) (u : Fin n → ℝ) :
    affineCell G (List.ofFn τ) u = affineSimplexMap (fun k => G (τ k)) u := by
  unfold affineCell
  simp only [getD_ofFn]

theorem straightLineCellHomotopy_face (G : W × W → E) {m : ℕ} (τ : Fin (m + 2) → W × W) (j : Fin (m + 2)) (s : ℝ) (u : Fin m → ℝ) :
    straightLineCellHomotopy G (List.ofFn τ) (s, face j u) = straightLineCellHomotopy G (List.ofFn (τ ∘ j.succAbove)) (s, u) := by
  simp only [straightLineCellHomotopy, curvedCell_ofFn, affineCell_ofFn]
  rw [affineSimplexMap_face (fun k => (τ k).1), affineSimplexMap_face (fun k => (τ k).2), affineSimplexMap_face (fun k => G (τ k))]
  rfl

end

def vertexSeq {W : Type} [Zero W] {n : ℕ} (y : Fin (n + 1) → W) (i : ℕ) : W := if h : i < n + 1 then y ⟨i, h⟩ else 0

theorem ofFn_vertexSeq {W : Type} [Zero W] {n : ℕ} (y : Fin (n + 1) → W) :
    (List.ofFn fun i : Fin (n + 1) => vertexSeq y i) = List.ofFn y := by
  congr 1; funext i; simp [vertexSeq, i.isLt]

theorem vert_sum {W : Type} [AddCommGroup W] [Module ℝ W] {q : ℕ} (y : Fin (q + 1) → W) (i : ℕ) (hi : i ≤ q) :
    ∑ m : Fin q, vert q i m • (y m.succ - y 0) = vertexSeq y i - y 0 := by
  rcases i with _ | i
  · simp [vert, vertexSeq]
  · rw [Finset.sum_eq_single ⟨i, by omega⟩]
    · simp [vert, vertexSeq, show i + 1 < q + 1 by omega, Fin.succ]
    · intro m _ hm
      have : m.val ≠ i := fun h => hm (Fin.ext (by simpa using h))
      simp [vert, this]
    · simp

theorem affineSimplexMap_shuffleSimplex {W : Type} [AddCommGroup W] [Module ℝ W] (q q' : ℕ) (A : Finset ℕ)
    (hA : A ∈ Finset.powersetCard q (Finset.range (q + q'))) (y' : Fin (q + 1) → W) (y : Fin (q' + 1) → W)
    (u : Fin (q + q') → ℝ) :
    affineSimplexMap y' (shuffleSimplex q q' A u).1 = affineSimplexMap (fun k : Fin (q + q' + 1) => vertexSeq y' (cnt A k)) u ∧
    affineSimplexMap y (shuffleSimplex q q' A u).2 = affineSimplexMap (fun k : Fin (q + q' + 1) => vertexSeq y (k.val - cnt A k)) u := by
  have hb := fun k hk => path_bounds q q' A hA k hk
  constructor
  · simp only [shuffleSimplex, Prod.fst_sum, Prod.smul_fst, affineSimplexMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    have h0 : vertexSeq y' (cnt A ((0 : Fin (q + q' + 1)) : ℕ)) = y' 0 := by simp [vertexSeq, cnt_zero]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [vert_sum y' _ (hb _ (by omega)).1]
    rfl
  · simp only [shuffleSimplex, Prod.snd_sum, Prod.smul_snd, affineSimplexMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    have h0 : vertexSeq y (((0 : Fin (q + q' + 1)) : ℕ) - cnt A ((0 : Fin (q + q' + 1)) : ℕ)) = y 0 := by
      simp [vertexSeq, cnt_zero]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [vert_sum y _ (hb _ (by omega)).2]
    rfl

theorem contDiff_affineSimplexMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (V : Fin (n + 1) → F) :
    ContDiff ℝ ∞ (affineSimplexMap V) := by
  unfold affineSimplexMap
  exact contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const)

theorem ofFn_getD {V : Type} [Zero V] (l : List V) {n : ℕ} (h : l.length = n + 1) :
    l = List.ofFn fun k : Fin (n + 1) => l.getD k 0 := by
  apply List.ext_getElem (by simp [h])
  intro k h1 h2
  rw [List.getElem_ofFn, List.getD_eq_getElem]

theorem eilenbergZilber_shuffle_holds : EilenbergZilberPrism := by
  intro hTri hHom W E _ _ _ _ _ O S hO hOc hSc G hG q q' m h β hβ1 hβ2 y' y hy' hy
  have hsm : ContDiff ℝ ∞ (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => (affineSimplexMap y' p.1, affineSimplexMap y p.2)) :=
    ((contDiff_affineSimplexMap y').comp contDiff_fst).prodMk ((contDiff_affineSimplexMap y).comp contDiff_snd)
  have hC : ∀ t ∈ Setup.simp q, ∀ t' ∈ Setup.simp q',
      ContDiffAt ℝ ∞ (fun p : (Fin q → ℝ) × (Fin q' → ℝ) => G (affineSimplexMap y' p.1, affineSimplexMap y p.2)) (t, t') ∧
        G (affineSimplexMap y' t, affineSimplexMap y t') ∈ O := by
    intro t ht t' ht'
    have h1 := hG _ (affineSimplexMap_mem hSc y' hy' t ht) _ (affineSimplexMap_mem hSc y hy t' ht')
    exact ⟨h1.1.comp (t, t') hsm.contDiffAt, h1.2⟩
  refine (hTri E O hO q q' β (fun p => G (affineSimplexMap y' p.1, affineSimplexMap y p.2)) hβ1.continuousOn hC).trans ?_
  have hstep : (∑ A ∈ Finset.powersetCard q (Finset.range (q + q')),
      (-1) ^ ((Finset.range (q + q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
        simplexFormIntegral β ((fun p : (Fin q → ℝ) × (Fin q' → ℝ) => G (affineSimplexMap y' p.1, affineSimplexMap y p.2)) ∘ shuffleSimplex q q' A)) =
      ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn y') (List.ofFn y) (fun l => simplexFormIntegral β (curvedCell G l)) := by
    rw [← ofFn_vertexSeq y', ← ofFn_vertexSeq y, ← shuffleSumRecursive_holds W W q q' (fun l => simplexFormIntegral β (curvedCell G l)) (vertexSeq y') (vertexSeq y)]
    refine Finset.sum_congr rfl fun A hA => ?_
    congr 2
    funext u
    rw [curvedCell_ofFn]
    simp only [Function.comp_apply]
    rw [(affineSimplexMap_shuffleSimplex q q' A hA y' y u).1, (affineSimplexMap_shuffleSimplex q q' A hA y' y u).2]
    rfl
  rw [hstep, ← ArtinGaloisProofs.EilenbergZilberSlant.sh_sub]
  refine sh_congr' (fun p => p.1 ∈ S ∧ p.2 ∈ S) _ _ _ _ ?_ ?_
  · intro x hx z hz
    simp only [List.mem_ofFn, Set.mem_range] at hx hz
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact ⟨hy' i, hy j⟩
  intro l hlen hl
  simp only [List.length_ofFn] at hlen
  clear hstep
  generalize hn : q + q' = n at h β hβ1 hβ2 ⊢
  subst h
  have hlen' : l.length = m + 1 + 1 := by omega
  have hτ := getD_mem l (fun p => p.1 ∈ S ∧ p.2 ∈ S) hl hlen'
  rw [ofFn_getD l hlen']
  set τ : Fin (m + 1 + 1) → W × W := fun k => l.getD k 0 with hτdef
  have hfun : straightLineCellHomotopy G (List.ofFn τ) = fun z : ℝ × (Fin (m + 1) → ℝ) =>
      (1 - z.1) • G (affineSimplexMap (fun k => (τ k).1) z.2, affineSimplexMap (fun k => (τ k).2) z.2) + z.1 • affineSimplexMap (fun k => G (τ k)) z.2 := by
    funext z
    simp only [straightLineCellHomotopy, curvedCell_ofFn, affineCell_ofFn]
  have hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Setup.simp (m + 1),
      ContDiffAt ℝ ∞ (straightLineCellHomotopy G (List.ofFn τ)) (s, t) ∧ straightLineCellHomotopy G (List.ofFn τ) (s, t) ∈ O := by
    intro s hs t ht
    have ha := affineSimplexMap_mem hSc (fun k => (τ k).1) (fun k => (hτ k).1) t ht
    have hb := affineSimplexMap_mem hSc (fun k => (τ k).2) (fun k => (hτ k).2) t ht
    have hc := affineSimplexMap_mem hOc (fun k => G (τ k)) (fun k => (hG _ (hτ k).1 _ (hτ k).2).2) t ht
    have hG1 := hG _ ha _ hb
    rw [hfun]
    refine ⟨?_, hOc hG1.2 hc (by linarith [hs.2]) hs.1 (by ring)⟩
    have hp : ContDiff ℝ ∞ (fun z : ℝ × (Fin (m + 1) → ℝ) =>
        (affineSimplexMap (fun k => (τ k).1) z.2, affineSimplexMap (fun k => (τ k).2) z.2)) :=
      ((contDiff_affineSimplexMap _).comp contDiff_snd).prodMk ((contDiff_affineSimplexMap _).comp contDiff_snd)
    exact ((contDiffAt_const.sub contDiffAt_fst).smul (hG1.1.comp (s, t) hp.contDiffAt)).add
      (contDiffAt_fst.smul ((contDiff_affineSimplexMap _).comp contDiff_snd).contDiffAt)
  have hH := hHom E O hO m β (straightLineCellHomotopy G (List.ofFn τ)) hβ1 hβ2 hh
  have e1 : (fun t : Fin (m + 1) → ℝ => straightLineCellHomotopy G (List.ofFn τ) (1, t)) = affineCell G (List.ofFn τ) := by
    funext t; simp [straightLineCellHomotopy]
  have e0 : (fun t : Fin (m + 1) → ℝ => straightLineCellHomotopy G (List.ofFn τ) (0, t)) = curvedCell G (List.ofFn τ) := by
    funext t; simp [straightLineCellHomotopy]
  have ef : ∀ j : Fin (m + 1 + 1), (fun z : ℝ × (Fin m → ℝ) => straightLineCellHomotopy G (List.ofFn τ) (z.1, face j z.2)) =
      straightLineCellHomotopy G (List.ofFn (τ ∘ j.succAbove)) := by
    intro j; funext z; exact straightLineCellHomotopy_face G τ j z.1 z.2
  rw [e1, e0] at hH
  simp only [ef] at hH
  rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_ofFn (m + 1) _ τ]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← hH]
  ring

end ArtinGaloisProofs.z6cyc2
