import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FiniteResolution.CellsToBar
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CellResolutionFiniteness
open ArtinGalois.ArithmeticFiniteResolution

variable {G : Type} [Group G] {C : Type} [MulAction G C]
variable (d : C → (C →₀ ℂ)) (dim : C → ℕ) (c0 : C)

def fill (k : ℕ) (z : C →₀ ℂ) : C →₀ ℂ :=
  if h : ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = k) ∧ Finsupp.linearCombination ℂ d w = z then Classical.choose h else 0

def psN : ℕ → List G → (C →₀ ℂ)
  | 0, _ => 0
  | _ + 1, [] => 0
  | 1, x :: _ => Finsupp.single (x • c0) 1
  | n + 2, x :: s => trC x (fill d dim (n + 1) (Finsupp.linearCombination ℂ (psN (n + 1)) (bdL ((x :: s).map (x⁻¹ * ·)))))

def ps (τ : List G) : C →₀ ℂ := psN d dim c0 τ.length τ

variable {d dim c0}

lemma fill_dim (k : ℕ) (z : C →₀ ℂ) : ∀ c ∈ (fill d dim k z).support, dim c = k := by
  unfold fill
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · simp

lemma fill_spec (k : ℕ) (z : C →₀ ℂ) (h : ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = k) ∧ Finsupp.linearCombination ℂ d w = z) :
    Finsupp.linearCombination ℂ d (fill d dim k z) = z := by
  unfold fill
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

lemma ps_nil : ps (G := G) d dim c0 [] = 0 := rfl

lemma ps_one (x : G) : ps (G := G) d dim c0 [x] = Finsupp.single (x • c0) 1 := rfl

lemma barToCell_cons_cons (x y : G) (s : List G) : ps (G := G) d dim c0 (x :: y :: s) =
    trC x (fill d dim (s.length + 1) (Finsupp.linearCombination ℂ (ps d dim c0) (bdL ((x :: y :: s).map (x⁻¹ * ·))))) := by
  show psN d dim c0 (s.length + 2) (x :: y :: s) = _
  rw [psN]
  rw [linearCombination_congr_support (psN d dim c0 (s.length + 1)) (ps (G := G) d dim c0) _ ?_]
  intro u hu
  have := length_of_mem_support_listBoundary _ u hu
  simp at this
  unfold ps; rw [show u.length = s.length + 1 by omega]

lemma cellTranslate_mul (γ δ : G) (z : C →₀ ℂ) : trC (γ * δ) z = trC γ (trC δ z) := by
  simp only [trC, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext c
  simp [mul_smul]

lemma ps_smul (γ : G) (τ : List G) : ps (G := G) d dim c0 (τ.map (γ * ·)) = trC γ (ps d dim c0 τ) := by
  match τ with
  | [] => simp [ps_nil]
  | [x] => rw [List.map_cons, List.map_nil, ps_one, ps_one, cellTranslate_single, mul_smul]
  | x :: y :: s =>
    rw [List.map_cons, List.map_cons, barToCell_cons_cons, barToCell_cons_cons, List.length_map, ← cellTranslate_mul]
    have e : ((γ * x) :: (γ * y) :: s.map (γ * ·)).map ((γ * x)⁻¹ * ·) = (x :: y :: s).map (x⁻¹ * ·) := by
      simp [List.map_map, Function.comp_def, mul_assoc]
    rw [e]

lemma ps_dim (hdim : ∀ (γ : G) (c : C), dim (γ • c) = dim c) (hc0 : dim c0 = 0) :
    ∀ τ : List G, ∀ c ∈ (ps (G := G) d dim c0 τ).support, dim c + 1 = τ.length := by
  intro τ
  match τ with
  | [] => simp [ps_nil]
  | [x] =>
    intro c hc
    rw [ps_one] at hc
    have := Finsupp.support_single_subset hc
    rw [Finset.mem_singleton] at this
    subst this; simp [hdim, hc0]
  | x :: y :: s =>
    intro c hc
    rw [barToCell_cons_cons, trC, Finsupp.lmapDomain_apply] at hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    rw [hdim, fill_dim _ _ c' hc']
    simp

lemma lc_ps_tr (γ : G) (w : List G →₀ ℂ) :
    Finsupp.linearCombination ℂ (ps (G := G) d dim c0) (tr γ w) = trC γ (Finsupp.linearCombination ℂ (ps d dim c0) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => rw [tr_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, ps_smul, map_smul]

lemma linearCombination_cellTranslate (hdeq : ∀ (γ : G) (c : C), d (γ • c) = trC γ (d c)) (γ : G) (z : C →₀ ℂ) :
    Finsupp.linearCombination ℂ d (trC γ z) = trC γ (Finsupp.linearCombination ℂ d z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => rw [cellTranslate_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hdeq, map_smul]

theorem ps_chain (q : ℕ) (hdim : ∀ (γ : G) (c : C), dim (γ • c) = dim c) (hc0 : dim c0 = 0)
    (hdeq : ∀ (γ : G) (c : C), d (γ • c) = trC γ (d c))
    (hac0 : ∀ z : C →₀ ℂ, (∀ c ∈ z.support, dim c = 0) → (z.sum fun _ a => a) = 0 →
      ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = 1) ∧ Finsupp.linearCombination ℂ d w = z)
    (hac : ∀ n, 1 ≤ n → n ≤ q → ∀ z : C →₀ ℂ, (∀ c ∈ z.support, dim c = n) → Finsupp.linearCombination ℂ d z = 0 →
      ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = n + 1) ∧ Finsupp.linearCombination ℂ d w = z) :
    ∀ n, n ≤ q → ∀ τ : List G, τ.length = n + 2 →
      Finsupp.linearCombination ℂ d (ps d dim c0 τ) = Finsupp.linearCombination ℂ (ps d dim c0) (bdL τ) := by
  intro n
  induction n with
  | zero =>
    intro _ τ hτ
    match τ, hτ with
    | x :: y :: s, hτ =>
      have hs : s = [] := by simpa using hτ
      subst hs
      have hex : ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = 0 + 1) ∧ Finsupp.linearCombination ℂ d w =
          Finsupp.linearCombination ℂ (ps (G := G) d dim c0) (bdL ([x, y].map (x⁻¹ * ·))) := by
        apply hac0
        · intro c hc
          have h1 : c ∈ (Finsupp.linearCombination ℂ (ps (G := G) d dim c0) (bdL ([x, y].map (x⁻¹ * ·)))).support := hc
          simp only [List.map_cons, List.map_nil, listBoundary_cons, bdL, consChain_apply, Finsupp.mapDomain_zero, sub_zero,
            Finsupp.mapDomain_single, map_sub, Finsupp.linearCombination_single, one_smul, ps_one] at h1
          rcases Finset.mem_union.1 (Finsupp.support_sub h1) with h | h <;>
          · have := Finsupp.support_single_subset h
            rw [Finset.mem_singleton] at this
            subst this; simp [hdim, hc0]
        · simp only [List.map_cons, List.map_nil, listBoundary_cons, bdL, consChain_apply, Finsupp.mapDomain_zero, sub_zero,
            Finsupp.mapDomain_single, map_sub, Finsupp.linearCombination_single, one_smul, ps_one]
          rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]
      rw [barToCell_cons_cons, linearCombination_cellTranslate hdeq, fill_spec (([] : List G).length + 1) _ hex, ← lc_ps_tr, ← listBoundary_map_mul, norm_eq]
  | succ n ih =>
    intro hn τ hτ
    match τ, hτ with
    | x :: y :: s, hτ =>
      have hs : s.length = n + 1 := by simpa using hτ
      set r := (x :: y :: s).map (x⁻¹ * ·) with hr_def
      have hr : r.length = n + 3 := by rw [hr_def]; simp [hs]
      have hw : ∀ u ∈ (bdL r).support, u.length = n + 2 := by
        intro u hu; have := length_of_mem_support_listBoundary r u hu; omega
      have hex : ∃ w : C →₀ ℂ, (∀ c ∈ w.support, dim c = s.length + 1) ∧ Finsupp.linearCombination ℂ d w =
          Finsupp.linearCombination ℂ (ps (G := G) d dim c0) (bdL r) := by
        rw [hs]
        apply hac (n + 1) (by omega) hn
        · intro c hc
          rw [Finsupp.linearCombination_apply] at hc
          obtain ⟨u, hu, hcu⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hc)
          have h2 := ps_dim hdim hc0 u c (Finsupp.support_smul hcu)
          rw [hw u hu] at h2
          omega
        · rw [map_linearCombination_eq, linearCombination_congr_support _ (fun u => Finsupp.linearCombination ℂ (ps d dim c0) (bdL u)) _
            (fun u hu => ih (by omega) u (hw u hu)), ← map_linearCombination_eq]
          have := boundary_listBoundary r
          rw [bd] at this
          rw [this, map_zero]
      have e2 : ps (G := G) d dim c0 (x :: y :: s) =
          trC x (fill d dim (s.length + 1) (Finsupp.linearCombination ℂ (ps d dim c0) (bdL r))) := barToCell_cons_cons x y s
      rw [e2, linearCombination_cellTranslate hdeq, fill_spec _ _ hex, ← lc_ps_tr, ← listBoundary_map_mul, hr_def, norm_eq]

end ArtinGaloisProofs.CellResolutionFiniteness
