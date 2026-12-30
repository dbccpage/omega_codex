import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.GeneratorSets

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def IsLinearlyIndependentFinset (A : Finset E) : Prop := ∀ w : E → ℝ, ∑ v ∈ A, w v • v = 0 → ∀ v ∈ A, w v = 0

theorem pos_empty {x : E} (h : Pos (∅ : Finset E) x) : x = 0 := by
  obtain ⟨w, -, rfl⟩ := h
  simp

theorem pos_empty_zero : Pos (∅ : Finset E) 0 := ⟨0, by simp, by simp⟩

theorem pos_insert {a : E} {A : Finset E} (ha : a ∉ A) {x : E} (h : Pos (insert a A) x) :
    ∃ t : ℝ, 0 < t ∧ ∃ r, Pos A r ∧ x = t • a + r := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨w a, hw a (Finset.mem_insert_self a A), _,
    ⟨w, fun v hv => hw v (Finset.mem_insert_of_mem hv), rfl⟩, ?_⟩
  rw [Finset.sum_insert ha]

theorem pos_insert_mk {a : E} {A : Finset E} (ha : a ∉ A) {t : ℝ} (ht : 0 < t) {r : E}
    (hr : Pos A r) : Pos (insert a A) (t • a + r) := by
  obtain ⟨w, hw, rfl⟩ := hr
  refine ⟨Function.update w a t, fun v hv => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · simpa using ht
    · rw [Function.update_of_ne (fun e : v = a => ha (e ▸ hv))]
      exact hw v hv
  · rw [Finset.sum_insert ha, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (fun e : v = a => ha (e ▸ hv))]

theorem cl_of_mem {A : Finset E} {v : E} (hv : v ∈ A) : MemClosedCone A v :=
  ⟨fun u => if u = v then 1 else 0, fun u _ => by dsimp only; split_ifs <;> norm_num, by simp [hv]⟩

theorem cl_trans {A B : Finset E} (h : ∀ v ∈ B, MemClosedCone A v) {x : E} (hx : MemClosedCone B x) : MemClosedCone A x := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact Finset.sum_induction _ (MemClosedCone A) (fun _ _ => MemClosedCone.add) (cl_zero A)
    fun v hv => (h v hv).smul (hw v hv)

theorem linearIndependent_insert_of_notMem_span {a : E} {A : Finset E} (hA : IsLinearlyIndependentFinset A) (ha : a ∉ Submodule.span ℝ (↑A : Set E)) :
    IsLinearlyIndependentFinset (insert a A) := by
  have haA : a ∉ A := fun h => ha (Submodule.subset_span h)
  intro w hw
  rw [Finset.sum_insert haA] at hw
  have h0 : w a = 0 := by
    by_contra hne
    apply ha
    have e : a = (-(w a)⁻¹) • ∑ v ∈ A, w v • v := by
      rw [eq_neg_of_add_eq_zero_right hw, neg_smul, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv))
  rw [h0, zero_smul, zero_add] at hw
  intro v hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact h0
  · exact hA w hw v hv

def top (σ : Finset E) : List (Finset E) → Finset E
  | [] => σ
  | τ :: _ => τ

def S (b : Finset E → E) (σ : Finset E) (l : List (Finset E)) : Finset E := σ ∪ (l.map b).toFinset

theorem S_nil (b : Finset E → E) (σ : Finset E) : S b σ [] = σ := by simp [S]

theorem S_cons (b : Finset E → E) (σ τ : Finset E) (l : List (Finset E)) :
    S b σ (τ :: l) = insert (b τ) (S b σ l) := by
  simp [S, Finset.union_insert]

structure Rep (𝒦 : Set (Finset E)) (U : Finset E → Prop) (σ : Finset E) (l : List (Finset E)) :
    Prop where
  base : σ = ∅ ∨ (σ ∈ 𝒦 ∧ ¬ U σ)
  chain : l.Pairwise (fun a d => d ⊂ a)
  mem : ∀ τ ∈ l, τ ∈ 𝒦 ∧ U τ
  sub : ∀ τ ∈ l, σ ⊆ τ

def RelativeDerivedSubdivision (𝒦 : Set (Finset E)) (U : Finset E → Prop) (b : Finset E → E) : Set (Finset E) :=
  {ρ | ρ.Nonempty ∧ ∃ σ l, Rep 𝒦 U σ l ∧ ρ = S b σ l}

structure Ctx (Ω : Set E) (𝒦 : Set (Finset E)) (U : Finset E → Prop) (b : Finset E → E) : Prop where
  cone : OpenCone Ω
  fan : SetFan Ω 𝒦
  up : ∀ τ ∈ 𝒦, U τ → ∀ τ' ∈ 𝒦, τ ⊆ τ' → U τ'
  mark : ∀ τ ∈ 𝒦, U τ → Pos τ (b τ)

variable {Ω : Set E} {𝒦 : Set (Finset E)} {U : Finset E → Prop} {b : Finset E → E}

theorem Rep.tail {σ τ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ (τ :: l)) : Rep 𝒦 U σ l :=
  ⟨h.base, (List.pairwise_cons.1 h.chain).2, fun d hd => h.mem d (List.mem_cons_of_mem _ hd),
    fun d hd => h.sub d (List.mem_cons_of_mem _ hd)⟩

theorem Rep.head {σ τ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ (τ :: l)) :
    τ ∈ 𝒦 ∧ U τ ∧ σ ⊆ τ ∧ ∀ d ∈ l, d ⊂ τ :=
  ⟨(h.mem τ List.mem_cons_self).1, (h.mem τ List.mem_cons_self).2, h.sub τ List.mem_cons_self,
    (List.pairwise_cons.1 h.chain).1⟩

theorem Rep.sub_top {σ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ l) :
    σ ⊆ top σ l ∧ ∀ d ∈ l, d ⊆ top σ l := by
  rcases l with _ | ⟨τ, l⟩
  · exact ⟨subset_rfl, by simp⟩
  · obtain ⟨-, -, hs, hlt⟩ := h.head
    refine ⟨hs, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact subset_rfl
    · exact (hlt d hd).subset

theorem Rep.top_mem {σ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ l)
    (hne : (S b σ l).Nonempty) : top σ l ∈ 𝒦 := by
  rcases l with _ | ⟨τ, l⟩
  · rw [S_nil] at hne
    rcases h.base with rfl | ⟨hσ, -⟩
    · exact absurd hne (by simp)
    · exact hσ
  · exact h.head.1

theorem S_eq_empty {σ : Finset E} {l : List (Finset E)} (h : S b σ l = ∅) : σ = ∅ ∧ l = [] := by
  rcases l with _ | ⟨τ, l⟩
  · rw [S_nil] at h
    exact ⟨h, rfl⟩
  · rw [S_cons] at h
    exact absurd h (Finset.insert_ne_empty _ _)

theorem Ctx.S_cl (C : Ctx Ω 𝒦 U b) {σ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ l) :
    ∀ v ∈ S b σ l, MemClosedCone (top σ l) v := by
  intro v hv
  obtain ⟨hσ, hl⟩ := h.sub_top
  unfold S at hv
  rcases Finset.mem_union.1 hv with hv | hv
  · exact cl_of_mem (hσ hv)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    exact (C.mark d (h.mem d hd).1 (h.mem d hd).2).cl.mono (hl d hd)

theorem Ctx.top_ssubset_of_rep_cons (C : Ctx Ω 𝒦 U b) {σ τ : Finset E} {l : List (Finset E)}
    (h : Rep 𝒦 U σ (τ :: l)) : top σ l ⊂ τ := by
  obtain ⟨hτ, hU, hs, hlt⟩ := h.head
  rcases l with _ | ⟨d, l⟩
  · show σ ⊂ τ
    refine Finset.ssubset_iff_subset_ne.2 ⟨hs, fun e => ?_⟩
    rcases h.base with e' | ⟨-, hn⟩
    · exact (C.fan.ne _ hτ).ne_empty (e.symm.trans e')
    · exact hn (by rw [e]; exact hU)
  · exact hlt d List.mem_cons_self

theorem Ctx.top_span (C : Ctx Ω 𝒦 U b) {σ τ : Finset E} {l : List (Finset E)}
    (h : Rep 𝒦 U σ (τ :: l)) : b τ ∉ Submodule.span ℝ (↑(top σ l) : Set E) := by
  obtain ⟨hτ, hU, -, -⟩ := h.head
  exact C.fan.not_mem_span hτ (C.top_ssubset_of_rep_cons h) (C.mark τ hτ hU)

theorem Ctx.S_span (C : Ctx Ω 𝒦 U b) {σ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ l) :
    ∀ v ∈ S b σ l, v ∈ Submodule.span ℝ (↑(top σ l) : Set E) :=
  fun v hv => cl_span (C.S_cl h v hv)

theorem Ctx.notin (C : Ctx Ω 𝒦 U b) {σ τ : Finset E} {l : List (Finset E)}
    (h : Rep 𝒦 U σ (τ :: l)) : b τ ∉ S b σ l :=
  fun hv => C.top_span h (C.S_span h.tail _ hv)

theorem Ctx.pos_top (C : Ctx Ω 𝒦 U b) {σ : Finset E} {l : List (Finset E)} (h : Rep 𝒦 U σ l)
    {x : E} (hx : Pos (S b σ l) x) : Pos (top σ l) x := by
  rcases l with _ | ⟨τ, l⟩
  · rwa [S_nil] at hx
  · rw [S_cons] at hx
    obtain ⟨t, ht, r, hr, rfl⟩ := pos_insert (C.notin h) hx
    obtain ⟨hτ, hU, -, -⟩ := h.head
    have hc := C.S_cl h.tail
    have htop := (C.top_ssubset_of_rep_cons h).subset
    exact ((C.mark τ hτ hU).smul ht).add_cl (cl_trans (fun v hv => (hc v hv).mono htop) hr.cl)

theorem Ctx.li (C : Ctx Ω 𝒦 U b) {σ : Finset E} :
    ∀ {l : List (Finset E)}, Rep 𝒦 U σ l → IsLinearlyIndependentFinset (S b σ l)
  | [], h => by
    rw [S_nil]
    rcases h.base with rfl | ⟨hσ, -⟩
    · intro w _ v hv
      simp at hv
    · exact C.fan.li σ hσ
  | τ :: l, h => by
    rw [S_cons]
    refine linearIndependent_insert_of_notMem_span (C.li h.tail) fun hs => C.top_span h ?_
    exact (Submodule.span_le.2 (fun v hv => C.S_span h.tail v hv)) hs

end ArtinGaloisProofs.FanDerivedSubdivision
