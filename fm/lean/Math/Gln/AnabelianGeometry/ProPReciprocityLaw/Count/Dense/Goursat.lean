import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter Matrix

variable {G k : Type} [Field k] {r : ℕ} {F : Filter G}

def traceless (X : Mat r k) : Mat r k := X - (X.trace / r) • 1

lemma trace_traceless (hr : (r : k) ≠ 0) (X : Mat r k) : (traceless X).trace = 0 := by
  simp [traceless, hr]

lemma traceless_add (X : Mat r k) : traceless X + (X.trace / r) • 1 = X := sub_add_cancel _ _

lemma frequently_not_isDiag (hr : 2 ≤ r) {ρ : G → Mat r k} (h : IsFull F ρ) :
    ∃ᶠ σ in F, ¬(ρ σ).IsDiag := by
  have := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin r)
  rw [← not_eventually]
  intro hd
  refine (h (k ∙ single a b 1) (fun X hX => ?_) (hd.mono fun σ hσ X hX => ?_)).elim
    (fun h => ?_) fun h => ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hX
    simp [hab]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hX
    rw [← hσ.diagonal_diag, inv_diagonal]
    refine Submodule.mem_span_singleton.2 ⟨ρ σ a a * c * Ring.inverse (ρ σ).diag b, ?_⟩
    ext x y
    simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply]
    split_ifs with e <;> simp [e]
  · rw [Submodule.span_singleton_eq_bot] at h
    simpa using congrFun₂ h a b
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h (single b a 1) (by simp [hab.symm]))
    simpa [hab] using congrFun₂ hc b a

lemma eq_top_of_isFull (hr : (r : k) ≠ 0) {ρ : G → Mat r k} (h : IsFull F ρ)
    {U : Submodule k (Mat r k)} (h1 : 1 ∈ U)
    (hU : ∀ᶠ σ in F, IsUnit (ρ σ) ∧ ∀ X ∈ U, ρ σ * X * (ρ σ)⁻¹ ∈ U) {X : Mat r k} (hX : X ∈ U)
    (hne : traceless X ≠ 0) : U = ⊤ := by
  obtain h | h := h (U ⊓ LinearMap.ker (traceLinearMap (Fin r) k k)) (fun _ h => h.2)
    (hU.mono fun σ hσ X hX => ⟨hσ.2 X hX.1, (trace_conj hσ.1 X).trans hX.2⟩)
  · exact (hne (h.le ⟨sub_mem hX (U.smul_mem _ h1), trace_traceless hr X⟩)).elim
  · exact Submodule.eq_top_iff'.2 fun Y =>
      traceless_add Y ▸ add_mem (h _ (trace_traceless hr Y)).1 (U.smul_mem _ h1)

variable {V : Type} [DecidableEq V] {ρ : V → G → Mat r k} {L : Submodule k (V → Mat r k)}

variable (F ρ L) in
def IsInvariant : Prop :=
  ∀ᶠ σ in F, (∀ v, IsUnit (ρ v σ)) ∧ ∀ X ∈ L, (fun v => ρ v σ * X v * (ρ v σ)⁻¹) ∈ L

lemma IsInvariant.exists_apply_eq (hL : IsInvariant F ρ L) (hr : (r : k) ≠ 0) {v : V}
    (h : IsFull F (ρ v)) (h1 : Pi.single v 1 ∈ L) (hne : ∃ X ∈ L, traceless (X v) ≠ 0) (Y : Mat r k) :
    ∃ X ∈ L, X v = Y := by
  obtain ⟨X, hX, hne⟩ := hne
  refine Submodule.eq_top_iff'.1 (eq_top_of_isFull (U := L.map (LinearMap.proj v)) hr h
    ⟨_, h1, by simp⟩ (hL.mono fun σ hσ => ⟨hσ.1 v, ?_⟩) ⟨X, hX, rfl⟩ hne) Y
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨_, hσ.2 X hX, rfl⟩

lemma IsInvariant.isLinked (hL : IsInvariant F ρ L) (hr : (r : k) ≠ 0) {v w : V} (hvw : v ≠ w)
    (h1 : Pi.single w 1 ∈ L) (hv : ∀ Y, ∃ X ∈ L, X v = Y)
    (hw : ∀ X ∈ L, X w = 0 → traceless (X v) = 0) : IsLinked F (ρ w) (ρ v) := by
  let N := L ⊓ LinearMap.eqLocus (traceLinearMap (Fin r) k k ∘ₗ LinearMap.proj v)
    (traceLinearMap (Fin r) k k ∘ₗ LinearMap.proj w)
  have hN (X) : X ∈ N ↔ X ∈ L ∧ (X v).trace = (X w).trace := Iff.rfl
  let p (u : V) : N →ₗ[k] Mat r k := LinearMap.proj u ∘ₗ N.subtype
  have hs : Function.Surjective (p v) := fun Y => by
    obtain ⟨X, hX, rfl⟩ := hv Y
    exact ⟨⟨X + (((X v).trace - (X w).trace) / r) • Pi.single w 1,
      (hN _).2 ⟨add_mem hX (L.smul_mem _ h1), by simp [hvw, hr]⟩⟩, by simp [p, hvw]⟩
  obtain ⟨q, hq⟩ := (p v).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  replace hq (Y) : p v (q Y) = Y := LinearMap.congr_fun hq Y
  have hker (X Y : N) (h : p w X = p w Y) : p v X = p v Y := by
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    generalize X - Y = Z at h
    change Z.val w = 0 at h
    change Z.val v = 0
    simpa [traceless, ((hN _).1 Z.2).2, h] using hw Z Z.2.1 h
  let f := LinearEquiv.ofInjectiveEndo (p w ∘ₗ q) fun X Y h => by simpa only [hq] using hker _ _ h
  have hf (X : N) : f.symm (p w X) = p v X := (hq _).symm.trans (hker _ _ (f.apply_symm_apply _))
  refine ⟨f.symm, hL.mono fun σ hσ Y => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X, p w X = Y := ⟨_, f.apply_symm_apply Y⟩
  rw [hf]
  exact hf ⟨_, (hN _).2 ⟨hσ.2 X X.2.1, by
    simpa only [trace_conj (hσ.1 _)] using ((hN _).1 X.2).2⟩⟩

theorem IsInvariant.eq_top [Fintype V] (hL : IsInvariant F ρ L) (hr : (r : k) ≠ 0)
    (hfull : ∀ v, IsFull F (ρ v)) (hlink : Pairwise fun v w => ¬IsLinked F (ρ v) (ρ w))
    (h1 : ∀ v, Pi.single v 1 ∈ L) (hne : ∀ v, ∃ X ∈ L, traceless (X v) ≠ 0) : L = ⊤ := by
  let N (T : Finset V) := L ⊓ Submodule.pi T fun _ => ⊥
  have hN (T X) : X ∈ N T ↔ X ∈ L ∧ ∀ w ∈ T, X w = 0 := Iff.rfl
  have hinv (T) : IsInvariant F ρ (N T) := hL.mono fun σ hσ => ⟨hσ.1, fun X hX =>
    (hN _ _).2 ⟨hσ.2 X hX.1, fun w hw => by simp [((hN _ _).1 hX).2 w hw]⟩⟩
  have hone {T v} (h : v ∉ T) : Pi.single v 1 ∈ N T :=
    (hN _ _).2 ⟨h1 v, fun w hw => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hw h) _⟩
  have key (v T) (h : v ∉ T) : ∀ Y, ∃ X ∈ N T, X v = Y := by
    induction T using Finset.induction_on with
    | empty => exact (hinv _).exists_apply_eq hr (hfull v) (hone h) (by simpa [hN] using hne v)
    | insert w T hw ih =>
      refine (hinv _).exists_apply_eq hr (hfull v) (hone h) ?_
      rw [Finset.mem_insert, not_or] at h
      by_contra! h0
      exact hlink (Ne.symm h.1) ((hinv T).isLinked hr h.1 (hone hw) (ih h.2) fun X hX e =>
        h0 X (by simpa [hN, e] using hX))
  refine Submodule.eq_top_iff'.2 fun Y => Finset.univ_sum_single Y ▸ sum_mem fun v _ => ?_
  obtain ⟨X, hX, e⟩ := key v {v}ᶜ (by simp) (Y v)
  rw [hN] at hX
  convert hX.1
  funext w
  by_cases h : w = v
  · simp [h, e]
  · simp [h, hX.2 w (by simpa)]

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
