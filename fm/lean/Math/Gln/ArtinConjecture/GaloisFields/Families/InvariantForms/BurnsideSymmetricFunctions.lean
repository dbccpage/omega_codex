import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.f7_71

theorem burnside {L Q : Type} [Field L] [IsAlgClosed L] [AddCommGroup Q] [Module L Q] [FiniteDimensional L Q] [Nontrivial Q]
    (S : Set (Module.End L Q)) (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hi : ∀ W : Submodule L Q, (∀ a ∈ S, ∀ x ∈ W, a x ∈ W) → W = ⊥ ∨ W = ⊤) : Submodule.span L S = ⊤ := by
  let A : Subalgebra L (Module.End L Q) := (Submodule.span L S).toSubalgebra (Submodule.subset_span h1)
    (fun a b ha hb => by
      refine (?_ : Submodule.span L S * Submodule.span L S ≤ Submodule.span L S) (Submodule.mul_mem_mul ha hb)
      rw [Submodule.span_mul_span]
      exact Submodule.span_mono (Set.mul_subset_iff.2 hm))
  have hS : ∀ a ∈ S, a ∈ A := fun a ha => Submodule.subset_span ha
  have : IsSimpleModule A Q := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    let W' : Submodule L Q :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        smul_mem' := fun l x hx => by
          have := W.smul_mem (⟨algebraMap L _ l, A.algebraMap_mem l⟩ : A) hx
          exact this }
    rcases hi W' (fun a ha x hx => W.smul_mem (⟨a, hS a ha⟩ : A) hx) with h | h
    · left
      ext x
      simpa [W'] using SetLike.ext_iff.1 h x
    · right
      ext x
      simpa [W'] using SetLike.ext_iff.1 h x
  have hE : ∀ e : Module.End A Q, ∃ l : L, ∀ x, e x = l • x := by
    intro e
    have hs : ∀ (l : L) x, e (l • x) = l • e x := fun l x =>
      e.map_smul (⟨algebraMap L _ l, A.algebraMap_mem l⟩ : A) x
    let e' : Module.End L Q := { toFun := e, map_add' := map_add e, map_smul' := hs }
    obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue e'
    obtain ⟨x, hx, hx0⟩ := hl.exists_hasEigenvector
    have hx1 : e x = l • x := Module.End.mem_eigenspace_iff.1 hx
    rcases hi (Module.End.eigenspace e' l) (fun a ha y hy => by
      have hy1 : e y = l • y := Module.End.mem_eigenspace_iff.1 hy
      refine Module.End.mem_eigenspace_iff.2 ?_
      have := e.map_smul (⟨a, hS a ha⟩ : A) y
      change e (a y) = a (e y) at this
      change e (a y) = l • a y
      rw [this, hy1, map_smul]) with h | h
    · exact absurd ((Submodule.mem_bot L).1 (h ▸ Module.End.mem_eigenspace_iff.2 hx1)) hx0
    · exact ⟨l, fun y => Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top : y ∈ Module.End.eigenspace e' l)⟩
  rw [eq_top_iff]
  intro f _
  let F : Module.End (Module.End A Q) Q :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun e x => by
        obtain ⟨l, hl⟩ := hE e
        change f (e x) = e (f x)
        rw [hl, hl, map_smul] }
  let bs := Module.finBasis L Q
  obtain ⟨r, hr⟩ := jacobson_density (R := A) F (Finset.univ.image bs)
  have : f = (r : Module.End L Q) := bs.ext fun i => hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [this]
  exact r.2

theorem burnside_mat {L : Type} [Field L] [IsAlgClosed L] {k : ℕ} (G B : Submodule L (Fin k → L)) (hB : B ≤ G)
    {ι : Type} (m : ι → Matrix (Fin k) (Fin k) L) (hG : ∀ i, ∀ x ∈ G, m i *ᵥ x ∈ G) (hBm : ∀ i, ∀ x ∈ B, m i *ᵥ x ∈ B)
    (h1 : ∃ i, ∀ x ∈ G, m i *ᵥ x - x ∈ B) (hm : ∀ i j, ∃ l, ∀ x ∈ G, m l *ᵥ x - m i *ᵥ (m j *ᵥ x) ∈ B)
    (hi : ∀ W : Submodule L (Fin k → L), B ≤ W → W ≤ G → (∀ i, ∀ x ∈ W, m i *ᵥ x ∈ W) → W = B ∨ W = G)
    (f : (Fin k → L) →ₗ[L] (Fin k → L)) (fG : ∀ x ∈ G, f x ∈ G) (fB : ∀ x ∈ B, f x ∈ B) :
    ∃ M ∈ Submodule.span L (Set.range m), ∀ x ∈ G, M *ᵥ x - f x ∈ B := by
  by_cases hGB : G ≤ B
  · exact ⟨0, zero_mem _, fun x hx => by simpa using B.neg_mem (fB x (hGB hx))⟩
  let K : Submodule L G := B.comap G.subtype
  let Q := G ⧸ K
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.2 fun h => hGB fun x hx => by
    have : (⟨x, hx⟩ : G) ∈ K := h ▸ Submodule.mem_top
    exact this
  let op (g : (Fin k → L) →ₗ[L] (Fin k → L)) (gG : ∀ x ∈ G, g x ∈ G) (gB : ∀ x ∈ B, g x ∈ B) : Module.End L Q :=
    K.mapQ K (g.restrict gG) fun x hx => gB x.1 hx
  let t (i : ι) : Module.End L Q := op (Matrix.mulVecLin (m i)) (hG i) (hBm i)
  have ht : ∀ i (x : G), t i (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨m i *ᵥ x.1, hG i _ x.2⟩ := fun i x => rfl
  have hq : ∀ x y : G, (Submodule.Quotient.mk x : Q) = Submodule.Quotient.mk y ↔ x.1 - y.1 ∈ B :=
    fun x y => Submodule.Quotient.eq K
  have hs : Submodule.span L (Set.range t) = ⊤ := by
    refine burnside _ ?_ ?_ ?_
    · obtain ⟨i, hi'⟩ := h1
      refine ⟨i, LinearMap.ext fun q => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
      rw [ht]
      exact (hq _ _).2 (hi' x.1 x.2)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain ⟨l, hl⟩ := hm i j
      refine ⟨l, LinearMap.ext fun q => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
      rw [Module.End.mul_apply, ht, ht, ht]
      exact (hq _ _).2 (hl x.1 x.2)
    · intro W hW
      let W' : Submodule L (Fin k → L) := (W.comap K.mkQ).map G.subtype
      have hW' : ∀ x : G, x.1 ∈ W' ↔ (Submodule.Quotient.mk x : Q) ∈ W := fun x => by
        constructor
        · rintro ⟨y, hy, e⟩
          rwa [← Subtype.ext e]
        · exact fun h => ⟨x, h, rfl⟩
      have hGW : W' ≤ G := fun x ⟨y, _, e⟩ => e ▸ y.2
      rcases hi W' (fun x hx => (hW' ⟨x, hB hx⟩).2 (by
          rw [(Submodule.Quotient.mk_eq_zero K).2 (show (⟨x, hB hx⟩ : G) ∈ K from hx)]; exact W.zero_mem))
        hGW (fun i x hx => by
          have := (hW' ⟨x, hGW hx⟩).1 hx
          exact (hW' ⟨_, hG i x (hGW hx)⟩).2 (ht i ⟨x, hGW hx⟩ ▸ hW _ ⟨i, rfl⟩ _ this)) with h | h
      · left
        refine (Submodule.eq_bot_iff W).2 fun q hq' => ?_
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
        exact (Submodule.Quotient.mk_eq_zero K).2 (h ▸ (hW' x).2 hq' : x.1 ∈ B)
      · right
        refine Submodule.eq_top_iff'.2 fun q => ?_
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
        exact (hW' x).1 (h.symm ▸ x.2)
  have hf : op f fG fB ∈ Submodule.span L (Set.range t) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine ⟨c.sum fun i a => a • m i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
    fun x hx => ?_⟩
  have e := LinearMap.congr_fun hc (Submodule.Quotient.mk ⟨x, hx⟩)
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, ht] at e
  simp only [Finsupp.sum, Matrix.sum_mulVec, Matrix.smul_mulVec]
  have e' : (Submodule.Quotient.mk (∑ i ∈ c.support, c i • (⟨m i *ᵥ x, hG i _ hx⟩ : G)) : Q) =
      Submodule.Quotient.mk ⟨f x, fG x hx⟩ := by
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]
    exact e
  simpa using (hq _ _).1 e'

theorem esymm_cons' (x : ℂ) (s : Multiset ℂ) (j : ℕ) : (x ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + x * s.esymm j := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.sum_map_mul_left]

theorem esymm_big (s : Multiset ℂ) {j : ℕ} (h : s.card < j) : s.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem esymm_inv : ∀ (s : Multiset ℂ), (0 : ℂ) ∉ s → ∀ i j, i + j = s.card →
    (s.map (·⁻¹)).esymm j * s.prod = s.esymm i := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ i j h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by simp at h; omega
    simp [Multiset.esymm]
  | cons x s ih =>
    intro h0 i j h
    simp only [Multiset.mem_cons, not_or] at h0
    have hx : x ≠ 0 := Ne.symm h0.1
    rw [Multiset.card_cons] at h
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hc : (s.map (·⁻¹)).card = s.card := Multiset.card_map _ _
    rcases j with _ | j
    · obtain rfl : i = s.card + 1 := by omega
      rw [esymm_cons', esymm_big s (Nat.lt_succ_self _), zero_add, ← ih h0.2 s.card 0 (add_zero _)]
      simp [Multiset.esymm]
    · rw [esymm_cons']
      rcases i with _ | i
      · rw [esymm_big _ (by omega), zero_add]
        have := ih h0.2 0 j (by omega)
        rw [show (x ::ₘ s).esymm 0 = s.esymm 0 by simp [Multiset.esymm], ← this]
        field_simp
      · rw [esymm_cons', ← ih h0.2 i (j + 1) (by omega), ← ih h0.2 (i + 1) j (by omega)]
        field_simp
        ring

theorem esymm_ext {n : ℕ} {a b : Multiset ℂ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ i, 0 < i → i ≤ n → a.esymm i = b.esymm i) : a = b := by
  have e : ((a.map fun r => Polynomial.X - Polynomial.C r).prod : Polynomial ℂ) =
      (b.map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [Multiset.esymm]
    · rw [h i hp (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots e

theorem esymm_top {n : ℕ} {a : Multiset ℂ} (ha : a.card = n) : a.esymm n = a.prod := by
  simp [Multiset.esymm, ← ha]

end ArtinGaloisProofs.f7_71
