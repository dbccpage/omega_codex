import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.OrderedChains

set_option autoImplicit false

open ArtinAllFieldsProofs.Dim
open scoped Classical

namespace ArtinAllFieldsLemmas.PrismHomotopyAbove

variable {V : Type}

noncomputable def xs (x : V) : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun l => x :: l)

noncomputable def ph (φ : V → V) : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (List.map φ)

noncomputable def d0 : List V → (List V →₀ ℤ)
  | [] => 0
  | x :: l => Finsupp.single l 1 - xs x (d0 l)

noncomputable def dd : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) := Finsupp.linearCombination ℤ d0

noncomputable def h0 (φ : V → V) : List V → (List V →₀ ℤ)
  | [] => 0
  | x :: l => Finsupp.single (x :: (x :: l).map φ) 1 - xs x (h0 φ l)

noncomputable def hh (φ : V → V) : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.linearCombination ℤ (h0 φ)

theorem consChain_single (x : V) (l : List V) (a : ℤ) :
    xs x (Finsupp.single l a) = Finsupp.single (x :: l) a := by
  simp [xs]

theorem listChainMap_single (φ : V → V) (l : List V) (a : ℤ) :
    ph φ (Finsupp.single l a) = Finsupp.single (l.map φ) a := by
  simp [ph]

theorem listBoundary_single_one (l : List V) : dd (Finsupp.single l 1) = d0 l := by
  simp [dd]

theorem prismAbove_single (φ : V → V) (l : List V) : hh φ (Finsupp.single l 1) = h0 φ l := by
  simp [hh]

theorem boundary_consChain (x : V) (y : List V →₀ ℤ) : dd (xs x y) = y - xs x (dd y) := by
  have h : dd.comp (xs x) = LinearMap.id - (xs x).comp dd := by
    ext l : 2
    simp [consChain_single, listBoundary_single_one, d0]
  exact congrArg (fun T => T y) h

theorem mapChain_consChain (φ : V → V) (x : V) (y : List V →₀ ℤ) : ph φ (xs x y) = xs (φ x) (ph φ y) := by
  have h : (ph φ).comp (xs x) = (xs (φ x)).comp (ph φ) := by
    ext l : 2
    simp [consChain_single, listChainMap_single]
  exact congrArg (fun T => T y) h

theorem prismAbove_consChain (φ : V → V) (x : V) (y : List V →₀ ℤ) :
    hh φ (xs x y) = xs x (xs (φ x) (ph φ y)) - xs x (hh φ y) := by
  have h : (hh φ).comp (xs x) = (xs x).comp ((xs (φ x)).comp (ph φ)) - (xs x).comp (hh φ) := by
    ext l : 2
    simp [consChain_single, listChainMap_single, prismAbove_single, h0]
  exact congrArg (fun T => T y) h

theorem d0_map (φ : V → V) : ∀ l : List V, d0 (l.map φ) = ph φ (d0 l)
  | [] => by simp [d0]
  | x :: l => by simp [d0, listChainMap_single, mapChain_consChain, d0_map φ l]

theorem key (φ : V → V) : ∀ l : List V,
    dd (h0 φ l) + hh φ (d0 l) = Finsupp.single (l.map φ) 1 - Finsupp.single l 1
  | [] => by simp [d0, h0]
  | x :: l => by
    have ih := congrArg (xs x) (key φ l)
    simp only [map_add, map_sub, consChain_single] at ih
    simp only [h0, d0, map_sub, boundary_consChain, prismAbove_consChain, listBoundary_single_one, prismAbove_single, List.map_cons, consChain_single,
      d0_map]
    linear_combination (norm := abel) ih

theorem d0_ofFn : ∀ (n : ℕ) (f : Fin (n + 1) → V),
    d0 (List.ofFn f) =
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (List.ofFn (f ∘ j.succAbove)) 1
  | 0, f => by simp [d0]
  | n + 1, f => by
    rw [List.ofFn_succ, d0, d0_ofFn n, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp [Function.comp_def]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, consChain_single, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
        List.ofFn_succ (f := f ∘ j.succ.succAbove)]
      simp [Function.comp_def]

section Order

variable [PartialOrder V] (A : Adm V)

noncomputable def pj (i : ℕ) : (List V →₀ ℤ) →ₗ[ℤ] (OrderedSimplex A i →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun l =>
    if h : ∃ c : OrderedSimplex A i, List.ofFn c.1 = l then Finsupp.single h.choose 1 else 0)

noncomputable def toL (i : ℕ) : (OrderedSimplex A i →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun c : OrderedSimplex A i => List.ofFn c.1)

theorem proj_single_simplex {i : ℕ} (c : OrderedSimplex A i) :
    pj A i (Finsupp.single (List.ofFn c.1) 1) = Finsupp.single c 1 := by
  have h : ∃ d : OrderedSimplex A i, List.ofFn d.1 = List.ofFn c.1 := ⟨c, rfl⟩
  rw [pj, Finsupp.linearCombination_single, one_smul, dif_pos h,
    Subtype.ext (List.ofFn_injective h.choose_spec)]

theorem chainProj_eq_zero_of_not_simplex {i : ℕ} (f : Fin (i + 1) → V)
    (h : ¬ (StrictMono f ∧ A.rel (f 0) (f (Fin.last i)))) :
    pj A i (Finsupp.single (List.ofFn f) 1) = 0 := by
  rw [pj, Finsupp.linearCombination_single, one_smul, dif_neg]
  rintro ⟨c, hc⟩
  exact h (List.ofFn_injective hc ▸ c.2)

theorem toListChain_single {i : ℕ} (c : OrderedSimplex A i) (a : ℤ) :
    toL A i (Finsupp.single c a) = Finsupp.single (List.ofFn c.1) a := by
  simp [toL]

theorem boundary_toListChain (i : ℕ) (z : OrderedSimplex A (i + 1) →₀ ℤ) :
    dd (toL A (i + 1) z) = toL A i (bd A i z) := by
  have h : dd.comp (toL A (i + 1)) = (toL A i).comp (bd A i) := by
    ext c : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, toListChain_single, listBoundary_single_one]
    rw [d0_ofFn, bd, Finsupp.linearCombination_single, one_smul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, toListChain_single]
    rfl
  exact congrArg (fun T => T z) h

theorem boundary_chainProj (i : ℕ) (f : Fin (i + 2) → V) (hm : Monotone f)
    (hr : A.rel (f 0) (f (Fin.last (i + 1)))) :
    bd A i (pj A (i + 1) (Finsupp.single (List.ofFn f) 1)) = pj A i (d0 (List.ofFn f)) := by
  rw [d0_ofFn, map_sum]
  simp only [map_smul]
  by_cases hs : StrictMono f
  · obtain ⟨c, rfl⟩ : ∃ c : OrderedSimplex A (i + 1), c.1 = f := ⟨⟨f, hs, hr⟩, rfl⟩
    rw [proj_single_simplex A c, bd, Finsupp.linearCombination_single, one_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← proj_single_simplex A (face A j c)]
    rfl
  · rw [chainProj_eq_zero_of_not_simplex A f (fun h => hs h.1), map_zero]
    obtain ⟨p, hp⟩ : ∃ p : Fin (i + 1), f p.castSucc = f p.succ := by
      by_contra! hne
      exact hs (Fin.strictMono_iff_lt_succ.2 fun p =>
        lt_of_le_of_ne (hm (Fin.castSucc_le_succ p)) (hne p))
    have hsame : f ∘ p.castSucc.succAbove = f ∘ p.succ.succAbove := by
      funext q
      by_cases hq : q = p
      · subst hq
        simp [hp]
      · have hv : (q : ℕ) ≠ p := fun h => hq (Fin.ext h)
        have he : p.castSucc.succAbove q = p.succ.succAbove q := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | omega
        simp [he]
    rw [Fintype.sum_eq_add p.castSucc p.succ (ne_of_lt p.castSucc_lt_succ)]
    · rw [hsame, Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
    · rintro j ⟨h1, h2⟩
      rw [chainProj_eq_zero_of_not_simplex A _ ?_, smul_zero]
      rintro ⟨hj, -⟩
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h1.symm
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h2.symm
      have hab : a < b := by
        rw [← Fin.succAbove_lt_succAbove_iff (p := j), ha, hb]
        exact p.castSucc_lt_succ
      have := hj hab
      simp only [Function.comp_apply, ha, hb, hp] at this
      exact lt_irrefl _ this

theorem h0_good {M : Type} [AddCommGroup M] (φ : V → V) (hφ : Monotone φ) (hi : V) :
    ∀ (l : List V) (lo : V) (T : (List V →₀ ℤ) →ₗ[ℤ] M),
      l.Pairwise (· ≤ ·) → (∀ y ∈ l, lo ≤ y ∧ y ≤ φ y ∧ φ y ≤ hi) →
      (∀ m : List V, m.length = l.length + 1 → m.Pairwise (· ≤ ·) →
        (∀ y ∈ m, lo ≤ y ∧ y ≤ hi) → T (Finsupp.single m 1) = 0) →
      T (h0 φ l) = 0
  | [], _, T, _, _, _ => by simp [h0]
  | x :: l, lo, T, hp, hb, hT => by
    obtain ⟨hx, hp'⟩ := List.pairwise_cons.1 hp
    obtain ⟨hlx, hxx, hxh⟩ := hb x (List.mem_cons_self ..)
    have hxy : ∀ y ∈ x :: l, x ≤ y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · exact hx y hy
    rw [h0, map_sub, sub_eq_zero]
    refine (hT _ (by simp) ?_ ?_).trans ?_
    · refine List.pairwise_cons.2 ⟨?_, List.Pairwise.map φ (fun _ _ h => hφ h) hp⟩
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      exact (hxy u hu).trans (hb u hu).2.1
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hlx, hxx.trans hxh⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
        exact ⟨(hb u hu).1.trans (hb u hu).2.1, (hb u hu).2.2⟩
    · refine (h0_good φ hφ hi l x (T.comp (xs x)) hp'
        (fun y hy => ⟨hx y hy, (hb y (List.mem_cons_of_mem _ hy)).2⟩) ?_).symm
      intro m hml hmp hmb
      rw [LinearMap.comp_apply, consChain_single]
      refine hT _ (by simp [hml]) (List.pairwise_cons.2 ⟨fun y hy => (hmb y hy).1, hmp⟩) ?_
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hlx, hxx.trans hxh⟩
      · exact ⟨hlx.trans (hmb y hy).1, (hmb y hy).2⟩

variable {A} (U : Set V) (φ : V → V) (hφ : Monotone φ) (hU : ∀ x ∈ U, x ≤ φ x)
  (hrel : ∀ (i : ℕ) (c : OrderedSimplex A i), (∀ j, c.1 j ∈ U) → A.rel (c.1 0) (φ (c.1 (Fin.last i))))

include hφ hU hrel in
theorem bd_h0 {i : ℕ} (c : OrderedSimplex A i) (hc : ∀ j, c.1 j ∈ U) :
    bd A i (pj A (i + 1) (h0 φ (List.ofFn c.1))) = pj A i (dd (h0 φ (List.ofFn c.1))) := by
  rw [← sub_eq_zero]
  refine h0_good φ hφ (φ (c.1 (Fin.last i))) (List.ofFn c.1) (c.1 0)
    ((bd A i).comp (pj A (i + 1)) - (pj A i).comp dd) ?_ ?_ ?_
  · exact List.pairwise_ofFn.2 fun a b h => c.2.1.monotone h.le
  · intro y hy
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
    exact ⟨c.2.1.monotone (Fin.zero_le _), hU _ (hc a), hφ (c.2.1.monotone (Fin.le_last _))⟩
  · intro m hml hmp hmb
    obtain ⟨f, rfl⟩ : ∃ f : Fin (i + 2) → V, List.ofFn f = m := by
      have hl : m.length = i + 2 := by simpa using hml
      rw [← hl]
      exact ⟨m.get, List.ofFn_get m⟩
    have hm : Monotone f := by
      intro a b hab
      rcases hab.lt_or_eq with h | h
      · exact List.pairwise_ofFn.1 hmp h
      · rw [h]
    have hmem : ∀ a, c.1 0 ≤ f a ∧ f a ≤ φ (c.1 (Fin.last i)) := fun a =>
      hmb _ (List.mem_ofFn.2 ⟨a, rfl⟩)
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, listBoundary_single_one, sub_eq_zero]
    exact boundary_chainProj A i f hm
      (A.mono _ _ _ _ (hmem 0).1 (hm (Fin.zero_le _)) (hmem _).2 (hrel i c hc))

include hφ hU hrel in
theorem htpy {i : ℕ} (z : OrderedSimplex A i →₀ ℤ) (hz : SuppIn A U z) :
    bd A i (pj A (i + 1) (hh φ (toL A i z))) + pj A i (hh φ (dd (toL A i z))) =
      push A φ i z - z := by
  let T : (OrderedSimplex A i →₀ ℤ) →ₗ[ℤ] (OrderedSimplex A i →₀ ℤ) :=
    (bd A i).comp ((pj A (i + 1)).comp ((hh φ).comp (toL A i))) +
      (pj A i).comp ((hh φ).comp (dd.comp (toL A i))) - push A φ i + LinearMap.id
  have hT : ∀ c : OrderedSimplex A i, (∀ j, c.1 j ∈ U) → ∀ a : ℤ, T (Finsupp.single c a) = 0 := by
    intro c hc a
    have h1 : T (Finsupp.single c 1) = 0 := by
      have hk := congrArg (pj A i) (key φ (List.ofFn c.1))
      rw [map_add, map_sub, proj_single_simplex, List.map_ofFn] at hk
      have hpush : push A φ i (Finsupp.single c 1) =
          pj A i (Finsupp.single (List.ofFn (φ ∘ c.1)) 1) := by
        rw [push, Finsupp.linearCombination_single, one_smul]
        split_ifs with h
        · exact (proj_single_simplex A (⟨φ ∘ c.1, h⟩ : OrderedSimplex A i)).symm
        · exact (chainProj_eq_zero_of_not_simplex A (φ ∘ c.1) h).symm
      simp only [T, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply, toListChain_single, listBoundary_single_one, prismAbove_single, hpush,
        bd_h0 U φ hφ hU hrel c hc, hk]
      abel
    rw [← Finsupp.smul_single_one, map_smul, h1, smul_zero]
  have h0 : T z = 0 := by
    conv_lhs => rw [← Finsupp.sum_single z]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun c hc => hT c (hz c hc) _
  simp only [T, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at h0
  rw [← sub_eq_zero, ← h0]
  abel

end Order

end ArtinAllFieldsLemmas.PrismHomotopyAbove

open ArtinAllFieldsLemmas.PrismHomotopyAbove in
theorem ArtinAllFieldsProofs.Dim.csHomUp_holds : ArtinAllFieldsProofs.Dim.CsHomUp := by
  intro V _ A U φ hφ hU hrel
  refine ⟨fun z hz => ⟨-(pj A 1 (hh φ (toL A 0 z))), ?_⟩,
    fun i z hz hcyc => ⟨-(pj A (i + 2) (hh φ (toL A (i + 1) z))), ?_⟩⟩
  · have h := htpy U φ hφ hU hrel z hz
    have h0 : hh φ (dd (toL A 0 z)) = 0 := by
      have hc : (hh φ).comp (dd.comp (toL A 0)) = 0 := by
        ext c : 2
        simp [toListChain_single, listBoundary_single_one, prismAbove_single, d0, h0]
      exact congrArg (fun T => T z) hc
    rw [h0, map_zero, add_zero] at h
    rw [map_neg, h, neg_sub]
  · have h := htpy U φ hφ hU hrel z hz
    rw [boundary_toListChain, hcyc, map_zero, map_zero, map_zero, add_zero] at h
    rw [map_neg, h, neg_sub]
