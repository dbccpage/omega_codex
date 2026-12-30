import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.OrderedChains

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.PrismHomotopyBelow

open ArtinAllFieldsProofs.Dim

variable {V : Type}

noncomputable def cn (v : V) : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (List.cons v)

theorem cone_single (v : V) (l : List V) :
    cn v (Finsupp.single l (1 : ℤ)) = Finsupp.single (v :: l) (1 : ℤ) := by
  simp [cn, Finsupp.mapDomain_single]

noncomputable def dl : List V → (List V →₀ ℤ)
  | [] => 0
  | a :: l => Finsupp.single l (1 : ℤ) - cn a (dl l)

noncomputable def dd : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) := Finsupp.linearCombination ℤ dl

theorem listBoundary_single (l : List V) : dd (Finsupp.single l (1 : ℤ)) = dl l := by
  simp [dd]

theorem boundary_cone (v : V) (x : List V →₀ ℤ) : dd (cn v x) = x - cn v (dd x) := by
  have h : dd.comp (cn v) = LinearMap.id - (cn v).comp dd := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    simp [cone_single, listBoundary_single, dl]
  exact LinearMap.congr_fun h x

noncomputable def pl (φ : V → V) : List V → (List V →₀ ℤ)
  | [] => 0
  | a :: l => Finsupp.single (φ a :: a :: l) (1 : ℤ) - cn (φ a) (pl φ l)

noncomputable def pp (φ : V → V) : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.linearCombination ℤ (pl φ)

theorem prismBelow_single (φ : V → V) (l : List V) : pp φ (Finsupp.single l (1 : ℤ)) = pl φ l := by
  simp [pp]

theorem prismBelow_cone (φ : V → V) (a : V) (x : List V →₀ ℤ) :
    pp φ (cn a x) = cn (φ a) (cn a x) - cn (φ a) (pp φ x) := by
  have h : (pp φ).comp (cn a) = (cn (φ a)).comp (cn a) - (cn (φ a)).comp (pp φ) := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    simp [cone_single, prismBelow_single, pl]
  exact LinearMap.congr_fun h x

theorem homotopy_list (φ : V → V) : ∀ l : List V,
    dd (pl φ l) + pp φ (dl l) = Finsupp.single l (1 : ℤ) - Finsupp.single (l.map φ) (1 : ℤ)
  | [] => by simp [pl, dl]
  | a :: l => by
    have ih := congrArg (cn (φ a)) (homotopy_list φ l)
    rw [map_add, map_sub, cone_single, cone_single] at ih
    simp only [pl, dl, map_sub, listBoundary_single, boundary_cone, prismBelow_single, prismBelow_cone, cone_single, List.map_cons]
    linear_combination (norm := abel) ih

variable [PartialOrder V]

omit [PartialOrder V] in
theorem cone_alternating_sum_single (a : V) {n : ℕ} (f : Fin n → List V) :
    cn a (∑ j : Fin n, ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (f j) (1 : ℤ)) =
      ∑ j : Fin n, ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (a :: f j) (1 : ℤ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, cone_single]

omit [PartialOrder V] in
theorem listBoundary_ofFn : ∀ {n : ℕ} (c : Fin (n + 1) → V), dl (List.ofFn c) =
    ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (List.ofFn (c ∘ j.succAbove)) (1 : ℤ)
  | 0, c => by simp [dl, List.ofFn_succ]
  | n + 1, c => by
    rw [List.ofFn_succ, dl, listBoundary_ofFn (fun i => c i.succ), cone_alternating_sum_single,
      Fin.sum_univ_succ (n := n + 1), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [Function.comp_def, Fin.succAbove_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have e : List.ofFn (c ∘ j.succ.succAbove) =
          c 0 :: List.ofFn ((fun i => c i.succ) ∘ j.succAbove) := by
        rw [List.ofFn_succ]
        simp [Function.comp_def, Fin.succ_succAbove_succ]
      rw [e, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

variable (A : Adm V)

noncomputable def emb (i : ℕ) : (OrderedSimplex A i →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun c => Finsupp.single (List.ofFn c.1) (1 : ℤ))

open scoped Classical in
noncomputable def nrm (i : ℕ) : (List V →₀ ℤ) →ₗ[ℤ] (OrderedSimplex A i →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun l =>
    if h : ∃ c : OrderedSimplex A i, List.ofFn c.1 = l then Finsupp.single h.choose (1 : ℤ) else 0)

theorem normalize_single_simplex {i : ℕ} (c : OrderedSimplex A i) :
    nrm A i (Finsupp.single (List.ofFn c.1) (1 : ℤ)) = Finsupp.single c (1 : ℤ) := by
  have h : ∃ c' : OrderedSimplex A i, List.ofFn c'.1 = List.ofFn c.1 := ⟨c, rfl⟩
  simp only [nrm, Finsupp.linearCombination_single, one_smul, dif_pos h]
  rw [Subtype.ext (List.ofFn_injective h.choose_spec)]

theorem nrm_zero {i : ℕ} (q : Fin (i + 1) → V)
    (hq : ¬ (StrictMono q ∧ A.rel (q 0) (q (Fin.last i)))) :
    nrm A i (Finsupp.single (List.ofFn q) (1 : ℤ)) = 0 := by
  have h : ¬ ∃ c : OrderedSimplex A i, List.ofFn c.1 = List.ofFn q := by
    rintro ⟨c, hc⟩
    exact hq (List.ofFn_injective hc ▸ c.2)
  simp only [nrm, Finsupp.linearCombination_single, one_smul, dif_neg h]

theorem nrm_emb {i : ℕ} (z : OrderedSimplex A i →₀ ℤ) : nrm A i (emb A i z) = z := by
  have h : (nrm A i).comp (emb A i) = LinearMap.id := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp [emb, normalize_single_simplex, -List.ofFn_succ]
  exact LinearMap.congr_fun h z

theorem nrm_map_emb (φ : V → V) {i : ℕ} (z : OrderedSimplex A i →₀ ℤ) :
    nrm A i (Finsupp.lmapDomain ℤ ℤ (List.map φ) (emb A i z)) = push A φ i z := by
  have h : (nrm A i).comp ((Finsupp.lmapDomain ℤ ℤ (List.map φ)).comp (emb A i)) =
      push A φ i := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, emb, push, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, List.map_ofFn]
    split_ifs with hc
    · exact normalize_single_simplex A (⟨φ ∘ c.1, hc⟩ : OrderedSimplex A i)
    · exact nrm_zero A _ hc
  exact LinearMap.congr_fun h z

theorem boundary_emb {i : ℕ} (z : OrderedSimplex A (i + 1) →₀ ℤ) :
    dd (emb A (i + 1) z) = emb A i (bd A i z) := by
  have h : dd.comp (emb A (i + 1)) = (emb A i).comp (bd A i) := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, emb, bd,
      Finsupp.linearCombination_single, one_smul, listBoundary_single, listBoundary_ofFn, map_sum, map_zsmul]
    rfl
  exact LinearMap.congr_fun h z

theorem bd_nrm {i : ℕ} (q : Fin (i + 2) → V) (hm : Monotone q)
    (hr : A.rel (q 0) (q (Fin.last (i + 1)))) :
    bd A i (nrm A (i + 1) (Finsupp.single (List.ofFn q) (1 : ℤ))) =
      nrm A i (dd (Finsupp.single (List.ofFn q) (1 : ℤ))) := by
  rw [listBoundary_single, listBoundary_ofFn, map_sum]
  simp only [map_zsmul]
  by_cases hs : StrictMono q
  · obtain ⟨c, rfl⟩ : ∃ c : OrderedSimplex A (i + 1), c.1 = q := ⟨⟨q, hs, hr⟩, rfl⟩
    rw [normalize_single_simplex A c, bd, Finsupp.linearCombination_single, one_smul]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (normalize_single_simplex A (face A j c)).symm
  · rw [nrm_zero A q (fun h => hs h.1), map_zero]
    obtain ⟨k, hk⟩ : ∃ k : Fin (i + 1), q k.castSucc = q k.succ := by
      by_contra hne
      push Not at hne
      exact hs (Fin.strictMono_iff_lt_succ.2
        fun k => lt_of_le_of_ne (hm (Fin.castSucc_le_succ k)) (hne k))
    have he : q ∘ k.castSucc.succAbove = q ∘ k.succ.succAbove := by
      funext x
      rcases lt_trichotomy x k with hx | hx | hx
      · simp [Fin.succAbove_castSucc_of_lt _ _ hx, Fin.succAbove_succ_of_le _ _ hx.le]
      · subst hx
        simp [hk]
      · simp [Fin.succAbove_castSucc_of_le _ _ hx.le, Fin.succAbove_succ_of_lt _ _ hx]
    have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
    rw [Fintype.sum_eq_add k.castSucc k.succ hne, he]
    · simp [pow_succ]
    · rintro j ⟨hj1, hj2⟩
      rw [nrm_zero A (q ∘ j.succAbove) ?_, smul_zero]
      intro h
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj1.symm
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj2.symm
      have hab : a = b := h.1.injective (by simp [Function.comp_apply, ha, hb, hk])
      exact hne (by rw [← ha, ← hb, hab])

def Good (φ : V → V) (l m : List V) : Prop :=
  m.length = l.length + 1 ∧ m.Pairwise (· ≤ ·) ∧ ∀ y ∈ m, ∃ x ∈ l, φ x ≤ y ∧ y ≤ x

theorem prism_ext {M : Type} [AddCommGroup M] (U : Set V) (φ : V → V) (hφ : Monotone φ)
    (hU : ∀ x ∈ U, φ x ≤ x) : ∀ (l : List V), l.Pairwise (· ≤ ·) → (∀ x ∈ l, x ∈ U) →
    ∀ F G : (List V →₀ ℤ) →ₗ[ℤ] M,
      (∀ m, Good φ l m → F (Finsupp.single m (1 : ℤ)) = G (Finsupp.single m (1 : ℤ))) →
      F (pl φ l) = G (pl φ l)
  | [], _, _, F, G, _ => by simp [pl]
  | a :: l, hp, hl, F, G, h => by
    rw [List.pairwise_cons] at hp
    rw [pl, map_sub, map_sub]
    have ha : φ a ≤ a := hU a (hl a List.mem_cons_self)
    congr 1
    · refine h _ ⟨rfl, ?_, ?_⟩
      · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 hp⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha
        · exact ha.trans (hp.1 y hy)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, le_rfl, ha⟩
        · exact ⟨y, hy, hU y (hl y hy), le_rfl⟩
    · refine prism_ext U φ hφ hU l hp.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (F.comp (cn (φ a))) (G.comp (cn (φ a))) ?_
      rintro m ⟨h1, h2, h3⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_single]
      refine h _ ⟨by simp [h1], List.pairwise_cons.2 ⟨?_, h2⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, hxy, -⟩ := h3 y hy
        exact (hφ (hp.1 x hx)).trans hxy
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, le_rfl, ha⟩
        · obtain ⟨x, hx, hxy⟩ := h3 y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem bd_nrm_prism {i : ℕ} (U : Set V) (φ : V → V) (hφ : Monotone φ)
    (hU : ∀ x ∈ U, φ x ≤ x) (c : OrderedSimplex A i) (hc : ∀ j, c.1 j ∈ U)
    (hr : A.rel (φ (c.1 0)) (c.1 (Fin.last i))) :
    bd A i (nrm A (i + 1) (pl φ (List.ofFn c.1))) = nrm A i (dd (pl φ (List.ofFn c.1))) := by
  refine prism_ext U φ hφ hU (List.ofFn c.1) ?_ ?_ ((bd A i).comp (nrm A (i + 1)))
    ((nrm A i).comp dd) ?_
  · exact List.pairwise_ofFn.2 fun a b hab => c.2.1.monotone hab.le
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact hc j
  · rintro m ⟨h1, h2, h3⟩
    rw [List.length_ofFn] at h1
    obtain ⟨q, rfl⟩ : ∃ q : Fin (i + 2) → V, List.ofFn q = m :=
      ⟨fun j => m.get (Fin.cast h1.symm j), by
        rw [List.ofFn_congr h1.symm]
        simp⟩
    have hm : Monotone q := fun a b hab => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_ofFn.1 h2 hlt
    have hlo : φ (c.1 0) ≤ q 0 := by
      obtain ⟨x, hx, hxy, -⟩ := h3 _ (List.mem_ofFn.2 ⟨0, rfl⟩)
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact (hφ (c.2.1.monotone (Fin.zero_le j))).trans hxy
    have hhi : q (Fin.last (i + 1)) ≤ c.1 (Fin.last i) := by
      obtain ⟨x, hx, -, hyx⟩ := h3 _ (List.mem_ofFn.2 ⟨Fin.last (i + 1), rfl⟩)
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact hyx.trans (c.2.1.monotone (Fin.le_last j))
    simp only [LinearMap.comp_apply]
    exact bd_nrm A q hm (A.mono _ _ _ _ hlo (hm (Fin.zero_le _)) hhi hr)

theorem bd_prism {i : ℕ} (U : Set V) (φ : V → V) (hφ : Monotone φ)
    (hU : ∀ x ∈ U, φ x ≤ x)
    (hr : ∀ c : OrderedSimplex A i, (∀ j, c.1 j ∈ U) → A.rel (φ (c.1 0)) (c.1 (Fin.last i)))
    (z : OrderedSimplex A i →₀ ℤ) (hz : SuppIn A U z) :
    bd A i (nrm A (i + 1) (pp φ (emb A i z))) = nrm A i (dd (pp φ (emb A i z))) := by
  simp only [emb, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, prismBelow_single]
  exact Finset.sum_congr rfl fun c hc =>
    congrArg _ (bd_nrm_prism A U φ hφ hU c (hz c hc) (hr c (hz c hc)))

omit [PartialOrder V] in
theorem homotopy (φ : V → V) (x : List V →₀ ℤ) :
    dd (pp φ x) = x - Finsupp.lmapDomain ℤ ℤ (List.map φ) x - pp φ (dd x) := by
  have h : dd.comp (pp φ) + (pp φ).comp dd =
      LinearMap.id - Finsupp.lmapDomain ℤ ℤ (List.map φ) := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    simp [prismBelow_single, listBoundary_single, homotopy_list, Finsupp.mapDomain_single]
  exact eq_sub_of_add_eq (LinearMap.congr_fun h x)

theorem prismBelow_boundary_emb_zero (φ : V → V) (z : OrderedSimplex A 0 →₀ ℤ) : pp φ (dd (emb A 0 z)) = 0 := by
  have h : (pp φ).comp (dd.comp (emb A 0)) = 0 := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp [emb, listBoundary_single, dl, pl, prismBelow_single, List.ofFn_succ]
  exact LinearMap.congr_fun h z

theorem move {i : ℕ} (U : Set V) (φ : V → V) (hφ : Monotone φ) (hU : ∀ x ∈ U, φ x ≤ x)
    (hr : ∀ c : OrderedSimplex A i, (∀ j, c.1 j ∈ U) → A.rel (φ (c.1 0)) (c.1 (Fin.last i)))
    (z : OrderedSimplex A i →₀ ℤ) (hz : SuppIn A U z) (h0 : pp φ (dd (emb A i z)) = 0) :
    ∃ w, bd A i w = z - push A φ i z :=
  ⟨nrm A (i + 1) (pp φ (emb A i z)), by
    rw [bd_prism A U φ hφ hU hr z hz, homotopy, h0, sub_zero, map_sub, nrm_emb, nrm_map_emb]⟩

end ArtinAllFieldsLemmas.PrismHomotopyBelow

theorem ArtinAllFieldsProofs.Dim.csHomDown_holds : ArtinAllFieldsProofs.Dim.CsHomDown := by
  unfold ArtinAllFieldsProofs.Dim.CsHomDown
  intro V _ A U φ hφ hU hr
  refine ⟨fun z hz => ?_, fun i z hz hb => ?_⟩
  · exact ArtinAllFieldsLemmas.PrismHomotopyBelow.move A U φ hφ hU (hr 0) z hz
      (ArtinAllFieldsLemmas.PrismHomotopyBelow.prismBelow_boundary_emb_zero A φ z)
  · refine ArtinAllFieldsLemmas.PrismHomotopyBelow.move A U φ hφ hU (hr (i + 1)) z hz ?_
    rw [ArtinAllFieldsLemmas.PrismHomotopyBelow.boundary_emb, hb, map_zero, map_zero]
