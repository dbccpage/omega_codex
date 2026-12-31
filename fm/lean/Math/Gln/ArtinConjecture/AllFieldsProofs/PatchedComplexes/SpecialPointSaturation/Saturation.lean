import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Supports
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SpecialPointSaturation
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld.Lev ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B}

theorem torusElementOfFamily_eq (I : S.Fam N) (a : S.H) : S.torusElementOfFamily I a = ∏ w : S.primes, ∏ t ∈ I w, S.emb t (S.incl w.1 (S.proj w a)) := by
  classical
  funext t
  refine S.ext_proj fun u => ?_
  change S.proj u (S.part {v | t ∈ I v} a) = _
  rw [proj_part, Finset.prod_apply, map_prod, Fintype.prod_eq_single u]
  · rw [Finset.prod_apply, map_prod]
    simp [Sd.emb_apply, apply_ite (S.proj u)]
  · intro w ne
    rw [Finset.prod_apply, map_prod]
    exact Finset.prod_eq_one fun s _ => by
      rw [Sd.emb_apply, apply_ite (S.proj u), map_one, S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne.symm), ite_self]

theorem torusElementOfFamily_const' (J : Finset (Fin N)) (a : S.H) : S.torusElementOfFamily (fun _ => J) a = ∏ t ∈ J, S.emb t a := by
  rw [torusElementOfFamily_const]; ext t; simp [Sd.emb_apply]

theorem head_emb {k : ℕ} (h : k ≤ N) (t : Fin k) (a : S.H) : head S k N (S.emb t a) = S.emb (t.castLE h) a := by
  funext s
  change (if h : s.1 < k then S.emb t a ⟨s, h⟩ else 1) = _
  simp only [Sd.emb_apply, Fin.ext_iff, Fin.val_castLE]
  by_cases hs : s.1 < k
  · rw [dif_pos hs]
  · rw [dif_neg hs, if_neg (fun e : s.1 = t.1 => hs (e ▸ t.2))]

theorem head_torusElementOfFamily {k : ℕ} (h : k ≤ N) (I : S.Fam k) (a : S.H) :
    head S k N (S.torusElementOfFamily I a) = S.torusElementOfFamily (fun w => (I w).image (Fin.castLE h)) a := by
  rw [torusElementOfFamily_eq, torusElementOfFamily_eq, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_prod, Finset.prod_image (Fin.castLE_injective h).injOn]
  exact Finset.prod_congr rfl fun t _ => head_emb h t _

theorem fam_map_le {Γ R : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommRing R] (x : Pt O Γ R) (s : Set Γ) (P : Ideal R) :
    (augIdeal O s).map x ≤ P ↔ ∀ a ∈ s, (x.map (Ideal.Quotient.mk P)).chr a = 1 := by
  rw [Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff]
  refine forall₂_congr fun a _ => ?_
  change (x.chr a : R) - 1 ∈ P ↔ _
  rw [Units.ext_iff, Units.val_one, ← Ideal.Quotient.mk_eq_one_iff_sub_mem]
  rfl

theorem fam_shape {P : Ideal σ.B} [P.IsPrime] (ker : RingHom.ker σ.π ≤ P) (sp : σ.IsReflectionTransition v i ρ) (off : σ.Off (j + 1) P)
    (coll : σ.coll v i ≤ P) (hi : i.1 < j.1 + 2) {I : S.Fam (j.1 + 2)} (hI : S.IsFamily I)
    (le : (S.famIdeal O I).map (σ.δ.pull (head S (j.1 + 2) _)) ≤ P) :
    ∃ J, (J = {Fin.last (j.1 + 1)} ∨ J = Finset.univ.erase (Fin.last (j.1 + 1))) ∧ (∀ w ≠ v, I w = J) ∧
      (I v = J ∨ I v = J.image (Equiv.swap ⟨i, hi⟩ (Fin.last (j.1 + 1)))) := by
  classical
  have hN : j.1 + 2 ≤ n + 2 := by omega
  have hc := Fin.castLE_injective hN
  set χ := (σ.δ.map (Ideal.Quotient.mk P)).chr with hχ
  have hfam {k : ℕ} (hk : k ≤ n + 2) (K : S.Fam k) : (S.famIdeal O K).map (σ.δ.pull (head S k _)) ≤ P ↔
      ∀ a ∈ S.U, χ (S.torusElementOfFamily (fun w => (K w).image (Fin.castLE hk)) a) = 1 := by
    rw [famIdeal, fam_map_le, Set.forall_mem_image]
    refine forall₂_congr fun a _ => ?_
    rw [← head_torusElementOfFamily, hχ, ← Pt.chr_pull]
    rfl
  have le₀ := (hfam hN I).1 le
  have cen : S.famIdeal O (fun w => (I w).image (Fin.castLE hN)) ≤ σ.δ.centre := by
    refine Ideal.map_le_iff_le_comap.1 (le_trans ?_ (le_maximalIdeal (Ideal.IsPrime.ne_top ‹P.IsPrime›)))
    rw [famIdeal, fam_map_le, Set.forall_mem_image]
    exact le₀
  obtain ⟨r, r0, rN, hr⟩ := hI
  obtain ⟨J', hJ'⟩ := sp.families _ ⟨r, r0, by omega, fun w => by rw [Finset.card_image_of_injective _ hc]; exact hr w⟩ cen
  obtain ⟨w₀, ne⟩ : ∃ w : S.primes, w ≠ v := by
    obtain ⟨x, hx⟩ := E.P_nonempty
    obtain ⟨y, hy⟩ := E.nonempty_Pbar
    have ex (w) (m : w ∈ pPlaces p) : ∃ u : S.primes, (u.1.place ∈ E.P ↔ w ∈ E.P) :=
      ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset m)⟩, by
        rw [← F.mover_smul]; exact (E.isPrimeSet_P F.le).stable.smul_mem_iff (F.mover_mem w)⟩
    obtain ⟨u, hu⟩ := ex x (E.P_subset hx)
    obtain ⟨u', hu'⟩ := ex y hy.1
    by_contra h
    push_neg at h
    exact hy.2 (hu'.1 (by rw [h u', ← h u]; exact hu.2 hx))
  have e₀ (w) (hw : w ≠ v) : (I w).image (Fin.castLE hN) = J' := (hJ' w).resolve_right fun h => hw h.1
  set J := I w₀
  have eJ : J.image (Fin.castLE hN) = J' := e₀ w₀ ne
  have hw (w) (hw : w ≠ v) : I w = J := Finset.image_injective hc ((e₀ w hw).trans eJ.symm)
  have ci : Fin.castLE hN ⟨i, hi⟩ = i := Fin.ext rfl
  have cl : Fin.castLE hN (Fin.last (j.1 + 1)) = j.succ := Fin.ext rfl
  have hv : I v = J ∨ I v = J.image (Equiv.swap ⟨i, hi⟩ (Fin.last (j.1 + 1))) := by
    refine (hJ' v).imp (fun h => Finset.image_injective hc (h.trans eJ.symm)) fun h => Finset.image_injective hc ?_
    rw [h.2, ← eJ, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun t _ => ?_
    simp only [Function.comp_apply]
    rw [← hc.swap_apply, ci, cl]
  refine ⟨J, ?_, hw, hv⟩
  have hik (h : v.1.H) : χ (S.emb i (S.incl v.1 h)) = χ (S.emb j.succ (S.incl v.1 h)) := by
    refine Units.ext (Ideal.Quotient.eq.2 ?_)
    have := coll (Ideal.subset_span ⟨h, rfl⟩)
    simpa [Spot.u, Pt.coe_chr] using this
  have hk (a) (ha : a ∈ S.U) : χ (S.emb j.succ a) = 1 := by
    refine (fam_map_le σ.δ (S.emb j.succ '' (S.U : Set S.H)) P).1 (le_trans ?_ ker) _ ⟨a, ha, rfl⟩
    rw [σ.ker]
    exact le_sup_of_le_left (le_sup_of_le_right (Ideal.map_mono (le_sup_of_le_right
      (le_iSup₂ (f := fun (t : Fin (n + 2)) (_ : t ≥ j.succ) => S.GlobalCharacterIdeal O t) j.succ le_rfl))))
  have hJ (a) (ha : a ∈ S.U) : ∏ t ∈ J, χ (S.emb (Fin.castLE hN t) a) = 1 := by
    rw [← le₀ a ha, torusElementOfFamily_eq, map_prod, ← Finset.prod_image (f := fun t => χ (S.emb t a)) hc.injOn, ← map_prod,
      ← torusElementOfFamily_const', torusElementOfFamily_eq, map_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_prod, map_prod]
    by_cases h : I w = J
    · rw [h]
    obtain rfl : w = v := by_contra fun hwv => h (hw w hwv)
    rw [hv.resolve_left h, Finset.image_image, Finset.prod_image hc.injOn,
      Finset.prod_image (hc.comp (Equiv.injective _)).injOn]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Function.comp_apply, ← hc.swap_apply, ci, cl]
    rcases eq_or_ne (Fin.castLE hN t) i with e | e
    · rw [e, Equiv.swap_apply_left]; exact hik _
    rcases eq_or_ne (Fin.castLE hN t) j.succ with e' | e'
    · rw [e', Equiv.swap_apply_right]; exact (hik _).symm
    · rw [Equiv.swap_apply_of_ne_of_ne e e']
  let K : Finset (Fin (j.1 + 1)) := Finset.univ.filter fun t => t.castSucc ∈ J
  have hK : K = ∅ ∨ K = Finset.univ := by
    by_contra h
    push_neg at h
    refine off ((Ideal.map_mono ((Ideal.prod_le_inf (R := S.𝔸 O _)).trans (Finset.inf_le (b := K) (by simpa [Finset.nonempty_iff_ne_empty] using h)))).trans ?_)
    refine (hfam (by omega) _).2 fun a ha => ?_
    rw [torusElementOfFamily_const', map_prod, Finset.prod_image (Fin.castLE_injective _).injOn]
    refine Eq.trans ?_ (hJ a ha)
    refine Eq.trans (b := ∏ t ∈ K.image Fin.castSucc, χ (S.emb (Fin.castLE hN t) a)) ?_ ?_
    · rw [Finset.prod_image (Fin.castSucc_injective _).injOn]; rfl
    refine Finset.prod_subset (by intro t; simp [K]; rintro s hs rfl; exact hs) fun t ht nt => ?_
    induction t using Fin.lastCases with
    | last => rw [cl]; exact hk a ha
    | cast t => exact absurd (Finset.mem_image_of_mem _ (by simp [K, ht])) nt
  rcases hK with hK | hK
  · left
    refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨Finset.card_pos.1 (by rw [hr]; exact r0), fun t ht => ?_⟩
    induction t using Fin.lastCases with
    | last => rfl
    | cast t => exact absurd (show t ∈ K by simp [K, ht]) (by simp [hK])
  · right
    refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) (by simp [J, hr]; omega)).symm
    induction t using Fin.lastCases with
    | last => simp at ht
    | cast t => exact (Finset.mem_filter.1 (hK ▸ Finset.mem_univ t : t ∈ K)).2

section
variable {m : ℕ} {e : ℕ → Bool} {I : S.Fam (m + 2)} {a : Fin (m + 2)}

theorem exists_side : (∃ u : S.primes, u.1.place ∈ E.P) ∧ ∃ u : S.primes, u.1.place ∉ E.P := by
  have ex (w) (m : w ∈ pPlaces p) : ∃ u : S.primes, (u.1.place ∈ E.P ↔ w ∈ E.P) :=
    ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset m)⟩, by
      rw [← F.mover_smul]; exact (E.isPrimeSet_P F.le).stable.smul_mem_iff (F.mover_mem w)⟩
  obtain ⟨x, hx⟩ := E.P_nonempty
  obtain ⟨y, hy⟩ := E.nonempty_Pbar
  obtain ⟨u, hu⟩ := ex x (E.P_subset hx)
  obtain ⟨u', hu'⟩ := ex y hy.1
  exact ⟨⟨u, hu.2 hx⟩, u', hu'.not.2 hy.2⟩

theorem swap_singleton (a b : Fin (m + 2)) : ({b} : Finset (Fin (m + 2))).image (Equiv.swap a b) = {a} := by simp

theorem swap_erase (a b : Fin (m + 2)) : (Finset.univ.erase b).image (Equiv.swap a b) = Finset.univ.erase a := by
  rw [Finset.image_erase (Equiv.injective _), Finset.image_univ_equiv, Equiv.swap_apply_right]

theorem below_self : S.Below I I := fun _ => ⟨rfl, fun _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩

theorem ends_last (he : e (m + 1) = true) : ((fun _ => {Fin.last (m + 1)}) : S.Fam (m + 2)) ∈ S.ends e (m + 2) := by
  refine ⟨⟨_, below_self⟩, fun J hJ => ⟨Fin.last (m + 1), by simp, ?_⟩⟩
  obtain ⟨u, -⟩ := (exists_side (S := S)).1
  obtain rfl := hJ u
  exact ⟨by simp [he], fun t ht => by simp [he, ht.ne]⟩

theorem ends_erase (he : e (m + 1) = false) : ((fun _ => Finset.univ.erase (Fin.last (m + 1))) : S.Fam (m + 2)) ∈ S.ends e (m + 2) := by
  refine ⟨⟨_, below_self⟩, fun J hJ => ⟨Fin.last (m + 1), by simp, ?_⟩⟩
  obtain ⟨u, -⟩ := (exists_side (S := S)).1
  obtain rfl := hJ u
  exact ⟨by simp [he], fun t ht => by simp [he, ht.ne]⟩

theorem not_ends_last (he : e (m + 1) = false) : ((fun _ => {Fin.last (m + 1)}) : S.Fam (m + 2)) ∉ S.ends e (m + 2) := by
  rintro ⟨-, h⟩
  obtain ⟨k, k0, hk, hl⟩ := h _ fun _ => rfl
  induction k using Fin.lastCases with
  | last => simp [he] at hk
  | cast k =>
    have := (hl 0 k0).1 (by simp [Fin.ext_iff])
    simp [(Fin.castSucc_lt_last k).ne] at hk
    simp [hk] at this

theorem not_ends_erase (he : e (m + 1) = true) : ((fun _ => Finset.univ.erase (Fin.last (m + 1))) : S.Fam (m + 2)) ∉ S.ends e (m + 2) := by
  rintro ⟨-, h⟩
  obtain ⟨k, k0, hk, hl⟩ := h _ fun _ => rfl
  induction k using Fin.lastCases with
  | last => simp [he] at hk
  | cast k =>
    have hek := hk.1 (by simp [(Fin.castSucc_lt_last k).ne])
    exact (hl 0 k0).2 hek (by simp [Fin.ext_iff])

theorem mem_ends_of_ne {v w : S.primes} (ne : I v ≠ I w) {K : Finset (Fin (m + 2))} (h : S.Below I fun _ => K) : I ∈ S.ends e (m + 2) :=
  ⟨⟨K, h⟩, fun _ hJ => (ne ((hJ v).trans (hJ w).symm)).elim⟩

theorem ends_off (he : e (m + 1) = true) {v : S.primes} (hv : v.1.place ∉ E.P) (ha : a < Fin.last (m + 1)) {J : Finset (Fin (m + 2))}
    (hJ : J = {Fin.last (m + 1)} ∨ J = Finset.univ.erase (Fin.last (m + 1))) (hw : ∀ w ≠ v, I w = J)
    (hv' : I v = J ∨ I v = J.image (Equiv.swap a (Fin.last (m + 1)))) :
    I ∈ S.ends e (m + 2) ↔ ∀ w : S.primes, w.1.place ∈ E.P → I w = {Fin.last (m + 1)} := by
  obtain ⟨u, hu⟩ := (exists_side (S := S)).1
  have une : u ≠ v := fun e => hv (e ▸ hu)
  have const : I v = J → I = fun _ => J := fun h => funext fun w => by
    by_cases e : w = v
    exacts [e ▸ h, hw w e]
  rcases hJ with rfl | rfl
  · refine iff_of_true ?_ fun w h => hw w fun e => hv (e ▸ h)
    rcases hv' with h | h
    · exact const h ▸ ends_last he
    rw [swap_singleton] at h
    refine mem_ends_of_ne (v := v) (w := u) (by rw [h, hw u une]; simpa using ha.ne) (K := {Fin.last (m + 1)}) fun w => ?_
    by_cases e : w = v
    · subst e
      refine ⟨by simp [h], fun k => ⟨fun _ => ?_, fun hp => (hv hp).elim⟩⟩
      simp only [h, Finset.filter_singleton]
      split_ifs <;> simp_all
      exact absurd (Fin.le_last a) (not_le.2 ‹_›)
    · rw [hw w e]; exact below_self (I := fun _ => {Fin.last (m + 1)}) w
  · refine iff_of_false ?_ fun h => by
      have := (hw u une).symm.trans (h u hu)
      simpa using congrArg (fun s => Fin.last (m + 1) ∈ s) this
    rcases hv' with h | h
    · exact const h ▸ not_ends_erase he
    rw [swap_erase] at h
    rintro ⟨⟨K, hK⟩, -⟩
    have cK : K.card = m + 1 := by have := (hK u).1; rw [hw u une] at this; simp at this; omega
    have lK : Fin.last (m + 1) ∉ K := fun mem => by
      have := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨mem, le_rfl⟩⟩ |>.trans_le (((hK u).2 (Fin.last (m + 1))).2 hu)
      obtain ⟨x, hx⟩ := Finset.card_pos.1 this
      rw [hw u une] at hx
      simp only [Finset.mem_filter, Finset.mem_erase, Fin.last_le_iff] at hx
      exact hx.1.1 hx.2
    obtain rfl : K = Finset.univ.erase (Fin.last (m + 1)) :=
      Finset.eq_of_subset_of_card_le (fun x hx => by simp; rintro rfl; exact lK hx) (by simp [cK])
    have := ((hK v).2 a).1 hv
    rw [h] at this
    refine this.not_gt (Finset.card_lt_card ⟨fun x => ?_, fun sub => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun hx => ⟨(hx.2.trans_lt ha).ne, hx.2⟩
    · simpa using sub (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨ha.ne, Finset.mem_univ _⟩, le_rfl⟩)

theorem ends_on (he : e (m + 1) = false) {v : S.primes} (hv : v.1.place ∈ E.P) (ha : a < Fin.last (m + 1)) {J : Finset (Fin (m + 2))}
    (hJ : J = {Fin.last (m + 1)} ∨ J = Finset.univ.erase (Fin.last (m + 1))) (hw : ∀ w ≠ v, I w = J)
    (hv' : I v = J ∨ I v = J.image (Equiv.swap a (Fin.last (m + 1)))) :
    I ∈ S.ends e (m + 2) ↔ ∀ w : S.primes, w.1.place ∉ E.P → I w = Finset.univ.erase (Fin.last (m + 1)) := by
  obtain ⟨u, hu⟩ := (exists_side (S := S)).2
  have une : u ≠ v := fun e => hu (e ▸ hv)
  have const : I v = J → I = fun _ => J := fun h => funext fun w => by
    by_cases e : w = v
    exacts [e ▸ h, hw w e]
  rcases hJ with rfl | rfl
  · refine iff_of_false ?_ fun h => by
      have := (hw u une).symm.trans (h u hu)
      simpa using congrArg (fun s => Fin.last (m + 1) ∈ s) this
    rcases hv' with h | h
    · exact const h ▸ not_ends_last he
    rw [swap_singleton] at h
    rintro ⟨⟨K, hK⟩, -⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (((hK u).1).symm.trans (by rw [hw u une]; simp))
    have h1 := ((hK u).2 x).1 hu
    simp only [hw u une, Finset.filter_singleton, le_refl, if_true] at h1
    obtain rfl : x = Fin.last (m + 1) := by
      refine le_antisymm (Fin.le_last x) ?_
      by_contra hc; simp [hc] at h1
    have h2 := ((hK v).2 (Fin.last (m + 1))).2 hv
    simp [h, Finset.filter_singleton, ha.ne] at h2
  · refine iff_of_true ?_ fun w h => hw w fun e => h (e ▸ hv)
    rcases hv' with h | h
    · exact const h ▸ ends_erase he
    rw [swap_erase] at h
    refine mem_ends_of_ne (v := v) (w := u) (by
      rw [h, hw u une]
      intro eq
      have := congrArg (fun s => a ∈ s) eq
      simp [ha.ne] at this) (K := Finset.univ.erase (Fin.last (m + 1))) fun w => ?_
    by_cases e : w = v
    · subst e
      refine ⟨by simp [h], fun k => ⟨fun hp => (hp hv).elim, fun _ => ?_⟩⟩
      rw [h, Finset.filter_erase, Finset.filter_erase, Finset.card_erase_of_mem (by simp [Fin.le_last])]
      exact Finset.pred_card_le_card_erase
    · rw [hw w e]; exact below_self (I := fun _ => Finset.univ.erase (Fin.last (m + 1))) w

theorem isSupport_off : S.IsSupport {I : S.Fam (m + 2) | ∀ w : S.primes, w.1.place ∈ E.P → I w = {Fin.last (m + 1)}} := by
  intro I J b hJ w hw
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ((b w).1.trans (by rw [hJ w hw]; simp))
  have := ((b w).2 (Fin.last (m + 1))).2 hw
  rw [hJ w hw, hx] at this
  simp only [Finset.filter_singleton, le_refl, if_true] at this
  rw [hx, Finset.singleton_inj]
  refine le_antisymm (Fin.le_last x) ?_
  by_contra hc; simp [hc] at this

theorem isSupport_on :
    S.IsSupport {I : S.Fam (m + 2) | ∀ w : S.primes, w.1.place ∉ E.P → I w = Finset.univ.erase (Fin.last (m + 1))} := by
  intro I J b hJ w hw
  have cI : (I w).card = m + 1 := (b w).1.trans (by rw [hJ w hw]; simp)
  refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨?_, Finset.mem_univ x⟩) (by simp [cI])
  rintro rfl
  have := ((b w).2 ⟨m, by omega⟩).1 hw
  rw [hJ w hw, Finset.filter_true_of_mem (fun y hy => by
    have := (Finset.mem_erase.1 hy).1
    simp only [Ne, Fin.ext_iff, Fin.val_last] at this
    rw [Fin.le_def]; simp only
    omega)] at this
  have := this.trans_lt (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, hx, by simp [Fin.le_def]⟩))
  simp [cI] at this

end

theorem at_sat (a : At Pa σ 𝔤 c) (sp : σ.IsReflectionTransition v i ρ) (off : σ.Off (j + 1) (𝔤.comap σ.π)) (coll : σ.coll v i ≤ 𝔤.comap σ.π) {e : ℕ → Bool}
    (he : e (j + 1) ↔ v.1.place ∉ E.P) : ∃ (𝒮 : Set (S.Fam (j + 2))) (b : _), S.IsSupport 𝒮 ∧ S.Ignores 𝒮 v ∧
      IsUnit ((σ.δ.map a.f).pull (head S (j + 2) _) b) ∧ ∀ I, S.IsFamily I → ¬ (I ∈ S.ends e (j + 2) ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I := by
  classical
  have hPr : (𝔤.comap σ.π).IsPrime := a.centre ▸ Ideal.IsPrime.comap a.f
  have ker : RingHom.ker σ.π ≤ 𝔤.comap σ.π := fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker.1 hx]; exact zero_mem _
  have hlt : i.1 < j.1 + 1 := by simpa [Fin.lt_def] using sp.lt
  have hi : i.1 < j.1 + 2 := by omega
  have ha : (⟨i, hi⟩ : Fin (j.1 + 2)) < Fin.last (j.1 + 1) := by simpa [Fin.lt_def] using hlt
  obtain ⟨𝒮, sup, ign, good⟩ : ∃ 𝒮 : Set (S.Fam (j.1 + 2)), S.IsSupport 𝒮 ∧ S.Ignores 𝒮 v ∧
      ∀ I J, (J = {Fin.last (j.1 + 1)} ∨ J = Finset.univ.erase (Fin.last (j.1 + 1))) → (∀ w ≠ v, I w = J) →
        (I v = J ∨ I v = J.image (Equiv.swap ⟨i, hi⟩ (Fin.last (j.1 + 1)))) → (I ∈ S.ends e (j.1 + 2) ↔ I ∈ 𝒮) := by
    by_cases hv : v.1.place ∈ E.P
    · refine ⟨_, isSupport_on, fun I hI J hJ w hw => ?_, fun I J h h' h'' =>
        ends_on (by simpa [hv] using he) hv ha h h' h''⟩
      exact (hJ w fun e => hw (e ▸ hv)).trans (hI w hw)
    · refine ⟨_, isSupport_off, fun I hI J hJ w hw => ?_, fun I J h h' h'' => ends_off (he.2 hv) hv ha h h' h''⟩
      exact (hJ w fun e => hv (e ▸ hw)).trans (hI w hw)
  have key (I : S.Fam (j.1 + 2)) : ∃ b, IsUnit ((σ.δ.map a.f).pull (head S (j.1 + 2) _) b) ∧
      (S.IsFamily I → ¬ (I ∈ S.ends e (j.1 + 2) ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I) := by
    by_cases h : S.IsFamily I ∧ ¬ (I ∈ S.ends e (j.1 + 2) ↔ I ∈ 𝒮)
    · obtain ⟨b, hb, nb⟩ := SetLike.not_le_iff_exists.1 (Ideal.map_le_iff_le_comap.not.1 fun le =>
        h.2 (let ⟨J, h1, h2, h3⟩ := fam_shape ker sp off coll hi h.1 le; good I J h1 h2 h3))
      refine ⟨b, notMem_maximalIdeal.1 fun m => nb ?_, fun _ _ => hb⟩
      rw [Ideal.mem_comap, ← a.centre]
      exact m
    · exact ⟨1, by simp, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose b hb hb' using key
  exact ⟨𝒮, ∏ I, b I, sup, ign, by rw [map_prod]; exact IsUnit.prod_univ_iff.2 hb,
    fun I h1 h2 => Ideal.prod_mem _ (Finset.mem_univ I) (hb' I h1 h2)⟩

end ArtinAllFieldsProofs.SpecialPointSaturation
