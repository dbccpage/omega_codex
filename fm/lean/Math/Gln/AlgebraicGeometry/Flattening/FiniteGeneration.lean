import Gln.AlgebraicGeometry.Flattening.Saturation

open scoped nonZeroDivisors
open MvPolynomial

universe u

namespace FlatteningTheory

namespace O

variable {n r : ℕ} {A E : Type u} [CommRing A] [CommRing E]

lemma fin_gen (φ : A →+* E) (N : Sub n r A) (h : (bc φ N).FG) :
    ∃ M : Sub n r A, M.FG ∧ M ≤ N ∧ bc φ N = bc φ M := by
  classical
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h
  obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨Submodule.span _ s', ⟨s', rfl⟩, Submodule.span_le.2 hs', ?_⟩
  rw [baseChange_span₂, ← Finset.coe_image]
  exact e

lemma exists_preimage_of_mem_baseChange {φ : A →+* E} (hφ : Function.Surjective φ) {L : Sub n r A} {v : Fr n r E}
    (h : v ∈ bc φ L) : ∃ w ∈ L, fmap φ w = v := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, zero_mem _, fmap_zero φ⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, fmap_add φ a b⟩
  | smul p x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := map_surjective φ hφ p
    exact ⟨q • a, L.smul_mem _ ha, fmap_smul φ q a⟩

lemma ideal_smul_baseChange_le (φ : A →+* E) (𝔞 : Ideal A) (N : Sub n r A) :
    ((𝔞.map φ).map (C : E →+* MvPolynomial (Fin n) E)) • bc φ N ≤
      bc φ ((𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • N) := by
  rw [Ideal.map_map]
  refine Submodule.smul_le.2 fun g hg v hv => ?_
  induction hg using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul p x _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem g hg =>
    obtain ⟨a, ha, rfl⟩ := hg
    induction hv using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul p x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have := freeMap_mem_baseChange φ (Submodule.smul_mem_smul
        (Ideal.mem_map_of_mem (C : A →+* MvPolynomial (Fin n) A) ha) hw)
      rwa [fmap_smul, map_C] at this

lemma sum_rep (s : Finset A) {N : Sub n r A} {v : Fr n r A}
    (h : v ∈ ((Ideal.span (s : Set A)).map (C : A →+* MvPolynomial (Fin n) A)) • N) :
    ∃ l : A → Fr n r A, (∀ a, l a ∈ N) ∧ v = ∑ a ∈ s, a • l a := by
  refine Submodule.smul_induction_on
    (p := fun v => ∃ l : A → Fr n r A, (∀ a, l a ∈ N) ∧ v = ∑ a ∈ s, a • l a) h ?_ ?_
  · intro g hg w hw
    rw [Ideal.map_span] at hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 hg
    refine ⟨fun a => c a • w, fun a => N.smul_mem _ hw, ?_⟩
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_eq_mul, mul_comm, mul_smul, C_smul]
  · rintro x y ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    exact ⟨fun a => l a + l' a, fun a => add_mem (hl a) (hl' a), by
      simp only [smul_add, Finset.sum_add_distrib]⟩

lemma div {d : A} {w : Fr n r A} (h : ∀ i α, d ∣ (w i).coeff α) : ∃ v, w = d • v := by
  choose v hv using fun i => (C_dvd_iff_dvd_coeff d (w i)).2 (h i)
  exact ⟨v, funext fun i => by rw [hv i, Pi.smul_apply, smul_eq_C_mul]⟩

lemma sat_pow {t : A} {N : Sub n r A} (h : ∀ w, t • w ∈ N → w ∈ N) (k : ℕ) :
    ∀ w, t ^ k • w ∈ N → w ∈ N := by
  induction k with
  | zero => simp
  | succ k ih => intro w hw; rw [pow_succ, mul_smul] at hw; exact h _ (ih _ hw)

variable {t : A}

lemma cancel {x y g : A} (hg : g ∈ A⁰) (h : x * g ∣ y * g) : x ∣ y := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff hg).1
    (by linear_combination hz))⟩

lemma cmp (hv : Valuative t) {x : A} {m : ℕ} (hx : x ∣ t ^ m) (y : A) : x ∣ y ∨ y ∣ x := by
  obtain ⟨g, hg⟩ := hx
  have h0 : g ∈ A⁰ := (mul_mem_nonZeroDivisors.1 (hg ▸ pow_mem hv.1 m)).2
  rcases hv.2 (y * g) m with h | h <;> rw [hg] at h
  exacts [Or.inr (cancel h0 h), Or.inl (cancel h0 h)]

lemma least (hv : Valuative t) (c : A → A) {m : ℕ} {b : A} (hb : c b ∣ t ^ m) (s : Finset A) :
    ∃ z, (z = b ∨ z ∈ s) ∧ c z ∣ t ^ m ∧ ∀ a ∈ s, c z ∣ c a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, Or.inl rfl, hb, by simp⟩
  | insert a s _ ih =>
    obtain ⟨z, hz, h1, h2⟩ := ih
    rcases cmp hv h1 (c a) with h | h
    · exact ⟨z, hz.imp_right Finset.mem_insert_of_mem, h1,
        Finset.forall_mem_insert _ _ _ |>.2 ⟨h, h2⟩⟩
    · exact ⟨a, Or.inr (Finset.mem_insert_self _ _), h.trans h1,
        Finset.forall_mem_insert _ _ _ |>.2 ⟨dvd_rfl, fun x hx => h.trans (h2 x hx)⟩⟩

lemma syz [DecidableEq A] (hv : Valuative t) {s : Finset A}
    (hs : ∀ a ∈ s, a ∉ Ideal.span (s.erase a : Set A)) (c : A → A) (hc : ∑ a ∈ s, c a * a = 0)
    (m : ℕ) {b : A} (hb : b ∈ s) : t ^ m ∣ c b := by
  refine (hv.2 (c b) m).resolve_left fun h => ?_
  obtain ⟨z, hz, ⟨g, hg⟩, h2⟩ := least hv c h s
  have hz' : z ∈ s := hz.elim (fun e => e ▸ hb) id
  have h0 : c z ∈ A⁰ := (mul_mem_nonZeroDivisors.1 (hg ▸ pow_mem hv.1 m)).1
  choose! e he using h2
  have h3 : (z + ∑ a ∈ s.erase z, e a * a) * c z = 0 := by
    rw [← hc, ← Finset.add_sum_erase s _ hz', add_mul, mul_comm z, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [he a (Finset.mem_of_mem_erase ha)]
    ring
  refine hs z hz' ?_
  have h4 := (mul_right_mem_nonZeroDivisors_eq_zero_iff h0).1 h3
  have h5 : ∑ a ∈ s.erase z, e a * a ∈ Ideal.span (s.erase z : Set A) :=
    Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ (Ideal.subset_span ha)
  exact (Ideal.add_mem_iff_left _ h5).1 (h4 ▸ zero_mem _)

lemma pure (hv : Valuative t) {N : Sub n r A} (hN : ∀ w, t • w ∈ N → w ∈ N)
    (hK : ∀ 𝔞 : Ideal A, ∀ w ∈ N, CoefIn 𝔞 w →
      ∃ k : ℕ, t ^ k • w ∈ (𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • N) : Pure N := by
  classical
  intro 𝔞 w hw h𝔞
  have key : ∀ s : Finset A, (s : Set A) ⊆ 𝔞 → CoefIn (Ideal.span (s : Set A)) w →
      w ∈ (𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • N := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
    intro hs𝔞 hs
    by_cases h : ∃ a ∈ s, a ∈ Ideal.span (s.erase a : Set A)
    · obtain ⟨a, ha, h⟩ := h
      refine ih _ (Finset.erase_ssubset ha)
        (fun x hx => hs𝔞 (Finset.mem_of_mem_erase hx)) fun i α => ?_
      refine (Ideal.span_le.2 fun x hx => ?_) (hs i α)
      by_cases e : x = a
      · exact e ▸ h
      · exact Ideal.subset_span (Finset.mem_erase.2 ⟨e, hx⟩)
    obtain ⟨m, hm⟩ := hK _ w hw hs
    obtain ⟨l, hl, e⟩ := sum_rep s hm
    have ec : ∀ i α, t ^ m * (w i).coeff α = ∑ a ∈ s, a * (l a i).coeff α := fun i α => by
      simpa [Finset.sum_apply, coeff_sum] using congrArg (fun v : Fr n r A => (v i).coeff α) e
    have hd : ∀ a ∈ s, ∃ v, l a = t ^ m • v := fun a ha => div fun i α => by
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (hs i α)
      have := syz hv (fun a ha h' => h ⟨a, ha, h'⟩) (fun a => t ^ m * c a - (l a i).coeff α)
        (by
          simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          simp only [smul_eq_mul] at hc
          rw [hc, ec, sub_eq_zero]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) m ha
      exact (dvd_sub_right (dvd_mul_right _ _)).1 this
    choose! v hlv using hd
    have e2 : w = ∑ a ∈ s, a • v a := by
      funext i
      ext α
      refine sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hv.1 m)).1 ?_)
      rw [sub_mul, mul_comm, ec, sub_eq_zero, Finset.sum_apply, coeff_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [hlv a ha, Pi.smul_apply, coeff_smul, smul_eq_mul]
      ring
    rw [e2]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [← C_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ (hs𝔞 ha))
      (sat_pow hN m _ (hlv a ha ▸ hl a))
  refine key (Finset.univ.biUnion fun i => (w i).support.image fun α => (w i).coeff α) ?_ ?_
  · intro x hx
    simp only [Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion] at hx
    obtain ⟨i, -, α, -, rfl⟩ := hx
    exact h𝔞 i α
  · intro i α
    by_cases h : (w i).coeff α = 0
    · rw [h]; exact zero_mem _
    · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (mem_support_iff.2 h)⟩))

end O

open O in
theorem rowO (hP : RowPure.{u}) (hV : RowVal.{u}) (hL : RowLoc.{u}) : RowO.{u} := by
  intro n r A _ t N hv hN hK
  have pu : Pure N := pure hv hN fun 𝔞 w hw h => ((hL n r A _).1 t w).1 (ideal_smul_baseChange_le _ 𝔞 N
    ((hP _ _ _ _).1 hK.2 _ _ (freeMap_mem_baseChange _ hw) fun i α => by
      rw [fmap_apply, coeff_map]; exact Ideal.mem_map_of_mem _ (h i α)))
  refine ⟨?_, (hP _ _ _ _).2 pu⟩
  obtain ⟨M, hM, hMN, eM⟩ := fin_gen _ N hK.1
  obtain ⟨p, hp⟩ : ∃ p : Ideal A, ∀ x, x ∈ p ↔ ∀ k : ℕ, t ^ k ∣ x :=
    ⟨⨅ k : ℕ, Ideal.span {t ^ k}, fun x => by simp [Ideal.mem_span_singleton]⟩
  have key : ∀ v ∈ N, CoefIn p v → v ∈ M := fun v h1 h2 => by
    refine Submodule.smul_le.2 (fun g hg l hl => ?_) (pu p v h1 h2)
    obtain ⟨k, hk⟩ := ((hL n r A M).1 t l).1 (eM ▸ freeMap_mem_baseChange _ hl)
    obtain ⟨g', rfl⟩ := (C_dvd_iff_dvd_coeff (t ^ k) g).2 fun α =>
      (hp _).1 (mem_map_C_iff.1 hg α) k
    rw [mul_comm, mul_smul, C_smul]
    exact M.smul_mem _ hk
  by_cases h1 : p = ⊤
  · rwa [le_antisymm hMN fun v h => key v h fun _ _ => h1 ▸ Submodule.mem_top] at hM
  have nm : ∀ x, x ∉ p → ∃ m : ℕ, x ∣ t ^ m := fun x hx => by
    obtain ⟨m, hm⟩ := not_forall.1 (mt (hp x).2 hx)
    exact ⟨m, (hv.2 x m).resolve_right hm⟩
  have can : ∀ (m : ℕ) y, t ^ m * y ∈ p → y ∈ p := fun m y h => (hp y).2 fun k =>
    cancel (pow_mem hv.1 m) (by rw [← pow_add, mul_comm]; exact (hp _).1 h _)
  have : p.IsPrime := ⟨h1, fun {x y} h => or_iff_not_imp_left.2 fun hx => by
    obtain ⟨m, g, hg⟩ := nm x hx
    refine can m y ?_
    rw [hg, mul_right_comm]
    exact p.mul_mem_right _ h⟩
  have sj : Function.Surjective (Ideal.Quotient.mk p) := Ideal.Quotient.mk_surjective
  have : ValuationRing (A ⧸ p) :=
    { cond' := fun a b => by
        obtain ⟨x, rfl⟩ := sj a
        obtain ⟨y, rfl⟩ := sj b
        by_cases hx : x ∈ p
        · exact ⟨0, Or.inr (by rw [mul_zero, Ideal.Quotient.eq_zero_iff_mem.2 hx])⟩
        obtain ⟨m, hm⟩ := nm x hx
        rcases cmp hv hm y with ⟨z, hz⟩ | ⟨z, hz⟩
        · exact ⟨Ideal.Quotient.mk p z, Or.inl (by rw [← map_mul, ← hz])⟩
        · exact ⟨Ideal.Quotient.mk p z, Or.inr (by rw [← map_mul, ← hz])⟩ }
  have kz : ∀ v : Fr n r A, fmap (Ideal.Quotient.mk p) v = 0 ↔ CoefIn p v := fun v => by
    rw [fmap_eq_zero_iff, Ideal.mk_ker]
  have hR := hV n r (A ⧸ p) (bc (Ideal.Quotient.mk p) N) fun c hc w hw => by
    obtain ⟨c, rfl⟩ := sj c
    obtain ⟨w, rfl⟩ := fmap_surjective sj w
    obtain ⟨l, hl, e⟩ := exists_preimage_of_mem_baseChange sj hw
    obtain ⟨m, g, hg⟩ := nm c fun h => hc (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have h2 : CoefIn p (c • w - l) := (kz _).1 (by rw [fmap_sub, fmap_const_smul, e, sub_self])
    obtain ⟨v, hcv⟩ := div (d := t ^ m) fun i α => (hp _).1 (h2 i α) m
    have h3 : fmap (Ideal.Quotient.mk p) v = 0 := (kz _).2 fun i α => can m _ (by
      rw [hcv] at h2
      simpa using h2 i α)
    have h4 : w - g • v ∈ N := sat_pow hN m _ (by
      have : t ^ m • (w - g • v) = g • l := by
        rw [smul_sub, smul_comm, ← hcv, hg, mul_comm, mul_smul, smul_sub, sub_sub_cancel]
      rw [this]
      exact const_smul_mem₂ _ hl)
    have h5 := freeMap_mem_baseChange (Ideal.Quotient.mk p) h4
    rwa [fmap_sub, fmap_const_smul, h3, smul_zero, sub_zero] at h5
  obtain ⟨M', hM', hMN', eM'⟩ := fin_gen _ N hR
  have e : M ⊔ M' = N := le_antisymm (sup_le hMN hMN') fun w hw => by
    obtain ⟨w', hw', e⟩ := exists_preimage_of_mem_baseChange sj (eM' ▸ freeMap_mem_baseChange (Ideal.Quotient.mk p) hw)
    have := key (w - w') (sub_mem hw (hMN' hw')) ((kz _).1 (by rw [fmap_sub, e, sub_self]))
    simpa using Submodule.add_mem_sup this hw'
  exact e ▸ hM.sup hM'

end FlatteningTheory
