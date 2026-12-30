import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Defs
noncomputable section
open scoped Classical
open Filter Function
open ArtinSoluble.Z.K (cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_map cob_nil cob_zero)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.Ch.PD
variable {Γ I J L M M' M'' : Type} [Group Γ] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  {η η' : List I → ℤ} {c c' : List I → M} {F F' : List I → List J →₀ ℤ} {n : ℕ}

theorem pair_eq_sum (T : Finset (List I)) (h : ∀ s, η s ≠ 0 → c s ≠ 0 → s ∈ T) : pair η c = ∑ s ∈ T, η s • c s :=
  finsum_eq_sum_of_support_subset _ fun s k => h s (left_ne_zero_of_smul k) (right_ne_zero_of_smul k)

theorem pair_eq_zero (h : ∀ s, c s ≠ 0 → η s = 0) : pair η c = 0 := pair_eq_sum ∅ fun s a b => (a (h s b)).elim

@[simp] theorem pair_zero : pair 0 c = 0 := pair_eq_zero fun _ _ => rfl

theorem pair_ne (h : pair η c ≠ 0) : ∃ s, c s ≠ 0 ∧ η s ≠ 0 := by contrapose! h; exact pair_eq_zero h

theorem pair_congr (h : ∀ s, c s ≠ 0 → η s = η' s) : pair η c = pair η' c :=
  finsum_congr fun s => by by_cases e : c s = 0 <;> simp [e, h s]

theorem ex_ne {η : List I → M} {z} (h : ex η z ≠ 0) : ∃ t, z t ≠ 0 ∧ η t ≠ 0 := by
  rw [ex, Finsupp.linearCombination_apply] at h
  obtain ⟨t, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, left_ne_zero_of_smul k, right_ne_zero_of_smul k⟩

theorem cob_ne {s} (h : cob c s ≠ 0) : ∃ t ⊆ s, t.length + 1 = s.length ∧ c t ≠ 0 := by
  contrapose! h; exact (cob_congr h).trans cob_zero

theorem kroneckerDelta_apply (s t : List I) : dl s t = if s = t then 1 else 0 := by simp [dl, Finsupp.single_apply]
@[simp] theorem kroneckerDelta_ne_zero_iff {s t : List I} : ¬ dl s t = 0 ↔ s = t := by simp [kroneckerDelta_apply]
theorem ex_apply (z) (t) : ex F z t = ex (F · t) z := map_ex (Finsupp.lapply t) F z
theorem cob_app (s t) : cob F s t = cob (F · t) s := map_cob (Finsupp.applyAddHom t) F s
@[simp] theorem ex_delta (z) (t : List I) : ex (dl · t) z = z t := by rw [← ex_apply, ex_id]

theorem mp_ne {f : I → J} {z t} (h : mp f z t ≠ 0) : ∃ s, z s ≠ 0 ∧ s.map f = t := by
  rw [mp, ex_apply] at h; simpa using ex_ne h

theorem mp_apply {f : I → J} (hf : Injective f) (z) (t : List I) : mp f z (t.map f) = z t := by
  rw [mp, ex_apply, ← ex_delta]; simp only [kroneckerDelta_apply, (List.map_injective_iff.2 hf).eq_iff]

@[simp] theorem pair_delta (t) : pair (dl · t) c = c t := by rw [pair_eq_sum {t} (by simp)]; simp [kroneckerDelta_apply]

theorem bdry_eq_pair (t) : bdry c t = pair (cob (dl · t)) c := by simp only [kroneckerDelta_apply]; rfl
theorem bdry_eq_push : bdry c = push (cob dl) c := by ext t; simp [bdry_eq_pair, push, cob_app]

theorem bdry_ne {t} (h : bdry c t ≠ 0) : ∃ s, c s ≠ 0 ∧ t ⊆ s ∧ t.length + 1 = s.length := by
  rw [bdry_eq_pair] at h
  obtain ⟨s, a, b⟩ := pair_ne h
  exact ⟨s, a, by simpa using cob_ne b⟩

theorem ht_ne {F : List I → List I →₀ ℤ} (len : ∀ s t, F s t ≠ 0 → t.length = s.length) {s r} (h : ht F s r ≠ 0) :
    (∀ y ∈ r, y ∈ s ∨ ∃ f ⊆ s, f ≠ [] ∧ ∃ t, F f t ≠ 0 ∧ y ∈ t) ∧ r.length = s.length + 1 := by
  suffices ht F s ∈ sp (∀ y ∈ ·, y ∈ s ∨ ∃ f ⊆ s, f ≠ [] ∧ ∃ t, F f t ≠ 0 ∧ y ∈ t) (s.length + 1) from this (Finsupp.mem_support_iff.2 h)
  clear h
  induction s using faces with
  | nil => exact zero_mem _
  | cons s n ih =>
    rw [ht_eq n]
    refine ex_mem (P := (∀ y ∈ ·, y ∈ s ∨ ∃ f ⊆ s, f ≠ [] ∧ ∃ t, F f t ≠ 0 ∧ y ∈ t))
      (sub_mem (sub_mem (delta_mem_span (fun _ => .inl) rfl) fun t m => ?_) (cob_mem fun t a l => chainSpan_mono (ih t l) ?_))
      fun t a l => delta_mem_span (List.forall_mem_cons.2 ⟨.inl (s.head_mem n), a⟩) (by simp [l])
    · have m := Finsupp.mem_support_iff.1 m
      exact ⟨fun y hy => .inr ⟨s, by simp, n, t, m, hy⟩, len _ _ m⟩
    · exact fun r h y m => (h y m).imp (a ·) fun ⟨f, b, k⟩ => ⟨f, List.Subset.trans b a, k⟩

variable [MulAction Γ I] [MulAction Γ J] [MulAction Γ L] {ρ : Representation ℤ Γ M}

theorem mv_mv (γ δ : Γ) (s : List I) : (s.map (δ • ·)).map (γ • ·) = s.map ((γ * δ) • ·) := by simp [mul_smul]
theorem inv_mv (γ : Γ) (s : List I) : (s.map (γ • ·)).map (γ⁻¹ • ·) = s := by simp [comp_def]
theorem mv_inv (γ : Γ) (s : List I) : (s.map (γ⁻¹ • ·)).map (γ • ·) = s := by simp [comp_def]

theorem pair_mv (γ : Γ) : pair (fun s : List I => η (s.map (γ • ·))) (fun s => c (s.map (γ • ·))) = pair η c :=
  finsum_comp (g := fun s => η s • c s) _ (List.map_bijective_iff.2 (MulAction.bijective γ))

theorem Eqv.apply (h : Eqv Γ F) (γ : Γ) (s : List I) (t : List J) : F (s.map (γ • ·)) (t.map (γ • ·)) = F s t := by
  rw [h, mp_apply (MulAction.injective γ)]

theorem equivariant_kroneckerDelta : Eqv Γ (dl (I := I)) := fun _ _ => map_delta₂.symm
theorem Eqv.cob (h : Eqv Γ F) : Eqv Γ (cob F) := fun γ s => by simp only [cob_map, map_cob, h γ]

theorem Eqv.comp {G : List J → List L →₀ ℤ} (k : Eqv Γ G) (h : Eqv Γ F) : Eqv Γ fun s => ex G (F s) := fun γ s => by
  dsimp only; rw [h]; rw [map_ex (mp _), mp, map_ex]; simp only [extend_delta, k γ]

theorem Eqv.ht {F : List I → List I →₀ ℤ} (h : Eqv Γ F) : Eqv Γ (ht F) := fun γ =>
  rc_map _ _ (by simp) fun x s y => by rw [h]; simp [mp_cone]

theorem isOp_map {f : I → J} (h : ∀ (γ : Γ) x, f (γ • x) = γ • f x) : IsOp Γ fun s => dl (s.map f) :=
  ⟨fun γ s => by simp [comp_def, h], rfl, by simp [cob_map], by simp⟩

theorem IsOp.bd_ht {F : List I → List I →₀ ℤ} (h : IsOp Γ F) (s) : PD.bd (ht F s) = dl s - F s - cob (ht F) s := ArtinSoluble.L.Op.FiniteDomination.bd_ht h.nil h.bd s

theorem IsOp.comp {G : List J → List L →₀ ℤ} (k : IsOp Γ G) (h : IsOp Γ F) : IsOp Γ fun s => ex G (F s) :=
  ⟨k.eqv.comp h.eqv, by simp [h.nil, k.nil], fun s => by rw [bd_ex k.bd, h.bd, map_cob], fun s t e => by
    rw [ex_apply] at e; obtain ⟨r, a, b⟩ := ex_ne e; rw [k.len _ _ b, h.len _ _ a]⟩

theorem IsOrientationForm.mono₂ {α : List I → ℤ} (h : IsOrientationForm Γ η) (h' : IsOrientationForm Γ η') (k : ∀ s, η s = 0 → η' s = 0 → α s = 0) : IsOrientationForm Γ α := fun s =>
  ((h s).union (h' s)).subset fun _ m => not_and_or.1 fun e => m (k _ e.1 e.2)

theorem IsOrientationForm.mono (h : IsOrientationForm Γ η) (k : ∀ s, η s = 0 → η' s = 0) : IsOrientationForm Γ η' := h.mono₂ h fun s _ => k s
theorem IsOrientationForm.sub (h : IsOrientationForm Γ η) (h' : IsOrientationForm Γ η') : IsOrientationForm Γ (η - η') := h.mono₂ h' (by simp +contextual)
theorem IsOrientationForm.add (h : IsOrientationForm Γ η) (h' : IsOrientationForm Γ η') : IsOrientationForm Γ (η + η') := h.mono₂ h' (by simp +contextual)

theorem IsOrientationForm.meet {η : List J → ℤ} (h : IsOrientationForm Γ η) (e : Eqv Γ F) : IsOrientationForm Γ fun s => if ∃ t, F s t ≠ 0 ∧ η t ≠ 0 then 1 else 0 := fun s =>
  ((F s).support.finite_toSet.biUnion fun t _ => h t).subset fun γ m => by
    obtain ⟨t, a, b⟩ := (ite_ne_right_iff.1 m).1
    rw [e] at a
    obtain ⟨r, a', rfl⟩ := mp_ne a
    exact Set.mem_biUnion (Finsupp.mem_support_iff.2 a') b

theorem IsOrientationForm.ex {η : List J → ℤ} (h : IsOrientationForm Γ η) (e : Eqv Γ F) : IsOrientationForm Γ fun s => ex η (F s) :=
  (h.meet e).mono fun s k => by_contra fun n => by rw [if_pos (ex_ne n)] at k; simp at k

theorem IsOrientationForm.cob (h : IsOrientationForm Γ η) : IsOrientationForm Γ (cob η) := by simpa [map_cob] using h.ex equivariant_kroneckerDelta.cob

theorem IsOrientationForm.map {η : List J → ℤ} (h : IsOrientationForm Γ η) {f : I → J} (e : ∀ (γ : Γ) x, f (γ • x) = γ • f x) : IsOrientationForm Γ fun s => η (s.map f) := by
  simpa using h.ex (isOp_map e).eqv

theorem of_delta [IsCancelSMul Γ I] {t : List I} (h : t ≠ []) : IsOrientationForm Γ (dl · t) := fun s => Set.Subsingleton.finite fun γ a δ b => by
  obtain rfl := kroneckerDelta_ne_zero_iff.1 b
  obtain _ | ⟨x, s⟩ := s
  · simp at h
  · exact IsCancelSMul.right_cancel _ _ x (List.cons.inj (kroneckerDelta_ne_zero_iff.1 a)).1

theorem Eqv.of [IsCancelSMul Γ J] (e : Eqv Γ F) {t} (h : t ≠ []) : IsOrientationForm Γ (F · t) := by simpa using (of_delta h).ex e

namespace Cof

theorem mono₂ {c' : List I → M'} {z : List I → M''} (h : Cof Γ c) (h' : Cof Γ c') (k : ∀ s, c s = 0 → c' s = 0 → z s = 0) : Cof Γ z := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  refine ⟨T ∪ T', fun t m => ?_⟩
  simp only [Finset.mem_union, exists_or]
  exact (not_and_or.1 fun e => m (k _ e.1 e.2)).imp (h t) (h' t)

variable (h : Cof Γ c)
include h

theorem mono {z : List I → M'} (k : ∀ s, c s = 0 → z s = 0) : Cof Γ z := h.mono₂ h fun s _ => k s
theorem sub (h' : Cof Γ c') : Cof Γ (c - c') := h.mono₂ h' (by simp +contextual)
theorem add (h' : Cof Γ c') : Cof Γ (c + c') := h.mono₂ h' (by simp +contextual)

theorem push (e : Eqv Γ F) : Cof Γ (push F c) := by
  obtain ⟨T, h⟩ := h
  refine ⟨T.biUnion fun s => (F s).support, fun t m => ?_⟩
  obtain ⟨s, a, b⟩ := pair_ne m
  exact (h s a).imp fun γ k => Finset.mem_biUnion.2 ⟨_, k, by rwa [Finsupp.mem_support_iff, e.apply]⟩

theorem bdry : Cof Γ (bdry c) := by rw [bdry_eq_push]; exact h.push equivariant_kroneckerDelta.cob

theorem eventually {W : Type} {l : Filter W} {P : W → List I → Prop} (k : ∀ s, c s ≠ 0 → ∀ᶠ w in l, ∀ γ : Γ, P w (s.map (γ • ·))) :
    ∀ᶠ w in l, ∀ s, c s ≠ 0 → P w s := by
  obtain ⟨T, h⟩ := h
  have (t : List I) : ∀ᶠ w in l, (∃ s, c s ≠ 0 ∧ ∃ γ : Γ, s.map (γ • ·) = t) → ∀ γ : Γ, P w (t.map (γ • ·)) := eventually_imp_distrib_left.2 (by
    rintro ⟨s, a, δ, rfl⟩; exact (k s a).mono fun w b γ => by rw [mv_mv]; exact b _)
  filter_upwards [T.eventually_all.2 fun t _ => this t] with w b s a
  obtain ⟨γ, m⟩ := h s a
  exact inv_mv γ s ▸ b _ m ⟨s, a, γ, rfl⟩ γ⁻¹

theorem finite (k : IsOrientationForm Γ η) : ∀ᶠ T : Finset (List I) in atTop, ∀ s, c s ≠ 0 → η s ≠ 0 → s ∈ T :=
  h.eventually fun s _ => (k s).eventually_all.2 fun γ _ => by simpa using eventually_ge_atTop ({s.map (γ • ·)} : Finset _)

theorem sum (k : IsOrientationForm Γ η) : ∀ᶠ T in atTop, pair η c = ∑ s ∈ T, η s • c s := (h.finite k).mono fun T m => pair_eq_sum T fun s a b => m s b a

theorem pair_sub (k : IsOrientationForm Γ η) (k' : IsOrientationForm Γ η') : pair (η - η') c = pair η c - pair η' c := by
  obtain ⟨T, a, b, e⟩ := ((h.sum k).and ((h.sum k').and (h.sum (k.sub k')))).exists
  simp [a, b, e, sub_smul]

theorem pair_add (k : IsOrientationForm Γ η) (k' : IsOrientationForm Γ η') : pair (η + η') c = pair η c + pair η' c := by
  rw [← sub_eq_iff_eq_add, ← h.pair_sub (k.add k') k']; simp

theorem pair_smul (k : IsOrientationForm Γ η) (n : ℤ) : pair (n • η) c = n • pair η c := by
  obtain ⟨T, a, b⟩ := ((h.sum k).and (h.sum (k.mono (η' := n • η) (by simp +contextual)))).exists
  rw [a, b]; simp [Finset.smul_sum, mul_smul]

theorem sub_pair (h' : Cof Γ c') (k : IsOrientationForm Γ η) : pair η (c - c') = pair η c - pair η c' := by
  obtain ⟨T, a, b, e⟩ := ((h.sum k).and ((h'.sum k).and ((h.sub h').sum k))).exists
  simp [a, b, e, smul_sub]

theorem add_pair (h' : Cof Γ c') (k : IsOrientationForm Γ η) : pair η (c + c') = pair η c + pair η c' := by
  rw [← sub_eq_iff_eq_add, ← (h.add h').sub_pair h' k]; simp

theorem map_pair (k : IsOrientationForm Γ η) {H : Type} [FunLike H M M'] [AddMonoidHomClass H M M'] (f : H) : pair η (fun s => f (c s)) = f (pair η c) := by
  obtain ⟨T, a, b⟩ := ((h.sum k).and ((h.mono (z := fun s => f (c s)) (by simp +contextual)).sum k)).exists
  simp [a, b]

theorem pair_push {η : List J → ℤ} (k : IsOrientationForm Γ η) (e : Eqv Γ F) : pair η (PD.push F c) = pair (fun s => ex η (F s)) c := by
  obtain ⟨T, hT⟩ := (h.finite (k.meet e)).exists
  replace hT (s t) (a : c s ≠ 0) (b : F s t ≠ 0) (m : η t ≠ 0) : s ∈ T := hT s a (by rw [if_pos ⟨t, b, m⟩]; simp)
  rw [pair_eq_sum T fun s a b => let ⟨t, u, v⟩ := ex_ne a; hT s t b u v, pair_eq_sum (c := PD.push F c) (T.biUnion fun s => (F s).support)
    fun t a b => let ⟨s, u, v⟩ := pair_ne b; Finset.mem_biUnion.2 ⟨s, hT s t u v a, by simpa⟩]
  have (t : List J) : η t • PD.push F c t = ∑ s ∈ T, (F s t * η t) • c s := by
    by_cases m : η t = 0
    · simp [m]
    · rw [PD.push, pair_eq_sum T fun s a b => hT s t b a m]; simp only [Finset.smul_sum, smul_smul, mul_comm]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s m => ?_
  rw [← Finset.sum_smul, ex, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun s => (F s).support) m) _ (by simp)]; rfl

theorem pair_bdry (k : IsOrientationForm Γ η) : pair η (Ch.bdry c) = pair (cob η) c := by rw [bdry_eq_push, h.pair_push k equivariant_kroneckerDelta.cob]; simp [map_cob]

theorem push_push [IsCancelSMul Γ L] {G : List J → List L →₀ ℤ} (k : Eqv Γ G) (e : Eqv Γ F) {t} (ne : t ≠ []) :
    PD.push G (PD.push F c) t = PD.push (fun s => ex G (F s)) c t := by
  rw [PD.push, h.pair_push (k.of ne) e]; simp only [PD.push, ex_apply]

theorem bdry_push [IsCancelSMul Γ J] (e : IsOp Γ F) {t} (ne : t ≠ []) : Ch.bdry (PD.push F c) t = PD.push F (Ch.bdry c) t := by
  rw [bdry_eq_push, bdry_eq_push, h.push_push equivariant_kroneckerDelta.cob e.eqv ne, h.push_push e.eqv equivariant_kroneckerDelta.cob ne]
  congr; ext1 s; exact (e.bd s).trans (by simp [map_cob])

theorem pair_htpy {η : List J → ℤ} {H : List I → List J →₀ ℤ} (k : IsOrientationForm Γ η) (e : Eqv Γ F) (e' : Eqv Γ F') (eH : Eqv Γ H)
    (b : ∀ s, bd (H s) = F s - F' s - cob H s) : pair (fun s => ex (cob η) (H s)) c =
      pair (fun s => ex η (F s)) c - pair (fun s => ex η (F' s)) c - pair (fun s => ex η (H s)) (Ch.bdry c) := by
  rw [h.pair_bdry (k.ex eH), ← h.pair_sub (k.ex e) (k.ex e'), ← h.pair_sub ((k.ex e).sub (k.ex e')) (k.ex eH).cob]
  exact pair_congr fun s _ => by simp [← ex_bd, b, map_cob]

theorem bdry_htpy [IsCancelSMul Γ J] {H : List I → List J →₀ ℤ} (e : Eqv Γ F) (e' : Eqv Γ F') (eH : Eqv Γ H) (b : ∀ s, bd (H s) = F s - F' s - cob H s)
    {t} (ne : t ≠ []) : Ch.bdry (PD.push H c) t = PD.push F c t - PD.push F' c t - PD.push H (Ch.bdry c) t := by
  rw [bdry_eq_pair, h.pair_push (of_delta ne).cob eH, h.pair_htpy (of_delta ne) e e' eH b]; simp [PD.push]

theorem bdry_sub [IsCancelSMul Γ I] (h' : Cof Γ c') {t} (ne : t ≠ []) : Ch.bdry (c - c') t = Ch.bdry c t - Ch.bdry c' t := by
  simp only [bdry_eq_pair, h.sub_pair h' (of_delta ne).cob]

theorem bdry_add [IsCancelSMul Γ I] (h' : Cof Γ c') {t} (ne : t ≠ []) : Ch.bdry (c + c') t = Ch.bdry c t + Ch.bdry c' t := by
  simp only [bdry_eq_pair, h.add_pair h' (of_delta ne).cob]

end Cof

@[simp] theorem push_kroneckerDelta : push dl c = c := funext pair_delta

theorem IsCh.pair_mv (h : IsCh ρ n c) (γ : Γ) : ρ γ (pair (fun s => η (s.map (γ • ·))) c) = pair η c := by
  rw [← PD.pair_mv (η := η) γ]
  exact ((ρ γ).toAddMonoidHom.map_finsum_of_injective (ρ.apply_bijective γ).1 _).trans (by simp [pair, h.eqv])

theorem IsCh.push (h : IsCh ρ n c) (e : Eqv Γ F) {k} (l : ∀ s t, F s t ≠ 0 → s.length = n → t.length = k) : IsCh ρ k (push F c) :=
  ⟨fun t m => let ⟨s, a, b⟩ := pair_ne m; l s t b (h.len s a), fun γ t => by rw [PD.push, ← h.pair_mv γ]; simp only [e.apply]; rfl, h.cof.push e⟩

theorem IsCh.op (h : IsCh ρ n c) (e : IsOp Γ F) : IsCh ρ n (PD.push F c) := h.push e.eqv fun s t a => (e.len s t a).trans

theorem IsCh.sub (h : IsCh ρ n c) (h' : IsCh ρ n c') : IsCh ρ n (c - c') :=
  ⟨fun t m => by_contra fun k => m (by simp [not_not.1 (mt (h.len t) k), not_not.1 (mt (h'.len t) k)]), by simp [h.eqv, h'.eqv], h.cof.sub h'.cof⟩

theorem IsCh.add (h : IsCh ρ n c) (h' : IsCh ρ n c') : IsCh ρ n (c + c') := by simpa using h.sub ((h.sub h).sub h')

theorem exists_prism {f g : I → J} (hf : ∀ (γ : Γ) x, f (γ • x) = γ • f x) (hg : ∀ (γ : Γ) x, g (γ • x) = γ • g x) : ∃ H, Eqv Γ H ∧
    (∀ s, bd (H s) = dl (s.map f) - dl (s.map g) - cob H s) ∧ ∀ s r, H s r ≠ 0 → r ⊆ s.map f ++ s.map g ∧ r.length = s.length + 1 := by
  have o := isOp_map (Γ := Γ) (f := (Prod.swap : J × J → _)) fun _ _ => rfl
  refine ⟨fun s => mp Prod.fst (ht (fun t => dl (t.map Prod.swap)) (s.map fun x => (f x, g x))), ?_, fun s => ?_, fun s r m => ?_⟩
  · simpa [mp] using (isOp_map (Γ := Γ) (f := (Prod.fst : J × J → _)) fun _ _ => rfl).eqv.comp
      (o.eqv.ht.comp (isOp_map (f := fun x => (f x, g x)) (by simp [hf, hg])).eqv)
  · rw [bd_mp, o.bd_ht]; simp [comp_def, cob_map, map_cob]
  · obtain ⟨t, a, rfl⟩ := mp_ne m
    obtain ⟨a, l⟩ := ht_ne o.len a
    refine ⟨List.forall_mem_map.2 fun y hy => ?_, by simp [l]⟩
    obtain k | ⟨u, k, -, v, e, m⟩ := a y hy
    · grind
    · obtain rfl := kroneckerDelta_ne_zero_iff.1 e
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      have := k m'
      grind

end ArtinAllFields.Ch.PD
