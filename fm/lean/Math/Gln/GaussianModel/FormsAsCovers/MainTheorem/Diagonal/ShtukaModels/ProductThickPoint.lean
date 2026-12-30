import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibreTorusProduct

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {k F₀ L F ι I : Type} [OpField k] [OpField F₀] [OpField L] [OpField F] [Consts k F₀] [Consts L F] [Countable I] {δ C μ : ℝ} {A B : Set F}

def tensAll (T : ι → Set F) (l : List ι) : Set F := l.foldr (fun i A => tens A (T i)) 1

theorem finite_tensAll {T : ι → Set F} (h : ∀ i, (T i).Finite) : ∀ l, (tensAll T l).Finite | [] => finite_one | _ :: l => finite_tens (finite_tensAll h l) (h _)

theorem image_tensAll (φ : F₀ →ₒ F) (T : ι → Set F₀) : ∀ l, φ '' tensAll T l = tensAll (φ '' T ·) l
  | [] => by simp [tensAll, singleton_one]
  | _ :: l => (image_tens ..).trans (congrArg (tens · _) (image_tensAll φ T l))

theorem excess_finset (S : Finset F) (pos : 0 < μ) : excess L μ (S : Set F) ∅ ≤ S.card / μ := by
  refine (excess_le_close (δ := 0) ⟨S.card.cast_nonneg, 0, by simp, ?_⟩ pos).trans_eq (add_zero _)
  rw [Submodule.span_eq_iSup_of_singleton_spans, Finset.iSup_coe, ← Finset.sup_eq_iSup]
  exact (Rk.finsetSup_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun _ _ => Rk_span_le_norm (a := (1 : L)) (by simp)).trans (by simp))

theorem excess_tens₂ (z : 0 ≤ μ) (A B A' B' : Set F) : excess L (C * μ) (tens (tens A B) (tens A' B')) ∅ ≤ excess L C (tens A A') ∅ + excess L μ (tens B B') ∅ := by
  simpa using (excess_middle (K := L) (Λ := C * μ) A B A' B' ∅ ∅ ∅ ∅).trans_le (by simpa using excess_tens_le (K := L) (Λ := C) z (tens A A') ∅ (tens B B'))

variable (L F) in
structure Rep where
  R : Type
  [field : OpField R]
  (e c : F →+* R)
  same (a : L) : e (emb L F a) = c (emb L F a)
  lies {T : Set Site} : T.Countable → ∃ S : Set Site, S.Countable ∧ ∀ t, Lies Sᶜ t → Lies Tᶜ (c t)

attribute [instance] Rep.field

theorem Rep.fresh (P : Rep L F) : IsFresh P.c := fun x => let ⟨_, n, l⟩ := exists_lies x
  (P.lies n).imp fun _ => .imp_right fun k t o => (k t o).apart l disjoint_compl_left

theorem Rep.commute [Serves L F] (P : Rep L F) {s t : F} : t ⫫ s → Commute (P.c t) (P.e s) := P.fresh.commute P.same

namespace Product

variable (T : Product k F₀ L F ι) {ν : ℕ} {Q : Set F}

structure IsBox (ν : ℕ) (Q : Set F) : Prop where
  pos : 0 < ν
  out : ∃ (S : Finset T.E) (v : T.E → F), S.card = ν ∧ ∀ φ ∈ S, IsUnit (v φ) ∧ T.Δ (v φ) = .diag late (v φ) ∧ T.z φ * v φ ∈ Q

abbrev twist (P : Rep L F) : Rep L F := ⟨_, (termMap late P.e).comp T.Δ.toRingHom, (UltraPower.diag late).toRingHom.comp P.c, by simp [T.Δ_base, P.same],
  fun n => by simpa using P.lies n⟩

theorem rank_le_chi {R E : Type} [OpField R] [AddCommGroup E] [Module ℚ E] [Countable E] (rat : ℚ →+* R) {S : Finset E} (w : S → R) {a : R}
    (h : ∀ y, (∀ φ, w φ * y = 0) → a * y = 0) : ‖a‖ / S.card ≤ ‖UltraPower.mk late fun ω => ∑ φ : S, rat (Line.chi ω φ.1) * w φ‖ := by
  classical
  let _ : Algebra ℚ R := rat.toAlgebra' fun q _ => (Apart.of_fixed fun g => RingHom.congr_fun (Subsingleton.elim ((MulSemiringAction.toRingHom 𝔖 R g).comp rat) rat) q).commute
  let _ : Consts R R := ⟨.id R⟩
  rw [Subsingleton.elim rat (Line.rat R R)]
  refine le_of_forall_gt_imp_ge_of_dense fun r small => ?_
  obtain ⟨β, low, card, zero⟩ := Line.exists_points R R S ((UltraPower.tendsto_rank ..).eventually_le_const small)
  obtain ⟨y, fix, n⟩ := exists_fix_all β fun ω => ∑ φ : S, Line.rat R R (Line.chi ω φ.1) * w φ
  have := h (y - 1) fun φ => by
    simpa [Pi.single_apply] using zero id (w · * (y - 1)) (fun ω m => by simpa [mul_sub, ← mul_assoc, Finset.sum_mul] using sub_eq_zero.2 (fix ω m)) (Pi.single φ 1)
  rw [mul_sub_one, sub_eq_zero] at this
  have r0 := (norm_nonneg _).trans small.le
  exact div_le_of_le_mul₀ (by simp) r0 (by grw [← this, rank_mul_le_right, n, Finset.sum_le_card_nsmul _ _ _ low, nsmul_eq_mul, card, mul_comm])

variable {T} in
theorem IsBox.isThick [Serves L F] {P : Rep L F} (fixed : ∀ s ∈ A, T.Δ s = .diag late s) :
    T.IsBox ν Q → IsThick L P.e P.c δ C μ A → IsThick L (T.twist P).e (T.twist P).c δ C (ν * μ) (tens Q A) := by
  rintro ⟨pos, S, v, rfl, h⟩ ⟨n, p, idem, rank, le, z, m, fills⟩
  obtain ⟨π, full⟩ := Mx.exists_packing S (corner_spec (K := L) (n := S.card)).1 (by rw [Fintype.card_coe, rank_corner pos])
  replace full : ∑ i, π.inj i * π.proj i = 1 := full (by rw [Fintype.card_coe, rank_corner pos])
  rw [← one_mul C]
  refine isThick_of_mul (z := ∑ φ : S, ev (T.z φ * v φ) * emb L F (od (π.proj φ))) (T.twist P).same corner_spec.1 idem (rank_corner pos) rank (by simp) le
    (sum_mem fun φ _ => ?_) m fun a => ?_
  · convert Submodule.smul_mem _ (MulOpposite.op (od (π.proj φ))) (subset_span (mul_mem_tens (h φ φ.2).2.2 (mem_singleton (emb L F (corner L S.card))))) using 1
    nth_rw 1 [← π.mul_proj φ]; simp [mul_assoc, -Mx.Packing.mul_proj]
  let f := P.e.comp ((emb L F).toRingHom.comp (ev.comp od))
  refine le_trans ?_ ((rank_le_chi (P.e.comp T.rat) (a := P.e (od z) * P.c a) (fun φ : S => P.e (ev (ev (v φ))) * (f (π.proj φ) * (P.e (od z) * P.c a))) fun y k => ?_).trans_eq ?_)
  · grw [← show _ ≤ ‖P.e (od z) * P.c a‖ from fills.copy P.same _ a, corner_spec.2]; exact le_of_eq (by ring)
  · replace k (φ : S) : f (π.proj φ) * (P.e (od z) * P.c a * y) = 0 := ((((h φ φ.2).1.map ev).map ev).map P.e).mul_right_eq_zero.1 (by simpa only [mul_assoc] using k φ)
    rw [← one_mul (_ * y), ← f.map_one, ← full, map_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun φ _ => by rw [map_mul, mul_assoc, k, mul_zero]
  rw [← Finset.sum_fn, map_sum, map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun φ _ => (map_mul (UltraPower.mk late) _ fun _ => _).trans ?_)
  have fix : T.Δ (ev (ev (v φ))) = .diag late (ev (ev (v φ))) := by simp [(h φ φ.2).2.1]
  have same : T.Δ (od z) = .diag late (od z) := (hom_move ..).trans ((congrArg od (Submodule.span_induction (p := fun z _ => T.Δ z = .diag late z)
    (tens_subset.2 fun s i _ (e : _ = _) => show T.Δ _ = _ by simp [e, T.Δ_base, fixed s i]) (by simp) (by simp +contextual) (by simp +contextual [T.Δ_base]) m)).trans (hom_move ..).symm)
  simp only [map_mul, show ev (T.z φ) = T.z φ from T.scalar _ _, show ∀ a, ev (emb L F a) = emb L F (ev a) by simp, RingHom.comp_apply, OpHom.coe_toRingHom, fix, same,
    T.Δ_base, T.Δ_scalar, termMap_diag, termMap_mk, UltraPower.mk_const, mul_assoc, f]

theorem exists_legs (i) : ∃ j : k →ₒ L, ∀ a, emb L F (j a) = T.f i (emb k F₀ a) := exists_lift _ ((T.f i).comp (emb k F₀)) (T.legs i)

variable {U : Ultrafilter I} {J : Site ↪ Site} {e : F₀ →+* UltraPower F₀ U}

theorem isThick_image {i} {Θ : F →+* UltraPower F U} (eq : ∀ s, Θ (T.f i s) = .map U (T.f i) (e s)) {A}
    (h : IsThick k e ((UltraPower.diag U).toRingHom.comp (moveHom J)) δ C μ A) : IsThick L Θ ((UltraPower.diag U).toRingHom.comp (moveHom J)) δ C μ (T.f i '' A) := by
  obtain ⟨⟨j, const⟩, n, p, idem, rank, le, z, m, h⟩ := And.intro (T.exists_legs i) h
  refine ⟨n, j p, by rw [← map_mul, idem], by simpa, le, T.f i z,
    by simpa [image_tens, const] using map_mem_span j.toRingHom (T.f i).toRingHom.toAddMonoidHom (by simp [const]) m, fun a => ?_⟩
  obtain ⟨s, k⟩ := UltraPower.mk_surjective U (e z)
  obtain ⟨S, -, c, l⟩ := (lies_pi.2 (Nominal.lies <| s ·)).exists_countable
  let _ : Consts F₀ F := ⟨T.f i⟩
  obtain ⟨b, W, -, d, rank, le⟩ := exists_shadow_on (T.f i) J a c
  have := le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank U (s * fun _ => move J b)) (UltraPower.tendsto_rank U ((T.f i <| s ·) * fun _ => move J a))
    fun n => le _ ((l.apply n).mono d.subset_compl_right)
  rw [map_mul, map_mul] at this
  rw [j.rank_map, ← rank]
  exact (h b).trans (by simpa [eq, ← k] using this)

variable (𝓕 : Filter (Set F)) (𝓣 : Filter (Set F₀))

def HasRays (P : Rep L F) (l : List ι) : Prop := ∀ δ > 0, ∀ V ∈ 𝓕, ∃ C > 0, ∃ S ∈ 𝓣, ∀ N : ι → Set F₀, (∀ i, N i ∈ S) → ∃ A ∈ V, ∃ μ > 0,
  (∀ s ∈ A, T.Δ s = .diag late s) ∧ (∀ i ∉ l, A ⊆ field (T.rest i)) ∧ IsThick L P.e P.c δ C μ A ∧ excess L (C * μ) (tens (tensAll (fun i => T.f i '' N i) l) A) ∅ ≤ δ

variable {𝓕 𝓣}

theorem exists_rep [Serves L F] (am : IsAmenable k F₀) (const : ∀ x, e (emb k F₀ x) = .diag U (move J (emb k F₀ x)))
    (one : ∀ V ∈ 𝓕, 1 ∈ V) (mul : ∀ V ∈ 𝓕, ∃ W ∈ 𝓕, ∀ A ∈ W, ∀ B ∈ W, tens A B ∈ V) (rays : ∀ i, ∀ δ > 0, ∀ V ∈ 𝓕, ∃ C > 0, ∀ᶠ N in 𝓣, ∃ A, ∃ μ > 0, T.f i '' A ∈ V ∧
      IsThick k e ((UltraPower.diag U).toRingHom.comp (moveHom J)) δ C μ A ∧ excess k (C * μ) (tens N A) ∅ ≤ δ) {l : List ι} (nodup : l.Nodup) :
    ∃ P : Rep L F, T.HasRays 𝓕 𝓣 P l ∧ (∀ i ∉ l, ∀ s, P.e (T.f i s) = P.c (T.f i s)) ∧ ∀ i ∈ l, ∃ (χ : UltraPower F₀ U →+* P.R) (J' : Site ↪ Site),
      ∀ s, P.e (T.f i s) = χ (e (move J' s)) ∧ P.c (T.f i s) = χ (.diag U (move J (move J' s))) := by
  induction nodup with
  | nil =>
    refine ⟨⟨F, .id F, .id F, fun _ => rfl, fun n => ⟨_, n, fun _ => id⟩⟩, fun δ q V v => ⟨max 1 δ⁻¹, by positivity, _, univ_mem, fun _ _ =>
      ⟨1, one V v, 1, one_pos, by simp, by simp, ⟨1, 1, mul_one _, by simp, by simp, 1, subset_span (by simp [tens]), by simp [Fills, q.le]⟩, ?_⟩⟩, by simp, by simp⟩
    simpa [tensAll, tens] using (excess_finset (L := L) (μ := max 1 δ⁻¹) ({1} : Finset F) (by positivity)).trans (show _ ≤ δ by grw [← le_max_right]; simp)
  | @cons i l new _ ih =>
  obtain ⟨⟨P, grow, rest, old⟩, Θ, eq, fix⟩ := And.intro ih (T.exists_extension am i e const)
  replace new : i ∉ l := fun m => new i m rfl
  have base (a) := fix _ (subset_field _ (T.base_mem i a))
  have other {j} (h : j ≠ i) (s) := fix _ (subset_field _ (T.factor_mem h s))
  have agree (s) : termMap U P.e (Θ (T.f i s)) = termMap U P.c (Θ (T.f i s)) := by obtain ⟨a, h⟩ := UltraPower.mk_surjective U (e s); simp [eq, ← h, rest i new]
  refine ⟨⟨_, (termMap U P.e).comp Θ, (UltraPower.diag U).toRingHom.comp (P.c.comp (moveHom J)), by simp [base, ← hom_move, P.same], fun n => ?_⟩, fun δ q V v => ?_,
    fun j h s => by simp [other (List.ne_of_not_mem_cons h), ← hom_move, rest j (by grind)], List.forall_mem_cons.2 ⟨?_, fun j m => ?_⟩⟩
  · obtain ⟨S, n, h⟩ := P.lies n
    exact ⟨_, n.preimage J.injective, fun t o => (UltraPower.diag U).lies_iff.2 (h _ ((lies_move J o).mono (image_subset_iff.2 le_rfl)))⟩
  · obtain ⟨V', v, mul⟩ := mul V v
    obtain ⟨C, C0, S, s, grow⟩ := grow _ (half_pos q) V' v
    obtain ⟨ε, z, small⟩ := exists_pos_mul_lt (half_pos q) (C + 1)
    obtain ⟨C', C1, rays⟩ := rays i ε z V' v
    refine ⟨C * C', by positivity, _, inter_mem s rays, fun N n => ?_⟩
    obtain ⟨⟨A, a, μ, μ0, fixed, sub, h, few⟩, B, μ', μ1, b, thick, few'⟩ := And.intro (grow N (n · |>.1)) (n i).2
    obtain ⟨j, legs⟩ := T.exists_legs i
    refine ⟨_, mul _ a _ b, μ * μ', by positivity, fun _ m => by obtain ⟨s, i, _, ⟨t, -, rfl⟩, rfl⟩ := mem_tens.1 m; simp [fixed s i, T.Δ_factor],
      fun j o => tens_subset.2 fun s a => forall_mem_image.2 fun t _ =>
      mul_mem (copy_mem_field (T.copy_mem j) _ (sub j (List.not_mem_of_not_mem_cons o) a))
        (subset_field _ (T.copy_mem j _ _ (T.factor_mem (List.ne_of_not_mem_cons o).symm t))), .symm ⟨?_, ?_⟩⟩
    · have := (excess_image_le j.toRingHom (T.f i).toRingHom (legs · |>.symm) ..).trans few'
      rw [OpHom.coe_toRingHom, image_tens, image_empty] at this
      rw [mul_mul_mul_comm]; exact (excess_tens₂ (mul_pos C1 μ1).le (tensAll _ l) ..).trans (by nlinarith)
    exact (h.tens P.same (T.isThick_image eq thick) μ0 μ1 z.le base
      (fun s m => fix _ (copy_mem_field (T.copy_mem i) _ (copy_mem_field (T.copy_mem i) _ (sub i new m))))
      (forall_mem_image.2 fun s _ => by simpa using agree (od (ev s)))).mono (by linarith)
  · exact ⟨(termMap U P.c).comp (UltraPower.map U (T.f i)).toRingHom, .refl _, fun s => by
      rw [move_eq_self (.refl _) (Nominal.lies s) fun _ _ => rfl]; exact ⟨(agree s).trans (congrArg _ (eq s)), by simp [hom_move (T.f i)]⟩⟩
  obtain ⟨χ, J', h⟩ := old j m
  exact ⟨(UltraPower.diag U).toRingHom.comp χ, J.trans J', fun s => by simp [other (show j ≠ i by grind), ← hom_move (T.f j), h, ← move_move']⟩

end Product
end FormsAsCovers.Summit.Diagonal.True
