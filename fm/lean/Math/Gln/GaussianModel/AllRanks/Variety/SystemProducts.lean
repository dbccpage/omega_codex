import Gln.GaussianModel.AllRanks.Variety.AmbientSpace
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Existence
import Gln.GaussianModel.QuaternionForms.Rings.Action.CommutingActions

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd halves)
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {K K' F F' M N : Type} [OpField K] [OpField K'] [OpField F] [OpField F'] [AddCommGroup M] [AddCommGroup N] [Module Kᵐᵒᵖ M] [Module K'ᵐᵒᵖ N]
  {S S' T T' V : Set F} {Λ Λ' r r' : ℝ}

theorem Rk_span_eq (x : M) (Y) : Rk (Kᵐᵒᵖ ∙ x) Y = ⨅ a : {a : K // x - op a • x ∈ Y}, .ofReal ‖a.1‖ := by
  refine le_antisymm (le_iInf fun a => (Bezout.Rk_span_le (a := 1 - a.1) (by simpa [sub_smul] using a.2)).trans ?_) ?_
  · gcongr; simpa using norm_sub_norm_le 1 (1 - a.1)
  rw [Rk_span]
  refine le_iInf₂ fun a m => ?_
  obtain ⟨b, h⟩ := OpField.regular a
  refine iInf_le_of_le ⟨1 - a * b, by simpa [sub_smul, mul_smul] using Y.smul_mem _ m⟩ ?_
  rw [rank_one_sub (by rw [← mul_assoc, h]), rank_mul_quasi h]; rfl

theorem Rk_span_le_norm {x : M} {Y} {a : K} (h : x - op a • x ∈ Y) : Rk (Kᵐᵒᵖ ∙ x) Y ≤ .ofReal ‖a‖ :=
  (Rk_span_eq ..).trans_le (iInf_le_of_le ⟨a, h⟩ le_rfl)

theorem exists_of_Rk_lt {x : M} {Y} (h : Rk (Kᵐᵒᵖ ∙ x) Y < .ofReal r) : ∃ a : K, ‖a‖ < r ∧ x - op a • x ∈ Y :=
  let ⟨a, l⟩ := iInf_lt_iff.1 ((Rk_span_eq x Y).ge.trans_lt h); ⟨a, (ENNReal.ofReal_lt_ofReal_iff'.1 l).1, a.2⟩

theorem Rk_span_le_mul {ι : Type} (ψ : K →+* K') (φ : ι → M → N) (add : ∀ i x y, φ i (x + y) = φ i x + φ i y)
    (smul : ∀ i a x, φ i (op a • x) = op (ψ a) • φ i x) {A : Set N} (S : Set M) (sub : ∀ z ∈ A, ∃ i, ∃ x ∈ S, φ i x = z) {Y : Submodule Kᵐᵒᵖ M}
    {Y' : Submodule K'ᵐᵒᵖ N} (k : ∀ x ∈ Y, ∀ i, φ i x ∈ Y')
    (b : ∀ x ∈ S, ∀ a : K, Rk (span K'ᵐᵒᵖ (range (φ · (op a • x)))) Y' ≤ .ofReal r * .ofReal ‖a‖) :
    Rk (span K'ᵐᵒᵖ A) Y' ≤ .ofReal r * Rk (span Kᵐᵒᵖ S) Y := by
  let f i : M →ₛₗ[ψ.op] N := ⟨⟨φ i, add i⟩, fun a => smul i a.unop⟩
  refine (Rk.mono_left (X' := ⨆ x : S, span K'ᵐᵒᵖ (range (f · x))) (span_le.2 fun z m => ?_)).trans ?_
  · obtain ⟨i, x, m, e⟩ := sub z m; exact Submodule.mem_iSup_of_mem ⟨x, m⟩ (subset_span ⟨i, e⟩)
  have := gauge_compare (G := Rk) (G' := Rk) (Φ := fun x : S => span K'ᵐᵒᵖ (range (f · x))) (Ψ := fun x : S => Kᵐᵒᵖ ∙ x.1) (Y := Y') (Y' := Y)
    (a := 1) (b := .ofReal r) fun x t => by
    set Z := (t.sup fun x : S => span K'ᵐᵒᵖ (range (f · x))) ⊔ Y'
    have l i : (t.sup fun x => Kᵐᵒᵖ ∙ x.1) ⊔ Y ≤ Z.comap (f i) := sup_le
      (Finset.sup_le fun x m => (Submodule.span_singleton_le_iff_mem ..).2 <| Submodule.mem_sup_left <|
        Finset.le_sup (f := fun x : S => span K'ᵐᵒᵖ (range (f · x))) m (subset_span ⟨i, rfl⟩)) fun x m => Submodule.mem_sup_right (k x m i)
    have : Nonempty {a : K // x.1 - op a • x.1 ∈ (t.sup fun x => Kᵐᵒᵖ ∙ x.1) ⊔ Y} := ⟨1, by simp⟩
    rw [one_mul, Rk_span_eq, ENNReal.mul_iInf (by simp)]
    refine le_iInf fun a => le_trans ?_ ((Rk.anti_right (Y := Z) le_sup_right).trans (b x x.2 a))
    refine le_trans (Rk.mono_left (span_le.2 (range_subset_iff.2 fun i => ?_))) (Rk.sup_self ..).le
    exact Submodule.mem_sup.2 ⟨_, subset_span ⟨i, rfl⟩, _, l i a.2, by rw [map_sub]; exact add_sub_cancel ..⟩
  simpa [← Submodule.span_range_eq_iSup] using this

theorem exists_move_on (J : Site ↪ Site) (c : S.Countable) : ∃ g : 𝔖, ∀ s ∈ S, move J s = g • s :=
  have := c.to_subtype
  (exists_move_eq J (Subtype.val : S → F)).imp fun _ h s m =>
    (map_move J (fun f : S → F => f ⟨s, m⟩) (fun _ _ => rfl) Subtype.val).symm.trans (congrFun h _)

theorem move_move' (J J' : Site ↪ Site) (s : F) : move J' (move J s) = move (J.trans J') s := Act.move_move J J'

theorem smul_move {g : 𝔖} {J J' : Site ↪ Site} (h : ∀ t, g (J t) = J' t) (s : F) : g • move J s = move J' s := by
  rw [← move_eq g.toEmbedding (Nominal.lies _) fun _ _ => rfl, move_move']; congr; ext t; exact h t

theorem mem_tens {z : F} : z ∈ tens S T ↔ ∃ s ∈ S, ∃ t ∈ T, ev s * od t = z := by simp [tens, Set.mem_mul]

theorem tens_eq (S T : Set F) : tens S T = image2 (fun s t => ev s * od t) S T := ext fun _ => mem_tens

theorem tens_subset {A : Set F} : tens S T ⊆ A ↔ ∀ s ∈ S, ∀ t ∈ T, ev s * od t ∈ A := by rw [tens_eq, image2_subset_iff]

theorem mul_mem_tens {s t : F} (m : s ∈ S) (n : t ∈ T) : ev s * od t ∈ tens S T := mem_tens.2 ⟨s, m, t, n, rfl⟩

@[gcongr] theorem tens_mono (h : S ⊆ S') (k : T ⊆ T') : tens S T ⊆ tens S' T' := by unfold tens; gcongr

theorem finite_tens (h : S.Finite) (k : T.Finite) : (tens S T).Finite := (h.image _).mul (k.image _)

@[simp] theorem empty_tens : tens ∅ T = ∅ := by simp [tens]

@[simp] theorem tens_empty : tens S ∅ = ∅ := by simp [tens]

theorem one_tens : tens 1 T = od '' T := by simp [tens, singleton_one]

theorem tens_one : tens S 1 = ev '' S := by simp [tens, singleton_one]

theorem image_tens (φ : F →ₒ F') (S T : Set F) : φ '' tens S T = tens (φ '' S) (φ '' T) := by
  simp [tens_eq, image_image2, image2_image_left, image2_image_right]

theorem commute_evenEmbedding_oddEmbedding (s t : F) : Commute (ev s) (od t) := (evenEmbedding_apart_oddEmbedding s t).commute

variable [Consts K F]

theorem excess_move (J : Site ↪ Site) (s : S.Finite) (t : T.Finite) : excess K Λ (move J '' S) (move J '' T) = excess K Λ S T := by
  obtain ⟨g, h⟩ := exists_move_on J (s.union t).countable
  rw [image_congr fun s m => h s (.inl m), image_congr fun s m => h s (.inr m), excess_copy]

theorem excess_ev (s : S.Finite) (t : T.Finite) : excess K Λ (ev '' S) (ev '' T) = excess K Λ S T := excess_move _ s t

theorem excess_image_oddEmbedding (s : S.Finite) (t : T.Finite) : excess K Λ (od '' S) (od '' T) = excess K Λ S T := excess_move _ s t

theorem excess_comm (S S' T T' : Set F) : excess K Λ (tens S S') (tens T T') = excess K Λ (tens S' S) (tens T' T) := by
  let g : 𝔖 := halves.permCongr (.sumComm ..)
  have a (s : F) : g • ev s = od s := smul_move (by simp [g, even, odd]) s
  have b (s : F) : g • od s = ev s := smul_move (by simp [g, even, odd]) s
  have e (S S' : Set F) : (g • ·) '' tens S S' = tens S' S := by
    simp only [tens_eq, image_image2, smul_mul', a, b, ← (commute_evenEmbedding_oddEmbedding ..).eq]; exact image2_swap ..
  rw [← excess_copy g, e, e]

theorem exists_assoc : ∃ g : 𝔖, ∀ {F : Type} [OpField F] (s : F), g • ev (ev s) = ev s ∧ g • ev (od s) = od (ev s) ∧ g • od s = od (od s) := by
  refine ⟨halves.permCongr ((halves.symm.sumCongr 1).trans ((Equiv.sumAssoc ..).trans (Equiv.sumCongr 1 halves))), fun s => ?_⟩
  simp only [ev, od, moveHom_apply, move_move']; and_intros <;> exact smul_move (by simp [even, odd]) s

theorem excess_assoc (A B C A' B' C' : Set F) :
    excess K Λ (tens (tens A B) C) (tens (tens A' B') C') = excess K Λ (tens A (tens B C)) (tens A' (tens B' C')) := by
  obtain ⟨g, a⟩ := exists_assoc
  have e (A B C : Set F) : (g • ·) '' tens (tens A B) C = tens A (tens B C) := by
    simp only [tens_eq, image_image2]; exact image2_assoc (by simp [a, mul_assoc])
  rw [← excess_copy g, e, e]

variable (F) in
theorem exists_middle : ∃ g : 𝔖, ∀ x y z w : F, g • (ev (ev x * od y) * od (ev z * od w)) = ev (ev x * od z) * od (ev y * od w) := by
  let g : 𝔖 := halves.permCongr ((halves.sumCongr halves).permCongr (.sumSumSumComm ..))
  have a (s : F) : g • ev (ev s) = ev (ev s) ∧ g • ev (od s) = od (ev s) ∧ g • od (ev s) = ev (od s) ∧ g • od (od s) = od (od s) := by
    simp only [ev, od, moveHom_apply, move_move']; and_intros <;> exact smul_move (by simp [g, even, odd]) s
  exact ⟨g, fun x y z w => by simpa [a] using (commute_evenEmbedding_oddEmbedding (od z) (ev y)).symm.mul_mul_mul_comm _ _⟩

theorem excess_middle (A B C D A' B' C' D' : Set F) : excess K Λ (tens (tens A B) (tens C D)) (tens (tens A' B') (tens C' D')) =
    excess K Λ (tens (tens A C) (tens B D)) (tens (tens A' C') (tens B' D')) := by
  obtain ⟨g, k⟩ := exists_middle F
  have e (A B C D : Set F) : (g • ·) '' tens (tens A B) (tens C D) = tens (tens A C) (tens B D) := by
    simp only [tens_eq, image_image2]; exact image2_image2_image2_comm k
  rw [← excess_copy g, e, e]

theorem ev_mul_mem {Y : Submodule Kᵐᵒᵖ F} {v x : F} (h : ∀ s ∈ S, ev s * od v ∈ Y) (m : x ∈ span Kᵐᵒᵖ S) : ev x * od v ∈ Y :=
  span_le.2 (image_subset_iff.2 h) <| map_mem_span (ev (F := K)) ((AddMonoidHom.mulRight (od v)).comp ev.toAddMonoidHom)
    (fun a x => by simpa using (commute_evenEmbedding_oddEmbedding _ v).right_comm _) m

theorem mul_oddEmbedding_mem_of_mem_span {Y : Submodule Kᵐᵒᵖ F} {v x : F} (h : ∀ s ∈ S, ev v * od s ∈ Y) (m : x ∈ span Kᵐᵒᵖ S) : ev v * od x ∈ Y :=
  span_le.2 (image_subset_iff.2 h) <| map_mem_span (od (F := K)) ((AddMonoidHom.mulLeft (ev v)).comp od.toAddMonoidHom) (by simp [mul_assoc]) m

theorem tens_subset_span (h : S ⊆ span Kᵐᵒᵖ S') (k : T ⊆ span Kᵐᵒᵖ T') : tens S T ⊆ span Kᵐᵒᵖ (tens S' T') :=
  tens_subset.2 fun _ m _ n => ev_mul_mem (fun _ m => mul_oddEmbedding_mem_of_mem_span (fun _ n => subset_span (mul_mem_tens m n)) (k n)) (h m)

theorem Rk_tens_le_of_span {Y Z W : Submodule Kᵐᵒᵖ F} (h : ∀ x ∈ Y, ∀ v ∈ V, ev x * od v ∈ W) (k : ∀ x ∈ span Kᵐᵒᵖ S, ∀ v ∈ Z, ev x * od v ∈ W)
    (l : Rk (span Kᵐᵒᵖ V) Z ≤ .ofReal r) : Rk (span Kᵐᵒᵖ (tens S V)) W ≤ .ofReal r * Rk (span Kᵐᵒᵖ S) Y := by
  refine Rk_span_le_mul (ev (F := K)) (fun (v : V) x => ev x * od v.1) (by simp [add_mul]) (fun v a x => by simpa using (commute_evenEmbedding_oddEmbedding _ v.1).right_comm _) S
    (fun _ m => let ⟨s, m, v, n, e⟩ := mem_tens.1 m; ⟨⟨v, n⟩, s, m, e⟩) (fun x m v => h x m v v.2) fun x i a => ?_
  grw [← l, mul_comm]
  refine Rk_span_le_mul (od (F := K)) (fun (_ : Unit) v => ev (op a • x) * od v) (by simp [mul_add]) (by simp [mul_assoc]) V
    (by rintro _ ⟨v, e⟩; exact ⟨(), v, v.2, e⟩) (fun v m _ => k _ (Submodule.smul_mem _ _ (subset_span i)) v m) fun v _ b => ?_
  convert Rk_smul_le (ev a * od b) (ev x * od v) W using 3
  · simpa using (commute_evenEmbedding_oddEmbedding _ v).mul_mul_mul_comm _ _
  · simp [(evenEmbedding_apart_oddEmbedding a b).rank_mul]

theorem Rk_tens_le {Y Z W : Submodule Kᵐᵒᵖ F} (h : ∀ x ∈ Y, ∀ v ∈ V, ev x * od v ∈ W) (k : ∀ x, ∀ v ∈ Z, ev x * od v ∈ W)
    (l : Rk (span Kᵐᵒᵖ V) Z ≤ .ofReal r) : Rk (span Kᵐᵒᵖ (tens S V)) W ≤ .ofReal r * Rk (span Kᵐᵒᵖ S) Y := Rk_tens_le_of_span h (fun x _ => k x) l

theorem excess_tens_le_of {y y' : F} (p : 0 ≤ r) (p' : 0 ≤ r') (q : 0 ≤ Λ') (h : Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y) ≤ .ofReal (Λ * r))
    (k : Rk (span Kᵐᵒᵖ V) (ideal K y') ≤ .ofReal (Λ' * r')) : excess K (Λ * Λ') (tens S V) (tens T V) ≤ r * r' + (‖y‖ + ‖y'‖) := by
  obtain ⟨z, a, b, n⟩ := exists_ideal_sup K (ev y) (od y')
  refine (excess_le (y := z) (mul_nonneg p p') ((Rk_tens_le (Y := span Kᵐᵒᵖ T ⊔ ideal K y) (fun x m v n => ?_) (fun x v m => ?_) k).trans ?_)).trans
    (by simpa using n)
  · obtain ⟨s, i, t, j, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, add_mul]
    exact Submodule.add_mem_sup (ev_mul_mem (fun _ m => subset_span (mul_mem_tens m n)) i) (a ((map_dvd ev j).mul_right _))
  · exact Submodule.mem_sup_right (b ((commute_evenEmbedding_oddEmbedding x v).eq ▸ (map_dvd od m).mul_right _))
  · grw [h, ← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem excess_tens_le (q : 0 ≤ Λ') (S T V : Set F) : excess K (Λ * Λ') (tens S V) (tens T V) ≤ excess K Λ S T + excess K Λ' V ∅ := by
  refine sub_le_iff_le_add.1 (le_excess fun y r p e => sub_le_comm.1 (le_excess fun y' r' p' e' => ?_))
  have := excess_tens_le_of p p' q e (by simpa using e')
  have := excess_le_one (K := K) (Λ := Λ * Λ') (S := tens S V) (T := tens T V)
  obtain l | l := le_total r 1 <;> nlinarith [norm_nonneg y, norm_nonneg y']

theorem excess_tens_le' (q : 0 ≤ Λ') (S T V : Set F) : excess K (Λ' * Λ) (tens V S) (tens V T) ≤ excess K Λ S T + excess K Λ' V ∅ := by
  rw [excess_comm, mul_comm]; exact excess_tens_le q ..

variable [Serves K F]

variable (K) in
theorem exists_sample (h : S.Finite) : ∃ z ∈ span Kᵐᵒᵖ S, ∀ s ∈ S, z ∣ s := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ _ h =>
    obtain ⟨z, m, d⟩ := h
    obtain ⟨γ, g⟩ := (Serves.out (K := K)).exists_generic (toFinite {a, z}).countable
    exact ⟨a + op γ • z, add_mem (subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.span_mono (by simp) m)),
      forall_mem_insert.2 ⟨g.row.1, fun s m => g.row.2.trans (d s m)⟩⟩

variable (K) in
theorem exists_rank_mul_const (a b : F) : ∃ γ, ‖a * emb K F γ * b‖ = min ‖a‖ ‖b‖ :=
  ((Serves.out (K := K)).exists_generic (toFinite {a, b}).countable).imp fun _ g => g.rank_mul

variable (K) in
theorem exists_isUnit_add (z : F) : ∃ c, ‖c‖ ≤ 1 - ‖z‖ ∧ IsUnit (z + emb K F c) := by
  obtain ⟨w, h⟩ := OpField.regular z
  have p : ‖1 - z * w‖ = 1 - ‖z‖ := by rw [rank_one_sub (by rw [← mul_assoc, h]), rank_mul_quasi h]
  have q : ‖1 - w * z‖ = 1 - ‖z‖ := by rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc z, h]), rank_quasi_mul h]
  obtain ⟨e, -, n⟩ := exists_idempotent K (r := 1 - ‖z‖) (by simp [GaussianFoundations.Laurent.rank_le_one]) (by simp)
  obtain ⟨γ, a⟩ := exists_rank_mul_const K (1 - z * w) (emb K F e)
  obtain ⟨δ, b⟩ := exists_rank_mul_const K ((1 - z * w) * emb K F γ * emb K F e) (1 - w * z)
  have l := (rank_mul_le_mid γ e δ).trans_eq n
  refine ⟨_, l, ?_⟩
  replace b : ‖(1 - z * w) * emb K F (γ * e * δ) * (1 - w * z)‖ = 1 - ‖z‖ := by simpa [a, p, q, n, ← mul_assoc] using b
  rw [← (emb K F).rank_map] at l
  generalize emb K F (γ * e * δ) = c at *
  obtain ⟨u, k⟩ := OpField.regular (z + c)
  suffices ∀ x, (z + c) * x = 0 → x = 0 from isUnit_iff_rank.2 <| (GaussianFoundations.Laurent.rank_le_one _).antisymm <| by
    simpa [← sub_eq_zero.1 (this (1 - u * (z + c)) (by simp [mul_sub, ← mul_assoc, k]))] using rank_mul_le_right u (z + c)
  intro x e
  have i : c * x = 0 := norm_le_zero_iff.1 <| by
    have f := rank_frobenius (1 - z * w) c x
    rw [show (1 - z * w) * c * x = 0 by linear_combination (norm := noncomm_ring) (1 - z * w) * e + h * x, norm_zero] at f
    linarith [rank_mul_le_left ((1 - z * w) * c) (1 - w * z)]
  have j : (1 - w * z) * x = x := by linear_combination (norm := noncomm_ring) w * i - w * e
  have f := rank_frobenius ((1 - z * w) * c) (1 - w * z) x
  rw [b, q, mul_assoc _ _ x, j, mul_assoc, i] at f
  simpa using f

end Grand.Variety
