import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

variable {K L F ι : Type} [OpField K] [OpField L] [OpField F] [Consts K F] [Consts L F] {A A' B B' C : Set F} {q g y z : F} {ε δ r r' Λ : ℝ}

theorem exists_standard (a : A.Finite) (b : B.Finite) (h : ∀ s ∈ A, ∀ t ∈ B, s ⫫ t) : ∃ γ : 𝔖, (∀ s ∈ A, γ • s = ev s) ∧ ∀ t ∈ B, γ • t = od t := by
  have := a.to_subtype
  have := b.to_subtype
  obtain ⟨⟨g, e⟩, k, o⟩ := And.intro (exists_move_on even a.countable) (exists_move_on odd b.countable)
  have ap {x : A → F} {y : B → F} (h : ∀ i j, x i ⫫ y j) : x ⫫ y := pi_apart.2 fun i => (pi_apart.2 fun j => (h i j).symm).symm
  obtain ⟨γ, u, v⟩ := (ap (x := (·.1)) (y := (·.1)) fun i j => h _ i.2 _ j.2).exists_glue (g := g) (h := k)
    (ap fun i j => by simp only [Pi.smul_apply, ← e _ i.2, ← o _ j.2]; exact evenEmbedding_apart_oddEmbedding ..)
  exact ⟨γ, fun s m => (congrFun u ⟨s, m⟩).trans (e s m).symm, fun s m => (congrFun v ⟨s, m⟩).trans (o s m).symm⟩

theorem exists_halves (g k : 𝔖) : ∃ γ : 𝔖, ∀ s : F, γ • ev s = ev (g • s) ∧ γ • od s = od (k • s) := by
  have this (g : 𝔖) (s : F) : g • s = move g.toEmbedding s := (move_eq _ (Nominal.lies s) fun _ _ => rfl).symm
  refine ⟨TestsBoundedBy.halves.permCongr (g.sumCongr k), fun s => ?_⟩
  rw [this g, this k]
  exact ⟨(smul_move (by simp [even]) s).trans (move_move' ..).symm, (smul_move (by simp [odd]) s).trans (move_move' ..).symm⟩

theorem od_mem_span_image (m : z ∈ span Kᵐᵒᵖ A) : od z ∈ span Kᵐᵒᵖ (od '' A) :=
  map_mem_span (od : K →+* K) (od : F →+* F).toAddMonoidHom (fun a x => show od (x * emb K F a) = od x * emb K F (od a) by simp) m

theorem span_lmul (l : F) (A : Set F) : span Kᵐᵒᵖ ((l * ·) '' A) = (span Kᵐᵒᵖ A).map (lmul K l) := (Submodule.map_span (lmul K l) A).symm

theorem mul_mem_span (l : F) (m : z ∈ span Kᵐᵒᵖ A) : l * z ∈ span Kᵐᵒᵖ ((l * ·) '' A) := span_lmul (K := K) l A ▸ ⟨z, m, rfl⟩

theorem map_ideal (l y : F) : (ideal K y).map (lmul K l) = ideal K (l * y) :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => mul_dvd_mul_left l m) fun _ ⟨w, e⟩ => ⟨y * w, dvd_mul_right .., by simp [e, mul_assoc]⟩

theorem mem_share {Y : Submodule Kᵐᵒᵖ F} : z ∈ Y ⊔ ideal K y ↔ ∃ b ∈ Y, y ∣ z - b :=
  ⟨fun m => let ⟨b, i, _, d, e⟩ := mem_sup.1 m; ⟨b, i, by simpa [← e]⟩, fun ⟨b, i, d⟩ => mem_sup.2 ⟨b, i, _, d, add_sub_cancel ..⟩⟩

theorem Rk_ne_top (f : A.Finite) (Y) : Rk (span Kᵐᵒᵖ A) Y ≠ ∞ := QuaternionForms.Rk_ne_top (Submodule.fg_span f) Y

theorem exists_absorb (f : A.Finite) {Y} (h : Rk (span Kᵐᵒᵖ A) Y < .ofReal ε) : ∃ y : F, ‖y‖ < ε ∧ span Kᵐᵒᵖ A ≤ Y ⊔ ideal K y := by
  induction A, f using Finite.induction_on generalizing Y ε with
  | empty => exact ⟨0, by simpa using h, by simp⟩
  | @insert x A _ f ih =>
    rw [Submodule.span_insert, Rk.sup_left, ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.add_ne_top.2 ⟨Rk_ne_top (finite_singleton x) _, Rk_ne_top f _⟩),
      ENNReal.toReal_add (Rk_ne_top (finite_singleton x) _) (Rk_ne_top f _)] at h
    obtain ⟨a, l, m⟩ := exists_of_Rk_lt ((ENNReal.lt_ofReal_iff_toReal_lt (Rk_ne_top (finite_singleton x) Y)).2 (lt_sub_iff_add_lt.2 h))
    obtain ⟨y, k, le⟩ := ih ((ENNReal.lt_ofReal_iff_toReal_lt (Rk_ne_top f _)).2 (lt_sub_comm.1 l))
    obtain ⟨w, u, v, n⟩ := exists_ideal_sup K (x * emb K F a) y
    have i : Kᵐᵒᵖ ∙ x ≤ Y ⊔ ideal K w := (Submodule.span_singleton_le_iff_mem ..).2 (mem_share.2 ⟨_, m, u (by simp)⟩)
    exact ⟨w, by linarith [rank_mul_le_right x (emb K F a), (emb K F).rank_map a],
      (Submodule.span_insert ..).trans_le (sup_le i (le.trans (sup_le (sup_le i le_sup_left) (le_sup_of_le_right v))))⟩

structure Ann (q g : F) : Prop where
  zero : q * g = 0
  one : ∃ a b, a * q + g * b = 1

theorem exists_ann (g : F) : ∃ q, Ann q g := let ⟨b, e⟩ := OpField.regular g; ⟨1 - g * b, by simp [sub_mul, e], 1, b, by simp⟩

theorem exists_ker (q : F) : ∃ g, Ann q g := let ⟨a, e⟩ := OpField.regular q; ⟨1 - a * q, by simp [mul_sub, ← mul_assoc, e], a, 1, by simp⟩

namespace Ann

theorem iff (h : Ann q g) : q * z = 0 ↔ g ∣ z :=
  ⟨fun e => let ⟨a, b, o⟩ := h.one; ⟨b * z, by simpa [add_mul, mul_assoc, e] using congr($o.symm * z)⟩, fun ⟨_, e⟩ => by simp [e, ← mul_assoc, h.zero]⟩

theorem ker (h : Ann q g) : (lmul K q).ker = ideal K g := Submodule.ext fun _ => h.iff

theorem norm (h : Ann q g) : ‖q‖ + ‖g‖ = 1 := le_antisymm (by simpa [h.zero] using rank_sylvester q g) <| by
  obtain ⟨a, b, o⟩ := h.one
  exact (norm_one (α := F) ▸ o ▸ norm_add_le ..).trans (add_le_add (rank_mul_le_right a q) (rank_mul_le_left g b))

theorem map {G : Type} [OpField G] (h : Ann q g) (φ : F →+* G) : Ann (φ q) (φ g) :=
  ⟨by simpa using congrArg φ h.zero, let ⟨a, b, o⟩ := h.one; ⟨φ a, φ b, by simpa using congrArg φ o⟩⟩

theorem Rk_eq (h : Ann q g) (A : Set F) (y : F) : Rk (span Kᵐᵒᵖ ((q * ·) '' A)) (ideal K (q * y)) = Rk (span Kᵐᵒᵖ A) (ideal K y ⊔ ideal K g) := by
  rw [span_lmul, ← map_ideal, Rk.map_map, h.ker]

theorem norm_mul (h : Ann q g) (d : y ∣ g) : ‖q * y‖ = ‖y‖ - ‖g‖ := by
  obtain ⟨w, e⟩ := d
  have := rank_frobenius q y w
  rw [mul_assoc, ← e, h.zero, norm_zero] at this
  linarith [rank_sylvester q y, h.norm]

end Ann

variable (K) in
theorem exists_comap (q y : F) : ∃ w : F, ‖w‖ ≤ ‖y‖ ∧ (ideal K y).comap (lmul K q) ≤ ideal K w ⊔ (lmul K q).ker :=
  let ⟨a, e⟩ := OpField.regular q
  ⟨a * y, rank_mul_le_right .., fun z m => mem_sup.2 ⟨a * (q * z), mul_dvd_mul_left a m, z - a * (q * z), by simp [mul_sub, ← mul_assoc, e], add_sub_cancel ..⟩⟩

theorem le_Rk_mul_image_of_excess (p : 0 < Λ) (h : 1 - ε ≤ excess K Λ A ∅) (q y : F) : .ofReal (Λ * (‖q‖ - ‖y‖ - ε)) ≤ Rk (span Kᵐᵒᵖ ((q * ·) '' A)) (ideal K y) := by
  obtain ⟨l, a⟩ := exists_ann y
  obtain ⟨g, b⟩ := exists_ker (l * q)
  rw [span_lmul, Rk.map_left, show (ideal K y).comap (lmul K q) = ideal K g from Submodule.ext fun _ => by simp [← a.iff, ← b.iff, mul_assoc]]
  rcases eq_or_ne (Rk (span Kᵐᵒᵖ A) (ideal K g)) ∞ with e | fin
  · exact e ▸ le_top
  have := h.trans (excess_le (y := g) (r := (Rk (span Kᵐᵒᵖ A) (ideal K g)).toReal / Λ) (by positivity) (by simp [mul_div_cancel₀ _ p.ne', fin]))
  exact ENNReal.ofReal_le_of_le_toReal ((le_div_iff₀' p).1 (by linarith [rank_sylvester l q, a.norm, b.norm]))

variable (K) in
theorem exists_double [Serves K F] {σ : F} (h : 1 / 2 ≤ ‖σ‖) : ∃ a b, IsUnit (σ + emb K F a * σ * emb K F b) := by
  obtain ⟨⟨q, i⟩, g, j⟩ := And.intro (exists_ann σ) (exists_ker σ)
  obtain ⟨e, -, n⟩ := exists_idempotent K (norm_nonneg q) (rank_le_one q)
  obtain ⟨a, ha⟩ := exists_rank_mul_const K q (emb K F e)
  obtain ⟨b, hb⟩ := exists_rank_mul_const K (q * emb K F a * emb K F e) σ
  obtain ⟨c, hc⟩ := exists_rank_mul_const K (q * emb K F a * emb K F e * emb K F b * σ) g
  rw [hb, ha, OpHom.rank_map, n, min_self, min_eq_left (a := ‖q‖) (by linarith [i.norm]), min_eq_left (by linarith [i.norm, j.norm])] at hc
  refine ⟨a * e * b, c, ?_⟩
  have small : ‖emb K F (a * e * b) * σ * emb K F c‖ ≤ ‖q‖ := by grw [rank_mul_le_left, rank_mul_le_left, OpHom.rank_map, rank_mul_le_mid, n]
  replace hc : ‖q * (emb K F (a * e * b) * σ * emb K F c) * g‖ = ‖q‖ := by simpa only [map_mul, mul_assoc] using hc
  generalize emb K F (a * e * b) * σ * emb K F c = τ at small hc
  obtain ⟨w, k⟩ := exists_ker (σ + τ)
  have u : q * τ * w = 0 := by simpa [← mul_assoc, mul_add, i.zero] using congr(q * $k.zero)
  replace u : τ * w = 0 := norm_le_zero_iff.1 (by have := rank_frobenius q τ w; rw [u, norm_zero] at this; linarith [rank_mul_le_left (q * τ) g])
  obtain ⟨v, rfl⟩ := j.iff.1 (show σ * w = 0 by simpa [add_mul, u] using k.zero)
  have := rank_frobenius τ g v
  rw [mul_assoc, u, norm_zero] at this
  rw [mul_assoc] at hc
  exact isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by linarith [rank_mul_le_right q (τ * g), i.norm, j.norm, k.norm]))

variable (K) in
def HasFewFunctions (δ r : ℝ) (A : Set F) : Prop := 0 ≤ r ∧ ∃ y : F, ‖y‖ ≤ δ ∧ Rk (span Kᵐᵒᵖ A) (ideal K y) ≤ .ofReal r

variable (K) in
def Under (ε : ℝ) (A B : Set F) : Prop := ∃ (l y : F) (γ : 𝔖), ‖y‖ ≤ ε ∧ ∀ a ∈ A, ∃ b ∈ span Kᵐᵒᵖ B, y ∣ a - l * γ • b

namespace Under

theorem of (l : F) (γ : 𝔖) (h : ∀ a ∈ A, ∃ b ∈ span Kᵐᵒᵖ B, l * γ • b = a) : Under K 0 A B :=
  ⟨l, 0, γ, by simp, fun a m => (h a m).imp fun _ k => ⟨k.1, by simp [k.2]⟩⟩

theorem of_span (h : A ⊆ span Kᵐᵒᵖ B) : Under K 0 A B := of 1 1 fun a m => ⟨a, h m, by simp⟩

theorem of_subset (h : A ⊆ B) : Under K 0 A B := of_span (h.trans subset_span)

theorem of_share (h : ∀ a ∈ A, a ∈ span Kᵐᵒᵖ B ⊔ ideal K y) : Under K ‖y‖ A B := ⟨1, y, 1, le_rfl, by simpa [mem_share] using h⟩

theorem weaken (h : Under K ε A B) (l : ε ≤ δ) : Under K δ A B := let ⟨a, y, γ, n, h⟩ := h; ⟨a, y, γ, n.trans l, h⟩

theorem trans : Under K ε A B → Under K δ B C → Under K (ε + δ) A C := fun ⟨l, y, γ, n, h⟩ ⟨l', y', γ', n', k⟩ => by
  obtain ⟨w, u, v, s⟩ := exists_ideal_sup K y (l * γ • y')
  refine ⟨l * γ • l', w, γ * γ', by grw [s, rank_mul_le_right, rank_smul, n, n'], fun a m => ?_⟩
  obtain ⟨b, m, d⟩ := h a m
  obtain ⟨c, m, e⟩ : ∃ c ∈ span Kᵐᵒᵖ C, y' ∣ b - l' * γ' • c := by
    refine Submodule.span_induction k ⟨0, by simp⟩ (fun _ _ _ _ ⟨c, i, d⟩ ⟨c', j, e⟩ => ⟨c + c', add_mem i j, ?_⟩)
      (fun t _ _ ⟨c, i, d⟩ => ⟨_, Submodule.smul_mem _ (op (γ'⁻¹ • t.unop)) i, ?_⟩) m
    · simpa only [smul_add, mul_add, add_sub_add_comm] using dvd_add d e
    · simpa [sub_mul, mul_assoc, map_smul] using d.mul_right (emb K F t.unop)
  refine ⟨c, m, (dvd_add (u d) (v (mul_dvd_mul_left l (map_dvd (MulSemiringAction.toRingHom 𝔖 F γ) e)))).trans (dvd_of_eq ?_)⟩
  simp [mul_sub, smul_sub, mul_assoc, mul_smul]

theorem left (h : Under K 0 A B) (k : Under K ε B C) : Under K ε A C := zero_add ε ▸ h.trans k

theorem right (h : Under K ε A B) (k : Under K 0 B C) : Under K ε A C := add_zero ε ▸ h.trans k

theorem lmul (l : F) (A : Set F) : Under K 0 ((l * ·) '' A) A := of l 1 (forall_mem_image.2 fun a m => ⟨a, subset_span m, by simp⟩)

theorem copy (γ : 𝔖) (A : Set F) : Under K 0 ((γ • ·) '' A) A := of 1 γ (forall_mem_image.2 fun a m => ⟨a, subset_span m, by simp⟩)

protected theorem move (J) (f : A.Finite) : Under K 0 (move J '' A) A := let ⟨γ, e⟩ := exists_move_on J f.countable; image_congr e ▸ copy γ A

theorem under_move_image (J) (f : A.Finite) : Under K 0 A (move J '' A) :=
  let ⟨γ, e⟩ := exists_move_on J f.countable; of 1 γ⁻¹ fun a m => ⟨_, subset_span ⟨a, m, rfl⟩, by simp [e a m]⟩

protected theorem tens : Under K ε A B → Under K δ A' B' → Under K (ε + δ) (tens A A') (tens B B') := fun ⟨l, y, γ, n, h⟩ ⟨l', y', γ', n', k⟩ => by
  obtain ⟨⟨w, u, v, s⟩, θ, e⟩ := And.intro (exists_ideal_sup K (ev y) (od y')) (exists_halves (F := F) γ γ')
  refine ⟨ev l * od l', w, θ, by grw [s, norm_hom, norm_hom, n, n'], fun _ m => ?_⟩
  obtain ⟨a, i, a', j, rfl⟩ := mem_tens.1 m
  obtain ⟨⟨b, i, d⟩, b', j, d'⟩ := And.intro (h a i) (k a' j)
  refine ⟨_, tens_subset_span le_rfl le_rfl (mul_mem_tens i j),
    (dvd_add (u ((map_dvd ev d).mul_right (od a'))) (v ((map_dvd od d').mul_right (ev (l * γ • b))))).trans (dvd_of_eq ?_)⟩
  rw [← (commute_evenEmbedding_oddEmbedding (l * γ • b) _).eq, smul_mul', (e b).1, (e b').2, (commute_evenEmbedding_oddEmbedding (γ • b) l').symm.mul_mul_mul_comm]
  simp [sub_mul, mul_sub]

theorem tens_right (h : Under K ε A B) (C : Set F) : Under K ε (tens A C) (tens B C) := add_zero ε ▸ h.tens (of_subset le_rfl)

theorem tens_left (h : Under K ε A B) (C : Set F) : Under K ε (tens C A) (tens C B) := zero_add ε ▸ (of_subset le_rfl).tens h

theorem comm (a : A.Finite) (b : B.Finite) : Under K 0 (tens A B) (tens B A) := by
  obtain ⟨γ, e, o⟩ := exists_standard (a.image od) (b.image ev) (by simp [(evenEmbedding_apart_oddEmbedding ..).symm])
  refine (add_zero (0 : ℝ) ▸ (under_move_image odd a).tens (under_move_image even b)).left (of 1 γ (tens_subset (A := {z | _}).2 ?_))
  rintro _ ⟨s, i, rfl⟩ _ ⟨t, j, rfl⟩
  exact ⟨_, subset_span (mul_mem_tens j i), by rw [one_mul, smul_mul', e _ ⟨s, i, rfl⟩, o _ ⟨t, j, rfl⟩]; exact (commute_evenEmbedding_oddEmbedding ..).symm⟩

theorem assoc (A B C : Set F) : Under K 0 (tens A (tens B C)) (tens (tens A B) C) := let ⟨γ, e⟩ := exists_assoc; of 1 γ fun _ m => by
  obtain ⟨a, i, _, n, rfl⟩ := mem_tens.1 m
  obtain ⟨b, j, c, k, rfl⟩ := mem_tens.1 n
  exact ⟨_, subset_span (mul_mem_tens (mul_mem_tens i j) k), by simp [e, mul_assoc]⟩

theorem assoc' (A B C : Set F) : Under K 0 (tens (tens A B) C) (tens A (tens B C)) := let ⟨γ, e⟩ := exists_assoc; of 1 γ⁻¹ fun _ m => by
  obtain ⟨_, n, c, k, rfl⟩ := mem_tens.1 m
  obtain ⟨a, i, b, j, rfl⟩ := mem_tens.1 n
  exact ⟨_, subset_span (mul_mem_tens i (mul_mem_tens j k)), by rw [one_mul, inv_smul_eq_iff]; simp [e, mul_assoc]⟩

end Under

theorem span_tower (le : range (emb K F) ⊆ range (emb L F)) (m : z ∈ span Kᵐᵒᵖ A) : z ∈ span Lᵐᵒᵖ A :=
  Submodule.span_induction (fun _ m => subset_span m) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun c _ _ m => let ⟨a, e⟩ := le ⟨c.unop, rfl⟩; by simpa [e] using Submodule.smul_mem _ (op a) m) m

theorem Under.up (le : range (emb K F) ⊆ range (emb L F)) : Under K ε A B → Under L ε A B :=
  fun ⟨l, y, γ, n, h⟩ => ⟨l, y, γ, n, fun a m => (h a m).imp fun _ k => ⟨span_tower le k.1, k.2⟩⟩

theorem Rk_copy (γ : 𝔖) (A B : Set F) (y : F) :
    Rk (span Kᵐᵒᵖ ((γ • ·) '' A)) (span Kᵐᵒᵖ ((γ • ·) '' B) ⊔ ideal K (γ • y)) ≤ Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ B ⊔ ideal K y) :=
  Rk_image_le (MulSemiringAction.toRingHom 𝔖 K γ) (DistribSMul.toAddMonoidHom F γ) (by simp [map_smul]) A fun _ m =>
    let ⟨_, i, d⟩ := mem_share.1 m
    mem_share.2 ⟨_, copy_mem_span γ i, by simpa [smul_sub] using map_dvd (MulSemiringAction.toRingHom 𝔖 F γ) d⟩

theorem Rk_hom {K' G : Type} [OpField K'] [OpField G] [Consts K' G] (ψ : K →+* K') (φ : F →+* G) (h : ∀ a, φ (emb K F a) = emb K' G (ψ a)) (A : Set F) (y : F) :
    Rk (span K'ᵐᵒᵖ (φ '' A)) (ideal K' (φ y)) ≤ Rk (span Kᵐᵒᵖ A) (ideal K y) := Rk_image_le ψ φ.toAddMonoidHom (by simp [h]) A fun _ m => map_dvd φ m

namespace HasFewFunctions

theorem weaken (h : HasFewFunctions K ε r A) (l : ε ≤ δ) (k : r ≤ r') : HasFewFunctions K δ r' A := ⟨h.1.trans k, h.2.imp fun _ h => ⟨h.1.trans l, by grw [h.2, k]⟩⟩

theorem of_excess (p : 0 ≤ Λ) (h : excess K Λ A ∅ < ε) : HasFewFunctions K ε (Λ * ε) A := by simpa [HasFewFunctions, Blur.True.Close] using Blur.True.Close.of_excess p h

theorem excess_le (p : 0 < Λ) : HasFewFunctions K δ r A → excess K Λ A ∅ ≤ r / Λ + δ :=
  fun ⟨z, y, n, l⟩ => (Variety.excess_le (y := y) (div_nonneg z p.le) (by simpa [mul_div_cancel₀ _ p.ne'])).trans (by gcongr)

theorem under : HasFewFunctions K δ r B → Under K ε A B → HasFewFunctions K (δ + ε) r A := fun ⟨p, y, n, h⟩ ⟨l, z, γ, m, k⟩ => by
  obtain ⟨w, u, v, s⟩ := exists_ideal_sup K (l * γ • y) z
  refine ⟨p, w, by grw [s, rank_mul_le_right, rank_smul, n, m], le_trans ?_ ((Rk_copy γ B ∅ y).trans (by simpa using h))⟩
  grw [← Rk.map_le (lmul K l) (span _ ((γ • ·) '' B)), image_empty, Submodule.span_empty, bot_sup_eq, map_ideal, u, ← Rk.sup_self (Submodule.map _ _)]
  exact Rk.mono_left (span_le.2 fun a i => let ⟨b, i, d⟩ := k a i; mem_share.2 ⟨_, ⟨_, copy_mem_span γ i, rfl⟩, v d⟩)

theorem of (h : HasFewFunctions K δ r B) (k : Under K 0 A B) : HasFewFunctions K δ r A := add_zero δ ▸ h.under k

theorem union : HasFewFunctions K ε r A → HasFewFunctions K δ r' B → HasFewFunctions K (ε + δ) (r + r') (A ∪ B) := fun ⟨p, y, n, h⟩ ⟨q, z, m, k⟩ =>
  let ⟨w, u, v, s⟩ := exists_ideal_sup K y z
  ⟨add_nonneg p q, w, by linarith, by grw [Submodule.span_union, Rk.sup_le_add, ENNReal.ofReal_add p q, ← h, ← k, u, v]⟩

protected theorem tens : HasFewFunctions K ε r A → HasFewFunctions K δ r' B → HasFewFunctions K (ε + δ) (r * r') (tens A B) := fun ⟨p, y, n, h⟩ ⟨q, z, m, k⟩ =>
  let ⟨w, u, v, s⟩ := exists_ideal_sup K (ev y) (od z)
  ⟨mul_nonneg p q, w, by grw [s, norm_hom, norm_hom, n, m], (Rk_tens_le (Y := ideal K y) (fun _ d _ _ => u ((map_dvd ev d).mul_right _))
    (fun a b d => (commute_evenEmbedding_oddEmbedding a b).eq ▸ v ((map_dvd od (mem_ideal.1 d)).mul_right _)) k).trans (by grw [h, ENNReal.ofReal_mul p, mul_comm])⟩

theorem map {K' G : Type} [OpField K'] [OpField G] [Consts K' G] (ψ : K →+* K') (φ : F →+* G) (h : ∀ a, φ (emb K F a) = emb K' G (ψ a)) :
    HasFewFunctions K δ r A → HasFewFunctions K' δ r (φ '' A) := fun ⟨p, y, n, l⟩ => ⟨p, φ y, by simpa, (Rk_hom ψ φ h A y).trans l⟩

theorem up (le : range (emb K F) ⊆ range (emb L F)) (h : HasFewFunctions K δ r A) : HasFewFunctions L δ r A := by
  obtain ⟨ψ, e⟩ := exists_lift (emb L F) (emb K F) fun a => le ⟨a, rfl⟩
  simpa using h.map ψ.toRingHom (.id F) (e · |>.symm)

end HasFewFunctions

end FormsAsCovers.Summit.Diagonal.Seeds
