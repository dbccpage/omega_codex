import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Extension

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index

variable {I : Index} {X : Primes} {A B C R : Carrier I} {ι : Type}

namespace Marking

@[simps] def rest (M : Marking X (Option ι) A) : Marking X ι A where
  primes b := M.primes (some b)
  mark b := M.mark (some b)
  width := M.width
  disjoint h k := Option.some_injective _ (M.disjoint h k)
  good := M.good
  split _ := M.split _
  few := M.few.imp (fun h _ => h _) fun h _ => h _

structure Block (M : Marking X (Option ι) A) (s : PrimeSet I) (D a : I.K) : Prop where
  primes : M.primes none = s
  pos : 0 < D
  nonneg : 0 ≤ a
  lt : a < 1
  up (γ) : (M.mark none γ).up = a * D
  down (γ) : (M.mark none γ).down = (1 - a) * D

theorem Block.add {M : Marking X (Option ι) A} {s D a} (h : M.Block s D a) (γ) :
    (M.mark none γ).up + (M.mark none γ).down = D := by rw [h.up, h.down]; ring

theorem Block.notMem {M : Marking X (Option ι) A} {s D a} (h : M.Block s D a) : ∀ p ∈ s, ∀ b, p ∉ M.rest.primes b :=
  fun _ k _ l => by cases M.disjoint (h.primes ▸ k) l

end Marking

theorem Primes.card_pos (X : Primes) (I : Index) : (0 : I.K) < Fintype.card X.G := by exact_mod_cast Fintype.card_pos

namespace Theory
variable (T : Theory I X)

theorem loss_none (p δ) (f : A.Hom B) (Y Z) :
    Fintype.card X.G * T.loss p none δ f Y Z = ∑ γ, T.loss p (some γ) δ f Y Z := by
  simp only [T.loss_eq_sup, T.gap_none]

theorem dim_deep_β (p γ δ) {a w : I.K} (h : 0 ≤ a) (k : a ≤ 1) (hw : 0 ≤ w) :
    (T.marking₂ p γ δ).dim (T.deep (T.loc.β w) a) = (1 - a) * w := by
  rw [← T.hat_beta, T.dim_deep p γ δ _ h k, T.rk.dim_β hw]

theorem deep_divide {N : I.Z} (hN : N ≠ 0) {a w : I.K} (h : 0 ≤ a) (k : a ≤ 1) (hw : 0 ≤ w) :
    T.deep (T.loc.β w) a ≤ T.deep (T.loc.β N.size) a ⊔ N • T.deep (T.loc.β w) a := by
  have := N.size_nonneg
  refine (T.deep_mono (β_mono (by linarith : w ≤ w + N.size)) le_rfl).trans (T.eq_of_le_of_mrk_dim_le (sup_le ?_ ?_) fun p γ δ => ?_).ge
  · gcongr; linarith
  · exact Noise.smul_le_iff.2 fun x m => T.mem_deep.2 ((T.mem_deep.1 m).imp (smul_mem · le_rfl) (T.smul_mem_O N))
  · have e : T.deep (T.loc.β N.size) a ⊓ N • T.deep (T.loc.β w) a = ⊥ := le_bot_iff.1 <| Noise.le_iff.2 fun x m => by
      simp only [Noise.mem_inf, T.mem_deep, Noise.mem_smul] at m
      obtain ⟨⟨m, -⟩, y, -, rfl⟩ := m
      have := cancel hN m
      rw [β_nonpos (by simp), Noise.mem_bot] at this
      simp [this]
    have d := (T.marking₂ p γ δ).dim_sup_add_inf (T.deep (T.loc.β N.size) a) (N • T.deep (T.loc.β w) a)
    rw [e, Rank.dim_smul _ _ hN, Rank.dim_bot, T.dim_deep_β _ _ _ h k this, T.dim_deep_β _ _ _ h k hw] at d
    rw [T.dim_deep_β _ _ _ h k (by positivity)]
    linarith

theorem gap_deep_hat (p γ δ) {a : I.K} (h : 0 ≤ a) (k : a ≤ 1) (Y Z : T.gen.Noise A) :
    (T.marking₂ p γ δ).gap (T.deep (T.hat (Y ⊔ Z)) a) (T.hat Z) = (1 - a) * T.rk.gap Y Z := by
  have : T.deep (T.hat (Y ⊔ Z)) a ⊓ T.hat Z = T.deep (T.hat Z) a := by
    ext x
    have : x ∈ T.hat Z → x ∈ T.hat (Y ⊔ Z) := (T.hat_mono le_sup_right ·)
    simp only [Noise.mem_inf, T.mem_deep]; tauto
  rw [Rank.gap_eq, this, T.dim_deep _ _ _ _ h k, T.dim_deep _ _ _ _ h k, Rank.gap]; ring

theorem gap_shallow (p γ δ) {a b : I.K} (ha : 0 ≤ a) (hb : 0 < b) (le : a + b ≤ 1) {Y : T.gen.Noise A} (z : A.Hom B)
    (φ : A.Hom C) {Z} (hZ : Y.map z ≤ Z) :
    b * (T.marking₂ p γ (δ + b.log)).gap (T.hat Z) (((T.hat Y).pull φ ⊥).map z) ≤
      (T.marking₂ p γ δ).gap (T.deep (T.hat Z) a) (((T.deep (T.hat Y) a).pull φ ⊥).map z) := by
  set r := T.marking₂ p γ δ
  set r' := T.marking₂ p γ (δ + b.log)
  have hz : (T.hat Y).map z ≤ T.hat Z := T.hat_map hZ
  let W := (T.deep (T.hat Y) a).pull φ (T.deep ((T.hat Y).map φ) (a + b))
  have mem (x) : x ∈ W ↔ x ∈ T.deep (T.hat Y) a ∧ φ x ∈ T.O (a + b) := by
    have := Noise.app_mem_map (Y := T.hat Y) (x := x) φ
    simp only [W, Noise.mem_pull, T.mem_deep]; tauto
  have e₁ := T.reductionRank_between_orders p γ δ ha (by linarith) le (fun _ => T.mem_deep) mem
  have e₂ := T.reductionRank_between_orders p γ δ (f := φ.prod z) (Z' := W.pull z (T.deep (T.hat Z) (a + b))) ha (by linarith) le
    (fun _ => T.mem_deep (Z := T.hat Y)) fun x => by
      have := Noise.map_le_iff.1 hz x
      simp only [Noise.mem_pull, mem, T.mem_deep, Hom.prod_app, T.couple_mem_O]; tauto
  rw [add_sub_cancel_left] at e₁ e₂
  have d₁ := r'.dim_map (T.hat Y) φ
  have d₂ := r'.dim_map (T.hat Y) (φ.prod z)
  rw [show (T.hat Y).pull (φ.prod z) ⊥ = ((T.hat Y).pull φ ⊥).pull z ⊥ by ext; simp [and_assoc]] at d₂
  have d₃ := r'.dim_map ((T.hat Y).pull φ ⊥) z
  have t := r.gap_triangle (T.deep (T.hat Z) a) (W.map z) (T.deep (T.hat Z) (a + b))
  rw [r.gap_of_ge (T.deep_mono le_rfl (by linarith)), r.gap_map_eq, T.dim_deep _ _ _ _ ha (by linarith),
    T.dim_deep _ _ _ _ (by linarith) le] at t
  have m : r.gap (T.deep (T.hat Z) a) (W.map z) ≤ r.gap (T.deep (T.hat Z) a) (((T.deep (T.hat Y) a).pull φ ⊥).map z) :=
    r.gap_mono le_rfl (Noise.map_mono (Noise.pull_mono le_rfl bot_le))
  rw [r'.gap_of_ge ((Noise.map_mono Noise.pull_le).trans hz), T.dim_hat]
  linear_combination t + m + e₂ - e₁ + b * (d₂ - d₁ - d₃)

end Theory

namespace Marking.Block
variable {T : Theory I X} {M : Marking X (Option ι) A} {s : PrimeSet I} {D a ξ H H' : I.K} (h : M.Block s D a)
include h

theorem mem_fits {γ p Y x} : x ∈ T.fits (M.mark none γ) p Y ↔
    x ∈ T.hat Y ∧ x - (M.mark none γ).pole p x ∈ T.O a ∧ (M.mark none γ).Cong p x := by
  rw [T.mem_fits, h.add, h.up, mul_div_cancel_right₀ _ h.pos.ne']

variable [Fintype ι]

theorem gain_eq (ξ Y) : T.gain M ξ Y = T.gain M.rest ξ Y +
    D * (s.family.mean fun q => (∑ γ, T.fit (M.mark none γ) q γ (ξ + D.log - s.logCard) Y) / Fintype.card X.G) -
      (1 - a) * D * T.rk.dim Y := by
  have := X.card_pos I
  rw [T.gain_eq, Fintype.sum_option, T.gain_eq, Family.mean_div _ _, Family.mean_finset_sum _ _, add_sub_assoc, add_comm]
  congr 1
  simp only [Pretheory.term, h.add, h.primes]
  simp only [h.down, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem leave {M' : Marking X ι B} {f Y Z} (m : M.rest.Maps M' f 1) (hY : T.Ht ξ Y H) (hZ : T.Ht ξ Z H') :
    ∃ H₁ H₂ e, T.Ht ξ (Y.pull f Z) H₁ ∧ T.Ht ξ (Y.map f ⊔ Z) H₂ ∧ Internal e ∧
      T.gain M ξ Y + T.gain M' ξ Z + H₁ + H₂ ≤
        T.gain M ξ (Y.pull f Z) + T.gain M' ξ (Y.map f ⊔ Z) + H + H' + D * s.family.mean e ∧
      ∀ q, Fintype.card X.G * e q ≤ ∑ γ, ((T.marking₂ q (some γ) (ξ + D.log - s.logCard)).gap
        ((T.fits (M.mark none γ) q Y).map f) (T.hat Z) - (1 - a) * T.rk.gap (Y.map f) Z) := by
  set δ := ξ + D.log - s.logCard with hδ
  obtain ⟨H₁, H₂, h₁, h₂, le⟩ := T.pieces.gain_split (δ := δ) (c := D) m hY hZ fun _ => ⟨by linarith, h.notMem⟩
  let F (Y q) := (∑ γ, T.fit (M.mark none γ) q γ δ Y) / Fintype.card X.G
  refine ⟨H₁, H₂, fun q => F Y q - F (Y.pull f Z) q - T.loss q none δ f Y Z - (1 - a) * T.rk.gap (Y.map f) Z, h₁, h₂,
    by simp only [F, Pretheory.loss]; fun_prop, ?_, fun q => ?_⟩
  · simp only [K.log_one, add_zero, one_mul, Pretheory.defect] at le
    simp (disch := fun_prop) only [h.gain_eq, F, Pretheory.loss, s.family.mean_linear, Rank.gap_map_eq, ← hδ]
    linarith
  · have this γ : T.fit (M.mark none γ) q γ δ Y - T.fit (M.mark none γ) q γ δ (Y.pull f Z) - T.loss q (some γ) δ f Y Z ≤
        (T.marking₂ q (some γ) δ).gap ((T.fits (M.mark none γ) q Y).map f) (T.hat Z) := by
      have l := (T.marking₂ q (some γ) δ).gap_mono (Z := T.hat (Y.pull f Z)) (Noise.pull_mono (f := f) (Z := T.hat Z)
        (Y := T.fits (M.mark none γ) q Y) (Y' := T.hat Y) (fun _ k => (T.mem_fits.1 k).1) le_rfl) le_rfl
      have k := (T.marking₂ q (some γ) δ).mono (Y := (T.fits (M.mark none γ) q Y).pull f (T.hat Z) ⊓ T.hat (Y.pull f Z))
        (Z := T.fits (M.mark none γ) q (Y.pull f Z)) (Noise.le_iff.2 fun x => by
          simp only [Noise.mem_inf, Noise.mem_pull, T.mem_fits]; tauto)
      rw [← T.loss_eq_pull, Rank.gap_eq] at l
      rw [T.fit_eq_dim_mrk_fits, T.fit_eq_dim_mrk_fits, Rank.gap_map_eq]
      linarith
    have := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => this γ
    simp only [Finset.sum_sub_distrib, ← T.loss_none, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, F] at this ⊢
    rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (X.card_pos I).ne', mul_div_cancel₀ _ (X.card_pos I).ne']
    linarith

theorem enter {M' : Marking X ι B} {f Y Z} (m : M'.Maps M.rest f 1) (hY : T.Ht ξ Y H) (hZ : T.Ht ξ Z H') (e : I.P → I.K)
    (he : Internal e) (le : ∀ q ∈ s, ∑ γ, (T.marking₂ q (some γ) (ξ + D.log - s.logCard)).gap ((T.deep (T.hat Y) a).map f)
      (T.fits (M.mark none γ) q (Y.map f ⊔ Z) ⊔ T.hat Z) ≤ Fintype.card X.G * e q) :
    ∃ H₁ H₂, T.Ht ξ (Y.pull f Z) H₁ ∧ T.Ht ξ (Y.map f ⊔ Z) H₂ ∧ T.gain M' ξ Y + T.gain M ξ Z + H₁ + H₂ ≤
      T.gain M' ξ (Y.pull f Z) + T.gain M ξ (Y.map f ⊔ Z) + H + H' + D * s.family.mean e := by
  set δ := ξ + D.log - s.logCard with hδ
  obtain ⟨H₁, H₂, h₁, h₂, k⟩ := T.pieces.gain_split (δ := δ + (1 - a).log) (c := (1 - a) * D) m hY hZ fun _ =>
    ⟨by rw [K.log_mul (sub_pos.2 h.lt) h.pos]; linarith, m.primes ▸ h.notMem⟩
  refine ⟨H₁, H₂, h₁, h₂, ?_⟩
  let F (Y q) := (∑ γ, T.fit (M.mark none γ) q γ δ Y) / Fintype.card X.G
  have : (1 - a) * T.rk.gap (Y.map f) Z ≤
      s.family.mean fun q => F (Y.map f ⊔ Z) q - F Z q + e q + (1 - a) * T.loss q none (δ + (1 - a).log) f Y Z := by
    refine s.family.le_mean (fun q hq => ?_) (by simp only [F, Pretheory.loss]; fun_prop)
    have this γ : (1 - a) * T.rk.gap (Y.map f) Z - (1 - a) * T.loss q (some γ) (δ + (1 - a).log) f Y Z -
        (T.fit (M.mark none γ) q γ δ (Y.map f ⊔ Z) - T.fit (M.mark none γ) q γ δ Z) ≤
        (T.marking₂ q (some γ) δ).gap ((T.deep (T.hat Y) a).map f) (T.fits (M.mark none γ) q (Y.map f ⊔ Z) ⊔ T.hat Z) := by
      have d := T.gap_deep q (some γ) δ (le_sup_left : Y.map f ≤ _) (le_sup_right : Z ≤ _) h.nonneg h.lt.le le_rfl
      have t := (T.marking₂ q (some γ) δ).gap_triangle ((T.deep (T.hat Y) a).map f)
        (T.fits (M.mark none γ) q (Y.map f ⊔ Z) ⊔ T.hat Z) (T.hat Z)
      have i : T.fits (M.mark none γ) q (Y.map f ⊔ Z) ⊓ T.hat Z = T.fits (M.mark none γ) q Z := by
        ext x
        have : x ∈ T.hat Z → x ∈ T.hat (Y.map f ⊔ Z) := (T.hat_mono le_sup_right ·)
        simp only [Noise.mem_inf, T.mem_fits]; tauto
      rw [Rank.gap_sup, sup_idem, Rank.gap_self, Rank.gap_eq _ (T.fits ..), i] at t
      rw [T.deep_one, sup_bot_eq] at d
      rw [T.loss_eq_gap, T.fit_eq_dim_mrk_fits, T.fit_eq_dim_mrk_fits]
      linarith
    have := (Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => this γ).trans (le q ((s.mem_family).1 hq))
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← T.loss_none, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    have pos := X.card_pos I
    simp only [F]
    field_simp
    linarith
  simp only [K.log_one, add_zero, one_mul, Pretheory.defect] at k
  simp (disch := fun_prop) only [F, Pretheory.loss, s.family.mean_linear, Rank.gap] at this
  simp (disch := fun_prop) only [h.gain_eq, ← hδ, s.family.mean_linear]
  linarith [mul_le_mul_of_nonneg_left this h.pos.le]

end Marking.Block

namespace Extension
variable (E : Extension X ι R A) (w : R.Widths) (T : Theory I X) {F : Elements I}

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Mark.cong_extend {m : Mark A} {f : I.P → R.Hom A} {h p} {r : F.E R} {x} :
    (m.extend f h).Cong p (couple r x) ↔ m.Cong p (x - f p r) :=
  ⟨fun ⟨y, e⟩ => ⟨Hom.snd _ _ y, by simpa using congrArg (Hom.snd _ _ ·) e⟩, fun ⟨y, e⟩ => ⟨couple 0 y, by simpa using e⟩⟩

theorem maps_inr : E.sub.Maps (E.total w) (.inr R A) 1 where
  primes := rfl
  pos := one_pos
  layer _ := Mark.layer_of one_pos (fun h => by simp [h]) fun _ h => by simpa [Mark.cong_extend] using h

theorem gain_inr [Fintype ι] (ξ) (Y : T.gen.Noise A) : T.gain (E.total w) ξ (Y.map (.inr R A)) = T.gain E.sub ξ Y := by
  have this b γ p δ : T.fit ((E.total w).mark b γ) p γ δ (Y.map (.inr R A)) = T.fit (E.sub.mark b γ) p γ δ Y :=
    T.fit_map_sublattice (.snd R A) _ _ _ (by simp) (by simp [Mark.cong_extend])
  simp only [T.gain_eq, Pretheory.term, this, T.rk.dim_map_of_injective (Y := Y) (f := .inr R A) (by simp)]
  rfl

end Extension
end FiniteCoverTheory.DivisibilityMarkings
