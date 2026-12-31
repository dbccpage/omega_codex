import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.BoxCone

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset
open Ser (C)
open scoped ENNReal Pointwise

variable {K F G ι : Type} [OpField K] [OpField F] [Consts K F] {B S : Degrees K F} {A 𝔠 𝒪 : Subring F} {P : Lat B} {c k T m n M : ℕ} {u d η e : ℝ} {f : G → F} {w : Word G}

set_option backward.isDefEq.respectTransparency false

variable (A 𝔠 f) in
def AreLetters : Prop := ∀ g, f g ∈ A ∨ f g ∈ 𝔠 ∧ ∀ a ∈ A, Commute (f g) a

theorem AreLetters.kept (h : AreLetters A 𝔠 f) {V : Values} {N : Type} [AddCommGroup N] [Module V.R N] {φ : F →+* Module.End V.R N} {Z} (l : times φ 𝔠 Z ≤ Z) :
    Kept (φ <| f ·) (times φ A Z) := fun g => times_le.2 fun a m v k => by
  rw [Submodule.mem_comap, ← Module.End.mul_apply, ← map_mul]
  obtain i | ⟨i, c⟩ := h g; exacts [mem_times (A.mul_mem i m) k, by rw [c a m, map_mul]; exact mem_times m (l (mem_times i k))]

theorem AreLetters.kept_word (h : AreLetters A 𝔠 f) {V : Values} {N : Type} [AddCommGroup N] [Module V.R N] {φ : F →+* Module.End V.R N} {Z} (l : times φ 𝔠 Z ≤ Z) :
    Kept (φ <| f ·) (word (length V) φ A Z) := fun g => (Gauge.closure_mono _ (h.kept l g)).trans (Gauge.closure_comap ..).le

variable [Variable P.φ]

theorem AreLetters.isTightWithSymbols_coneOf_of_tight (h : AreLetters A 𝔠 f) (sub : ∀ x ∈ 𝔠, x ∈ S.sec 0 ∧ ∃ m, x ∈ B.sec m) (t : (degrees B S).IsTame (A.map C.toRingHom))
    (tight : (coneOf S P n).Tight (A.map C.toRingHom) η) : IsTightWithSymbols (A.map C.toRingHom) (coneOf S P n) η (C.toRingHom <| f ·) := by
  have letters : AreLetters (A.map C.toRingHom) (𝔠.map C.toRingHom) (C.toRingHom <| f ·) := fun g =>
    (h g).imp (⟨_, ·, rfl⟩) (.imp (⟨_, ·, rfl⟩) fun c _ ⟨a, m, e⟩ => e ▸ (c a m).map _)
  refine ⟨tight, t, fun Z z g => (Gauge.closure_mono _ (letters.kept (times_le.2 ?_) g)).trans (Gauge.closure_comap ..).le⟩
  rintro _ ⟨x, m, rfl⟩ v k; obtain ⟨s, _, b⟩ := sub x m
  simpa only [shift, pow_zero, map_one] using! keeps_cone z b s k

theorem IsTightWithSymbols.piece_eq {A' : Subring (Ser F)} (h : IsTightWithSymbols A' (coneOf S P n) η (C.toRingHom <| f ·)) (ring : A' = A.map C.toRingHom) (fits : w.Fits f) (t : B.IsTame A)
    (keeps : ∀ g, P.φ (f g) ∈ (P.pair t).ring) (n0 : 0 < n) : w.piece A' (coneOf S P n) (C.toRingHom <| f ·) (coneOf S P n).hi (coneOf S P n).lo = n * w.on (P.ops t f) := by
  refine (w.of_eq _ ((coneOf S P n).pair h.tame)).trans (w.R.gauge_congr (Pair.valid _ ((fits.map _).map _)) (Pair.valid _ (fits.map _)) (by positivity) ?_ ..)
  rw [(Chain.const S n P).type_eq h.tame ring (fun _ => P.pair t) (ω := (P.φ <| f ·)) (fun _ => ⟨rfl, rfl⟩)
    (fun g => ⟨⟨h.kept (Lat.between_hi _) g, h.kept (Lat.between_lo _) g⟩, fun _ => keeps g⟩) fun _ _ _ => C_into (φ := P.φ) ..]
  simp only [sum_const, card_fin, Nat.cast_smul_eq_nsmul]

theorem exists_reference [Fintype ι] [Nonempty ι] {w : ι → Word G} {x : ι → G → Ser F} {A : ι → Subring (Ser F)} {D ε m : ℝ} (D0 : 0 < D) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (m0 : 0 < m)
    (len : (coneOf S P n).base.space.len ≤ m) (long : c * P.base.space.len ≤ ε * m) (h : ∀ i, IsTightWithSymbols (A i) (coneOf S P n) (ε ^ 3 * m / 6) (x i) ∧ (w i).Fits (x i) ∧ (w i).cost ≤ D ∧
      (w i).Adds (A i) (coneOf S P n) (D * (ε ^ 3 * m / 2)) (x i)) (ring : ∀ x, x ∈ 𝒪 ↔ ∃ m, x ∈ B.sec m) {ξ : F} (mem : ξ ∈ 𝒪) (scalar : Lies ∅ ξ)
    (nil : P.hi ≤ P.lo.comap (P.φ (ξ ^ k))) (skoda : 𝒪.toAddSubgroup ≤ .closure (Submonoid.powers ξ * (𝒪 ∩ S.sec c : Set F))) {Y Z} (a : (coneOf S P n).Between Y)
    (b : (coneOf S P n).Between Z) (le : Z ≤ Y) : ∃ N > 0, ∃ U W : Fin N → Submodule P.V.R (Amb P.φ), (∀ j, W j ≤ U j ∧ (flat S P n).Between (U j) ∧ (flat S P n).Between (W j)) ∧
      ∀ i, |∑ j, ((w i).piece (A i) (coneOf S P n) (x i) (U j) (W j) - (w i).piece (A i) (coneOf S P n) (x i) Y Z)| ≤ N * (D * (183 * Fintype.card ι * (ε * m))) := by
  obtain ⟨_, sec⟩ := (ring ξ).1 mem
  have keeps : (coneOf S P n).φ (C ξ) ∈ (coneOf S P n).base.ring := ⟨(flat S P n).between_hi.stable sec, (flat S P n).stable sec⟩
  have pow (k : ℕ) : (coneOf S P n).base.act ((coneOf S P n).φ (C ξ)) ^ k = (coneOf S P n).base.act ((coneOf S P n).φ (C ξ) ^ k) := by
    induction k with | zero => exact Pair.act_one.symm | succ k h => rw [pow_succ, pow_succ, h, Pair.act_mul (pow_mem keeps k) keeps]
  obtain ⟨N, pos, U, W, p, near⟩ := exists_mean D0 ε0 ε1 m0 len h (fun a => (((scalar.of (y := C ξ) fun g e => by rw [← map_smul, e]).apart (Nominal.lies a) (Set.empty_disjoint _)).commute).map _)
    keeps ⟨k, Pair.ext fun v => by
      rw [pow, Pair.act_cls (pow_mem keeps k)]; refine (Pair.cls_eq_zero _).2 ?_; simp only [← map_pow]
      exact (graded_le (φ := P.φ) (Z := (spread P n P.lo).comap (induced P.φ (C (ξ ^ k))))).2 (fun i v m => by
        rw [Submodule.mem_comap, C_into]; exact into_mem (by split_ifs; exacts [nil m, P.le (nil m)])) ((Chain.const S n P).hi_eq.le v.2)⟩ a b le
  have u (j) := (p j).2 _ (.inl rfl); have v (j) := (p j).2 _ (.inr rfl)
  have u' (j) := exists_true ring skoda (u j).1 (u j).2; have v' (j) := exists_true ring skoda (v j).1 (v j).2
  let O (Z : Submodule P.V.R (Amb P.φ)) := times ((induced P.φ).comp C.toRingHom) 𝒪 Z
  have mono (j) : O (W j) ≤ O (U j) := times_le.2 fun _ m _ k => mem_times m ((p j).1 k)
  have sub (Z) : Z ≤ O Z := le_times 𝒪.one_mem
  have small {r : ℝ≥0∞} (l : r ≤ c * length P.V P.hi P.lo) : r.toReal ≤ ε * m :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (pair_ne P.base)) l).trans (by simpa using! long)
  refine ⟨N, pos, (O <| U ·), (O <| W ·), fun j => ⟨mono j, (u' j).1, (v' j).1⟩, fun i => ?_⟩
  obtain ⟨h, fits, cost, adds⟩ := h i
  refine (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub ..)).trans ((add_le_add (show _ ≤ ∑ _ : Fin N, 2 * (D * (ε * m)) from ?_) (near i)).trans ?_)
  · simp only [← sum_sub_distrib, sub_sub_sub_cancel_right]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => (h.abs_le fits adds (u j).1 (v j).1 (u' j).2.1 (v' j).2.1 (le_inf (p j).1 (sub _)) (sup_le (sub _) (mono j))
      (small (u' j).2.2) (small (v' j).2.2)).trans ?_)
    grw [cost, pow_le_of_le_one ε0.le ε1 three_ne_zero]; linarith [(by positivity : 0 < D * (ε * m))]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [le_mul_of_one_le_right (by positivity : 0 ≤ N * (D * (ε * m))) (Nat.one_le_cast.2 (Fintype.card_pos (α := ι)))]

end FormsAsCovers.Summit.Far.Cone
