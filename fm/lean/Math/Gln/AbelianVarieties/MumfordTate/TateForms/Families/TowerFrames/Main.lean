import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.FrameConstruction
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.OrbitBound
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.NonSeparatingCount
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.DerivativeRelations
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.SizeBound

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {N : ℕ}

theorem badFin [Φ.InvertsTwo] (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hl : l ≠ 0) {F : Type} [NormedField F] (hF : NatLow F)
    (A : Finset (RegK Φ K →+* F)) (E : ℕ) : ∃ C : ℕ, ∀ C' ≥ C, ∀ ν ≠ 0, ∀ (X : Tow Φ K (l ^ ν)) a,
      Set.ncard {t | t < 2 ^ (E * ν) ∧ ¬∀ φ₀ ∈ A, X.SeparatesSheets φ₀ l (C' * ν) a t} ≤
        A.card * (Fintype.card (TowerFrameIndex Φ) * Fintype.card X.G ^ 2) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert φ A hA ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := badCount hT hR hl hF φ E
    refine ⟨C + D, fun C' e ν hν X a => ?_⟩
    rw [Finset.card_insert_of_notMem hA, add_mul, one_mul]
    refine le_trans (le_trans (le_of_eq ?_) (Set.ncard_union_le _ _))
      (add_le_add (hC C' (by omega) ν hν X a) (hD C' (by omega) ν hν X a))
    congr 1
    ext t
    simp only [Finset.forall_mem_insert, Set.mem_union, Set.mem_setOf_eq]
    tauto

theorem exists_lt_and_three_of_ncard_not_le (T M : ℕ) (P Q R : ℕ → Prop) (h : Set.ncard {t | t < T ∧ ¬P t} + Set.ncard {t | t < T ∧ ¬Q t} +
    Set.ncard {t | t < T ∧ ¬R t} ≤ M) (hM : M < T) : ∃ t < T, P t ∧ Q t ∧ R t := by
  by_contra c
  have e : Set.Iio T = {t | t < T ∧ ¬P t} ∪ {t | t < T ∧ ¬Q t} ∪ {t | t < T ∧ ¬R t} := by
    ext t
    have : ¬(t < T ∧ P t ∧ Q t ∧ R t) := fun k => c ⟨t, k⟩
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_Iio]
    tauto
  have : (Set.Iio T).ncard = T := by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have a := Set.ncard_union_le ({t | t < T ∧ ¬P t} ∪ {t | t < T ∧ ¬Q t}) {t | t < T ∧ ¬R t}
  have b := Set.ncard_union_le {t | t < T ∧ ¬P t} {t | t < T ∧ ¬Q t}
  rw [← e] at a
  omega

theorem Tow.gt_map (X : Tow Φ K N) (σ : X.G) (a t : ℕ) :
    σ.1 (X.gt a t) = ∑ x, (t : X.S) ^ (Fintype.equivFin (TowerFrameIndex Φ) x : ℕ) * σ.1 (X.W a x) := by
  simp [Tow.gt, map_sum]

theorem Tow.gt_nice {𝔉 : Families} (X : Tow Φ K N) (h : Std Φ K l) (hN : N ≠ 0) (s u a t : ℕ) (ht : t < 2 ^ u)
    (hs : ∀ m i, X.Nice s s ⟨_, X.fibreDerivative_mem m i 0⟩) : X.Nice s (s + (u + 1) * Fintype.card (TowerFrameIndex Φ)) (X.gt a t) := by
  have := Tow.Nice.sum h Finset.univ (fun x => (t : ℤ) ^ (Fintype.equivFin (TowerFrameIndex Φ) x : ℕ)) (X.W a) s s
    ((u + 1) * Fintype.card (TowerFrameIndex Φ)) ?_ ?_
  · simpa [Tow.gt] using this
  · rintro (_ | x) _
    · have e : cst Φ (ee (1 / N) ^ a) = (X.W a none).1 := rfl
      have := (X.nice_one h s).cst_mul h (c := ee (1 / N) ^ a) (s' := 0) (e ▸ (X.W a none).2)
        (X.sz_root hN (show X.W a none ^ N = 1 by rw [Tow.W, ← pow_mul, mul_comm, pow_mul, X.zeta_pow₂ hN, one_pow]))
      rw [mul_one] at this
      exact Tow.Nice.mono h this le_rfl (by omega)
    · exact hs _ _
  · refine (Finset.sum_le_card_nsmul _ _ ((2 ^ u) ^ Fintype.card (TowerFrameIndex Φ)) fun x _ => ?_).trans ?_
    · rw [abs_pow, Nat.abs_cast]
      exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.le) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (Fin.is_le' ..))
    · rw [Finset.card_univ, nsmul_eq_mul, add_mul, one_mul, pow_add, pow_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)

theorem Tow.Over.smul {X : Tow Φ K N} {F : Type} [Field F] {φ₀ : RegK Φ K →+* F} {φ} (h : X.Over φ₀ φ) (τ : X.G) :
    X.Over φ₀ (φ.comp τ.1.toRingHom) := by
  subst h
  ext f
  exact congrArg φ ((X.fixed (Subring.inclusion X.le f)).2 f.2 τ.1 τ.2)

structure Tow.Flag (X : Tow Φ K N) (L κ s : ℕ) (w : ℕ → X.S) : Prop where
  gen : ∀ k, ∃ a t, w k = X.gt a t
  orb : ∀ k < L, Set.ncard {v | ∃ σ : X.G, (∀ j < k, σ.1 (w j) = w j) ∧ v = σ.1 (w k)} ≤ κ
  faithful : ∀ σ : X.G, (∀ j < L, σ.1 (w j) = w j) → σ = 1
  nice : ∀ k < L, X.Nice s s (w k)
  card : Fintype.card X.G ≤ 2 ^ s
def Tow.FlagApart (X : Tow Φ K N) (L s : ℕ) (w : ℕ → X.S) {F : Type} [NormedField F] (φ : X.S →+* F) : Prop :=
  ∀ τ : X.G, ∀ k < L, ‖φ (τ.1 (w k))‖ ≤ 2 ^ s ∧ ∀ σ : X.G,
    (∀ j < k, σ.1 (w j) = w j) → σ.1 (w k) ≠ w k → (2 ^ s : ℝ)⁻¹ ≤ ‖φ (τ.1 (w k - σ.1 (w k)))‖
theorem Tow.Flag.frame {𝔉 : Families} [hp : Fact l.Prime] {X : Tow Φ K N} {ν κ C D : ℕ} {w} (c : X.Flag ν κ (C * ν) w) (h : Std Φ K l) (C1 : 1 ≤ C)
    (ν1 : 1 ≤ ν) (hD : (2 * (3 * κ + 1) + 1) * C ≤ D) : ∃ B : X.Frame (D * ν) (D * ν ^ 2), Fintype.card X.G ≤ l ^ (D * ν) ∧
      ∀ (F : Type) [NormedField F] (φ : X.S →+* F), X.FlagApart ν (C * ν) w φ → B.Tame X φ :=
  (frameOf X h ν κ (C * ν) (D * ν) (D * ν ^ 2) w (Nat.mul_pos C1 ν1) c.orb c.faithful c.nice c.card
    (le_trans (by nlinarith [Nat.mul_le_mul_left (ν * (3 * κ + 1)) C1, Nat.zero_le (ν * (3 * κ + 1) * C)]) (Nat.mul_le_mul_right _ hD))
    (le_trans (by nlinarith [Nat.mul_le_mul_left (C * ν) ν1]) (Nat.mul_le_mul_right _ hD))).imp fun _ b =>
      ⟨c.card.trans ((Nat.pow_le_pow_left hp.out.two_le _).trans (Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_right _ (by nlinarith)))), b⟩
theorem exists_flag (hS : TorsionTowerSizeStatement) : AllF fun {_ _ _} Φ K l _ => ∀ (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime] (A : Finset (RegK Φ K →+* ℂ))
    (B : Finset (RegK Φ K →+* ℂ_[p])) (B' : Finset (RegK Φ K →+* ℂ_[p'])),
    ∃ κ C, 1 ≤ C ∧ ∀ ν ≠ 0, ∀ X : Tow Φ K (l ^ ν), X.S = LevelRing Φ K (l ^ ν) → ∃ w, X.Flag ν κ (C * ν) w ∧
      (∀ φ : X.S →+* ℂ, φ.comp (Subring.inclusion X.le) ∈ A → X.FlagApart ν (C * ν) w φ) ∧
      (∀ φ : X.S →+* ℂ_[p], φ.comp (Subring.inclusion X.le) ∈ B → X.FlagApart ν (C * ν) w φ) ∧
      ∀ φ : X.S →+* ℂ_[p'], φ.comp (Subring.inclusion X.le) ∈ B' → X.FlagApart ν (C * ν) w φ := by
  classical
  intro K₀ n g l hp Φ K fam le fin ro p p' _ _ A B B'
  have h : Std Φ K l := ⟨fam, le, fin⟩
  have hT : Φ.T.Nonempty := fam.dom.2.1.1
  have hR : RelAll Φ K := exists_thetaJet_relations h
  have hl := hp.out.ne_zero
  obtain ⟨τ₀, h₀⟩ := id hT
  let ev : RegK Φ K →+* ℂ := (Pi.evalRingHom _ ⟨τ₀, h₀⟩).comp (RegK Φ K).subtype
  obtain ⟨κ, hκ⟩ := orbBound hT hR hl
  obtain ⟨C₀, hC₀⟩ := hS K₀ n g l Φ K fam le fin ro
  obtain ⟨M, hM⟩ : ∃ M, M = ((insert ev A).card + B.card + B'.card) * Fintype.card (TowerFrameIndex Φ) := ⟨_, rfl⟩
  obtain ⟨C₁, h₁⟩ := badFin hT hR hl natLow_complex (insert ev A) (2 * κ + M)
  obtain ⟨C₂, h₂⟩ := badFin hT hR hl (natLow_padic p) B (2 * κ + M)
  obtain ⟨C₃, h₃⟩ := badFin hT hR hl (natLow_padic p') B' (2 * κ + M)
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + C₂ + C₃ + κ + 1 + (C₀ + (2 * κ + M + 1) * Fintype.card (TowerFrameIndex Φ)) := ⟨_, rfl⟩
  refine ⟨κ, C, by omega, fun ν hν X hX => ?_⟩
  have hN : l ^ ν ≠ 0 := pow_ne_zero _ hl
  have ν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.2 hν
  have st (k) (hk : k < ν) : l ^ (ν - k) = l * l ^ (ν - (k + 1)) := by rw [← pow_succ']; congr 1; omega
  have one (σ : X.G) (e : X.Fix (l ^ (ν - ν)) σ) : σ = 1 := X.fix_one hT hR hN hX σ (by simpa using e)
  have cd : Fintype.card X.G ≤ 2 ^ (κ * ν) := by
    have f (σ : X.G) (k) (e : ∀ j < k, X.Fix (l ^ (ν - (j + 1))) σ) : X.Fix (l ^ (ν - k)) σ := by
      cases k with
      | zero => exact X.fix_top hR hN σ
      | succ k => exact e k k.lt_succ_self
    refine (chainCard X.G ν κ (fun k => X.W (l ^ (ν - (k + 1)))) (fun k hk => ?_) fun σ e => one σ (f σ ν e)).trans ?_
    · refine le_trans (Set.ncard_le_ncard ?_ ?_) (hκ _ hN X (l ^ (ν - (k + 1))))
      · rintro _ ⟨σ, e, rfl⟩
        exact ⟨σ, st k hk ▸ f σ k e, rfl⟩
      · exact (Set.finite_range _).subset fun _ ⟨σ, _, e⟩ => ⟨σ, e.symm⟩
    · rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have pk (a) := exists_lt_and_three_of_ncard_not_le _ _ _ _ _ (add_le_add (add_le_add (h₁ C (by omega) ν hν X a) (h₂ C (by omega) ν hν X a))
    (h₃ C (by omega) ν hν X a)) (by
      rw [← add_mul, ← add_mul, ← mul_assoc, ← hM, add_mul, pow_add, mul_comm, mul_assoc, mul_comm 2, pow_mul]
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left cd 2)
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ ν1))) (by positivity))
  choose t t0 t1 t2 t3 using pk
  let w (k : ℕ) := X.gt (l ^ (ν - (k + 1))) (t (l ^ (ν - (k + 1))))
  have f (σ : X.G) (k) (hk : k ≤ ν) (e : ∀ j < k, σ.1 (w j) = w j) : X.Fix (l ^ (ν - k)) σ := by
    induction k with
    | zero => exact X.fix_top hR hN σ
    | succ k ih =>
      by_contra c
      have := (t1 _ ev (Finset.mem_insert_self _ _) ((Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨τ₀, h₀⟩).comp X.S.subtype)
        (RingHom.ext fun _ => rfl)).2 σ
        (st k hk ▸ ih (by omega) fun j hj => e j (by omega)) c
      rw [show σ.1 (X.gt _ _) = _ from e k k.lt_succ_self, sub_self, map_zero, norm_zero] at this
      exact this.not_gt (by positivity)
  refine ⟨w, ⟨fun _ => ⟨_, _, rfl⟩, fun k hk => ?_, fun σ e => one σ (f σ ν le_rfl e), fun k _ => ?_,
    cd.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega)))⟩, ?_⟩
  rotate_right
  · have tm {F : Type} [NormedField F] (φ : X.S →+* F)
        (e : ∀ a, X.SeparatesSheets (φ.comp (Subring.inclusion X.le)) l (C * ν) a (t a)) : X.FlagApart ν (C * ν) w φ :=
      fun τ k hk => ⟨(e _ _ (Tow.Over.smul rfl τ)).1, fun σ e₁ e₂ => (e _ _ (Tow.Over.smul rfl τ)).2 σ
        (st k hk ▸ f σ k hk.le e₁) fun c => e₂ (by rw [X.gt_map]; exact Finset.sum_congr rfl fun x _ => by rw [c x])⟩
    exact ⟨fun φ e => tm φ fun a => t1 a _ (Finset.mem_insert_of_mem e),
      fun φ e => tm φ fun a => t2 a _ e, fun φ e => tm φ fun a => t3 a _ e⟩
  · have fi : {v : TowerFrameIndex Φ → X.S | ∃ σ : X.G, X.Fix (l * l ^ (ν - (k + 1))) σ ∧
        v = fun x => σ.1 (X.W (l ^ (ν - (k + 1))) x)}.Finite := (Set.finite_range _).subset fun _ ⟨σ, _, e⟩ => ⟨σ, e.symm⟩
    refine le_trans (le_trans (Set.ncard_le_ncard ?_ (fi.image _)) (Set.ncard_image_le (f := fun v : TowerFrameIndex Φ → X.S =>
      ∑ x, (t (l ^ (ν - (k + 1))) : X.S) ^ (Fintype.equivFin (TowerFrameIndex Φ) x : ℕ) * v x) fi)) (hκ _ hN X _)
    rintro _ ⟨σ, e, rfl⟩
    exact ⟨_, ⟨σ, st k hk ▸ f σ k hk.le e, rfl⟩, (X.gt_map σ _ _).symm⟩
  · refine (X.gt_nice h hN (C₀ * ν) _ _ _ (t0 _) fun m i => by simpa [show Nat.log 2 2 = 1 by norm_num] using hC₀ ν hν X m i 0).mono h
      (Nat.mul_le_mul_right _ (by omega)) ?_
    have : (C₀ + (2 * κ + M + 1) * Fintype.card (TowerFrameIndex Φ)) * ν ≤ C * ν := Nat.mul_le_mul_right _ (by omega)
    nlinarith [Nat.mul_le_mul_left (Fintype.card (TowerFrameIndex Φ)) ν1]

theorem torsionTowerFrame_of_size (hS : TorsionTowerSizeStatement) : TorsionTowerFrameStatement := by
  intro K₀ n g l hp Φ K fam le fin ro p p' _ _ A B B' _ _
  obtain ⟨κ, C, C1, h⟩ := exists_flag hS K₀ n g l Φ K fam le fin ro p p' A B B'
  refine ⟨(2 * (3 * κ + 1) + 1) * C, fun ν hν X hX => ?_⟩
  obtain ⟨w, c, t₁, t₂, t₃⟩ := h ν hν X hX
  obtain ⟨b, cd, tm⟩ := c.frame ⟨fam, le, fin⟩ C1 (Nat.pos_of_ne_zero hν) le_rfl
  exact ⟨b, cd, fun φ e => tm _ φ (t₁ φ e), fun φ e => tm _ φ (t₂ φ e), fun φ e => tm _ φ (t₃ φ e)⟩
theorem torsionTowerFrame_holds : TorsionTowerFrameStatement := torsionTowerFrame_of_size torsionTowerSize_holds

end MumfordTateTateForms.LG
