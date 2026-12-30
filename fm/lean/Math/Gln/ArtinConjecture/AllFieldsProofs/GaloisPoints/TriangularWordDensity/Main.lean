import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TriangularWordDensity.SeriesSubstitution
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TriangularWordDensity.CohenParameters
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TriangularWordDensity.Words
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YThin1
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields.Gal Matrix

section generic
variable {n r : ℕ} {W : Type} {σ : Type} (side : W → Bool)
abbrev Pos (r : ℕ) (n : ℕ) (v : W) : Type := Fin (r + 1) × {q : Fin (n + 1) × Fin (n + 1) // ¬ Out (side v) q.1 q.2}
variable {A B : Type} [CommRing A] [CommRing B]

def Letter (y : (Σ v, Pos side r n v) → A) (v : W) (a : Fin (r + 1)) : Mat n A :=
  Matrix.of fun i k => (1 : Mat n A) i k + if h : ¬ Out (side v) i k then y ⟨v, a, ⟨(i, k), h⟩⟩ else 0

def word (y : (Σ v, Pos side r n v) → A) (v : W) (l : List (Fin r)) : Mat n A :=
  (l.map fun a => Letter side y v a.succ).prod

theorem map_one_entry (φ : A →+* B) (i k : Fin (n + 1)) : φ ((1 : Mat n A) i k) = (1 : Mat n B) i k := by
  rw [one_apply, one_apply, apply_ite φ, map_one, map_zero]

theorem map_Letter (φ : A →+* B) (y : (Σ v, Pos side r n v) → A) (v : W) (a : Fin (r + 1)) :
    φ.mapMatrix (Letter side y v a) = Letter side (fun x => φ (y x)) v a := by
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Letter, of_apply, map_add, apply_dite φ, map_zero]
  rw [map_one_entry]

theorem map_word (φ : A →+* B) (y : (Σ v, Pos side r n v) → A) (v : W) (l : List (Fin r)) :
    φ.mapMatrix (word side y v l) = word side (fun x => φ (y x)) v l := by
  simp only [word, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => map_Letter side φ y v a.succ)

theorem Letter_tri (y : (Σ v, Pos side r n v) → A) (v : W) (a : Fin (r + 1)) :
    Letter side y v a ∈ tri n A (side v) := fun i k h => by
  simp only [Letter, of_apply, dif_neg (not_not.2 h), add_zero]
  exact one_mem_tri i k h

theorem word_tri (y : (Σ v, Pos side r n v) → A) (v : W) (l : List (Fin r)) :
    word side y v l ∈ tri n A (side v) :=
  prod_mem_tri _ fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact Letter_tri side y v a.succ

theorem Letter_inside (y : (Σ v, Pos side r n v) → A) (x : Σ v, Pos side r n v) :
    Letter side y x.1 x.2.1 x.2.2.1.1 x.2.2.1.2 = (1 : Mat n A) x.2.2.1.1 x.2.2.1.2 + y x := by
  obtain ⟨v, a, ⟨⟨i, k⟩, h⟩⟩ := x
  simp [Letter, h]

end generic

open MvPowerSeries in
theorem pow_inj {τ V : Type} [CommRing V] [IsDomain V] (o : τ) :
    Function.Injective fun m : ℕ => (1 + X o : MvPowerSeries τ V) ^ m := by
  classical
  have h0 : ∀ d : ℕ, 0 < d → (1 + X o : MvPowerSeries τ V) ^ d ≠ 1 := fun d hd e => by
    have := congrArg (coeff (Finsupp.single o d)) e
    rw [add_comm, add_pow, map_sum, Finset.sum_eq_single d] at this
    · simp [coeff_X_pow, coeff_one, hd.ne'] at this
    · intro i _ hi
      rw [one_pow, mul_one, mul_comm, ← map_natCast (C (σ := τ) (R := V)), coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      exact fun e => hi (Finsupp.single_injective o e).symm
    · intro h; simp at h
  have hu : IsUnit (1 + X o : MvPowerSeries τ V) := by simp [isUnit_iff_constantCoeff]
  intro a b e
  dsimp only at e
  rcases Nat.lt_trichotomy a b with h | h | h
  · refine absurd ?_ (h0 (b - a) (by omega))
    rw [← (hu.pow a).mul_right_inj, ← pow_add, Nat.add_sub_cancel' h.le, mul_one, e]
  · exact h
  · refine absurd ?_ (h0 (a - b) (by omega))
    rw [← (hu.pow b).mul_right_inj, ← pow_add, Nat.add_sub_cancel' h.le, mul_one, e]

open MvPowerSeries in
set_option maxHeartbeats 1000000 in
theorem words_generic {n r d : ℕ} {W V : Type} [Finite W] [CommRing V] [IsDomain V] (side : W → Bool)
    (hr : (n + 1) * (n + 2) ≤ r) (a : MvPowerSeries ((Σ v, Pos side r n v) ⊕ Fin d) V)
    (h : ∀ (T : Type) (_ : CommRing T) (_ : IsDomain T) (Φ : MvPowerSeries ((Σ v, Pos side r n v) ⊕ Fin d) V →+* T)
      (w : W → List (Fin r)),
      (∀ v, Φ.mapMatrix (Letter side (fun x => MvPowerSeries.X (.inl x)) v 0)
        = Φ.mapMatrix (word side (fun x => MvPowerSeries.X (.inl x)) v (w v))) → Φ a = 0) : a = 0 := by
  classical
  let σ : Type := (Σ v, Pos side r n v) ⊕ Fin d
  let u : Ser σ V := 1 + X none
  let w' : Ser σ V := MvPowerSeries.invOfUnit u 1
  have huw : u * w' = 1 := mul_invOfUnit u 1 (by simp [u])
  have hu : ∀ g : σ → Ser σ V, Good g → sb g u = u := fun g hg => by
    rw [← substitutionHom_apply hg, map_add, map_one, substitutionHom_apply, substitution_X_none hg]
  have hw : ∀ g : σ → Ser σ V, Good g → sb g w' = w' := fun g hg => by
    have := congrArg (substitutionHom hg) huw
    rw [map_mul, map_one, substitutionHom_apply, substitutionHom_apply, hu g hg] at this
    exact (left_inv_eq_right_inv (by rw [mul_comm, huw] : w' * u = 1) this).symm
  have cu : constantCoeff u = 1 := by simp [u]
  have cw : constantCoeff w' = 1 := by simpa [cu] using congrArg constantCoeff huw
  have isK_u : ∀ m : ℕ, IsExtraVariableSeries (u ^ m - 1) := fun m => ⟨by simp [cu], fun g hg => by
    rw [← substitutionHom_apply hg, map_sub, map_pow, map_one, substitutionHom_apply, hu g hg]⟩
  have isK_w : IsExtraVariableSeries (w' - 1) := ⟨by simp [cw], fun g hg => by
    rw [← substitutionHom_apply hg, map_sub, map_one, substitutionHom_apply, hw g hg]⟩
  have isK_z : ∀ m : ℕ, IsExtraVariableSeries ((X none : Ser σ V) * u ^ m) := fun m => ⟨by simp, fun g hg => by
    rw [← substitutionHom_apply hg, map_mul, map_pow, substitutionHom_apply, substitutionHom_apply, hu g hg, substitution_X_none hg]⟩
  let emb : Fin (n + 1) × Fin (n + 2) → Fin r := fun x => Fin.castLE hr (finProdFinEquiv x)
  have hemb : Function.Injective emb := (Fin.castLE_injective hr).comp finProdFinEquiv.injective
  let L : Fin (n + 1) × Fin (n + 2) → Mat n (Ser σ V) := fun x =>
    if h : x.2.1 < n + 1 then single x.1 ⟨x.2.1, h⟩ (X none) else single x.1 x.1 (w' - 1)
  have hL : ∀ x i k, IsExtraVariableSeries (L x i k) := fun x i k => by
    have hz := isK_z 0
    rw [pow_zero, mul_one] at hz
    simp only [L]
    split_ifs <;> · simp only [single, of_apply]; split_ifs <;> first | exact hz | exact isK_w | exact isExtraVariableSeries_zero
  let ent : Fin r → Mat n (Ser σ V) := fun b => if e : ∃ x, emb x = b then L e.choose else 0
  have hent : ∀ x, ent (emb x) = L x := fun x => by
    have e : ∃ y, emb y = emb x := ⟨x, rfl⟩
    simp only [ent, dif_pos e]
    rw [hemb e.choose_spec]
  let η : σ → Ser σ V := Sum.elim (fun x => Fin.cases 0 (fun b => ent b x.2.2.1.1 x.2.2.1.2) x.2.1) 0
  have hη : ∀ q, IsExtraVariableSeries (η q) := by
    rintro (⟨v, c, q⟩ | j)
    · induction c using Fin.cases with
      | zero => exact isExtraVariableSeries_zero
      | succ b =>
        show IsExtraVariableSeries (ent b _ _)
        simp only [ent]; split_ifs
        · exact hL _ _ _
        · exact isExtraVariableSeries_zero
    · exact isExtraVariableSeries_zero
  let P : σ → Prop := fun q => ∃ x, q = .inl x ∧ x.2.1 = 0
  have hP : ∀ x : (Σ v, Pos side r n v), P (.inl x) ↔ x.2.1 = 0 := fun x =>
    ⟨fun ⟨x', h, e⟩ => by cases h; exact e, fun e => ⟨x, rfl, e⟩⟩
  let val : (W → List (Fin r)) → (σ → Ser σ V) → σ → Ser σ V := fun w y => Sum.elim
    (fun x => word side (fun x' => y (.inl x')) x.1 (w x.1) x.2.2.1.1 x.2.2.1.2 - (1 : Mat n (Ser σ V)) x.2.2.1.1 x.2.2.1.2) 0
  have hval : ∀ w y, Good y → Good (val w y) := by
    rintro w y hy (x | j)
    · show constantCoeff (word side _ _ _ _ _ - _) = 0
      have := congrFun (congrFun (map_word side (constantCoeff) (fun x' => y (.inl x')) x.1 (w x.1)) x.2.2.1.1) x.2.2.1.2
      rw [RingHom.mapMatrix_apply, Matrix.map_apply] at this
      rw [map_sub, this, sub_eq_zero]
      have h1 : ∀ a, Letter side (fun x' : (Σ v, Pos side r n v) => constantCoeff (y (.inl x'))) x.1 a = 1 := fun a => by
        ext i k; simp [Letter, hy _]
      simp only [word, h1]
      rw [List.prod_eq_one (by simp)]
      rw [map_one_entry]
    · exact map_zero _
  have hnat : ∀ w (φ : Ser σ V →+* Ser σ V) y q, φ (val w y q) = val w (fun x => φ (y x)) q := by
    rintro w φ y (x | j)
    · show φ (word side _ _ _ _ _ - _) = word side _ _ _ _ _ - _
      have := congrFun (congrFun (map_word side φ (fun x' => y (.inl x')) x.1 (w x.1)) x.2.2.1.1) x.2.2.1.2
      rw [RingHom.mapMatrix_apply, Matrix.map_apply] at this
      rw [map_sub, this]
      rw [map_one_entry]
    · exact map_zero φ
  have hdep : ∀ w y y' q, (∀ x, ¬ P x → y x = y' x) → val w y q = val w y' q := by
    rintro w y y' (x | j) e
    · show word side _ _ _ _ _ - _ = word side _ _ _ _ _ - _
      have : ∀ b : Fin r, Letter side (fun x' => y (.inl x')) x.1 b.succ = Letter side (fun x' => y' (.inl x')) x.1 b.succ := fun b => by
        ext i k
        simp only [Letter, of_apply]
        split_ifs with ho
        · rfl
        · rw [e (.inl ⟨x.1, b.succ, ⟨(i, k), ho⟩⟩) fun h => Fin.succ_ne_zero b ((hP _).1 h)]
      simp only [word, this]
    · rfl
  let Sd : Set (Ser σ V) := Set.range fun m : ℕ => u ^ m - 1
  let So : Set (Ser σ V) := Set.range fun m : ℕ => X none * u ^ m
  let S : σ → Set (Ser σ V) := Sum.elim (fun x => if x.2.2.1.1 = x.2.2.1.2 then Sd else So) (fun _ => Sd)
  have hSd : Sd.Infinite ∧ ∀ c ∈ Sd, IsExtraVariableSeries c :=
    ⟨Set.infinite_range_of_injective fun a b e => pow_inj none (sub_left_injective e), by rintro _ ⟨m, rfl⟩; exact isK_u m⟩
  have hX : (X none : Ser σ V) ≠ 0 := fun e => by
    have := congrArg (coeff (Finsupp.single none 1)) e
    simp [coeff_X] at this
  have hSo : So.Infinite ∧ ∀ c ∈ So, IsExtraVariableSeries c :=
    ⟨Set.infinite_range_of_injective fun a b e => pow_inj none (mul_left_cancel₀ hX e), by rintro _ ⟨m, rfl⟩; exact isK_z m⟩
  have hS : ∀ q, P q → (S q).Infinite ∧ ∀ c ∈ S q, IsExtraVariableSeries c := by
    rintro (x | j) _
    · simp only [S, Sum.elim_inl]; split_ifs <;> assumption
    · exact hSd
  have hit : ∀ c : σ → Ser σ V, (∀ q, P q → c q ∈ S q) → ∃ w, ∀ q, P q → val w η q = c q := by
    intro c hc
    have key : ∀ v, ∃ l : List (Fin r), ∀ i k (ho : ¬ Out (side v) i k),
        word side (fun x' => η (.inl x')) v l i k = (1 : Mat n (Ser σ V)) i k + c (.inl ⟨v, 0, ⟨(i, k), ho⟩⟩) := by
      intro v
      let M : Mat n (Ser σ V) := Matrix.of fun i k => (1 : Mat n (Ser σ V)) i k +
        if ho : ¬ Out (side v) i k then c (.inl ⟨v, 0, ⟨(i, k), ho⟩⟩) else 0
      let lt : Fin r → Mat n (Ser σ V) := fun b => Letter side (fun x' => η (.inl x')) v b.succ
      have mem : ∀ i k, ¬ Out (side v) i k → ∀ m : Ser σ V, (∃ b, ent b = single i k m) →
          1 + single i k m ∈ MonoidHom.mrange (FreeMonoid.lift lt) := by
        rintro i k ho m ⟨b, hb⟩
        refine ⟨FreeMonoid.of b, ?_⟩
        rw [FreeMonoid.lift_eval_of]
        ext a a'
        simp only [lt, Letter, of_apply, Matrix.add_apply]
        congr 1
        by_cases h' : Out (side v) a a'
        · rw [dif_neg (not_not.2 h')]
          simp only [single, of_apply]
          rw [if_neg]
          rintro ⟨rfl, rfl⟩; exact ho h'
        · rw [dif_pos h', ← hb]
          rfl
      have hM : M ∈ MonoidHom.mrange (FreeMonoid.lift lt) := by
        refine mem_words (up := side v) (z := X none) _ huw
          (fun i => mem i i (not_out_self i) _ ⟨emb (i, i.castSucc), ?_⟩)
          (fun i => mem i i (not_out_self i) _ ⟨emb (i, Fin.last _), ?_⟩)
          (fun i k ho _ => mem i k ho _ ⟨emb (i, k.castSucc), ?_⟩) M ?_ ?_ ?_
        · rw [hent]; simp only [L]; rw [dif_pos (show ((i.castSucc : Fin (n + 2)) : ℕ) < n + 1 from i.isLt)]; simp [u]
        · rw [hent]; simp [L]
        · rw [hent]; simp only [L]; rw [dif_pos (show ((k.castSucc : Fin (n + 2)) : ℕ) < n + 1 from k.isLt)]; rfl
        · intro i k ho
          simp only [M, of_apply, dif_neg (not_not.2 ho), add_zero]
          exact one_mem_tri i k ho
        · intro i
          have := hc (.inl ⟨v, 0, ⟨(i, i), not_out_self i⟩⟩) ((hP _).2 rfl)
          simp only [S, Sum.elim_inl, if_true] at this
          obtain ⟨m, hm⟩ := this
          exact ⟨m, by simp only [M, of_apply, dif_pos (not_out_self (up := side v) i), ← hm, one_apply_eq, add_sub_cancel]⟩
        · intro i k ho hik
          have := hc (.inl ⟨v, 0, ⟨(i, k), ho⟩⟩) ((hP _).2 rfl)
          simp only [S, Sum.elim_inl, if_neg hik] at this
          obtain ⟨m, hm⟩ := this
          exact ⟨m, by simp only [M, of_apply, dif_pos ho, ← hm, one_apply_ne hik, zero_add]⟩
      obtain ⟨l, hl⟩ := hM
      refine ⟨FreeMonoid.toList l, fun i k ho => ?_⟩
      rw [FreeMonoid.lift_apply] at hl
      show ((FreeMonoid.toList l).map lt).prod i k = _
      rw [hl]
      simp [M, ho]
    choose l hl using key
    refine ⟨l, ?_⟩
    rintro q ⟨⟨v, b, ⟨⟨i, k⟩, ho⟩⟩, rfl, e⟩
    dsimp only at e
    subst e
    show word side _ v (l v) i k - _ = _
    rw [hl v i k ho]
    simp
  refine dense P η hη val hval hnat hdep S hS hit a fun w => ?_
  let g : σ → Ser σ V := fun q => if P q then val w (fun x => η x + ShiftedVariables x) q else η q + ShiftedVariables q
  have hg : ∀ q, constantCoeff (g q) = 0 := fun q => by
    simp only [g]; split_ifs
    · refine hval w (fun x => η x + ShiftedVariables x) (fun x => ?_) q
      show constantCoeff (η x + X (some x)) = 0
      rw [map_add, (hη x).1, constantCoeff_X, add_zero]
    · simp [(hη q).1, ShiftedVariables]
  have hgs := hasSubst_of_constantCoeff_zero hg
  rw [← substAlgHom_apply hgs]
  refine h (Ser σ V) inferInstance inferInstance (substAlgHom hgs).toRingHom w fun v => ?_
  rw [map_Letter, map_word]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply, subst_X hgs]
  refine Matrix.ext fun i k => ?_
  by_cases ho : Out (side v) i k
  · rw [Letter_tri side _ v 0 i k ho, word_tri side _ v (w v) i k ho]
  have e0 : g (.inl ⟨v, 0, ⟨(i, k), ho⟩⟩) = val w (fun x => η x + ShiftedVariables x) (.inl ⟨v, 0, ⟨(i, k), ho⟩⟩) := if_pos ((hP _).2 rfl)
  have e1 : ∀ b : Fin r, Letter side (fun x' => g (.inl x')) v b.succ =
      Letter side (fun x' => η (.inl x') + ShiftedVariables (.inl x')) v b.succ := fun b => by
    refine Matrix.ext fun i' k' => ?_
    simp only [Letter, of_apply]
    congr 1
    split_ifs with h'
    · rfl
    · refine if_neg fun h => ?_
      exact Fin.succ_ne_zero b ((hP _).1 h)
  show Letter side (fun x' => g (.inl x')) v 0 i k = word side (fun x' => g (.inl x')) v (w v) i k
  rw [show word side (fun x' => g (.inl x')) v (w v) = word side (fun x' => η (.inl x') + ShiftedVariables (.inl x')) v (w v) by
    simp only [word, e1]]
  simp only [Letter, of_apply, dif_pos ho, e0]
  simp [val]

theorem words_dense {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]
    [IsCNL R] [ResFin p R] [IsDomain R] {V : Type} [Fintype V] (side : V → Bool) {r : ℕ}
    (hr : (n + 1) * (n + 2) ≤ r) (M : V → Fin (r + 1) → Mat n R) (ht : ∀ v a, M v a ∈ tri n R (side v))
    (h1 : ∀ v a i l, (M v a - 1) i l ∈ maximalIdeal R) (y : Point R) (hy : (p : R) ∈ y.ker)
    (hd : ∀ z : Point R, (p : R) ∈ z.ker → (∀ v a, (M v a).map z.f = 1) →
      2 * z.dim + Fintype.card V * (r + 1) * ((n + 1) * (n + 2)) ≤ 2 * y.dim) {f : R}
    (hf : ∀ w : V → List (Fin r), f ∈ Ideal.span {x | ∃ v i l, (M v 0 - ((w v).map fun a => M v a.succ).prod) i l = x}) :
    f = 0 := by
  classical
  have hpu : ¬ IsUnit (p : R) := ResFin.p_mem p R
  have hp : (p : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 hpu
  have hchar : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue R), residue_eq_zero_iff]; exact hp)
  have : Finite (ResidueField R) := by
    have := ResFin.finite p R
    exact Finite.of_equiv _ (Ideal.quotEquivOfEq (IsLocalRing.ringJacobson_eq_maximalIdeal R)).toEquiv
  let e : (Σ v, Pos side r n v) → R := fun x => (M x.1 x.2.1 - 1) x.2.2.1.1 x.2.2.1.2
  have he : ∀ x, e x ∈ maximalIdeal R := fun x => h1 _ _ _ _
  have hcard : 2 * Fintype.card (Σ v, Pos side r n v) = Fintype.card V * (r + 1) * ((n + 1) * (n + 2)) := by
    rw [Fintype.card_sigma, Finset.mul_sum, Finset.sum_congr rfl fun v _ => (show _ = (r + 1) * ((n + 1) * (n + 2)) by
      rw [Fintype.card_prod, Fintype.card_fin, ← card_inside (n := n) (side v)]; ring)]
    simp [mul_assoc]
  have hdim : ringKrullDim (R ⧸ (Ideal.span {(p : R)} ⊔ Ideal.span (Set.range e))) + Fintype.card (Σ v, Pos side r n v)
      ≤ ringKrullDim (R ⧸ Ideal.span {(p : R)}) := by
    obtain ⟨d, hd0⟩ := exists_dim (I := Ideal.span {(p : R)} ⊔ Ideal.span (Set.range e))
      (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hp) (span_range_le.2 he))
    obtain ⟨Q, hQ, hJ, hdQ⟩ := exists_prime_dim_le _ d hd0
    have hpQ : (p : R) ∈ Q := hJ (Ideal.mem_sup_left (Ideal.subset_span rfl))
    obtain ⟨dQ, hdQ'⟩ := exists_dim (le_maximalIdeal hQ.ne_top)
    obtain ⟨dy, hdy⟩ := exists_dim (le_maximalIdeal (inferInstance : y.ker.IsPrime).ne_top)
    have hydim : y.dim = dy := by simp only [Point.dim, hdy]; rfl
    have hzdim : (Point.ofPrime Q).dim = dQ := by rw [Point.dim, Point.ker_ofPrime, hdQ']; rfl
    have hz1 : ∀ v a, (M v a).map (Point.ofPrime Q).f = 1 := fun v a => by
      ext i k
      have hm : (M v a - 1) i k ∈ (Point.ofPrime Q).ker := by
        rw [Point.ker_ofPrime]
        by_cases ho : Out (side v) i k
        · rw [(tri n R (side v)).sub_mem (ht v a) one_mem_tri i k ho]; exact Q.zero_mem
        · exact hJ (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨v, a, ⟨(i, k), ho⟩⟩, rfl⟩))
      rw [Point.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero] at hm
      rw [Matrix.map_apply, hm, map_one_entry]
    have key := hd (Point.ofPrime Q) (by rw [Point.ker_ofPrime]; exact hpQ) hz1
    rw [hzdim, hydim, ← hcard] at key
    rw [hdQ'] at hdQ
    norm_cast at hdQ
    rw [hd0]
    refine le_trans ?_ (dim_quot_anti (((Ideal.span_singleton_le_iff_mem _).2 hy).trans Ideal.le_radical))
    rw [hdy]
    norm_cast
    omega
  obtain ⟨C, _, _, d, φ, hφf, hφi, hφe⟩ := exists_cohen_param p e he hdim
  by_contra hf0
  obtain ⟨a, ha0, b, hb⟩ : ∃ a, a ≠ 0 ∧ f ∣ φ a := by
    by_contra hno
    push Not at hno
    have hz : (Ideal.span {f}).comap φ = ⊥ := (Submodule.eq_bot_iff _).2 fun a ha => by
      by_contra h
      exact hno a h (Ideal.mem_span_singleton.1 ha)
    have hint := hφf.to_isIntegral
    algebraize [φ]
    have := Ideal.eq_bot_of_comap_eq_bot (R := MvPowerSeries ((Σ v, Pos side r n v) ⊕ Fin d) C) hz
    exact hf0 (Ideal.span_singleton_eq_bot.1 this)
  refine ha0 (words_generic side hr a fun T _ _ Φ w hw => ?_)
  have : (RingHom.ker Φ).IsPrime := RingHom.ker_isPrime Φ
  obtain ⟨Q, hQ⟩ := hφf.to_isIntegral.comap_surjective hφi ⟨RingHom.ker Φ, this⟩
  have hQ' : Q.asIdeal.comap φ = RingHom.ker Φ := congrArg PrimeSpectrum.asIdeal hQ
  rw [← RingHom.mem_ker, ← hQ', Ideal.mem_comap, hb]
  refine Ideal.mul_mem_right _ _ (Ideal.span_le.2 ?_ (hf w))
  rintro _ ⟨v, i, l, rfl⟩
  have eM : ∀ c, φ.mapMatrix (Letter side (fun x => MvPowerSeries.X (.inl x)) v c) = M v c := fun c => by
    rw [map_Letter]
    ext i k
    simp only [hφe, Letter, of_apply]
    by_cases ho : Out (side v) i k
    · rw [dif_neg (not_not.2 ho), add_zero, one_mem_tri i k ho, ht v c i k ho]
    · rw [dif_pos ho]; simp [e]
  have eW : φ.mapMatrix (word side (fun x => MvPowerSeries.X (.inl x)) v (w v)) = ((w v).map fun a => M v a.succ).prod := by
    rw [word, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun c _ => eM c.succ)
  rw [← eM 0, ← eW, ← map_sub, RingHom.mapMatrix_apply, Matrix.map_apply, SetLike.mem_coe, ← Ideal.mem_comap, hQ',
    RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
  exact congrFun (congrFun (hw v) i) l

end ArtinAllFieldsProofs.YThin1
