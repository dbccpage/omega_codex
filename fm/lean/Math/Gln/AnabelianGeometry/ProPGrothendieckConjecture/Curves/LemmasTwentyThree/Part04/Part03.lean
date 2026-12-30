import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₄ {F : Type} [Field F] (V : ValuationSubring F) (x : F) : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  by_cases h : x = 0
  · simp [h]
  · have n : 0 < V.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h)
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ n, not_le]
    simp [h]
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {U : OpenSubgroup Y.Q} {W : ResidueDisc₂ T.KK} {s : T.KK}
  {sA : s ∈ W.A} {φ : W.A →+* (Qb p)⟦X⟧} (H : dmH v D (fx _ T.af U) W s sA φ)
include H
theorem Sz_of_mem_iff_on_fixedField {V V' : ValuationSubring T.KK} (z : PlaceLiesInLocalDisc p W V) (pl : IsPlaceTrivialOnConstants (Qb p) V') (e : ∀ a ∈ fx (Qb p) T.af U, a ∈ V' ↔ a ∈ V) : PlaceLiesInLocalDisc p W V' :=
  ⟨pl, fun a m => (z.2 a m).imp fun c o => ⟨by
    have := o.1
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₄] at this ⊢
    rwa [e _ (inv_mem (sub_mem ((H.mem a).1 m).1 (IntermediateField.algebraMap_mem _ c)))], o.2⟩⟩
theorem valuation_le_valuation_parameter_sub_const {K : Subgroup Y.Q} (ur : B.IsUnbranchedOverDisc T K U W) {V : ValuationSubring T.KK} (z : PlaceLiesInLocalDisc p W V) {c : Qb p} (l : V.valuation (s - algebraMap _ _ c) < 1) {x : T.KK} (hx : ∀ d ∈ K, T.af d x = x)
    (lt : V.valuation x < 1) : V.valuation x ≤ V.valuation (s - algebraMap _ _ c) :=
  A.P.valuation_le_of_fixed_by_inertia T U z.1 (H.loc V c z l).1 (fun V' pl' e d hd kv => hx d (ur V' (Sz_of_mem_iff_on_fixedField H z pl' e) d hd kv)) lt
omit H
variable (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {τ : U.toSubgroup →* Multiplicative ℤ_[p]} {k : ℕ} {y : T.KK}
theorem Km_mul_of_mem_fixedField (h : Km T ζ τ k y) {g : T.KK} (m : g ∈ fx (Qb p) T.af U) (g0 : g ≠ 0) : Km T ζ τ k (y * g) :=
  ⟨mul_ne_zero h.1 g0, fun d => by rw [map_mul, h.2, (tower_mem_fixedField_iff T _ g).1 m d d.2, smul_mul_assoc]⟩
include hz
theorem af_eq_self_of_Km_of_mem_ker (h : Km T ζ τ k y) : ∀ d ∈ τ.ker.map U.toSubgroup.subtype, T.af d y = y := by
  rintro _ ⟨d, hd, rfl⟩
  exact (g2_kf hz h d).2 (by rw [show τ d = 1 from hd]; simp)
theorem zeta_add_pow_pow_eq (k j : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (hz _).2, i]
theorem Km_pow_of_Km_add {j : ℕ} (h : Km T ζ τ (k + j) y) : Km T ζ τ k (y ^ p ^ j) := ⟨pow_ne_zero _ h.1, fun d => by
  rw [map_pow, h.2, smul_pow, pow_right_comm, zeta_add_pow_pow_eq hz, g2_ap (hz k).1.1 ((pow_dvd_pow _ (Nat.le_add_right k j)).trans (g2_as _ _))]⟩
open Classical in
theorem exists_Km_pow_eq_smul_of_h0P (H : dmH v D (fx _ T.af U) W s sA φ) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (ur : B.IsUnbranchedOverDisc T (τ.ker.map U.toSubgroup.subtype) U W) {γ : Qb p} (γ0 : γ ≠ 0) {ε : T.KK} (ε0 : ε ≠ 0)
    (e1 : ε ∈ W.A) (e2 : ε⁻¹ ∈ W.A) : ∀ (n : ℕ) (la lb : Multiset (Qb p)) (y : T.KK), la.card + lb.card = n → (∀ c ∈ la, ‖c‖ < 1) → (∀ c ∈ lb, ‖c‖ < 1) → Km T ζ τ k y →
      y ^ p ^ k * h0P s lb = γ • (h0P s la * ε) → ∃ y', Km T ζ τ k y' ∧ y' ^ p ^ k = γ • ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro la lb y hn ha hb hy e
    by_cases h0 : la + lb = 0
    · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h0
      exact ⟨y, hy, by simpa [h0_zero] using e⟩
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h0
    have c1 : ‖c‖ < 1 := (Multiset.mem_add.1 hc).elim (ha c) (hb c)
    obtain ⟨V, z, l⟩ := H.pt c c1
    have sc0 : s - algebraMap _ T.KK c ≠ 0 := fun o => by
      have := expansion_parameter_sub_const_eq_X_sub_C H vc c1.le
      rw [show (⟨s, sA⟩ - ⟨_, algebraMap_mem_discRing_of_norm_le_one H vc c1.le⟩ : W.A) = 0 from Subtype.ext o, map_zero] at this
      simpa using congrArg (coeff 1) this
    have π0 : 0 < V.valuation (s - algebraMap _ T.KK c) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 sc0)
    have scL : s - algebraMap _ T.KK c ∈ fx (Qb p) T.af U := sub_mem ((H.mem s).1 sA).1 (IntermediateField.algebraMap_mem _ c)
    have vε : V.valuation ε = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (((H.mem _).1 e1).2.2 V z)) (by
      have := (V.valuation_le_one_iff _).2 (((H.mem _).1 e2).2.2 V z)
      rw [map_inv₀] at this
      exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ε0))).1 this)
    have ve : V.valuation y ^ p ^ k * V.valuation (s - algebraMap _ T.KK c) ^ lb.count c = V.valuation (s - algebraMap _ T.KK c) ^ la.count c := by
      have := congrArg V.valuation e
      rwa [map_mul, map_pow, valuation_h0P_eq_pow_count z.1 l, Algebra.smul_def, map_mul, map_mul, valuation_algebraMap_eq_one_of_place z.1 γ0, valuation_h0P_eq_pow_count z.1 l, vε, one_mul, mul_one] at this
    have pk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
    have big : ∀ (x : T.KK) (m : ℕ), (∀ d ∈ τ.ker.map U.toSubgroup.subtype, T.af d x = x) → 1 ≤ m → V.valuation x ^ p ^ k = V.valuation (s - algebraMap _ T.KK c) ^ m → p ^ k ≤ m := fun x m fx m1 q => by
      have lx : V.valuation x < 1 := by
        by_contra o
        have := one_le_pow₀ (not_lt.1 o) (n := p ^ k)
        rw [q] at this
        exact absurd this (not_le.2 (pow_lt_one₀ π0.le l (by omega)))
      exact (pow_le_pow_iff_right_of_lt_one₀ π0 l).1 (q ▸ pow_le_pow_left₀ zero_le (valuation_le_valuation_parameter_sub_const H ur z l fx lx) _)
    have hP : ∀ l' : Multiset (Qb p), h0P s (Multiset.replicate (p ^ k) c + l') = (s - algebraMap _ T.KK c) ^ p ^ k * h0P s l' := fun l' => by simp [h0P]
    by_cases ca : c ∈ la <;> by_cases cb : c ∈ lb
    · obtain ⟨la', rfl⟩ := Multiset.exists_cons_of_mem ca
      obtain ⟨lb', rfl⟩ := Multiset.exists_cons_of_mem cb
      refine ih (la'.card + lb'.card) (by simp at hn; omega) la' lb' y rfl (fun x m => ha x (Multiset.mem_cons_of_mem m)) (fun x m => hb x (Multiset.mem_cons_of_mem m)) hy ?_
      rw [h0_cons, h0_cons, Algebra.smul_def] at e
      rw [Algebra.smul_def]
      exact mul_left_cancel₀ sc0 (by linear_combination e)
    · rw [Multiset.count_eq_zero_of_notMem cb, pow_zero, mul_one] at ve
      obtain ⟨la', rfl⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 (big y _ (af_eq_self_of_Km_of_mem_ker hz hy) (Multiset.one_le_count_iff_mem.2 ca) ve))
      refine ih (la'.card + lb.card) (by simp at hn; omega) la' lb (y * (s - algebraMap _ T.KK c)⁻¹) rfl (fun x m => ha x (Multiset.mem_add.2 (Or.inr m))) hb (Km_mul_of_mem_fixedField hy (inv_mem scL) (inv_ne_zero sc0)) ?_
      rw [hP, Algebra.smul_def] at e
      rw [Algebra.smul_def, mul_pow, inv_pow]
      refine mul_left_cancel₀ (pow_ne_zero (p ^ k) sc0) ?_
      have i := mul_inv_cancel₀ (pow_ne_zero (p ^ k) sc0)
      linear_combination e + y ^ p ^ k * h0P s lb * i
    · rw [Multiset.count_eq_zero_of_notMem ca, pow_zero] at ve
      have q : V.valuation y⁻¹ ^ p ^ k = V.valuation (s - algebraMap _ T.KK c) ^ lb.count c := by
        rw [map_inv₀, inv_pow]; exact inv_eq_of_mul_eq_one_right ve
      obtain ⟨lb', rfl⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 (big y⁻¹ _ (fun d hd => by rw [map_inv₀, af_eq_self_of_Km_of_mem_ker hz hy d hd]) (Multiset.one_le_count_iff_mem.2 cb) q))
      refine ih (la.card + lb'.card) (by simp at hn; omega) la lb' (y * (s - algebraMap _ T.KK c)) rfl ha (fun x m => hb x (Multiset.mem_add.2 (Or.inr m))) (Km_mul_of_mem_fixedField hy scL sc0) ?_
      rw [hP] at e
      rw [← e, mul_pow]; ring
    · exact ((Multiset.mem_add.1 hc).elim ca cb).elim
end ProPGrothendieck.CurveTowers.W
