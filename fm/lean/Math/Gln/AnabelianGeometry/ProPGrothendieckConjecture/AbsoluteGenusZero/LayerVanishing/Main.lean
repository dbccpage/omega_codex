import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Homomorphisms

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative PadicInt
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c : Cusp₂ S} {e : Cusp₂ S → ℤ_[p]} {ψ ψ' : P → ℤ_[p]}
theorem l1_zero (a : Cusp₂ S) : a.1 0 = 1 := by simpa using cusp_map_add a 0 0
theorem l1_zpow (a : Cusp₂ S) (s) (n : ℤ) : a.1 (n * s) = a.1 s ^ n := by
  obtain ⟨i, q, h⟩ := a.2
  rw [h, h, conj_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]
theorem l1_pow (a : Cusp₂ S) (s) (n : ℕ) : a.1 (n * s) = a.1 s ^ n := by simpa using l1_zpow a s n
theorem cuspGenerator_eq_apply_pow {k : ℕ} (h : ∀ t, a.1 t ∈ O ↔ (p : ℤ_[p]) ^ k ∣ t) : gn O a = a.1 (p ^ k) := by
  have : O.relIndex (Subgroup.zpowers (a.1 1)) = p ^ k := by
    rw [← Subgroup.range_zpowersHom, ← Subgroup.index_comap, show O.comap (zpowersHom P (a.1 1)) = (AddSubgroup.zmultiples ((p : ℤ) ^ k)).toSubgroup from Subgroup.ext fun n => by
      rw [Subgroup.mem_comap, zpowersHom_apply, ← l1_zpow, h, mul_one, pow_p_dvd_int_iff]
      exact Int.mem_zmultiples_iff.symm, AddSubgroup.index_toSubgroup, Int.index_zmultiples]
    simp
  rw [gn, this, ← l1_pow]; simp
theorem locallyConstant_hom_eq_of_eq_on_basis {I : Type} {x : I → P} (fe : IsFreeProPOn p O x) {D : Type} [CommRing D] [Finite D] (pg : IsPGroup p (Multiplicative D)) (φ : ℤ_[p] →+* D) (l : IsLocallyConstant φ) (s : IsCuspCharacter O e ψ)
    (t : O →* Multiplicative D) (u : IsLocallyConstant t) (h : ∀ i (y : O), y = x i → t y = ofAdd (φ (ψ (x i)))) (y : O) : t y = ofAdd (φ (ψ y)) :=
  DFunLike.congr_fun ((fe.2 _ pg fun j => ofAdd (φ (ψ (x j)))).unique (y₁ := t)
    (y₂ := MonoidHom.mk' (fun y => ofAdd (φ (ψ y))) fun y z => by rw [Subgroup.coe_mul, s.2.1 _ y.2 _ z.2, map_add, ofAdd_add])
    ⟨u, h⟩ ⟨(l.comp_continuous s.1.domRestrict).comp ofAdd, fun j y e => congrArg (fun z => ofAdd (φ (ψ z))) e⟩) y
theorem exists_cuspCharacter_of_isFreeProPOn {I : Type} {x : I → P} (fe : IsFreeProPOn p O x) (v : I → ℤ_[p]) : ∃ ψ : P → ℤ_[p], IsCuspCharacter O (fun a : Cusp₂ S => ψ (gn O a)) ψ ∧ ∀ i, ψ (x i) = v i := by
  obtain ⟨Φ, c, m, h⟩ := exists_shift_cocycle_with_values fe (ψ := fun _ => 0) continuousOn_const (by simp) 0 v
  exact ⟨(Φ · 0), ⟨c 0, fun y u z w => (m y u z w 0).trans (by rw [map_zero, sub_zero]), fun _ => rfl⟩, fun i => (h i 0).trans (if_pos rfl)⟩
theorem l1_sum {A : Type} [AddCommMonoid A] {T T' : Finset (Cusp₂ S)} (t : IsCuspTransversal O T) (t' : IsCuspTransversal O T') (e : Cusp₂ S → A) (h : ∀ a b, SameCuspClass O a b → e a = e b) : ∑ b ∈ T, e b = ∑ b ∈ T', e b := by
  choose f u v using t
  choose g u' v' using t'
  exact Finset.sum_nbij' g f (fun a _ => (u' a).1) (fun a _ => (u a).1) (fun a m => (v _ a ⟨m, (u' a).2.symm⟩).symm) (fun a m => (v' _ a ⟨m, (u a).2.symm⟩).symm) fun a _ => h _ _ (u' a).2
theorem l1_mem (s : IsCuspCharacter O (dv O a b) (ps O a b)) (n y) : y ∈ sb O a b n ↔ y ∈ O ∧ (p : ℤ_[p]) ^ n ∣ ps O a b y := ⟨fun m => by
  induction m using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨one_mem _, by simp [s.one]⟩
  | mul x y _ _ h k => exact ⟨mul_mem h.1 k.1, s.2.1 _ h.1 _ k.1 ▸ dvd_add h.2 k.2⟩
  | inv x _ h => exact ⟨inv_mem h.1, s.inv h.1 ▸ dvd_neg.2 h.2⟩, fun h => Subgroup.subset_closure h⟩
variable [IsTopologicalGroup P] (op : IsOpen (O : Set P))
include op
theorem l1_cusp (a : Cusp₂ S) : ∃ k : ℕ, gn O a = a.1 (p ^ k) ∧ (∀ t, a.1 t ∈ O ↔ (p : ℤ_[p]) ^ k ∣ t) ∧ ∀ e ψ t, IsCuspCharacter O e ψ → ψ (a.1 (p ^ k * t)) = t * e a := by
  let J : Ideal ℤ_[p] :=
    { carrier := {t | a.1 t ∈ O}
      add_mem' := fun h k => by simpa [cusp_map_add] using mul_mem h k
      zero_mem' := by simp [l1_zero]
      smul_mem' := fun s t h => (denseRange_natCast (p := p)).induction_on (p := fun s => a.1 (s * t) ∈ O) s
        ((O.isClosed_of_isOpen op).preimage ((cusp_continuous a).comp (continuous_id.mul continuous_const))) fun n => by rw [l1_pow]; exact pow_mem h n }
  obtain ⟨k, h⟩ := ideal_eq_span_pow_p (s := J) fun z => by
    have o : IsOpen (J : Set ℤ_[p]) := op.preimage (cusp_continuous a)
    obtain ⟨ε, q, w⟩ := Metric.isOpen_iff.1 o 0 J.zero_mem
    obtain ⟨k, u⟩ := exists_pow_neg_lt p q
    have : (p : ℤ_[p]) ^ k ∈ J := w (by simpa using u)
    exact pow_ne_zero k (prime_p (p := p)).ne_zero ((Submodule.eq_bot_iff J).1 z _ this)
  have m : ∀ t, a.1 t ∈ O ↔ (p : ℤ_[p]) ^ k ∣ t := fun t => by rw [← Ideal.mem_span_singleton, ← h]; rfl
  refine ⟨k, cuspGenerator_eq_apply_pow m, m, fun e ψ t s => (denseRange_natCast (p := p)).induction_on (p := fun t => ψ (a.1 (p ^ k * t)) = t * e a) t
    (isClosed_eq (s.1.comp_continuous ((cusp_continuous a).comp (continuous_const.mul continuous_id)) fun t => (m _).2 (dvd_mul_right _ _)) (continuous_id.mul continuous_const)) fun n => ?_⟩
  induction n with
  | zero => simp [l1_zero, s.one]
  | succ n i => rw [Nat.cast_succ, mul_add, cusp_map_add, s.2.1 _ ((m _).2 (dvd_mul_right _ _)) _ ((m _).2 (dvd_mul_right _ _)), i, mul_one, ← cuspGenerator_eq_apply_pow m, s.2.2]; ring
theorem l1_gm (a : Cusp₂ S) : gn O a ∈ O := by obtain ⟨n, h, m, -⟩ := l1_cusp op a; exact h ▸ (m _).2 dvd_rfl
theorem cuspGenerator_smul (a : Cusp₂ S) {y} (m : y ∈ O) : gn O (y • a) = y * gn O a * y⁻¹ := by
  obtain ⟨n, h, u, -⟩ := l1_cusp op a
  rw [h, cuspGenerator_eq_apply_pow (k := n) fun t => ((O.mul_mem_cancel_right (inv_mem m)).trans (O.mul_mem_cancel_left m)).trans (u t)]; rfl
theorem l1_cls (s : IsCuspCharacter O e ψ) (a b : Cusp₂ S) (h : SameCuspClass O a b) : e a = e b := by
  obtain ⟨y, m, rfl⟩ := h
  rw [← s.2.2, ← s.2.2, cuspGenerator_smul op _ m, s.cj m (l1_gm op _)]
theorem l1_ram (s : IsCuspCharacter O (dv O a b) (ps O a b)) (n) (h : ¬ SameCuspClass O a b) (c : Cusp₂ S) : (ThreeDistinctCuspClasses O a b c → gn (sb O a b n) c = gn O c) ∧ (¬ ThreeDistinctCuspClasses O a b c → gn (sb O a b n) c = gn O c ^ p ^ n ∧ ∀ c', SameCuspClass O c' c → SameCuspClass (sb O a b n) c' c) := by
  obtain ⟨k, g, m, l⟩ := l1_cusp op c
  refine ⟨fun t => g ▸ cuspGenerator_eq_apply_pow fun x => ?_, fun t => ?_⟩
  · rw [l1_mem s, m, and_iff_left_iff_imp]
    rintro ⟨x, rfl⟩
    simp [l _ _ _ s, t.dv]
  have u : dv O a b c * dv O a b c = 1 := by
    by_cases i : SameCuspClass O c a
    · simp [dv, i, mt i.symm.trans h]
    · simp [dv, i, not_not.1 fun j => t ⟨h, i, j⟩]
  refine ⟨?_, ?_⟩
  · rw [g, ← l1_pow, Nat.cast_pow, ← pow_add, add_comm]
    refine cuspGenerator_eq_apply_pow fun x => ?_
    rw [l1_mem s, m, pow_add]
    constructor
    · rintro ⟨⟨x, rfl⟩, v⟩
      rw [l _ _ _ s, (IsUnit.of_mul_eq_one _ u).dvd_mul_right] at v
      exact mul_dvd_mul_left _ v
    · rintro ⟨x, rfl⟩
      rw [mul_assoc, l _ _ _ s, mul_assoc]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro _ ⟨y, v, rfl⟩
    have w := (m _).2 (dvd_mul_right _ (-ps O a b y * dv O a b c))
    exact ⟨_, (l1_mem s _ _).2 ⟨mul_mem v w, by rw [s.2.1 _ v _ w, l _ _ _ s, mul_assoc, u]; simp⟩, by rw [mul_smul, cusp_smul_self]⟩
omit op in
theorem layerProperties_of_isGenusZeroSubgroup (fb : FreeBasisChange) (g : IsGenusZeroSubgroup S O) : LayerProperties S O := by
  obtain ⟨op, T, o, t, l, mo, fe, z⟩ := g
  have sm : ∀ (T' : Finset (Cusp₂ S)) e ψ, IsCuspTransversal O T' → IsCuspCharacter O e ψ → ∑ b ∈ T', e b = 0 := fun T' e ψ t' s => (l1_sum t' t e (l1_cls op s)).trans (z e ψ s)
  have ex : ∀ T' e, IsCuspTransversal O T' → (∀ a b : Cusp₂ S, SameCuspClass O a b → e a = e b) → ∑ b ∈ T', e b = 0 → ∃ ψ, IsCuspCharacter O e ψ := fun T' e t' c h => by
    obtain ⟨ψ, s, v⟩ := exists_cuspCharacter_of_isFreeProPOn (S := S) fe fun b => e b.1
    have w := z _ _ s
    rw [l1_sum t' t e c] at h
    rw [← h, ← T.add_sum_erase _ mo, ← T.add_sum_erase _ mo, Finset.sum_congr rfl fun b m => v ⟨b, m⟩, add_left_inj] at w
    refine ⟨ψ, s.1, s.2.1, fun a => ?_⟩
    obtain ⟨b, ⟨m, u⟩, -⟩ := t a
    refine (l1_cls op s a b u).trans (.trans ?_ (c a b u).symm)
    obtain rfl | n := eq_or_ne b o
    exacts [w, v ⟨b, Finset.mem_erase.2 ⟨n, m⟩⟩]
  have s : ∀ a b : Cusp₂ S, IsCuspCharacter O (dv O a b) (ps O a b) := fun a b => Classical.epsilon_spec (ex T _ t (fun x y h => by
    have : ∀ c, SameCuspClass O x c ↔ SameCuspClass O y c := fun c => ⟨h.symm.trans, h.trans⟩
    simp only [dv, this]) (by
      have : ∀ a, ∑ c ∈ T, (if SameCuspClass O c a then (1 : ℤ_[p]) else 0) = 1 := fun a => by
        obtain ⟨b, ⟨m, u⟩, w⟩ := t a
        rw [Finset.sum_eq_single_of_mem b m fun c i n => if_neg fun f => n (w c ⟨i, f.symm⟩), if_pos u.symm]
      simp only [dv, Finset.sum_sub_distrib, this, sub_self]))
  have fr : ∀ (T' : Finset (Cusp₂ S)), IsCuspTransversal O T' → ∀ o ∈ T', IsFreeProPOn p O fun b : T'.erase o => gn O b.1 := fun T' t' o' m' => by
    refine fb p P _ _ O _ _ fe ?_ (fun _ => l1_gm op _) fun χ c h => ?_
    · have := l1_sum t' t (fun _ => 1) fun _ _ _ => rfl
      simp only [← Finset.card_eq_sum_ones] at this
      simp only [Fintype.card_coe, Finset.card_erase_of_mem, mo, m', this, le_refl]
    have pg : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
    let φ := (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).comp (toZModPow 1)
    obtain ⟨ψ, s, v⟩ := exists_cuspCharacter_of_isFreeProPOn (S := S) fe fun b => ((toAdd (χ ⟨_, fe.1 b⟩)).val : ℕ)
    have q := locallyConstant_hom_eq_of_eq_on_basis fe pg φ ((isLocallyConstant_toZModPow₅ 1).comp _) s χ c fun i y j => by
      rw [v, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]; exact congrArg χ (Subtype.ext j)
    have u : ∀ b ∈ T'.erase o', φ (ψ (gn O b)) = 0 := fun b m => (q ⟨_, l1_gm op b⟩).symm.trans (h ⟨b, m⟩ _ rfl)
    have w := congrArg φ (sm T' _ _ t' s)
    rw [map_zero, map_sum, ← T'.add_sum_erase _ m', Finset.sum_eq_zero u, add_zero] at w
    refine (fe.2 _ pg fun _ => 1).unique ⟨c, fun i y j => ?_⟩ ⟨.const 1, fun _ _ _ => rfl⟩
    obtain ⟨b, ⟨m, x⟩, -⟩ := t' i.1
    rw [q, j, l1_cls op s _ b x]
    obtain rfl | n := eq_or_ne b o'
    exacts [w, u b (Finset.mem_erase.2 ⟨n, m⟩)]
  refine ⟨fr, ex, sm, fun e ψ ψ' h h' y m => ext_of_toZModPow.1 fun k => ?_, s, l1_cusp op, fun a e ψ h n y m f => ext_of_toZModPow.1 fun k => ?_, fun a b => l1_mem (s a b), fun a b => l1_ram op (s a b)⟩
  · have pg : IsPGroup p (Multiplicative (ZMod (p ^ k))) := .of_card (n := k) (by simp)
    obtain ⟨χ, ⟨c, v⟩, -⟩ := fe.2 _ pg fun b => ofAdd (toZModPow k (e b.1))
    exact (locallyConstant_hom_eq_of_eq_on_basis fe pg _ (isLocallyConstant_toZModPow₅ k) h χ c (fun i y j => h.2.2 _ ▸ v i y j) ⟨y, m⟩).symm.trans (locallyConstant_hom_eq_of_eq_on_basis fe pg _ (isLocallyConstant_toZModPow₅ k) h' χ c (fun i y j => h'.2.2 _ ▸ v i y j) ⟨y, m⟩)
  · obtain ⟨b, ⟨i, u⟩, -⟩ := t a
    rw [l1_cls op h a b u, ← h.2.2] at n
    obtain ⟨x, j, rfl⟩ := u.symm
    obtain ⟨c, v, w⟩ := Finset.exists_mem_ne (s := T) (by omega) (x • a)
    obtain ⟨Φ, -, A, B⟩ := exists_shift_cocycle_with_values (fr T t c v) h.1 h.2.1 k fun _ => 1
    have B := B ⟨_, Finset.mem_erase.2 ⟨w.symm, i⟩⟩
    have q := mul_mem (mul_mem j m) (inv_mem j)
    have C := cuspGenerator_smul op (x • a) q
    rw [mul_smul, inv_smul_smul, mul_smul, f, eq_mul_inv_iff_mul_eq] at C
    have D := A _ (l1_gm op (x • a)) _ q 0
    rw [C, A _ q _ (l1_gm op _), n, map_zero, sub_zero, B, B, if_pos rfl, add_comm, add_left_inj, h.cj j m, zero_sub, ite_eq_left_iff] at D
    rw [map_zero]
    exact neg_eq_zero.1 (not_not.1 fun E => zero_ne_one (D E))
omit op in
theorem l1_of (_fp : FreeMapsToProP) (fb : FreeBasisChange) : L1 := fun _ _ _ _ _ _ _ _ _ g => layerProperties_of_isGenusZeroSubgroup fb g
end ProPGrothendieck.AbsoluteGenusZero
