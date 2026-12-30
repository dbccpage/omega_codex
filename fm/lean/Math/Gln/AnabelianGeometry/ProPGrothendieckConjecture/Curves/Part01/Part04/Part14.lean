import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {W : ValuationSubring X.E} {a t : X.E}
section
variable {V V' U U' : Subgroup X.F} {I J : Type} {S : I → ValuationSubring X.E} {S' : J → ValuationSubring X.E} {z z' : X.E}
theorem logForms_mono (l : z ∈ Lo X V S U t) (le : V' ≤ V) (o : ∀ W, PlaceCondition X U' S' W → PlaceCondition X U S W) : z ∈ Lo X V' S' U' t :=
  ⟨l.1.imp fun _ u => ⟨fun γ m => u.1 γ (le m), u.2⟩, fun W w => l.2 W (o W w)⟩
theorem Of_of_Of_top_of_translates (w : PlaceCondition X ⊤ S W) (o : ∀ j, ∃ i, ∃ δ : X.F, S' j = δ • S i) : PlaceCondition X V S' W := ⟨w.1, fun j γ _ e => by
  obtain ⟨i, δ, u⟩ := o j
  exact w.2 i (γ * δ) trivial (by rw [mul_smul, ← u, e])⟩
theorem add_mem_Lo (l : z ∈ Lo X V S U t) (l' : z' ∈ Lo X V S U t) : z + z' ∈ Lo X V S U t := by
  have n : ∀ z ∈ Lo X V S U t, ∃ f ∈ levelSubfield X V, f ≠ 0 ∧ z * t = X.d f / f := fun z ⟨⟨f, u, e⟩, _⟩ => by
    obtain rfl | o := eq_or_ne f 0
    exacts [⟨1, one_mem _, one_ne_zero, by simp [e]⟩, ⟨f, u, o, e⟩]
  obtain ⟨f, u, o, e⟩ := n z l
  obtain ⟨f', u', o', e'⟩ := n z' l'
  refine ⟨⟨f * f', mul_mem u u', ?_⟩, fun W w => add_mem (l.2 W w) (l'.2 W w)⟩
  rw [add_mul, e, e', X.d.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
variable (h : lhK X t)
include h
theorem one_mem_logForms : 1 ∈ Lo X V S U t := ⟨h.tf.imp fun _ u => ⟨mem_levelSubfield_of_mem_top u.1, (one_mul t).trans u.2⟩, fun _ _ => one_mem _⟩
theorem add_natCast_mem_Lo (l : z ∈ Lo X V S U t) : ∀ n : ℕ, z + n ∈ Lo X V S U t
  | 0 => by simpa
  | n + 1 => by rw [Nat.cast_succ, ← add_assoc]; exact add_mem_Lo (add_natCast_mem_Lo l n) (one_mem_logForms h)
theorem smul_mem_Lo_top (l : z ∈ Lo X V S ⊤ t) (δ : X.F) : δ • z ∈ Lo X V S ⊤ t := by
  obtain ⟨⟨f, u, e⟩, v⟩ := l
  refine ⟨⟨δ • f, h.fs δ u, by rw [h.ok.2.2.2.2.2.1, ← smul_div₀', ← e, smul_mul', h.ft δ trivial]⟩, fun W w => ?_⟩
  have := v (δ⁻¹ • W) ⟨place_smul_group_element _ w.1, fun i ε _ e => w.2 i (δ * ε) trivial ((mul_smul _ _ _).trans (eq_inv_smul_iff.1 e))⟩
  rwa [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at this
theorem mem_place_of_Dv_nonneg {d : I → ℤ} (v : HasDivisor₂ X V S d a) (w : IsPlaceTrivialOnConstants X.k W) (o : ∀ i (δ : X.F), δ • S i = W → 0 ≤ d i) : a ∈ W := by
  obtain u | ⟨i, δ, m, rfl⟩ := placeCondition_or_exists_smul_eq V S w
  · exact (mem_and_inv_mem_of_valuation_eq_one (v.2.2 W u)).1
  obtain ⟨s, u⟩ := h.pa (S i) (inv_smul_smul δ (S i) ▸ place_smul_group_element δ⁻¹ w)
  refine (mem_smul_iff_of_mem_levelSubfield v.1 m).2 ((ValuationSubring.valuation_le_one_iff _ _).1 ?_)
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (o i δ rfl)
  rw [v.2.1 i s u, e, zpow_natCast]
  exact pow_le_one' u.2.2.1.le n
theorem exists_smul_sub_eq_algebraMap_of_artinSchreier {Z : X.E} (f : X.IsFixedBySubgroup₆ ⊤ (Z ^ p - Z)) (δ : X.F) : ∃ c, δ • Z - Z = algebraMap X.k X.E c := h.ct _ fun W _ => by
  have := Fact.mk h.pp
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  have e := f δ trivial
  rw [smul_sub, smul_pow'] at e
  refine (W.valuation_le_one_iff _).1 (not_lt.1 fun r => ?_)
  have := pow_lt_pow_right₀ r h.pp.one_lt
  rw [pow_one, ← map_pow, sub_pow_char, show (δ • Z) ^ p - Z ^ p = δ • Z - Z by linear_combination e] at this
  exact this.false
end
structure lhD (t : X.E) {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) (Z : X.E) (V : OpenSubgroup X.F) (γ : X.F) (ζ f₀ f₂ : X.E) (W : ValuationSubring X.E) (G : Fin (r + 1) → X.E) (g : Fin r → X.E) (M o j : ℕ) : Prop where
  k : lhK X t
  ds : PlacesInDistinctOrbits X ⊤ S
  z1 : Z ∈ Lo X V ![S 0] ⊤ t
  z2 : Z ∉ S 0
  z3 : X.IsFixedBySubgroup₆ ⊤ (Z ^ p - Z)
  ze : HasTwoPoles X V t (S 0) (γ • S 0) ζ
  ix : 6 < V.toSubgroup.index
  gz : γ • Z ≠ Z
  lb : ∀ U U' σ (u : PlaceCondition X ⊤ ![S 0] U) (u' : PlaceCondition X ⊤ ![S 0] U'), (∀ δ : X.F, δ • ζ ∈ valueAgreementSubring u.1 u'.1 σ) → ∃ β, IsLevelMapOver X V σ β ∧ β ζ = ζ ∧ carriesPlaceOnLevel V β U U' ∧ (∀ a ∈ levelSubfield X V, ∀ δ : X.F, β (δ • a) = δ • β a) ∧ carriesPlaceOnLevel V β (S 0) (S 0) ∧ carriesPlaceOnLevel ⊤ β W W
  G0 : G 0 = 1
  G1 : ∀ i : Fin r, HasTwoPoles X ⊤ t (S i.succ) (S 0) (G i.succ)
  g1 : ∀ i, HasTwoPoles X V t (S i.succ) (S 0) (g i)
  w : IsPlaceTrivialOnConstants X.k W
  d2 : HasDivisor₂ X ⊤ ![W, S 0] ![p ^ j, -p ^ j] f₂
  n2 : hasValueAt₂ (S 0) (f₂ / Z ^ p ^ j) (1 : X.k)
  d0 : HasDivisor₂ X ⊤ (Fin.cons W fun i => S i.succ : Fin (r + 1) → _) (M • (Fin.cons r fun _ => -1 : Fin (r + 1) → ℤ)) f₀
  n0 : hasValueAt₂ (S 0) (f₀ / 1) (1 : X.k)
  no : ∀ i : Fin r, hasValueAt₂ (S i.succ) ((f₀ / G i.succ ^ M) ^ o) (1 : X.k)
namespace lhD
variable {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {Z : X.E} {V : OpenSubgroup X.F} {γ : X.F} {ζ f₀ f₂ : X.E} {G : Fin (r + 1) → X.E} {g : Fin r → X.E} {M o j : ℕ}
  (D : lhD t S Z V γ ζ f₀ f₂ W G g M o j) {U U' : ValuationSubring X.E}
include D
theorem zk (δ : X.F) : Z ∉ δ • S 0 := fun m => (exists_smul_sub_eq_algebraMap_of_artinSchreier D.k D.z3 δ⁻¹).elim fun c e => D.z2 (by
  exact sub_sub_cancel (δ⁻¹ • Z) Z ▸ sub_mem (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.1 m) (e ▸ algebraMap_mem_of_place (D.ds 0).1 c))
theorem nk (u : IsPlaceTrivialOnConstants X.k U) (m : Z ∈ U) : PlaceCondition X ⊤ ![S 0] U := ⟨u, Fin.forall_fin_one.2 fun δ _ e => D.zk δ (e.ge m)⟩
theorem gn (i) : G i ≠ 0 := Fin.cases (D.G0 ▸ one_ne_zero) (fun i => ne_zero_of_not_mem_valuationSubring (D.G1 i).2) i
theorem nr (u : PlaceCondition X ⊤ ![S 0] U) (u' : PlaceCondition X ⊤ ![S 0] U') {σ} (a : ∀ δ : X.F, δ • ζ ∈ valueAgreementSubring u.1 u'.1 σ) {N n v x : ℕ} (N0 : N ≠ 0) (e : M * (o * v) = N * n) (i) (b : ∀ i', G i' ^ N / G i ^ N ∈ valueAgreementSubring u.1 u'.1 σ)
    (c : ∀ (δ : X.F) i', ∀ l < p, ((δ • g i' + l) ^ (p - 1)) ^ p ^ x / G i ^ N ∈ valueAgreementSubring u.1 u'.1 σ) : f₂ ∈ valueAgreementSubring u.1 u'.1 σ ∧ f₀ ^ (o * v) / (G i ^ N) ^ n ∈ valueAgreementSubring u.1 u'.1 σ := by
  have h := D.k
  have := Fact.mk h.pp
  have O := (D.ds 0).1
  obtain ⟨β, B, bz, q, cm, r0, rW⟩ := D.lb U U' σ u u' a
  have fz := h.fl D.ze.1
  refine ⟨h.br B q _ _ (mem_levelSubfield_of_mem_top D.d2.1) ?_ (mem_place_of_Dv_nonneg h D.d2 u.1 (Fin.forall_fin_two.2 ⟨fun _ _ => by simp, fun δ e => (u.2 0 δ trivial e).elim⟩)), ?_⟩
  · obtain ⟨n, m, y⟩ := h.re O D.z1 D.ze.1 D.ze.2
    have f := mul_mem (algebraMap_mem_levelSubfield (X := X) (V := V) (n / m)) fz
    have z0 := ne_zero_of_not_mem_valuationSubring D.z2
    refine h.fx B cm D.d2 (Fin.forall_fin_two.2 ⟨⟨D.w, rW⟩, O, fun a m => r0 a (mem_levelSubfield_of_mem_top m)⟩) O r0 (pow_mem f (p ^ j)) (by rw [beta_pow₂ B f, (B.2.2 _ _ (algebraMap_mem_levelSubfield _) fz).2, bz, B.2.1]; simp) ?_
    generalize algebraMap X.k X.E (n / m) * ζ = b at y
    have := hasValueAt_mul (algebraMap_mem_of_place O) D.n2 (hasValueAt_inv (algebraMap_mem_of_place O) (hasValueAt_pow (algebraMap_mem_of_place O) (a := b / Z) (c := 1) (by
      convert valuation_mul_lt_one_of_lt_one_of_mem₂ (valuation_inv_lt_one_of_not_mem D.z2) (neg_mem y) using 0
      rw [hasValueAt₂, map_one, show b / Z - 1 = Z⁻¹ * -(Z - b) by field_simp; ring]) (p ^ j)) (by simp))
    rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ z0)] at this
    simpa using this
  have b0 := b 0
  rw [D.G0, one_pow, one_div] at b0
  have of : ∀ i : Fin r, PlaceCondition X ⊤ ![S 0] (S i.succ) := fun i => ⟨(D.ds _).1, Fin.forall_fin_one.2 fun δ m e => i.succ_ne_zero ((D.ds 0).2 _ δ m e).symm⟩
  by_cases y : G i ∈ U ∨ G i ∈ U'
  · have g1 := inv_mem_valueAgreement b0 (by rw [inv_inv]; exact y.imp (pow_mem · N) (pow_mem · N))
    have up : ∀ m, m / G i ^ N ∈ valueAgreementSubring u.1 u'.1 σ → m ∈ valueAgreementSubring u.1 u'.1 σ := fun m z => by simpa [D.gn i] using mul_mem z g1
    rw [div_eq_mul_inv, ← inv_pow]
    refine mul_mem (pow_mem (h.br B q _ _ (mem_levelSubfield_of_mem_top D.d0.1) (h.fx B cm D.d0 (Fin.cases ⟨D.w, rW⟩ fun i' => ⟨(D.ds _).1, fun a m => carriesPlaceOnLevel_self_of_valueAgreement h O D.ze D.ix (fun m => D.gz (h.fl D.z1 γ m)) B cm bz r0 (D.g1 i') (of i') u.1 u' q
      (fun δ => values_at_places_of_charP h.ev fun l o => up _ (c δ i' l o)) a (mem_levelSubfield_of_mem_top m)⟩) O r0 (one_mem _) (map_one (levelRingHom B)) D.n0) (mem_place_of_Dv_nonneg h D.d0 u.1 (Fin.cases (fun _ _ => by simp; positivity) fun i' δ e => ?_))) _) (pow_mem b0 n)
    exact ((D.G1 i').2 ((mem_smul_iff_of_mem_levelSubfield (h.fl (D.G1 i').1) trivial).1 (e.ge (mem_valuationSubring_of_pow_mem N0 (mem_and_mem_of_mem_valueAgreement (up _ (b _))).1)))).elim
  rw [not_or] at y
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
  · exact (y.1 (D.G0 ▸ one_mem _)).elim
  have f := h.fl (D.G1 i).1
  have k : ∀ U, PlaceCondition X ⊤ ![S 0] U → G i.succ ∉ U → hasValueAt₂ U ((f₀ / G i.succ ^ M) ^ o) (1 : X.k) := fun U u n => by
    obtain ⟨δ, m, rfl⟩ | ⟨δ, m, e⟩ := exists_smul_eq_or_of_not_mem u.1 (D.G1 i).1.2 n
    · exact (smul_valuation_lt_one_iff_of_mem_levelSubfield (sub_mem (pow_mem (div_mem D.d0.1 (pow_mem f M)) o) (algebraMap_mem_levelSubfield 1)) m).2 (D.no i)
    · exact (u.2 0 δ m e).elim
  rw [← pow_mul, ← e, pow_mul _ M, ← div_pow, pow_mul]
  exact pow_mem (show _ ∈ valueAgreementSubring u.1 u'.1 σ from ⟨1, k U u y.1, (map_one σ).symm ▸ k U' u' y.2⟩) v
theorem mx (u : PlaceCondition X ⊤ ![S 0] U) (x : ℕ) : ∃ i, ∀ z ∈ Lo X V S ⊤ t, ∀ z' ∈ Lo X V ![S 0] ⊤ t, ∀ b ≤ x, (z ^ (p ^ b - 1) * z') ^ p ^ (x - b) / G i ^ (p ^ x - 1) ∈ U := by
  obtain o | ⟨i, δ, m, e⟩ := placeCondition_or_exists_smul_eq ⊤ S u.1
  · exact ⟨0, fun z l z' l' b _ => by rw [D.G0, one_pow, div_one]; exact pow_mem (mul_mem (pow_mem (l.2 U o) _) (l'.2 U u)) _⟩
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
  · exact (u.2 0 δ m e).elim
  refine ⟨i.succ, fun z l z' l' b le => ?_⟩
  obtain ⟨s, v⟩ := D.k.pa U u.1
  have a := (mem_and_inv_mem_of_valuation_eq_one (valuation_mul_eq_one_of_not_mem v (fun y => (D.G1 i).2 ((mem_smul_iff_of_mem_levelSubfield (D.k.fl (D.G1 i).1) m).1 (e.ge y))) (D.k.sp v (D.G1 i).1))).2
  obtain ⟨c, y⟩ : ∃ c, p ^ x - 1 = (p ^ b - 1) * p ^ (x - b) + c := Nat.exists_eq_add_of_le (by
    rw [Nat.sub_one_mul, ← pow_add, Nat.add_sub_cancel' le]; exact Nat.sub_le_sub_left (Nat.one_le_pow _ _ D.k.pp.pos) _)
  have := D.k.s0 v
  convert mul_mem (mul_mem (pow_mem (mul_mem (pow_mem (D.k.sp v l) (p ^ b - 1)) (l'.2 U u)) (p ^ (x - b))) (pow_mem (mem_of_valuation_lt_one v.2.2.1) c)) (pow_mem a (p ^ x - 1)) using 1
  rw [mul_inv, mul_pow _ s⁻¹, inv_pow, inv_pow s, y, pow_add s, pow_mul s]
  generalize p ^ b - 1 = A
  generalize p ^ (x - b) = B
  simp only [mul_pow]
  field_simp
theorem kt {H : X.E} {n : ℕ} (f : H ∈ levelSubfield X ⊤) (e : hasValueAt₂ (S 0) (H / (Z ^ p) ^ n) (1 : X.k)) (c : X.k) (u : IsPlaceTrivialOnConstants X.k U) (z : Z ∉ U) :
    U.valuation ((H - (Z ^ p - Z) ^ n) ^ p * (ζ * algebraMap _ _ c) / ((Z ^ p) ^ n) ^ p) < 1 := by
  have z0 := ne_zero_of_not_mem_valuationSubring z
  have O := algebraMap_mem_of_place (D.ds 0).1
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' D.k.pp.two_le
  have k : ∀ U : ValuationSubring X.E, Z ∉ U → hasValueAt₂ U ((Z ^ p - Z) / Z ^ p) (1 : X.k) := fun U z => by
    rw [hasValueAt₂, map_one, show (Z ^ p - Z) / Z ^ p - 1 = Z⁻¹ * -Z⁻¹ ^ q by rw [congrArg (Z ^ ·) hq, inv_pow]; field_simp; ring]
    exact valuation_mul_lt_one_of_lt_one_of_mem₂ (valuation_inv_lt_one_of_not_mem z) (neg_mem (pow_mem (mem_of_valuation_lt_one (valuation_inv_lt_one_of_not_mem z)) q))
  have y0 : Z ^ p - Z ≠ 0 := fun o => by simpa [o, hasValueAt₂] using k U z
  have a := hasValueAt_mul O e (hasValueAt_inv O (hasValueAt_pow O (k _ D.z2) n) (by simp))
  rw [div_pow, inv_div, div_mul_div_cancel₀ (by positivity), one_pow, inv_one, one_mul] at a
  obtain o | ⟨i, δ, m, rfl⟩ := placeCondition_or_exists_smul_eq ⊤ ![S 0] u
  · exact (z (D.z1.2 U o)).elim
  obtain rfl := Subsingleton.elim i 0
  obtain ⟨s, v⟩ := D.k.pa _ u
  have s0 := D.k.s0 v
  have b := div_mem_of_valuation_le₂ (v.2.2.2 _ ((smul_valuation_lt_one_iff_of_mem_levelSubfield (sub_mem (div_mem f (pow_mem (S := levelSubfield X ⊤) D.z3 n)) (algebraMap_mem_levelSubfield 1)) m).2 a))
  convert valuation_mul_lt_one_of_lt_one_of_mem₂ v.2.2.1 (mul_mem (mul_mem (pow_mem (mul_mem b (pow_mem (mem_of_hasValueAt₂ (algebraMap_mem_of_place u) (k _ z)) n)) p) (pow_mem (mem_of_valuation_lt_one v.2.2.1) q)) (mul_mem (D.k.sp v D.ze.1) (algebraMap_mem_of_place u c))) using 2
  have e1 : (H / (Z ^ p - Z) ^ n - algebraMap X.k X.E 1) / s * ((Z ^ p - Z) / Z ^ p) ^ n = (H - (Z ^ p - Z) ^ n) / (Z ^ p) ^ n / s := by
    rw [map_one, div_pow]; field_simp
  rw [e1, div_pow, div_pow, congrArg (s ^ ·) hq]
  field_simp
  ring
end lhD
end ProPGrothendieck.CurveTowers.A.H
