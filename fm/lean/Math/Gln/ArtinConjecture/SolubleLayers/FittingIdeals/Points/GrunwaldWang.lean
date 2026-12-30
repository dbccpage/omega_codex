import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p)

structure Plenty (H : Place p → Prop) : Prop where
  good : ∀ w, H w → D.Good w
  smul : ∀ g ∈ D.Kc, ∀ w, H w → H (g • w)
  dense : ∃ 𝒜 : Set (𝔾 p), IsOpen 𝒜 ∧ (∀ g ∈ D.K, ∀ U : LimitField p, ∃ x ∈ U, eps p x = 1 ∧ g * x ∈ 𝒜) ∧
    ∀ w ∉ pPlaces p, ∀ g ∈ w.D, g ∈ 𝒜 → H w

structure Further (H : Place p → Prop) (T Q : Set (Place p)) : Prop where
  primeSet : IsPrimeSet D.Kc Q
  mem : ∀ w ∈ Q, H w
  moving : ∀ w ∈ Q, w.IsMoving
  avoid : ∀ w ∈ Q, ∀ g : 𝔾 p, g • w ∉ T

theorem plenty_good : D.Plenty D.Good := 
  ⟨fun _ h => h, fun _ hg _ => (D.good_smul (D.basicData_Kc_le_F hg)).2, _, D.isOpen_goodElt,
    fun _ hg U => (D.exists_goodElt hg U).imp fun _ h => ⟨h.1, h.2.2⟩, fun _ hw g hD hg => ⟨hw, g, hD, hg⟩⟩

namespace GrunwaldWangPoints
variable {D} {H : Place p → Prop} {L : LimitField p} {T Q : Set (Place p)} {𝒜 : Set (𝔾 p)}

theorem generates (h : ∀ g ∈ D.K, ∀ U : LimitField p, ∃ x ∈ U, eps p x = 1 ∧ g * x ∈ 𝒜) (hL : L ≤ D.K)
    {E : Subgroup (𝔾 p)} (hE : ∀ x, eps p x = 1 → x ∈ E) : Aux.Generates (L.toSubgroup ⊓ E) 𝒜 := by
  refine .of_dense fun g hg => mem_closure_iff.2 fun O hO hgO => ?_
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hO.preimage (f := fun x => g * x) (by fun_prop)) (by simpa)
  obtain ⟨x, hx, h1, h2⟩ := h g (hL hg.1) (U.toOpenSubgroup ⊓ L)
  exact ⟨g * x, hU hx.1, h2, mul_mem hg.1 hx.2, mul_mem hg.2 (hE x h1)⟩

theorem further (hH : D.Plenty H) (hL : L ≤ D.K) (ho : IsOpen 𝒜) (h𝒜 : ∀ w ∉ pPlaces p, ∀ g ∈ w.D, g ∈ 𝒜 → H w) (h : Aux.IsAux L T 𝒜 Q) :
    D.Further H T (primesOf D.Kc Q) := by
  refine ⟨isPrimeSet_primesOf _ h.primeSet.finite, ?_, ?_, ?_⟩ <;> rintro _ ⟨w, hw, g, hg, rfl⟩
  · obtain ⟨q, -, ⟨l, hl, rfl⟩, hq, -, -, hφ⟩ := h.frob w hw
    exact hH.smul g hg _ (hH.smul l (D.setting_le_conjugationFixedField (hL hl)) _ (h𝒜 _ hq.moving.not_mem_pPlaces _ hq.isFrob.mem_D (hφ ho)))
  · simpa using h.isMoving hw
  · exact fun k => mul_smul k g w ▸ h.avoid w hw _

theorem subset_primesOf (K : Subgroup (𝔾 p)) : Q ⊆ primesOf K Q := fun w hw => ⟨w, hw, 1, one_mem _, one_smul _ _⟩

theorem exists_conj (m : ℕ) {g : 𝔾 p} (hg : g ∈ D.Kc) (x : D.GK) : ∃ x' : D.GK, (∀ J : Subgroup (𝔾 p), g * x * g⁻¹ ∈ J → ↑x' ∈ J) ∧
    ∀ S (a : D.GK → ZMod m), IsAnticyclotomicChar D.K.toSubgroup D.c S a → a x' = a x := by
  have hi {S} {a : D.GK → ZMod m} (h : IsAnticyclotomicChar D.K.toSubgroup D.c S a) (k) : a k⁻¹ = -a k :=
    (MonoidHom.mk' (fun g => Multiplicative.ofAdd (a g)) h.map_mul).map_inv k
  rcases D.mem_Kc.1 hg with h | h
  · exact ⟨⟨g, h⟩ * x * (⟨g, h⟩ : D.GK)⁻¹, fun _ h => h, fun S a ha => by rw [ha.map_mul, ha.map_mul, hi ha]; ring⟩
  · refine ⟨(D.cK (⟨_, h⟩ * x * (⟨_, h⟩ : D.GK)⁻¹))⁻¹, fun _ h => by simpa [mul_assoc] using inv_mem h, fun S a ha => ?_⟩
    rw [hi ha, ha.conj _ (D.cK _) rfl, ha.map_mul, ha.map_mul, hi ha]; ring
end GrunwaldWangPoints

namespace Plenty
variable {D} {H : Place p → Prop} (hH : D.Plenty H) {L : LimitField p} {T Z : Set (Place p)}
include hH

theorem exists_prime (hL : L ≤ D.K) (hT : IsPrimeSet L T) {g : 𝔾 p} (hg : g ∈ L) (M : LimitField p) :
    ∃ q : Marked p, q.IsOver L ∧ q.w.D ≤ L ∧ H q.w ∧ (∀ h : 𝔾 p, h • q.w ∉ T) ∧ eps p q.φ = eps p g ∧
      (∀ h : 𝔾 p, (h • q.w).I ≤ M) ∧ g⁻¹ * q.φ ∈ M := by
  obtain ⟨𝒜, ho, hd, h𝒜⟩ := hH.dense
  obtain ⟨x, hx, h1, h2⟩ := hd g (hL hg) (M ⊓ L)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage (f := fun z => g * x * z) (by fun_prop)) (by simpa)
  obtain ⟨q, hq, hD, -, hav, -, he, -, hM⟩ := chebotarev hT (mul_mem hg hx.2) (Set.countable_singleton (M ⊓ U.toOpenSubgroup))
  obtain ⟨hI, hφ⟩ := hM _ rfl
  exact ⟨q, hq, hD, h𝒜 _ hq.moving.not_mem_pPlaces _ hq.isFrob.mem_D (by simpa [mul_assoc] using hU hφ.2), hav, by simp [he, h1],
    fun h _ hz => (hI h hz).1, by simpa [mul_assoc] using M.mul_mem hx.1 hφ.1⟩

theorem gw (hL : L ≤ D.K) (hT : IsLevel L T) (n : ℕ) : ∃ Q, D.Further H T Q ∧ Aux.Onto L (ZMod (p ^ n)) T Q := by
  obtain ⟨𝒜, ho, hd, h𝒜⟩ := hH.dense
  obtain ⟨Q, hQ, h⟩ := Aux.grunwald_wang D.p_ne_two (D.K_complex.mono hL) hT n (GrunwaldWangPoints.generates hd hL fun x hx => by simp [Aux.epsMod, hx])
  exact ⟨_, GrunwaldWangPoints.further hH hL ho h𝒜 hQ, h.mono (GrunwaldWangPoints.subset_primesOf _)⟩

theorem onto (hL : L ≤ D.K) (hT : IsLevel L T) :
    ∃ Q, D.Further H T Q ∧ (∀ w ∈ Q, w.IsDeep D.K) ∧ Aux.Onto L ℤ_[p] T Q := by
  obtain ⟨𝒜, ho, hd, h𝒜⟩ := hH.dense
  obtain ⟨Q, hQ, hdeep, h⟩ := Aux.exists_onto D.p_ne_two (D.K_complex.mono hL) hT (GrunwaldWangPoints.generates hd hL fun x hx => mem_epsKer.2 hx)
  refine ⟨_, GrunwaldWangPoints.further hH hL ho h𝒜 hQ, ?_, h.mono (GrunwaldWangPoints.subset_primesOf _)⟩
  rintro _ ⟨w, hw, g, hg, rfl⟩
  obtain ⟨q, hq, ⟨l, hl, rfl⟩, -, hD, -⟩ := hQ.frob w hw
  have : q.w.IsDeep ⊤ := ⟨(hdeep _ hq).1, fun x hx => (hdeep _ hq).2 ⟨hx.1, hD hx.1⟩⟩
  exact ((this.smul (g := l) trivial).smul (g := g) trivial).mono le_top

theorem grunwaldWang_anticyclotomic (hT : IsLevel D.Kc T) (n : ℕ) {ι : Type} (v : ι → Place p) (hv : ∀ i, v i ∈ T)
    (hinj : ∀ i j, ∀ g ∈ D.Kc, g • v i = v j → i = j) (hs : ∀ i, D.Good (v i) ∨ v i ∈ pPlaces p)
    (f : ∀ i, ↥((v i).D ⊓ D.K) →ₜ* Multiplicative (ZMod (p ^ n))) :
    ∃ (Q : _) (a : D.GK → ZMod (p ^ n)), D.Further H T Q ∧ IsAnticyclotomicChar D.K.toSubgroup D.c (T ∪ Q) a ∧
      (∀ w ∈ T, (∀ i, w ∉ (v i).prime D.Kc) → ∀ x : D.GK, ↑x ∈ w.D → a x = 0) ∧
      ∀ i (x : D.GK) (hx : ↑x ∈ (v i).D), a x = (f i ⟨x, hx, x.2⟩).toAdd := by
  obtain ⟨Q, hQ, h⟩ := hH.gw le_rfl (hT.mono D.setting_le_conjugationFixedField) n
  obtain ⟨F, h1, h2, h3⟩ := h v hv (fun i j g hg => hinj i j g (D.setting_le_conjugationFixedField hg)) f
  have hc : D.c ∈ D.Kc.toSubgroup := D.conjugation_mem_conjugationFixedField
  refine ⟨Q, fun x => (F x).toAdd - (F (D.cK x)).toAdd, hQ, ⟨?_, fun g h => ?_, fun w hw x hx => ?_, fun g h e => ?_⟩,
    fun w hw hn x hx => ?_, fun i x hx => ?_⟩
  · exact (continuous_toAdd.comp F.continuous).sub (continuous_toAdd.comp (F.continuous.comp D.cK.continuous))
  · simp only [map_mul, toAdd_mul]; ring
  · rw [h3 w hw x hx, h3 (D.c • w) (by rwa [(hT.union hQ.primeSet).stable.smul_mem_iff hc]) (D.cK x) (Place.conj_mem_I_smul.2 hx), sub_self]
  · obtain rfl : h = D.cK g := Subtype.ext e
    have : D.cK (D.cK g) = ⟨_, D.N_le_K D.c_sq⟩ * g * (⟨_, D.N_le_K D.c_sq⟩ : D.GK)⁻¹ := by ext; simp [mul_assoc]
    rw [this, map_mul F, map_mul F, map_inv F, mul_inv_cancel_comm, neg_sub]
  · dsimp only
    rw [h2 w hw (fun i ⟨g, hg, e⟩ => hn i ⟨g, D.setting_le_conjugationFixedField hg, e⟩) x hx, h2 (D.c • w) (hT.stable _ hc _ hw)
      (fun i ⟨g, hg, e⟩ => hn i ⟨D.c⁻¹ * g, mul_mem (inv_mem hc) (D.setting_le_conjugationFixedField hg), by simp [mul_smul, e]⟩) (D.cK x)
      (Place.conj_mem_D_smul.2 hx), sub_self]
  · dsimp only
    rw [h1 i x hx, h2 (D.c • v i) (hT.stable _ hc _ (hv i)) ?_ (D.cK x) (Place.conj_mem_D_smul.2 hx), toAdd_one, sub_zero]
    rintro j ⟨g, hg, e⟩
    obtain rfl := hinj j i (D.c⁻¹ * g) (mul_mem (inv_mem hc) (D.setting_le_conjugationFixedField hg)) (by simp [mul_smul, e])
    exact (hs j).elim (·.c_notMem_prime ⟨g, hg, e⟩) (D.c_notMem_prime_of_mem_pPlaces · ⟨g, hg, e⟩)

theorem grunwald_wang_at_chosen_places (hT : IsLevel D.Kc T) (n : ℕ) (hZ : IsStable D.Kc Z) (hZT : Z ⊆ T) (hs : ∀ w ∈ Z, D.Good w ∨ w ∈ pPlaces p)
    (f : ∀ v ∈ Z, ↥(v.D ⊓ D.K) → ZMod (p ^ n)) (hc : ∀ v hv, Continuous (f v hv)) (hm : ∀ v hv x y, f v hv (x * y) = f v hv x + f v hv y) :
    ∃ (Q : _) (a : D.GK → ZMod (p ^ n)), D.Further H T Q ∧ IsAnticyclotomicChar D.K.toSubgroup D.c (Z ∪ Q) a ∧
      (∀ w ∈ T \ Z, ∀ x : D.GK, ↑x ∈ w.D → a x = 0) ∧
      ∀ w ∈ Z, ∃ (v : Place p) (hv : v ∈ Z), ∃ g ∈ D.Kc, g • v = w ∧ ∀ (x : D.GK) (hx : ↑x ∈ v.D), a x = f v hv ⟨x, hx, x.2⟩ := by
  obtain ⟨m, v, hv⟩ := IsPrimeSet.exists_reps (K := D.Kc) ⟨hZ, hT.finite.subset (Set.image_mono hZT)⟩
  obtain ⟨Q, a, hQ, ha, h0, h1⟩ := hH.grunwaldWang_anticyclotomic hT n v (fun i => hZT (hv.mem i)) hv.inj (fun i => hs _ (hv.mem i))
    fun i => ⟨.mk' (fun x => .ofAdd (f _ (hv.mem i) x)) (hm _ _), hc _ _⟩
  replace h0 w (hw : w ∈ T \ Z) := h0 w hw.1 fun i ⟨g, hg, e⟩ => hw.2 (e ▸ hZ g hg _ (hv.mem i))
  refine ⟨Q, a, hQ, { ha with unram := fun w hw x hx => ?_ }, h0, fun w hw => ?_⟩
  · by_cases h : w ∈ T
    · exact h0 w ⟨h, fun h => hw (.inl h)⟩ x (w.I_le_D hx)
    · exact ha.unram w (fun e => e.elim h fun h => hw (.inr h)) x hx
  · obtain ⟨i, g, hg, e⟩ := hv.surj w hw
    exact ⟨v i, hv.mem i, g, hg, e, h1 i⟩

omit hH in
theorem _root_.ArtinSoluble.R.Setting.GrunwaldWangPoints.continuous_mod (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) := by
  refine continuous_of_continuousAt_zero _ (continuousAt_const (y := 0) |>.congr ?_)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-n : ℤ))] with x hx
  rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow] at hx
  exact hx.symm

theorem grunwaldWang_inert (hT : IsLevel D.Kc T) (n : ℕ) (hZ : IsStable D.Kc Z) (hZT : Z ⊆ T) (hs : ∀ w ∈ Z, D.Good w ∨ w ∈ pPlaces p) :
    ∃ (Q : _) (a : D.GK → ZMod (p ^ n)), D.Further H T Q ∧ IsAnticyclotomicChar D.K.toSubgroup D.c Q a ∧
      (∀ w ∈ T \ Z, ∀ x : D.GK, ↑x ∈ w.D → a x = 0) ∧ ∀ w ∈ Z, ∃ x : D.GK, ↑x ∈ w.D ∧ a x = 1 := by
  choose f hI hφ using Place.exists_unramChar D.K
  obtain ⟨Q, a, hQ, ha, h0, h1⟩ := hH.grunwald_wang_at_chosen_places hT n hZ hZT hs (fun v _ x => PadicInt.toZModPow n (f v x).toAdd)
    (fun v _ => (GrunwaldWangPoints.continuous_mod n).comp (f v).continuous) fun _ _ _ _ => by simp
  refine ⟨Q, a, hQ, { ha with unram := fun w hw x hx => ?_ }, h0, fun w hw => ?_⟩
  · by_cases h : w ∈ Z
    swap; · exact ha.unram w (·.elim h hw) x hx
    obtain ⟨v, _, g, hg, rfl, e⟩ := h1 w h
    obtain ⟨x', hx', e'⟩ := GrunwaldWangPoints.exists_conj (p ^ n) (inv_mem hg) x
    have := hx' v.I (by simpa using Place.mem_I_smul.1 hx)
    rw [← e' _ a ha, e x' (v.I_le_D this), hI v _ this]; simp
  · obtain ⟨v, _, g, hg, rfl, e⟩ := h1 w hw
    obtain ⟨φ, h⟩ := v.exists_isFrob D.K
    obtain ⟨x', hx', e'⟩ := GrunwaldWangPoints.exists_conj (p ^ n) hg ⟨φ, h.mem⟩
    exact ⟨x', hx' _ (Place.conj_mem_D_smul.2 h.mem_D), by rw [e' _ a ha, e _ h.mem_D, hφ v _ h]; simp⟩

theorem grunwaldWang_ramified (hT : IsLevel D.Kc T) (n : ℕ) (hZ : IsStable D.Kc Z) (hZT : Z ⊆ T)
    (hs : ∀ w ∈ Z, D.Good w ∧ w.IsMoving ∧ (n = 1 ∨ w.IsDeep D.K)) :
    ∃ (Q : _) (a : D.GK → ZMod (p ^ n)), D.Further H T Q ∧ IsAnticyclotomicChar D.K.toSubgroup D.c (Z ∪ Q) a ∧
      (∀ w ∈ T \ Z, ∀ x : D.GK, ↑x ∈ w.D → a x = 0) ∧ ∀ w ∈ Z, ∃ x : D.GK, ↑x ∈ w.I ∧ a x = 1 := by
  obtain ⟨Q, a, hQ, ha, h0, h1⟩ := hH.grunwald_wang_at_chosen_places hT n hZ hZT (fun w hw => .inl (hs w hw).1) (fun v _ x => PadicInt.toZModPow n (v.tame x))
    (fun v _ => (GrunwaldWangPoints.continuous_mod n).comp (v.continuous_tame.comp continuous_subtype_val)) fun v hv x y => by
      have : PadicInt.toZModPow n ((eps p x).1 - 1) = 0 := by
        rcases (hs v hv).2.2 with rfl | h
        · rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
          simp [D.eps_K x x.2.2]
        · simp [mem_epsKer.1 (h.2 x.2)]
      rw [map_sub, sub_eq_zero] at this
      simp [v.tame_mul, this]
  refine ⟨Q, a, hQ, ha, h0, fun w hw => ?_⟩
  obtain ⟨v, hv, g, hg, rfl, e⟩ := h1 w hw
  obtain ⟨τ, hI, hτ⟩ := Place.tame_surjOn (hs v hv).1.1 1
  obtain ⟨x', hx', e'⟩ := GrunwaldWangPoints.exists_conj (p ^ n) hg ⟨τ, D.K_fixed _ ((hs v hv).2.1.toAbsoluteGalois_eq_one_of_mem_inertia hI)⟩
  exact ⟨x', hx' _ (Place.conj_mem_I_smul.2 hI), by rw [e' _ a ha, e _ (v.I_le_D hI)]; simp [hτ]⟩

theorem grunwaldWang_eq_on (hT : IsLevel D.Kc T) (n : ℕ) (hZ : IsStable D.Kc Z) (hZT : Z ⊆ T) (hs : ∀ w ∈ Z, D.Good w ∨ w ∈ pPlaces p)
    {S : Set (Place p)} {b : D.GK → ZMod (p ^ n)} (hb : IsAnticyclotomicChar D.K.toSubgroup D.c S b) :
    ∃ (Q : _) (a : D.GK → ZMod (p ^ n)), D.Further H T Q ∧ IsAnticyclotomicChar D.K.toSubgroup D.c (Z ∪ Q) a ∧
      (∀ w ∈ T \ Z, ∀ x : D.GK, ↑x ∈ w.D → a x = 0) ∧ ∀ w ∈ Z, ∀ x : D.GK, ↑x ∈ w.D → a x = b x := by
  obtain ⟨Q, a, hQ, ha, h0, h1⟩ := hH.grunwald_wang_at_chosen_places hT n hZ hZT hs (fun v _ x => b ⟨x, x.2.2⟩)
    (fun v _ => hb.continuous.comp (continuous_subtype_val.subtype_mk _)) fun _ _ x y => hb.map_mul ⟨x, x.2.2⟩ ⟨y, y.2.2⟩
  refine ⟨Q, a, hQ, ha, h0, fun w hw x hx => ?_⟩
  obtain ⟨v, _, g, hg, rfl, e⟩ := h1 w hw
  obtain ⟨x', hx', e'⟩ := GrunwaldWangPoints.exists_conj (p ^ n) (inv_mem hg) x
  rw [← e' _ a ha, ← e' _ b hb, e x' (hx' v.D (by simpa using Place.mem_D_smul.1 hx))]
end Plenty
end ArtinSoluble.R.Setting
