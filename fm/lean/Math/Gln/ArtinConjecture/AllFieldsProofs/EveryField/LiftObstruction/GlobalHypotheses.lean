import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UnramifiedTwist.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction.DeepQ
open ArtinSoluble

theorem tw_triv {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] (tor : ∀ t : A, p • t = 0) {N : OpenNormalSubgroup GQ}
    (hN : ∀ g : GQ, g ∈ N ↔ (PadicInt.toZModPow 1) ((PoitouTate₃.ratCyclotomicCharacter p g : ℤ_[p]ˣ) : ℤ_[p]) = 1) {g : GQ} (hg : g ∈ N) (a : A) :
    PoitouTate₃.tw (PoitouTate₃.ratCyclotomicCharacter p) A g a = a := by
  have h1 : ∀ a : A, p ^ 1 • a = 0 := fun a => by simpa using tor a
  have := pmul_eq_of_cast (k := 1) h1 (u := ((PoitouTate₃.ratCyclotomicCharacter p g : ℤ_[p]ˣ) : ℤ_[p])) (by rw [(hN g).1 hg]; simp) a
  simpa [PoitouTate₃.tw] using this

theorem hasse_principle_two_cocycle_p_torsion {p : ℕ} [Fact p.Prime] {U : Subgroup GQ} (oU : IsOpen (U : Set GQ)) (tc : ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U)
    {N : OpenNormalSubgroup GQ} (hN : ∀ g : GQ, g ∈ N ↔ (PadicInt.toZModPow 1) ((PoitouTate₃.ratCyclotomicCharacter p g : ℤ_[p]ˣ) : ℤ_[p]) = 1)
    {A : Type} [AddCommGroup A] (tor : ∀ t : A, p • t = 0)
    {c : GQ → GQ → A} (sm : PoitouTate₃.IsContinuousCochain2 c)
    (cyc : ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, c (a * b) d + c a b = c a (b * d) + c b d)
    (loc : ∀ v : QPlace, ∃ u : GQ → A, PoitouTate₃.IsContinuousCochain1 u ∧
      ∀ a ∈ v.D ⊓ U, ∀ b ∈ v.D ⊓ U, c a b = u a + u b - u (a * b)) :
    ∃ u : GQ → A, PoitouTate₃.IsContinuousCochain1 u ∧ ∀ a ∈ U ⊓ (N : Subgroup GQ), ∀ b ∈ U ⊓ (N : Subgroup GQ), c a b = u a + u b - u (a * b) := by
  obtain ⟨inv, I⟩ := ClassicalResults.brauer p
  have tors : IsTorsionKilledByPow p A := ⟨1, fun a => by simpa using tor a⟩
  have oU' : IsOpen ((U ⊓ (N : Subgroup GQ) : Subgroup GQ) : Set GQ) := oU.inter N.isOpen
  have triv : ∀ g ∈ U ⊓ (N : Subgroup GQ), ∀ a : A, PoitouTate₃.tw (PoitouTate₃.ratCyclotomicCharacter p) A g a = a := fun g hg a => tw_triv tor hN hg.2 a
  have z : ∀ H : Subgroup GQ, H ≤ U ⊓ (N : Subgroup GQ) → PoitouTate₃.Z2 (PoitouTate₃.tw (PoitouTate₃.ratCyclotomicCharacter p) A) H c := fun H hH =>
    ⟨sm, fun a ha b hb e he => by
      simp only [PoitouTate₃.d2, triv a (hH ha)]
      have := cyc a (hH ha).1 b (hH hb).1 e (hH he).1
      rw [show c (a * b) e = c a (b * e) + c b e - c a b from eq_sub_of_add_eq this]; abel⟩
  obtain ⟨u, su, hu⟩ := I.hasse oU' (fun g h => tc g h.1) tors (z _ le_rfl) fun v =>
    ((I.loc _ oU' v).eq_zero tors (z _ inf_le_right)).2 (by
      obtain ⟨u, su, hu⟩ := loc v
      exact ⟨u, su, fun a ha b hb => by
        rw [hu a ⟨ha.1, ha.2.1⟩ b ⟨hb.1, hb.2.1⟩, PoitouTate₃.d1, triv a ha.2]; abel⟩)
  exact ⟨u, su, fun a ha b hb => by rw [hu a ha b hb, PoitouTate₃.d1, triv a ha]; abel⟩

section Descent
variable {U U' : Subgroup GQ}

def rep (q : U ⧸ U'.subgroupOf U) : U := Quotient.out q

def kk (y : U) (q : U ⧸ U'.subgroupOf U) : U := (rep (y • q))⁻¹ * (y * rep q)

theorem cosetCocycle_mem (y : U) (q : U ⧸ U'.subgroupOf U) : kk y q ∈ U'.subgroupOf U := by
  unfold kk
  refine QuotientGroup.eq.1 ?_
  rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, rep, rep, QuotientGroup.out_eq', QuotientGroup.out_eq']

theorem rep_mul_cosetCocycle (y : U) (q : U ⧸ U'.subgroupOf U) : rep (y • q) * kk y q = y * rep q := by
  rw [kk, mul_inv_cancel_left]

theorem cosetCocycle_mul₂ (a b : U) (q : U ⧸ U'.subgroupOf U) : kk (a * b) q = kk a (b • q) * kk b q := by
  simp only [kk, mul_smul]; group

variable (U U') in
def avg [Fintype (U ⧸ U'.subgroupOf U)] {A : Type} [AddCommGroup A] (c : GQ → GQ → A) (u' : GQ → A) (y : U) : A :=
  ∑ q : U ⧸ U'.subgroupOf U, (c y (rep q) - c (rep (y • q)) (kk y q) + u' (kk y q))

theorem card_smul_eq [Fintype (U ⧸ U'.subgroupOf U)] {A : Type} [AddCommGroup A] {c : GQ → GQ → A}
    (cyc : ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, c (a * b) d + c a b = c a (b * d) + c b d)
    {u' : GQ → A} (hu : ∀ a ∈ U', ∀ b ∈ U', c a b = u' a + u' b - u' (a * b)) (a b : U) :
    Fintype.card (U ⧸ U'.subgroupOf U) • c a b = avg U U' c u' a + avg U U' c u' b - avg U U' c u' (a * b) := by
  have key : ∀ q : U ⧸ U'.subgroupOf U, c (a * b : U) (rep q) + c a b = c a (rep (b • q)) +
      c (rep ((a * b) • q)) (kk (a * b) q) + u' (kk a (b • q)) + u' (kk b q) - u' (kk (a * b) q) -
      c (rep (a • (b • q))) (kk a (b • q)) - c (rep (b • q)) (kk b q) + c b (rep q) := by
    intro q
    have h1 : (b : GQ) * (rep q : GQ) = (rep (b • q) : GQ) * (kk b q : GQ) := by
      have := congrArg (fun x : U => (x : GQ)) (rep_mul_cosetCocycle b q); push_cast at this; exact this.symm
    have h2 : (a : GQ) * (rep (b • q) : GQ) = (rep (a • (b • q)) : GQ) * (kk a (b • q) : GQ) := by
      have := congrArg (fun x : U => (x : GQ)) (rep_mul_cosetCocycle a (b • q)); push_cast at this; exact this.symm
    have m1 : (kk a (b • q) : GQ) ∈ U' := Subgroup.mem_subgroupOf.1 (cosetCocycle_mem a (b • q))
    have m2 : (kk b q : GQ) ∈ U' := Subgroup.mem_subgroupOf.1 (cosetCocycle_mem b q)
    have e1 := cyc a a.2 b b.2 (rep q) (rep q).2
    have e2 := cyc a a.2 (rep (b • q)) (rep _).2 (kk b q) (kk b q).2
    have e3 := cyc (rep (a • (b • q))) (rep _).2 (kk a (b • q)) (kk _ _).2 (kk b q) (kk b q).2
    have e4 := hu _ m1 _ m2
    rw [← h1] at e2
    rw [← h2] at e3
    rw [mul_smul, cosetCocycle_mul₂]
    push_cast
    linear_combination (norm := module) e1 - e2 + e3 + e4
  have hs := Finset.sum_congr rfl (fun q (_ : q ∈ (Finset.univ : Finset (U ⧸ U'.subgroupOf U))) => key q)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ] at hs
  have r1 := Equiv.sum_comp (MulAction.toPerm (β := U ⧸ U'.subgroupOf U) b) (fun q => c a (rep q))
  have r2 := Equiv.sum_comp (MulAction.toPerm (β := U ⧸ U'.subgroupOf U) b) (fun q => u' (kk a q))
  have r3 := Equiv.sum_comp (MulAction.toPerm (β := U ⧸ U'.subgroupOf U) b) (fun q => c (rep (a • q)) (kk a q))
  simp only [MulAction.toPerm_apply] at r1 r2 r3
  simp only [avg, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination (norm := module) hs + r1 + r2 - r3

end Descent

theorem avg_mul {U U' : Subgroup GQ} [Fintype (U ⧸ U'.subgroupOf U)] {A : Type} [AddCommGroup A]
    {c : GQ → GQ → A} {u' : GQ → A} {W : OpenNormalSubgroup GQ} (hW : (W : Subgroup GQ) ≤ U ⊓ U')
    (hc : PoitouTate₃.IsRightInvariantTwoCochain (W : Set GQ) c) (hu : PoitouTate₃.IsRightInvariantOneCochain (W : Set GQ) u') (x : U) {j : GQ} (hj : j ∈ W) :
    avg U U' c u' ⟨x * j, U.mul_mem x.2 (hW hj).1⟩ = avg U U' c u' x := by
  unfold avg
  refine Finset.sum_congr rfl fun q _ => ?_
  have hcj : ∀ g ∈ (W : Subgroup GQ), ∀ r : GQ, r⁻¹ * g * r ∈ (W : Subgroup GQ) := fun g hg r => by
    have h := W.isNormal'.conj_mem g hg r⁻¹; rw [inv_inv] at h; exact h
  have hc' : ∀ r : GQ, r⁻¹ * j * r ∈ (W : Subgroup GQ) := hcj j hj
  have e : (⟨x * j, U.mul_mem x.2 (hW hj).1⟩ : U) • q = x • q := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have := (hW (hcj j⁻¹ (inv_mem hj) (q.out : GQ))).2
    have h2 : ∀ a b r : GQ, (a * b * r)⁻¹ * (a * r) = r⁻¹ * b⁻¹ * r := fun a b r => by group
    change ((x : GQ) * j * (q.out : GQ))⁻¹ * ((x : GQ) * (q.out : GQ)) ∈ U'
    rw [h2]; exact this
  have ek : ((kk ⟨x * j, U.mul_mem x.2 (hW hj).1⟩ q : U) : GQ) = (kk x q : GQ) * ((rep q : GQ)⁻¹ * j * rep q) := by
    simp only [kk, e]; push_cast; group
  rw [e, ek, hc.1 x j hj, hc.2 _ _ _ (hc' _), hu _ _ (hc' _)]

theorem descent {U : Subgroup GQ} (oU : IsOpen (U : Set GQ)) {N : OpenNormalSubgroup GQ}
    {A : Type} [AddCommGroup A] {m : ℕ} (hm : ∀ a : A, m • ((U ⊓ (N : Subgroup GQ)).relIndex U • a) = a)
    {c : GQ → GQ → A} (sm : PoitouTate₃.IsContinuousCochain2 c)
    (cyc : ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, c (a * b) d + c a b = c a (b * d) + c b d)
    {u' : GQ → A} (su : PoitouTate₃.IsContinuousCochain1 u')
    (hu : ∀ a ∈ U ⊓ (N : Subgroup GQ), ∀ b ∈ U ⊓ (N : Subgroup GQ), c a b = u' a + u' b - u' (a * b)) :
    ∃ u : GQ → A, PoitouTate₃.IsContinuousCochain1 u ∧ ∀ a ∈ U, ∀ b ∈ U, c a b = u a + u b - u (a * b) := by
  have oU' : IsOpen ((U ⊓ (N : Subgroup GQ) : Subgroup GQ) : Set GQ) := oU.inter N.isOpen
  have : Finite (U ⧸ (U ⊓ (N : Subgroup GQ)).subgroupOf U) := by
    have : Finite (GQ ⧸ (U ⊓ (N : Subgroup GQ))) := (U ⊓ (N : Subgroup GQ)).quotient_finite_of_isOpen oU'
    have : (U ⊓ (N : Subgroup GQ)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  let _ := Fintype.ofFinite (U ⧸ (U ⊓ (N : Subgroup GQ)).subgroupOf U)
  have hcard : Fintype.card (U ⧸ (U ⊓ (N : Subgroup GQ)).subgroupOf U) = (U ⊓ (N : Subgroup GQ)).relIndex U := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  obtain ⟨W₀, hW₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oU' (one_mem _)
  obtain ⟨N₁, hN₁⟩ := sm
  obtain ⟨N₂, hN₂⟩ := su
  let W : OpenNormalSubgroup GQ := N₁ ⊓ N₂ ⊓ W₀
  have hW : (W : Subgroup GQ) ≤ U ⊓ (U ⊓ (N : Subgroup GQ)) := fun j hj => ⟨(hW₀ hj.2).1, hW₀ hj.2⟩
  have hc : PoitouTate₃.IsRightInvariantTwoCochain (W : Set GQ) c := ⟨fun a j hj => hN₁.1 a j hj.1.1, fun a b j hj => hN₁.2 a b j hj.1.1⟩
  have hu' : PoitouTate₃.IsRightInvariantOneCochain (W : Set GQ) u' := fun a j hj => hN₂ a j hj.1.2
  classical
  refine ⟨fun x => if hx : x ∈ U then m • avg U (U ⊓ (N : Subgroup GQ)) c u' ⟨x, hx⟩ else 0, ⟨W, fun x j hj => ?_⟩,
    fun a ha b hb => ?_⟩
  · by_cases hx : x ∈ U
    · have hxj : x * j ∈ U := U.mul_mem hx (hW hj).1
      simp only [dif_pos hx, dif_pos hxj]
      rw [avg_mul hW hc hu' ⟨x, hx⟩ hj]
    · have hxj : x * j ∉ U := fun h => hx (by simpa using U.mul_mem h (U.inv_mem (hW hj).1))
      simp only [dif_neg hx, dif_neg hxj]
  · have e := card_smul_eq (U' := U ⊓ (N : Subgroup GQ)) cyc hu ⟨a, ha⟩ ⟨b, hb⟩
    rw [hcard] at e
    simp only [dif_pos ha, dif_pos hb, dif_pos (U.mul_mem ha hb)]
    rw [← hm (c a b), show (⟨a * b, U.mul_mem ha hb⟩ : U) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl]
    simp only at e
    rw [e, smul_sub, smul_add]

theorem exists_inv_index {p : ℕ} [hp : Fact p.Prime] {U : Subgroup GQ} {N : OpenNormalSubgroup GQ}
    (hN : ∀ g : GQ, g ∈ N ↔ (PadicInt.toZModPow 1) ((PoitouTate₃.ratCyclotomicCharacter p g : ℤ_[p]ˣ) : ℤ_[p]) = 1)
    {A : Type} [AddCommGroup A] (tor : ∀ t : A, p • t = 0) :
    ∃ m : ℕ, ∀ a : A, m • ((U ⊓ (N : Subgroup GQ)).relIndex U • a) = a := by
  let f : GQ →* (ZMod (p ^ 1))ˣ := (Units.map (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)).toMonoidHom).comp (PoitouTate₃.ratCyclotomicCharacter p)
  have hker : (N : Subgroup GQ) = f.ker := by
    ext g
    rw [MonoidHom.mem_ker, Units.ext_iff]
    simp [f]; exact hN g
  have h1 : (N : Subgroup GQ).index ∣ p - 1 := by
    rw [hker, Subgroup.index_ker]
    have := Subgroup.card_subgroup_dvd_card f.range
    rw [Nat.card_eq_fintype_card (α := (ZMod (p ^ 1))ˣ), ZMod.card_units_eq_totient] at this
    have e : (p ^ 1).totient = p - 1 := by rw [pow_one, Nat.totient_prime hp.out]
    rwa [e] at this
  have h2 : (U ⊓ (N : Subgroup GQ)).relIndex U ∣ p - 1 := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_dvd_index_of_normal _ _).trans h1
  have hcop : Nat.Coprime ((U ⊓ (N : Subgroup GQ)).relIndex U) p := by
    refine Nat.Coprime.coprime_dvd_left h2 ?_
    have := hp.out.two_le
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hne : (((U ⊓ (N : Subgroup GQ)).relIndex U : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 hcop.symm
  set m : ℕ := ((((U ⊓ (N : Subgroup GQ)).relIndex U : ℕ) : ZMod p)⁻¹).val
  have hm : (U ⊓ (N : Subgroup GQ)).relIndex U * m % p = 1 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hne, ZMod.val_one]
  refine ⟨m, fun a => ?_⟩
  rw [smul_smul, mul_comm, ← Nat.div_add_mod ((U ⊓ (N : Subgroup GQ)).relIndex U * m) p, hm, add_smul, mul_comm, mul_smul,
    tor, smul_zero, zero_add, one_smul]

theorem sha_two_vanishing_totallyComplex {p : ℕ} [Fact p.Prime] {U : Subgroup GQ} (oU : IsOpen (U : Set GQ)) (tc : ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U)
    {A : Type} [AddCommGroup A] (tor : ∀ t : A, p • t = 0)
    {c : GQ → GQ → A} (sm : PoitouTate₃.IsContinuousCochain2 c)
    (cyc : ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, c (a * b) d + c a b = c a (b * d) + c b d)
    (loc : ∀ v : QPlace, ∃ u : GQ → A, PoitouTate₃.IsContinuousCochain1 u ∧
      ∀ a ∈ v.D ⊓ U, ∀ b ∈ v.D ⊓ U, c a b = u a + u b - u (a * b)) :
    ∃ u : GQ → A, PoitouTate₃.IsContinuousCochain1 u ∧ ∀ a ∈ U, ∀ b ∈ U, c a b = u a + u b - u (a * b) := by
  obtain ⟨N, hN⟩ := PoitouTate₃.Unram.exists_ker_eps p 1
  obtain ⟨u', su', hu'⟩ := hasse_principle_two_cocycle_p_torsion oU tc hN tor sm cyc loc
  obtain ⟨m, hm⟩ := exists_inv_index (U := U) hN tor
  exact descent oU hm sm cyc su' hu'

theorem exists_smooth_extension_of_isLocallyConstant {D : Subgroup GQ} (hD : IsClosed (D : Set GQ)) {A : Type} [AddCommGroup A] (f : D → A)
    (hf : IsLocallyConstant f) : ∃ g : GQ → A, PoitouTate₃.IsContinuousCochain1 g ∧ ∀ x : D, g x = f x := by
  classical
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  obtain ⟨N', hN'⟩ := PoitouTate₃.isContinuousCochain1_of_isLocallyConstant hf
  obtain ⟨O, oO, hO⟩ := isOpen_induced_iff.1 N'.isOpen
  have one : (1 : GQ) ∈ O := by
    have : (1 : D) ∈ (N'.toOpenSubgroup : Set D) := N'.toOpenSubgroup.one_mem
    rw [← hO] at this; exact this
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oO one
  have key : ∀ d d' : D, (d : GQ)⁻¹ * d' ∈ (W : Subgroup GQ) → f d = f d' := fun d d' h => by
    have hm : d⁻¹ * d' ∈ (N'.toOpenSubgroup : Set D) := by rw [← hO]; exact hW h
    have := hN' d (d⁻¹ * d') hm
    rw [mul_inv_cancel_left] at this; exact this.symm
  refine ⟨fun x => if h : ∃ d : D, (d : GQ)⁻¹ * x ∈ (W : Subgroup GQ) then f h.choose else 0, ⟨W, fun x j hj => ?_⟩, fun x => ?_⟩
  · have iff : (∃ d : D, (d : GQ)⁻¹ * (x * j) ∈ (W : Subgroup GQ)) ↔ ∃ d : D, (d : GQ)⁻¹ * x ∈ (W : Subgroup GQ) := by
      constructor
      · rintro ⟨d, hd⟩; have := (W : Subgroup GQ).mul_mem hd ((W : Subgroup GQ).inv_mem hj)
        rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this; exact ⟨d, this⟩
      · rintro ⟨d, hd⟩; have := (W : Subgroup GQ).mul_mem hd hj
        rw [mul_assoc] at this; exact ⟨d, this⟩
    by_cases h : ∃ d : D, (d : GQ)⁻¹ * x ∈ (W : Subgroup GQ)
    · have h' := iff.2 h
      simp only [dif_pos h, dif_pos h']
      refine key _ _ ?_
      have a := h'.choose_spec
      have b := h.choose_spec
      have := (W : Subgroup GQ).mul_mem ((W : Subgroup GQ).mul_mem a ((W : Subgroup GQ).inv_mem hj)) ((W : Subgroup GQ).inv_mem b)
      simpa [mul_assoc] using this
    · have h' := mt iff.1 h
      simp only [dif_neg h, dif_neg h']
  · have h : ∃ d : D, (d : GQ)⁻¹ * x ∈ (W : Subgroup GQ) := ⟨x, by simp⟩
    simp only [dif_pos h]
    exact key _ _ h.choose_spec

theorem loc_S {p : ℕ} [Fact p.Prime] {H : LimitField p} {M : Subgroup GQ} (oM : IsOpen (M : Set GQ))
    (hM : M.comap (toAbsoluteGalois p).toMonoidHom = (H : Subgroup (𝔾 p))) (v : QPlace) {A : Type} [AddCommGroup A]
    {c : 𝔾 p → 𝔾 p → A} {u : 𝔾 p → A}
    (hu : IsLocallyConstant (fun g : ((Place.ofQ p v).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => u g))
    (hc : ∀ a ∈ (Place.ofQ p v).D ⊓ H.toSubgroup, ∀ b ∈ (Place.ofQ p v).D ⊓ H.toSubgroup, c a b = u a + u b - u (a * b)) :
    ∃ ub : GQ → A, PoitouTate₃.IsContinuousCochain1 ub ∧ ∀ a ∈ v.D ⊓ M, ∀ b ∈ v.D ⊓ M, c (ofAbsGaloisRat p a) (ofAbsGaloisRat p b) = ub a + ub b - ub (a * b) := by
  have memH : ∀ g : 𝔾 p, g ∈ H.toSubgroup ↔ toAbsoluteGalois p g ∈ M := fun g => by
    rw [show H.toSubgroup = (H : Subgroup (𝔾 p)) from rfl, ← hM]; exact Iff.rfl
  have hclD : IsClosed (((Place.ofQ p v).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) : Set (𝔾 p)) :=
    (Place.isClosed_D _).inter H.isClosed
  have : CompactSpace ((Place.ofQ p v).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) := isCompact_iff_compactSpace.mp hclD.isCompact
  let e : ((Place.ofQ p v).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) ≃ (v.D ⊓ M : Subgroup GQ) :=
    { toFun := fun y => ⟨toAbsoluteGalois p y, Place.ofAbsGaloisRat_mem_D_ofQ.1 (by rw [Place.ofAbsGaloisRat_toGQ_of_mem_decomposition y.2.1]; exact y.2.1),
        (memH y).1 y.2.2⟩
      invFun := fun x => ⟨ofAbsGaloisRat p x, Place.ofAbsGaloisRat_mem_D_ofQ.2 x.2.1, (memH _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact x.2.2)⟩
      left_inv := fun y => Subtype.ext (Place.ofAbsGaloisRat_toGQ_of_mem_decomposition y.2.1)
      right_inv := fun x => Subtype.ext (toAbsGaloisRat_ofAbsGaloisRat (x : GQ)) }
  have ce : Continuous e := Continuous.subtype_mk ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) _
  let h := ce.homeoOfEquivCompactToT2
  have hf : IsLocallyConstant (fun x : (v.D ⊓ M : Subgroup GQ) => u (ofAbsGaloisRat p x)) :=
    hu.comp_continuous h.symm.continuous
  obtain ⟨ub, sub, hub⟩ := exists_smooth_extension_of_isLocallyConstant ((QPlace.isClosed_D v).inter (Subgroup.isClosed_of_isOpen M oM)) _ hf
  · refine ⟨ub, sub, fun a ha b hb => ?_⟩
    have ha' : ofAbsGaloisRat p a ∈ (Place.ofQ p v).D ⊓ H.toSubgroup :=
      ⟨Place.ofAbsGaloisRat_mem_D_ofQ.2 ha.1, (memH _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact ha.2)⟩
    have hb' : ofAbsGaloisRat p b ∈ (Place.ofQ p v).D ⊓ H.toSubgroup :=
      ⟨Place.ofAbsGaloisRat_mem_D_ofQ.2 hb.1, (memH _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hb.2)⟩
    rw [hc _ ha' _ hb', hub ⟨a, ha⟩, hub ⟨b, hb⟩, hub ⟨a * b, (v.D ⊓ M).mul_mem ha hb⟩, map_mul]

theorem loc_unr {p : ℕ} [hp : Fact p.Prime] {M : Subgroup GQ} (oM : IsOpen (M : Set GQ)) (v : QPlace)
    {A : Type} [AddCommGroup A] (tor : ∀ t : A, p • t = 0) {c : GQ → GQ → A} (sm : PoitouTate₃.IsContinuousCochain2 c)
    (cyc : ∀ a ∈ M, ∀ b ∈ M, ∀ d ∈ M, c (a * b) d + c a b = c a (b * d) + c b d)
    (unr : ∀ a ∈ v.D ⊓ M, ∀ b ∈ v.D ⊓ M, ∀ j ∈ ((v.I ⊓ M : Subgroup GQ) : Set GQ), c (a * j) b = c a b ∧ c a (b * j) = c a b) :
    ∃ u : GQ → A, PoitouTate₃.IsContinuousCochain1 u ∧ ∀ a ∈ v.D ⊓ M, ∀ b ∈ v.D ⊓ M, c a b = u a + u b - u (a * b) := by
  obtain ⟨φ, hφ⟩ := PoitouTate₃.Unram.exists_isZhat v oM
  obtain ⟨u, su, hu⟩ := hφ.bd2 (ρ := fun _ => AddMonoidHom.id A) (PoitouTate₃.IsContinuousCochain1.const _) (fun _ _ _ _ => rfl)
    hp.out.ne_zero tor ⟨sm, fun a ha b hb e he => by
      simp only [PoitouTate₃.d2, AddMonoidHom.id_apply]
      have := cyc a ha.2 b hb.2 e he.2
      rw [show c (a * b) e = c a (b * e) + c b e - c a b from eq_sub_of_add_eq this]; abel⟩ unr
  exact ⟨u, su, fun a ha b hb => by rw [hu a ha b hb, PoitouTate₃.d1, AddMonoidHom.id_apply]; abel⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction.DeepQ

namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction
open ArtinSoluble ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem sha_two_trivial_coefficients_eq_zero (hp : p ≠ 2) {H : LimitField p} (fxH : IsFixedField H.toSubgroup) (hC : TotallyComplex H.toSubgroup)
    {S : Set (Place p)} (hS : ArtinSoluble.IsLevel H.toSubgroup S)
    {A : Type} [AddCommGroup A] [Finite A] (tor : ∀ t : A, p • t = 0)
    {K : Subgroup (𝔾 p)} (oK : IsOpen (K : Set (𝔾 p))) (KH : K ≤ H.toSubgroup)
    (nK : ∀ g ∈ H, ∀ k ∈ K, g * k * g⁻¹ ∈ K) (kerK : ∀ g ∈ H, toAbsoluteGalois p g = 1 → g ∈ K)
    (unrK : ∀ w ∉ S, w.IsFixed → w.I ⊓ H.toSubgroup ≤ K)
    {c : 𝔾 p → 𝔾 p → A} (cK : ∀ a ∈ H, ∀ b ∈ H, ∀ k ∈ K, c (a * k) b = c a b ∧ c a (b * k) = c a b)
    (cyc : ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, c (a * b) d + c a b = c a (b * d) + c b d)
    (loc : ∀ w ∈ S, ∃ u : 𝔾 p → A, IsLocallyConstant (fun g : (w.D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => u g) ∧
      ∀ a ∈ w.D ⊓ H.toSubgroup, ∀ b ∈ w.D ⊓ H.toSubgroup, c a b = u a + u b - u (a * b)) :
    ∃ (u : 𝔾 p → A) (K₁ : Subgroup (𝔾 p)), IsOpen (K₁ : Set (𝔾 p)) ∧ K₁ ≤ H.toSubgroup ∧
      (∀ g ∈ H, toAbsoluteGalois p g = 1 → g ∈ K₁) ∧ (∀ a ∈ H, ∀ k ∈ K₁, u (a * k) = u a) ∧
      ∀ a ∈ H, ∀ b ∈ H, c a b = u a + u b - u (a * b) := by
  classical
  obtain ⟨M, oM, hM⟩ := R.Setting.Aux.exists_comap fxH
  have memH : ∀ g : 𝔾 p, g ∈ H.toSubgroup ↔ toAbsoluteGalois p g ∈ M := fun g => by
    rw [show H.toSubgroup = (H : Subgroup (𝔾 p)) from rfl, ← hM]; exact Iff.rfl
  have ofH : ∀ x ∈ M, ofAbsGaloisRat p x ∈ H.toSubgroup := fun x hx => (memH _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hx)
  have memK : ∀ g k : 𝔾 p, k ∈ K → toAbsoluteGalois p g = toAbsoluteGalois p k → g ∈ K := fun g k hk e => by
    have h1 : k⁻¹ * g ∈ K := kerK _ (fxH _ (by rw [map_mul, map_inv, e, inv_mul_cancel]))
      (by rw [map_mul, map_inv, e, inv_mul_cancel])
    simpa using K.mul_mem hk h1
  have oV : IsOpen (toAbsoluteGalois p '' (K : Set (𝔾 p))) := by
    have e : toAbsoluteGalois p '' (K : Set (𝔾 p)) = (toAbsoluteGalois p '' (K : Set (𝔾 p))ᶜ)ᶜ := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩ ⟨g, hg, e⟩
        exact hg (memK g k hk e)
      · intro hx
        obtain ⟨g, rfl⟩ := toAbsGaloisRat_surjective (p := p) x
        by_contra hg
        exact hx ⟨g, fun h => hg ⟨g, h, rfl⟩, rfl⟩
    rw [e, isOpen_compl_iff]
    exact (oK.isClosed_compl.isCompact.image (toAbsoluteGalois p).continuous).isClosed
  have oneV : (1 : GQ) ∈ toAbsoluteGalois p '' (K : Set (𝔾 p)) ∩ M := ⟨⟨1, K.one_mem, map_one _⟩, M.one_mem⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oV.inter oM) oneV
  have WM : ∀ j ∈ (W : Subgroup GQ), j ∈ M := fun j hj => (hW hj).2
  have WK : ∀ j ∈ (W : Subgroup GQ), ofAbsGaloisRat p j ∈ K := fun j hj => by
    obtain ⟨k, hk, e⟩ := (hW hj).1
    exact memK _ k hk (by rw [toAbsGaloisRat_ofAbsGaloisRat, e])
  let cb : GQ → GQ → A := fun x y => if x ∈ M ∧ y ∈ M then c (ofAbsGaloisRat p x) (ofAbsGaloisRat p y) else 0
  have cb_eq : ∀ x ∈ M, ∀ y ∈ M, cb x y = c (ofAbsGaloisRat p x) (ofAbsGaloisRat p y) := fun x hx y hy => if_pos ⟨hx, hy⟩
  have sm : PoitouTate₃.IsContinuousCochain2 cb := by
    refine ⟨W, fun a j hj => funext fun b => ?_, fun a b j hj => ?_⟩
    · by_cases ha : a ∈ M
      · by_cases hb : b ∈ M
        · rw [cb_eq _ (M.mul_mem ha (WM j hj)) _ hb, cb_eq _ ha _ hb, map_mul]
          exact (cK _ (ofH _ ha) _ (ofH _ hb) _ (WK j hj)).1
        · simp only [cb, hb, and_false, if_false]
      · have haj : a * j ∉ M := fun h => ha (by simpa using M.mul_mem h (M.inv_mem (WM j hj)))
        simp only [cb, ha, haj, false_and, if_false]
    · by_cases ha : a ∈ M
      · by_cases hb : b ∈ M
        · rw [cb_eq _ ha _ (M.mul_mem hb (WM j hj)), cb_eq _ ha _ hb, map_mul]
          exact (cK _ (ofH _ ha) _ (ofH _ hb) _ (WK j hj)).2
        · have hbj : b * j ∉ M := fun h => hb (by simpa using M.mul_mem h (M.inv_mem (WM j hj)))
          simp only [cb, hb, hbj, and_false, if_false]
      · simp only [cb, ha, false_and, if_false]
  have cyc' : ∀ a ∈ M, ∀ b ∈ M, ∀ d ∈ M, cb (a * b) d + cb a b = cb a (b * d) + cb b d := fun a ha b hb d hd => by
    rw [cb_eq _ (M.mul_mem ha hb) _ hd, cb_eq _ ha _ hb, cb_eq _ ha _ (M.mul_mem hb hd), cb_eq _ hb _ hd, map_mul, map_mul]
    exact cyc _ (ofH _ ha) _ (ofH _ hb) _ (ofH _ hd)
  have tc : ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ M := fun g hg => hC (ofAbsGaloisRat p g) ((memH _).2 (by
    rw [map_mul, map_mul, map_inv, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat, toAbsGaloisRat_ofAbsGaloisRat]; exact hg))
  have loc' : ∀ v : QPlace, ∃ u : GQ → A, PoitouTate₃.IsContinuousCochain1 u ∧
      ∀ a ∈ v.D ⊓ M, ∀ b ∈ v.D ⊓ M, cb a b = u a + u b - u (a * b) := fun v => by
    by_cases hw : Place.ofQ p v ∈ S
    · obtain ⟨u, hu1, hu2⟩ := loc _ hw
      obtain ⟨ub, sub, hub⟩ := DeepQ.loc_S oM hM v hu1 hu2
      exact ⟨ub, sub, fun a ha b hb => by rw [cb_eq _ ha.2 _ hb.2]; exact hub a ha b hb⟩
    · have fx : (Place.ofQ p v).IsFixed := ⟨v.char, by rw [Place.ofQ, Place.char_ofSeq]; rfl⟩
      refine DeepQ.loc_unr oM v tor sm cyc' fun a ha b hb j hj => ?_
      have hjK : ofAbsGaloisRat p j ∈ K := unrK _ hw fx ⟨Place.ofAbsGaloisRat_mem_I_ofQ.2 hj.1, ofH _ hj.2⟩
      rw [cb_eq _ (M.mul_mem ha.2 hj.2) _ hb.2, cb_eq _ ha.2 _ hb.2, cb_eq _ ha.2 _ (M.mul_mem hb.2 hj.2), map_mul, map_mul]
      exact cK _ (ofH _ ha.2) _ (ofH _ hb.2) _ hjK
  obtain ⟨ub, ⟨W₁, hW₁⟩, hub⟩ := DeepQ.sha_two_vanishing_totallyComplex oM tc tor sm cyc' loc'
  refine ⟨fun g => ub (toAbsoluteGalois p g), (W₁ : Subgroup GQ).comap (toAbsoluteGalois p).toMonoidHom ⊓ H.toSubgroup,
    ((W₁.isOpen.preimage (toAbsoluteGalois p).continuous).inter H.isOpen), inf_le_right,
    fun g hg h1 => ⟨show toAbsoluteGalois p g ∈ (W₁ : Subgroup GQ) by rw [h1]; exact one_mem _, hg⟩,
    fun a _ k hk => by simp only [map_mul]; exact hW₁ _ _ hk.1, fun a ha b hb => ?_⟩
  have key : ∀ g ∈ H.toSubgroup, ∃ k ∈ K, ofAbsGaloisRat p (toAbsoluteGalois p g) = g * k := fun g hg =>
    ⟨g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g), kerK _ (H.mul_mem (H.inv_mem hg) (ofH _ ((memH _).1 hg)))
      (by rw [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat, inv_mul_cancel]), by group⟩
  obtain ⟨ka, hka, ea⟩ := key a ha
  obtain ⟨kb, hkb, eb⟩ := key b hb
  have e1 := hub _ ((memH _).1 ha) _ ((memH _).1 hb)
  rw [cb_eq _ ((memH _).1 ha) _ ((memH _).1 hb), ea, eb, (cK _ ha _ (H.mul_mem hb (KH hkb)) _ hka).1,
    (cK _ ha _ hb _ hkb).2] at e1
  simp only [map_mul]; exact e1

theorem twist_unram (hp : p ≠ 2) {H : LimitField p} (fxH : IsFixedField H.toSubgroup) (hC : TotallyComplex H.toSubgroup)
    {S : Set (Place p)} (hS : ArtinSoluble.IsLevel H.toSubgroup S)
    {A : Type} [AddCommGroup A] [Finite A] (tor : ∀ t : A, p • t = 0)
    {u : 𝔾 p → A} {K₁ : Subgroup (𝔾 p)} (oK₁ : IsOpen (K₁ : Set (𝔾 p))) (K₁H : K₁ ≤ H.toSubgroup)
    (kerK₁ : ∀ g ∈ H, toAbsoluteGalois p g = 1 → g ∈ K₁) (uK : ∀ a ∈ H, ∀ k ∈ K₁, u (a * k) = u a)
    (unr : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (a * j) = u a + u j - u 1)
    (unrL : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (j * a) = u j + u a - u 1)
    (X : Finset ℕ) :
    ∃ (u' : 𝔾 p → A) (Q : Finset ℕ) (K₂ : Subgroup (𝔾 p)), p ∉ Q ∧ Disjoint Q X ∧ IsOpen (K₂ : Set (𝔾 p)) ∧
      K₂ ≤ H.toSubgroup ∧ (∀ g ∈ H, toAbsoluteGalois p g = 1 → g ∈ K₂) ∧ (∀ a ∈ H, ∀ k ∈ K₂, u' (a * k) = u' a) ∧
      (∀ a ∈ H, ∀ b ∈ H, u' a + u' b - u' (a * b) = u a + u b - u (a * b)) ∧
      ∀ w ∉ S, w.IsFixed → w ∉ above p Q → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u' (a * j) = u' a :=
  TwistAux.twist_main hp fxH hC hS tor oK₁ K₁H kerK₁ uK unr unrL X

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction
