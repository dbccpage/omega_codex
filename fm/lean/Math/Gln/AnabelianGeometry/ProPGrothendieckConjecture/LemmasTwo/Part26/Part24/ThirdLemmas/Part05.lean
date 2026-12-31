import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
theorem eq_top_of_sup_commutator_eq_top_of_isPGroup (hG : IsPGroup p G) (H : Subgroup G) (h : H ⊔ commutator G = ⊤) : H = ⊤ := by
  by_contra hH
  have := hG.isNilpotent
  obtain ⟨M, hM, le⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have nM : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  refine (Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ M)).ne ?_
  have e : Subgroup.map (QuotientGroup.mk' M) (M ⊔ commutator G) = ⊤ := by
    rw [eq_top_iff.2 (h.symm.le.trans (sup_le_sup_right le _)), Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  rwa [Subgroup.map_sup, (M.map_eq_bot_iff).2 (QuotientGroup.ker_mk' M).ge, bot_sup_eq, commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M), ← commutator_def] at e
variable (L : Subgroup G)
def automorphismsTrivialModulo : Subgroup (MulAut G) where
  carrier := {α | ∀ z, z⁻¹ * α z ∈ L}
  one_mem' := fun z => by simp
  mul_mem' := fun {α β} ha hb z => by
    have h := L.mul_mem (hb z) (ha (β z))
    rwa [mul_assoc, mul_inv_cancel_left] at h
  inv_mem' := fun {α} ha z => by
    have h := L.inv_mem (ha (α⁻¹ z))
    rwa [mul_inv_rev, inv_inv, MulAut.apply_inv_self] at h
def mapsTrivialModulo : SubMulAction (automorphismsTrivialModulo L) (G → G) where
  carrier := {w | ∀ z, z⁻¹ * w z ∈ L}
  smul_mem' := fun α w hw z => by
    have h := L.mul_mem (hw z) (α.2 (w z))
    rw [mul_assoc, mul_inv_cancel_left] at h
    exact h
def mapsTrivialModuloEquiv : mapsTrivialModulo L ≃ (G → L) where
  toFun w z := ⟨z⁻¹ * w.1 z, w.2 z⟩
  invFun u := ⟨fun z => z * u z, fun z => by rw [inv_mul_cancel_left]; exact (u z).2⟩
  left_inv w := Subtype.ext (funext fun z => mul_inv_cancel_left _ _)
  right_inv u := funext fun z => Subtype.ext (inv_mul_cancel_left _ _)
theorem isPGroup_automorphismsTrivialModulo (hG : IsPGroup p G) (hL : L ≤ commutator G) : IsPGroup p (automorphismsTrivialModulo L) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hG.to_subgroup L)
  refine IsPGroup.of_card (n := (Nat.card (automorphismsTrivialModulo L)).primeFactorsList.length) (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq dv => ?_)
  by_contra ne
  have := Fact.mk hq
  obtain ⟨γ, hγ⟩ := exists_prime_orderOf_dvd_card' q dv
  have pz : IsPGroup q (Subgroup.zpowers γ) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hγ, pow_one])
  have cO : Nat.card (mapsTrivialModulo L) = Nat.card L ^ Nat.card G := (Nat.card_congr (mapsTrivialModuloEquiv L)).trans Nat.card_fun
  obtain ⟨w, hw⟩ := pz.nonempty_fixed_point_of_prime_not_dvd_card (mapsTrivialModulo L) (by
    rw [cO, hk, ← pow_mul]; exact fun d => ne ((Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow d)))
  have fx : ∀ z, γ.1 (w.1 z) = w.1 z := fun z => congrFun (congrArg Subtype.val (hw ⟨γ, Subgroup.mem_zpowers γ⟩)) z
  have top : MonoidHom.eqLocus γ.1.toMonoidHom (MonoidHom.id G) = ⊤ := eq_top_of_sup_commutator_eq_top_of_isPGroup hG _ (eq_top_iff.2 fun z _ => by
    have h := mul_mem (Subgroup.mem_sup_left (show w.1 z ∈ MonoidHom.eqLocus γ.1.toMonoidHom (MonoidHom.id G) from fx z)) (Subgroup.mem_sup_right (hL (L.inv_mem (w.2 z))))
    rwa [show w.1 z * (z⁻¹ * w.1 z)⁻¹ = z by group] at h)
  have g1 : γ = 1 := Subtype.ext (MulEquiv.ext fun x => (top ▸ Subgroup.mem_top x : x ∈ MonoidHom.eqLocus γ.1.toMonoidHom (MonoidHom.id G)))
  exact hq.ne_one (by rw [← hγ, g1, orderOf_one])
variable {L} [L.Normal] {P A : Type} [Group P] [Group A] [Finite A] (ρ : A →* MulAut P) (φ : P →* G ⧸ L)
def compatiblePairsSubgroup : Subgroup (A × MulAut G) :=
  let E₀ : Submonoid (A × MulAut G) := { carrier := {x | IntertwinesModSubgroup φ (ρ x.1) x.2}, one_mem' := fun y z h => by simpa using h, mul_mem' := fun {a b} ha hb y z h => (by
    rw [Prod.fst_mul, map_mul, Prod.snd_mul]; exact ha _ _ (hb y z h)) }
  { E₀ with inv_mem' := fun {x} hx => Submonoid.powers_le.2 hx (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x))) }
end
theorem q5_holds : Q5 := by
  intro p _ G _ _ hG
  refine ⟨eq_top_of_sup_commutator_eq_top_of_isPGroup hG, fun P A _ _ ρ L _ φ hA hL sφ hα => ?_⟩
  have fA : Finite A := Nat.finite_of_card_ne_zero fun h => hA (h ▸ dvd_zero p)
  have sπ : Function.Surjective ((MonoidHom.fst A (MulAut G)).comp (compatiblePairsSubgroup ρ φ).subtype) := fun e => by
    obtain ⟨α, h⟩ := hα e
    have su : Function.Surjective α := MonoidHom.range_eq_top.1 (eq_top_of_sup_commutator_eq_top_of_isPGroup hG _ (eq_top_iff.2 fun z _ => by
      obtain ⟨y, hy⟩ := sφ z
      obtain ⟨z', hz⟩ := QuotientGroup.mk_surjective (φ ((ρ e)⁻¹ y))
      have c := h _ _ hz.symm
      rw [MulAut.apply_inv_self, hy] at c
      have m := mul_mem (Subgroup.mem_sup_left (show α z' ∈ α.range from ⟨z', rfl⟩)) (Subgroup.mem_sup_right (hL (QuotientGroup.eq.1 c.symm)))
      rwa [mul_inv_cancel_left] at m))
    exact ⟨⟨(e, MulEquiv.ofBijective α ⟨Finite.injective_iff_surjective.2 su, su⟩), h⟩, rfl⟩
  obtain ⟨π, pe, sπ⟩ : ∃ π : compatiblePairsSubgroup ρ φ →* A, (∀ x, π x = x.1.1) ∧ Function.Surjective π := ⟨_, fun _ => rfl, sπ⟩
  have pN : IsPGroup p π.ker := (isPGroup_automorphismsTrivialModulo L hG hL).of_injective (((MonoidHom.snd A (MulAut G)).comp ((compatiblePairsSubgroup ρ φ).subtype.comp π.ker.subtype)).codRestrict (automorphismsTrivialModulo L) fun x z => by
      obtain ⟨y, hy⟩ := sφ z
      have c := x.1.2 y z hy
      have e1 : x.1.1.1 = 1 := (pe x.1).symm.trans x.2
      rw [e1, map_one, MulAut.one_apply, hy] at c
      exact QuotientGroup.eq.1 c) fun x x' h => Subtype.ext (Subtype.ext (Prod.ext
        (((pe x.1).symm.trans x.2).trans ((pe x'.1).symm.trans x'.2).symm) (congrArg Subtype.val h)))
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 pN
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime (N := π.ker) (by
    rw [hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 sπ, Subgroup.card_top]
    exact Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hA))
  have bij : Function.Bijective (π.comp H.subtype) := ⟨(injective_iff_map_eq_one _).2 fun h e => Subtype.ext (Subgroup.mem_bot.1 (hH.disjoint.le_bot ⟨e, h.2⟩)), fun a => by
    obtain ⟨x, rfl⟩ := sπ a
    obtain ⟨⟨n, h⟩, e⟩ := hH.2 x
    exact ⟨h, by rw [← e]; exact (one_mul _).symm.trans ((congrArg (· * π h.1) (n.2 : π n.1 = 1).symm).trans (map_mul π _ _).symm)⟩⟩
  refine ⟨(MonoidHom.snd A (MulAut G)).comp ((compatiblePairsSubgroup ρ φ).subtype.comp (H.subtype.comp (MulEquiv.ofBijective _ bij).symm.toMonoidHom)), fun e => ?_⟩
  have h := ((MulEquiv.ofBijective _ bij).symm e).1.2
  have e1 : ((MulEquiv.ofBijective _ bij).symm e).1.1.1 = e := (pe _).symm.trans ((MulEquiv.ofBijective _ bij).apply_symm_apply e)
  have h2 : IntertwinesModSubgroup φ (ρ ((MulEquiv.ofBijective _ bij).symm e).1.1.1) ((MulEquiv.ofBijective _ bij).symm e).1.1.2 := h
  rw [e1] at h2
  exact h2
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
