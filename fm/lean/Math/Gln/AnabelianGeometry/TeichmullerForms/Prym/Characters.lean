import Gln.AnabelianGeometry.TeichmullerForms.Prym.Characters.Unitriangular

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}}

def IsRamifiedOutside {G Z : Type*} [Group G] [Group Z] (Λ : Subgroup G) {H : Subgroup G}
    (χ : H →* Z) : Prop :=
  ∀ γ ∉ Λ, ∀ z, ∃ (k : ℕ) (h : γ ^ k ∈ H), χ ⟨γ ^ k, h⟩ = z

theorem IsRamifiedOutside.mono {G Z : Type*} [Group G] [Group Z] {Λ Λ' H : Subgroup G} {χ : H →* Z}
    (h : IsRamifiedOutside Λ χ) (hΛ : Λ ≤ Λ') : IsRamifiedOutside Λ' χ :=
  fun γ hγ => h γ fun hγ' => hγ (hΛ hγ')

theorem isUnit_of_castHom_ne_zero {r : ℕ} {hr : p ∣ p ^ r} {z : ZMod (p ^ r)}
    (h : ZMod.castHom hr (ZMod p) z ≠ 0) : IsUnit z := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h
  exact (ZMod.isUnit_iff_coprime ..).2 (Nat.Prime.coprime_pow_of_not_dvd Fact.out h)

theorem exists_character_of_pow_mem (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (Λ : OpenNormalSubgroup P)
    {γ : P} (hγ : γ ∉ Λ) (h : γ ^ p ∈ Λ) :
    ∃ ψ : Λ.toSubgroup →* Multiplicative (ZMod p), IsLocallyConstant ψ ∧ ψ ⟨γ ^ p, h⟩ ≠ 1 := by
  have hp : p.Prime := Fact.out
  let π := QuotientGroup.mk' Λ.toSubgroup
  have hπ (δ) : π δ = 1 ↔ δ ∈ Λ := QuotientGroup.eq_one_iff δ
  let C := Subgroup.zpowers (π γ)
  let e : C ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq
    ((Nat.card_zpowers _).trans (orderOf_eq_prime ((hπ _).2 h) (mt (hπ γ).1 hγ))) (Nat.card_zmod p)
  let M : OpenSubgroup P := ⟨C.comap π, Rigidity.isLocallyConstant_mk Λ C⟩
  have le : Λ.toSubgroup ≤ M := QuotientGroup.le_comap_mk' ..
  have const : IsLocallyConstant (π.subgroupComap C) := .desc _ Subtype.val
    ((Rigidity.isLocallyConstant_mk Λ).comp_continuous continuous_subtype_val) Subtype.val_injective
  have dvd := dvd_pow_self p two_ne_zero
  obtain ⟨ψ, hψ, lift⟩ := exists_lift_character hg hP M dvd
    (χ := e.toMonoidHom.comp (π.subgroupComap C)) (const.comp e)
  let q := (ZMod.castHom dvd (ZMod p)).toAddMonoidHom.toMultiplicative
  have mem (δ) : ψ δ ∈ q.ker ↔ δ.1 ∈ Λ :=
    (lift δ).congr_left.trans (e.map_eq_one_iff.trans (Subtype.ext_iff.trans (hπ δ)))
  have card : Nat.card q.ker = p := mul_right_cancel₀ hp.ne_zero <| by
    have := q.ker.card_mul_index
    rw [Subgroup.index_ker, q.range_eq_top.2 (ZMod.castHom_surjective dvd), Subgroup.card_top] at this
    exact (congrArg _ (Nat.card_zmod p).symm).trans (this.trans ((Nat.card_zmod _).trans (sq p)))
  let e' : q.ker ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq card (Nat.card_zmod p)
  let ψ' := (ψ.comp (Subgroup.inclusion le)).codRestrict q.ker fun δ => (mem _).2 δ.2
  refine ⟨e'.toMonoidHom.comp ψ', (IsLocallyConstant.desc ψ' Subtype.val
    (hψ.comp_continuous (continuous_inclusion le)) Subtype.val_injective).comp e', fun one => ?_⟩
  let γ' : M.toSubgroup := ⟨γ, Subgroup.mem_zpowers (π γ)⟩
  have unit : IsUnit (ψ γ').toAdd := isUnit_of_castHom_ne_zero (hr := dvd) (mt (mem γ').1 hγ)
  have : (ψ (γ' ^ p)).toAdd = 0 := congrArg Subtype.val (e'.map_eq_one_iff.1 one)
  rw [map_pow, toAdd_pow, nsmul_eq_mul, unit.mul_left_eq_zero, ZMod.natCast_eq_zero_iff] at this
  exact Nat.not_dvd_of_pos_of_lt hp.pos (lt_self_pow₀ hp.one_lt one_lt_two) this

theorem exists_character_of_notMem (hg : 1 ≤ g) (hP : IsProSurfaceGroup p g P) (Λ : OpenNormalSubgroup P)
    {γ : P} (hγ : γ ∉ Λ) : ∃ (k : ℕ) (h : γ ^ k ∈ Λ) (ψ : Λ.toSubgroup →* Multiplicative (ZMod p)),
      IsLocallyConstant ψ ∧ ψ ⟨γ ^ k, h⟩ ≠ 1 := by
  obtain ⟨j, hj, h⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (γ ^ p ^ · ∈ Λ)) (by simpa)
    ((hP.1 Λ γ).imp fun _ => (QuotientGroup.eq_one_iff _).1)
  refine ⟨_, h, ?_⟩
  simp only [pow_succ, pow_mul] at h ⊢
  exact exists_character_of_pow_mem hg hP Λ hj h

theorem exists_characteristicCore {p : ℕ} (hP : IsProSurfaceGroup p g P) (K : OpenSubgroup P) :
    ∃ H : OpenNormalSubgroup P, ∀ γ, γ ∈ H ↔ ∀ α : P ≃ₜ* P, α γ ∈ K := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one K.isOpen K.one_mem
  obtain ⟨N', le, char⟩ := hP.exists_characteristic_le N
  let H := ⨅ α : P ≃ₜ* P, K.toSubgroup.comap α.toMonoidHom
  have mem (γ) : γ ∈ H ↔ ∀ α : P ≃ₜ* P, α γ ∈ K := Subgroup.mem_iInf
  let conj (δ : P) : P ≃ₜ* P := ⟨MulAut.conj δ, (continuous_const_mul δ).mul continuous_const,
    (continuous_const_mul δ⁻¹).mul continuous_const⟩
  exact ⟨⟨⟨H, Subgroup.isOpen_mono (fun γ h => (mem γ).2 fun α => hN (le (char α γ h))) N'.isOpen⟩,
    ⟨fun γ h δ => (mem _).2 fun α => (mem γ).1 h ((conj δ).trans α)⟩⟩, mem⟩

theorem exists_character_ne_one_outside (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    (Λ : OpenNormalSubgroup P) : ∃ H ≤ Λ, (∀ α : P ≃ₜ* P, ∀ γ ∈ H, α γ ∈ H) ∧
      ∃ χ : H.toSubgroup →* Multiplicative (ZMod p), IsLocallyConstant χ ∧
        ∀ γ ∉ Λ, ∃ (k : ℕ) (h : γ ^ k ∈ H), χ ⟨γ ^ k, h⟩ ≠ 1 := by
  obtain ⟨N, le, char⟩ := hP.exists_characteristic_le Λ
  obtain ⟨m, K, hK, χ, hχ, ne⟩ := exists_character_pow_ne_one
    (Nat.succ_le_succ (Nat.mul_pos (Nat.card_pos (α := P ⧸ N.toSubgroup)) (Nat.sub_pos_of_lt hg)))
    (isProSurfaceGroup_openSubgroup (by lia) hP N.toOpenSubgroup)
  obtain ⟨H, mem⟩ := exists_characteristicCore hP
    ⟨.map N.subtype K.toSubgroup, N.isOpen.isOpenMap_subtype_val _ K.isOpen⟩
  have sub (γ) (h : γ ∈ H) : ∃ h : γ ∈ N, ⟨γ, h⟩ ∈ K := by
    obtain ⟨δ, hδ, rfl : δ.1 = γ⟩ := (mem γ).1 h (.refl P)
    exact ⟨δ.2, hδ⟩
  let j : H.toSubgroup →* K.toSubgroup := .mk' (fun γ => ⟨_, (sub γ γ.2).2⟩) fun _ _ => rfl
  refine ⟨H, fun γ h => le (sub γ h).1, fun α γ h => (mem _).2 fun β => (mem γ).1 h (α.trans β), χ.comp j,
    hχ.comp_continuous ((continuous_subtype_val.subtype_mk _).subtype_mk _), fun γ hγ => ?_⟩
  obtain ⟨k, h, ψ, hψ, hk⟩ := exists_character_of_notMem (by lia) hP N (mt (@le γ) hγ)
  refine ⟨k * m, ?_⟩
  rw [pow_mul]
  exact ⟨(mem _).2 fun α => ⟨_, hK ⟨_, char α _ h⟩, (map_pow α _ m).symm⟩, ne ψ hψ _ hk⟩

theorem exists_isRamifiedOutside (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (Λ : OpenNormalSubgroup P) :
    ∃ H ≤ Λ, (∀ α : P ≃ₜ* P, ∀ γ ∈ H, α γ ∈ H) ∧ ∀ r : ℕ,
      ∃ χ : H.toSubgroup →* Multiplicative (ZMod (p ^ r)),
        IsLocallyConstant χ ∧ IsRamifiedOutside Λ.toSubgroup χ := by
  obtain ⟨H, le, char, χ, hχ, ne⟩ := exists_character_ne_one_outside hg hP Λ
  refine ⟨H, le, char, fun r => ?_⟩
  obtain rfl | hr := eq_or_ne r 0
  · exact ⟨1, .const _, fun γ _ z => ⟨0, by simp, Subsingleton.elim (α := ZMod 1) _ _⟩⟩
  obtain ⟨ψ, hψ, lift⟩ := exists_lift_character (by lia) hP H.toOpenSubgroup (dvd_pow_self p hr) hχ
  refine ⟨ψ, hψ, fun γ hγ z => ?_⟩
  obtain ⟨k, h, hk⟩ := ne γ hγ
  obtain ⟨c, hc⟩ := (isUnit_of_castHom_ne_zero ((lift _).trans_ne hk)).dvd (a := z.toAdd)
  refine ⟨k * c.val, ?_⟩
  rw [pow_mul]
  exact ⟨pow_mem h _, (map_pow ψ ⟨_, h⟩ _).trans (by ext; simp [hc, mul_comm])⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
