import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Part06
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
section
variable {G : Type} [Group G] {Om : Type} [Field Om]

theorem card_doubleCoset_stabilizer_inv (Γ J : Subgroup G) (g : G) : Nat.card (DoubleCosetStabilizer J Γ g⁻¹) = Nat.card (DoubleCosetStabilizer Γ J g) :=
  Nat.card_congr
    { toFun := fun s => ⟨⟨_, s.2⟩, by simp [mul_assoc]⟩
      invFun := fun s => ⟨⟨_, s.2⟩, by simp [mul_assoc]⟩
      left_inv := fun s => Subtype.ext (Subtype.ext (by simp [mul_assoc]))
      right_inv := fun s => Subtype.ext (Subtype.ext (by simp [mul_assoc])) }

theorem doubleCoset_mk_inv_eq {Γ J : Subgroup G} {g g' : G} (e : (Quot.mk _ g : DoubleCosetQuotient₃ Γ J) = Quot.mk _ g') :
    (Quot.mk _ g⁻¹ : DoubleCosetQuotient₃ J Γ) = Quot.mk _ g'⁻¹ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (doubleCoset_mk_eq_iff Γ J g g').1 e
  exact Quot.sound ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha, by group⟩

def DoubleCosetInvEquiv (Γ J : Subgroup G) : DoubleCosetQuotient₃ Γ J ≃ DoubleCosetQuotient₃ J Γ where
  toFun c := Quot.mk _ c.out⁻¹
  invFun c := Quot.mk _ c.out⁻¹
  left_inv c := (doubleCoset_mk_inv_eq (Quot.out_eq _)).trans (by rw [inv_inv]; exact Quot.out_eq c)
  right_inv c := (doubleCoset_mk_inv_eq (Quot.out_eq _)).trans (by rw [inv_inv]; exact Quot.out_eq c)

theorem finiteSupport_and_mass_comp_inv {Γ J : Subgroup G} {f : G → Om} (hf : HasFiniteDoubleCosetSupport Γ J f) :
    HasFiniteDoubleCosetSupport J Γ (fun g => f g⁻¹) ∧ ms J Γ (fun g => f g⁻¹) = ms Γ J f := by
  obtain ⟨hi, hc, hs⟩ := hf
  have e : ∀ c : DoubleCosetQuotient₃ J Γ, (Quot.mk _ (DoubleCosetInvEquiv J Γ c).out : DoubleCosetQuotient₃ Γ J) = Quot.mk _ c.out⁻¹ :=
    fun c => Quot.out_eq _
  refine ⟨⟨fun g a ha b hb => ?_, ?_, fun g h => ?_⟩, ?_⟩
  · have := hi g⁻¹ b⁻¹ (inv_mem hb) a⁻¹ (inv_mem ha)
    simpa [mul_assoc] using this
  · refine (hc.preimage (DoubleCosetInvEquiv J Γ).injective.injOn).subset fun c h => ?_
    show f _ ≠ 0
    rw [eq_of_doubleCoset_mk_eq_of_iv hi (e c)]
    exact h
  · rw [finite_stabilizer_iff_card_ne_zero, ← card_doubleCoset_stabilizer_inv, ← finite_stabilizer_iff_card_ne_zero]
    exact hs _ h
  · unfold ms
    rw [← finsum_comp_equiv (DoubleCosetInvEquiv J Γ)]
    refine finsum_congr fun c => ?_
    rw [eq_of_doubleCoset_mk_eq_of_iv hi (e c), card_stabilizer_eq_of_doubleCoset_eq _ _ (e c), card_doubleCoset_stabilizer_inv]

theorem finite_stabilizer_of_finite_index_le {Γ Δ : Subgroup G} (hle : Δ ≤ Γ) [Finite (Γ ⧸ Δ.subgroupOf Γ)] (J : Subgroup G)
    (g : G) (h : Finite (DoubleCosetStabilizer Δ J g)) : Finite (DoubleCosetStabilizer Γ J g) := by
  have e : (Quot.mk _ (Quot.mk _ g : DoubleCosetQuotient₃ Δ J).out : DoubleCosetQuotient₃ Δ J) = Quot.mk _ g := Quot.out_eq _
  have e' := doubleCoset_mk_eq_of_le hle J e
  have k := card_fiber_mul_card_stabilizer hle J g _ e'
  rw [card_stabilizer_eq_of_doubleCoset_eq _ _ e, card_stabilizer_eq_of_doubleCoset_eq _ _ e'] at k
  rw [finite_stabilizer_iff_card_ne_zero, ← k]
  obtain ⟨c, hc⟩ := (doubleCoset_out_eq_iff_mem_range hle J g _).1 e'
  exact mul_ne_zero (Nat.card_ne_zero.2 ⟨⟨⟨c, hc⟩⟩, inferInstance⟩) ((finite_stabilizer_iff_card_ne_zero _ _ _).1 h)

theorem mass_eq_relIndex_mul_mass_of_le [CharZero Om] {Γ Δ J : Subgroup G} (hle : Δ ≤ Γ) [Finite (Γ ⧸ Δ.subgroupOf Γ)]
    {f : G → Om} (hf : HasFiniteDoubleCosetSupport Γ J f) : HasFiniteDoubleCosetSupport Δ J f ∧ ms Δ J f = Δ.relIndex Γ * ms Γ J f := by
  obtain ⟨hi, hc, hs⟩ := hf
  have h1 : ∀ g, ∀ a ∈ Γ, f (a * g) = f g := fun g a ha => by
    simpa using hi g a ha 1 (one_mem _)
  have h : HasFiniteDoubleCosetSupport Δ J f := (finite_support_iff_of_le hle (fun g a ha => hi g a (hle ha)) hs).2
    ⟨hc.subset fun c ⟨a, ha, h⟩ => by rwa [h1 _ a ha] at h, fun _ => Set.toFinite _⟩
  refine ⟨h, ?_⟩
  rw [← (mass_poincare_series_eq hle hs h).2]
  have hp : ∀ g, po Γ Δ f g = Δ.relIndex Γ * f g := fun g => by
    unfold po
    have := Fintype.ofFinite (Γ ⧸ Δ.subgroupOf Γ)
    rw [finsum_congr fun c => h1 g _ (Subtype.property _), finsum_eq_sum_of_fintype,
      Finset.sum_const, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card,
      Finset.card_univ]
  unfold ms
  rw [mul_finsum]
  exact finsum_congr fun c => by rw [hp, mul_div_assoc]

theorem hk_eq_po_inv {Γ J J' : Subgroup G} (hle : J' ≤ J) {f : G → Om} (hi : IsBiInvariant₂ Γ J' f) (g : G) :
    hk J' J f g = po J J' (fun g => f g⁻¹) g⁻¹ := by
  let i : J ⧸ J'.subgroupOf J → G ⧸ J' := fun c => QuotientGroup.mk (c.out : J).1
  have hinj : Function.Injective i := fun a b h => by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    exact (QuotientGroup.eq (s := J')).1 h
  have hr : ∀ c : G ⧸ J', c.out ∈ (J : Set G) ↔ c ∈ Set.range i := fun c => by
    constructor
    · intro h
      refine ⟨QuotientGroup.mk ⟨_, h⟩, ?_⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (J'.subgroupOf J) ⟨_, h⟩
      simp only [i]
      rw [hk]
      exact (QuotientGroup.mk_mul_of_mem _ (show k.1.1 ∈ J' from k.2)).trans
        (QuotientGroup.out_eq' c)
    · rintro ⟨a, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J' (a.out : J).1
      simp only [i]
      rw [hk]
      exact mul_mem (a.out : J).2 (hle k.2)
  unfold hk po
  simp only [hr]
  rw [finsum_mem_range hinj]
  refine finsum_congr fun a => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J' (a.out : J).1
  simp only [i]
  rw [hk]
  simpa [mul_assoc] using hi (g * (a.out : J).1) 1 (one_mem _) k k.2
end

theorem level_change_holds : DoubleCosetMass.MassLevelChange := by
  intro G Om _ _ _ Γ J J' hle hx f
  have : Finite (J ⧸ J'.subgroupOf J) := Nat.finite_of_card_ne_zero hx
  constructor
  · intro hf
    obtain ⟨a, b⟩ := finiteSupport_and_mass_comp_inv hf
    obtain ⟨c, d⟩ := mass_eq_relIndex_mul_mass_of_le hle a
    have e := finiteSupport_and_mass_comp_inv c
    simp only [inv_inv] at e
    exact ⟨e.1, by rw [← b, ← d]; exact e.2⟩
  · intro hf
    obtain ⟨a, b⟩ := finiteSupport_and_mass_comp_inv hf
    obtain ⟨c, d⟩ := mass_poincare_series_eq hle (fun g h => finite_stabilizer_of_finite_index_le hle Γ g (a.2.2 g h)) a
    have e := finiteSupport_and_mass_comp_inv c
    rw [funext (hk_eq_po_inv hle hf.1)]
    exact ⟨e.1, e.2.trans (d.trans b)⟩
end PadicSections.G.FunctionFieldLanglands.B2
