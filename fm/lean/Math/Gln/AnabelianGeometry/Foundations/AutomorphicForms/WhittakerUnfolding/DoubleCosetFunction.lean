import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open DoubleCosetMass
variable {G : Type} [Group G] {Om : Type} [Field Om]

theorem out_mk (J : Subgroup G) {X : Type} (F : G → X) (hF : ∀ g, ∀ h ∈ J, F (g * h) = F g) (g : G) :
    F (Quotient.out (g : G ⧸ J)) = F g := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J g
  rw [e, hF _ _ h.2]
theorem quot_reindex (J : Subgroup G) (e : G ≃ G) (he : ∀ a b, (e a)⁻¹ * e b ∈ J ↔ a⁻¹ * b ∈ J) (F : G → Om)
    (hF : ∀ g, ∀ h ∈ J, F (g * h) = F g) : ∑ᶠ c : G ⧸ J, F (e c.out) = ∑ᶠ c : G ⧸ J, F c.out := by
  let e' : G ⧸ J ≃ G ⧸ J := Quotient.congr e fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, he]
  rw [← finsum_comp_equiv e' (f := fun c => F c.out)]
  refine finsum_congr fun c => ?_
  have : e' c = (e c.out : G ⧸ J) := by
    conv_lhs => rw [← c.out_eq]
    rfl
  rw [this, out_mk J F hF]
theorem hk_eq {X : Type} (Jb J : Subgroup G) (hJ : Jb ≤ J) (p : G → X) (hp : ∀ u ∈ J, ∀ u' ∈ J, p u = p u' ↔ u⁻¹ * u' ∈ Jb)
    (F : G → Om) (g : G) (Φ : X → Om) (hΦ : ∀ u ∈ J, F (g * u) = Φ (p u)) : hk Jb J F g = ∑ᶠ y ∈ p '' J, Φ y := by
  refine finsum_mem_eq_of_bijOn (s := {c : G ⧸ Jb | c.out ∈ J}) (fun c => p c.out) ⟨fun c hc => ⟨_, hc, rfl⟩, fun c hc c' hc' e => ?_, ?_⟩ fun c hc => hΦ _ hc
  · rw [← c.out_eq, ← c'.out_eq]; exact QuotientGroup.eq.2 ((hp _ hc _ hc').1 e)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul Jb u
    have : (u : G ⧸ Jb).out ∈ J := e ▸ mul_mem hu (hJ h.2)
    exact ⟨u, this, ((hp _ hu _ this).2 (by rw [e]; simp)).symm⟩
def ix (J' J : Subgroup G) : ℕ := {c : G ⧸ J' | c.out ∈ J}.ncard
theorem finite_setOf_out_mem_of_relIndex_ne_zero {J' J : Subgroup G} (h : J'.relIndex J ≠ 0) : {c : G ⧸ J' | c.out ∈ J}.Finite := by
  have : Finite (J ⧸ J'.subgroupOf J) := Nat.finite_of_card_ne_zero h
  refine (Set.finite_range fun c : J ⧸ J'.subgroupOf J => ((c.out : G) : G ⧸ J')).subset fun c hc => ⟨((⟨_, hc⟩ : J) : J ⧸ _), ?_⟩
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (J'.subgroupOf J) ⟨_, hc⟩
  simp only [e, Subgroup.coe_mul]
  rw [QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_subgroupOf.1 h.2), QuotientGroup.out_eq']
theorem ix_ne_zero_of_relIndex_ne_zero {J' J : Subgroup G} (hJ : J' ≤ J) (h : J'.relIndex J ≠ 0) : ix J' J ≠ 0 := by
  refine Set.ncard_ne_zero_of_mem (a := ((1 : G) : G ⧸ J')) ?_ (finite_setOf_out_mem_of_relIndex_ne_zero h)
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J' 1
  simp only [Set.mem_ofPred_eq, e, one_mul]; exact hJ h.2
theorem hk_eq_ix_mul_of_support_subset {J' J : Subgroup G} (h : J'.relIndex J ≠ 0) (Y : Set G) (hY : (J : Set G) ⊆ Y) (f : G → Om) (g : G)
    (h1 : ∀ u ∈ J, f (g * u) = f g) (h2 : ∀ u ∈ Y, f (g * u) ≠ 0 → u ∈ J) : hk J' Y f g = ix J' J * f g := by
  have : hk J' Y f g = ∑ᶠ c ∈ {c : G ⧸ J' | c.out ∈ J}, f g := by
    refine finsum_congr fun c => ?_
    by_cases hc : c.out ∈ J
    · simp [hc, hY hc, h1 _ hc]
    · by_cases hy : c.out ∈ Y
      · simp [hc, hy, not_not.1 (mt (h2 _ hy) hc)]
      · simp [hc, hy]
  rw [this, finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_out_mem_of_relIndex_ne_zero h), Finset.sum_const, nsmul_eq_mul, ix, Set.ncard_eq_toFinset_card _ (finite_setOf_out_mem_of_relIndex_ne_zero h)]
variable [CharZero Om]
theorem ms_eq_ix_mul_ms (m0 : M0) (lv : MassLevelChange) {Γ J' J : Subgroup G} (hJ : J' ≤ J) (h : J'.relIndex J ≠ 0) {f : G → Om} (hf : HasFiniteDoubleCosetSupport Γ J' f)
    (h1 : ∀ g, ∀ u ∈ J, f (g * u) = f g) : HasFiniteDoubleCosetSupport Γ J f ∧ ms Γ J' f = ix J' J * ms Γ J f := by
  have e : hk J' J f = (ix J' J : Om) • f := funext fun g => hk_eq_ix_mul_of_support_subset h _ subset_rfl f g (h1 g) fun u hu _ => hu
  obtain ⟨a, b⟩ := (lv G Om Γ J J' hJ h f).2 hf
  rw [e] at a b
  have n0 : (ix J' J : Om) ≠ 0 := Nat.cast_ne_zero.2 (ix_ne_zero_of_relIndex_ne_zero hJ h)
  have c := (m0 G Om Γ J _ (fun _ => (ix J' J : Om)⁻¹) a).2.1 fun _ _ _ _ _ => rfl
  have e2 : ((ix J' J : Om) • f * fun _ => (ix J' J : Om)⁻¹) = f := by funext g; simp; field_simp
  rw [e2] at c
  exact ⟨c, by rw [← b, (m0 G Om Γ J f f c).2.2.1]⟩
theorem ms_comp_mul_right (m0 : M0) {Γ J J' : Subgroup G} (τ : G) (h : ∀ u, u ∈ J' ↔ τ⁻¹ * u * τ ∈ J) {f : G → Om} (hf : HasFiniteDoubleCosetSupport Γ J f) :
    HasFiniteDoubleCosetSupport Γ J' (fun g => f (g * τ)) ∧ ms Γ J' (fun g => f (g * τ)) = ms Γ J f := by
  have := (m0 G Om Γ J f f hf).2.2.2 1 τ
  have e : MulAut.conj τ • J = J' := by
    ext u; rw [h, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; simp
  simpa only [map_one, one_smul, e, inv_one, one_mul] using this
theorem ms_finset_sum (m0 : M0) {Γ J : Subgroup G} {I : Type} (s : Finset I) {f : I → G → Om} (hf : ∀ i, HasFiniteDoubleCosetSupport Γ J (f i)) :
    HasFiniteDoubleCosetSupport Γ J (fun g => ∑ i ∈ s, f i g) ∧ ms Γ J (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, ms Γ J (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨fun _ _ _ _ _ => rfl, by simp, by simp⟩, by simp [ms]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih.2]
    exact (m0 G Om Γ J _ _ (hf i)).1 ih.1
theorem exists_kap {M : Type} [CommGroupWithZero M] (N H : Subgroup G) (t : G) (α β : G → M) (hα : ∀ a ∈ N, ∀ b ∈ N, α (a * b) = α a * α b)
    (hβ : ∀ a ∈ H, ∀ b ∈ H, β (a * b) = β a * β b) (a0 : α 1 = 1) (b0 : β 1 = 1) (hc : ∀ n ∈ N, ∀ h ∈ H, n * t = t * h → α n = β h) :
    ∃ κ : G → M, κ t = 1 ∧ (∀ n ∈ N, ∀ g, κ (n * g) = α n * κ g) ∧ (∀ h ∈ H, ∀ g, κ (g * h) = β h * κ g) ∧
      ∀ g, κ g ≠ 0 → ∃ n ∈ N, ∃ h ∈ H, g = n * t * h := by
  let κ : G → M := fun g => if e : ∃ p : N × H, g = p.1 * t * p.2 then α e.choose.1 * β e.choose.2 else 0
  have k1 : ∀ n ∈ N, ∀ h ∈ H, κ (n * t * h) = α n * β h := fun n hn h hh => by
    have e : ∃ p : N × H, n * t * h = p.1 * t * p.2 := ⟨(⟨n, hn⟩, ⟨h, hh⟩), rfl⟩
    simp only [κ, dif_pos e]
    have s := e.choose_spec
    generalize e.choose = p at s
    obtain ⟨⟨n', hn'⟩, ⟨h', hh'⟩⟩ := p
    dsimp only at s ⊢
    have := hc _ (mul_mem (inv_mem hn') hn) _ (mul_mem hh' (inv_mem hh)) (by
      calc _ = n'⁻¹ * (n * t * h) * h⁻¹ := by group
        _ = _ := by rw [s]; group)
    have e1 := hα _ hn' _ (mul_mem (inv_mem hn') hn)
    have e2 := hβ _ (mul_mem hh' (inv_mem hh)) _ hh
    rw [mul_inv_cancel_left] at e1
    rw [inv_mul_cancel_right] at e2
    rw [e1, e2, this, mul_assoc]
  have k2 : ∀ g, κ g ≠ 0 → ∃ n ∈ N, ∃ h ∈ H, g = n * t * h := fun g hg => by
    by_contra e
    exact hg (dif_neg fun ⟨p, hp⟩ => e ⟨_, p.1.2, _, p.2.2, hp⟩)
  have k3 : ∀ n ∈ N, ∀ h ∈ H, ∀ g, κ (n * g * h) = α n * β h * κ g := fun n hn h hh g => by
    by_cases e : ∃ n ∈ N, ∃ h ∈ H, g = n * t * h
    · obtain ⟨n', hn', h', hh', rfl⟩ := e
      rw [show n * (n' * t * h') * h = n * n' * t * (h' * h) by group, k1 _ (mul_mem hn hn') _ (mul_mem hh' hh), k1 _ hn' _ hh', hα _ hn _ hn', hβ _ hh' _ hh]
      ac_rfl
    · rw [not_not.1 (mt (k2 g) e), mul_zero]
      by_contra e'
      obtain ⟨n', hn', h', hh', s⟩ := k2 _ e'
      exact e ⟨_, mul_mem (inv_mem hn) hn', _, mul_mem hh' (inv_mem hh), by
        calc g = n⁻¹ * (n * g * h) * h⁻¹ := by group
          _ = _ := by rw [s]; group⟩
  exact ⟨κ, by simpa [a0, b0] using k1 1 (one_mem _) 1 (one_mem _), fun n hn g => by simpa [b0] using k3 n hn 1 (one_mem _) g,
    fun h hh g => by simpa [a0] using k3 1 (one_mem _) h hh g, k2⟩
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
