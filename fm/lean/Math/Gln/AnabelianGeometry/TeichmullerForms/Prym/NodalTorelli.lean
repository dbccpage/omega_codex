import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Characters
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Induction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Nodal MulAction Induction

variable {k E G : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E]

structure IsTorelliCharacter (X : Gluing k E) (Λ : Subgroup G) {H : Subgroup G} {M : ℕ}
    (χ : H →* Multiplicative (ZMod M)) : Prop where
  admissible : X.IsAdmissible G
  four_le : 4 ≤ M
  pow_eq_one : ∀ γ ∈ H, γ ^ M = 1
  ramified : IsRamifiedOutside Λ χ
  exists_notMem : ∀ b ∈ X.branches, ∃ γ ∉ Λ, γ • b = b
  smul_component_ne : ∀ b ∈ X.branches, ∀ γ ∈ H, γ • b.component ≠ (X.partner b).component
  exists_branches : ∀ c : Component k E, ∃ s ⊆ X.branches, 3 * M ≤ s.card ∧ (∀ P ∈ s, P.component = c) ∧
    ∀ P ∈ s, ∀ γ ∈ H, γ • P ∈ s → γ • P = P

def nodeProduct (X : Gluing k E) (x : E) (b : Point k E) (α β : E) : k :=
  b.coeff (b.ordDiff x) α * (X.partner b).coeff ((X.partner b).ordDiff x) β

theorem Induction.IsInduced.mem_prymPart {Λ H : Subgroup G} {ρ : H →* kˣ} {c : Component k E} {x α : E}
    (h : IsInduced x ρ c α) (hρ : ∀ γ ∉ Λ, ∃ (n : ℕ) (h : γ ^ n ∈ H), ρ ⟨_, h⟩ ≠ 1) :
    α ∈ firstKind k x 1 ⊓ prymPart Λ k E := by
  refine ⟨by simpa [firstKind] using h.mem_stalk, (Prym.mem_prymPart Λ).2 fun γ hγ => ?_⟩
  obtain ⟨n, hn, h₁⟩ := hρ γ hγ
  have hfix : γ ∈ stabilizer G (∑ j ∈ Finset.range (Nat.card G), γ ^ j • α) := by
    simpa [Finset.smul_sum, pow_succ', mul_smul, sub_eq_zero] using
      Finset.sum_range_sub (fun j => γ ^ j • α) (Nat.card G)
  by_contra h₀
  refine h₁ (Units.ext (smul_left_injective k h₀ (.trans ?_ ((pow_mem hfix n).trans (one_smul k _).symm))))
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_comm (γ ^ j), ← h.smul_eq, Subgroup.mk_smul, smul_smul, smul_smul, pow_mul_comm]

namespace IsTorelliCharacter
variable {X : Gluing k E} {Λ H : Subgroup G} {M : ℕ} {χ : H →* Multiplicative (ZMod M)} {x : E}

theorem exists_character (h : IsTorelliCharacter X Λ χ) {b : Point k E} (hb : b ∈ X.branches) :
    ∃ ρ : H →* kˣ, IsAmple X ρ M ∧ (∀ γ : H, γ.1 • b = b → cotangentScalar b γ.1 = ρ γ) ∧
      ∀ γ ∉ Λ, ∃ (n : ℕ) (h : γ ^ n ∈ H), ρ ⟨_, h⟩ ≠ 1 := by
  classical
  have hM := h.four_le
  have : Fact (1 < M) := ⟨by omega⟩
  have hX : X.IsAdmissible H := ⟨fun γ => h.admissible.partner_smul γ.1,
    fun P hP γ hγ => Subtype.ext (h.admissible.free P hP γ hγ),
    fun P hP γ => h.admissible.smul_ne_partner P hP γ⟩
  have hpow (γ : H) : γ ^ M = 1 := Subtype.ext (h.pow_eq_one γ γ.2)
  have hbij (b) (hb : b ∈ X.branches) : Function.Bijective (χ.comp (stabilizer H b).subtype) := by
    refine Function.Surjective.bijective_of_nat_card_le (fun z => ?_) ?_
    · obtain ⟨γ, hΛ, hγ⟩ := h.exists_notMem b hb
      obtain ⟨n, hn, e⟩ := h.ramified γ hΛ z
      exact ⟨⟨⟨_, hn⟩, (stabilizer G b).pow_mem hγ n⟩, e⟩
    · obtain ⟨θ, hθ, -⟩ := exists_cotangentCharacter hX b
      have : IsCyclic (stabilizer H b) :=
        isCyclic_of_injective_ringHom ((Units.coeHom k).comp θ) (Units.val_injective.comp hθ)
      rw [← IsCyclic.exponent_eq_card]
      simpa using Monoid.exponent_min' (G := stabilizer H b) M (by omega) fun γ => Subtype.ext (hpow γ)
  obtain ⟨θ, hθ, hcot⟩ := exists_cotangentCharacter hX b
  let e := MulEquiv.ofBijective _ (hbij b hb)
  let ρ := θ.comp (e.symm.toMonoidHom.comp χ)
  have hker (γ : H) : ρ γ = 1 ↔ χ γ = 1 := (map_eq_one_iff θ hθ).trans e.symm.map_eq_one_iff
  refine ⟨ρ, ⟨hX, hM, MonoidHom.ext fun γ => by simp [← map_pow, hpow], fun b hb γ hγ h₁ => ?_,
    fun b hb => (Nat.card_eq_of_bijective _ (hbij b hb)).trans (Nat.card_zmod M), fun c => ?_⟩,
    fun γ hγ => ?_, fun γ hγ => ?_⟩
  · exact congrArg Subtype.val ((injective_iff_map_eq_one _).1 (hbij b hb).1 ⟨γ, hγ⟩ ((hker γ).1 h₁))
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ := h.exists_branches c
    exact ⟨s, h₁, h₂, h₃, fun P hP γ => h₄ P hP γ γ.2⟩
  · exact (hcot ⟨γ, hγ⟩).trans (congrArg (fun δ => (θ δ : k)) (e.symm_apply_apply ⟨γ, hγ⟩).symm)
  · obtain ⟨n, hn, e⟩ := h.ramified γ hγ (.ofAdd 1)
    exact ⟨n, hn, by simp [hker, e]⟩

theorem mem_sq (h : IsTorelliCharacter X Λ χ) (hx : IsNonconstant k x) (hG : ∀ γ : G, γ • x = x) {q : E}
    (hq : q ∈ firstKind k x 2) (hqG : ∀ γ : G, γ • q = q) : q ∈ (firstKind k x 1 ⊓ prymPart Λ k E) ^ 2 := by
  classical
  let O := orbitRel.Quotient H (Component k E)
  have (o : O) : ∃ r ∈ (firstKind k x 1 ⊓ prymPart Λ k E) ^ 2,
      ∀ c : Component k E, c.restrict r = if ⟦c⟧ = o then c.restrict q else 0 := by
    obtain ⟨c, rfl⟩ := o.exists_rep
    obtain ⟨s, hs, hM, -⟩ := h.exists_branches c
    obtain ⟨b, hb⟩ := s.card_pos.1 (by linarith [h.four_le])
    obtain ⟨ρ, hρ, -, hΛ⟩ := h.exists_character (hs hb)
    obtain ⟨r, hr, h₁, h₂⟩ := hρ.exists_mem_mul (c := c) hx (fun γ => hG γ) hq (fun γ => hqG γ)
      (fun _ h => h.mem_prymPart hΛ) (fun _ h => h.mem_prymPart (Λ := Λ) (by simpa using hΛ))
    refine ⟨r, by rwa [sq], fun c' => ?_⟩
    split_ifs with hc
    exacts [h₁ c' (Quotient.exact hc), h₂ c' fun h => hc (Quotient.sound h)]
  choose r hr he using this
  obtain rfl : q = ∑ o, r o := ext_restrict k fun c => by
    rw [map_sum, Fintype.sum_eq_single (⟦c⟧ : O) fun o ho => by simp [he, ho.symm]]
    simp [he]
  exact sum_mem fun o _ => hr o

theorem eq_zero (h : IsTorelliCharacter X Λ χ) (hx : IsNonconstant k x) (hG : ∀ γ : G, γ • x = x)
    (κ : Point k E → k)
    (hκ : ∀ (γ : G), ∀ b ∈ X.branches, ∀ α ∈ b.stalk (b.ordDiff x),
      ∀ β ∈ (X.partner b).stalk ((X.partner b).ordDiff x),
        κ (γ • b) * nodeProduct X x (γ • b) (γ • α) (γ • β) = κ b * nodeProduct X x b α β)
    (h₀ : ∀ α ∈ firstKind k x 1 ⊓ prymPart Λ k E, ∀ β ∈ firstKind k x 1 ⊓ prymPart Λ k E, α * β = 0 →
      ∑ b ∈ X.branches, κ b * nodeProduct X x b α β = 0) : ∀ b ∈ X.branches, κ b = 0 := by
  classical
  intro b hb
  by_contra hb₀
  have hH (γ : H) : γ • x = x := hG γ
  obtain ⟨ρ, hρ, hcot, hΛ⟩ := h.exists_character hb
  have hcot' (γ : H) (hγ' : γ.1 • X.partner b = X.partner b) : cotangentScalar (X.partner b) γ.1 = ρ⁻¹ γ := by
    have hγ : γ.1 • b = b := by simpa [h.admissible.partner_smul] using congrArg X.partner hγ'
    have := hκ γ b hb _ (b.power_mem _) _ (Point.power_mem _ _)
    rw [hγ, mul_right_inj' hb₀, nodeProduct, nodeProduct, coeff_ordDiff_smul hx (hG γ) hγ (b.power_mem _),
      coeff_ordDiff_smul hx (hG γ) hγ' (Point.power_mem _ _), hcot γ hγ] at this
    exact Units.eq_inv_of_mul_eq_one_left (by simpa using this)
  obtain ⟨P, hP, α, β, hα, hβ, hT⟩ := hρ.exists_isolating hx hH
    (T := {P ∈ X.branches | κ P ≠ 0 ∧ IsCotangentAt ρ b.component P ∧
      IsCotangentAt ρ⁻¹ (X.partner b).component (X.partner P)})
    ⟨b, Finset.mem_filter.2 ⟨hb, hb₀, ⟨b.place, 1, one_smul _ _, hcot⟩,
      (X.partner b).place, 1, one_smul _ _, hcot'⟩⟩ fun P hP => (Finset.mem_filter.1 hP).imp_right And.right
  obtain ⟨hPb, hP₀, -⟩ := Finset.mem_filter.1 hP
  have hαβ : α * β = 0 := ext_restrict k fun c => by
    rw [map_mul, map_zero, mul_eq_zero]
    refine (not_and_or.1 fun ⟨h₁, h₂⟩ => ?_).imp (hα.restrict_eq_zero c) (hβ.restrict_eq_zero c)
    obtain ⟨γ, hγ⟩ := orbit_eq_iff.1 ((orbit_eq_iff.2 h₂).symm.trans (orbit_eq_iff.2 h₁))
    exact h.smul_component_ne b hb γ γ.2 hγ
  have hterm (Q) (hQ : Q ∈ X.branches) : κ Q * nodeProduct X x Q α β =
      if Q ∈ orbit H P then κ P * nodeProduct X x P α β else 0 := by
    split_ifs with hQP
    · obtain ⟨γ, rfl⟩ : ∃ γ : H, γ.1 • P = Q := hQP
      rw [← hκ γ P hPb α (hα.mem_stalk _) β (hβ.mem_stalk _), show γ.1 • α = _ from hα.smul_eq γ,
        show γ.1 • β = _ from hβ.smul_eq γ]
      simp only [nodeProduct, map_smul, smul_mul_smul_comm, MonoidHom.inv_apply, Units.mul_inv, one_smul]
    · by_contra hne
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
      exact h₂ ((hT Q (Finset.mem_filter.2 ⟨hQ, h₁, hα.isCotangentAt hx hH (left_ne_zero_of_mul h₂),
        hβ.isCotangentAt hx hH (right_ne_zero_of_mul h₂)⟩)).2 hQP)
  have := h₀ α (hα.mem_prymPart hΛ) β (hβ.mem_prymPart (by simpa using hΛ)) hαβ
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const] at this
  exact smul_ne_zero (Finset.card_ne_zero.2 ⟨P, Finset.mem_filter.2 ⟨hPb, mem_orbit_self P⟩⟩)
    (mul_ne_zero hP₀ fun e => (hT P hP).1 e (mem_orbit_self P)) this

end IsTorelliCharacter
end MainClauses.AnabelianReciprocity.Forms.Prym
