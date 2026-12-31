import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Homomorphisms
namespace ArtinSoluble.R.Cube

variable {G Pl : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G Pl]
  {p : ℕ} [Fact p.Prime] {D I : Pl → Subgroup G} {Bdd : Set Pl → Prop} {B H : Subgroup G} {Al Z : Set Pl}

namespace Arith
variable (X : Arith p D I Bdd B Al) (hZ : Bdd Z) (sZ : Stab B Z)
include X hZ sZ

theorem absorb {S : Set Pl} (hS : Bdd S) (hH : Adm p D I B Al Z H) {E : Type} [Group E] [Finite E] (hE : IsPGroup p E)
    {f : G → E} (hf : HomOn H f) (hu : ∀ w ∉ Al, ∀ g ∈ I w ⊓ H, f g = 1) :
    ∃ H' ≤ H, Adm p D I B Al Z H' ∧ ∀ w ∈ S, w ∉ Z → ∀ g ∈ D w ⊓ H', f g = 1 := by
  classical
  induction hn : Nat.card E using Nat.strong_induction_on generalizing E with | _ n ih =>
  subst hn
  rcases subsingleton_or_nontrivial E with h | h
  · exact ⟨H, le_rfl, hH, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨A, -, -, _, hA, hlt⟩ := exists_central hE ⊤ top_ne_bot
  obtain ⟨H₁, hle, h₁, t₁⟩ := ih _ hlt (hE.to_quotient A) (hf.comp (QuotientGroup.mk' A))
    (fun w hw g hg => by rw [hu w hw g hg, map_one]) rfl
  obtain ⟨ν, hν, -, ν1, ν2⟩ := X.gw H₁ h₁.le h₁.isOpen _ (X.bdd_union hS hZ) E A hA
    (fun w => if w ∈ Z then fun _ => 1 else f)
    (fun w => by split_ifs; exacts [.const, hf.mono (inf_le_right.trans hle)])
    (fun w hw g hg => by
      split_ifs with h
      exacts [A.one_mem, (QuotientGroup.eq_one_iff _).1 (t₁ w (hw.resolve_right h) h g hg)])
  have key : ∀ w ∈ S ∪ Z, ∀ g ∈ D w ⊓ H₁, ν g = 1 ↔ w ∈ Z ∨ f g = 1 := fun w hw g hg => by
    obtain ⟨h, hh, e⟩ := ν1 w hw
    rw [← hν.conj_eq_one hh hg.2, e _ ⟨X.conj_D h hg.1, H₁.mul_mem (H₁.mul_mem hh hg.2) (H₁.inv_mem hh)⟩,
      ← hf.conj_eq_one (hle hh) (hle hg.2), ← sZ h (h₁.le hh) w]
    split_ifs with h <;> simp [h]
  refine ⟨hν.comap ⊥, fun g hg => hle hg.1, h₁.comap hE hν ⊥ (fun w hw g hg => ?_)
    (fun w hw g hg => (key w (.inr hw) g hg).2 (.inl hw)),
    fun w hw hz g hg => ((key w (.inl hw) g ⟨hg.1, hg.2.1⟩).1 hg.2.2).resolve_left hz⟩
  by_cases h : w ∈ S ∪ Z
  · exact (key w h g ⟨X.I_le w hg.1, hg.2⟩).2 (.inr (hu w hw g ⟨hg.1, hle hg.2⟩))
  · exact ν2 w h hw g hg

theorem lift_step (hH : Adm p D I B Al Z H) {E E' : Type} [Group E] [Group E'] [Finite E] (hE : IsPGroup p E)
    (π : E →* E') (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center E) (hA : Nat.card π.ker = p)
    (M : Pl → Subgroup E) (hM : ∀ w, (M w).Normal) (sM : ∀ g ∈ B, ∀ w, M (g • w) ≤ M w) {f : G → E'} (hf : HomOn H f)
    (hu : ∀ w, w ∉ Al ∨ w ∈ Z → ∀ g ∈ I w ⊓ H, f g = 1) (hl : ∀ w, ∀ g ∈ D w ⊓ H, f g ∈ (M w).map π) :
    ∃ H' ≤ H, Adm p D I B Al Z H' ∧ ∃ F : G → E, HomOn H' F ∧ (∀ g ∈ H', π (F g) = f g) ∧
      (∀ w, w ∉ Al ∨ w ∈ Z → ∀ g ∈ I w ⊓ H', F g = 1) ∧ ∀ w ∈ Z, ∀ g ∈ D w ⊓ H', F g ∈ M w := by
  have := Finite.of_surjective π hπ
  obtain ⟨S, hS, uS⟩ := X.ram _ (hf.isOpen_comap hH.isOpen ⊥)
  obtain ⟨H₁, hle, h₁, t₁⟩ := X.absorb hZ sZ hS hH (hE.of_surjective π hπ) hf fun w hw => hu w (.inl hw)
  have u₁ : ∀ w, ∀ g ∈ I w ⊓ H₁, f g = 1 := fun w g hg => by
    by_cases hz : w ∈ Z
    · exact hu w (.inr hz) g ⟨hg.1, hle hg.2⟩
    by_cases hs : w ∈ S
    exacts [t₁ w hs hz g ⟨X.I_le w hg.1, hg.2⟩, (uS w hs hg.1).2]
  have loc := fun w => X.unr H₁ h₁.isOpen w (M w) E' (hE.to_subgroup _) (π.comp (M w).subtype) f
    (hf.mono (inf_le_right.trans hle)) (u₁ w) (fun g hg => by
      obtain ⟨x, hx, e⟩ := hl w g ⟨hg.1, hle hg.2⟩
      exact ⟨⟨x, hx⟩, e⟩)
  choose l l1 l2 l3 using loc
  obtain ⟨F, hF, eF⟩ := X.hasse H₁ h₁.le h₁.isOpen E E' π hπ hc hA f (hf.mono hle)
    fun w => ⟨_, (l1 w).comp (M w).subtype, l3 w⟩
  obtain ⟨T, hT, uT⟩ := X.ram _ (hF.isOpen_comap h₁.isOpen ⊥)
  have hk : ∀ w, ∀ g ∈ D w ⊓ H₁, (F g)⁻¹ * (l w g : E) ∈ π.ker := fun w g hg => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, eF g hg.2, ← l3 w g hg]; simp
  obtain ⟨ν, hν, νA, ν1, ν2⟩ := X.gw H₁ h₁.le h₁.isOpen _ (X.bdd_union hT hZ) E π.ker hA
    (fun w g => (F g)⁻¹ * (l w g : E))
    (fun w => (hF.mono inf_le_right).div_central ((l1 w).comp (M w).subtype) fun g hg => hc (hk w g hg))
    fun w _ => hk w
  have hF' := hF.mul_central hν fun g hg => hc (νA g hg)
  have cj : ∀ h ∈ H₁, ∀ g ∈ H₁, h * g * h⁻¹ ∈ H₁ := fun h hh g hg => mul_mem (mul_mem hh hg) (inv_mem hh)
  refine ⟨H₁, hle, h₁, _, hF', fun g hg => by rw [map_mul, eF g hg, νA g hg, mul_one],
    fun w hw g hg => ?_, fun w hw g hg => ?_⟩
  · by_cases ht : w ∈ T ∪ Z
    · obtain ⟨h, hh, e⟩ := ν1 w ht
      apply (hF'.conj_eq_one hh hg.2).1
      rw [e _ ⟨X.conj_D h (X.I_le w hg.1), cj h hh g hg.2⟩, l2 _ _ ⟨X.conj_I h hg.1, cj h hh g hg.2⟩]
      simp
    · rw [ν2 w ht (hw.resolve_right fun h => ht (.inr h)) g hg, mul_one]
      exact (uT w (fun h => ht (.inl h)) hg.1).2
  · obtain ⟨h, hh, e⟩ := ν1 w (.inr hw)
    have e' := hF'.conj hh hg.2
    rw [e _ ⟨X.conj_D h hg.1, cj h hh g hg.2⟩, mul_inv_cancel_left] at e'
    have := (hM w).conj_mem' _ (sM h (h₁.le hh) w (l (h • w) (h * g * h⁻¹)).2) (F h * ν h)
    rw [e'] at this
    simpa [mul_assoc] using this

theorem lift (hH : Adm p D I B Al Z H) {E E' : Type} [Group E] [Group E'] [Finite E] (hE : IsPGroup p E)
    (π : E →* E') (hπ : Function.Surjective π)
    (M : Pl → Subgroup E) (hM : ∀ w, (M w).Normal) (sM : ∀ g ∈ B, ∀ w, M (g • w) ≤ M w) {f : G → E'} (hf : HomOn H f)
    (hu : ∀ w, w ∉ Al ∨ w ∈ Z → ∀ g ∈ I w ⊓ H, f g = 1) (hl : ∀ w ∈ Z, ∀ g ∈ D w ⊓ H, f g ∈ (M w).map π) :
    ∃ H' ≤ H, Adm p D I B Al Z H' ∧ ∃ F : G → E, HomOn H' F ∧ (∀ g ∈ H', π (F g) = f g) ∧
      (∀ w, w ∉ Al ∨ w ∈ Z → ∀ g ∈ I w ⊓ H', F g = 1) ∧ ∀ w ∈ Z, ∀ g ∈ D w ⊓ H', F g ∈ M w := by
  classical
  induction hn : Nat.card E using Nat.strong_induction_on generalizing E with | _ n ih =>
  subst hn
  by_cases hk : π.ker = ⊥
  · let e := MulEquiv.ofBijective π ⟨(π.ker_eq_bot_iff).1 hk, hπ⟩
    refine ⟨H, le_rfl, hH, _, hf.comp e.symm.toMonoidHom, fun g _ => e.apply_symm_apply _,
      fun w hw g hg => by rw [hu w hw g hg, map_one], fun w hw g hg => ?_⟩
    obtain ⟨x, hx, h⟩ := hl w hw g hg
    rwa [← h, show e.symm.toMonoidHom (π x) = x from e.symm_apply_apply x]
  obtain ⟨A, hAk, hc, _, hA, hlt⟩ := exists_central hE π.ker hk
  obtain ⟨H₁, hle, h₁, F₁, hF₁, e₁, u₁, l₁⟩ := ih _ hlt (hE.to_quotient A) (QuotientGroup.lift A π hAk)
    (fun y => let ⟨x, hx⟩ := hπ y; ⟨x, hx⟩) (fun w => (M w).map (QuotientGroup.mk' A))
    (fun w => (hM w).map _ (QuotientGroup.mk'_surjective A)) (fun g hg w => Subgroup.map_mono (sM g hg w))
    (fun w hw g hg => let ⟨x, hx, h⟩ := hl w hw g hg; ⟨x, ⟨x, hx, rfl⟩, h⟩) rfl
  obtain ⟨H₂, hle₂, h₂, F, hF, e₂, u₂, l₂⟩ := X.lift_step hZ sZ h₁ hE (QuotientGroup.mk' A)
    (QuotientGroup.mk'_surjective A) (by rwa [QuotientGroup.ker_mk']) (by rwa [QuotientGroup.ker_mk'])
    (fun w => if w ∈ Z then M w else ⊤) (fun w => by split_ifs <;> infer_instance)
    (fun g hg w => by by_cases h : w ∈ Z <;> simp [sZ g hg w, h, sM g hg w]) hF₁ u₁
    (fun w g hg => by
      split_ifs with h
      · exact l₁ w h g hg
      · obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective A (F₁ g)
        exact ⟨x, trivial, hx⟩)
  refine ⟨H₂, hle₂.trans hle, h₂, F, hF, fun g hg => ?_, u₂, fun w hw g hg => by simpa [hw] using l₂ w hw g hg⟩
  rw [← e₁ g (hle₂ hg), ← e₂ g hg]; rfl

end Arith
end ArtinSoluble.R.Cube
