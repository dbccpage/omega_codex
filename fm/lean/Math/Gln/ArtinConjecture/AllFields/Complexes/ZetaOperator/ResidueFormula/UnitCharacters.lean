import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.GaussLemma
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
variable {G Y R : Type} [CommRing R] [AddCommGroup G] [AddCommGroup Y] {p q r : ℕ} [NeZero q] [hp : Fact p.Prime]

variable (p) in
structure IsUnits (u : Fin (r + 1) → G) (σ : Fin (r + 1)) (τ : Fin (r + 1) → G →+ ZMod q) : Prop where
  pow : ∃ e, q = p ^ (e + 1)
  pos : r ≠ 0
  fg : Module.Finite ℤ G
  root : q • u σ = 0
  dual : ∀ a b, τ a (u b) = if a = b then 1 else 0
  tors : ∀ g, p • g = 0 → τ σ g = 0 → g = 0
  span : ∀ g, (∀ a, τ a g = 0) → ∃ h, p • h = g

theorem exists_primitive (f : G →+ ℤ) (hf : f ≠ 0) : ∃ (j : ℤ) (e : G →+ ℤ), (∃ g, e g = 1) ∧ ∀ g, f g = e g * j := by
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := exists_zsmul_surjective f.range
  choose e he using fun x => (hg ⟨f x, x, rfl⟩).imp fun k h => (congrArg Subtype.val h : k * f g = f x)
  replace he : ∀ x, e x * f g = f x := he
  have n : f g ≠ 0 := fun h => hf (AddMonoidHom.ext fun x => by simp [← he x, h])
  exact ⟨f g, .mk' e fun a b => mul_right_cancel₀ n (by simp [add_mul, he]), ⟨g, mul_right_cancel₀ n (by simp [he])⟩, fun x => (he x).symm⟩

theorem exists_coord {H : Type} [AddCommGroup H] (ι : H →+ Y) (hι : Function.Injective ι) : ∃ ν : Y → H, ∀ y i, ν (y + ι i) = ν y + i := by
  choose ν hν using fun y : Y => (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (y : Y ⧸ ι.range)) : ∃ i, ι i = _)
  exact ⟨ν, fun y i => hι (by rw [map_add, hν, hν, QuotientAddGroup.mk_add_of_mem y (show ι i ∈ ι.range from ⟨i, rfl⟩), add_assoc])⟩

namespace IsUnits
variable {u : Fin (r + 1) → G} {σ : Fin (r + 1)} {τ : Fin (r + 1) → G →+ ZMod q} (h : IsUnits p u σ τ)
include h

theorem kill (f : G →+ Y) {N : ℕ} (hN : ∀ g, p ^ N • f g = 0) (h0 : f (u σ) = 0) {g : G} (hg : IsOfFinAddOrder g) : f g = 0 := by
  wlog ht : τ σ g = 0 generalizing g
  · simpa [h0] using this (g := g + (-τ σ g).val • u σ)
      (hg.add (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q, NeZero.pos q, h.root⟩).nsmul) (by simp [h.dual])
  have : ¬p ∣ addOrderOf g := by
    rintro ⟨k, hk⟩
    have h1 := hg.addOrderOf_pos
    have h2 := addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero (by rintro rfl; omega))
      (h.tors (k • g) (by rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero]) (by simp [ht]))
    nlinarith [hp.1.two_le]
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes ((hp.1.coprime_iff_not_dvd.2 this).pow_left N)
    (addOrderOf_dvd_of_nsmul_eq_zero (hN g)) (addOrderOf_map_dvd f g))

theorem lift [IsAddCyclic Y] (f : G →+ Y) {N : ℕ} (hN : ∀ g, p ^ N • f g = 0) (h0 : f (u σ) = 0) :
    ∃ (a : G) (e : G →+ ℤ), ∀ g, f g = e g • f a := by
  have := h.fg
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := exists_zsmul_surjective f.range
  obtain ⟨e, he⟩ := Module.projective_lifting_property (LinearMap.toSpanSingleton ℤ f.range ⟨f a, a, rfl⟩)
    ((Submodule.torsion ℤ G).liftQ f.rangeRestrict.toIntLinearMap fun g ⟨k, hk⟩ =>
      Subtype.ext (h.kill f hN h0 (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨k, nonZeroDivisors.coe_ne_zero k, hk⟩))) ha
  exact ⟨a, (e ∘ₗ Submodule.mkQ _).toAddMonoidHom, fun g => (congrArg Subtype.val (LinearMap.congr_fun he (Submodule.mkQ _ g))).symm⟩

theorem lift' [IsAddCyclic Y] (f : G →+ Y) {N : ℕ} (hN : ∀ g, p ^ N • f g = 0) (h0 : f (u σ) = 0) :
    ∃ (a : G) (e : G →+ ℤ), (∃ g, e g = 1) ∧ ∀ g, f g = e g • f a := by
  obtain ⟨a, e, he⟩ := h.lift f hN h0
  by_cases z : e = 0
  · obtain ⟨k, hk⟩ := h.pow
    have : Fact (1 < q) := ⟨hk ▸ Nat.one_lt_pow (by simp) hp.1.one_lt⟩
    obtain ⟨b, hb⟩ : ∃ b, b ≠ σ := ⟨_, σ.succAbove_ne ⟨0, Nat.pos_of_ne_zero h.pos⟩⟩
    obtain ⟨a', e', he'⟩ := h.lift (τ b) (N := k + 1) (by simp [← hk]) (by simp [h.dual, hb])
    obtain ⟨-, e', h1, -⟩ := exists_primitive e' (by rintro rfl; simpa [h.dual] using he' (u b))
    exact ⟨0, e', h1, by simpa [z] using he⟩
  · obtain ⟨j, e', h1, h2⟩ := exists_primitive e z
    exact ⟨j • a, e', h1, fun g => by rw [he, h2, map_zsmul, mul_smul]⟩

variable [Fintype Y] [IsAddCyclic Y] {κ : G →+ Y} {ι : ZMod q →+ Y} (hι : Function.Injective ι) (h1 : ι 1 = κ (u σ))
include hι h1

theorem exists_chart : ∃ ν γ e, Chart (τ σ) κ ι ν γ e ∧ ∃ g, e g = 1 := by
  obtain ⟨N, m, hm, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Fintype.card_ne_zero (α := Y)) p hp.1.ne_one
  obtain ⟨a, e, e1, e2⟩ := h.lift' (m • (κ - ι.comp (τ σ))) (N := N) (fun g => by rw [AddMonoidHom.nsmul_apply, ← mul_smul, ← hN, card_nsmul_eq_zero])
    (by simp [h.dual, h1])
  have hu : IsUnit (m : ZMod q) := by
    obtain ⟨k, hk⟩ := h.pow
    exact (ZMod.isUnit_iff_coprime _ _).2 (hk ▸ ((hp.1.coprime_iff_not_dvd.2 hm).pow_left _).symm)
  obtain ⟨ν, hν⟩ := exists_coord (m • ι) fun i j e => hu.mul_left_cancel (hι (by simpa only [← nsmul_eq_mul, map_nsmul, AddMonoidHom.nsmul_apply] using e))
  simp only [AddMonoidHom.nsmul_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply] at hν e2
  refine ⟨fun y => ν (m • y), κ a - ι (τ σ a), e, ⟨fun y i => by rw [smul_add, hν], fun g y => ?_⟩, e1⟩
  rw [add_comm (τ σ g), ← hν, smul_add m y, smul_comm m (e g), ← e2]
  congr 1; module

theorem gauss (ρ : ZMod q →+* R) (ch : (p : R) = 0) (odd : p ≠ 2) {A Z} (res : Residue (R := R) (τ σ) κ A Z) :
    ∃ (k : ℕ) (ψ : G → ZMod q), Fintype.card Y = q * k ∧ (∀ g, ι (ψ g) = k • κ g) ∧ ∀ η, CyclicPatchedModules.deg η = r → A (fun _ => word ρ σ τ η) =
      (-1) ^ σ.1 * Z (fun _ => word ρ σ τ (.ofFn (some ∘ σ.succAbove))) * ∑ i, (CyclicPatchedModules.alt (some i :: η) : R) * ρ (ψ (u i)) := by
  obtain ⟨ν, γ, e, c, g₀, hg⟩ := h.exists_chart hι h1
  have pr := Nat.prime_iff_prime_int.1 hp.1
  have un (m : ℤ) (k : ¬(p : ℤ) ∣ m) : IsUnit (m : R) := by
    simpa [ch, isCoprime_zero_left] using (pr.coprime_iff_not_dvd.2 k).map (Int.castRingHom R)
  have sp g : ∃ k : ℤ, e g = p * k + ∑ a, e (u a) * (τ a g).val := by
    obtain ⟨k, hk⟩ := h.span (g - ∑ a, (τ a g).val • u a) (by simp [h.dual])
    exact ⟨e k, by simpa [mul_comm] using (congrArg e (eq_sub_iff_add_eq.1 hk)).symm⟩
  refine gauss_chart ρ ?_ c res u (h.dual σ) (fun g => ?_) ?_
  · simpa using un 2 fun k => odd ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 (mod_cast k))
  · obtain ⟨k, hk⟩ := sp g
    have (i : ZMod q) : (i.val : R) = ρ i := by rw [← map_natCast ρ, ZMod.natCast_zmod_val]
    simp only [hk, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, ch, this, zero_mul, zero_add]
  · by_contra! n
    obtain ⟨k, hk⟩ := sp g₀
    refine pr.not_dvd_one (hg ▸ hk ▸ dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun a _ => Dvd.dvd.mul_right ?_ _))
    by_cases z : a = σ
    · rw [z, show e (u σ) = 0 by simpa [NeZero.ne q] using congrArg e h.root]; simp
    · exact by_contra fun k => n a z (un _ k)

end IsUnits
end ArtinAllFields.Zeta.ResidueFormula
