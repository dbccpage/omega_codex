import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates

set_option autoImplicit false
noncomputable section
open AbelianTheorem CategoryTheory MonObj Matrix Multiplicative MulAction

namespace AbelianUniformBounds.P.TorsionFixedPointOfPrimeGroup

section
variable {G0 β : Type} [Group G0] [Fintype β] [DecidableEq β]

def ev (n : ℕ+) : AbelianUniformBounds.ProfiniteIntegerRing →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp AbelianUniformBounds.ProfiniteIntegerRing.subtype

theorem reduceMod_eq_map {κ : Type} (n : ℕ+) (u : Matrix κ β AbelianUniformBounds.ProfiniteIntegerRing) : AbelianUniformBounds.rd n u = u.map (ev n) := rfl

def mv (L : AbelianUniformBounds.Sys G0 β) (n : ℕ+) : MulAction G0 (β → ZMod n) where
  smul s p := AbelianUniformBounds.rd n (L.ρ s) *ᵥ p
  one_smul p := by
    change AbelianUniformBounds.rd n (L.ρ 1) *ᵥ p = p
    rw [map_one, reduceMod_eq_map, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  mul_smul s t p := by
    change AbelianUniformBounds.rd n (L.ρ (s * t)) *ᵥ p = AbelianUniformBounds.rd n (L.ρ s) *ᵥ (AbelianUniformBounds.rd n (L.ρ t) *ᵥ p)
    rw [map_mul, reduceMod_eq_map, reduceMod_eq_map, reduceMod_eq_map, Matrix.map_mul, mulVec_mulVec]

def pm (L : AbelianUniformBounds.Sys G0 β) (n : ℕ+) : G0 →* Equiv.Perm (β → ZMod n) :=
  letI := mv L n
  { toFun := MulAction.toPerm
    map_one' := Equiv.ext (one_smul G0)
    map_mul' := fun s t => Equiv.ext (mul_smul s t) }

theorem torsionAction_apply (L : AbelianUniformBounds.Sys G0 β) (n : ℕ+) (s : G0) (p : β → ZMod n) :
    pm L n s p = AbelianUniformBounds.rd n (L.ρ s) *ᵥ p := rfl
end

theorem le_card {β : Type} [Fintype β] [DecidableEq β] (n : ℕ+) [Fact (n : ℕ).Prime]
    (hβ : Fintype.card β ≠ 0) (S : Subgroup (Equiv.Perm (β → ZMod n))) (hS : IsPGroup (n : ℕ) S)
    (h0 : ∀ x ∈ S, x 0 = 0) : ((n : ℕ) : ℕ∞) ≤ (fixedPoints S (β → ZMod n)).encard := by
  have hdv : (n : ℕ) ∣ Nat.card (β → ZMod n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    exact dvd_pow_self _ hβ
  have h1 : Nat.card (β → ZMod n) % n = Nat.card (fixedPoints S (β → ZMod n)) % n :=
    hS.card_modEq_card_fixedPoints _
  have hdF : (n : ℕ) ∣ Nat.card (fixedPoints S (β → ZMod n)) :=
    Nat.dvd_of_mod_eq_zero (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd hdv)
  have hne : (fixedPoints S (β → ZMod n)).Nonempty := ⟨0, fun x => h0 x.1 x.2⟩
  have hfin : (fixedPoints S (β → ZMod n)).Finite := Set.toFinite _
  haveI := hne.to_subtype
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq]
  exact_mod_cast Nat.le_of_dvd Nat.card_pos hdF

theorem fix {K : Ground} {A : AbelianVariety K} {g : ℕ} (Φ : AbelianUniformBounds.Fr A g) (n : ℕ+) (s : AbelianUniformBounds.Gal K)
    (h : ∀ P : AbelianUniformBounds.Geo A, P ^ (n : ℕ) = 1 → AbelianUniformBounds.act s P = P) (p : SiegelZilberPink.SymplecticIndex g → ZMod n) :
    pm Φ.L n s p = p := by
  have e := Φ.law s n p
  rw [h (Φ.t n (ofAdd p)) (((Φ.tors n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩))] at e
  rw [torsionAction_apply]
  exact (ofAdd.injective ((Φ.tors n).1 e)).symm

theorem key {K : Ground} {A : AbelianVariety K} {g : ℕ} (Φ : AbelianUniformBounds.Fr A g) (hg : g ≠ 0) (n : ℕ+)
    (hn : (n : ℕ).Prime) (H : Subgroup (AbelianUniformBounds.Gal K))
    (hs : ∀ s ∈ H, ∃ k : ℕ, ∀ P : AbelianUniformBounds.Geo A, P ^ (n : ℕ) = 1 → AbelianUniformBounds.act (s ^ (n : ℕ) ^ k) P = P) :
    ((n : ℕ) : ℕ∞) ≤ {P : AbelianUniformBounds.Geo A | IsOfFinOrder P ∧ ∀ s ∈ H, AbelianUniformBounds.act s P = P}.encard := by
  haveI := Fact.mk hn
  have hG : IsPGroup (n : ℕ) (H.map (pm Φ.L n)) := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hsH, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨k, hk⟩ := hs s hsH
    refine ⟨k, Subtype.ext ?_⟩
    have e : pm Φ.L n (s ^ (n : ℕ) ^ k) = 1 := Equiv.ext (fix Φ n _ hk)
    rw [map_pow] at e
    simpa using e
  have hc : Fintype.card (SiegelZilberPink.SymplecticIndex g) ≠ 0 := by
    simp only [SiegelZilberPink.SymplecticIndex, Fintype.card_sum, Fintype.card_fin]; omega
  have hinj : Set.InjOn (fun p : SiegelZilberPink.SymplecticIndex g → ZMod n => Φ.t n (ofAdd p))
      (fixedPoints (H.map (pm Φ.L n)) (SiegelZilberPink.SymplecticIndex g → ZMod n)) :=
    fun p _ q _ h => ofAdd.injective ((Φ.tors n).1 h)
  refine (le_card n hc _ hG ?_).trans (hinj.encard_image.symm.le.trans (Set.encard_mono ?_))
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Subgroup.mem_map.1 hx
    rw [torsionAction_apply, mulVec_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨(n : ℕ), n.pos,
      ((Φ.tors n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)⟩, fun s hsH => ?_⟩
    have e : pm Φ.L n s p = p := hp ⟨pm Φ.L n s, Subgroup.mem_map_of_mem _ hsH⟩
    rw [torsionAction_apply] at e
    show AbelianUniformBounds.act s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)
    rw [Φ.law, e]

end AbelianUniformBounds.P.TorsionFixedPointOfPrimeGroup

open AbelianTheorem in
theorem AbelianUniformBounds.P.torsionFixedPointOfPrimeGroup_of_words (hW : AbelianUniformBounds.Words) : AbelianUniformBounds.TorsionFixedPointOfPrimeGroup := by
  intro K _ A _ Φ X hT hd l hl hs
  have h := AbelianUniformBounds.P.TorsionFixedPointOfPrimeGroup.key Φ hd ⟨l, hl.pos⟩ hl (fixingSubgroup (AbelianUniformBounds.Gal K) {ζ : Algebraic | IsOfFinOrder ζ})
    (fun s hsH => hs s fun ζ hζ => (mem_fixingSubgroup_iff _).1 hsH ζ hζ)
  have h' : (l : ℕ∞) ≤ _ := h
  have hsub : {P : AbelianUniformBounds.Geo A | IsOfFinOrder P ∧
        ∀ s ∈ fixingSubgroup (AbelianUniformBounds.Gal K) {ζ : Algebraic | IsOfFinOrder ζ}, AbelianUniformBounds.act s P = P} ⊆
      {P : AbelianUniformBounds.Geo A | IsOfFinOrder P ∧
        ∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ x, AbelianUniformBounds.IsCM x → s x = x) → AbelianUniformBounds.act s P = P} :=
    fun P hP => ⟨hP.1, fun s hs' => hP.2 s ((mem_fixingSubgroup_iff _).2 fun ζ hζ => hs' ζ (hW.1 ζ hζ))⟩
  exact_mod_cast h'.trans ((Set.encard_mono hsub).trans hT.1)
