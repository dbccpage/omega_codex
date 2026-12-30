import Gln.ArtinConjecture.AllFields.CharacterSpaces.Smooth
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']

namespace Fld.Lev
theorem IsSeedPt.exists_chart {𝔰 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔰) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (x : Pt O (S.Tor N) B), S.IsChart x ∧ x.centre = 𝔰 ∧ 𝔰.map x = maximalIdeal B ∧
      (∀ b (k : ℕ), ∃ c ∉ 𝔰, ∃ a, x c * b - x a ∈ (S.eis O N).map x ^ k) ∧
      ∀ (R : Type) [CommRing R] (y : Pt O (S.Tor N) R), S.Over 𝔰 y → ∃! g : B →+* R, y = x.map g :=
  let ⟨B, _, l, x, c, k⟩ := h.exists_along
  ⟨B, _, l, x, c, k.comap, k.map, k.dense, fun R _ y o => k.lift R y o.complete o.isUnit⟩
theorem IsSeedPt.exists_isT (hS : S.Large) {𝔰 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔰) (j) : ∃ a ∈ S.U₀, S.IsChartUnit 𝔰 j a :=
  Sheet.exists_isT (BaseChange₃.hypU_of_full hS.toFull) h j
end Fld.Lev

namespace Theory.ComplexesTheorems
variable {Th : Theory E O} (P : Th.ComplexesTheorems) (hS : S.Large)
include P hS
section
variable {x : Pt O (S.Tor (n + 1)) R}

theorem on_map_iff (h : S.Near x) {g : R →+* R'} (h' : S.Near (x.map g)) : Th.IsPointOfSheet (x.map g) ↔ Th.sheet x ≤ RingHom.ker g := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← (P.atLevel hS n).sheet_map x g h h']; exact ⟨IsPointOfSheet.eq_bot, IsPointOfSheet.mk h'⟩
theorem on_map (h : Th.IsPointOfSheet x) {g : R →+* R'} (h' : S.Near (x.map g)) : Th.IsPointOfSheet (x.map g) :=
  (P.on_map_iff hS h.near h').2 (h.eq_bot.trans_le bot_le)
theorem le_sheet (h : S.Near x) : Th.T x ⊔ (tors O _).map x ≤ Th.sheet x :=
  (P.upTo hS).le_sheet h
theorem sheet_ne_top (h : S.Near x) : Th.sheet x ≠ ⊤ :=
  (P.upTo hS).sheet_ne_top h
theorem sheet_sup_sums (h : S.Near x) :
    Th.sheet x ⊔ (⨆ i, S.GlobalCharacterIdeal O i).map x = ((⨆ i, S.GlobalCharacterIdeal O i) ⊔ tors O _ ⊔ S.linkIdeal x.centre).map x :=
  (P.upTo hS).sheet_sup_sums h
theorem hecke_sums (h : Th.IsPointOfSheet x) (hx : ∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker x) {w : Place p} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) :
    Th.hecke x (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (S.glob i (S.toCl φ)) : R) * Polynomial.X) :=
  (P.upTo hS).hecke_sums h hx hw hφ

variable {a : Fin n → S.H}
theorem globalCharacterIdeal_le_sup_span (h : S.Near x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (i : Fin (n + 1)) :
    (S.GlobalCharacterIdeal O i).map x ≤ Th.sheet x ⊔ Ideal.span ((fun j => (x.chr (S.emb j.succ (a j)) : R) - 1) '' {j | i ≤ j.succ}) :=
  (P.upTo hS).map_globalCharacterIdeal_le_sheet_sup h ha i
theorem regular (h : S.IsChart x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (s : Set (Fin (n + 1))) :
    letI t : Fin (n + 1) → R := Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1
    IsRegularLocalRing (R ⧸ Th.sheet x ⊔ Ideal.span (t '' s)) ∧ ∀ i ∉ s, t i ∉ Th.sheet x ⊔ Ideal.span (t '' s) ⊔ maximalIdeal R ^ 2 :=
  (P.upTo hS).regular h ha s
theorem mem_of_mul_mem [IsNoetherianRing R] (h : S.Near x) (hf : x.Flat) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (s : Set (Fin (n + 1))) :
    letI t : Fin (n + 1) → R := Fin.cons (p : R) fun j => (x.chr (S.emb j.succ (a j)) : R) - 1
    ∀ i ∉ s, ∀ r, t i * r ∈ Th.sheet x ⊔ Ideal.span (t '' s) → r ∈ Th.sheet x ⊔ Ideal.span (t '' s) :=
  (P.upTo hS).mem_of_mul_mem h hf ha s
theorem isPrime (h : S.IsChart x) : (Th.sheet x).IsPrime ∧ (p : R) ∉ Th.sheet x ∧ (Th.sheet x ⊔ Ideal.span {(p : R)}).IsPrime :=
  (P.upTo hS).isPrime h
theorem comap_sheet (h : S.IsChart x) {g : R →+* R'} (hg : g.Flat) (h' : S.Near (x.map g)) : (Th.sheet (x.map g)).comap g = Th.sheet x :=
  (P.upTo hS).comap_sheet h hg h'
theorem not_famIdeal_le (h : S.IsChart x) {𝔱} (ht : S.IsSeedPt 𝔱) (le : 𝔱 ≤ x.centre) (hr : S.IsRegularPt 𝔱) {I} (hI : S.IsFamily I) :
    ¬ (S.famIdeal O I).map x ≤ Th.sheet x ⊔ Ideal.span {(p : R)} :=
  (P.upTo hS).not_famIdeal_le h ht le hr hI

theorem exists_lift (h : Th.IsPointOfSheet x) (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) [CA.IsCNL R'] {g : R' →+* R} (hg : Function.Surjective g)
    (t : Fin n → R') (ht : ∀ j, g (t j) = x.chr (S.emb j.succ (a j)) - 1) :
    ∃ x' : Pt O (S.Tor (n + 1)) R', Th.IsPointOfSheet x' ∧ x'.map g = x ∧ ∀ j, t j = x'.chr (S.emb j.succ (a j)) - 1 :=
  (P.upTo hS).exists_lift h ha hg t ht
theorem tanDim_eq (h : S.IsChart x) {K : Type} [Field K] [CharP K p] (z : R ⧸ Th.sheet x →+* K) :
    tanDim z + n = (n + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]) :=
  (P.upTo hS).tanDim_eq h z
theorem exists_powerSeries (h : S.IsChart x) [CA.IsCNL R] (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (W : Type) [CommRing W] [IsCoef p W]
    [Algebra W R] (hW : Function.Surjective ((residue R).comp (algebraMap W R))) :
    ∃ (m : ℕ) (e : (R ⧸ Th.sheet x) ≃ₐ[W] MvPowerSeries (Fin n ⊕ Fin m) W), m + 2 * n = (n + 1) * Module.finrank ℤ_[p] (S.homs ℤ_[p]) ∧
      ∀ j, e (Ideal.Quotient.mk _ (x.chr (S.emb j.succ (a j)) - 1)) = .X (.inl j) :=
  (P.upTo hS).exists_powerSeries h ha W hW
end

variable {x : Pt O (S.Tor (n + 2)) R} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} {a b : S.H}

theorem sheet_sup_globalCharacterIdeal (h : S.Near x) (hθ : Th.IsKatz θ) (le : (x.pull (S.trunc _)).centre ≤ 𝔰) :
    Th.sheet x ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x =
      Th.sheet (x.pull (S.trunc _)) ⊔ (S.GlobalCharacterIdeal O (Fin.last _) ⊔ tors O _).map x ⊔ Ideal.span {aug R _ (θ.L x), S.int (θ.L x) F.dε} :=
  (P.upTo hS).sheet_sup_globalCharacterIdeal_eq h hθ le
omit P hS in
theorem _root_.ArtinAllFields.Theory.IsKatz.exists_L_eq (hθ : Th.IsKatz θ) (h : S.Near x) (le : (x.pull (S.trunc _)).centre ≤ 𝔰) {i}
    (hi : i < Fin.last _) (hz : S.zeta ∈ S.ratios x.centre i (Fin.last _)) : ∃ c : (Iwasawa R S.LevelClassGroup)ˣ,
    θ.L x - c * (x.pull (S.glob i / S.glob (Fin.last _))).zp.taylor S.zeta ∈ ((S.eis O _).map (x.pull (S.trunc _))).map (algebraMap R _) :=
  Sheet.exists_L_eq hθ h le hi hz fun j => (Sheet.map_globalCharacterIdeal_trunc x j).ge.trans (Ideal.map_mono (IU_le_eis_ideal j))
theorem isUnit_der_iff (h : S.Near x) (hθ : Th.IsKatz θ) (le : (x.pull (S.trunc _)).centre ≤ 𝔰) (ha : a ∈ S.U) :
    IsUnit (S.der (θ.L x) (S.kummerClass a)) ↔ S.IsChartUnit x.centre (Fin.last _) a :=
  Sheet.isUnit_der_iff (P.upTo hS).hasSplitArtinAndInjectiveUnits₂ h hθ le ha
theorem exists_gamma (h : Th.IsPointOfSheet x) (hθ : Th.IsKatz θ) (le : (x.pull (S.trunc _)).centre ≤ 𝔰) (ha : S.IsChartUnit x.centre (Fin.last _) a) (hb : b ∈ S.U) :
    ∃ γ, x (S.u O _ b) = x (S.u O _ a) * γ ∧
      γ * S.der (θ.L x) (S.kummerClass a) - S.der (θ.L x) (S.kummerClass b) ∈ Ideal.span {(p : R), x (S.u O _ a)} :=
  Sheet.exists_gamma (P.upTo hS).hasSplitArtinAndInjectiveUnits₂ h hθ le ha hb
theorem exists_gamma_zeta (h : Th.IsPointOfSheet x) (ha : S.IsChartUnit x.centre (Fin.last _) a) (hb : b ∈ S.U) {i} (hi : i < Fin.last _)
    (hz : S.zeta ∈ S.ratios x.centre i (Fin.last _)) : letI ℓ := (x.pull (S.glob i / S.glob (Fin.last _))).zp
    ∃ γ, x (S.u O _ b) = x (S.u O _ a) * γ ∧ γ * ℓ (S.zetaDifferential (S.kummerClass a)) - ℓ (S.zetaDifferential (S.kummerClass b)) ∈ (S.eis O _).map x :=
  (P.upTo hS).exists_gamma_zeta h ha hb hi hz

end Theory.ComplexesTheorems
end ArtinAllFields
