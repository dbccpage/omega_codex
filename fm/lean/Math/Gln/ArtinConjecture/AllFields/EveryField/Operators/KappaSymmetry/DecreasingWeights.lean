import Gln.ArtinConjecture.AllFields.EveryField.Operators.KappaSymmetry.IdentityTheorem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KappaSymmetry.ReferenceFunction
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.KappaSymmetry
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.An (ref tn)
open _root_.ArtinAllFieldsProofs.DistributionProduct _root_.ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  (ι : Λ →+* ℂ_[p]) {ϰ ϰ' : (Z2 p)ˣ →* Λˣ}

def Good (w : Fin N → ℤ) (ϰ : (Z2 p)ˣ →* Λˣ) (u : (E.𝔸 Λ)ˣ × (Pt K × Chars G ℂ_[p] → ℂ_[p]ˣ)) : Prop := ∀ φ, Sm F ϰ φ →
  (∃ r, ∀ α, (u.1.val * mr F s S w φ α).Over r r) ∧
  ∀ᶠ y in lop 𝔈 s S, Dom s y.1 (ι ∘ φ * rr w) ∧ ∀ α, E.val ι (u.1.val * mr F s S w φ α) y.2 = u.2 y * tn F s (ι ∘ φ * rr w) y.1 α

theorem ref_eq_algebraMap_ref (w : Fin N → ℤ) (g : GL (Fin N) K) : ref Λ w g = algebraMap _ Λ (ref (Z2 p) w g) := by
  simp only [ref, apply_ite (algebraMap (Z2 p) Λ), map_zero, Algebra.algebraMap_self_apply]

theorem finOrder {A : Type} [CommGroup A] {ϰ : (Z2 p)ˣ →* A} (h : IsLocallyConstant ϰ) : IsOfFinOrder ϰ :=
  have : Finite ϰ.range := h.range_finite
  isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card ϰ.range, Nat.card_pos, MonoidHom.ext fun z => congrArg Subtype.val (pow_card_eq_one' (x := ϰ.rangeRestrict z))⟩

variable {ι} [IsDomain Λ] [Algebra (Witt p) Λ] [Agree p Λ] (hι : IsPoint ι) (hw : ∀ z : Witt p, ι (algebraMap _ Λ z) = z)
include hι hw

open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in
theorem exists_good {w : Fin N → ℤ} (anti : StrictAnti w) (h : IsLocallyConstant ϰ) : ∃ u, Good F s S ι w ϰ u := by
  have := ι.charZero
  have hz (z) : ι (algebraMap (Z2 p) Λ z) = inc z := by rw [← WittRing.alg_alg, hw, WittRing.coe_alg]; rfl
  obtain ⟨𝒱, rfl⟩ := Weight.exists_of_wt (NeZero.pos N) anti
  obtain ⟨V⟩ := nonempty_vectors Fact.out F 𝒱
  obtain ⟨_, ⟨l, rfl⟩, e⟩ := An.ClassicalWeights.exists_unit s S V ϰ⁻¹
  obtain ⟨u, hu⟩ : ∃ u : ℂ_[p] → ℂ_[p]ˣ, ∀ y : ℂ_[p]ˣ, u y = y := Units.val_injective.hasLeftInverse
  refine ⟨(l, fun y => (u (V.u s ((Units.map ι.toMonoidHom).comp ϰ⁻¹) y.1.n y.1.χ))⁻¹), fun φ sm => ?_⟩
  have r := An.ClassicalWeights.isPrimitiveReferenceFunction_ref F 𝒱
  obtain ⟨f, ef⟩ : ∃ f : lat K Λ 𝒱, f.1 = φ * ref Λ 𝒱.wt :=
    ⟨⟨_, An.ClassicalWeights.mul_lat (CoefficientExtension₂.gen Λ ⟨_, r.mem⟩).2 sm.1⟩, congrArg (φ * ·) (funext fun g => (ref_eq_algebraMap_ref ..).symm)⟩
  have n : An.ClassicalWeights.HasNebentypus₂ F 𝒱 ϰ⁻¹ f := An.ClassicalWeights.hasNebentypus_iff.2 fun z g => by
    simp only [ef, Pi.mul_apply, ref_eq_algebraMap_ref (Λ := Λ), sm.2]
    rw [mul_mul_mul_comm, ← map_mul, MonoidHom.inv_apply, Units.inv_mul_cancel_left, ← congrFun (r.neb z) g]; rfl
  replace e (α) : l * mr F s S 𝒱.wt φ α = V.a S Λ s f α := by rw [mr, ← ef]; exact e f n α
  obtain ⟨Φ, n, eq⟩ := n.coef hz
  rw [show ι ∘ φ * rr 𝒱.wt = coef 𝒱 Φ from eq ▸ funext fun g => by simp only [ef, Pi.mul_apply, comp_apply, map_mul, ref_eq_algebraMap_ref (Λ := Λ), hz, rr]]
  simp only [e]
  obtain ⟨c, ⟨m, o⟩, -⟩ := (V.isVectors S Λ).null s f
  refine ⟨⟨max c m, fun α => (o α).mono le_sup_left le_sup_right⟩, ?_⟩
  filter_upwards [eventually_lop_isAlg_wts_bounds s S (1 - 𝒱.low), lop_le_far s S (S.of_far (V.isScalars.ne_zero s ((Units.map ι.toMonoidHom).comp ϰ⁻¹) (finOrder (h.inv.comp (Units.map ι.toMonoidHom))))),
    lop_le_far s S ((V.isVectors S Λ).value s f ℂ_[p] ι hι hz _ Unit 1 (fun _ => Φ) (fun _ => n.cc) (fun _ => n.eq) (by simp [← eq]))] with y w ne val
  have pos : F.PosOn s 𝒱 y.1.χ := ⟨w.1, fun i => by linarith [w.2.1 (F.emb (s, i)) (by simp [cmType])]⟩
  have t := An.ClassicalWeights.T1.coef (F := F) w.1 w.2.1 n.cc
  refine ⟨(t ⟨1, fun _ => one_pos (α := ℚ)⟩).1, fun α => ?_⟩
  have := val pos α
  obtain ⟨v, ev⟩ := (ne pos).isUnit
  rw [Fintype.sum_unique, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [(t α).2, this, ← ev, hu, smul_eq_mul, Units.inv_mul_cancel_left]

variable {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
include Q root

theorem ratio_mem {w : Fin a → ℤ} {w' : Fin b → ℤ} (anti : StrictAnti (Fin.append w w')) (h : IsLocallyConstant ϰ) (h' : IsLocallyConstant ϰ') {u u₁ u₂}
    (g : Good F s S ι (Fin.append w w') (ϰ * ϰ') u) (g₁ : Good F s S ι w ϰ u₁) (g₂ : Good F s S ι w' ϰ' u₂) {c : (E.𝔸 Λ)ˣ} (hc : c = kap F s S w w' ϰ ϰ') :
    (c, 1) * u / (u₁ * u₂) ∈ graph 𝔈 s S hι := by
  obtain ⟨φ, φ₁, φ₂, sp, l, l₁, l₂, i₁, i₂⟩ := exists_split (a := a) (b := b) F h h'
  have un {N} [NeZero N] (w : Fin N → ℤ) {φ : _ → Λ} (l : IsLocallyConstant φ) (i : IsUnit (φ 1)) : ∃ α, IsUnit (mr F s S w φ α) :=
    An.mu_unit (x := 1) (isCont_mul_reference w l) (fun g n => (An.mem_iwahori_iff₆.1 (ReferenceFunctionExponents.support_referenceFunction Λ w (right_ne_zero_of_mul n))).1) (by rwa [Pi.mul_apply, ReferenceFunctionExponents.referenceFunction_one, mul_one])
  obtain ⟨β₁, v₁, e₁⟩ := un w l₁.1 i₁
  obtain ⟨β₂, v₂, e₂⟩ := un w' l₂.1 i₂
  obtain ⟨γ, row, -⟩ := exists_gamma F s a b Q
  obtain ⟨⟨r, o⟩, g⟩ := g φ l
  obtain ⟨⟨r₁, o₁⟩, g₁⟩ := g₁ φ₁ l₁
  obtain ⟨⟨r₂, o₂⟩, g₂⟩ := g₂ φ₂ l₂
  have su := (mu_split F s S w w' h h' (isKappa F s a b S Λ Q root) (row (β₁, β₂)) sp l.1 l₁ l₂).mul_left u.1.val
  simp only [mul_smul_comm, ← hc, ← e₁, ← e₂, ← Units.val_mul] at su
  have A := Has.mul (𝔈 := 𝔈) (s := s) (S := S) hι ⟨(o₁ β₁).isOver, g₁.mono fun y h => h.2 β₁⟩ ⟨(o₂ β₂).isOver, g₂.mono fun y h => h.2 β₂⟩
  simp only [← e₁, ← e₂, ← Units.val_mul] at A
  have B := A.inv hι (Units.mul_inv _)
  refine ((has_tsum_of_wsum_bounded_poles hι o su).mul hι B).congr ?_ ?_
  · rw [← Units.val_mul, ← div_eq_mul_inv, mul_mul_mul_comm, ← mul_assoc, mul_div_mul_right_eq_div, mul_comm u.1]; rfl
  filter_upwards [g, g₁, g₂, (A.mul hι B).2, (Has.one hι).2, eventually_lop_isAlg_wts_bounds s S (w 0), eventually_all.2 fun i => eventually_lop_isAlg_wts_bounds (𝔈 := 𝔈) s S (1 - Fin.append w w' i)]
    with y g g₁ g₂ n one hm hk
  rw [Units.mul_inv, one] at n
  replace n := left_ne_zero_of_mul_eq_one (show _ * _ = (1 : ℂ_[p]) from n.symm)
  have t := normalizedValue_split_of_strictAnti F s anti (row (β₁, β₂)) hm.1 (fun σ m i => by linarith [(hk i).2.1 σ m]) hm.2.2 (φ := ι ∘ φ) (φ₁ := ι ∘ φ₁) (φ₂ := ι ∘ φ₂)
    ⟨fun m g => congrArg ι (sp.rad m g), fun k => (congrArg ι (sp.levi k)).trans (map_mul ..)⟩ (l.1.comp _) (l₁.1.comp _) (l₂.1.comp _) g.1 g₁.1 g₂.1
  simp only [Pi.mul_apply, Pi.inv_apply, g.2, hw, mul_left_comm _ (u.2 y).val, tsum_mul_left, t] at n ⊢
  rw [mul_mul_mul_comm] at n
  rw [← div_eq_mul_inv, mul_mul_mul_comm, mul_div_mul_right _ _ (right_ne_zero_of_mul n)]
  simp

theorem exists_cob (inj : Injective ι) (hS : S.IsUniv) : ∃ (A : Type) (_ : CommGroup A) (j : (E.𝔸 Λ)ˣ →* A) (sc : ∀ N, (Fin N → ℤ) → ((Z2 p)ˣ →* Λˣ) → A), Injective j ∧
    ∀ (a b : ℕ) [NeZero a] [NeZero b] (w : Fin a → ℤ) (w' : Fin b → ℤ) (ϰ ϰ' : (Z2 p)ˣ →* Λˣ) (c : (E.𝔸 Λ)ˣ), c = kap F s S w w' ϰ ϰ' → StrictAnti (Fin.append w w') →
      IsLocallyConstant ϰ → IsLocallyConstant ϰ' → j c = sc a w ϰ * sc b w' ϰ' / sc _ (Fin.append w w') (ϰ * ϰ') := by
  have (N) (_ : NeZero N) (w ϰ) := exists_good (N := N) (w := w) (ϰ := ϰ) F s S hι hw
  choose! u g using this
  refine ⟨_ ⧸ graph 𝔈 s S hι, inferInstance, (QuotientGroup.mk' _).comp (.inl _ _), fun N w ϰ => QuotientGroup.mk (u N w ϰ),
    (injective_iff_map_eq_one _).2 fun c e => ?_, fun a b _ _ w w' ϰ ϰ' c hc anti h h' => eq_div_of_mul_eq' ?_⟩
  · have : (c, 1) ∈ graph 𝔈 s S hι := (QuotientGroup.eq_one_iff _).1 e
    exact Units.ext (Has.eq hι inj hS this (Has.one hι))
  · exact QuotientGroup.eq_iff_div_mem.2 (ratio_mem F s S hι hw Q root anti h h' (g _ _ _ (ϰ * ϰ') anti (h.mul h')) (g _ _ _ _ (anti_left anti) h)
      (g _ _ _ _ (anti_right anti) h') hc)

end ArtinAllFields.EF.Op.KappaSymmetry
