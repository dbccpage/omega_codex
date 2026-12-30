import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureConjugation
open ArtinSoluble ArtinSoluble.Z Pointwise Polynomial Filter Function
open ArtinSoluble.X.D10 (FactorInvariance.conj FactorInvariance.exists_conj)

variable {p : ℕ} [Fact p.Prime] {a : GQ} {π π₁ ρ : Form}

theorem conj_symm (h : π.IsConj a π₁) : π₁.IsConj a⁻¹ π :=
  ⟨fun g => by simpa [mul_assoc] using (h.field (a⁻¹ * g * a)).symm,
    (PartialLFunctionIdentity.ae_smul h.frob).mono fun v k => by simpa using (k a⁻¹).symm⟩

theorem isBracket_conj (h : π.IsConj a π₁) (T S : Set QPlace) (F : ℂ → ℂ) :
    π₁.IsBracket (a • S) (a • T) F ↔ π.IsBracket S T F := by
  obtain ⟨-, -, -, loc⟩ := ArtinSoluble.X.D10.FactorInvariance.conj h
  have onto (π : Form) : Surjective π.pl := C.Zeta.place_surjective_of_field π.K
  have k (v w) : π₁.pl (a • v) = π₁.pl (a • w) ↔ π.pl v = π.pl w := by
    rw [PartialLFunctionIdentity.place_eq_iff_exists_smul₃, PartialLFunctionIdentity.place_eq_iff_exists_smul₃, (MulAut.conj a).surjective.exists]; simp [h.field, mul_smul]
  obtain ⟨e, he⟩ : ∃ e : _ ≃ _, ∀ v, e (π.pl v) = π₁.pl (a • v) := by
    choose r hr using onto π
    exact ⟨.ofBijective (fun w => π₁.pl (a • r w)) ⟨fun _ _ => by simp [k, hr],
      ((onto π₁).comp (MulAction.surjective a)).forall.2 fun v => ⟨π.pl v, (k _ _).2 (hr _)⟩⟩, fun v => (k _ _).2 (hr _)⟩
  have im (U : Set QPlace) : π₁.pl '' (a • U) = e '' (π.pl '' U) := by
    rw [← Set.image_smul, Set.image_image, Set.image_image]; simp only [he]
  have m : ∀ w, w ∉ π.pl '' S ↔ e w ∉ π₁.pl '' (a • S) := fun w => by
    rw [im, e.injective.mem_set_image]
  have f : ∀ w, π₁.euler (e w) = π.euler w ∧ (LocalCorrespondence.lf (e w)).q = (LocalCorrespondence.lf w).q ∧ π₁.gamma (e w) = π.gamma w :=
    (onto π).forall.2 fun v => by
      obtain ⟨x, y, -, -⟩ := loc v
      refine ⟨by rw [he, x], ?_, by rw [he, y]⟩
      rw [he, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.resDeg_smul h.field]; simp
  have g (s : ℂ) : ∏ᶠ w ∈ π₁.pl '' (a • T), (π₁.gamma w s)⁻¹ = ∏ᶠ w ∈ π.pl '' T, (π.gamma w s)⁻¹ := by
    rw [im, finprod_mem_image e.injective.injOn]; simp only [f]
  simp only [Form.IsBracket, g, ← (e.subtypeEquiv (q := (· ∉ π₁.pl '' (a • S))) m).hasProd_iff, comp_def,
    Equiv.subtypeEquiv_apply, f]

theorem bracket_conj (h : π.IsConj a π₁) (T S : Set QPlace) : π₁.bracket (a • S) (a • T) = π.bracket S T :=
  congrArg Classical.epsilon (funext fun F => propext (isBracket_conj h T S F))

theorem per_conj (h : π.IsConj a π₁) {B : Base p} (le : π.G ≤ B.E) {star star' : Bool}
    (ty : ∀ g, g * a ∈ B.type star ↔ g ∈ B.type star') :
    π₁.Per B.ι (B.type star') (fun _ => B.Ω) = π.Per B.ι (B.type star) (fun _ => B.Ω) := by
  obtain ⟨-, wt, -, -⟩ := ArtinSoluble.X.D10.FactorInvariance.conj h
  let e : GQ ⧸ π₁.G ≃ GQ ⧸ π.G := Quotient.congr (Equiv.mulRight a) fun x y => by
    refine (QuotientGroup.leftRel_apply.trans ?_).trans QuotientGroup.leftRel_apply.symm
    rw [← h.field]; simp [mul_assoc]
  refine finprod_eq_of_bijective e e.bijective fun σ => ?_
  have he : e σ = QuotientGroup.mk (σ.out * a) := congrArg e σ.out_eq.symm
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul π.G (σ.out * a)
  have k (g) : π.wt (g * (σ.out * a * m)) = π₁.wt (g * σ.out) := by
    rw [← mul_assoc, PartialLFunctionIdentity.wt_mul _ m.2, wt, mul_assoc]
  have k1 : π.wt (σ.out * a * m) = π₁.wt σ.out := by simpa using k 1
  have t : σ.out * a * m ∈ B.type star ↔ σ.out ∈ B.type star' := by
    rw [← ty]
    show (_ ∈ B.E ↔ _) ↔ (_ ∈ B.E ↔ _)
    exact iff_congr (Subgroup.mul_mem_cancel_right _ (le m.2)) Iff.rfl
  rw [he, hm]
  simp only [k, k1, t]

theorem isPadicAvatar_conj_pullback {χ : GQ → ℂ_[p]} {ι : ℂ →+* ℂ_[p]} (h : π.IsConj a π₁) (c : π₁.IsPadicAvatar ι χ) :
    π.IsPadicAvatar ι fun g => χ (a * g * a⁻¹) := by
  have ct := IsTopologicalGroup.continuous_conj a
  refine ⟨(ArtinSoluble.X.D10.FactorInvariance.conj h).2.2.1.symm.trans c.rank, ⟨c.char.cont.comp ct.continuousOn fun g => (h.field g).2,
    by simp [c.char.one], fun x hx y hy => ?_, fun v hv => absurd (Set.mem_univ v) hv⟩, ?_⟩
  · rw [← c.char.mul _ ((h.field x).2 hx) _ ((h.field y).2 hy), conj_mul]
  · filter_upwards [PartialLFunctionIdentity.ae_smul c.frob, h.frob] with v f k φ hφ
    simpa [Form.H, k] using f a _ (PartialLFunctionIdentity.frob_smul h.field hφ)

theorem isChar_conj {χ : GQ → ℂ_[p]} {G G₁ : Subgroup GQ} {S : Set QPlace} (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G)
    (c : IsChar G₁ (a • S) χ) : IsChar G S fun g => χ (a * g * a⁻¹) :=
  ⟨c.cont.comp (IsTopologicalGroup.continuous_conj a).continuousOn fun g => (h g).2, by simp [c.one],
    fun x hx y hy => by rw [← c.mul _ ((h x).2 hx) _ ((h y).2 hy), conj_mul],
    fun v hv i hi j => c.unr (a • v) (by simpa using hv) _ ((h i).2 hi) (QPlace.mem_I_smul.2 (by simpa [mul_assoc]))⟩

theorem twist_conj {χ : GQ → ℂ_[p]} {ι : ℂ →+* ℂ_[p]} (h : π.IsConj a π₁) (t : π₁.IsTwist ι χ ρ) :
    ∃ ρ₀ : Form, ρ₀.IsConj a ρ ∧ π.IsTwist ι (fun g => χ (a * g * a⁻¹)) ρ₀ := by
  obtain ⟨ρ₀, hρ⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj ρ a⁻¹
  have c : ρ₀.IsConj a ρ := by simpa using conj_symm hρ
  have fld : ρ₀.G = π.G := by
    ext g; rw [← c.field, ← h.field, t.field]
  obtain ⟨α, hα, av⟩ := t.alg
  obtain ⟨β, hβ⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj α a⁻¹
  have d : β.IsConj a α := by simpa using conj_symm hβ
  refine ⟨ρ₀, c, fld, ⟨β, ?_, isPadicAvatar_conj_pullback d av⟩, ?_⟩
  · ext g; rw [← d.field, ← h.field, hα]
  filter_upwards [PartialLFunctionIdentity.ae_smul t.frob, h.frob, c.frob] with v f k l φ hφ
  simpa [Form.H, k, l] using f a _ (PartialLFunctionIdentity.frob_smul h.field hφ)

theorem type_mul {B : Base p} {star star' : Bool} (h : a ∈ B.E ↔ star' = star) (g : GQ) :
    g * a ∈ B.type star ↔ g ∈ B.type star' := by
  have e : ∀ x y, x * y ∈ B.E ↔ (x ∈ B.E ↔ y ∈ B.E) := fun _ _ => Subgroup.mul_mem_iff_of_index_two B.index
  cases star <;> cases star' <;> simp_all [Base.type]

theorem isFinPl_conj {G G₁ : Subgroup GQ} {S : Set QPlace} (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (f : IsFinitePlaceSet G S) :
    IsFinitePlaceSet G₁ (a • S) := by
  refine ⟨fun g hg v hv => ?_, ?_⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem] at hv ⊢
    have m : a⁻¹ * g * a ∈ G := (h _).1 (by simpa [mul_assoc] using hg)
    simpa [mul_smul] using f.stable _ m _ hv
  · have : QPlace.char '' (a • S) = QPlace.char '' S := by
      rw [← Set.image_smul, Set.image_image]; simp
    exact this ▸ f.finite

theorem le_E_conj {B : Base p} {G G₁ : Subgroup GQ} (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (le : G ≤ B.E) : G₁ ≤ B.E :=
  fun g hg => by
    have n := Subgroup.normal_of_index_eq_two B.index
    have m : a⁻¹ * g * a ∈ G := (h _).1 (by simpa [mul_assoc] using hg)
    simpa [mul_assoc] using n.conj_mem _ (le m) a

theorem isModulus_conj {B : Base p} {star star' : Bool} {G G₁ : Subgroup GQ} {S : Set QPlace}
    (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (ha : a ∈ B.E ↔ star' = star) (m : B.IsModulus star G S (B.P star)) :
    B.IsModulus star' G₁ (a • S) (B.P star') := by
  have e1 := B.smul_P ha
  have e2 : a • B.P (!star) = B.P (!star') := B.smul_P (by rw [ha]; cases star <;> cases star' <;> simp)
  rw [← e1]
  refine ⟨isFinPl_conj h m.finS, isFinPl_conj h m.finT, e1.ge, Set.smul_set_mono m.sub, ?_⟩
  rw [← e2, ← Set.smul_set_sdiff]
  exact Set.smul_set_mono m.ConjugatePlaces_subset

theorem isKatz_conj {B : Base p} {star star' : Bool} {S T : Set QPlace} {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (h : π.IsConj a π₁) (ha : a ∈ B.E ↔ star' = star) (le : π.G ≤ B.E) (k : B.IsKatz star π S T θ) :
    B.IsKatz star' π₁ (a • S) (a • T) (θ.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] fun g => a * g * a⁻¹)) where
  bound f hf r hr := k.bound _ (hf.conj fun g => (h.field g).2) r fun g hg => hr _ ((h.field g).2 hg)
  val χ ρ c t cr := by
    obtain ⟨ρ₀, cj, t₀⟩ := twist_conj h t
    obtain ⟨-, wt, -, -⟩ := ArtinSoluble.X.D10.FactorInvariance.conj cj
    have cr₀ : ρ₀.Critical (B.type star) := fun g j hj => by
      have := cr (g * a⁻¹) j (by rw [wt]; simpa using hj)
      rwa [← type_mul ha, inv_mul_cancel_right] at this
    obtain ⟨b, e⟩ := k.val _ ρ₀ (isChar_conj h.field c) t₀ cr₀
    refine ⟨by rw [bracket_conj cj]; exact (isBracket_conj cj T S _).2 b, e.trans ?_⟩
    rw [Form.Val, Form.Val, bracket_conj cj, per_conj cj (t₀.field.trans_le le) (type_mul ha)]

theorem katz_conj {B : Base p} {star star' : Bool} {S : Set QPlace} (h : π.IsConj a π₁) (ha : a ∈ B.E ↔ star' = star)
    (le : π.G ≤ B.E) (k : B.IsKatz star π S (B.P star) (B.katz star π S))
    (u : ∀ θ, B.IsKatz star' π₁ (a • S) (B.P star') θ → ∀ f, IsFn π₁.G (a • S) f → θ f = B.katz star' π₁ (a • S) f)
    (f : GQ → ℂ_[p]) (hf : IsFn π₁.G (a • S) f) :
    B.katz star' π₁ (a • S) f = B.katz star π S fun g => f (a * g * a⁻¹) :=
  (u _ (B.smul_P ha ▸ isKatz_conj h ha le k) f hf).symm

end ArtinAllFieldsLemmas.KatzMeasureConjugation
