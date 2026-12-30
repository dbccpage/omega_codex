import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzSigmaBarFromSigma
open ArtinSoluble ArtinSoluble.Z Pointwise Function Polynomial Filter

variable {p : ℕ} [Fact p.Prime] {a : GQ} {π π₁ : Form} {S T : Set QPlace}

theorem field_inv (h : ∀ g, a * g * a⁻¹ ∈ π₁.G ↔ g ∈ π.G) (g : GQ) : a⁻¹ * g * a ∈ π.G ↔ g ∈ π₁.G := by
  rw [← h]; simp [mul_assoc]

theorem isFinPl_smul {G G₁ : Subgroup GQ} (h : ∀ g, a⁻¹ * g * a ∈ G ↔ g ∈ G₁) (hS : IsFinitePlaceSet G S) :
    IsFinitePlaceSet G₁ (a • S) := by
  refine ⟨fun g hg v hv => ?_, ?_⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem] at hv ⊢
    have := hS.stable _ ((h g).2 hg) _ hv
    simpa [mul_smul] using this
  · rw [← Set.image_smul, Set.image_image]
    simpa using hS.finite

theorem isFn_conj {X : Type} [TopologicalSpace X] {G G₁ : Subgroup GQ} {f : GQ → X}
    (h : ∀ g, a⁻¹ * g * a ∈ G ↔ g ∈ G₁) (hf : IsFn G S f) : IsFn G₁ (a • S) fun g => f (a⁻¹ * g * a) := by
  refine ⟨?_, fun g hg x hx y hy => ?_, fun v hv g hg i hi hI => ?_⟩
  · exact hf.cont.comp (by fun_prop : Continuous fun g : GQ => a⁻¹ * g * a).continuousOn fun g hg => (h g).2 hg
  · have := hf.comm _ ((h g).2 hg) _ ((h x).2 hx) _ ((h y).2 hy)
    simpa [mul_assoc] using this
  · have := hf.unr (a⁻¹ • v) (fun m => hv (Set.mem_smul_set_iff_inv_smul_mem.2 m)) _ ((h g).2 hg) _ ((h i).2 hi)
      (by rw [QPlace.mem_I_smul]; simpa [mul_assoc] using hI)
    simpa [mul_assoc] using this

theorem isChar_conj {X : Type} [TopologicalSpace X] [CommMonoid X] {G G₁ : Subgroup GQ} {χ : GQ → X}
    (h : ∀ g, a⁻¹ * g * a ∈ G ↔ g ∈ G₁) (hχ : IsChar G S χ) : IsChar G₁ (a • S) fun g => χ (a⁻¹ * g * a) := by
  refine ⟨?_, by simpa using hχ.one, fun x hx y hy => ?_, fun v hv i hi hI => ?_⟩
  · exact hχ.cont.comp (by fun_prop : Continuous fun g : GQ => a⁻¹ * g * a).continuousOn fun g hg => (h g).2 hg
  · have := hχ.mul _ ((h x).2 hx) _ ((h y).2 hy)
    simpa [mul_assoc] using this
  · exact hχ.unr (a⁻¹ • v) (fun m => hv (Set.mem_smul_set_iff_inv_smul_mem.2 m)) _ ((h i).2 hi)
      (by rw [QPlace.mem_I_smul]; simpa [mul_assoc] using hI)

theorem frob_back {G G₁ : Subgroup GQ} (h : ∀ g, a⁻¹ * g * a ∈ G ↔ g ∈ G₁) {v : QPlace} {φ : GQ}
    (f : IsFrob G₁ v φ) : IsFrob G (a⁻¹ • v) (a⁻¹ * φ * a) := by
  simpa using PartialLFunctionIdentity.frob_smul (a := a⁻¹) (fun g => by simpa using h g) f

theorem H_conj (ι : ℂ →+* ℂ_[p]) (c : π.IsConj a π₁) (v : QPlace) : π₁.H ι v = π.H ι (a⁻¹ • v) := by
  have := ((X.D10.FactorInvariance.conj c).2.2.2 (a⁻¹ • v)).1
  rw [smul_inv_smul] at this
  rw [Form.H, Form.H, this]

theorem G_eq {α β : Form} (c : π.IsConj a π₁) (d : α.IsConj a β) (e : α.G = π.G) : β.G = π₁.G := by
  ext g
  rw [← field_inv c.field g, ← field_inv d.field g, e]

theorem isTwist_conj {π' π'' : Form} {ι : ℂ →+* ℂ_[p]} {χ : GQ → ℂ_[p]} (c : π.IsConj a π₁)
    (t : π.IsTwist ι χ π') (d : π'.IsConj a π'') : π₁.IsTwist ι (fun g => χ (a⁻¹ * g * a)) π'' := by
  refine ⟨G_eq c d t.field, ?_, ?_⟩
  · obtain ⟨α, e, av⟩ := t.alg
    obtain ⟨β, q⟩ := X.D10.FactorInvariance.exists_conj α a
    refine ⟨β, G_eq c q e, ⟨(X.D10.FactorInvariance.conj q).2.2.1.trans av.rank, ?_, ?_⟩⟩
    · simpa [Set.smul_set_univ] using isChar_conj (field_inv q.field) av.char
    · filter_upwards [PartialLFunctionIdentity.ae_smul av.frob] with v hv φ hφ
      rw [H_conj ι q]
      exact hv a⁻¹ _ (frob_back (field_inv q.field) hφ)
  · filter_upwards [PartialLFunctionIdentity.ae_smul t.frob] with v hv φ hφ
    rw [H_conj ι d, H_conj ι c]
    exact hv a⁻¹ _ (frob_back (field_inv c.field) hφ)

theorem isBracket_conj (c : π.IsConj a π₁) (F : ℂ → ℂ) : π₁.IsBracket (a • S) (a • T) F ↔ π.IsBracket S T F := by
  have h := c.field
  have lw := (X.D10.FactorInvariance.conj c).2.2.2
  have onto (π : Form) : Surjective π.pl := C.Zeta.place_surjective_of_field π.K
  have k (v w) : π₁.pl (a • v) = π₁.pl (a • w) ↔ π.pl v = π.pl w := by
    rw [PartialLFunctionIdentity.place_eq_iff_exists_smul₃, PartialLFunctionIdentity.place_eq_iff_exists_smul₃, (MulAut.conj a).surjective.exists]; simp [h, mul_smul]
  obtain ⟨e, he⟩ : ∃ e : _ ≃ _, ∀ v, e (π.pl v) = π₁.pl (a • v) := by
    choose r hr using onto π
    exact ⟨.ofBijective (fun w => π₁.pl (a • r w)) ⟨fun _ _ => by simp [k, hr],
      ((onto π₁).comp (MulAction.surjective a)).forall.2 fun v => ⟨π.pl v, (k _ _).2 (hr _)⟩⟩, fun v => (k _ _).2 (hr _)⟩
  have im (U : Set QPlace) : π₁.pl '' (a • U) = e '' (π.pl '' U) := by
    rw [← Set.image_smul, Set.image_image, Set.image_image]; simp only [he]
  have m : ∀ w, w ∉ π.pl '' S ↔ e w ∉ π₁.pl '' (a • S) := fun w => by rw [im, e.injective.mem_set_image]
  have f : ∀ w, π₁.euler (e w) = π.euler w ∧ (LocalCorrespondence.lf (e w)).q = (LocalCorrespondence.lf w).q ∧ π₁.gamma (e w) = π.gamma w :=
    (onto π).forall.2 fun v => by
    rw [he, (lw v).1, (lw v).2.1, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.resDeg_smul h]; simp
  have g (s : ℂ) : ∏ᶠ w ∈ π₁.pl '' (a • T), (π₁.gamma w s)⁻¹ = ∏ᶠ w ∈ π.pl '' T, (π.gamma w s)⁻¹ := by
    rw [im, finprod_mem_image e.injective.injOn]; simp only [(f _).2.2]
  simp only [Form.IsBracket, g, ← (e.subtypeEquiv (q := (· ∉ π₁.pl '' (a • S))) m).hasProd_iff, comp_def,
    Equiv.subtypeEquiv_apply, f]

theorem bracket_conj (c : π.IsConj a π₁) : π₁.bracket (a • S) (a • T) = π.bracket S T :=
  congrArg Classical.epsilon (funext fun F => propext (isBracket_conj c F))

theorem per_conj (ι : ℂ →+* ℂ_[p]) (c : π.IsConj a π₁) {Φ Ψ : Set GQ} (Ω : ℂ_[p])
    (hΦ : ∀ g, g ∈ Φ ↔ g * a ∈ Ψ) (hΨ : ∀ g, ∀ h ∈ π.G, g * h ∈ Ψ ↔ g ∈ Ψ) :
    π₁.Per ι Φ (fun _ => Ω) = π.Per ι Ψ (fun _ => Ω) := by
  classical
  obtain ⟨-, w, -, -⟩ := X.D10.FactorInvariance.conj c
  let b : GQ ⧸ π.G → GQ ⧸ π₁.G := fun σ => QuotientGroup.mk (σ.out * a⁻¹)
  have hb (x : GQ) : b (QuotientGroup.mk x) = QuotientGroup.mk (x * a⁻¹) := by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul π.G x
    simp only [b, e, QuotientGroup.eq]
    have := inv_mem ((c.field h.1).2 h.2)
    simpa [mul_assoc] using this
  have bij : Bijective b := by
    refine ⟨fun σ τ e => ?_, fun τ => ?_⟩
    · induction σ using QuotientGroup.induction_on with | _ x => ?_
      induction τ using QuotientGroup.induction_on with | _ y => ?_
      rw [hb, hb, QuotientGroup.eq] at e
      rw [QuotientGroup.eq, ← c.field]
      simpa [mul_assoc] using e
    · induction τ using QuotientGroup.induction_on with | _ y => ?_
      exact ⟨QuotientGroup.mk (y * a), by rw [hb, mul_inv_cancel_right]⟩
  unfold Form.Per
  symm
  refine finprod_eq_of_bijective b bij fun σ => ?_
  induction σ using QuotientGroup.induction_on with | _ x => ?_
  rw [hb]
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul π.G x
  obtain ⟨h₁, e₁⟩ := QuotientGroup.mk_out_eq_mul π₁.G (x * a⁻¹)
  have hh : a⁻¹ * h₁.1 * a ∈ π.G := (field_inv c.field _).2 h₁.2
  have e₂ : x * a⁻¹ * h₁.1 * a = x * (a⁻¹ * h₁.1 * a) := by group
  have mem : x * a⁻¹ * h₁.1 ∈ Φ ↔ x * h.1 ∈ Ψ := by rw [hΦ, e₂, hΨ _ _ hh, hΨ _ _ h.2]
  rw [e, e₁, finprod_eq_if, finprod_eq_if]
  simp only [mem, w, e₂, PartialLFunctionIdentity.wt_mul _ hh, PartialLFunctionIdentity.wt_mul _ h.2, ← mul_assoc Qb.conj x, mul_assoc Qb.conj (x * a⁻¹ * h₁.1) a]

theorem katzInterpolationSigmaBar_of_sigma (hF : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzInterpolationSigma) : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzInterpolationSigmaBar := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzInterpolationSigmaBar
  intro p _ B hstd hz hl ht hav hdiv hc π S T hN hG hM
  obtain ⟨a, ha⟩ : ∃ a : GQ, a ∉ B.E := ⟨_, B.imaginary⟩
  obtain ⟨π₁, c, hN₁⟩ := hc hl π a hN
  have fi := field_inv c.field
  have he : ∀ x y, x * y ∈ B.E ↔ (x ∈ B.E ↔ y ∈ B.E) := fun _ _ => Subgroup.mul_mem_iff_of_index_two B.index
  have hG₁ : π₁.G ≤ B.E.toSubgroup := fun g hg => by
    have := hG ((fi g).2 hg)
    by_contra n
    exact absurd this (by simp_all)
  have P0 : a • B.P true = B.P false := B.smul_P (by simpa using ha)
  have P1 : a • B.P false = B.P true := B.smul_P (by simpa using ha)
  have hM₁ : B.IsModulus false π₁.G (a • S) (a • T) :=
    ⟨isFinPl_smul fi hM.finS, isFinPl_smul fi hM.finT, P0 ▸ Set.smul_set_mono hM.P_sub,
      Set.smul_set_mono hM.sub, by
        rw [Bool.not_false, ← P1, ← Set.smul_set_sdiff]
        exact Set.smul_set_mono hM.ConjugatePlaces_subset⟩
  have K := hF B hstd hz hl ht hav hdiv π₁ (a • S) (a • T) hN₁ hG₁ hM₁
  refine Classical.epsilon_spec (p := B.IsKatz true π S T)
    ⟨(B.katzThetaMeasure false π₁ (a • S) (a • T)).comp (LinearMap.funLeft ℂ_[p] ℂ_[p] fun g => a⁻¹ * g * a),
      fun f hf r hr => K.bound _ (isFn_conj fi hf) r fun g hg => hr _ ((fi g).2 hg), fun χ π' hχ t hcr => ?_⟩
  obtain ⟨π'', d⟩ := X.D10.FactorInvariance.exists_conj π' a
  have w := (X.D10.FactorInvariance.conj d).2.1
  have hty : ∀ g, g ∈ B.type false ↔ g * a ∈ B.type true := fun g => by simp [Base.type, he, ha]
  have hinv : ∀ g, ∀ h ∈ π'.G, g * h ∈ B.type true ↔ g ∈ B.type true := fun g h hh => by
    have : h ∈ B.E := hG (t.field ▸ hh)
    simp [Base.type, he, this]
  have crit : π''.Critical (B.type false) := fun g k hk => (hcr (g * a) k (w g ▸ hk)).trans (hty g).symm
  obtain ⟨br, v⟩ := K.val _ π'' (isChar_conj fi hχ) (isTwist_conj c t d) crit
  refine ⟨?_, ?_⟩
  · rw [bracket_conj d] at br
    exact (isBracket_conj d _).1 br
  · refine v.trans ?_
    rw [Form.Val, Form.Val, bracket_conj d, per_conj B.ι d B.Ω hty hinv]

end ArtinAllFieldsLemmas.KatzSigmaBarFromSigma
