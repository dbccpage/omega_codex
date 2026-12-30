import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PartialLFunctionProducts
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzRationalityApproximation
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Pointwise Function
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G G' : Subgroup GQ} {S T : Set QPlace} {a : GQ}

theorem field_inv (h : ∀ g, a * g * a⁻¹ ∈ G' ↔ g ∈ G) (g : GQ) : a⁻¹ * g * a⁻¹⁻¹ ∈ G ↔ g ∈ G' := by
  rw [← h]; simp [mul_assoc]

theorem isChar_back (h : ∀ g, a * g * a⁻¹ ∈ G' ↔ g ∈ G) {χ : GQ → ℂ_[p]} (c : IsChar G S χ) :
    IsChar G' (a • S) fun g => χ (a⁻¹ * g * a⁻¹⁻¹) := by
  have m : ∀ g, g ∈ G' → a⁻¹ * g * a⁻¹⁻¹ ∈ G := fun g hg => (field_inv h g).2 hg
  refine ⟨c.cont.comp (by fun_prop) fun g hg => m g hg, by simp [c.one], fun x hx y hy => ?_, fun v hv i hi hI => ?_⟩
  · rw [← c.mul _ (m x hx) _ (m y hy), conj_mul]
  · exact c.unr (a⁻¹ • v) (fun k => hv ⟨_, k, smul_inv_smul a v⟩) _ (m i hi) (QPlace.mem_I_smul.2 (by simpa [mul_assoc] using hI))

theorem isFinPl_smul (h : ∀ g, a * g * a⁻¹ ∈ G' ↔ g ∈ G) (k : IsFinitePlaceSet G S) : IsFinitePlaceSet G' (a • S) := by
  refine ⟨fun g hg v hv => ?_, k.finite.subset ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨_, k.stable _ ((field_inv h g).2 hg) w hw, by simp [smul_smul, mul_assoc]⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by simp⟩

theorem isModulus_smul (B : Base p) (ha : a ∉ B.E) (h : ∀ g, a * g * a⁻¹ ∈ G' ↔ g ∈ G)
    (k : B.IsModulus true G S (B.P true)) : B.IsModulus false G' (a • S) (B.P false) := by
  have e : a • B.P true = B.P false := B.smul_P (by simp [ha])
  have e' : a • B.P false = B.P true := B.smul_P (by simp [ha])
  refine ⟨isFinPl_smul h k.finS, e ▸ isFinPl_smul h k.finT, le_rfl, e ▸ Set.smul_set_mono k.sub, ?_⟩
  have := Set.smul_set_mono (a := a) k.ConjugatePlaces_subset
  simpa [Set.smul_set_sdiff, e, e'] using this

theorem le_E (B : Base p) (h : ∀ g, a * g * a⁻¹ ∈ G' ↔ g ∈ G) (le : G ≤ B.E) : G' ≤ B.E := by
  intro g hg
  have := (Subgroup.normal_of_index_eq_two B.index).conj_mem _ (le ((field_inv h g).2 hg)) a
  simpa [mul_assoc] using this

section
variable {π π' π₁ π₁' α α' : Form} {ι : ℂ →+* ℂ_[p]} {χ : GQ → ℂ_[p]}

theorem isPadicAvatar_conj_inv_of_isConj (c : α.IsConj a α') (h : α.IsPadicAvatar ι χ) :
    α'.IsPadicAvatar ι fun g => χ (a⁻¹ * g * a⁻¹⁻¹) := by
  refine ⟨(ArtinSoluble.X.D10.FactorInvariance.conj c).2.2.1.trans h.rank, by simpa [Set.smul_set_univ] using isChar_back c.field h.char, ?_⟩
  filter_upwards [PartialLFunctionIdentity.ae_smul (h.frob.and c.frob)] with v k φ f
  obtain ⟨x, y⟩ := k a⁻¹
  rw [smul_inv_smul] at y
  have := x _ (PartialLFunctionIdentity.frob_smul (field_inv c.field) f)
  rwa [Form.H, ← y] at this

theorem twist_back (c : π.IsConj a π') (c₁ : π₁.IsConj a π₁') (t : π.IsTwist ι χ π₁) :
    π'.IsTwist ι (fun g => χ (a⁻¹ * g * a⁻¹⁻¹)) π₁' := by
  have same {ρ ρ' σ σ' : Form} (e : ρ.IsConj a ρ') (d : σ.IsConj a σ') (q : ρ.G = σ.G) : ρ'.G = σ'.G := by
    ext g; rw [← field_inv e.field, ← field_inv d.field, q]
  refine ⟨same c₁ c t.field, ?_, ?_⟩
  · obtain ⟨α, eα, hα⟩ := t.alg
    obtain ⟨α', cα⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj α a
    exact ⟨α', same cα c eα, isPadicAvatar_conj_inv_of_isConj cα hα⟩
  · filter_upwards [PartialLFunctionIdentity.ae_smul (t.frob.and (c.frob.and c₁.frob))] with v k φ f
    obtain ⟨x, y, y₁⟩ := k a⁻¹
    rw [smul_inv_smul] at y y₁
    have := x _ (PartialLFunctionIdentity.frob_smul (field_inv c.field) f)
    rwa [Form.H, Form.H, ← y, ← y₁] at this

theorem isBracket_conj (h : ∀ g, a * g * a⁻¹ ∈ π'.G ↔ g ∈ π.G)
    (eu : ∀ v, π'.euler (π'.pl (a • v)) = π.euler (π.pl v)) (ga : ∀ v, π'.gamma (π'.pl (a • v)) = π.gamma (π.pl v))
    (F : ℂ → ℂ) : π'.IsBracket (a • S) (a • T) F ↔ π.IsBracket S T F := by
  have onto (π : Form) : Surjective π.pl := C.Zeta.place_surjective_of_field π.K
  have k (v w) : π'.pl (a • v) = π'.pl (a • w) ↔ π.pl v = π.pl w := by
    rw [PartialLFunctionIdentity.place_eq_iff_exists_smul₃, PartialLFunctionIdentity.place_eq_iff_exists_smul₃, (MulAut.conj a).surjective.exists]; simp [h, mul_smul]
  obtain ⟨e, he⟩ : ∃ e : _ ≃ _, ∀ v, e (π.pl v) = π'.pl (a • v) := by
    choose r hr using onto π
    exact ⟨.ofBijective (fun w => π'.pl (a • r w)) ⟨fun _ _ => by simp [k, hr],
      ((onto π').comp (MulAction.surjective a)).forall.2 fun v => ⟨π.pl v, (k _ _).2 (hr _)⟩⟩, fun v => (k _ _).2 (hr _)⟩
  have m : ∀ w, w ∉ π.pl '' S ↔ e w ∉ π'.pl '' (a • S) := (onto π).forall.2 fun v => by
    rw [← Set.image_smul, Set.image_image]; simp only [he, Set.mem_image, k]
  have f : ∀ w, π'.euler (e w) = π.euler w ∧ (LocalCorrespondence.lf (e w)).q = (LocalCorrespondence.lf w).q ∧ π'.gamma (e w) = π.gamma w :=
    (onto π).forall.2 fun v => by
      rw [he, eu, ga, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.resDeg_smul h]; simp
  have g (s : ℂ) : ∏ᶠ w ∈ π'.pl '' (a • T), (π'.gamma w s)⁻¹ = ∏ᶠ w ∈ π.pl '' T, (π.gamma w s)⁻¹ := by
    rw [show π'.pl '' (a • T) = e '' (π.pl '' T) by simp [← Set.image_smul, Set.image_image, he],
      finprod_mem_image e.injective.injOn]
    simp only [f]
  simp only [Form.IsBracket, g, ← (e.subtypeEquiv (q := (· ∉ π'.pl '' (a • S))) m).hasProd_iff, comp_def,
    Equiv.subtypeEquiv_apply, f]

theorem per_conj (h : ∀ g, a * g * a⁻¹ ∈ π'.G ↔ g ∈ π.G) (w : ∀ g, π'.wt g = π.wt (g * a)) {Φ Φ' : Set GQ}
    (hΦ : ∀ g, g ∈ Φ' ↔ g * a ∈ Φ) (inv : ∀ g, ∀ x ∈ π.G, (g * x ∈ Φ ↔ g ∈ Φ)) (Ω : ℂ_[p]) :
    π'.Per ι Φ' (fun _ => Ω) = π.Per ι Φ fun _ => Ω := by
  let e : GQ ⧸ π'.G ≃ GQ ⧸ π.G := Quotient.congr (.mulRight a) fun x y => by simp [QuotientGroup.leftRel_apply, ← h, mul_assoc]
  refine finprod_eq_of_bijective e e.bijective fun σ => ?_
  obtain ⟨x, hx⟩ : ∃ x ∈ π.G, (e σ).out = σ.out * a * x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul π'.G g
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul π.G (g * a)
    have ha : (e (g : GQ ⧸ π'.G)) = ((g * a : GQ) : GQ ⧸ π.G) := rfl
    rw [ha, hz, hu]
    refine ⟨(a⁻¹ * u * a⁻¹⁻¹)⁻¹ * z, mul_mem (inv_mem ((field_inv h _).2 u.2)) z.2, ?_⟩
    simp [mul_assoc]
  rw [hx.2, ← mul_assoc Qb.conj (σ.out * a), PartialLFunctionIdentity.wt_mul _ hx.1, PartialLFunctionIdentity.wt_mul _ hx.1, w, w, ← mul_assoc,
    finprod_eq_if, finprod_eq_if]
  simp only [inv _ _ hx.1, hΦ]

end

theorem conj_symm {π π' : Form} (c : π.IsConj a π') : π'.IsConj a⁻¹ π := by
  refine ⟨field_inv c.field, ?_⟩
  filter_upwards [PartialLFunctionIdentity.ae_smul c.frob] with v k
  simpa using (k a⁻¹).symm

theorem isKatz_back {B : Base p} (ha : a ∉ B.E) {star : Bool} {π π' : Form} (c : π.IsConj a π') (le : π.G ≤ B.E)
    {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (k : B.IsKatz (!star) π' (a • S) (B.P (!star)) θ) :
    B.IsKatz star π S (B.P star) (θ.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] fun g => a⁻¹ * g * a⁻¹⁻¹)) := by
  refine ⟨fun f hf r hr => ?_, fun χ π₁ hχ t hc => ?_⟩
  · exact k.bound _ (IsFn.conj (a := a⁻¹) (by rwa [inv_smul_smul]) fun g hg => (field_inv c.field g).2 hg) r
      fun g hg => hr _ ((field_inv c.field g).2 hg)
  · obtain ⟨π₁', c₁⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj π₁ a
    obtain ⟨-, w, -, loc⟩ := ArtinSoluble.X.D10.FactorInvariance.conj c₁
    have mul (x y : GQ) : x * y ∈ B.E ↔ (x ∈ B.E ↔ y ∈ B.E) := Subgroup.mul_mem_iff_of_index_two B.index
    have ty (g : GQ) : g ∈ B.type (!star) ↔ g * a ∈ B.type star := by cases star <;> simp [Base.type, mul, ha]
    have crit : π₁'.Critical (B.type (!star)) := fun g n hn => by rw [ty g]; exact hc _ n (w g ▸ hn)
    obtain ⟨b, v⟩ := k.val _ π₁' (isChar_back c.field hχ) (twist_back c c₁ t) crit
    have e : a • B.P star = B.P (!star) := B.smul_P (by cases star <;> simp [ha])
    have iff := isBracket_conj (S := S) (T := B.P star) c₁.field (fun u => (loc u).1) (fun u => (loc u).2.1)
    rw [e] at iff
    have bq : π₁'.bracket (a • S) (B.P (!star)) = π₁.bracket S (B.P star) :=
      congrArg Classical.epsilon (funext fun F => propext (iff F))
    refine ⟨bq ▸ (iff _).1 b, v.trans ?_⟩
    rw [Form.Val, Form.Val, bq, per_conj c₁.field w (Φ := B.type star) ty fun g x hx => ?_]
    have : x ∈ B.E := le (t.field ▸ hx)
    cases star <;> simp [Base.type, mul, this]

end ArtinAllFieldsLemmas.KatzRationalityApproximation
