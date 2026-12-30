import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PartialLFunctionProducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureTransportAtP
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

theorem isPadicAvatar_conj_inv_inv (c : α.IsConj a α') (h : α.IsPadicAvatar ι χ) :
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
    exact ⟨α', same cα c eα, isPadicAvatar_conj_inv_inv cα hα⟩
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

theorem transport (B : Base p) {π π' : Form} (c : π.IsConj a π') (ha : a ∉ B.E) (hle : π.G ≤ B.E) (S : Set QPlace) :
    (π'.Critical (B.type false) ↔ π.Critical (B.type true)) ∧
    (∀ F, π'.IsBracket (a • S) (B.P false) F ↔ π.IsBracket S (B.P true) F) ∧
    π'.Val B.ι (B.type false) (fun _ => B.Ω) (a • S) (B.P false) =
      π.Val B.ι (B.type true) (fun _ => B.Ω) S (B.P true) := by
  obtain ⟨-, w, -, loc⟩ := ArtinSoluble.X.D10.FactorInvariance.conj c
  have mul (x y : GQ) : x * y ∈ B.E ↔ (x ∈ B.E ↔ y ∈ B.E) := Subgroup.mul_mem_iff_of_index_two B.index
  have ty (g : GQ) : g ∈ B.type false ↔ g * a ∈ B.type true := by simp [Base.type, mul, ha]
  have e : a • B.P true = B.P false := B.smul_P (by simp [ha])
  have iff := isBracket_conj (S := S) (T := B.P true) c.field (fun u => (loc u).1) (fun u => (loc u).2.1)
  rw [e] at iff
  refine ⟨⟨fun k g n hn => ?_, fun k g n hn => ?_⟩, iff, ?_⟩
  · have := k (g * a⁻¹) n
    simpa [ty, w, mul_assoc] using this (by simpa [w, mul_assoc] using hn)
  · rw [ty g]; exact k _ n (w g ▸ hn)
  · have bq : π'.bracket (a • S) (B.P false) = π.bracket S (B.P true) :=
      congrArg Classical.epsilon (funext fun F => propext (iff F))
    rw [Form.Val, Form.Val, bq, per_conj c.field w (Φ := B.type true) ty fun g x hx => ?_]
    have : x ∈ B.E := hle hx
    simp [Base.type, mul, this]

theorem of_isKatzAtPrimesOverP (hF : ArtinAllFieldsProofs.C.KatzMeasureRankOne.IsKatzAtPrimesOverP) : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzPT := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzPT
  intro p _ B hs hZ hL hTr hAv hDv _ π S hN hle hmod
  have ha : Qb.conj ∉ B.E := B.imaginary
  generalize Qb.conj = a at ha
  obtain ⟨π', c⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj π a
  have k₀ := hF B hs hZ hL hTr hAv hDv π' (a • S) ((ArtinSoluble.X.D10.FactorInvariance.conj c).2.2.1.trans hN) (le_E B c.field hle)
    (isModulus_smul B ha c.field hmod)
  refine Classical.epsilon_spec (p := B.IsKatz true π S (B.P true))
    ⟨(B.katzThetaMeasure false π' (a • S) (B.P false)).comp (LinearMap.funLeft ℂ_[p] ℂ_[p] fun g => a⁻¹ * g * a⁻¹⁻¹), ?_, ?_⟩
  · intro f hf r hr
    exact k₀.bound _ (IsFn.conj (a := a⁻¹) (by rwa [inv_smul_smul]) fun g hg => (field_inv c.field g).2 hg) r
      fun g hg => hr _ ((field_inv c.field g).2 hg)
  · intro χ π₁ hχ t hc
    obtain ⟨π₁', c₁⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj π₁ a
    obtain ⟨crit, iff, val⟩ := transport B c₁ ha (t.field ▸ hle) S
    obtain ⟨b, v⟩ := k₀.val _ π₁' (isChar_back c.field hχ) (twist_back c c₁ t) (crit.2 hc)
    have bq : π₁'.bracket (a • S) (B.P false) = π₁.bracket S (B.P true) :=
      congrArg Classical.epsilon (funext fun F => propext (iff F))
    exact ⟨bq ▸ (iff _).1 b, v.trans val⟩

end ArtinAllFieldsLemmas.KatzMeasureTransportAtP
