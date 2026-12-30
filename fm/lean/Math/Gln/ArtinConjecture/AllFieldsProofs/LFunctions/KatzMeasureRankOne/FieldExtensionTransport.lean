import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PartialLFunctionProducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureFieldExtension
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Function Pointwise

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {B : Base p} {π π' π₂ π₂' : Form} {a : GQ} {S T : Set QPlace}
  {G G₂ : Subgroup GQ} {χ : GQ → ℂ_[p]} {X : Type}

def up (a : GQ) (f : GQ → X) : GQ → X := fun g => f (a * g * a⁻¹)

theorem field_symm (h : ∀ g, a * g * a⁻¹ ∈ G₂ ↔ g ∈ G) : ∀ g, a⁻¹ * g * a⁻¹⁻¹ ∈ G ↔ g ∈ G₂ := fun g => by
  rw [← h]; simp [mul_assoc]

theorem conj_symm (c : π.IsConj a π₂) : π₂.IsConj a⁻¹ π :=
  ⟨field_symm c.field, (PartialLFunctionIdentity.ae_smul c.frob).mono fun v h => by simpa using (h a⁻¹).symm⟩

theorem isFinPl_smul (h : ∀ g, a * g * a⁻¹ ∈ G₂ ↔ g ∈ G) (f : IsFinitePlaceSet G S) : IsFinitePlaceSet G₂ (a • S) := by
  refine ⟨fun g hg v hv => ?_, ?_⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem] at hv ⊢
    have := f.stable _ ((field_symm h g).2 hg) _ hv
    simpa [mul_smul] using this
  · refine f.finite.subset ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (QPlace.char_smul a v).symm⟩

theorem cont_up [TopologicalSpace X] {f : GQ → X} (h : ∀ g, a * g * a⁻¹ ∈ G₂ ↔ g ∈ G) (c : ContinuousOn f G₂) :
    ContinuousOn (up a f) G :=
  c.comp (by fun_prop : Continuous fun g : GQ => a * g * a⁻¹).continuousOn fun g m => (h g).2 m

theorem isFn_up [TopologicalSpace X] {f : GQ → X} (h : ∀ g, a * g * a⁻¹ ∈ G₂ ↔ g ∈ G) (c : IsFn G₂ (a • S) f) :
    IsFn G S (up a f) where
  cont := cont_up h c.cont
  comm g hg x hx y hy := by
    have := c.comm _ ((h g).2 hg) _ ((h x).2 hx) _ ((h y).2 hy)
    simpa [up, mul_assoc] using this
  unr v hv g hg i hi hI := by
    have := c.unr (a • v) (by simpa [Set.smul_mem_smul_set_iff] using hv) _ ((h g).2 hg) _ ((h i).2 hi)
      (by rw [QPlace.mem_I_smul]; simpa [mul_assoc] using hI)
    simpa [up, mul_assoc] using this

theorem isChar_up [TopologicalSpace X] [CommMonoid X] {f : GQ → X} (h : ∀ g, a * g * a⁻¹ ∈ G₂ ↔ g ∈ G)
    (c : IsChar G₂ (a • S) f) : IsChar G S (up a f) where
  cont := cont_up h c.cont
  one := by simp [up, c.one]
  mul x hx y hy := by simpa [up, mul_assoc] using c.mul _ ((h x).2 hx) _ ((h y).2 hy)
  unr v hv i hi hI := c.unr (a • v) (by simpa [Set.smul_mem_smul_set_iff] using hv) _ ((h i).2 hi)
      (by rw [QPlace.mem_I_smul]; simpa [mul_assoc] using hI)

theorem isPadicAvatar_up_of_isConj {α α₂ : Form} (c : α.IsConj a α₂) (av : α.IsPadicAvatar ι χ) : α₂.IsPadicAvatar ι (up a⁻¹ χ) := by
  refine ⟨(X.D10.FactorInvariance.conj c).2.2.1.trans av.rank, isChar_up (field_symm c.field) ?_, ?_⟩
  · simpa using av.char
  · filter_upwards [PartialLFunctionIdentity.ae_smul av.frob] with v h φ f
    have := h a⁻¹ _ (PartialLFunctionIdentity.frob_smul (field_symm c.field) f)
    rw [Form.H, ← (X.D10.FactorInvariance.conj c).2.2.2 (a⁻¹ • v) |>.1, smul_inv_smul] at this
    exact this

theorem twist_conj (t : π.IsTwist ι χ π') (c : π.IsConj a π₂) (c' : π'.IsConj a π₂') :
    π₂.IsTwist ι (up a⁻¹ χ) π₂' := by
  obtain ⟨α, eα, hα⟩ := t.alg
  obtain ⟨α₂, cα⟩ := X.D10.FactorInvariance.exists_conj α a
  have eq {H H' : Subgroup GQ} {J : Subgroup GQ} (h : ∀ g, a * g * a⁻¹ ∈ H ↔ g ∈ J) (h' : ∀ g, a * g * a⁻¹ ∈ H' ↔ g ∈ J) :
      H = H' := Subgroup.ext fun g => (field_symm h g).symm.trans (field_symm h' g)
  refine ⟨eq (t.field ▸ c'.field) c.field, ⟨α₂, eq (eα ▸ cα.field) c.field, isPadicAvatar_up_of_isConj cα hα⟩, ?_⟩
  filter_upwards [PartialLFunctionIdentity.ae_smul t.frob] with v h φ f
  have := h a⁻¹ _ (PartialLFunctionIdentity.frob_smul (field_symm c.field) f)
  rw [Form.H, Form.H, ← (X.D10.FactorInvariance.conj c).2.2.2 (a⁻¹ • v) |>.1, ← (X.D10.FactorInvariance.conj c').2.2.2 (a⁻¹ • v) |>.1,
    smul_inv_smul] at this
  exact this

theorem isBracket_conj (c : π.IsConj a π₂) (S T : Set QPlace) : π₂.IsBracket (a • S) (a • T) = π.IsBracket S T := by
  have h := c.field
  have eu := fun v => ((X.D10.FactorInvariance.conj c).2.2.2 v).1
  have ga := fun v => ((X.D10.FactorInvariance.conj c).2.2.2 v).2.1
  have onto (π : Form) : Surjective π.pl := C.Zeta.place_surjective_of_field π.K
  have k (v w) : π₂.pl (a • v) = π₂.pl (a • w) ↔ π.pl v = π.pl w := by
    rw [PartialLFunctionIdentity.place_eq_iff_exists_smul₃, PartialLFunctionIdentity.place_eq_iff_exists_smul₃, (MulAut.conj a).surjective.exists]; simp [h, mul_smul]
  obtain ⟨e, he⟩ : ∃ e : _ ≃ _, ∀ v, e (π.pl v) = π₂.pl (a • v) := by
    choose r hr using onto π
    exact ⟨.ofBijective (fun w => π₂.pl (a • r w)) ⟨fun _ _ => by simp [k, hr],
      ((onto π₂).comp (MulAction.surjective a)).forall.2 fun v => ⟨π.pl v, (k _ _).2 (hr _)⟩⟩, fun v => (k _ _).2 (hr _)⟩
  have im (U : Set QPlace) : π₂.pl '' (a • U) = e '' (π.pl '' U) := by
    rw [← Set.image_smul, Set.image_image, Set.image_image]; simp only [he]
  have m : ∀ w, w ∉ π.pl '' S ↔ e w ∉ π₂.pl '' (a • S) := fun w => by rw [im, e.injective.mem_set_image]
  have f : ∀ w, π₂.euler (e w) = π.euler w ∧ π₂.gamma (e w) = π.gamma w ∧ (LocalCorrespondence.lf (e w)).q = (LocalCorrespondence.lf w).q :=
    (onto π).forall.2 fun v => by rw [he, eu, ga, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, PartialLFunctionIdentity.resDeg_smul h]; simp
  refine funext fun F => ?_
  have g (s : ℂ) : ∏ᶠ w ∈ π₂.pl '' (a • T), (π₂.gamma w s)⁻¹ = ∏ᶠ w ∈ π.pl '' T, (π.gamma w s)⁻¹ := by
    rw [im, finprod_mem_image e.injective.injOn]; simp only [f]
  simp only [Form.IsBracket, g, ← (e.subtypeEquiv (q := (· ∉ π₂.pl '' (a • S))) m).hasProd_iff, comp_def,
    Equiv.subtypeEquiv_apply, f]

theorem mem_E_mul (ha : a ∉ B.E) (g : GQ) : g * a ∈ B.E ↔ g ∉ B.E := by
  have := Subgroup.mul_mem_iff_of_index_two B.index (a := g) (b := a)
  simp only [OpenSubgroup.mem_toSubgroup] at this
  tauto

theorem mem_type_mul (ha : a ∉ B.E) (s : Bool) (g : GQ) : g * a ∈ B.type s ↔ g ∈ B.type (!s) := by
  cases s <;> simp [Base.type, mem_E_mul ha]

theorem P_smul (ha : a ∉ B.E) (s : Bool) : a • B.P s = B.P (!s) := by
  have ha' : a⁻¹ ∉ B.E := fun h => ha (inv_mem_iff.1 h)
  ext v
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g * a⁻¹, (mem_type_mul ha' _ g).2 (by simpa using hg), fun x => ?_⟩
    have := h (a⁻¹ • x)
    rw [QPlace.smul_ideal, Ideal.smul_mem_pointwise_smul_iff] at this
    exact this
  · rintro ⟨g, hg, h⟩
    refine ⟨g * a, (mem_type_mul ha _ g).2 hg, fun x => ?_⟩
    have := h (a • x)
    rw [QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact this

theorem isModulus_smul {s : Bool} (h : ∀ g, a * g * a⁻¹ ∈ G₂ ↔ g ∈ G) (ha : a ∉ B.E) (m : B.IsModulus s G S T) :
    B.IsModulus (!s) G₂ (a • S) (a • T) :=
  ⟨isFinPl_smul h m.finS, isFinPl_smul h m.finT, P_smul ha s ▸ Set.smul_set_mono m.P_sub,
    Set.smul_set_mono m.sub, by
      rw [← Set.smul_set_sdiff, ← P_smul ha]; exact Set.smul_set_mono m.ConjugatePlaces_subset⟩

theorem le_E (le : G ≤ B.E) (h : ∀ g, a * g * a⁻¹ ∈ G₂ ↔ g ∈ G) : G₂ ≤ B.E := fun g hg => by
  have hn : B.E.toSubgroup.Normal := Subgroup.normal_of_index_eq_two B.index
  have := hn.conj_mem _ (le ((field_symm h g).2 hg)) a
  simpa [mul_assoc] using this

theorem per_conj (c : π.IsConj a π₂) (le : π.G ≤ B.E) (ha : a ∉ B.E) (s : Bool) :
    π₂.Per B.ι (B.type (!s)) (fun _ => B.Ω) = π.Per B.ι (B.type s) (fun _ => B.Ω) := by
  have h := c.field
  have w := (X.D10.FactorInvariance.conj c).2.1
  have out (τ : Form) (x g : GQ) : τ.wt (x * (g : GQ ⧸ τ.G).out) = τ.wt (x * g) :=
    (QuotientGroup.mk_out_eq_mul τ.G g).elim fun b e => by rw [e, ← mul_assoc, PartialLFunctionIdentity.wt_mul _ b.2]
  have ty (τ : Form) (l : τ.G ≤ B.E) (t : Bool) (g : GQ) : (g : GQ ⧸ τ.G).out ∈ B.type t ↔ g ∈ B.type t :=
    (QuotientGroup.mk_out_eq_mul τ.G g).elim fun b e => by
      rw [e]
      show (g * b.1 ∈ B.E ↔ _) ↔ _
      exact iff_congr (mul_mem_cancel_right (H := B.E.toSubgroup) (l b.2)) .rfl
  classical
  let e : GQ ⧸ π₂.G ≃ GQ ⧸ π.G := Quotient.congr (.mulRight a) fun x y => by
    simp [QuotientGroup.leftRel_apply, ← h, mul_assoc]
  refine finprod_eq_of_bijective e e.bijective (QuotientGroup.mk_surjective.forall.2 fun g => ?_)
  rw [finprod_eq_if, finprod_eq_if, show e (g : GQ ⧸ π₂.G) = ((g * a : GQ) : GQ ⧸ π.G) from rfl]
  simp only [out, PartialLFunctionIdentity.wt_out]
  simp only [ty π le, ty π₂ (le_E le h), w, mem_type_mul ha, mul_assoc]

theorem critical_conj (c : π.IsConj a π₂) (ha : a ∉ B.E) (s : Bool) (cr : π.Critical (B.type s)) :
    π₂.Critical (B.type (!s)) := fun g k hk => by
  rw [(X.D10.FactorInvariance.conj c).2.1] at hk
  rw [cr _ k hk, mem_type_mul ha]

theorem isKatz_conj {s : Bool} (c : π.IsConj a π₂) (ha : a ∉ B.E) (le : π.G ≤ B.E)
    {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (k : B.IsKatz s π S T θ) :
    B.IsKatz (!s) π₂ (a • S) (a • T) (θ.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] fun g => a * g * a⁻¹)) where
  bound f hf r hr := k.bound _ (isFn_up c.field hf) r fun g m => hr _ ((c.field g).2 m)
  val χ π₂' hχ t cr := by
    obtain ⟨π', c'⟩ := X.D10.FactorInvariance.exists_conj π₂' a⁻¹
    have t' := twist_conj t (conj_symm c) c'
    rw [inv_inv] at t'
    have cr' := critical_conj c' (fun h => ha (inv_mem_iff.1 h)) (!s) cr
    rw [Bool.not_not] at cr'
    obtain ⟨b, v⟩ := k.val _ π' (isChar_up c.field hχ) t' cr'
    have c'' := conj_symm c'
    rw [inv_inv] at c''
    have e := isBracket_conj c'' S T
    refine ⟨?_, ?_⟩
    · rw [Form.bracket, e]; exact b
    · show θ (up a χ) = _
      rw [v, Form.Val, Form.Val, per_conj c'' (t'.field ▸ le) ha, Form.bracket, Form.bracket, e]

end ArtinAllFieldsLemmas.KatzMeasureFieldExtension
