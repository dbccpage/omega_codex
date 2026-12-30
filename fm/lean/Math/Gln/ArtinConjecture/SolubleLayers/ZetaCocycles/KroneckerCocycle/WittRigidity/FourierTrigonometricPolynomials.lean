import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.Congruences
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
noncomputable section
open Filter Topology
namespace ArtinSoluble.Z.K.WittRigidity
variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B] {R : Subring ℂ_[p]}
  {φ ψ : A → ℂ_[p]} {x ϖ : ℂ_[p]}

theorem root_mem_witt {m : ℕ} (hm : ¬ p ∣ m) (h : x ^ m = 1) : x ∈ Witt p :=
  subset_closure (Subring.subset_closure ⟨m, hm, h⟩)

theorem Per.mem_witt (h : Per p x) : x ∈ Witt p := by
  obtain rfl | ⟨m, hm, h⟩ := h.cases
  exacts [zero_mem _, root_mem_witt hm h]

theorem witt_le (h : x ∈ Witt p) : ‖x‖ ≤ 1 := wittSubring_le_integers h

theorem witt_closed : IsClosed (Witt p : Set ℂ_[p]) := WittSubring.isClosed

theorem witt_div (h : x ∈ Witt p) (l : ‖x‖ < 1) : (p : ℂ_[p])⁻¹ * x ∈ Witt p := by
  obtain ⟨y, e⟩ := (WittSubring.dvd_iff (x := ⟨x, h⟩)).2 l
  rw [show x = p * y.1 from congrArg Subtype.val e, inv_mul_cancel_left₀ (NeZero.ne _)]; exact y.2

theorem witt_le_p (h : x ∈ Witt p) (l : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : ℂ_[p])‖ :=
  WittSubring.norm_le_of_dvd ((WittSubring.dvd_iff (x := ⟨x, h⟩)).2 l)

theorem witt_inv {m : ℕ} (h : ¬ p ∣ m) : (m : ℂ_[p])⁻¹ ∈ Witt p := by
  obtain ⟨y, e⟩ := (WittSubring.isUnit (p := p) (x := m) (by
    rwa [WittSubring.dvd_iff, Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_lt_one_iff])).exists_right_inv
  rw [inv_eq_of_mul_eq_one_right (a := (m : ℂ_[p])) (congrArg Subtype.val e)]; exact y.2

theorem witt_map (s : ℂ_[p] ≃+* ℂ_[p]) (hs : ∀ x, ‖s x‖ = ‖x‖) (h : x ∈ Witt p) : s x ∈ Witt p := by
  refine Subring.topologicalClosure_minimal _ (t := (Witt p).comap s.toRingHom) (Subring.closure_le.2 ?_)
    (witt_closed.preimage (AddMonoidHomClass.isometry_of_norm s hs).continuous) h
  rintro z ⟨m, hm, h⟩
  exact root_mem_witt hm (by rw [← map_pow, h, map_one])

variable (A R) in
def mons : Submonoid (A → ℂ_[p]) where
  carrier := {f | ∃ c ∈ R, ∃ χ : AddChar A ℂ_[p], (∀ t, IsOfFinOrder (χ t)) ∧ f = c • ⇑χ}
  one_mem' := ⟨1, one_mem _, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, χ, h, rfl⟩ ⟨d, hd, η, k, rfl⟩
    exact ⟨c * d, mul_mem hc hd, χ * η, fun t => (h t).mul (k t), funext fun t => mul_mul_mul_comm c (χ t) d (η t)⟩

variable (A R) in
def Four : Subring (A → ℂ_[p]) := .closure (mons A R)

@[elab_as_elim] theorem four_ind {P : (A → ℂ_[p]) → Prop} (h : φ ∈ Four A R)
    (mon : ∀ c ∈ R, ∀ χ : AddChar A ℂ_[p], (∀ t, IsOfFinOrder (χ t)) → P (c • ⇑χ)) (add : ∀ φ ψ, P φ → P ψ → P (φ + ψ)) : P φ := by
  rw [Four, Subring.mem_closure_iff, Submonoid.closure_eq] at h
  induction h using AddSubgroup.closure_induction'' with
  | mem x h => obtain ⟨c, hc, χ, h, rfl⟩ := h; exact mon c hc χ h
  | neg_mem x h => obtain ⟨c, hc, χ, h, rfl⟩ := h; simpa using mon _ (neg_mem hc) χ h
  | zero => simpa using mon 0 (zero_mem _) 1 (by simp)
  | add _ _ _ _ a b => exact add _ _ a b

theorem four_comp (h : φ ∈ Four A R) (f : B →+ A) : φ ∘ f ∈ Four B R :=
  four_ind h (fun c hc χ h => Subring.subset_closure ⟨c, hc, χ.compAddMonoidHom f, fun _ => h _, rfl⟩) fun _ _ => add_mem

theorem four_const (h : x ∈ R) : (fun _ => x) ∈ Four A R := Subring.subset_closure ⟨x, h, 1, by simp, by ext; simp⟩

theorem four_zero (h : φ ∈ Four A R) : φ 0 ∈ R := four_ind h (fun c hc χ _ => by simpa) fun _ _ => add_mem

theorem four_le (h : φ ∈ Four A (PadicComplexIntegers₂ p)) (t : A) : ‖φ t‖ ≤ 1 :=
  four_ind h (fun c hc χ h => by simpa [(h t).norm_eq_one] using mem_padicComplexIntegers_iff₂.1 hc) fun _ _ => padicComplex_norm_add_le₄

theorem char_indep (F : Type) [Field F] : LinearIndependent F fun η : AddChar A F => ⇑η := by
  have := ((linearIndependent_monoidHom (Multiplicative A) F).comp _ AddChar.toMonoidHomEquiv.injective).map'
    (LinearEquiv.funCongrLeft F F (Multiplicative.ofAdd (α := A))).toLinearMap (LinearEquiv.ker _)
  exact this

open Classical in
theorem exists_coef (χ : AddChar A ℂ_[p]) :
    ∃ l : (A → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ η : AddChar A ℂ_[p], l η = if η = χ then 1 else 0 := by
  have : LinearIndependent ℂ_[p] fun η : AddChar A ℂ_[p] => ⇑η :=
    char_indep _
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.1 this)
  refine ⟨Finsupp.lapply χ ∘ₗ g, fun η => ?_⟩
  have : g η = .single η 1 := by simpa using LinearMap.congr_fun hg (.single η 1)
  simp [this, Finsupp.single_apply]

def coef (χ : AddChar A ℂ_[p]) : (A → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := (exists_coef χ).choose

open Classical in
theorem coef_char (χ η : AddChar A ℂ_[p]) : coef χ η = if η = χ then 1 else 0 := (exists_coef χ).choose_spec η

theorem coef_mem (h : φ ∈ Four A R) (χ : AddChar A ℂ_[p]) : coef χ φ ∈ R :=
  four_ind h (fun c hc η _ => by rw [map_smul, coef_char]; split_ifs <;> simp [hc]) fun _ _ a b => by
    rw [map_add]; exact add_mem a b

theorem coef_translate (h : φ ∈ Four A R) (χ : AddChar A ℂ_[p]) (s : A) : coef χ (fun t => φ (s + t)) = χ s * coef χ φ := by
  refine four_ind h (fun c _ η _ => ?_) fun _ _ a b => by rw [map_add, mul_add, ← a, ← b, ← map_add]; rfl
  rw [show (fun t => (c • ⇑η) (s + t)) = (c * η s) • ⇑η by ext; simp [AddChar.map_add_eq_mul, mul_assoc],
    map_smul, map_smul, coef_char]
  split_ifs with h <;> simp [h, mul_comm]

theorem char_order [Finite A] {M : Type} [Monoid M] (χ : AddChar A M) (t : A) : IsOfFinOrder (χ t) :=
  χ.toMonoidHom.isOfFinOrder (isOfFinOrder_of_finite (Multiplicative.ofAdd t))

theorem inversion [Fintype A] (ι : ℂ →+* ℂ_[p]) (φ : A → ℂ_[p]) :
    φ = ∑ χ : AddChar A ℂ, ((∑ s, ι (χ s) * φ s) / Fintype.card A) • ⇑(ι.toMonoidHom.compAddChar χ⁻¹) := by
  classical
  ext t
  trans ∑ s, ι (∑ χ : AddChar A ℂ, χ (s + -t)) * φ s / Fintype.card A
  · simp [AddChar.sum_apply_eq_ite, add_neg_eq_zero, apply_ite ι, ite_div]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_mul, Finset.sum_div, AddChar.map_add_eq_mul, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun s _ => ?_
  show _ = _ * ι (χ (-t))
  ring

theorem four_of_sum [Fintype A] (ι : ℂ →+* ℂ_[p]) (h : ∀ χ : AddChar A ℂ, (∑ s, ι (χ s) * φ s) / Fintype.card A ∈ R) :
    φ ∈ Four A R := by
  rw [inversion ι φ]
  exact sum_mem fun χ _ => Subring.subset_closure ⟨_, h χ, _, char_order _, rfl⟩

def HasWittCoeffsMod (ϖ : ℂ_[p]) (φ : A → ℂ_[p]) : Prop := ∃ a ∈ Four A (Witt p), ∃ b ∈ Four A (PadicComplexIntegers₂ p), φ = a + ϖ • b

theorem hasWittCoeffsMod_of_character_sum [Fintype A] (ι : ℂ →+* ℂ_[p]) (ne : ϖ ≠ 0)
    (h : ∀ χ : AddChar A ℂ, ∃ w ∈ Witt p, ‖(∑ s, ι (χ s) * φ s) / Fintype.card A - w‖ ≤ ‖ϖ‖) : HasWittCoeffsMod ϖ φ := by
  choose w hw h using h
  have h (χ) := mem_padicComplexIntegers_iff₂.2 ((norm_div _ _).trans_le (div_le_one_of_le₀ (h χ) (norm_nonneg _)))
  refine ⟨_, sum_mem (t := .univ) fun χ _ => Subring.subset_closure ⟨_, hw χ, ι.toMonoidHom.compAddChar χ⁻¹, char_order _, rfl⟩,
    _, sum_mem (t := .univ) fun χ _ => Subring.subset_closure ⟨_, h χ, ι.toMonoidHom.compAddChar χ⁻¹, char_order _, rfl⟩,
    (inversion ι φ).trans ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul, mul_div_cancel₀ _ ne, add_sub_cancel]

theorem HasWittCoeffsMod.comp (h : HasWittCoeffsMod ϖ φ) (f : B →+ A) : HasWittCoeffsMod ϖ (φ ∘ f) :=
  let ⟨_, ha, _, hb, e⟩ := h; ⟨_, four_comp ha f, _, four_comp hb f, congrArg (· ∘ f) e⟩

theorem HasWittCoeffsMod.pow (h : HasWittCoeffsMod ϖ φ) (s : Small ϖ) (r : ℕ) : HasWittCoeffsMod (ϖ ^ (r + 1)) (φ ^ p ^ r) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  let w : Four A (PadicComplexIntegers₂ p) := ⟨_, four_const (mem_padicComplexIntegers_iff₂.2 s.lt.le)⟩
  let a' : Four A (PadicComplexIntegers₂ p) := ⟨a, four_ind ha (fun c hc χ h => Subring.subset_closure ⟨c, witt_le hc, χ, h, rfl⟩) fun _ _ => add_mem⟩
  obtain ⟨c, e⟩ := dvd_pow_sub (p := p) (w := w) (a := a' + w * ⟨b, hb⟩) (b := a')
    ⟨⟨_, four_const s.div⟩, Subtype.ext (funext fun _ => (mul_div_cancel₀ _ s.ne).symm)⟩ (by simp) r
  exact ⟨a ^ p ^ r, pow_mem ha _, c, c.2, congrArg Subtype.val (eq_add_of_sub_eq' e)⟩

theorem HasWittCoeffsMod.coef (h : HasWittCoeffsMod ϖ φ) (χ : AddChar A ℂ_[p]) : ∃ w ∈ Witt p, ‖coef χ φ - w‖ ≤ ‖ϖ‖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨_, coef_mem ha χ, by simpa using mul_le_of_le_one_right (norm_nonneg ϖ) (mem_padicComplexIntegers_iff₂.1 (coef_mem hb χ))⟩

theorem HasWittCoeffsMod.near (h : HasWittCoeffsMod ϖ φ) : ∃ a ∈ Four A (Witt p), ∀ t, ‖φ t - a t‖ ≤ ‖ϖ‖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, ha, fun t => by simpa using mul_le_of_le_one_right (norm_nonneg ϖ) (four_le hb t)⟩

end ArtinSoluble.Z.K.WittRigidity
