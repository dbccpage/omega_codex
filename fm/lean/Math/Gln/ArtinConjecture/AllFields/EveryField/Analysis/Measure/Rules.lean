import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Transposition
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.WeakLimits
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open _root_.ArtinAllFields.EF.Op (IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} {f g : GL (Fin N) K → E.𝔸 Λ} {φ : GL (Fin N) K → Λ}

theorem isInt_mu (α : Pole p (F.Idx N)) : MeasureScalarRules.IsInt (E.𝕀 Λ) (EF.Op.meas F s S Λ α) (mu F s S Λ · α) :=
  ⟨(EF.Op.isMeas F s N S Λ).dist α, fun h e => EF.Op.mk_mu F s S Λ h e α⟩
theorem MeasureScalarRules.cont_algebraMap (hf : IsCont (IsLocalRing.maximalIdeal Λ) φ) : IsCont (E.𝕀 Λ) (algebraMap Λ (E.𝔸 Λ) ∘ φ) :=
  cont_map hf _ fun _ m => Ideal.mem_map_of_mem (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) (E.algebraMap_mem_I m)
theorem MeasureScalarRules.of_near {P : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, P χ) : ∀ᶠ y in farOn C 𝔈 S s b, P y.2 := (S.of_near h).filter_mono inf_le_left

theorem mu_add (hf : IsCont (E.𝕀 Λ) f) (hg : IsCont (E.𝕀 Λ) g) : mu F s S Λ (f + g) = mu F s S Λ f + mu F s S Λ g := funext fun α => (isInt_mu α).add hf hg
theorem mu_smul (hf : IsCont (E.𝕀 Λ) f) (a : E.𝔸 Λ) : mu F s S Λ (a • f) = a • mu F s S Λ f := funext fun α => (isInt_mu α).smul hf a
theorem mu_mem (hf : IsCont (E.𝕀 Λ) f) {I : Ideal (E.𝔸 Λ)} (h : ∀ x, f x ∈ I) (α) : mu F s S Λ f α ∈ I := (isInt_mu α).mem hf h
theorem mu_unit (hf : IsCont (IsLocalRing.maximalIdeal Λ) φ) (le : φ.support ⊆ Vec.cpt K N) {x} (h : IsUnit (φ x)) :
    ∃ α, IsUnit (mu F s S Λ (algebraMap Λ _ ∘ φ) α) := EF.Op.mu_unit F s S Λ hf le h
theorem mu_translate (hf : IsCont (E.𝕀 Λ) f) (g h : GL (Fin N) K) (β) : HasAdicSumModPowers (fun α => algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 h.1) α β) • mu F s S Λ f α)
    (E.univ Λ (S.π (g * h).det)⁻¹ * mu F s S Λ (fun x => f (g * x * h)) β) := EF.Op.mu_act F s S Λ hf g h β
theorem mu_transpose (hf : IsCont (E.𝕀 Λ) f) (α) : mu F s S Λ (fun x => f (idOrInverseTranspose false x⁻¹)) α = mu F s S Λ f (subPole (Prod.map id .swap) α) := 
  EF.Op.mu_transpose F s S Λ hf (fun _ _ e => congrArg f (Units.ext e)) α
theorem tt_transpose {h c} {f : GL (Fin N) K → A} (hf : Under (doms N K s h) c f) (α) :
    tt F s (fun x => f (idOrInverseTranspose false x⁻¹)) α = tt F s f (subPole (Prod.map id .swap) α) := MeasureTranspose.tt_tr F hf α

def IsWeakAdicLimit {κ : Type} (L : Filter κ) (y : κ → E.𝔸 Λ) (x : E.𝔸 Λ) : Prop :=
  ∀ e j : ℕ, ∀ᶠ i in L, ∃ a, x - y i - algebraMap _ _ (E.T Λ ^ j * a) ∈ E.𝕀 Λ ^ e

theorem IsWeakAdicLimit.isOver {κ : Type} {L : Filter κ} [L.NeBot] {y} {x : E.𝔸 Λ} (h : IsWeakAdicLimit L y x) {r} (k : ∀ᶠ i in L, (y i).Over r r) : x.Over r r := by
  refine .of_approx fun e => ?_
  obtain ⟨i, o, a, ha⟩ := (k.and (h e 0)).exists
  rw [sub_sub] at ha
  exact ⟨_, o.add (Bdry.over_algebraMap _), ha⟩
variable (E C) in
theorem tendsto_val_of_isWeakAdicLimit (hι : IsPoint ι) (r : ℕ) : ∀ᶠ χ in E.near C, ∀ (κ : Type) (L : Filter κ) y (x : E.𝔸 Λ), IsWeakAdicLimit L y x → (∀ᶠ i in L, (y i).Over r r) →
    Tendsto (fun i => E.val ι (y i) χ) L (𝓝 (E.val ι x χ)) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  filter_upwards [E.eventually_conv hι r] with χ hχ κ L y x h k
  rcases L.eq_or_neBot with rfl | _
  · exact tendsto_bot
  · exact MeasureScalarRules.tendsto_val hχ (h.isOver k) k fun j => h j j

theorem IsScal.mono (h : IsScal C F S s b ι l c φ) {b'} (e : b ≤ b') : IsScal C F S s b' ι l c φ := 
  ⟨h.1, h.2, h.3.filter_mono <| inf_le_inf_left _ <| principal_mono.2 fun _ k => by exact ⟨k.1, fun σ m => e.trans (k.2 σ m)⟩⟩
theorem IsScal.iff (h : IsScal C F S s b ι l c φ) (hι : IsPoint ι) (hu : ∃ α, IsUnit (mu F s S Λ (algebraMap Λ _ ∘ φ) α)) {l' c'} :
    IsScal C F S s b ι l' c' φ ↔ ∃ v, IsUnit v ∧ v.IsOver ∧ l' = v * l ∧ ∀ᶠ y in farOn C 𝔈 S s b, c y.1 = c' y.1 * E.val ι v y.2 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨r, o⟩ := h.isOver
  constructor
  · intro k
    obtain ⟨v, rfl⟩ := dvd_iff_exists_eq_mul_left.1 (h.unit.dvd (a := l'))
    obtain ⟨α, u⟩ := hu
    obtain ⟨r', o'⟩ := k.isOver
    obtain ⟨w, hw⟩ := (h.unit.mul u).exists_right_inv
    have ow := (o α).isOver.of_mul_eq_one hw
    have e : v * l * mu F s S Λ (algebraMap Λ _ ∘ φ) α * w = v := by rw [mul_assoc v, mul_assoc v, hw, mul_one]
    have ov := (o' α).isOver.mul ow
    rw [e] at ov
    refine ⟨v, isUnit_of_mul_isUnit_left k.unit, ov, rfl, ?_⟩
    filter_upwards [h.value, k.value, MeasureScalarRules.of_near ((E.val_one hι).and ((E.val_mul hι (o α).isOver ow).and (E.val_mul hι (o' α).isOver ow)))] with y a a' ⟨e₀, e₁, e₂⟩
    rw [e] at e₂
    rw [e₂, ← mul_assoc, ← a'.2, a.2, mul_assoc, ← e₁, hw, e₀, mul_one]
  · rintro ⟨v, u, ov, rfl, e⟩
    obtain ⟨n, ov, le⟩ := (ov.eventually.and (eventually_ge_atTop r)).exists
    refine ⟨u.mul h.unit, ⟨n + n, fun α => ?_⟩, ?_⟩
    · rw [mul_assoc]; exact (ov.mul ((o α).mono le le)).mono le_add_self le_rfl
    filter_upwards [h.value, e, MeasureScalarRules.of_near (E.eventually_conv hι n)] with y a e k
    rw [e] at a
    refine ⟨isUnit_of_mul_isUnit_left a.1, fun α => ?_⟩
    rw [a.2, mul_assoc, mul_assoc]
    exact congrArg _ (k.val_mul ov ((o α).mono le le)).symm

variable {G' Λ' A' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'}
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (IsLocalRing.maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ']
  [NormedCommRing A'] [NormedAlgebra C A'] [NormedAlgebra ℂ_[p] A'] [IsScalarTower ℂ_[p] C A'] [CompleteSpace A'] [IsUltrametricDist A']
  {π : G →ₜ* G'} (hπ : E.IsHom E' π) (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → π (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j]
  (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
include e hj

theorem map_mu (hf : IsCont (E.𝕀 Λ) f) (le : f.support ⊆ Vec.cpt K N) (α) : Edge.map hπ j (mu F s S Λ f α) = mu F s S' Λ' (Edge.map hπ j ∘ f) α := 
  (isInt_mu α).map hf (isInt_mu α) _ (fun _ => (Edge.extends_map j hπ).mem) fun _ k =>
    EF.Op.meas_map F s S Λ S' hπ j e hj (fun _ m => e _ (le (k m)).2) α

theorem IsScal.map (h : IsScal C F S s b ι l c φ) (hf : IsCont (IsLocalRing.maximalIdeal Λ) φ) (le : φ.support ⊆ Vec.cpt K N)
    (dom : ∃ h c, Under (doms N K s h) c fun x => (algHom (fun _ => b) x.det : ℂ_[p])⁻¹ • ι (φ x))
    (hι : IsPoint ι) {ι' : Λ' →+* A'} (hι' : IsPoint ι') (r : A →A[C] A') (hr : ∀ a, r (ι a) = ι' (j a)) :
    IsScal C F S' s b ι' (Edge.map hπ j l) (r ∘ c) (j ∘ φ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨n, o⟩ := h.isOver
  have key α : Edge.map hπ j l * mu F s S' Λ' (algebraMap Λ' _ ∘ j ∘ φ) α = Edge.map hπ j (l * mu F s S Λ (algebraMap Λ _ ∘ φ) α) := by
    rw [map_mul, map_mu hπ e j hj (MeasureScalarRules.cont_algebraMap hf) ((Function.support_comp_subset (map_zero _) _).trans le)]
    refine congrArg (_ * mu F s S' Λ' · α) (funext fun x => ?_)
    simp only [Function.comp, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), Edge.map_algebraMap]
    simp [← IsScalarTower.algebraMap_apply]
  have t : Tendsto (fun y : Vec.Pt K × Chars G' C => (y.1, y.2.comp π)) (farOn C 𝔈 S' s b) (farOn C 𝔈 S s b) := by
    refine .inf (.inf (tendsto_id.prodMap (hπ.tendsto C)) (tendsto_principal_principal.2 fun y k u hu => ?_)) (tendsto_principal_principal.2 fun _ k => k)
    rw [← k u hu, ← e u hu]; rfl
  refine ⟨h.unit.map _, ?_, ?_⟩ <;> simp only [key]
  · obtain ⟨m, k⟩ := Edge.over_map j hπ
    exact ⟨m * (n + 1), fun α => (k _ _ _ (o α)).mono le_rfl (Nat.mul_le_mul_left _ n.le_succ)⟩
  have alg : ∀ᶠ y in farOn C 𝔈 S' s b, IsAlg y.1.χ :=
    (S'.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩)).filter_mono inf_le_left
  filter_upwards [t.eventually (h.value.and (MeasureScalarRules.of_near ((E.eventually_conv hι n).and (E.eventually_conv (hι'.comp j) n)))),
    MeasureScalarRules.of_near (E.val_map_uniform hι' hπ j n), alg, mem_inf_of_right (mem_principal_self _)] with y ⟨a, k, k'⟩ v alg pos
  refine ⟨a.1.map r, fun α => ?_⟩
  have e₁ : r (E.val ι (l * mu F s S Λ (algebraMap Λ _ ∘ φ) α) (y.2.comp π)) = E.val (ι'.comp j) (l * mu F s S Λ (algebraMap Λ _ ∘ φ) α) (y.2.comp π) := by
    obtain ⟨x, hx⟩ := o α
    refine ((k.hasSum hx).map r r.continuous).unique ((k'.hasSum hx).congr_fun fun i => (map_smul r _ _).trans (congrArg _ ?_))
    exact (hι.map_ev (p := p) r.toAlgHom r.continuous _ _).trans (congrArg (ev · _ _) (RingHom.ext hr))
  obtain ⟨_, _, u⟩ := MeasureScalarRules.under_twist (f := ι ∘ φ) ((Function.support_comp_subset (map_zero _) _).trans le) dom alg pos.2
  rw [v _ _ (o α), ← e₁, Function.comp_apply, ← map_mul, ← a.2]
  let L : A →L[ℂ_[p]] A' := ⟨r.toLinearMap.restrictScalars _, r.continuous⟩
  refine .trans (congrArg (tt F s · _) (funext fun x => ?_)) (tt_map F u L _)
  exact ((L.map_smul _ _).trans (congrArg _ (hr _))).symm

end ArtinAllFields.EF.An
