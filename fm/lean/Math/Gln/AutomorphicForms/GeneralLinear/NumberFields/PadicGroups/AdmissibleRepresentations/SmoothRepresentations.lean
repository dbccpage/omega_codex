import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.FixedVectors

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {H H' V W : Type} [Group H] [Group H'] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ H V} {σ : Representation ℂ H W} {σ' : Representation ℂ H' W} {x : V} {A B C : Subgroup H} {C' : Subgroup H'}

variable (ρ C) in
def mean : Module.End ℂ V := if h : IsLinearMap ℂ (orbitMean ρ C) then h.mk' _ else 0
theorem orbitMean_congr {S T : Set H} {y : V} (h : ∀ g ∈ S, ∃ g' ∈ T, ρ g' y = ρ g x) (h' : ∀ g' ∈ T, ∃ g ∈ S, ρ g x = ρ g' y) : orbitMean ρ S x = orbitMean ρ T y := by
  rw [orbitMean, orbitMean, show (ρ · x) '' S = (ρ · y) '' T from Set.ext fun _ => ⟨fun ⟨g, a, e⟩ => e ▸ h g a, fun ⟨g, a, e⟩ => e ▸ h' g a⟩]

variable [TopologicalSpace H] [TopologicalSpace H']
variable (ρ) in
def Smooth : Prop := ∀ x, IsOpen {h | ρ h x = x}
def Smooth.stab (hρ : Smooth ρ) (x : V) : OpenSubgroup H where
  carrier := {h | ρ h x = x}
  mul_mem' {a b} ha hb := (rep_mul a b x).trans (by rw [hb.out, ha.out])
  one_mem' := by simp
  inv_mem' {a} ha := (congrArg (ρ a⁻¹) ha.out.symm).trans (ρ.inv_self_apply a x)
  isOpen' := hρ x
theorem Smooth.of_injective (h : Smooth σ) (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hi : Function.Injective f) : Smooth ρ := fun x => by
  simpa only [← hf, hi.eq_iff] using h (f x)
theorem Smooth.comp (h : Smooth ρ) (j : H' →* H) (hj : Continuous j) : Smooth (ρ.comp j) := fun x => (h x).preimage hj
theorem Smooth.exists_open (hρ : Smooth ρ) {S : Set V} (hS : S.Finite) : ∃ U : OpenSubgroup H, ∀ x ∈ S, Fixed ρ U x := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, by simp⟩
  | @insert a _ _ _ ih => exact have ⟨U, h⟩ := ih; ⟨hρ.stab a ⊓ U, Set.forall_mem_insert.2 ⟨fun _ c => c.1, fun x hx _ c => h x hx _ c.2⟩⟩
variable [IsTopologicalGroup H] [IsTopologicalGroup H']
theorem isOpen_stab (h : ∀ᶠ g in 𝓝 1, ρ g x = x) : IsOpen {g | ρ g x = x} := isOpen_iff_mem_nhds.2 fun g hg => by
  filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually h] with y hy
  rw [← mul_inv_cancel_left g y, rep_mul, hy, hg.out]
theorem smooth_iff : Smooth ρ ↔ ∀ x, ∀ᶠ g in 𝓝 1, ρ g x = x := ⟨fun h x => (h x).mem_nhds (by simp), fun h x => isOpen_stab (h x)⟩
theorem Smooth.of_surjective (h : Smooth ρ) (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hs : Function.Surjective f) : Smooth σ :=
  smooth_iff.2 <| hs.forall.2 fun x => (smooth_iff.1 h x).mono fun g e => by rw [← hf, e]
theorem Smooth.locallyConstant (hρ : Smooth ρ) (x : V) : IsLocallyConstant (ρ · x) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually (smooth_iff.1 hρ x)] with y hy
  rw [← mul_inv_cancel_left g y, rep_mul, hy]
theorem Smooth.finite_orbit (hρ : Smooth ρ) {Ω : Set H} (h : IsCompact Ω) (x : V) : ((ρ · x) '' Ω).Finite := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 h
  rw [Set.image_eq_range]
  exact ((hρ.locallyConstant x).comp_continuous continuous_subtype_val).range_finite

variable (hρ : Smooth ρ) (hC : IsCompact (C : Set H))
include hρ hC
theorem mean_apply (x : V) : mean ρ C x = orbitMean ρ C x := by
  have key (S : Set V) (hS : S.Finite) : ∃ f : Module.End ℂ V, ∀ x ∈ S, orbitMean ρ C x = f x :=
    have ⟨U, hU⟩ := hρ.exists_open hS; have ⟨ν, _, _, _, h⟩ := s_means H C U hC; ⟨comb ρ ν, fun x hx => (h V ρ x (hU x hx)).1⟩
  have : IsLinearMap ℂ (orbitMean ρ C) := ⟨fun a b => by
    obtain ⟨f, h⟩ := key {a + b, a, b} (Set.toFinite _)
    rw [h _ (by simp), h _ (by simp), h _ (by simp), map_add], fun c a => by
    obtain ⟨f, h⟩ := key {c • a, a} (Set.toFinite _)
    rw [h _ (by simp), h _ (by simp), map_smul]⟩
  rw [mean, dite_eq_left this]; rfl
theorem mean_eq_comb {S : Set V} (hS : S.Finite) : ∃ ν : H →₀ ℂ, ↑ν.support ⊆ (C : Set H) ∧ (ν.sum fun _ c => c) = 1 ∧ (ν.sum fun _ c => ‖c‖) = 1 ∧ ∀ x ∈ S, mean ρ C x = comb ρ ν x :=
  have ⟨U, hU⟩ := hρ.exists_open hS; have ⟨ν, a, b, c, h⟩ := s_means H C U hC; ⟨ν, a, b, c, fun x hx => (mean_apply hρ hC x).trans (h V ρ x (hU x hx)).1⟩
theorem mean_fixed (x : V) : Fixed ρ C (mean ρ C x) := by
  obtain ⟨ν, -, -, -, h⟩ := s_means H C (hρ.stab x) hC
  obtain ⟨a, b⟩ := h V ρ x fun _ c => c
  rwa [mean_apply hρ hC, a]
theorem apply_mean_const (ℓ : V →ₗ[ℂ] W) {y : W} (h : ∀ κ ∈ C, ℓ (ρ κ x) = y) : ℓ (mean ρ C x) = y := by
  obtain ⟨ν, a, b, -, e⟩ := mean_eq_comb hρ hC (Set.finite_singleton x)
  rw [e x rfl]; exact apply_comb_const b fun g hg => h g (a hg)
theorem apply_mean (ℓ : V →ₗ[ℂ] W) (h : ∀ κ ∈ C, ℓ (ρ κ x) = ℓ x) : ℓ (mean ρ C x) = ℓ x := apply_mean_const hρ hC ℓ h
theorem mean_of_fixed (h : Fixed ρ C x) : mean ρ C x = x := apply_mean hρ hC .id h
theorem mean_eq_self : mean ρ C x = x ↔ Fixed ρ C x := ⟨fun h => h ▸ mean_fixed hρ hC x, mean_of_fixed hρ hC⟩
theorem mean_mean (x : V) : mean ρ C (mean ρ C x) = mean ρ C x := mean_of_fixed hρ hC (mean_fixed hρ hC x)
theorem range_mean : LinearMap.range (mean ρ C) = fixedBy ρ C := Submodule.ext fun x => ⟨fun ⟨y, e⟩ => e ▸ mean_fixed hρ hC y, fun h => ⟨x, mean_of_fixed hρ hC h⟩⟩
theorem mean_move {κ : H} (h : κ ∈ C) (x : V) : mean ρ C (ρ κ x) = mean ρ C x := by
  rw [mean_apply hρ hC, mean_apply hρ hC]
  exact orbitMean_congr (fun g a => ⟨g * κ, C.mul_mem a h, rep_mul ..⟩) fun g a => ⟨g * κ⁻¹, C.mul_mem a (C.inv_mem h), by simp⟩
theorem mean_mem {S : Submodule ℂ V} (h : ∀ κ ∈ C, ρ κ x ∈ S) : mean ρ C x ∈ S :=
  (Submodule.Quotient.mk_eq_zero S).1 (apply_mean_const hρ hC S.mkQ fun κ a => (Submodule.Quotient.mk_eq_zero S).2 (h κ a))
theorem mean_mem_sub {S : Subrepresentation ρ} (h : x ∈ S.toSubmodule) : mean ρ C x ∈ S.toSubmodule := mean_mem hρ hC fun κ _ => S.apply_mem_toSubmodule κ h
theorem norm_apply_mean_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (ℓ : V →ₗ[ℂ] E) {M : ℝ} (h : ∀ κ ∈ C, ‖ℓ (ρ κ x)‖ ≤ M) : ‖ℓ (mean ρ C x)‖ ≤ M := by
  obtain ⟨ν, a, -, b, e⟩ := mean_eq_comb hρ hC (Set.finite_singleton x)
  rw [e x rfl, apply_comb, ← one_mul M, ← b, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun g hg => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h g (a hg)) (norm_nonneg _)
theorem mean_eq_of_fixed {ν : H →₀ ℂ} (hν : ∀ g ∈ ν.support, g ∈ C) (h1 : (ν.sum fun _ c => c) = 1) (h : Fixed ρ C (comb ρ ν x)) : mean ρ C x = comb ρ ν x :=
  (apply_comb_const h1 fun g hg => mean_move hρ hC (hν g hg) x).symm.trans (mean_of_fixed hρ hC h)
theorem mean_eq_sum {D : Subgroup C} [Fintype (C ⧸ D)] (hx : ∀ d ∈ D, ρ d.1 x = x) : mean ρ C x = (Fintype.card (C ⧸ D) : ℂ)⁻¹ • ∑ c : C ⧸ D, ρ c.out.1 x :=
  (mean_apply hρ hC x).trans (CompactGroupMeans.orbitMean_eq_sum hx)
theorem map_mean' (hσ : Smooth σ') (hC' : IsCompact (C' : Set H')) (f : V →ₗ[ℂ] W) (h : ∀ κ ∈ C, ∃ κ' ∈ C', ∀ x, f (ρ κ x) = σ' κ' (f x))
    (h' : ∀ κ' ∈ C', ∃ κ ∈ C, ∀ x, f (ρ κ x) = σ' κ' (f x)) (x : V) : f (mean ρ C x) = mean σ' C' (f x) := by
  rw [← mean_of_fixed hσ hC' (x := f (mean ρ C x)) fun κ' a => have ⟨κ, b, e⟩ := h' κ' a; by rw [← e, mean_fixed hρ hC x κ b]]
  exact apply_mean hρ hC (mean σ' C' ∘ₗ f) fun κ a => have ⟨_, b, e⟩ := h κ a; (congrArg _ (e x)).trans (mean_move hσ hC' b _)
theorem map_mean (hσ : Smooth σ) (f : V →ₗ[ℂ] W) (h : ∀ κ ∈ C, ∀ x, f (ρ κ x) = σ κ (f x)) (x : V) : f (mean ρ C x) = mean σ C (f x) :=
  map_mean' hρ hC hσ hC f (fun κ a => ⟨κ, a, h κ a⟩) (fun κ a => ⟨κ, a, h κ a⟩) x
theorem mean_conj (hA : IsCompact (A : Set H)) {g : H} (h : ∀ κ, κ ∈ C ↔ g * κ * g⁻¹ ∈ A) (x : V) : ρ g (mean ρ C x) = mean ρ A (ρ g x) :=
  map_mean' hρ hC hρ hA (ρ g) (fun κ a => ⟨_, (h κ).1 a, by simp⟩) (fun κ a => ⟨g⁻¹ * κ * g, (h _).2 (by simpa [mul_assoc] using a), by simp⟩) x
theorem mean_mean_of_le (hA : IsCompact (A : Set H)) (le : A ≤ C) (x : V) : mean ρ C (mean ρ A x) = mean ρ C x := apply_mean hρ hA _ fun _ a => mean_move hρ hC (le a) x
theorem mean_mean_of_ge (hA : IsCompact (A : Set H)) (le : A ≤ C) (x : V) : mean ρ A (mean ρ C x) = mean ρ C x := mean_of_fixed hρ hA ((mean_fixed hρ hC x).mono le)
theorem mean_move_mean (hA : IsCompact (A : Set H)) {g : H} (h : ∀ a ∈ A, g * a * g⁻¹ ∈ C) (x : V) : mean ρ C (ρ g (mean ρ A x)) = mean ρ C (ρ g x) :=
  apply_mean hρ hA (mean ρ C ∘ₗ ρ g) fun a ha => by simpa using mean_move hρ hC (h a ha) (ρ g x)
theorem mean_eq_of_split (hA : IsCompact (A : Set H)) (le : A ≤ C) (h : ∀ κ ∈ C, ∃ a ∈ A, ρ a x = ρ κ x) : mean ρ C x = mean ρ A x := by
  rw [mean_apply hρ hC, mean_apply hρ hA]; exact orbitMean_congr h fun g a => ⟨g, le a, rfl⟩
theorem mean_mul (hA : IsCompact (A : Set H)) (hB : IsCompact (B : Set H)) (le : A ≤ C) (le' : B ≤ C) (h : ∀ κ ∈ C, ∃ a ∈ A, ∃ b ∈ B, κ = a * b) (x : V) :
    mean ρ C x = mean ρ A (mean ρ B x) := by
  rw [← mean_mean_of_le hρ hC hB le']
  exact mean_eq_of_split hρ hC hA le fun κ c => have ⟨a, ha, b, hb, e⟩ := h κ c; ⟨a, ha, by rw [e, rep_mul, mean_fixed hρ hB x b hb]⟩
theorem exists_fixed_map (f : V →ₗ[ℂ] W) (h : ∀ κ ∈ C, f (ρ κ x) = f x) : ∃ y, Fixed ρ C y ∧ f y = f x := ⟨_, mean_fixed hρ hC x, apply_mean hρ hC f h⟩
theorem map_fixedBy (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (hs : Function.Surjective f) : (fixedBy ρ C).map f = fixedBy σ C :=
  Submodule.ext <| hs.forall.2 fun _ => ⟨fun ⟨_, a, e⟩ => e ▸ Fixed.map a f hf, fun h => exists_fixed_map hρ hC f fun κ a => (hf _ _).trans (h κ a)⟩
theorem apply_mean_ite (hA : IsOpen {κ : C | κ.1 ∈ A}) (ℓ : V →ₗ[ℂ] W) {y : W} (h : ∀ κ ∈ C, ℓ (ρ κ x) = if κ ∈ A then y else 0) : ℓ (mean ρ C x) = (A.relIndex C : ℂ)⁻¹ • y := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : Finite (C ⧸ A.subgroupOf C) := Subgroup.quotient_finite_of_isOpen _ hA
  let _ := Fintype.ofFinite (C ⧸ A.subgroupOf C)
  have hB : IsCompact ((A.subgroupOf C).map C.subtype : Set H) := ((A.subgroupOf C).isClosed_of_isOpen hA).isCompact.image continuous_subtype_val
  have e (c : C ⧸ A.subgroupOf C) : ℓ (ρ c.out.1 (mean ρ ((A.subgroupOf C).map C.subtype) x)) = if c = (1 : C) then y else 0 := by
    refine apply_mean_const hρ hB (ℓ ∘ₗ ρ c.out.1) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ((congrArg ℓ (rep_mul _ _ x).symm).trans (h _ (c.out * a).2)).trans (if_congr ((A.mul_mem_cancel_right ha).trans ?_) rfl rfl)
    conv_rhs => rw [← c.out_eq', eq_comm]
    exact (QuotientGroup.eq.trans (by simp [Subgroup.mem_subgroupOf])).symm
  rw [← mean_mean_of_le hρ hC hB (Subgroup.map_subtype_le _), mean_eq_sum hρ hC (D := A.subgroupOf C) fun d hd => mean_fixed hρ hB x _ ⟨d, hd, rfl⟩, map_smul, map_sum]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
theorem exists_functional (h : Fixed ρ C x) (hx : x ≠ 0) : ∃ l : Module.Dual ℂ V, l x = 1 ∧ ∀ κ ∈ C, ∀ y, l (ρ κ y) = l y :=
  have ⟨l, e⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  ⟨l ∘ₗ mean ρ C, (congrArg l (mean_of_fixed hρ hC h)).trans e, fun _ a y => congrArg l (mean_move hρ hC a y)⟩

omit hρ hC
variable (C) in
structure CharOn (χ : H → ℂ) : Prop where
  mul : ∀ a ∈ C, ∀ b ∈ C, χ (a * b) = χ a * χ b
  near : ∀ᶠ g in 𝓝 1, g ∈ C → χ g = 1
variable {χ : H → ℂ}
omit [IsTopologicalGroup H] in
theorem CharOn.one (h : CharOn C χ) : χ 1 = 1 := h.near.self_of_nhds C.one_mem
omit [IsTopologicalGroup H] in
theorem CharOn.mul_inv (h : CharOn C χ) {κ : H} (a : κ ∈ C) : χ κ * χ κ⁻¹ = 1 := by rw [← h.mul _ a _ (C.inv_mem a), mul_inv_cancel, h.one]
variable (ρ) in
def CharOn.rep (h : CharOn C χ) : Representation ℂ C V where
  toFun κ := χ κ.1⁻¹ • ρ κ.1
  map_one' := by simp [h.one]
  map_mul' a b := by rw [Subgroup.coe_mul, _root_.mul_inv_rev, h.mul _ (C.inv_mem b.2) _ (C.inv_mem a.2), map_mul, smul_mul_smul_comm, mul_comm]
variable (ρ) in
def CharOn.mean (h : CharOn C χ) : Module.End ℂ V := LocalBijection.mean (h.rep ρ) ⊤
namespace CharOn
variable (h : CharOn C χ)
include hρ in
theorem smooth : Smooth (h.rep ρ) := smooth_iff.2 fun x => by
  filter_upwards [(continuous_subtype_val.tendsto' (1 : C) 1 rfl).eventually (smooth_iff.1 hρ x), (continuous_subtype_val.inv.tendsto' (1 : C) 1 inv_one).eventually h.near] with κ a b
  show χ κ.1⁻¹ • ρ κ.1 x = x
  rw [a, show χ κ.1⁻¹ = 1 from b (C.inv_mem κ.2), one_smul]
omit [IsTopologicalGroup H] in
include hC in
theorem top : IsCompact ((⊤ : Subgroup C) : Set C) := isCompact_iff_isCompact_univ.1 hC
include hρ hC
theorem move_mean {κ : H} (a : κ ∈ C) (x : V) : ρ κ (h.mean ρ x) = χ κ • h.mean ρ x := by
  have : χ κ⁻¹ • ρ κ (h.mean ρ x) = h.mean ρ x := mean_fixed (h.smooth hρ) (top hC) x ⟨κ, a⟩ trivial
  rw [← congrArg (χ κ • ·) this, smul_smul, h.mul_inv a, one_smul]
theorem mean_move {κ : H} (a : κ ∈ C) (x : V) : h.mean ρ (ρ κ x) = χ κ • h.mean ρ x := by
  have : h.mean ρ (χ κ⁻¹ • ρ κ x) = h.mean ρ x := LocalBijection.mean_move (h.smooth hρ) (top hC) (κ := ⟨κ, a⟩) trivial x
  rw [← this, map_smul, smul_smul, h.mul_inv a, one_smul]
theorem apply_mean_const (ℓ : V →ₗ[ℂ] W) {y : W} (e : ∀ κ ∈ C, ℓ (ρ κ x) = χ κ • y) : ℓ (h.mean ρ x) = y :=
  LocalBijection.apply_mean_const (h.smooth hρ) (top hC) ℓ fun κ _ => show ℓ (χ κ.1⁻¹ • ρ κ.1 x) = y by rw [map_smul, e _ κ.2, smul_smul, mul_comm, h.mul_inv κ.2, one_smul]
theorem mean_of_eigen (e : ∀ κ ∈ C, ρ κ x = χ κ • x) : h.mean ρ x = x := h.apply_mean_const hρ hC .id e
theorem mean_mem {S : Submodule ℂ V} (e : ∀ κ ∈ C, ρ κ x ∈ S) : h.mean ρ x ∈ S := LocalBijection.mean_mem (h.smooth hρ) (top hC) fun κ _ => S.smul_mem _ (e _ κ.2)
theorem map_mean (hσ : Smooth σ) (f : V →ₗ[ℂ] W) (e : ∀ κ ∈ C, ∀ x, f (ρ κ x) = σ κ (f x)) (x : V) : f (h.mean ρ x) = h.mean σ (f x) :=
  LocalBijection.map_mean (h.smooth hρ) (top hC) (h.smooth hσ) f (fun κ _ x => show f (χ κ.1⁻¹ • ρ κ.1 x) = χ κ.1⁻¹ • σ κ.1 (f x) by rw [map_smul, e _ κ.2]) x
end CharOn

end GeneralLinearForms.LocalBijection
