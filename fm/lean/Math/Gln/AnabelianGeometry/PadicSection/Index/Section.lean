import Gln.AnabelianGeometry.PadicSection.Basic.Sections
import Gln.AnabelianGeometry.PadicSection.Index.ModelPlaces
import Gln.AnabelianGeometry.PadicSection.Index.Hilbert90

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Curve
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} {M : GaloisModel Y} {X : Curve p}
  {K S : X.Cover} {j : Y.F →+* X.Ω} {N : ℕ} {u v : X.Ω} {D E : Dv (PadicAlgCl p) Y.F} {x : J Y}

structure IsDivMod (j : Y.F →+* X.Ω) (N : ℕ) (u : X.Ω) (D : Dv (PadicAlgCl p) Y.F) : Prop where
  mem : u ∈ X.universalCover
  order : ∀ w V, LiesOver j w V → ∃ m, X.HasOrder w u m ∧ m ≡ D V [ZMOD N]

namespace IsDivMod

theorem one : IsDivMod j N 1 0 :=
  ⟨one_mem _, fun _ _ hw => ⟨0, (hasOrder_zero_iff hw.isPlace).2 (map_one _), rfl⟩⟩

theorem mul (hu : IsDivMod j N u D) (hv : IsDivMod j N v E) : IsDivMod j N (u * v) (D + E) := by
  refine ⟨mul_mem hu.mem hv.mem, fun w V hw => ?_⟩
  obtain ⟨m, hm, e⟩ := hu.order w V hw
  obtain ⟨m', hm', e'⟩ := hv.order w V hw
  exact ⟨_, hm.mul hm' hw.isPlace, e.add e'⟩

theorem inv (hu : IsDivMod j N u D) : IsDivMod j N u⁻¹ (-D) := by
  refine ⟨inv_mem hu.mem, fun w V hw => ?_⟩
  obtain ⟨m, hm, e⟩ := hu.order w V hw
  exact ⟨_, hm.inv, e.neg⟩

theorem prod {ι : Type*} (T : Finset ι) {u : ι → X.Ω} {D : ι → Dv (PadicAlgCl p) Y.F}
    (hu : ∀ i ∈ T, IsDivMod j N (u i) (D i)) : IsDivMod j N (∏ i ∈ T, u i) (∑ i ∈ T, D i) := by
  induction T using Finset.cons_induction with
  | empty => exact one
  | cons i T hi ih =>
    rw [Finset.forall_mem_cons] at hu
    rw [Finset.prod_cons, Finset.sum_cons]
    exact hu.1.mul (ih hu.2)

theorem act (hu : IsDivMod j N u D) (h : M.IsModelOf X K j) {σ : X.Galois} {γ : M.Γ}
    (hσ : ∀ f, σ (j f) = j (M.ρ γ f)) : IsDivMod j N (σ u) (M.act γ D) := by
  refine ⟨apply_mem_of_normal σ hu.mem, fun w V hw => ?_⟩
  obtain ⟨z, rfl⟩ := MulAction.surjective σ w
  obtain ⟨W, hz⟩ := h.exists_under ((isPlace_smul_iff σ).1 hw.isPlace)
  obtain rfl := (hz.smul hσ).unique hw
  simpa only [hasOrder_smul_iff, M.act_actPlace] using hu.order z W hz

theorem exists_root (hu : IsDivMod j N u (N • E)) (h : M.IsModelOf X K j) (hN : N ≠ 0) :
    ∃ y ∈ X.universalCover, y ≠ 0 ∧ y ^ N = u := by
  have hdiv : X.HasDivisorMod N u ∅ := fun w hw => by
    obtain ⟨V, hV⟩ := h.exists_under hw
    obtain ⟨m, hm, e⟩ := hu.order w V hV
    exact ⟨m, hm, False.elim, fun _ => e.dvd_iff.2 (by simp)⟩
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hN)
  have h0 : y ≠ 0 := ne_zero_pow hN hdiv.ne_zero
  exact ⟨y, (mem_universalCover_iff_hasDivisorMod hN h0 hu.mem).2 hdiv, h0, rfl⟩

end IsDivMod

namespace GaloisModel.IsModelOf
variable (h : M.IsModelOf X K j) (hS : X.IsSection S)

include h in
theorem exists_eq_of_pow_eq (hN : N ≠ 0) {f : Y.F} (hf : IsDiv Y f (N • E)) (hE : E ∈ PrincipalDivisors₂ Y)
    (hu : u ^ N = j f) : ∃ g, IsDiv Y g E ∧ j g = u := by
  obtain ⟨g, hg0, hg⟩ := (mem_Pr_iff_exists_isDiv E).1 hE
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.const_of_regular (k := PadicAlgCl p) (f := f / g ^ N) fun V => by
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_div V hf.1 (pow_ne_zero N hg0), AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_pow, ← hf.2, ← hg]
    simp
  obtain ⟨b, hb⟩ := (h.constants (u / j g)).1 <| .of_pow (Nat.pos_of_ne_zero hN) <|
    (h.constants _).2 ⟨a, by rw [← ha, div_pow, hu, map_div₀, map_pow]⟩
  have e : j (b • g) = u := by
    rw [Algebra.smul_def, map_mul, hb, div_mul_cancel₀ _ ((map_ne_zero j).2 hg0)]
  have h0 : b • g ≠ 0 := (map_ne_zero j).1 (e ▸ ne_zero_pow hN (hu ▸ (map_ne_zero j).2 hf.1))
  exact ⟨b • g, ⟨h0, fun V => by rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_smul V (left_ne_zero_of_smul h0), hg]⟩, e⟩

include h hS in
theorem exists_sectionLift (γ : M.Γ) :
    ∃ σ ∈ S.fixingSubgroup, σ ∈ K.fixingSubgroup ∧ ∀ f, σ (j f) = j (M.ρ γ f) := by
  obtain ⟨σ, hK, hσ⟩ := h.lift γ
  obtain ⟨τ, hτ, e⟩ := hS.exists_eqOn σ
  exact ⟨τ, hτ, fun f => (eqOn_geometric e (h.le f.2)).trans (hK f),
    fun f => (eqOn_geometric e (h.mem_geometric f)).trans (hσ f)⟩

def sectionLift (γ : M.Γ) : X.Galois := (h.exists_sectionLift hS γ).choose

theorem sectionLift_mem (γ : M.Γ) : h.sectionLift hS γ ∈ S.fixingSubgroup :=
  (h.exists_sectionLift hS γ).choose_spec.1

theorem sectionLift_mem_base (γ : M.Γ) : h.sectionLift hS γ ∈ K.fixingSubgroup :=
  (h.exists_sectionLift hS γ).choose_spec.2.1

theorem sectionLift_apply (γ : M.Γ) (f : Y.F) : h.sectionLift hS γ (j f) = j (M.ρ γ f) :=
  (h.exists_sectionLift hS γ).choose_spec.2.2 f

theorem sectionLift_mul (γ δ : M.Γ) (hu : u ∈ X.universalCover) :
    h.sectionLift hS (γ * δ) u = h.sectionLift hS γ (h.sectionLift hS δ u) := by
  refine hS.eqOn (h.sectionLift_mem hS _)
    (mul_mem (h.sectionLift_mem hS γ) (h.sectionLift_mem hS δ)) (fun a ha => ?_) hu
  obtain ⟨f, rfl⟩ := (h.range a).1 (mem_geometric_of_isAlgebraic ha)
  simp only [AlgEquiv.mul_apply, sectionLift_apply, map_mul, RingAut.mul_apply]

theorem isLocallyConstant_sectionLift (hu : u ∈ X.universalCover) :
    IsLocallyConstant fun γ => h.sectionLift hS γ u := by
  rw [← hS.sup, IntermediateField.sup_def] at hu
  induction hu using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases ha with ha | ha
    · simp only [mem_iff_forall_fixed.1 ha _ (h.sectionLift_mem hS _)]
      exact .const a
    · obtain ⟨f, rfl⟩ := (h.range a).1 ha
      simp only [sectionLift_apply]
      exact (M.isLocallyConstant_apply f).comp j
  | algebraMap a => exact .of_constant _ fun _ _ => by simp only [AlgEquiv.commutes]
  | add a b _ _ ha hb => simp only [map_add]; exact ha.add hb
  | inv a _ ha => simp only [map_inv₀]; exact ha.inv
  | mul a b _ _ ha hb => simp only [map_mul]; exact ha.mul hb

def chernKernel (N : ℕ) : AddSubgroup (Dv (PadicAlgCl p) Y.F) where
  carrier := {D | ∃ u, IsDivMod j N u D ∧ ∀ γ, h.sectionLift hS γ u = u}
  zero_mem' := ⟨1, .one, fun _ => map_one _⟩
  add_mem' := fun ⟨u, hu, eu⟩ ⟨v, hv, ev⟩ => ⟨u * v, hu.mul hv, fun γ => by rw [map_mul, eu, ev]⟩
  neg_mem' := fun ⟨u, hu, eu⟩ => ⟨u⁻¹, hu.inv, fun γ => by rw [map_inv₀, eu]⟩

theorem isUnobstructed_of_mem_chernKernel (hN : N ≠ 0) (hx : x ∈ M.points) (hrep : Rep (N • x) D)
    (hD : D ∈ M.rationalDivisors) (hker : D ∈ h.chernKernel hS N) : M.IsUnobstructed x := by
  obtain ⟨u, hu, hfix⟩ := hker
  obtain ⟨E, hE⟩ := exists_divisorClass_rep x
  obtain ⟨f, hf⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep (rep_zsmul hE N) hrep).1 (natCast_zsmul x N)
  rw [natCast_zsmul] at hf
  have huf : IsDivMod j N (u * j f) (N • E) := add_sub_cancel D (N • E) ▸
    hu.mul ⟨h.mem_universalCover f, fun w V hw => ⟨_, h.hasOrder hw hf.1, by rw [hf.2 V]⟩⟩
  obtain ⟨y, hy, hy0, hyN⟩ := huf.exists_root h hN
  have hu0 : u ≠ 0 := left_ne_zero_of_mul (hyN ▸ pow_ne_zero N hy0)
  have hcocycle (γ : M.Γ) : ∃ c, IsDiv Y c (M.act γ E - E) ∧ j c = h.sectionLift hS γ y / y := by
    refine h.exists_eq_of_pow_eq hN (f := M.ρ γ f * f⁻¹) ?_ ((M.mem_points_iff hE).1 hx γ) ?_
    · convert isDiv_mul_add (M.isDiv_act γ hf) (isDiv_inv_neg hf) using 1
      rw [map_sub, map_nsmul, hD γ, smul_sub]
      abel
    · rw [div_pow, ← map_pow, hyN, map_mul, hfix, sectionLift_apply, mul_div_mul_left _ _ hu0,
        ← map_div₀, div_eq_mul_inv]
  choose c hc hjc using hcocycle
  obtain ⟨g, hg0, hg⟩ := M.hilbert90 c
    (.desc c j (by
      simp only [Function.comp_def, hjc]
      exact (h.isLocallyConstant_sectionLift hS hy).comp (· / y)) j.injective)
    (fun γ => (hc γ).1) fun γ δ => j.injective <| by
      rw [map_mul j, ← h.sectionLift_apply hS, hjc, hjc, hjc, map_div₀, h.sectionLift_mul hS γ δ hy,
        div_mul_div_cancel₀' ((map_ne_zero _).2 hy0)]
  obtain ⟨G, hG, hG0⟩ := (AbsoluteGrothendieck.GoodReductionLogForms.pic_of (X := Y)).2.2.2.2.2.1 g hg0
  refine ⟨E - G, fun γ => ?_, by simpa [sub_eq_add_neg] using divisorClass_rep_add hE (divisorClass_rep_neg hG0)⟩
  rw [map_sub, eq_of_isDiv_of_isDiv (M.isDiv_act γ hG) (hg γ ▸ isDiv_mul_add (hc γ) hG)]
  abel

theorem closedPoint_mem_chernKernel {V : Place (PadicAlgCl p) Y.F}
    (hu : IsDivMod j N u (Finsupp.single V 1))
    (hfix : ∀ γ, M.actPlace γ V = V → h.sectionLift hS γ u = u) :
    M.closedPoint V ∈ h.chernKernel hS N := by
  obtain ⟨v, hv⟩ : ∃ v : Place (PadicAlgCl p) Y.F → X.Ω,
      ∀ γ, v (M.actPlace γ V) = h.sectionLift hS γ u := by
    refine ⟨_, Function.FactorsThrough.extend_apply (f := fun γ => M.actPlace γ V)
      (g := fun γ => h.sectionLift hS γ u) (fun γ δ e => ?_) 1⟩
    obtain ⟨ε, rfl⟩ := mul_left_surjective δ γ
    simp only [M.actPlace_mul] at e
    simp only [h.sectionLift_mul hS δ ε hu.mem, hfix ε ((M.actPlace_bijective δ).1 e)]
  refine ⟨_, IsDivMod.prod _ (u := v) fun W hW => ?_, fun γ => ?_⟩
  · obtain ⟨γ, rfl⟩ := (Set.Finite.mem_toFinset _).1 hW
    simpa only [hv, M.act_single] using hu.act h (h.sectionLift_apply hS γ)
  · rw [map_prod]
    refine Finset.prod_bijective _ (M.actPlace_bijective γ) (fun W => ?_) fun W hW => ?_
    · rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_range, Set.mem_range, iff_comm,
        (mul_left_surjective γ).exists]
      simp only [M.actPlace_mul, (M.actPlace_bijective γ).1.eq_iff]
    · obtain ⟨δ, rfl⟩ := (Set.Finite.mem_toFinset _).1 hW
      simp only [← M.actPlace_mul, hv, h.sectionLift_mul hS γ δ hu.mem]

theorem rationalDivisors_le_chernKernel
    (hc : ∀ K ≤ X.geometric, FiniteDimensional X.F K → ∀ z, X.IsRational K z →
      ∃ f ∈ S ⊔ K, X.HasDivisorMod N f (X.fibre K z)) :
    M.rationalDivisors ≤ h.chernKernel hS N := by
  rw [M.rationalDivisors_eq_closure, AddSubgroup.closure_le]
  rintro _ ⟨V, rfl⟩
  obtain ⟨z, hz⟩ := h.exists_over V
  have := h.finite
  obtain ⟨L, hL, hfin, hKL, hrat, hstab⟩ := exists_residue_cover K hz.isPlace
  rw [sup_of_le_right ((le_inf le_rfl h.le).trans hKL)] at hrat
  rw [sup_of_le_right h.le] at hstab
  obtain ⟨u, hu, hdiv⟩ := hc L hL hfin z hrat
  rw [← hrat.isGaloisFixed.fibre_eq, sup_of_le_right hL] at hdiv
  refine h.closedPoint_mem_chernKernel hS (u := u)
    ⟨hS.sup.le (sup_le_sup_left hL S hu), fun w W hw => ?_⟩ fun γ hγ => ?_
  · obtain ⟨m, hm, h1, h0⟩ := hdiv w hw.isPlace
    rw [h.mem_fibre_geometric_iff hz hw] at h1 h0
    refine ⟨m, hm, (Int.modEq_iff_dvd.2 ?_).symm⟩
    by_cases e : V = W
    · simpa [e] using h1 e
    · simpa [e] using h0 e
  · exact mem_iff_forall_fixed.1 hu _ (mem_fixingSubgroup_sup.2 ⟨h.sectionLift_mem hS γ,
      (hstab _ (h.sectionLift_mem_base hS γ)).2
        ((h.mem_fibre_geometric_iff hz (hz.smul (h.sectionLift_apply hS γ))).2 hγ.symm)⟩)

include h hS

theorem isUnobstructed_of_isOfFinAddOrder (hx : x ∈ M.points) (ht : IsOfFinAddOrder x) :
    M.IsUnobstructed x := by
  obtain ⟨N, hN, e⟩ := ht.exists_nsmul_eq_zero
  exact h.isUnobstructed_of_mem_chernKernel hS hN.ne' hx (e.symm ▸ AbsoluteGrothendieck.GoodReductionLogForms.pic_zero) (zero_mem _)
    (zero_mem _)

theorem isUnobstructed_of_nsmul
    (hc : ∀ K ≤ X.geometric, FiniteDimensional X.F K → ∀ z, X.IsRational K z →
      ∃ f ∈ S ⊔ K, X.HasDivisorMod p f (X.fibre K z))
    (hx : x ∈ M.points) (hp : M.IsUnobstructed (p • x)) : M.IsUnobstructed x := by
  obtain ⟨D, hD, hrep⟩ := hp
  exact h.isUnobstructed_of_mem_chernKernel hS (NeZero.ne p) hx hrep hD
    (h.rationalDivisors_le_chernKernel hS hc hD)

end GaloisModel.IsModelOf
end MainClauses.AnabelianReciprocity.PadicSection.Index
