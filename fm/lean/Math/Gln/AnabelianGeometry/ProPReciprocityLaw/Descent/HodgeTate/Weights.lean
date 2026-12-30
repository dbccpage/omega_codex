import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.TateInvariants
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Cochains
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Filter Topology Submodule Forms.Rigidity.MochizukiProPIsomorphism AnabelianReciprocityLaw.DeRham AnabelianReciprocityLaw.DeRham.Tate

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P]

def HasPeriod (c : LocalGroup p → ℂ_[p]) : Prop := ∃ x ≠ 0, ∀ᶠ g in 𝓝 1, act g x = c g * x

def cyclotomicValue (g : LocalGroup p) : ℂ_[p] := algebraMap ℚ_[p] _ (cyclotomic g)

theorem HasPeriod.mul {a b c : LocalGroup p → ℂ_[p]} (ha : HasPeriod a) (hb : HasPeriod b)
    (h : ∀ᶠ g in 𝓝 1, a g * b g = c g) : HasPeriod c := by
  obtain ⟨x, x0, hx⟩ := ha
  obtain ⟨y, y0, hy⟩ := hb
  refine ⟨x * y, mul_ne_zero x0 y0, ?_⟩
  filter_upwards [hx, hy, h] with g hx hy h
  rw [map_mul, hx, hy, ← h, mul_mul_mul_comm]

theorem not_hasPeriod : ¬ HasPeriod (cyclotomicValue (p := p)) := fun ⟨_, x0, h⟩ =>
  (eventually_nhds_one_iff.1 h).elim fun G h =>
    x0 (eq_zero_of_act_eq_cyclotomic_smul G fun g hg => (h g hg).trans (Algebra.smul_def ..).symm)

theorem not_hasPeriod_sq : ¬ HasPeriod (cyclotomicValue (p := p) · ^ 2) := by
  rintro ⟨x, x0, h⟩
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
  have y0 := ne_zero_pow two_ne_zero x0
  have cont : Continuous fun g : LocalGroup p => act g y + cyclotomicValue g * y :=
    (continuous_act_prod.comp (continuous_id.prodMk (continuous_const (y := y)))).add
      (((continuous_algebraMap _ _).comp continuous_cyclotomic).mul continuous_const)
  refine not_hasPeriod ⟨y, y0, ?_⟩
  filter_upwards [h, (cont.tendsto 1).eventually_ne (b₂ := 0) (by simpa [cyclotomicValue])] with g h ne
  rw [map_pow] at h
  exact mul_left_cancel₀ ne (by linear_combination h)

theorem sum_twist {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (ψ : P →* kˣ) [Fintype (P ⧸ ψ.ker)]
    (f : P → V) (hf : ∀ a, ∀ γ ∈ ψ.ker, f (a * γ) = f a) (g : P) :
    ∑ a : P ⧸ ψ.ker, (ψ a.out : k) • f (g⁻¹ * a.out) = (ψ g : k) • ∑ a : P ⧸ ψ.ker, (ψ a.out : k) • f a.out := by
  rw [Finset.smul_sum]
  refine (Fintype.sum_equiv (.mulLeft (g : P ⧸ ψ.ker)) _ _ fun a => ?_).symm
  obtain ⟨γ, h⟩ := QuotientGroup.mk_out_eq_mul ψ.ker (g * a.out)
  rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at h
  simp [h, mul_assoc, hf _ _ γ.2, MonoidHom.mem_ker.1 γ.2, mul_smul]

variable [TopologicalSpace P] (Φ : LocalGroup p → MulAut P) (M : Subgroup P)

structure IsSemiInvariant (c : LocalGroup p → ℂ_[p]) (β : P → ℂ_[p]) : Prop where
  isCharacter : IsCharacter M β
  act_eq : ∀ᶠ g in 𝓝 1, ∀ γ ∈ M, act g (β γ) = c g * β (Φ g γ)

def weightZero : Submodule ℂ_[p] (P → ℂ_[p]) := span ℂ_[p] {β | IsSemiInvariant Φ M 1 β}

structure HasWeights : Prop where
  small : ∀ᶠ g in 𝓝 1, ∀ γ, γ⁻¹ * Φ g γ ∈ M
  hasPeriod {c β} : IsSemiInvariant Φ M c β → β ∉ weightZero Φ M → HasPeriod fun g => cyclotomicValue g * c g

def IsEigenclass (ψ : Character p P) (β : P → ℂ_[p]) : Prop :=
  ∀ g, ∀ γ ∈ ψ.ker, β (g * γ * g⁻¹) = (ψ g : PadicAlgCl p) • β γ

variable {Φ M} {β β' : P → ℂ_[p]}

theorem isCharacter_of_mem (h : β ∈ weightZero Φ M) : IsCharacter M β :=
  span_induction (fun _ h => h.1) .zero (fun _ _ _ _ => .add) (fun c _ _ h => h.smul c) h

section
variable (small : ∀ᶠ g in 𝓝 1, ∀ γ, γ⁻¹ * Φ g γ ∈ M)
include small

omit [TopologicalSpace P] in
theorem eventually_mem_iff : ∀ᶠ g in 𝓝 1, ∀ γ, γ ∈ M ↔ Φ g γ ∈ M :=
  small.mono fun g h γ => by rw [← M.mul_mem_cancel_right (h γ), mul_inv_cancel_left]

theorem mem_weightZero_congr (h : β ∈ weightZero Φ M) (eq : ∀ γ ∈ M, β γ = β' γ) : β' ∈ weightZero Φ M :=
  (sub_mem_iff_right _ h).1 <| subset_span ⟨⟨(continuousOn_const (c := 0)).congr fun γ hγ => by simp [eq γ hγ],
    fun a ha b hb => by simp [eq a ha, eq b hb, eq _ (mul_mem ha hb)]⟩,
    (eventually_mem_iff small).mono fun g h γ hγ => by simp [eq γ hγ, eq _ ((h γ).1 hγ)]⟩

theorem mem_weightZero_restrict : (β ∘ Subtype.val) ∈ weightZero (restrictAut M ∘ Φ) ⊤ ↔ β ∈ weightZero Φ M := by
  have iff {β : P → ℂ_[p]} : IsSemiInvariant (restrictAut M ∘ Φ) ⊤ 1 (β ∘ Subtype.val) ↔ IsSemiInvariant Φ M 1 β := by
    have coe : ∀ᶠ g in 𝓝 1, ∀ γ : M, (restrictAut M (Φ g) γ : P) = Φ g γ :=
      (eventually_mem_iff small).mono fun g h γ => by rw [restrictAut]; split; exacts [rfl, absurd h ‹_›]
    refine ⟨fun ⟨h, e⟩ => ⟨⟨continuousOn_iff_continuous_domRestrict.2 (continuousOn_univ.1 h.1),
      fun a ha b hb => h.2 ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial⟩, ?_⟩,
      fun ⟨h, e⟩ => ⟨⟨h.1.domRestrict.continuousOn, fun a _ b _ => h.2 a a.2 b b.2⟩, ?_⟩⟩
    all_goals filter_upwards [coe, e] with g coe e using by simpa [coe] using e
  have : weightZero (restrictAut M ∘ Φ) ⊤ = (weightZero Φ M).map (LinearMap.funLeft _ _ Subtype.val) := by
    rw [weightZero, weightZero, map_span]
    congr 1
    ext b
    obtain ⟨b, rfl⟩ := Subtype.val_injective.surjective_comp_right b
    exact ⟨fun h => ⟨b, iff.1 h, rfl⟩, fun ⟨b, h, e⟩ => e ▸ iff.2 h⟩
  rw [this]
  exact ⟨fun ⟨b, h, e⟩ => mem_weightZero_congr small h fun γ hγ => congrFun e ⟨γ, hγ⟩, fun h => ⟨β, h, rfl⟩⟩

theorem IsSemiInvariant.hasPeriod {c} (h : IsSemiInvariant Φ M c β) (mem : β ∈ weightZero Φ M) (ne : ∃ γ ∈ M, β γ ≠ 0) :
    HasPeriod c := by
  let res := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : M → P)
  obtain ⟨ι, b, -, eq, independent⟩ := exists_linearIndependent' ℂ_[p] fun b : {β | IsSemiInvariant Φ M 1 β} => res b
  obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <| eq.ge <|
    Set.image_eq_range res _ ▸ apply_mem_span_image_of_mem_span res mem
  replace hx {γ} (hγ : γ ∈ M) : β γ = ∑ i ∈ x.support, x i * (b i).1 γ := by
    simpa [Finsupp.sum, res] using (congrFun hx ⟨γ, hγ⟩).symm
  obtain ⟨γ, hγ, ne⟩ := ne
  obtain ⟨i, hi, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx hγ ▸ ne)
  refine ⟨x i, left_ne_zero_of_mul ne, ?_⟩
  filter_upwards [h.2, eventually_mem_iff small, (eventually_all_finset x.support).2 fun i _ => (b i).2.2] with g h iff hb
  refine linearIndependent_iff'ₛ.1 independent _ (fun i => act g (x i)) (c g * x ·) (funext fun ⟨γ, hγ⟩ => ?_) i hi
  obtain ⟨γ, rfl⟩ := (Φ g).surjective γ
  have := h γ ((iff γ).2 hγ)
  rw [hx hγ, hx ((iff γ).2 hγ), map_sum, Finset.sum_congr rfl fun i hi => by rw [map_mul, hb i hi γ ((iff γ).2 hγ)]] at this
  simpa [res, Finset.mul_sum, mul_assoc] using this

end

variable [IsTopologicalGroup P] {ψ : Character p P} [Finite (P ⧸ ψ.ker)]

theorem IsEigenclass.exists_mem_span (small : ∀ᶠ g in 𝓝 1, ∀ γ, γ⁻¹ * Φ g γ ∈ ψ.ker) (h : IsEigenclass ψ β)
    (mem : β ∈ weightZero Φ ψ.ker) :
    ∃ b ∈ span ℂ_[p] {b | IsSemiInvariant Φ ψ.ker 1 b ∧ IsEigenclass ψ b}, ∀ γ ∈ ψ.ker, b γ = β γ := by
  have := Fintype.ofFinite (P ⧸ ψ.ker)
  obtain ⟨π, hπ⟩ : ∃ π : Module.End ℂ_[p] (P → ℂ_[p]), ∀ b, π b = fun γ =>
      ∑ a : P ⧸ ψ.ker, (ψ a.out : PadicAlgCl p) • b (a.out⁻¹ * γ * a.out) :=
    ⟨∑ a : P ⧸ ψ.ker, algebraMap (PadicAlgCl p) ℂ_[p] (ψ a.out) • LinearMap.funLeft _ _ (a.out⁻¹ * · * a.out),
      fun b => by ext γ; simp only [LinearMap.sum_apply, Finset.sum_apply, Algebra.smul_def (A := ℂ_[p])]; rfl⟩
  have conj {γ} (hγ : γ ∈ ψ.ker) (a : P) := ψ.normal_ker.conj_mem' γ hγ a
  refine ⟨(Fintype.card (P ⧸ ψ.ker) : ℂ_[p])⁻¹ • π β,
    smul_mem _ _ (span_mono ?_ (apply_mem_span_image_of_mem_span π mem)), fun γ hγ => ?_⟩
  swap
  · have (a : P) := h a⁻¹ γ hγ
    simp only [inv_inv] at this
    simp [hπ, this]
  rintro _ ⟨b, ⟨hb, invariant⟩, rfl⟩
  have inner {γ} (hγ : γ ∈ ψ.ker) (a δ) (hδ : δ ∈ ψ.ker) : b ((a * δ)⁻¹ * γ * (a * δ)) = b (a⁻¹ * γ * a) := by
    rw [show (a * δ)⁻¹ * γ * (a * δ) = δ⁻¹ * (a⁻¹ * γ * a * δ) by group, hb.2 _ (inv_mem hδ) _ (mul_mem (conj hγ a) hδ),
      hb.2 _ (conj hγ a) _ hδ, hb.map_inv hδ]
    ring
  rw [hπ]
  refine ⟨⟨⟨continuousOn_finsetSum _ fun a _ =>
    (hb.1.comp (by fun_prop) fun γ hγ => conj hγ a.out).const_smul (ψ a.out : PadicAlgCl p),
    fun γ hγ δ hδ => ?_⟩, ?_⟩, fun g γ hγ => ?_⟩
  · simp only [← Finset.sum_add_distrib, ← smul_add, ← hb.2 _ (conj hγ _) _ (conj hδ _)]
    simp only [mul_assoc, mul_inv_cancel_left]
  · filter_upwards [invariant, small, eventually_mem_iff small, (eventually_all (p := fun (a : P ⧸ ψ.ker) (g : LocalGroup p) =>
      g (ψ a.out) = ψ a.out)).2 fun a => (openStabilizer (ψ a.out : PadicAlgCl p)).mem_nhds_one] with g invariant small iff fix γ hγ
    rw [Pi.one_apply, one_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, invariant _ (conj hγ _), ← inner ((iff γ).1 hγ) _ _ (small a.out)]
    exact congrArg₂ _ ((act_coe g _).trans (congrArg _ (fix a))) (by simp)
  · simpa [mul_assoc] using sum_twist ψ (fun a => b (a⁻¹ * γ * a)) (inner hγ) g

theorem mem_weightZero_of_twist {Ψ : LocalGroup p → MulAut P} (hΦ : HasWeights Φ ψ.ker) (hΨ : HasWeights Ψ ψ.ker)
    (occurs : ∃ b ∈ weightZero Ψ ψ.ker, IsEigenclass ψ b ∧ ∃ γ ∈ ψ.ker, b γ ≠ 0)
    (twist : ∀ᶠ g in 𝓝 1, ∃ c : ℂ_[p], ∀ b, IsCharacter ψ.ker b → IsEigenclass ψ b → ∀ γ ∈ ψ.ker, b (Ψ g γ) = c * b (Φ g γ))
    (h : IsEigenclass ψ β) (mem : β ∈ weightZero Φ ψ.ker) : β ∈ weightZero Ψ ψ.ker := by
  obtain ⟨c, twist⟩ := twist.choice
  obtain ⟨b', mem', h', γ, hγ, ne⟩ := occurs
  obtain ⟨e, ⟨he, eigen⟩, ne⟩ : ∃ e, (IsSemiInvariant Ψ ψ.ker 1 e ∧ IsEigenclass ψ e) ∧ e γ ≠ 0 := by
    obtain ⟨b, mem, eq⟩ := h'.exists_mem_span hΨ.1 mem'
    contrapose! ne
    exact eq γ hγ ▸ (span_le (p := LinearMap.ker (LinearMap.proj (φ := fun _ : P => ℂ_[p]) γ))).2 ne mem
  have semi : IsSemiInvariant Φ ψ.ker c e := ⟨he.1, (he.2.and twist).mono fun g h γ hγ => by
    rw [h.1 γ hγ, h.2 e he.1 eigen γ hγ, Pi.one_apply, one_mul]⟩
  have c0 : ∀ᶠ g in 𝓝 1, c g ≠ 0 := semi.2.mono fun g h => left_ne_zero_of_mul (h γ hγ ▸ (map_ne_zero _).2 ne)
  obtain ⟨b, mem, eq⟩ := h.exists_mem_span hΦ.1 mem
  refine mem_weightZero_congr hΨ.1 (span_le.2 (fun b hb => by_contra fun out => ?_) mem) eq
  have period := hΨ.2 (c := fun g => (c g)⁻¹) ⟨hb.1.1, by
    filter_upwards [hb.1.2, twist, c0] with g h twist c0 γ hγ
    simp [h γ hγ, twist b hb.1.1 hb.2 γ hγ, c0]⟩ out
  by_cases mem : e ∈ weightZero Φ ψ.ker
  · exact not_hasPeriod (period.mul (semi.hasPeriod hΦ.1 mem ⟨γ, hγ, ne⟩) (c0.mono fun g h => by field_simp))
  · exact not_hasPeriod_sq (period.mul (hΦ.2 semi mem) (c0.mono fun g h => by field_simp))

end MainClauses.AnabelianReciprocity.ProP.Descent
