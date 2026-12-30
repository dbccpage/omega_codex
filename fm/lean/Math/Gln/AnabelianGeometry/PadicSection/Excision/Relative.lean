import Gln.AnabelianGeometry.PadicSection.Excision.Patching

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {x₀ : BerkovichPoint X} {l : ℕ} [Fact l.Prime]
  {γ : X.Galois}

namespace Relative
open Set

section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] {f : Module.End K E}
  {M N : Submodule K E} {P Q : Polynomial K}

def HasCharpolyOn (f : Module.End K E) (M : Submodule K E) (P : Polynomial K) : Prop :=
  ∃ (_ : FiniteDimensional K M) (T : Module.End K M), (∀ m, (T m).1 = f m.1) ∧ T.charpoly = P

theorem HasCharpolyOn.apply_mem (h : HasCharpolyOn f M P) {m : E} (hm : m ∈ M) : f m ∈ M := by
  obtain ⟨_, T, hT, -⟩ := h
  exact hT ⟨m, hm⟩ ▸ (T _).2

theorem HasCharpolyOn.of_bijOn (h : HasCharpolyOn f M P) {ν : Module.End K E} (hν : BijOn ν N M)
    (hf : ∀ n ∈ N, f n ∈ N ∧ ν (f n) = f (ν n)) : HasCharpolyOn f N P := by
  obtain ⟨_, T, hT, rfl⟩ := h
  let e : N ≃ₗ[K] M := .ofBijective (ν.restrict hν.mapsTo) hν.bijective
  have := e.symm.finiteDimensional
  refine ⟨this, e.symm.conj T, fun n => ?_, e.symm.charpoly_conj T⟩
  have : T (e n) = e ⟨f n, (hf n n.2).1⟩ := Subtype.ext ((hT _).trans (hf n n.2).2.symm)
  simp [this]

theorem HasCharpolyOn.sup (hM : HasCharpolyOn f M P) (hN : HasCharpolyOn f N Q) (h : Disjoint M N) :
    HasCharpolyOn f (M ⊔ N) (P * Q) := by
  obtain ⟨_, T, hT, rfl⟩ := hM
  obtain ⟨_, U, hU, rfl⟩ := hN
  have inj : Function.Injective (M.subtype.coprod N.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ (by simpa using h)]
    simp
  obtain ⟨e, he⟩ : ∃ e : (M × N) ≃ₗ[K] ↥(M ⊔ N), ∀ m, (e m).1 = m.1.1 + m.2.1 :=
    ⟨(LinearEquiv.ofInjective _ inj).trans (.ofEq _ _ (M.sup_eq_range N).symm), fun _ => rfl⟩
  refine ⟨inferInstance, e.conj (T.prodMap U), fun m => ?_,
    (e.charpoly_conj _).trans (T.charpoly_prodMap U)⟩
  obtain ⟨m, rfl⟩ := e.surjective m
  simp [he, hT, hU]

end

variable {W W' : X.Cover} {S T V : Set (BerkovichPoint X)} {σ δ : X.Galois} {x : BerkovichPoint X}
  {a b τ : BerkovichPoint X → ℚ_[l]}

def pull (V : Set (BerkovichPoint X)) (x₀ : BerkovichPoint X) (σ : X.Galois) :
    Module.End ℚ_[l] (BerkovichPoint X → ℚ_[l]) where
  toFun τ := V.indicator fun x => τ (σ • x) - τ (σ • x₀)
  map_add' a b := funext fun x => by by_cases h : x ∈ V <;> simp [h, add_sub_add_comm]
  map_smul' c a := funext fun x => by by_cases h : x ∈ V <;> simp [h, mul_sub]

theorem pull_of_mem (h : x ∈ V) : pull V x₀ σ τ x = τ (σ • x) - τ (σ • x₀) := by simp [pull, h]

theorem pull_of_notMem (h : x ∉ V) : pull V x₀ σ τ x = 0 := by simp [pull, h]

theorem pull_pull (h₀ : x₀ ∈ V) (hσ : MapsTo (σ • ·) V V) :
    pull V x₀ σ (pull V x₀ δ τ) = pull V x₀ (δ * σ) τ := by
  funext x
  by_cases h : x ∈ V
  · simp [pull_of_mem h, pull_of_mem (hσ h), pull_of_mem (hσ h₀), mul_smul]
  · simp only [pull_of_notMem h]

theorem continuousOn_pull (h : ContinuousOn τ V) (hσ : MapsTo (σ • ·) V V) :
    ContinuousOn (pull V x₀ σ τ) V :=
  ((h.comp (continuous_const_smul σ).continuousOn hσ).sub continuousOn_const).congr
    fun _ hx => pull_of_mem hx

theorem mem_relativeCohomology (h₀ : x₀ ∈ V) (hV : ∀ σ ∈ W.fixingSubgroup, MapsTo (σ • ·) V V) :
    τ ∈ relativeCohomology l W V x₀ ↔ ContinuousOn τ V ∧ (∀ σ ∈ W.fixingSubgroup, pull V x₀ σ τ = τ) ∧
      ∀ σ ∈ W.fixingSubgroup, ∀ w : ValuationSubring X.Ω, IsPlace X.k w → Inertial w σ →
        ∀ x ∈ V, τ (σ • x) = τ x := by
  constructor
  · rintro ⟨hτ, off, base, c, hc, h⟩
    refine ⟨hτ, fun σ hσ => funext fun x => ?_, fun σ hσ w hw hi x hx => ?_⟩
    · by_cases hx : x ∈ V
      · simp [pull_of_mem hx, h σ hσ x hx, h σ hσ x₀ h₀, base]
      · rw [pull_of_notMem hx, off x hx]
    · rw [h σ hσ x hx, hc.2.2.2 w σ hw hi, zero_add]
  · rintro ⟨hτ, inv, inertia⟩
    have h (σ) (hσ : σ ∈ W.fixingSubgroup) (x) (hx : x ∈ V) : τ (σ • x) = τ (σ • x₀) + τ x := by
      rw [← congrFun (inv σ hσ) x, pull_of_mem hx, add_sub_cancel]
    have base : τ x₀ = 0 := by simpa using h 1 (one_mem _) x₀ h₀
    obtain ⟨c, on, off⟩ : ∃ c : X.Galois → ℚ_[l], (∀ σ ∈ W.fixingSubgroup, c σ = τ (σ • x₀)) ∧
        ∀ σ ∉ W.fixingSubgroup, c σ = 0 :=
      ⟨indicator W.fixingSubgroup fun σ => τ (σ • x₀), fun _ h => indicator_of_mem h _,
        fun _ h => indicator_of_notMem h _⟩
    refine ⟨hτ, fun x hx => inv 1 (one_mem _) ▸ pull_of_notMem hx, base, c,
      ⟨?_, off, fun σ hσ δ hδ => ?_, fun w σ hw hi => ?_⟩, fun σ hσ => on σ hσ ▸ h σ hσ⟩
    · exact (hτ.comp (f := fun σ : X.Galois => σ • x₀) (by fun_prop) fun σ hσ => hV σ hσ h₀).congr on
    · rw [on _ (mul_mem hσ hδ), on σ hσ, on δ hδ, mul_smul, h σ hσ _ (hV δ hδ h₀)]
    · by_cases hσ : σ ∈ W.fixingSubgroup
      · rw [on σ hσ, inertia σ hσ w hw hi x₀ h₀, base]
      · exact off σ hσ

variable (l) in
def extendsTo (V : Set (BerkovichPoint X)) (x₀ : BerkovichPoint X) (S : Set (BerkovichPoint X)) :
    Submodule ℚ_[l] (BerkovichPoint X → ℚ_[l]) :=
  .map (pull V x₀ 1)
    { carrier := {g | ContinuousOn g S}
      zero_mem' := continuousOn_const
      add_mem' := ContinuousOn.add
      smul_mem' c _ h := ContinuousOn.const_smul h c }

theorem mem_extendsTo : τ ∈ extendsTo l V x₀ S ↔ ∃ g, ContinuousOn g S ∧ pull V x₀ 1 g = τ := .rfl

theorem pull_mem_extendsTo (h : τ ∈ extendsTo l V x₀ S) (h₀ : x₀ ∈ V) (hV : MapsTo (σ • ·) V V)
    (hS : MapsTo (σ • ·) T S) : pull V x₀ σ τ ∈ extendsTo l V x₀ T := by
  obtain ⟨g, hg, rfl⟩ := mem_extendsTo.1 h
  rw [pull_pull h₀ hV]
  exact ⟨_, hg.comp (continuous_const_smul σ).continuousOn hS, rfl⟩

theorem comp_mem_extendsTo (h : τ ∈ extendsTo l V x₀ S) (h₀ : σ • x₀ = x₀)
    (hV : ∀ x, σ • x ∈ V ↔ x ∈ V) (hS : MapsTo (σ • ·) S S) :
    (fun x => τ (σ • x)) ∈ extendsTo l V x₀ S := by
  obtain ⟨g, hg, rfl⟩ := mem_extendsTo.1 h
  refine ⟨_, hg.comp (continuous_const_smul σ).continuousOn hS, funext fun x => ?_⟩
  by_cases hx : x ∈ V
  · simp [pull_of_mem hx, pull_of_mem ((hV x).2 hx), h₀]
  · rw [pull_of_notMem hx, pull_of_notMem (mt (hV x).1 hx)]

structure AreSheets (W W' : X.Cover) (V : Set (BerkovichPoint X)) (x₀ : BerkovichPoint X)
    (S T : Set (BerkovichPoint X)) : Prop where
  isClosed : IsClosed S ∧ IsClosed T
  union : S ∪ T = univ
  inter : S ∩ T = V
  base : x₀ ∈ V
  le : W'.fixingSubgroup ≤ W.fixingSubgroup
  mul_mem : ∀ σ ∈ W.fixingSubgroup, ∀ δ ∈ W.fixingSubgroup, σ ∉ W'.fixingSubgroup →
    δ ∉ W'.fixingSubgroup → σ * δ ∈ W'.fixingSubgroup
  inertial : ∀ σ ∈ W.fixingSubgroup, ∀ w : ValuationSubring X.Ω, IsPlace X.k w → Inertial w σ →
    σ ∈ W'.fixingSubgroup
  keep : ∀ σ ∈ W'.fixingSubgroup, MapsTo (σ • ·) S S ∧ MapsTo (σ • ·) T T
  swap : ∀ σ ∈ W.fixingSubgroup, σ ∉ W'.fixingSubgroup → MapsTo (σ • ·) S T ∧ MapsTo (σ • ·) T S

namespace AreSheets
variable (h : AreSheets W W' V x₀ S T)
include h

theorem symm : AreSheets W W' V x₀ T S :=
  ⟨h.isClosed.symm, union_comm S T ▸ h.union, inter_comm S T ▸ h.inter, h.base, h.le, h.mul_mem,
    h.inertial, fun σ hσ => (h.keep σ hσ).symm, fun σ hσ hn => (h.swap σ hσ hn).symm⟩

theorem subset : V ⊆ S := h.inter ▸ inter_subset_left

theorem mapsTo (σ) (hσ : σ ∈ W.fixingSubgroup) : MapsTo (σ • ·) V V := by
  rw [← h.inter]
  by_cases h' : σ ∈ W'.fixingSubgroup
  · exact (h.keep σ h').1.inter_inter (h.keep σ h').2
  · exact fun x hx => ⟨(h.swap σ hσ h').2 hx.2, (h.swap σ hσ h').1 hx.1⟩

theorem mapsTo' (σ) (hσ : σ ∈ W'.fixingSubgroup) : MapsTo (σ • ·) V V := h.mapsTo σ (h.le hσ)

theorem apply_eq_base (ha : ContinuousOn a S) (hb : ContinuousOn b T) (hab : ∀ x ∈ V, a x = b x)
    (hx : x ∈ S) : a x = a x₀ := by
  classical
  have : Continuous (S.piecewise a b) := by
    rw [← continuousOn_univ, ← h.union]
    refine (ha.congr (piecewise_eqOn S a b)).union_of_isClosed (hb.congr fun y hy => ?_)
      h.isClosed.1 h.isClosed.2
    by_cases hS : y ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hS, hab y (h.inter ▸ ⟨hS, hy⟩)]
    · exact piecewise_eq_of_notMem _ _ _ hS
  simpa [hx, h.subset h.base] using TotallyDisconnectedSpace.eq_of_continuous _ this x x₀

theorem disjoint : Disjoint (extendsTo l V x₀ S) (extendsTo l V x₀ T) := by
  refine Submodule.disjoint_def.2 fun τ hS hT => funext fun x => ?_
  obtain ⟨a, ha, rfl⟩ := mem_extendsTo.1 hS
  obtain ⟨b, hb, e⟩ := mem_extendsTo.1 hT
  by_cases hx : x ∈ V
  · have := h.apply_eq_base (b := fun y => b y - b x₀ + a x₀) ha (by fun_prop) (fun y hy => by
      have := congrFun e y
      simp only [pull_of_mem hy, one_smul] at this
      rw [this, sub_add_cancel]) (h.subset hx)
    simp [pull_of_mem hx, this]
  · exact pull_of_notMem hx

theorem eq_of_add_eq {a' b' : BerkovichPoint X → ℚ_[l]} (ha : a ∈ extendsTo l V x₀ S)
    (hb : b ∈ extendsTo l V x₀ T) (ha' : a' ∈ extendsTo l V x₀ S) (hb' : b' ∈ extendsTo l V x₀ T)
    (e : a + b = a' + b') : a = a' :=
  have e' : a - a' = b' - b := by linear_combination e
  sub_eq_zero.1 (Submodule.disjoint_def.1 h.disjoint _ (sub_mem ha ha') (e' ▸ sub_mem hb' hb))

theorem exists_add_eq (hl : l ≠ p) (hτ : τ ∈ relativeCohomology l W' V x₀) :
    ∃ a ∈ extendsTo l V x₀ S, ∃ b ∈ extendsTo l V x₀ T, a + b = τ := by
  obtain ⟨a, b, ha, hb, e⟩ :=
    hasPatching_padic X hl S T τ h.isClosed.1 h.isClosed.2 h.union (h.inter ▸ hτ.1)
  rw [h.inter] at e
  refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, funext fun x => ?_⟩
  rw [← map_add]
  by_cases hx : x ∈ V
  · simp only [pull_of_mem hx, one_smul, Pi.add_apply, ← e x hx, ← e x₀ h.base, hτ.2.2.1, sub_zero]
  · rw [pull_of_notMem hx, hτ.2.1 x hx]

theorem apply_smul_of_fixed (ha : a ∈ extendsTo l V x₀ S) (hσ : σ ∈ W'.fixingSubgroup)
    (inv : pull V x₀ σ a = a) {z : BerkovichPoint X} (hz : z ∈ S) (fixed : σ • z = z) (hx : x ∈ V) :
    a (σ • x) = a x := by
  obtain ⟨g, hg, rfl⟩ := mem_extendsTo.1 ha
  rw [pull_pull h.base (h.mapsTo' σ hσ), one_mul] at inv
  have const (y) (hy : y ∈ V) : g (σ • y) - g y = g (σ • x₀) - g x₀ := by
    have := congrFun inv y
    simp only [pull_of_mem hy, one_smul] at this
    linear_combination this
  have := h.apply_eq_base (a := fun y => g (σ • y) - g y)
    ((hg.comp (continuous_const_smul σ).continuousOn (h.keep σ hσ).1).sub hg) continuousOn_const const hz
  simp only [fixed] at this
  simp only [pull_of_mem hx, pull_of_mem (h.mapsTo' σ hσ hx), one_smul]
  linear_combination const x hx - this

theorem mem_of_add_mem (ha : a ∈ extendsTo l V x₀ S) (hb : b ∈ extendsTo l V x₀ T)
    (hab : a + b ∈ relativeCohomology l W' V x₀) : a ∈ relativeCohomology l W' V x₀ := by
  rw [mem_relativeCohomology h.base h.mapsTo'] at hab ⊢
  simp only [map_add] at hab
  have inv (σ) (hσ : σ ∈ W'.fixingSubgroup) : pull V x₀ σ a = a :=
    h.eq_of_add_eq (pull_mem_extendsTo ha h.base (h.mapsTo' σ hσ) (h.keep σ hσ).1)
      (pull_mem_extendsTo hb h.base (h.mapsTo' σ hσ) (h.keep σ hσ).2) ha hb (hab.2.1 σ hσ)
  refine ⟨?_, inv, fun σ hσ w hw hi x hx => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := mem_extendsTo.1 ha
    exact continuousOn_pull (hg.mono h.subset) (h.mapsTo 1 (one_mem _))
  obtain ⟨z, -, fixed⟩ := BerkovichPoint.exists_of_isPlace hw
  obtain hz | hz : z ∈ S ∪ T := h.union ▸ mem_univ z
  · exact h.apply_smul_of_fixed ha hσ (inv σ hσ) hz (fixed σ hi) hx
  · have := h.symm.apply_smul_of_fixed hb hσ (by simpa [inv σ hσ] using hab.2.1 σ hσ) hz (fixed σ hi) hx
    simpa [this] using hab.2.2 σ hσ w hw hi x hx

theorem relativeCohomology_eq_sup (hl : l ≠ p) : relativeCohomology l W' V x₀ =
    extendsTo l V x₀ S ⊓ relativeCohomology l W' V x₀ ⊔
      extendsTo l V x₀ T ⊓ relativeCohomology l W' V x₀ := by
  refine le_antisymm (fun τ hτ => ?_) (sup_le inf_le_right inf_le_right)
  obtain ⟨a, ha, b, hb, rfl⟩ := h.exists_add_eq hl hτ
  exact Submodule.add_mem_sup ⟨ha, h.mem_of_add_mem ha hb hτ⟩
    ⟨hb, h.symm.mem_of_add_mem hb ha (add_comm a b ▸ hτ)⟩

theorem relativeCohomology_le : relativeCohomology l W V x₀ ≤ relativeCohomology l W' V x₀ := by
  intro τ hτ
  obtain ⟨hτ, inv, inertia⟩ := (mem_relativeCohomology h.base h.mapsTo).1 hτ
  exact (mem_relativeCohomology h.base h.mapsTo').2
    ⟨hτ, fun σ hσ => inv σ (h.le hσ), fun σ hσ => inertia σ (h.le hσ)⟩

variable (hδ : δ ∈ W.fixingSubgroup) (hδ' : δ ∉ W'.fixingSubgroup)
include hδ hδ'

theorem pull_mem (ha : a ∈ extendsTo l V x₀ S) : pull V x₀ δ a ∈ extendsTo l V x₀ T :=
  pull_mem_extendsTo ha h.base (h.mapsTo δ hδ) (h.swap δ hδ hδ').2

theorem pull_eq_of_add_mem (ha : a ∈ extendsTo l V x₀ S) (hb : b ∈ extendsTo l V x₀ T)
    (hab : a + b ∈ relativeCohomology l W V x₀) : pull V x₀ δ a = b :=
  h.symm.eq_of_add_eq (h.pull_mem hδ hδ' ha) (h.symm.pull_mem hδ hδ' hb) hb ha <| by
    rw [← map_add, ((mem_relativeCohomology h.base h.mapsTo).1 hab).2.1 δ hδ, add_comm]

theorem add_pull_mem (ha : a ∈ relativeCohomology l W' V x₀) :
    a + pull V x₀ δ a ∈ relativeCohomology l W V x₀ := by
  obtain ⟨ha, inv, inertia⟩ := (mem_relativeCohomology h.base h.mapsTo').1 ha
  have other (σ) (hσ : σ ∈ W.fixingSubgroup) (hσ' : σ ∉ W'.fixingSubgroup) :
      pull V x₀ σ a = pull V x₀ δ a := by
    rw [← inv_mul_cancel_right σ δ, ← pull_pull h.base (h.mapsTo δ hδ),
      inv _ (h.mul_mem σ hσ _ (inv_mem hδ) hσ' (mt inv_mem_iff.1 hδ'))]
  refine (mem_relativeCohomology h.base h.mapsTo).2
    ⟨ha.add (continuousOn_pull ha (h.mapsTo δ hδ)), fun σ hσ => ?_, fun σ hσ w hw hi x hx => ?_⟩
  · rw [map_add, pull_pull h.base (h.mapsTo σ hσ)]
    by_cases hσ' : σ ∈ W'.fixingSubgroup
    · rw [inv σ hσ', other _ (Subgroup.mul_mem _ hδ hσ) (mt (mul_mem_cancel_right hσ').1 hδ')]
    · rw [other σ hσ hσ', inv _ (h.mul_mem δ hδ σ hσ hδ' hσ'), add_comm]
  · have hw' := (isPlace_smul_iff δ).2 hw
    have conj := inertia _ (h.inertial _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hδ hσ) (inv_mem hδ))
      _ hw' (inertial_conj hi δ)) _ hw' (inertial_conj hi δ) _ (h.mapsTo δ hδ hx)
    simp only [mul_smul, inv_smul_smul] at conj
    simp only [Pi.add_apply, pull_of_mem hx, pull_of_mem (h.mapsTo σ hσ hx), conj,
      inertia σ (h.inertial σ hσ w hw hi) w hw hi x hx]

variable (hl : l ≠ p) {f : Module.End ℚ_[l] (BerkovichPoint X → ℚ_[l])} {R : Polynomial ℚ_[l]}
  (hS : ∀ a ∈ extendsTo l V x₀ S, f a ∈ extendsTo l V x₀ S)
  (hT : ∀ a ∈ extendsTo l V x₀ T, f a ∈ extendsTo l V x₀ T)
  (hR : HasCharpolyOn f (relativeCohomology l W V x₀) R)
include hl hS hT hR

theorem hasCharpolyOn_sheet :
    HasCharpolyOn f (extendsTo l V x₀ S ⊓ relativeCohomology l W' V x₀) R := by
  refine hR.of_bijOn (ν := 1 + pull V x₀ δ) ⟨fun a ha => h.add_pull_mem hδ hδ' ha.2,
    fun a ha b hb => h.eq_of_add_eq ha.1 (h.pull_mem hδ hδ' ha.1) hb.1 (h.pull_mem hδ hδ' hb.1),
    fun τ hτ => ?_⟩ fun a ha => ?_
  · obtain ⟨a, ha, b, hb, rfl⟩ := h.exists_add_eq hl (h.relativeCohomology_le hτ)
    exact ⟨a, ⟨ha, h.mem_of_add_mem ha hb (h.relativeCohomology_le hτ)⟩,
      congrArg (a + ·) (h.pull_eq_of_add_mem hδ hδ' ha hb hτ)⟩
  · have hτ := hR.apply_mem (h.add_pull_mem hδ hδ' ha.2)
    have hb := hT _ (h.pull_mem hδ hδ' ha.1)
    rw [map_add] at hτ
    exact ⟨⟨hS a ha.1, h.mem_of_add_mem (hS a ha.1) hb (h.relativeCohomology_le hτ)⟩,
      by simp [h.pull_eq_of_add_mem hδ hδ' (hS a ha.1) hb hτ]⟩

theorem hasCharpolyOn_sq : HasCharpolyOn f (relativeCohomology l W' V x₀) (R ^ 2) := by
  rw [h.relativeCohomology_eq_sup hl, sq]
  exact (h.hasCharpolyOn_sheet hδ hδ' hl hS hT hR).sup (h.symm.hasCharpolyOn_sheet hδ hδ' hl hT hS hR)
    (h.disjoint.mono inf_le_left inf_le_left)

end AreSheets

theorem exists_mean : ∃ μ : (ℤ → ZMod 2) → ZMod 2, ∀ s : ℤ → ZMod 2,
    (∃ N : ℕ, Odd N ∧ Function.Periodic s N) →
      μ (fun i => s (i + 1)) = μ s ∧ ∀ c, μ (fun i => s i + c) = μ s + c := by
  refine ⟨fun s => ∑ i ∈ .range (sInf {N : ℕ | Odd N ∧ Function.Periodic s N}), s i, fun s hs => ?_⟩
  have shift (N : ℤ) : Function.Periodic (fun i => s (i + 1)) N ↔ Function.Periodic s N :=
    ⟨fun h => by simpa using h.sub_const 1, fun h => h.add_const 1⟩
  have add (N : ℤ) (c) : Function.Periodic (fun i => s i + c) N ↔ Function.Periodic s N := by simp
  simp only [shift, add]
  obtain ⟨odd, periodic⟩ := Nat.sInf_mem (s := {N : ℕ | Odd N ∧ Function.Periodic s N}) hs
  generalize sInf {N : ℕ | Odd N ∧ Function.Periodic s N} = N at odd periodic ⊢
  refine ⟨?_, fun c => by simp [Finset.sum_add_distrib, ZMod.natCast_eq_one_iff_odd.2 odd]⟩
  simpa [periodic.eq] using
    (Finset.sum_range_succ' (fun i : ℕ => s i) N).symm.trans (Finset.sum_range_succ _ N)

variable (V) in
def sheet (ε : BerkovichPoint X → ZMod 2) (c : ZMod 2) : Set (BerkovichPoint X) := {x | x ∉ V → ε x = c}

theorem isClosed_sheet {ε : BerkovichPoint X → ZMod 2} (hV : IsClosed V) (hε : ContinuousOn ε Vᶜ)
    (c : ZMod 2) : IsClosed (sheet V ε c) := by
  convert (hε.isOpen_inter_preimage hV.isOpen_compl (isOpen_discrete {c}ᶜ)).isClosed_compl
  ext x
  simp [sheet]

theorem mapsTo_sheet {ε : BerkovichPoint X → ZMod 2} {d : ZMod 2} (hV : ∀ x, σ • x ∈ V ↔ x ∈ V)
    (hε : ∀ x ∉ V, ε (σ • x) = ε x + d) (c : ZMod 2) :
    MapsTo (σ • ·) (sheet V ε c) (sheet V ε (c + d)) :=
  fun x hx h => by rw [hε x (mt (hV x).2 h), hx (mt (hV x).2 h)]

end Relative

open Relative

variable {Z Z' : X.Cover} {v : ValuationSubring X.Ω} {y : X.Ω} {R : Polynomial ℚ_[l]}

omit [Fact l.Prime] in
open Classical in
theorem IsDoubleCoverAt.exists_invariant_split (hZ : IsDoubleCoverAt Z Z' v) (hl : Odd l)
    (hγ : γ ∈ decomposition Z' v) (hpro : IsProElement l γ) :
    ∃ ε : BerkovichPoint X → ZMod 2, ContinuousOn ε (pointsOver (Z ⊔ X.geometric) v)ᶜ ∧
      ∀ x ∉ pointsOver (Z ⊔ X.geometric) v, ε (γ • x) = ε x ∧ ∀ σ ∈ (Z ⊔ X.geometric).fixingSubgroup,
        ε (σ • x) = ε x + if σ ∈ Z'.fixingSubgroup then 0 else 1 := by
  obtain ⟨ε, hε, split⟩ := hZ.split
  obtain ⟨μ, hμ⟩ := exists_mean
  have le := le_iff_fixingSubgroup_le.1 hZ.le
  have stable {δ x} (hδ : δ ∈ decomposition Z' v) (hx : x ∉ pointsOver (Z ⊔ X.geometric) v) :
      δ • x ∉ pointsOver (Z ⊔ X.geometric) v := mt (smul_mem_pointsOver_of_smul_eq (le hδ.1) hδ.2).1 hx
  have near (x) (hx : x ∉ pointsOver (Z ⊔ X.geometric) v) :
      ∀ᶠ y in 𝓝 x, ∀ i : ℤ, ε (γ ^ i • y) = ε (γ ^ i • x) := by
    have compact : IsCompact (decomposition Z' v : Set X.Galois) :=
      ((InfiniteGalois.fixingSubgroup_isClosed Z').inter (isClosed_stabilizer v)).isCompact
    refine (compact.eventually_forall_of_forall_eventually (P := fun y δ => ε (δ • y) = ε (δ • x))
      fun δ hδ => ?_).mono fun y hy i => hy _ (zpow_mem hγ i)
    have : ∀ᶠ y in 𝓝 (δ • x), ε y = ε (δ • x) :=
      hε.continuousAt ((isClosed_pointsOver _ v).isOpen_compl.mem_nhds (stable hδ hx))
        ((isOpen_discrete {ε (δ • x)}).mem_nhds rfl)
    filter_upwards [((continuous_snd.smul continuous_fst).tendsto (x, δ)).eventually this,
      ((continuous_snd.smul (continuous_const (y := x))).tendsto (x, δ)).eventually this] with q h h'
    exact h.trans h'.symm
  refine ⟨fun x => μ fun i => ε (γ ^ i • x), fun x hx => ?_, fun x hx => ?_⟩
  · exact (continuousAt_const.congr ((near x hx).mono fun y hy =>
      congrArg μ (funext hy).symm)).continuousWithinAt
  obtain ⟨n, hn⟩ := ((Tendsto.smul_const hpro x).eventually (near x hx)).exists
  obtain ⟨shift, add⟩ := hμ (fun i => ε (γ ^ i • x))
    ⟨l ^ n, hl.pow, fun i => by simpa only [zpow_add, zpow_natCast, mul_smul] using hn i⟩
  refine ⟨by simpa only [zpow_add_one, mul_smul] using shift, fun σ hσ => ?_⟩
  refine (congrArg μ (funext fun i => ?_)).trans (add _)
  have hi := zpow_mem hγ i
  have hi' : γ ^ i ∈ Z'.fixingSubgroup := hi.1
  obtain ⟨h₁, h₂⟩ := mem_fixingSubgroup_sup.1 hσ
  have := split (γ ^ i * σ * (γ ^ i)⁻¹) (mem_fixingSubgroup_sup.2 ⟨mul_mem (mul_mem (le hi') h₁)
    (inv_mem (le hi')), (normal_fixingSubgroup _).conj_mem σ h₂ _⟩) _ (stable hi hx)
  rw [mul_mem_cancel_right (inv_mem hi'), mul_mem_cancel_left hi', mul_smul, mul_smul,
    inv_smul_smul] at this
  split_ifs with h
  · rw [this.2 h, add_zero]
  · exact (by decide : ∀ a b : ZMod 2, a ≠ b → a = b + 1) _ _ (mt this.1 h)

theorem IsDoubleCoverAt.mul_mem_of_notMem (hZ : IsDoubleCoverAt Z Z' v) (hv : X.IsTypeTwo v)
    {σ δ : X.Galois} (hσ : σ ∈ (Z ⊔ X.geometric).fixingSubgroup)
    (hδ : δ ∈ (Z ⊔ X.geometric).fixingSubgroup) (hσ' : σ ∉ Z'.fixingSubgroup)
    (hδ' : δ ∉ Z'.fixingSubgroup) : σ * δ ∈ Z'.fixingSubgroup := by
  obtain ⟨ε, -, split⟩ := hZ.split
  obtain ⟨w, hw⟩ := X.exists_isPlace
  obtain ⟨x, hx, -⟩ := exists_fixed_notMem_pointsOver hv (Z ⊔ X.geometric) hw
  rw [← split _ (mul_mem hσ hδ) x hx, mul_smul]
  exact (by decide : ∀ a b c : ZMod 2, a ≠ b → b ≠ c → a = c) _ _ _
    (mt (split σ hσ _ (mt (smul_mem_pointsOver hδ).1 hx)).1 hσ') (mt (split δ hδ x hx).1 hδ')

theorem IsDoubleCoverAt.pointsOver_eq (hZ : IsDoubleCoverAt Z Z' x₀.ring) (hv : X.IsTypeTwo x₀.ring) :
    pointsOver (Z' ⊔ X.geometric) x₀.ring = pointsOver (Z ⊔ X.geometric) x₀.ring := by
  refine subset_antisymm (fun x hx f hf => hx f (sup_le_sup_right hZ.le _ hf)) fun x hx => ?_
  obtain ⟨σ, hσ, rfl⟩ := mem_pointsOver_iff.1 hx
  obtain ⟨δ, hδ, hδ'⟩ := hZ.inert
  obtain ⟨hδ, fixed⟩ := mem_decomposition.1 hδ
  rw [mem_pointsOver_iff]
  by_cases hσ' : σ ∈ Z'.fixingSubgroup
  · exact ⟨σ, mem_fixingSubgroup_sup.2 ⟨hσ', (mem_fixingSubgroup_sup.1 hσ).2⟩, rfl⟩
  · refine ⟨σ * δ, mem_fixingSubgroup_sup.2 ⟨hZ.mul_mem_of_notMem hv hσ hδ hσ' hδ',
      (mem_fixingSubgroup_sup.1 (mul_mem hσ hδ)).2⟩, ?_⟩
    rw [mul_smul, BerkovichPoint.ring_injective ((x₀.ring_smul δ).trans fixed)]

theorem HasRelativeCharpoly.sq (hv : X.IsTypeTwo x₀.ring) (hZ : IsDoubleCoverAt Z Z' x₀.ring)
    (hl : p < l) (hγ : γ ∈ decomposition Z' x₀.ring) (hpro : IsProElement l γ)
    (hy : IsSplitKummer (Z ⊔ X.geometric) x₀.ring γ y)
    (h : HasRelativeCharpoly (Z ⊔ X.geometric ⊔ X.F⟮y⟯) (pointsOver (Z ⊔ X.geometric) x₀.ring) x₀ γ R) :
    HasRelativeCharpoly (Z' ⊔ X.geometric ⊔ X.F⟮y⟯) (pointsOver (Z' ⊔ X.geometric) x₀.ring) x₀ γ
      (R ^ 2) := by
  have odd : Odd l := (Fact.out : l.Prime).odd_of_ne_two ((Fact.out : p.Prime).two_le.trans_lt hl).ne'
  obtain ⟨ε, hε, split⟩ := hZ.exists_invariant_split odd hγ hpro
  obtain ⟨δ, hδ, hδ'⟩ := hZ.inert
  have le := le_iff_fixingSubgroup_le.1 hZ.le
  have mem {σ} : σ ∈ (Z' ⊔ X.geometric ⊔ X.F⟮y⟯).fixingSubgroup ↔
      σ ∈ (Z ⊔ X.geometric ⊔ X.F⟮y⟯).fixingSubgroup ∧ σ ∈ Z'.fixingSubgroup := by
    simp only [mem_fixingSubgroup_sup]
    exact ⟨fun h => ⟨⟨⟨le h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩
  have below {σ} (hσ : σ ∈ (Z ⊔ X.geometric ⊔ X.F⟮y⟯).fixingSubgroup) := (mem_fixingSubgroup_sup.1 hσ).1
  have maps {σ} (hσ : σ ∈ (Z ⊔ X.geometric ⊔ X.F⟮y⟯).fixingSubgroup) :=
    mapsTo_sheet (fun _ => smul_mem_pointsOver (below hσ)) fun x hx => (split x hx).2 σ (below hσ)
  rw [hZ.pointsOver_eq hv]
  let V := pointsOver (Z ⊔ X.geometric) x₀.ring
  have sheets : AreSheets (Z ⊔ X.geometric ⊔ X.F⟮y⟯) (Z' ⊔ X.geometric ⊔ X.F⟮y⟯) V x₀
      (sheet V ε 0) (sheet V ε 1) :=
    { isClosed := by constructor <;> exact isClosed_sheet (isClosed_pointsOver _ _) hε _
      union := Set.eq_univ_of_forall fun x =>
        ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (ε x)).imp (fun h _ => h) fun h _ => h
      inter := Set.ext fun x => ⟨fun h => by_contra fun hx => zero_ne_one ((h.1 hx).symm.trans (h.2 hx)),
        fun h => ⟨absurd h, absurd h⟩⟩
      base := fun _ _ h => h
      le := fun _ h => (mem.1 h).1
      mul_mem := fun σ hσ τ hτ hσ' hτ' => mem.2 ⟨mul_mem hσ hτ, hZ.mul_mem_of_notMem hv (below hσ)
        (below hτ) (fun h => hσ' (mem.2 ⟨hσ, h⟩)) fun h => hτ' (mem.2 ⟨hτ, h⟩)⟩
      inertial := fun σ hσ w hw hi => mem.2 ⟨hσ, le_universalCover_iff.1 hZ.isEtale.le w σ hw hi⟩
      keep := fun σ hσ => by
        have := maps (mem.1 hσ).1
        simp only [(mem.1 hσ).2, ↓reduceIte] at this
        exact ⟨this 0, this 1⟩
      swap := fun σ hσ hσ' => by
        have := maps hσ
        simp only [mt (fun h => mem.2 ⟨hσ, h⟩) hσ', ↓reduceIte] at this
        exact ⟨this 0, this 1⟩ }
  obtain ⟨fixing, fixed⟩ := mem_decomposition.1 (inv_mem hγ)
  have hV (x) : γ⁻¹ • x ∈ V ↔ x ∈ V := smul_mem_pointsOver_of_smul_eq (le fixing) fixed
  have stable (c a) (ha : a ∈ extendsTo l V x₀ (sheet V ε c)) :=
    comp_mem_extendsTo ha (BerkovichPoint.ring_injective ((x₀.ring_smul _).trans fixed)) hV fun x hx h => by
      rw [← (split _ h).1, smul_inv_smul, hx (mt (hV x).2 h)]
  obtain ⟨finite, T, hT, hR⟩ := h
  obtain ⟨finite', T', hT', hR'⟩ := sheets.hasCharpolyOn_sq (δ := δ) (f := .funLeft ℚ_[l] ℚ_[l] (γ⁻¹ • ·))
    (mem_fixingSubgroup_sup.2 ⟨hδ.1, mem_fixingSubgroup_adjoin.2 fun _ h => h ▸ hy.split δ hδ⟩)
    (fun h => hδ' (mem.1 h).2) hl.ne' (stable 0) (stable 1) ⟨finite, T, fun τ => funext (hT τ), hR⟩
  exact ⟨finite', T', fun τ => congrFun (hT' τ), hR'⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision
