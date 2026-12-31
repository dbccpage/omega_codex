import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.GeometricMeans
noncomputable section
open scoped Classical TensorProduct
open Function Filter Topology
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
variable {k X Y M : Type} [CommRing k] [TopologicalSpace X] [TopologicalSpace Y]

variable (k X) in
def schwartzFunctions₃ : Submodule k (X → k) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨.const _, .zero⟩
  add_mem' f g := ⟨f.1.add g.1, f.2.add g.2⟩
  smul_mem' r _ f := ⟨f.1.comp (r • ·), f.2.comp_left (g := (r • ·)) (smul_zero r)⟩

instance {p : ℕ} [Fact p.Prime] [Mean p k] : MeanClosed p (schwartzFunctions₃ k X : Set (X → k)) := ⟨fun v h =>
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun i => (h i).1.eventually_eq x).mono fun y e => by simp [e],
    (h 0).2.mono fun _ ne e => ne (mean_eq_zero (A := k) 0 e)⟩⟩

theorem comp_mem_schwartz_of_isProperMap {f : Y → k} (h : f ∈ schwartzFunctions₃ k Y) {φ : X → Y} (c : IsProperMap φ) : (fun x => f (φ x)) ∈ schwartzFunctions₃ k X :=
  ⟨h.1.comp_continuous c.continuous, .intro' (c.isCompact_preimage h.2) ((isClosed_tsupport f).preimage c.continuous)
    fun _ m => image_eq_zero_of_notMem_tsupport m⟩

theorem mul_mem_schwartzFunctions {f u : X → k} (h : f ∈ schwartzFunctions₃ k X) (c : IsLocallyConstant u) : (fun x => u x * f x) ∈ schwartzFunctions₃ k X := ⟨c.mul h.1, h.2.mul_left⟩

theorem finite_range [Zero M] {f : X → M} (l : IsLocallyConstant f) (c : HasCompactSupport f) : (Set.range f).Finite :=
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  (c.isCompact_range l.continuous).finite_of_discrete

theorem isCompact_fiber [Zero M] {f : X → M} (l : IsLocallyConstant f) (c : HasCompactSupport f) {m} (ne : m ≠ 0) : IsCompact (f ⁻¹' {m}) :=
  c.of_isClosed_subset (l.isClosed_fiber m) fun _ e => subset_tsupport _ (Eq.trans_ne e ne)

variable [T2Space X] [T2Space Y]

theorem indicator_mem_schwartz {U : Set X} (c : IsCompact U) (o : IsOpen U) : U.indicator 1 ∈ schwartzFunctions₃ k X :=
  ⟨(LocallyConstant.charFn k ⟨c.isClosed, o⟩).2, .intro c fun _ m => Set.indicator_of_notMem m _⟩

theorem slice_mem_schwartz {h : X × Y → k} (m : h ∈ schwartzFunctions₃ k _) (x : X) : (fun y => h (x, y)) ∈ schwartzFunctions₃ k Y :=
  ⟨m.1.comp_continuous (by fun_prop), .intro (m.2.image continuous_snd) fun _ n => image_eq_zero_of_notMem_tsupport fun k => n ⟨_, k, rfl⟩⟩

theorem curry_schwartz_locallyConstant_compactSupport {h : X × Y → k} (m : h ∈ schwartzFunctions₃ k _) : IsLocallyConstant (curry h) ∧ HasCompactSupport (curry h) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_,
    .intro (m.2.image continuous_fst) fun _ n => funext fun _ => image_eq_zero_of_notMem_tsupport (f := h) fun k => n ⟨_, k, rfl⟩⟩
  refine ((m.2.image continuous_snd).eventually_forall_of_forall_eventually (P := fun x' y => h (x', y) = h (x, y)) fun y _ => ?_).mono
    fun x' e => funext fun y => ?_
  · filter_upwards [m.1.eventually_eq (x, y), ((slice_mem_schwartz m x).1.comp_continuous continuous_snd).eventually_eq (x, y)] with z a b
    exact a.trans b.symm
  · by_cases n : y ∈ Prod.snd '' tsupport h
    · exact e y n
    · have this (x) : h (x, y) = 0 := image_eq_zero_of_notMem_tsupport fun k => n ⟨_, k, rfl⟩
      simp [this]

theorem prod_mem_schwartz {f : X → k} {g : Y → k} (hf : f ∈ schwartzFunctions₃ k X) (hg : g ∈ schwartzFunctions₃ k Y) : (fun z => f z.1 * g z.2) ∈ schwartzFunctions₃ k (X × Y) :=
  ⟨(hf.1.comp_continuous continuous_fst).mul (hg.1.comp_continuous continuous_snd), .intro (IsCompact.prod hf.2 hg.2) fun _ n => by
    rcases not_and_or.1 n with n | n <;> simp [image_eq_zero_of_notMem_tsupport n]⟩

variable (k X Y) in
def schwartzProdBilinear : schwartzFunctions₃ k X →ₗ[k] schwartzFunctions₃ k Y →ₗ[k] schwartzFunctions₃ k (X × Y) := .mk₂ k (fun f g => ⟨_, prod_mem_schwartz f.2 g.2⟩)
  (by intros; ext; simp [add_mul]) (by intros; ext; simp [mul_assoc]) (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_left_comm])

@[simp] theorem schwartzProdBilinear_apply (f g z) : (schwartzProdBilinear k X Y f g).1 z = f.1 z.1 * g.1 z.2 := rfl

theorem isTensorProduct_schwartzProdBilinear {k : Type} [Field k] : IsTensorProduct (schwartzProdBilinear k X Y) := by
  refine ⟨(injective_iff_map_eq_zero (TensorProduct.lift (schwartzProdBilinear k X Y))).2 fun z e => ?_, fun h => ?_⟩
  · let b := Module.Basis.ofVectorSpace k (schwartzFunctions₃ k Y)
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b z
    refine Finset.sum_eq_zero fun i m => ?_
    suffices c i = 0 by simp [this]
    ext x
    refine linearIndependent_iff'.1 b.linearIndependent c.support (fun i => (c i).1 x) ?_ i m
    ext y
    simpa [Finsupp.sum] using congrArg (·.1 (x, y)) e
  · obtain ⟨l, c⟩ := curry_schwartz_locallyConstant_compactSupport h.2
    have := ((finite_range l c).diff (t := {0})).fintype
    refine ⟨∑ g : ↥(Set.range (curry h.1) \ {0}), ⟨_, indicator_mem_schwartz (isCompact_fiber l c g.2.2) (l _)⟩ ⊗ₜ
      ⟨g.1, by obtain ⟨x, e⟩ := g.2.1; exact e ▸ slice_mem_schwartz h.2 x⟩, ?_⟩
    ext ⟨x, y⟩
    simp only [map_sum, TensorProduct.lift.tmul, Submodule.coe_sum, Finset.sum_apply, schwartzProdBilinear_apply]
    by_cases z : curry h.1 x = 0
    · exact (Finset.sum_eq_zero fun g _ => by simp [z, Ne.symm g.2.2]).trans (congrFun z y).symm
    · rw [Fintype.sum_eq_single ⟨_, ⟨x, rfl⟩, z⟩ fun g ne => by simp [show curry h.1 x ≠ g from fun e => ne (Subtype.ext e.symm)]]
      simp

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
