import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.OrdinaryReduction
noncomputable section
open scoped Classical Pointwise TensorProduct
open Filter Topology Function
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeModel
open _root_.ArtinAllFields.Ch _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFields.Cx.BorelIwasawa _root_.ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
variable {p N : ℕ} [Fact p.Prime] {K O L C V U G : Type} [Field K] [NumberField K] [CommRing O] [Field L] [Field C] [Algebra O L] [Algebra L C]
  [AddCommGroup V] [Module C V] [AddCommGroup U] [Module C U] [TopologicalSpace G] {T : Set (Pl K)}

variable (O L G) in
def cts : Submodule L (G → L) where
  carrier := {g | ∀ a r, ∀ᶠ x in 𝓝 a, ∃ o, algebraMap O L o = r * (g x - g a)}
  zero_mem' _ _ := .of_forall fun _ => ⟨0, by simp⟩
  add_mem' f g a r := ((f a r).and (g a r)).mono fun _ ⟨⟨o, x⟩, o', y⟩ => ⟨o + o', by rw [map_add, x, y, Pi.add_apply, Pi.add_apply]; ring⟩
  smul_mem' s _ f a r := by simpa only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc] using f a (r * s)

def tensorMul (c : V →ₗ[C] G → C) (j : U →ₗ[C] G → C) : V ⊗[C] U →ₗ[C] G → C := TensorProduct.lift ((LinearMap.mul C _).compl₁₂ c j)

theorem tensorMul_tmul (c : V →ₗ[C] G → C) (j : U →ₗ[C] G → C) (l u a) : tensorMul c j (l ⊗ₜ u) a = c l a * j u a := rfl

theorem tensorMul_injective {c : V →ₗ[C] G → C} {j : U →ₗ[C] G → C} (dense : ∀ l a, (∀ᶠ x in 𝓝 a, c l x = 0) → l = 0) (inj : Injective j)
    (lc : ∀ u, IsLocallyConstant (j u)) : Injective (tensorMul c j) := (injective_iff_map_eq_zero _).2 fun x z => by
  have B := Module.Free.chooseBasis C V
  obtain ⟨u, rfl⟩ := TensorProduct.eq_repr_basis_left B x
  have k (a) : ∑ i ∈ u.support, j (u i) a • B i = 0 := dense _ a <| (u.support.eventually_all.2 fun i _ => (lc (u i)).eventually_eq a).mono fun x h => by
    refine .trans ?_ (congrFun z x)
    simp only [Finsupp.sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i m => by rw [tensorMul_tmul, h i m, map_smul, mul_comm]; rfl
  refine Finset.sum_eq_zero fun i m => ?_
  simp only [(injective_iff_map_eq_zero _).1 inj (u i) (funext fun a => linearIndependent_iff'.1 B.linearIndependent _ _ (k a) i m), TensorProduct.tmul_zero]

structure Sm (ξ : standardFlagStabilizer p N T → C) (F : GA K N → C) : Prop where
  lc : IsLocallyConstant F
  eqv : ∀ a b, ξ b * F (a * b) = F a
  cpt : ∃ Y, IsCompact Y ∧ ∀ a, F a ≠ 0 → ∃ b : standardFlagStabilizer p N T, a * b ∈ Y

variable (D : Dat p N O C T) {ξ : standardFlagStabilizer p N T → C} (hψ : ∀ b, D.ψ b = D.e (D.χ b) * ξ b)

include hψ in
theorem mem_range [FiniteDimensional C V] {c : V →ₗ[C] GA K N → C} {j : U →ₗ[C] GA K N → C} (hc : D.𝔄 = c.range)
    (dense : ∀ l a, (∀ᶠ x in 𝓝 a, c l x = 0) → l = 0) (onto : ∀ F, Sm ξ F → ∃ u, j u = F) {f} (m : f ∈ D.ps) : D.e ∘ f ∈ (tensorMul c j).range := by
  have this (a) : ∃ l, ∀ᶠ x in 𝓝 a, D.e (f x) = c l x := by
    obtain ⟨α, h, e⟩ := (m.2.1 a).al .id
    obtain ⟨l, rfl⟩ := hc.le h
    exact ⟨l, e⟩
  choose Λ h using this
  have un {a l} (k : ∀ᶠ x in 𝓝 a, D.e (f x) = c l x) : Λ a = l := sub_eq_zero.1 <| dense _ a <| ((h a).and k).mono fun x k => by
    rw [map_sub, Pi.sub_apply, ← k.1, ← k.2, sub_self]
  have lc : IsLocallyConstant Λ := (IsLocallyConstant.iff_eventually_eq _).2 fun a => (h a).eventually_nhds.mono fun _ => un
  have eqv (a b) : Λ a = ξ b • Λ (a * b) := un <| (((continuous_mul_const b.1).tendsto a).eventually (h _)).mono fun x k => by
    rw [D.eqv m, D.eig _ (hc.ge ⟨Λ _, rfl⟩), hψ, map_mul, mul_assoc] at k
    rw [map_smul]; exact ((D.χ b).isUnit.map D.e).mul_left_cancel k
  obtain ⟨Y, cp, su⟩ := m.2.2
  have this (φ : V →ₗ[C] C) : Sm ξ (φ ∘ Λ) := by
    refine ⟨lc.comp φ, fun a b => ((congrArg φ (eqv a b)).trans (φ.map_smul ..)).symm, _, (isCompact_cong (p := p)).mul cp, fun a n => ?_⟩
    by_contra k
    refine n ((congrArg φ (un ?_)).trans φ.map_zero)
    filter_upwards [(continuous_mul_const a⁻¹).tendsto' a 1 (mul_inv_cancel a) ((isOpen_cong (p := p)).mem_nhds (one_mem _))] with x o
    rw [show f x = 0 from by_contra fun z => k ((su x z).imp fun b y => ⟨_, (cong p K N).inv_mem o, _, y, by simp [mul_assoc]⟩)]; simp
  have B := Module.finBasis C V
  choose u e using fun i => onto _ (this (B.coord i))
  refine ⟨∑ i, B i ⊗ₜ u i, funext fun a => ?_⟩
  rw [comp_apply, (h a).self_of_nhds, ← B.sum_repr (Λ a)]
  simp only [map_sum, Finset.sum_apply, tensorMul_tmul, e, map_smul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable [IsDomain O] [IsFractionRing O L]

theorem bounded {g F : G → L} (m : g ∈ cts O L G) (lc : IsLocallyConstant F) {Y} (cp : IsCompact Y) :
    ∃ s : nonZeroDivisors O, ∀ a ∈ Y, IsLocalization.IsInteger O (s.1 • (g a * F a)) := by
  refine cp.induction_on ⟨1, by simp⟩ (fun _ _ le ⟨s, k⟩ => ⟨s, fun a m => k a (le m)⟩) (fun _ _ ⟨s, k⟩ ⟨t, l⟩ => ⟨s * t, ?_⟩) fun a _ => ?_
  · rintro a (m | m) <;> rw [Submonoid.coe_mul, mul_smul]
    · rw [smul_comm]; exact IsLocalization.isInteger_smul (k a m)
    · exact IsLocalization.isInteger_smul (l a m)
  obtain ⟨s, o, e⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors O) (g a * F a)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((lc.eventually_eq a).and (m a (s.1 • F a))), s, fun x ⟨h, o', k⟩ => ⟨o + o', ?_⟩⟩
  simp only [map_add, e, k, h, Algebra.smul_def]; ring

theorem padic_comp_mem_cts [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (κ : ℚ_[p] →+* L) (h : ∀ a : ℤ_[p], κ a = algebraMap O L (algebraMap _ _ a)) {f : G → ℚ_[p]}
    (c : Continuous f) : κ ∘ f ∈ cts O L G := fun a r => by
  obtain ⟨s, o, e⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors O) r
  obtain ⟨z, n, w, k⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) s.1).isAlgebraic.exists_nonzero_dvd s.2
  filter_upwards [(((c.sub (continuous_const (y := f a))).div_const (z : ℚ_[p])).norm.tendsto' a 0 (by simp)).eventually_le_const one_pos] with x l
  obtain ⟨u, l⟩ : ∃ u : ℤ_[p], f x - f a = u * z := ⟨⟨_, l⟩, (div_mul_cancel₀ _ (PadicInt.coe_ne_zero.2 n)).symm⟩
  refine ⟨o * w * algebraMap _ _ u, ?_⟩
  rw [comp_apply, comp_apply, ← map_sub, l]
  simp only [map_mul, h, k, e, Algebra.smul_def]; ring

variable (he : ∀ o, algebraMap L C (algebraMap O L o) = D.e o) (rat : D.𝔄 ≤ .span C {α ∈ D.𝔄 | ∃ g ∈ cts O L (GA K N), algebraMap L C ∘ g = α})
include he rat

theorem lc_mod (I : Ideal O) (ne : I ≠ ⊥) (f) (m : f ∈ D.ps) : IsLocallyConstant (Ideal.Quotient.mk I ∘ f) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  obtain ⟨α, h, e⟩ := (m.2.1 a).al .id
  have : ∀ π : C →ₗ[L] L, π ∘ α ∈ cts O L _ := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ x y π => ?_) (fun z _ _ x π => x (π ∘ₗ .mulLeft L z)) (rat h)
    · rintro _ ⟨-, g, m, rfl⟩ π
      convert Submodule.smul_mem _ (π 1) m; ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]
    · rw [map_comp_add]; exact add_mem (x π) (y π)
  obtain ⟨π, k⟩ := (Algebra.linearMap L C).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap L C).injective)
  replace e : ∀ᶠ x in 𝓝 a, (π ∘ α) x = algebraMap O L (f x) := e.mono fun x e => by rw [comp_apply, ← e, ← he]; exact LinearMap.congr_fun k _
  obtain ⟨c, mc, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  filter_upwards [e, this π a (algebraMap O L c)⁻¹] with x u ⟨o, w⟩
  refine Ideal.Quotient.eq.2 (I.mem_of_dvd ⟨o, IsFractionRing.injective O L ?_⟩ mc)
  rw [map_mul, w, u, e.self_of_nhds, mul_inv_cancel_left₀ (by simpa), map_sub]

include hψ

omit rat in
theorem rat_mem {g F : GA K N → L} (m : g ∈ cts O L _) (al : algebraMap L C ∘ g ∈ D.𝔄) (sm : Sm ξ (algebraMap L C ∘ F)) :
    algebraMap L C ∘ g * algebraMap L C ∘ F ∈ Submodule.span C ((D.e ∘ ·) '' D.ps) := by
  obtain ⟨Y, cp, su⟩ := sm.cpt
  have lc := sm.lc.desc _ _ (algebraMap L C).injective
  obtain ⟨s, bd⟩ := bounded m lc cp
  have eqv (a) (b : standardFlagStabilizer p N T) : g (a * b) * F (a * b) = (D.χ b).1 • (g a * F a) := (algebraMap L C).injective <| by
    have x := D.eig _ al a b
    have y := sm.eqv a b
    simp only [comp_apply] at x y
    simp only [Algebra.smul_def, map_mul, he, x, hψ]; rw [← y]; ring
  have this (a) : ∃ o, algebraMap O L o = s.1 • (g a * F a) := by
    by_cases z : F a = 0
    · exact ⟨0, by simp [z]⟩
    obtain ⟨b, y⟩ := su a (by simpa)
    have := IsLocalization.isInteger_smul (a := (D.χ b)⁻¹.1) (bd _ y)
    rwa [eqv, smul_comm s.1, smul_smul, Units.inv_mul, one_smul] at this
  choose f h using this
  have k (a) : D.e (f a) = D.e s * (algebraMap L C (g a) * algebraMap L C (F a)) := by simp only [← he, h, Algebra.smul_def, map_mul]
  refine (Submodule.smul_mem_iff _ ((map_ne_zero_iff _ D.inj).2 (nonZeroDivisors.coe_ne_zero s))).1 (Submodule.subset_span ⟨f, ⟨fun a b => ?_, fun a => ?_,
    Y, cp, fun a n => su a fun z => n (D.inj ?_)⟩, funext k⟩)
  · refine IsFractionRing.injective O L (.trans ?_ (map_mul _ (D.χ b).1 (f a)).symm)
    rw [h, h, eqv, smul_comm, Algebra.smul_def]
  · refine (LA.base (f := f) (1 : O) ⟨_, D.𝔄.smul_mem (D.e s * algebraMap L C (F a)) al, (lc.eventually_eq a).mono fun x e => ?_⟩).congr (by simp)
    rw [k, e, Pi.smul_apply, smul_eq_mul, comp_apply]; ring
  · rw [k, show algebraMap L C (F a) = 0 from z]; simp

theorem mul_mem_span (hξ : ∀ b, ξ b ∈ (algebraMap L C).fieldRange) {α F} (al : α ∈ D.𝔄) (sm : Sm ξ F) : α * F ∈ Submodule.span C ((D.e ∘ ·) '' D.ps) := by
  refine Submodule.span_induction ?_ (by rw [zero_mul]; exact zero_mem _) (fun _ _ _ _ x y => by rw [add_mul]; exact add_mem x y)
    (fun z _ _ x => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ z x) (rat al)
  rintro _ ⟨al, g, m, rfl⟩
  obtain ⟨Y, cp, su⟩ := sm.cpt
  choose r hr using hξ
  have eqv (a b) : F a = r b • F (a * b) := by rw [Algebra.smul_def, hr, sm.eqv]
  have := isCompact_iff_compactSpace.1 cp
  obtain ⟨E, _, mem⟩ : ∃ E : Submodule L C, FiniteDimensional L E ∧ ∀ a, F a ∈ E := by
    refine ⟨_, .span_of_finite L (sm.lc.comp_continuous (continuous_subtype_val (p := (· ∈ Y)))).range_finite, fun a => ?_⟩
    by_cases z : F a = 0
    · simp [z]
    obtain ⟨b, y⟩ := su a z
    rw [eqv a b]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, y⟩, rfl⟩)
  have B := Module.finBasis L E
  choose π hπ using fun i => (B.coord i).exists_extend
  have e : F = ∑ i, (B i).1 • algebraMap L C ∘ π i ∘ F := funext fun a => by
    refine (congrArg Subtype.val (B.sum_repr ⟨_, mem a⟩)).symm.trans ?_
    rw [Finset.sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← B.coord_apply, ← hπ, Submodule.coe_smul, Algebra.smul_def, mul_comm]; rfl
  rw [e, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ (rat_mem D hψ he m al ⟨(sm.lc.comp _).comp _, fun a b => ?_, Y, cp, fun a n => su a fun z => n (by simp [z])⟩)
  simp only [comp_apply]; rw [eqv a b, map_smul, smul_eq_mul, map_mul, hr]

end ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeModel
