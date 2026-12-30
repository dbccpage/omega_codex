import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open scoped commutatorElement
theorem commutator_mul_mul_eq_of_commute {G : Type} [Group G] {x y b c : G} (h : Commute b x) (h' : Commute b (c * y)) (k : Commute c x) (k' : Commute c y) : ⁅b * x, c * y⁆ = ⁅x, y⁆ := by
  calc _ = b * (x * (c * y) * x⁻¹) * b⁻¹ * y⁻¹ * c⁻¹ := by group
    _ = x * (c * (y * x⁻¹ * y⁻¹) * c⁻¹) := by rw [((h.mul_right h').mul_right h.inv_right).mul_inv_cancel]; group
    _ = _ := by rw [((k'.mul_right k.inv_right).mul_right k'.inv_right).mul_inv_cancel]; group
variable {p : ℕ} [Fact p.Prime] {Γ : Type} {ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
theorem eq_of_forall_dual_apply_eq {V : Type} [AddCommGroup V] [Module ℂ_[p] V] {v w : V} (h : ∀ l : Dual ℂ_[p] V, l v = l w) : v = w :=
  sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by rw [map_sub, h, sub_self])
variable (ζ) in
def functionalOnModuleMaps {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [Module.Finite ℂ_[p] V] (F : Γ → V) : V := (evalEquiv ℂ_[p] V).symm (ζ ∘ₗ LinearMap.pi fun e => Dual.eval ℂ_[p] V (F e))
theorem dual_apply_functionalOnModuleMaps {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [Module.Finite ℂ_[p] V] (F : Γ → V) (l : Dual ℂ_[p] V) : l (functionalOnModuleMaps ζ F) = ζ fun e => l (F e) :=
  apply_evalEquiv_symm_apply _ _ _ _
variable [Group Γ] [TopologicalSpace Γ]
theorem point_eq_of_eventually_eq (h : IsSemisimplePoint ζ) {f g : Γ → ℂ_[p]} (e : ∀ᶠ x in 𝓝 1, f x = g x) : ζ f = ζ g :=
  sub_eq_zero.1 ((map_sub ζ f g).symm.trans (h.2.1 _ (e.mono fun _ o => sub_eq_zero.2 o)))
variable {A : Type} [Ring A] [Algebra ℂ_[p] A] [Module.Finite ℂ_[p] A]
variable (p) in
def coeffsMemCo (F : Γ → A) : Prop := ∀ l : Dual ℂ_[p] A, (fun e => l (F e)) ∈ MatrixCoefficientGerms p Γ
theorem functionalOnModuleMaps_mul (h : IsSemisimplePoint ζ) (k : ∀ f ∈ MatrixCoefficientGerms p Γ, ∀ g ∈ MatrixCoefficientGerms p Γ, f * g ∈ MatrixCoefficientGerms p Γ) {F G : Γ → A} (f : coeffsMemCo p F) (g : coeffsMemCo p G) (x y z : A) :
    coeffsMemCo p (fun e => x * F e * y * G e * z) ∧ functionalOnModuleMaps ζ (fun e => x * F e * y * G e * z) = x * functionalOnModuleMaps ζ F * y * functionalOnModuleMaps ζ G * z := by
  let b := finBasis ℂ_[p] A
  have s : ∀ (l : Dual ℂ_[p] A) u v, l (x * u * y * v * z) = ∑ i, b.coord i u * (l ∘ₗ LinearMap.mulLeftRight ℂ_[p] (x * b i * y, z)) v := fun l u v => by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
    simp
  have t : ∀ l : Dual ℂ_[p] A, (fun e => l (x * F e * y * G e * z)) = ∑ i, (fun e => b.coord i (F e)) * fun e => (l ∘ₗ LinearMap.mulLeftRight ℂ_[p] (x * b i * y, z)) (G e) := fun l => funext fun e => by
    rw [s, Finset.sum_apply]; rfl
  refine ⟨fun l => t l ▸ sum_mem fun i _ => k _ (f _) _ (g _), eq_of_forall_dual_apply_eq (p := p) fun l => ?_⟩
  rw [dual_apply_functionalOnModuleMaps, t, s, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h.2.2.1 _ (f _) _ (g _), dual_apply_functionalOnModuleMaps, dual_apply_functionalOnModuleMaps]
theorem point_commutes_with_commutators [IsTopologicalGroup Γ] (h : IsSemisimplePoint ζ) (k : ∀ f ∈ MatrixCoefficientGerms p Γ, ∀ g ∈ MatrixCoefficientGerms p Γ, f * g ∈ MatrixCoefficientGerms p Γ) {D J M N U : Subgroup Γ} (iv : CommutesModuloSubgroup ζ D J) (a : Γ → Aˣ) (u1 : ∀ᶠ e in 𝓝 1, e ∈ U) (n1 : ∀ᶠ e in 𝓝 1, e ∈ J → e ∈ N)
    (MD : M ≤ D) (MU : M ≤ U) (NU : N ≤ U) (nn : ∀ e ∈ U, ∀ y ∈ N, e * y * e⁻¹ ∈ N) (hm : ∀ x ∈ U, ∀ y ∈ U, a (x * y) = a x * a y) (hi : ∀ x, a x⁻¹ = (a x)⁻¹)
    (c : coeffsMemCo p fun e => (a e).1) (c' : coeffsMemCo p fun e => (a e)⁻¹.1) (cm : ∀ m ∈ M, ∀ y ∈ N, Commute (a m) (a y)) {u} (hu : u ∈ ⁅M, M⁆) (l : Dual ℂ_[p] A) :
    (ζ fun e => l ((a e)⁻¹.1 * a u)) = ζ fun e => l (a u * (a e)⁻¹.1) := by
  have o : functionalOnModuleMaps ζ (fun _ => (1 : A)) = 1 := eq_of_forall_dual_apply_eq (p := p) fun l => by
    rw [dual_apply_functionalOnModuleMaps, show (fun _ : Γ => l 1) = l 1 • (1 : Γ → ℂ_[p]) by ext; simp, map_smul, h.1, smul_eq_mul, mul_one]
  have ev : ∀ {F G : Γ → A}, (∀ e ∈ U, F e = G e) → functionalOnModuleMaps ζ F = functionalOnModuleMaps ζ G := fun e => eq_of_forall_dual_apply_eq (p := p) fun l => by
    rw [dual_apply_functionalOnModuleMaps, dual_apply_functionalOnModuleMaps]; exact point_eq_of_eventually_eq h (u1.mono fun x m => congrArg l (e x m))
  obtain ⟨z, z1, z2⟩ : ∃ z : Aˣ, functionalOnModuleMaps ζ (fun e => (a e).1) = z ∧ functionalOnModuleMaps ζ (fun e => (a e)⁻¹.1) = z⁻¹.1 :=
    ⟨⟨functionalOnModuleMaps ζ fun e => (a e).1, functionalOnModuleMaps ζ fun e => (a e)⁻¹.1, by simpa [o] using (functionalOnModuleMaps_mul h k c c' 1 1 1).2.symm, by simpa [o] using (functionalOnModuleMaps_mul h k c' c 1 1 1).2.symm⟩, rfl, rfl⟩
  have m1 := fun x y w : Aˣ => functionalOnModuleMaps_mul h k c c' x y w
  have m2 := fun x y w : Aˣ => (functionalOnModuleMaps_mul h k c' c x y w).2
  simp only [z1, z2, ← Units.val_mul] at m1 m2
  have cj : ∀ d ∈ U, ∀ e ∈ U, a (d * e * d⁻¹) = a d * a e * (a d)⁻¹ := fun d m e m' => by rw [hm _ (mul_mem m m') _ (inv_mem m), hm d m e m', hi]
  have s1 : ∀ d ∈ M, ∀ φ, (∀ y ∈ N, Commute φ (a y)) → Commute (z⁻¹ * a d * z * (a d)⁻¹) φ := fun d m φ f => by
    have : a d * z * ((a d)⁻¹ * φ * a d) * z⁻¹ * (a d)⁻¹ = 1 * z * φ * z⁻¹ * 1 := Units.ext (by
      rw [← (m1 ..).2, ← (m1 ..).2, ev (G := fun e => (1 * a (d * e * d⁻¹) * φ * (a (d * e * d⁻¹))⁻¹ * 1).1) fun e m' => by rw [cj d (MU m) e m']; congr 1; group]
      refine eq_of_forall_dual_apply_eq (p := p) fun l => ?_
      rw [dual_apply_functionalOnModuleMaps, dual_apply_functionalOnModuleMaps]
      refine iv _ ((m1 1 φ 1).1 l) ?_ d (MD m)
      filter_upwards [(continuous_fst.tendsto _).eventually u1, (continuous_snd.tendsto _).eventually n1] with w w1 w2 w3
      rw [hm _ w1 _ (NU (w2 w3)), show 1 * (a w.1 * a w.2) * φ * (a w.1 * a w.2)⁻¹ = 1 * a w.1 * (a w.2 * φ * (a w.2)⁻¹) * (a w.1)⁻¹ by group, (f _ (w2 w3)).symm.mul_inv_cancel])
    calc _ = z⁻¹ * (a d * z * ((a d)⁻¹ * φ * a d) * z⁻¹ * (a d)⁻¹) * a d * z * (a d)⁻¹ := by group
      _ = _ := by rw [this]; group
  have s2 : ∀ d ∈ M, ∀ y ∈ N, Commute (z⁻¹ * a d * z) (a y) := fun d m y n => by
    have : 1 * z⁻¹ * a d * z * a y = a y * z⁻¹ * a d * z * 1 := Units.ext (by
      rw [← m2, ← m2]
      refine ev fun e m' => congrArg _ ?_
      have := (cm d m _ (nn e m' y n)).eq
      rw [cj e m' y (NU n)] at this
      calc _ = (a e)⁻¹ * (a d * (a e * a y * (a e)⁻¹)) * a e := by group
        _ = _ := by rw [this]; group)
    simpa only [Commute, SemiconjBy, one_mul, mul_one, ← mul_assoc] using this
  let P : Subgroup Γ := ⟨⟨⟨{u | u ∈ U ∧ Commute z⁻¹ (a u)}, fun {x y} b d => ⟨mul_mem b.1 d.1, hm x b.1 y d.1 ▸ b.2.mul_right d.2⟩⟩, one_mem U, by
    rw [show a 1 = 1 by simpa using hm 1 (one_mem U) 1 (one_mem U)]; exact Commute.one_right _⟩, fun {x} b => ⟨inv_mem b.1, hi x ▸ b.2.inv_right⟩⟩
  have : ⁅M, M⁆ ≤ P := Subgroup.commutator_le.2 fun x b y d => ⟨MU (mul_mem (mul_mem (mul_mem b d) (inv_mem b)) (inv_mem d)), by
    have := commutator_mul_mul_eq_of_commute (s1 x b _ (cm x b)) (s1 x b _ (by simpa using s2 y d)) (s1 y d _ (cm x b)) (s1 y d _ (cm y d))
    rw [commutatorElement_def x, hm _ (MU (mul_mem (mul_mem b d) (inv_mem b))) _ (MU (inv_mem d)), cj x (MU b) y (MU d), hi, ← commutatorElement_def]
    calc _ = ⁅z⁻¹ * a x * z * (a x)⁻¹ * a x, z⁻¹ * a y * z * (a y)⁻¹ * a y⁆ * z⁻¹ := by group
      _ = _ := by rw [this]⟩
  have e := congrArg (fun w : Aˣ => l w) (this hu).2.eq
  simp only [Units.val_mul, ← z2] at e
  exact (dual_apply_functionalOnModuleMaps _ (l ∘ₗ LinearMap.mulRight ℂ_[p] (a u).1)).symm.trans (e.trans (dual_apply_functionalOnModuleMaps _ (l ∘ₗ LinearMap.mulLeft ℂ_[p] (a u).1)))
omit [Group Γ] [TopologicalSpace Γ] in
theorem dual_comp_mem_of_separating_family {V I : Type} [AddCommGroup V] [Module ℂ_[p] V] [Module.Finite ℂ_[p] V] (L : I → Dual ℂ_[p] V) (s : ∀ v, (∀ i, L i v = 0) → v = 0) {T : Submodule ℂ_[p] (Γ → ℂ_[p])} {F : Γ → V}
    (h : ∀ i, (fun e => L i (F e)) ∈ T) (l : Dual ℂ_[p] V) : (fun e => l (F e)) ∈ T :=
  (Submodule.span_le (p := T.comap (LinearMap.pi fun e => Dual.eval ℂ_[p] V (F e)))).2 (Set.range_subset_iff.2 h)
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := L) (K := l) fun v m => by rw [s v ((Submodule.mem_iInf _).1 m)]; exact zero_mem _)
variable {Y : Type} {S : Submodule ℚ_[p] (Y → ℚ_[p])}
variable (S) in
abbrev scalarExtendedSpan : Submodule ℂ_[p] (Y → ℂ_[p]) := Submodule.span ℂ_[p] ((algebraMap _ _ ∘ ·) '' (S : Set (Y → ℚ_[p])))
theorem scalarExtendedSpan_le {T : Submodule ℂ_[p] (Y → ℂ_[p])} (h : ∀ f ∈ S, algebraMap _ _ ∘ f ∈ T) : ∀ f ∈ scalarExtendedSpan S, f ∈ T := Submodule.span_le.2 (by rintro _ ⟨f, m, rfl⟩; exact h f m)
theorem comp_mem_scalarExtendedSpan {φ : Y → Y} (h : ∀ f ∈ S, f ∘ φ ∈ S) : ∀ f ∈ scalarExtendedSpan S, f ∘ φ ∈ scalarExtendedSpan S :=
  scalarExtendedSpan_le (T := (scalarExtendedSpan S).comap (LinearMap.funLeft _ _ φ)) fun f m => Submodule.subset_span ⟨_, h f m, rfl⟩
theorem dual_comp_mem_of_mem_scalarExtendedSpan {f} (m : f ∈ scalarExtendedSpan S) : ∀ ψ : Dual ℚ_[p] ℂ_[p], ψ ∘ f ∈ S := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, m, rfl⟩ := m
    exact fun ψ => by convert S.smul_mem (ψ 1) m using 1; ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  | zero => exact fun ψ => by convert zero_mem S using 1; ext; simp
  | add f g _ _ a b => exact fun ψ => by convert add_mem (a ψ) (b ψ) using 1; ext; simp
  | smul c f _ a => exact fun ψ => a (ψ ∘ₗ LinearMap.mulLeft _ c)
theorem apply_eq_of_mem_scalarExtendedSpan {a b} (h : ∀ f ∈ S, f a = f b) (f) (m : f ∈ scalarExtendedSpan S) : f a = f b :=
  sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun l => by rw [map_sub, sub_eq_zero]; exact h _ (dual_comp_mem_of_mem_scalarExtendedSpan m l))
theorem finsupp_sum_eq_zero_of_mem_scalarExtendedSpan {I : Type} {x : I → Y} {a : I →₀ ℚ_[p]} (h : ∀ f ∈ S, (a.sum fun i r => r * f (x i)) = 0) (f) (m : f ∈ scalarExtendedSpan S) : (a.sum fun i r => r • f (x i)) = 0 :=
  (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun l => by simpa [map_finsuppSum] using h _ (dual_comp_mem_of_mem_scalarExtendedSpan m l)
theorem finiteDimensional_scalarExtendedSpan (h : FiniteDimensional ℚ_[p] S) : FiniteDimensional ℂ_[p] (scalarExtendedSpan S) := by
  let b := finBasis ℚ_[p] S
  let v := fun i y => algebraMap ℚ_[p] ℂ_[p] ((b i).1 y)
  have : scalarExtendedSpan S ≤ .span ℂ_[p] (Set.range v) := scalarExtendedSpan_le fun f m => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => algebraMap ℚ_[p] ℂ_[p] (b.repr ⟨f, m⟩ i), funext fun y => by
    simpa only [v, Function.comp_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using congrArg (fun w : S => algebraMap ℚ_[p] ℂ_[p] (w.1 y)) (b.sum_repr ⟨f, m⟩)⟩
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range v)
  exact Submodule.finiteDimensional_of_le ‹_›
end ProPGrothendieck.IR.J2
end

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply kernelConj_j_eq_conj j_kernelConj)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {O : OpenSubgroup X.F} {S : Submodule ℚ_[p] (X.F → ℚ_[p])} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
theorem eventually_forall_action_mem : ∀ᶠ e in 𝓝 1, ∀ y ∈ O, KernelConj X.M e y ∈ O := O.isClosed.isCompact.eventually_forall_of_forall_eventually fun y m =>
  (continuous_kernelConj_apply X.M continuous_fst continuous_snd).continuousAt.eventually_mem (O.isOpen.mem_nhds (by simpa using m))
theorem sup_admissibleSpace {S'} (h : IsStableFunctionSpace₂ O S) (h' : IsStableFunctionSpace₂ O S') : IsStableFunctionSpace₂ O (S ⊔ S') := by
  have := h.1
  have := h'.1
  refine ⟨inferInstance, fun f o => ?_, (h.2.2.and h'.2.2).mono fun e k f o => ?_⟩ <;> obtain ⟨a, m, b, m', rfl⟩ := Submodule.mem_sup.1 o
  · obtain ⟨a1, a2, a3⟩ := h.2.1 a m
    obtain ⟨b1, b2, b3⟩ := h'.2.1 b m'
    exact ⟨a1.add b1, fun y o => by simp [a2 y o, b2 y o], fun x o => ⟨Submodule.add_mem_sup (a3 x o).1 (b3 x o).1, Submodule.add_mem_sup (a3 x o).2 (b3 x o).2⟩⟩
  · exact Submodule.add_mem_sup (k.1 a m) (k.2 b m')
variable (O S) in
def functionsWithDifferencesIn : Submodule ℂ_[p] (X.F → ℂ_[p]) where
  carrier := {f | ContinuousOn f O ∧ (∀ y ∉ O, f y = 0) ∧ ∀ y ∈ O, (fun x => f (x * y) - f x) ∈ scalarExtendedSpan S}
  add_mem' a b := ⟨a.1.add b.1, fun y o => by simp [a.2.1 y o, b.2.1 y o], fun y o => by convert add_mem (a.2.2 y o) (b.2.2 y o) using 1; ext; simp only [Pi.add_apply]; ring⟩
  zero_mem' := ⟨continuousOn_const, fun _ _ => rfl, fun y _ => by convert zero_mem (scalarExtendedSpan S) using 1; ext; simp⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun y o => by simp [a.2.1 y o], fun y o => by convert (scalarExtendedSpan S).smul_mem c (a.2.2 y o) using 1; ext; simp [mul_sub]⟩
variable (O S) in
def spanAddConstants : Submodule ℂ_[p] (X.F → ℂ_[p]) where
  carrier := {f | ∃ s ∈ scalarExtendedSpan S, ∃ k, ∀ y ∈ O, f y = s y + k}
  add_mem' := fun ⟨s, a, k, b⟩ ⟨s', a', k', b'⟩ => ⟨_, add_mem a a', k + k', fun y o => by simp only [Pi.add_apply, b y o, b' y o]; ring⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  smul_mem' := fun c _ ⟨s, a, k, b⟩ => ⟨_, (scalarExtendedSpan S).smul_mem c a, c * k, fun y o => by simp [b y o, mul_add]⟩
theorem finite_functionsWithDifferencesIn_and_admissible (k3 : K3) (th : AdmissibleSpaceThickening) (p2 : p ≠ 2) (sp : IsStableFunctionSpace₂ O S) : Module.Finite ℂ_[p] (functionsWithDifferencesIn O S) ∧ ∀ f ∈ functionsWithDifferencesIn O S, IsAdmissibleFunction O f := by
  obtain ⟨-, S₁, s1, i1⟩ := (k3 p g n X O p2 ℂ_[p] ℂ_[p] ℂ_[p] 0 0).1 1 (.inl (.const 1))
  obtain ⟨S', s', -, t⟩ := th p g n X O p2 _ (sup_admissibleSpace sp s1)
  have i : ∀ f ∈ functionsWithDifferencesIn O S, HasCoordinatesInSpan O S' f := fun f m => t f m.1 fun a b h => by
    have b0 : (b.sum fun _ r => r • (1 : ℂ_[p])) = 0 := by simpa using finsupp_sum_eq_zero_of_mem_scalarExtendedSpan (fun f m => (h f (Submodule.mem_sup_right m)).2) _ (i1 .id)
    have a0 : ∀ y : O, (a.sum fun x r => r • f (x * y)) = a.sum fun x r => r • f x := fun y => by
      simpa [smul_sub, Finsupp.sum_sub, sub_eq_zero] using finsupp_sum_eq_zero_of_mem_scalarExtendedSpan (fun f m => (h f (Submodule.mem_sup_left m)).1) _ (m.2.2 y y.2)
    rw [Finsupp.sum_comm, ← zero_mul (a.sum fun x r => r • f x), ← b0, Finsupp.sum_mul]
    exact Finsupp.sum_congr fun y _ => by simp only [← a0 y, mul_comm _ (b y), mul_smul, ← Finsupp.smul_sum, smul_one_mul]
  have := finiteDimensional_scalarExtendedSpan s'.1
  exact ⟨Submodule.finiteDimensional_of_le (S₂ := scalarExtendedSpan S') fun f m => Set.indicator_eq_self.2 (Function.support_subset_iff'.2 m.2.1) ▸ i f m .id, fun f m => ⟨inferInstance, S', s', i f m⟩⟩
variable (O S) in
def kcG (e : X.E) : Prop := (∀ y ∈ O, KernelConj X.M e y ∈ O) ∧ ∀ f ∈ S, f ∘ KernelConj X.M e ∈ S
theorem spanStabilizer_mul {a b} (h : kcG O S a) (h' : kcG O S b) : kcG O S (a * b) := by
  rw [kcG, map_mul]
  exact ⟨fun y m => h.1 _ (h'.1 y m), fun f m => h'.2 _ (h.2 f m)⟩
variable (O S) in
def spanStabilizerSubgroup : Subgroup X.E := ⟨⟨⟨{e | kcG O S e ∧ kcG O S e⁻¹}, fun a b => ⟨spanStabilizer_mul a.1 b.1, mul_inv_rev (G := X.E) _ _ ▸ spanStabilizer_mul b.2 a.2⟩⟩, by rw [Set.mem_ofPred, inv_one, and_self, kcG, map_one]; exact ⟨fun _ => id, fun _ => id⟩⟩, fun a => ⟨a.2, by simpa using a.1⟩⟩
theorem exists_quotient_rep_spanStabilizerSubgroup : ∃ (a : X.E → (End ℂ_[p] (functionsWithDifferencesIn O S ⧸ (spanAddConstants O S).comap (functionsWithDifferencesIn O S).subtype))ˣ) (K : X.E → End ℂ_[p] (functionsWithDifferencesIn O S)), (∀ x ∈ spanStabilizerSubgroup O S, ∀ y ∈ spanStabilizerSubgroup O S, a (x * y) = a x * a y) ∧ (∀ x, a x⁻¹ = (a x)⁻¹) ∧
    (∀ e v, (a e)⁻¹.1 (Submodule.mkQ _ v) = Submodule.mkQ _ (K e v)) ∧ ∀ e ∈ spanStabilizerSubgroup O S, ∀ v y, (K e v).1 y = v.1 (KernelConj X.M e y) := by
  classical
  let r : Representation ℂ_[p] (spanStabilizerSubgroup O S) (X.F → ℂ_[p]) := ⟨⟨fun e => LinearMap.funLeft _ _ (KernelConj X.M e.1⁻¹), by ext; simp⟩, fun a b => by ext; simp⟩
  let r1 := r.subrepresentation (functionsWithDifferencesIn O S) fun e f m => ⟨m.1.comp (continuous_kernelConj_apply X.M continuous_const continuous_id).continuousOn e.2.2.1, fun y o => m.2.1 _ fun o' => o (by simpa using e.2.1.1 _ o'),
    fun y o => by convert comp_mem_scalarExtendedSpan e.2.2.2 _ (m.2.2 _ (e.2.2.1 y o)) using 1; ext; simp [r]⟩
  let r2 := r1.quotient ((spanAddConstants O S).comap (functionsWithDifferencesIn O S).subtype) fun e f ⟨s, a, k, b⟩ => ⟨_, comp_mem_scalarExtendedSpan e.2.2.2 s a, k, fun y o => b _ (e.2.2.1 y o)⟩
  refine ⟨fun e => if h : e ∈ spanStabilizerSubgroup O S then r2.toHomUnits ⟨e, h⟩ else 1, fun e => if h : e ∈ spanStabilizerSubgroup O S then r1 ⟨e, h⟩⁻¹ else 1, fun x a y b => ?_, fun x => ?_, fun e v => ?_, fun e h v y => ?_⟩
  · simp only [dif_pos a, dif_pos b, dif_pos (mul_mem a b), ← map_mul]; rfl
  · by_cases h : x ∈ spanStabilizerSubgroup O S
    · simp only [dif_pos h, dif_pos (inv_mem h), ← map_inv]; rfl
    · simp only [dif_neg h, dif_neg (mt inv_mem_iff.1 h), inv_one]
  · by_cases h : e ∈ spanStabilizerSubgroup O S
    · simp only [dif_pos h]; rfl
    · simp only [dif_neg h]; rfl
  · simp only [dif_pos h]
    exact congrArg (fun z => v.1 (KernelConj X.M z y)) (inv_inv e)
theorem kernelConj_commutator_mem_spanAddConstants_key (k1 : K1) (k3 : K3) (k4 : K4) (th : AdmissibleSpaceThickening) (p2 : p ≠ 2) (pz : IsSemisimplePoint ζ) {D M} (iv : CommutesModuloSubgroup ζ D X.M.j.toMonoidHom.range) (MD : M ≤ D) (sp : IsStableFunctionSpace₂ O S)
    (hM : ∀ e ∈ M, ∀ y ∈ O, KernelConj X.M e y ∈ O ∧ ∀ f ∈ S, f (KernelConj X.M e y) = f y) {u} (hu : u ∈ ⁅M, M⁆) (f) (m : f ∈ functionsWithDifferencesIn O S) :
    (fun y => (ζ fun e => f (KernelConj X.M u (KernelConj X.M e y))) - ζ fun e => f (KernelConj X.M e (KernelConj X.M u y))) ∈ spanAddConstants O S := by
  obtain ⟨_, am⟩ := finite_functionsWithDifferencesIn_and_admissible k3 th p2 sp
  obtain ⟨a, K, a1, a2, a3, a4⟩ := exists_quotient_rep_spanStabilizerSubgroup (O := O) (S := S)
  obtain ⟨⟨-, c0⟩, -⟩ := k1 p X.E
  have u0 : ∀ᶠ e in 𝓝 1, kcG O S e := eventually_forall_action_mem.and sp.2.2
  have u1 : ∀ᶠ e in 𝓝 1, e ∈ spanStabilizerSubgroup O S := u0.and ((continuous_inv.tendsto' 1 1 inv_one).eventually u0)
  have m0 : ∀ e ∈ M, kcG O S e := fun e m => ⟨fun y o => (hM e m y o).1, fun f m' => by
    convert m' using 1
    ext y
    by_cases o : y ∈ O
    · exact (hM e m y o).2 f m'
    · rw [(sp.2.1 f m').2.1 y o]; exact (sp.2.1 f m').2.1 _ fun o' => o (by simpa using (hM _ (inv_mem m) _ o').1)⟩
  have MU : M ≤ spanStabilizerSubgroup O S := fun e m => ⟨m0 e m, m0 _ (inv_mem m)⟩
  have n0 : ∀ y ∈ O, kcG O S (X.M.j y) := fun y o => by
    rw [kcG, kernelConj_j_eq_conj]
    exact ⟨fun x o' => mul_mem (mul_mem o o') (inv_mem o), fun f m => ((sp.2.1 _ ((sp.2.1 f m).2.2 _ (inv_mem o)).2).2.2 y o).1⟩
  have NU : O.toSubgroup.map X.M.j.toMonoidHom ≤ spanStabilizerSubgroup O S := by
    rintro _ ⟨y, o, rfl⟩
    exact ⟨n0 y o, map_inv X.M.j.toMonoidHom y ▸ n0 _ (inv_mem o)⟩
  have c1 : ∀ v (l : Dual ℂ_[p] (functionsWithDifferencesIn O S)), (fun e => l (K e v)) ∈ MatrixCoefficientGerms p X.E := fun v => dual_comp_mem_of_separating_family (fun y : O => LinearMap.proj y.1 ∘ₗ (functionsWithDifferencesIn O S).subtype)
    (fun w h => Subtype.ext (funext fun y => (em (y ∈ O)).elim (fun o => h ⟨y, o⟩) (w.2.2.1 y))) fun y =>
      (c0 _ ((k4 p g n X O p2 ζ ℂ_[p] pz v.1 (am _ v.2)).1 .id y y.2)).2.1 _ (u1.mono fun e h => a4 e h v y)
  have c2 : coeffsMemCo p fun e => (a e)⁻¹.1 := dual_comp_mem_of_separating_family (fun z : Dual ℂ_[p] _ × functionsWithDifferencesIn O S => z.1 ∘ₗ LinearMap.applyₗ (Submodule.mkQ _ z.2))
    (fun φ h => LinearMap.ext ((Submodule.mkQ_surjective _).forall.2 fun v => (forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => h (l, v))) fun z => by
      simpa only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, a3] using c1 z.2 (z.1 ∘ₗ Submodule.mkQ _)
  have R := point_commutes_with_commutators pz (fun f m => (c0 f m).2.2) iv a u1 (N := O.toSubgroup.map X.M.j.toMonoidHom) ?_ MD MU NU ?_ a1 a2 (fun l => by simpa only [a2, inv_inv] using (c0 _ (c2 l)).1) c2 ?_ (inv_mem hu)
  · have uU := MU ((Subgroup.commutator_le.2 fun x b y d => mul_mem (mul_mem (mul_mem b d) (inv_mem b)) (inv_mem d)) hu)
    obtain ⟨s, s1, k, s2⟩ := (Submodule.Quotient.eq ((spanAddConstants O S).comap (functionsWithDifferencesIn O S).subtype)).1 (eq_of_forall_dual_apply_eq (p := p) (v := Submodule.mkQ _ (functionalOnModuleMaps ζ fun e => K e (K u ⟨f, m⟩))) (w := Submodule.mkQ _ (functionalOnModuleMaps ζ fun e => K u (K e ⟨f, m⟩))) fun l =>
      (dual_apply_functionalOnModuleMaps _ (l ∘ₗ Submodule.mkQ _)).trans (Eq.trans (by simpa only [a2, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, End.mul_apply, a3] using R (l ∘ₗ LinearMap.applyₗ (Submodule.mkQ _ ⟨f, m⟩)))
        (dual_apply_functionalOnModuleMaps _ (l ∘ₗ Submodule.mkQ _)).symm))
    refine ⟨s, s1, k, fun y o => Eq.trans ?_ (s2 y o)⟩
    refine congrArg₂ (· - ·) ?_ ?_ <;> refine Eq.trans (point_eq_of_eventually_eq pz (u1.mono fun e h => ?_)) (dual_apply_functionalOnModuleMaps _ (LinearMap.proj y ∘ₗ (functionsWithDifferencesIn O S).subtype)).symm
    · exact ((a4 e h _ y).trans (a4 u uU ⟨f, m⟩ _)).symm
    · exact ((a4 u uU _ y).trans (a4 e h ⟨f, m⟩ _)).symm
  · filter_upwards [(O.isOpen.isClosed_compl.isCompact.image X.M.j.continuous).isClosed.isOpen_compl.mem_nhds (x := 1) fun ⟨y, o, e⟩ => o (X.M.inj (e.trans (map_one _).symm) ▸ one_mem O)]
    rintro _ h ⟨y, rfl⟩
    exact ⟨y, by_contra fun o => h ⟨y, o, rfl⟩, rfl⟩
  · rintro e h _ ⟨y, o, rfl⟩
    exact ⟨_, h.1.1 y o, j_kernelConj X.M e y⟩
  rintro e h _ ⟨y, o, rfl⟩
  refine Commute.inv_inv_iff.1 (Units.ext (LinearMap.ext ((Submodule.mkQ_surjective _).forall.2 fun v => ?_)))
  simp only [Units.val_mul, End.mul_apply, a3]
  have t : ∀ y ∈ O, ((fun x => v.1 (x * y⁻¹) - v.1 x) ∘ (y * ·)) ∘ KernelConj X.M e ∈ scalarExtendedSpan S := fun y o => comp_mem_scalarExtendedSpan (m0 e h).2 _ (comp_mem_scalarExtendedSpan (fun f m => ((sp.2.1 f m).2.2 y o).1) _ (v.2.2.2 _ (inv_mem o)))
  refine (Submodule.Quotient.eq _).2 ⟨_, sub_mem (t y o) (t _ (hM e h y o).1), v.1 y - v.1 (KernelConj X.M e y), fun x o' => ?_⟩
  have := apply_eq_of_mem_scalarExtendedSpan (hM e h y o).2 _ (v.2.2.2 _ (hM e h x o').1)
  change (K _ _).1 x - (K _ _).1 x = _
  rw [a4 e (MU h), a4 _ (NU ⟨y, o, rfl⟩), a4 _ (NU ⟨y, o, rfl⟩), a4 e (MU h)]
  erw [kernelConj_j_eq_conj]
  simp only [MulAut.conj_apply, map_mul, map_inv, Pi.sub_apply, Function.comp_apply] at this ⊢
  linear_combination -this
theorem commutesWithCommutatorsOnCohomology_of (k1 : K1) (_ : K2) (k3 : K3) (k4 : K4) (th : AdmissibleSpaceThickening) : CommutesWithCommutatorsOnCohomology := by
  intro p _ g n X O p2 ζ W _ _ pz D M S ρ ρ' c c' c'' _ iv MD sp hM rh i tρ nc cy tc u hu tu
  have := cy.1.1
  have uM : u ∈ M := (Subgroup.commutator_le.2 fun x b y d => mul_mem (mul_mem (mul_mem b d) (inv_mem b)) (inv_mem d)) hu
  have uO := fun y o => (hM u uM y o).1
  obtain ⟨-, -, b1, b2, -⟩ := (k3 p g n X O p2 W W W c c).2 cy.1
  obtain ⟨-, -, d1, -, d2⟩ := k4 p g n X O p2 ζ _ pz ρ rh.1
  have fx : ∀ σ : X.F → End ℂ_[p] W, HasCoordinatesInSpan O S σ → ∀ y ∈ O, σ (KernelConj X.M u y) = σ y := fun σ j y o => eq_of_forall_dual_apply_eq (p := p) fun l => by
    simpa [o, uO y o] using apply_eq_of_mem_scalarExtendedSpan (hM u uM y o).2 _ (j l)
  have co : ∀ d d', IsAdmissibleCocycle O ρ d → Tr ζ O d d' → ∀ x ∈ O, ∀ y ∈ O, d' (x * y) = d' x + ρ' x (d' y) := fun d d' h t x o y o' => eq_of_forall_dual_apply_eq (p := p) fun l => by
    rw [map_add, t l _ (mul_mem o o'), t l x o]
    refine Eq.trans ?_ (congrArg _ (d2 W W .id d ρ' d' l h.1 tρ t x o y o'))
    exact (point_eq_of_eventually_eq pz (eventually_forall_action_mem.mono fun e k => (congrArg (l ∘ d) (map_mul _ x y)).trans ((congrArg l (h.2 _ (k x o) _ (k y o'))).trans (map_add ..)))).trans (map_add ζ _ _)
  have e1 := co _ _ ⟨b1 u fun y => ⟨fun o => by simpa using (hM _ (inv_mem uM) _ o).1, uO y⟩, fun x o y o' => by
    simpa only [Function.comp_apply, map_mul, fx ρ i x o] using cy.2 _ (uO x o) _ (uO y o')⟩ tu
  have e2 := fun x o y o' => co _ _ cy tc _ (uO x o) _ (uO y o')
  have B : ∀ l : Dual ℂ_[p] W, l ∘ (c'' - c' ∘ KernelConj X.M u) ∈ spanAddConstants O S := fun l => by
    obtain ⟨s, s1, k, s2⟩ := kernelConj_commutator_mem_spanAddConstants_key k1 k3 k4 th p2 pz iv MD sp hM hu ((O : Set X.F).indicator (l ∘ c)) ⟨(b2 l).congr fun y o => Set.indicator_of_mem o _, fun y o => Set.indicator_of_notMem o _, fun y o => by
      convert i (l ∘ₗ LinearMap.applyₗ (c y)) using 1
      ext x
      by_cases o' : x ∈ O
      · simp [o', mul_mem o' o, cy.2 x o' y o]
      · simp [o', mul_mem_cancel_right o]⟩
    refine ⟨s, s1, k, fun y o => Eq.trans ((map_sub l _ _).trans (congrArg₂ (· - ·) ((tu l y o).trans ?_) ((tc l _ (uO y o)).trans ?_))) (s2 y o)⟩ <;> refine point_eq_of_eventually_eq pz ((eventually_forall_action_mem (O := O)).mono fun e h => (Set.indicator_of_mem ?_ (l ∘ c)).symm)
    exacts [uO _ (h y o), h _ (uO y o)]
  have dd : ∀ x ∈ O, ∀ y ∈ O, (c'' - c' ∘ KernelConj X.M u) (x * y) = (c'' - c' ∘ KernelConj X.M u) x + ρ' x ((c'' - c' ∘ KernelConj X.M u) y) := fun x o y o' => by
    simp only [Pi.sub_apply, Function.comp_apply, map_mul, map_sub, e1 x o y o', e2 x o y o', fx ρ' (d1 ρ' S tρ sp i) x o]
    abel
  generalize c'' - c' ∘ KernelConj X.M u = d at B dd
  have un : ∀ s ∈ scalarExtendedSpan S, ∀ k k', (∀ y ∈ O, s y = k - k') → k = k' := fun s m k k' h => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun ψ => by
    rw [← h 1 (one_mem O)]
    exact congrFun (nc _ (dual_comp_mem_of_mem_scalarExtendedSpan m ψ) fun y o => congrArg ψ ((h y o).trans (h 1 (one_mem O)).symm)) 1)
  choose s s1 k s2 using B
  replace s2 : ∀ l, ∀ y ∈ O, s l y = l (d y) - k l := fun l y o => eq_sub_of_add_eq (s2 l y o).symm
  obtain ⟨w, hw⟩ := (evalEquiv ℂ_[p] W).surjective ⟨⟨k, fun l l' => un _ (sub_mem (add_mem (s1 l) (s1 l')) (s1 (l + l'))) _ _ fun y o => by simp [s2 _ y o]; ring⟩,
    fun r l => un _ (sub_mem ((scalarExtendedSpan S).smul_mem r (s1 l)) (s1 (r • l))) _ _ fun y o => by simp [s2 _ y o]; ring⟩
  replace hw : ∀ l : Dual ℂ_[p] W, l w = k l := LinearMap.congr_fun hw
  refine ⟨-w, fun x o => eq_of_forall_dual_apply_eq (p := p) fun l => un _ (sub_mem (comp_mem_scalarExtendedSpan (fun f m => ((sp.2.1 f m).2.2 x o).1) _ (s1 l)) (s1 (l ∘ₗ ρ' x))) _ _ fun y o' => ?_⟩
  simp [s2 _ y o', s2 _ _ (mul_mem o o'), dd x o y o', ← hw]
  ring
end ProPGrothendieck.IR.J2
