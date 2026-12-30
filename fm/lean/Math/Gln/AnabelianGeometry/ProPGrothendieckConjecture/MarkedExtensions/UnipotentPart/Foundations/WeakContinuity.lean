import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule LinearMap
section
variable {K X V V' V'' : Type} [NormedField K] [TopologicalSpace X] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V'']
variable (K) in
def IsWeaklyContinuous (c : X → V) : Prop := ∀ l : Dual K V, Continuous fun x => l (c x)
theorem IsWeaklyContinuous.lin {c : X → V} (h : IsWeaklyContinuous K c) (f : V →ₗ[K] V') : IsWeaklyContinuous K fun x => f (c x) := fun l => h (l ∘ₗ f)
theorem IsWeaklyContinuous.co {Y : Type} [TopologicalSpace Y] {c : X → V} (h : IsWeaklyContinuous K c) {f : Y → X} (hf : Continuous f) : IsWeaklyContinuous K fun y => c (f y) := fun l => (h l).comp hf
theorem IsWeaklyContinuous.sub {c d : X → V} (h : IsWeaklyContinuous K c) (h' : IsWeaklyContinuous K d) : IsWeaklyContinuous K fun x => c x - d x := fun l => by simp only [map_sub]; exact (h l).sub (h' l)
theorem weaklyContinuous_const (v : V) : IsWeaklyContinuous K fun _ : X => v := fun _ => continuous_const
variable [Module.Finite K V]
theorem IsWeaklyContinuous.bil {a : X → V} {b : X → V'} (h : IsWeaklyContinuous K a) (h' : IsWeaklyContinuous K b) (B : V →ₗ[K] V' →ₗ[K] V'') : IsWeaklyContinuous K fun x => B (a x) (b x) := fun l => by
  refine (continuous_finsetSum .univ fun i _ => (h ((finBasis K V).coord i)).mul (h'.lin (B (finBasis K V i)) l)).congr fun x => ?_
  beta_reduce
  conv_rhs => rw [← (finBasis K V).sum_repr (a x), map_sum, LinearMap.sum_apply, map_sum]
  simp
theorem weaklyContinuous_linearMap_of_apply {f : X → V →ₗ[K] V'} (h : ∀ v, IsWeaklyContinuous K fun x => f x v) : IsWeaklyContinuous K f := fun l => by
  refine (continuous_finsetSum .univ fun i _ => (h (finBasis K V i)).lin (smulRightₗ ((finBasis K V).coord i)) l).congr fun x => ?_
  rw [← map_sum]
  exact congrArg l ((finBasis K V).ext fun j => by simp [Finsupp.single_apply])
theorem w_cm [IsAlgClosed K] {A B : End K V} (h : Commute A B) {α : K} (e : (A * B).HasEigenvalue α) : ∃ v ≠ 0, ∃ a : K, A v = a • v ∧ a • B v = α • v := by
  have := Submodule.nontrivial_iff_ne_bot.2 e
  obtain ⟨a, u⟩ := End.exists_eigenvalue (A.restrict (p := (A * B).eigenspace α) (End.mapsTo_genEigenspace_of_comm ((Commute.refl A).mul_left h.symm) α 1))
  obtain ⟨v, u⟩ := u.exists_hasEigenvector
  have e : A v = a • v.1 := congrArg Subtype.val u.apply_eq_smul
  exact ⟨v, fun c => u.2 (Subtype.ext c), a, e, by rw [← map_smul, ← e, ← End.mul_apply, ← h.eq]; exact End.mem_eigenspace_iff.1 v.2⟩
omit [Module.Finite K V] in
theorem w_ev {A : End K V} {v : V} {a : K} (z : v ≠ 0) (h : A v = a • v) : A.HasEigenvalue a := End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 h, z⟩
theorem hasEigenvalue_of_comp_eq_smul {A : End K V} {s : V →ₗ[K] V'} {a : K} (z : s ≠ 0) (h : s ∘ₗ A = a • s) : A.HasEigenvalue a := End.hasEigenvalue_iff_mem_spectrum.2 fun u => z (LinearMap.ext
  (((End.isUnit_iff _).1 u).2.forall.2 fun v => by simpa [sub_eq_zero] using (LinearMap.congr_fun h v).symm))
end
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {U : Subgroup E} {V V' : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] [AddCommGroup V'] [Module (PadicAlgCl p) V']
  {ρ : U →* End (PadicAlgCl p) V} {ρ' : U →* End (PadicAlgCl p) V'}
theorem sh_iff : W.IsSheafRepresentation ρ ↔ IsOpen (U : Set E) ∧ Module.Finite (PadicAlgCl p) V ∧ IsWeaklyContinuous (PadicAlgCl p) ρ ∧ ∀ᶠ x : U in nhds 1, x.1 ∈ W.Z → ρ x = 1 :=
  and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨weaklyContinuous_linearMap_of_apply fun v => by simpa using IsWeaklyContinuous.sub (h v).1 (weaklyContinuous_const (-v)),
    (eventually_all.2 fun i => (h (finBasis _ V i)).2).mono fun x a b => (finBasis _ V).ext fun i => sub_eq_zero.1 (a i b)⟩,
    fun h v => ⟨(h.1.lin (applyₗ v)).sub (weaklyContinuous_const v), h.2.mono fun x a b => by simp [a b]⟩⟩
theorem sh_of (h : W.IsSheafRepresentation ρ) (i : V' →ₗ[(PadicAlgCl p)] V) (r : V →ₗ[(PadicAlgCl p)] V') (e : ∀ x, ρ' x = r ∘ₗ ρ x ∘ₗ i) : W.IsSheafRepresentation ρ' := by
  obtain ⟨a, _, b, c⟩ := sh_iff.1 h
  have o : ∀ v, r (i v) = v := fun v => by simpa using (LinearMap.congr_fun (e 1) v).symm
  have := Module.Finite.of_surjective r fun v => ⟨_, o v⟩
  exact sh_iff.2 ⟨a, this, weaklyContinuous_linearMap_of_apply fun v => by simpa [e] using (b.lin (applyₗ (i v))).lin r, c.mono fun x u v => LinearMap.ext fun y => by simp [e, u v, o]⟩
theorem sh_sub (h : W.IsSheafRepresentation ρ) (i : V' →ₗ[(PadicAlgCl p)] V) (hi : Function.Injective i) (e : ∀ x, ρ x ∘ₗ i = i ∘ₗ ρ' x) : W.IsSheafRepresentation ρ' :=
  (i.exists_leftInverse_of_injective (ker_eq_bot.2 hi)).elim fun r u => sh_of h i r fun x => by rw [e, ← comp_assoc, u, id_comp]
theorem sh_quo (h : W.IsSheafRepresentation ρ) (t : V →ₗ[(PadicAlgCl p)] V') (ht : Function.Surjective t) (e : ∀ x, t ∘ₗ ρ x = ρ' x ∘ₗ t) : W.IsSheafRepresentation ρ' :=
  (t.exists_rightInverse_of_surjective (range_eq_top.2 ht)).elim fun r u => sh_of h r t fun x => by rw [← comp_assoc, e, comp_assoc, u, comp_id]
omit [TopologicalSpace E] in
theorem w_ne (x : U) {v : V} {a : PadicAlgCl p} (z : v ≠ 0) (h : ρ x v = a • v) : a ≠ 0 ∧ ρ x⁻¹ v = a⁻¹ • v := by
  have e : v = a • ρ x⁻¹ v := by rw [← map_smul, ← h, ← End.mul_apply, ← map_mul]; simp
  have : a ≠ 0 := fun c => z (by rw [e, c, zero_smul])
  exact ⟨this, (eq_inv_smul_iff₀ this).2 e.symm⟩
theorem exists_pow_mem_open_and_frobenius [Pf E] (h : W.Ax) (o : IsOpen (U : Set E)) {x q} (m : (x, q) ∈ W.Ph) : ∃ k > 0, x ^ k ∈ U ∧ (x ^ k, q ^ k) ∈ W.Ph := by
  have := U.quotient_finite_of_isOpen o
  obtain ⟨k, a, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U) Subgroup.index_ne_zero_of_finite x
  exact ⟨k, a, b, (h.2.2.2.2.2.2.2.2.1 x q m).2.2.2 k a⟩
theorem w1_holds : W1 := by
  intro p _ E _ _ _ W _ ax U V _ _ V' _ _ V'' _ _ ρ ρ' ρ'' w' w'' s' s'' t' t''
  obtain ⟨n, -, -, -, -, -, cm, ⟨⟨y, q⟩, m⟩, ph, wt⟩ := id ax
  obtain ⟨o, _, a', b'⟩ := sh_iff.1 s'
  obtain ⟨-, _, a'', b''⟩ := sh_iff.1 s''
  refine ⟨⟨sh_iff.2 ⟨o, inferInstance, a'.bil a'' (TensorProduct.mapBilinear _ _ _ _ _), (b'.and b'').mono fun x u v => by simp [u.1 v, u.2 v, TensorProduct.map_one]⟩, fun x q α m e => ⟨_, rfl, ?_⟩⟩,
    fun i t s lt hi ex ht e => ?_⟩
  · obtain ⟨v, z, a, e1, e2⟩ := w_cm (A := (ρ' x⁻¹).rTensor V'') (B := (ρ'' x⁻¹).lTensor V') ((rTensor_comp_lTensor ..).trans (lTensor_comp_rTensor ..).symm) (α := α) (by
      rw [End.mul_eq_comp, rTensor_comp_lTensor]; exact e)
    obtain ⟨_, rfl, u⟩ := t' x q a m (End.hasEigenvalue_iff_mem_spectrum.2 (AlgHom.spectrum_apply_subset (End.rTensorAlgHom _ _ V'') _ (w_ev z e1).mem_spectrum))
    have q0 := zero_lt_one.trans (ph _ _ m).1
    have a0 : a ≠ 0 := by rintro rfl; exact (Real.rpow_pos_of_pos q0 _).ne (by simpa using u)
    obtain ⟨_, rfl, u'⟩ := t'' x q (a⁻¹ * α) m (End.hasEigenvalue_iff_mem_spectrum.2 (AlgHom.spectrum_apply_subset (End.lTensorAlgHom _ _ V') _
      (w_ev z (mul_smul a⁻¹ α v ▸ (eq_inv_smul_iff₀ a0).2 e2)).mem_spectrum))
    rw [Real.rpow_add q0, ← u, ← u', ← mul_pow, ← norm_mul, ← map_mul, mul_inv_cancel_left₀ a0]
  obtain ⟨-, _, a, b⟩ := sh_iff.1 s
  have iv : ∀ x v, ρ'' x (ρ'' x⁻¹ v) = v ∧ ρ'' x⁻¹ (ρ'' x v) = v := fun x v => by simp [← End.mul_apply, ← map_mul]
  have ai := a''.co continuous_inv
  have bi : ∀ᶠ x : U in nhds 1, x.1 ∈ W.Z → ρ'' x⁻¹ = 1 := b''.mono fun x u v => LinearMap.ext fun y => by simpa [u v] using (iv x y).1
  let H := Representation.linHom ρ'' ρ'
  have hH : ∀ x f, H x f = ρ' x ∘ₗ f ∘ₗ ρ'' x⁻¹ := fun _ _ => rfl
  have wH : W.WeightsSatisfy H (· = w' - w'') := fun x q α m e => ⟨_, rfl, by
    obtain ⟨f, z, a, e1, e2⟩ := w_cm (A := lcomp _ V' (ρ'' x)) (B := llcomp _ _ _ _ (ρ' x⁻¹)) (LinearMap.ext fun f => LinearMap.ext fun v => rfl) (α := α) (by
      rwa [show H x⁻¹ = lcomp _ V' (ρ'' x) * llcomp _ _ _ _ (ρ' x⁻¹) from LinearMap.ext fun f => LinearMap.ext fun v => by rw [hH, inv_inv]; rfl] at e)
    obtain ⟨v, c⟩ := (hasEigenvalue_of_comp_eq_smul z e1).exists_hasEigenvector
    obtain ⟨a0, c'⟩ := w_ne x c.2 c.apply_eq_smul
    obtain ⟨_, rfl, u⟩ := t'' x q _ m (w_ev c.2 c')
    obtain ⟨v, z⟩ := DFunLike.ne_iff.1 z
    obtain ⟨_, rfl, u'⟩ := t' x q (a⁻¹ * α) m (w_ev z (mul_smul a⁻¹ α (f v) ▸ (eq_inv_smul_iff₀ a0).2 (LinearMap.congr_fun e2 v)))
    rw [Real.rpow_sub (zero_lt_one.trans (ph _ _ m).1), ← u, ← u', ← div_pow, ← norm_div, ← map_div₀, mul_div_cancel_left₀ _ (inv_ne_zero a0)]⟩
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.2 hi)
  obtain ⟨s, hs⟩ := t.exists_rightInverse_of_surjective (range_eq_top.2 ht)
  have e1 : ∀ x v, ρ x (i v) = i (ρ' x v) := fun x => LinearMap.congr_fun (e x).1
  let c (x : U) := r ∘ₗ (ρ x ∘ₗ s ∘ₗ ρ'' x⁻¹ - s)
  have ic : ∀ x v, i (c x v) = ρ x (s (ρ'' x⁻¹ v)) - s v := fun x v => by
    obtain ⟨y, u⟩ := (ex (ρ x (s (ρ'' x⁻¹ v)) - s v)).1 (by simp [show ∀ v, t (ρ x v) = _ from LinearMap.congr_fun (e x).2, show ∀ v, t (s v) = v from LinearMap.congr_fun hs, iv])
    exact (congrArg i ((congrArg r u.symm).trans (LinearMap.congr_fun hr y))).trans u
  have cc : ∀ x y, c (x * y) = c x + H x (c y) := fun x y => LinearMap.ext fun v => hi (by simp [ic, hH, ← e1])
  obtain ⟨f, hf⟩ := (wt U _ H (sh_iff.2 ⟨o, inferInstance, weaklyContinuous_linearMap_of_apply fun f => a'.bil (ai.lin (llcomp _ _ _ _ f)) (llcomp _ _ _ _),
    (b'.and bi).mono fun x u v => LinearMap.ext fun f => by rw [hH, u.1 v, u.2 v]; rfl⟩)).2.2 _ (by linarith) wH c
    ⟨((a.bil (ai.lin (llcomp _ _ _ _ s)) (llcomp _ _ _ _)).sub (weaklyContinuous_const s)).lin (llcomp _ _ _ _ r), (b.and bi).mono fun x u v => LinearMap.ext fun y => hi (by simp [ic, u.1 v, u.2 v])⟩ cc
  suffices h : ∃ f, ∀ x : U, x.1 ∈ W.G ∨ w'' < w' → c x = H x f - f by
    obtain ⟨f, h⟩ := h
    refine ⟨s - i ∘ₗ f, by rw [comp_sub, hs, ← comp_assoc, ex.linearMap_comp_eq_zero]; simp, fun x u => LinearMap.ext fun v => ?_⟩
    have := ic x (ρ'' x v)
    simp only [h x u, hH, LinearMap.sub_apply, comp_apply, map_sub, iv, e1] at this ⊢
    exact sub_eq_sub_iff_sub_eq_sub.1 this.symm
  by_cases l : w'' < w'
  swap
  · exact ⟨f, fun x u => hf x (u.resolve_right l)⟩
  obtain ⟨k, -, k1, k2⟩ := exists_pow_mem_open_and_frobenius ax o m
  let φ : U := ⟨_, k1⟩⁻¹
  have inj : ∀ g, H φ g = g → g = 0 := fun g u => by_contra fun z => by
    obtain ⟨_, rfl, c⟩ := wH _ _ 1 k2 (w_ev z (u.trans (one_smul _ _).symm))
    exact (Real.one_lt_rpow (ph _ _ k2).1 (sub_pos.2 l)).ne (by simpa using c)
  let d (x : U) := c x - (H x f - f)
  have d0 : ∀ x : U, x.1 ∈ W.G → d x = 0 := fun x u => sub_eq_zero.2 (hf x u)
  have dd : ∀ x y, d (x * y) = d x + H x (d y) := fun x y => by simp only [d, cc, map_mul, End.mul_apply, map_sub]; abel
  have dc : ∀ x y, d (x * y) = d (y * x) := fun x y => by
    rw [show x * y = y * x * (x⁻¹ * y⁻¹ * x⁻¹⁻¹ * y⁻¹⁻¹) by group, dd, d0 (_ * y⁻¹⁻¹) (cm _ _), map_zero, add_zero]
  let I : Submodule _ _ := ⨅ x : U, ⨅ _ : x.1 ∈ W.G, eqLocus (H x) .id
  have mI : ∀ g, g ∈ I ↔ ∀ x : U, x.1 ∈ W.G → H x g = g := fun g => by simp [I]
  have dI : ∀ x, d x ∈ I := fun x => (mI _).2 fun y u => by simpa [dd, d0 y u] using dc y x
  have cI : ∀ x y, ∀ g ∈ I, H x (H y g) = H y (H x g) := fun x y g u => by
    rw [← End.mul_apply, ← map_mul, show x * y = y * x * (x⁻¹ * y⁻¹ * x⁻¹⁻¹ * y⁻¹⁻¹) by group, map_mul, End.mul_apply, (mI g).1 u _ (cm _ _), map_mul, End.mul_apply]
  obtain ⟨g, u⟩ := (injective_iff_surjective (f := (H φ - 1).restrict (p := I) fun g u => sub_mem ((mI _).2 fun y v => by rw [cI _ _ g u, (mI g).1 u y v]) u)).1
    ((injective_iff_map_eq_zero _).2 fun g u => Subtype.ext (inj _ (sub_eq_zero.1 (congrArg Subtype.val u)))) ⟨_, dI φ⟩
  have u : H φ g - g = d φ := congrArg Subtype.val u
  refine ⟨f + g, fun x _ => ?_⟩
  have := dc φ x
  rw [dd, dd, ← u, map_sub (H x), cI x φ _ g.2] at this
  have := inj (d x - (H x g - g)) (by rw [map_sub, map_sub (H φ) (H x g)]; linear_combination (norm := abel) this)
  simp only [d] at this
  rw [map_add]; linear_combination (norm := abel) this
end ProPGrothendieck.MarkedExtensions₂.B
