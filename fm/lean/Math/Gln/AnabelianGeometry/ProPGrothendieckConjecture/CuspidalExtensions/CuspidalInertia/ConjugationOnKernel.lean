import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E''] {χ : B →* ℤ_[p]ˣ}

theorem Mx_exists_j_eq_conj (M : Mx χ g n F E) (e : E) (q : F) : ∃ s, M.j s = e * M.j q * e⁻¹ := by
  rw [← M.ex]
  have : M.π (M.j q) = 1 := (M.ex _).2 ⟨q, rfl⟩
  simp [this]
theorem Mx_proj_comp_j (M : Mx χ g n F E) (q : F) : M.π (M.j q) = 1 := (M.ex _).2 ⟨q, rfl⟩
def KernelConjFun (M : Mx χ g n F E) (e : E) (q : F) : F := (Mx_exists_j_eq_conj M e q).choose
theorem j_kernelConjFun (M : Mx χ g n F E) (e : E) (q : F) : M.j (KernelConjFun M e q) = e * M.j q * e⁻¹ := (Mx_exists_j_eq_conj M e q).choose_spec
def KernelConj (M : Mx χ g n F E) : E →* MulAut F where
  toFun e :=
    { toFun := KernelConjFun M e
      invFun := KernelConjFun M e⁻¹
      left_inv := fun q => M.inj (by simp [j_kernelConjFun, mul_assoc])
      right_inv := fun q => M.inj (by simp [j_kernelConjFun, mul_assoc])
      map_mul' := fun x y => M.inj (by simp [j_kernelConjFun, mul_assoc]) }
  map_one' := by
    ext q; apply M.inj; change M.j (KernelConjFun M 1 q) = M.j q; simp [j_kernelConjFun]
  map_mul' x y := by
    ext q; apply M.inj; change M.j (KernelConjFun M (x * y) q) = M.j (KernelConjFun M x (KernelConjFun M y q)); simp [j_kernelConjFun, mul_assoc]
theorem j_kernelConj (M : Mx χ g n F E) (e : E) (q : F) : M.j (KernelConj M e q) = e * M.j q * e⁻¹ := j_kernelConjFun M e q
theorem kernelConj_j_eq_conj (M : Mx χ g n F E) (q : F) : KernelConj M (M.j q) = MulAut.conj q := by
  ext s; apply M.inj; simp [j_kernelConj]
theorem continuous_kernelConj_apply [Pf F] [Pf E] (M : Mx χ g n F E) {Z : Type} [TopologicalSpace Z] {a : Z → E} {b : Z → F}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun z => KernelConj M (a z) (b z) := by
  have h := (M.j.continuous.isClosedEmbedding M.inj).isInducing
  rw [h.continuous_iff]
  have : (M.j ∘ fun z => KernelConj M (a z) (b z)) = fun z => a z * M.j (b z) * (a z)⁻¹ := by
    funext z; exact j_kernelConj M _ _
  change Continuous (M.j ∘ fun z => KernelConj M (a z) (b z))
  rw [this]
  have := M.j.continuous
  fun_prop
theorem map_ofAdd_eq_ofAdd_mul_of_map_one [Pf P'] (σ : P →* P') (hσ : Continuous σ) (c : Multiplicative ℤ_[p] →ₜ* P) (c' : Multiplicative ℤ_[p] →ₜ* P')
    (u : ℤ_[p]) (h : σ (c (ofAdd 1)) = c' (ofAdd u)) (t : ℤ_[p]) : σ (c (ofAdd t)) = c' (ofAdd (u * t)) := by
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq ?_ ?_) fun m => ?_
  · exact hσ.comp (c.continuous.comp continuous_ofAdd)
  · exact c'.continuous.comp (continuous_ofAdd.comp (by fun_prop))
  · have h1 : ofAdd ((m : ℤ_[p])) = ofAdd (1 : ℤ_[p]) ^ m := by rw [← ofAdd_nsmul]; simp
    have h2 : ofAdd (u * m) = ofAdd u ^ m := by rw [← ofAdd_nsmul]; simp [mul_comm]
    rw [h1, h2, map_pow, map_pow, map_pow, h]
theorem isConj_map_ofAdd_of_isConj_one [Pf P'] (σ : P →* P') (hσ : Continuous σ) (c : Multiplicative ℤ_[p] →ₜ* P) (c' : Multiplicative ℤ_[p] →ₜ* P')
    (h : IsConj (c' (ofAdd 1)) (σ (c (ofAdd 1)))) (t : ℤ_[p]) : IsConj (c' (ofAdd t)) (σ (c (ofAdd t))) := by
  obtain ⟨k, hk⟩ := isConj_iff.1 h.symm
  have := map_ofAdd_eq_ofAdd_mul_of_map_one ((MulAut.conj k).toMonoidHom.comp σ) (by
    change Continuous fun x => k * σ x * k⁻¹
    fun_prop) c c' 1 hk t
  rw [one_mul] at this
  exact (isConj_iff.2 ⟨k, this⟩).symm
theorem exists_perm_isConj_cusp_generators (hCU : HyperbolicSurfaceCuspLemma) [Pf F] (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) (σ : MulAut F) (u : ℤ_[p])
    (hs : ∀ i, ∃ i', IsConj (S.c i' (ofAdd u)) (σ (S.c i (ofAdd 1)))) :
    ∃ s : Equiv.Perm (Fin n), ∀ i, IsConj (S.c (s i) (ofAdd u)) (σ (S.c i (ofAdd 1))) := by
  choose s hs using hs
  have hi : Function.Injective s := by
    intro i k hik
    have h1 := hs i
    rw [hik] at h1
    have h2 := (σ.symm.toMonoidHom).map_isConj (h1.symm.trans (hs k))
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h2
    exact (((hCU p g n F S h).2.2 k).2.2 i 1 h2).1
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hi), hs⟩
variable {M : Mx χ g n F E} {r : B' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r P' E'')
theorem phi_kernelConj_eq_kernelConj_phi (e : E') (q : P) : A.φ (KernelConj A.N e q) = KernelConj M (A.f e) (A.φ q) := by
  apply M.inj
  rw [j_kernelConj, ← A.fj, ← A.fj, j_kernelConj]; simp
theorem phi_last_cusp_generator_eq_one [Pf F] (t : ℤ_[p]) : A.φ (A.N.S.c (Fin.last n) (ofAdd t)) = 1 := by
  have h : A.N.S.c (Fin.last n) (ofAdd 1) ∈ (A.φ.toMonoidHom.ker : Set P) := by
    rw [A.ker]; exact subset_closure (Subgroup.subset_normalClosure rfl)
  exact map_ofAdd_eq_ofAdd_mul_of_map_one A.φ.toMonoidHom A.φ.continuous _ 1 1 h t
def LastCuspNormalisingLifts : Subgroup E' where
  carrier := {e | A.f e = r (A.N.π e) ∧ ∀ t, KernelConj A.N e (A.N.S.c (Fin.last n) (ofAdd t)) =
    A.N.S.c (Fin.last n) (ofAdd ((χ (M.π (r (A.N.π e))) : ℤ_[p]) * t))}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨by simp [h1, h3], fun t => ?_⟩
    rw [map_mul, MulAut.mul_apply, h4, h2]; simp [mul_assoc]
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    refine ⟨by simp [h1], fun t => ?_⟩
    rw [map_inv, MulAut.inv_def, MulEquiv.symm_apply_eq, h2]; simp
theorem isClosed_subgroupD [Pf E] [Pf P] [Pf E'] (hr : Continuous r) (hχ : Continuous fun x => χ (M.π (r x))) : IsClosed (LastCuspNormalisingLifts A : Set E') := by
  have h1 := A.N.π.continuous
  refine IsClosed.inter (isClosed_eq A.f.continuous (hr.comp h1)) ?_
  change IsClosed {e | ∀ t, KernelConj A.N e (A.N.S.c (Fin.last n) (ofAdd t)) =
    A.N.S.c (Fin.last n) (ofAdd ((χ (M.π (r (A.N.π e))) : ℤ_[p]) * t))}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun t => isClosed_eq (continuous_kernelConj_apply A.N continuous_id continuous_const) ?_
  exact (A.N.S.c _).continuous.comp (continuous_ofAdd.comp ((Units.continuous_val.comp (hχ.comp h1)).mul continuous_const))
theorem exists_mem_subgroupD_proj_eq [Pf P] [Pf E'] (x : B') : ∃ e ∈ LastCuspNormalisingLifts A, A.N.π e = x := by
  obtain ⟨e, h1, h2, h3⟩ := A.pt x
  refine ⟨e, ⟨by rw [h1, h2], fun t => ?_⟩, h1⟩
  rw [h1]
  exact map_ofAdd_eq_ofAdd_mul_of_map_one (KernelConj A.N e).toMonoidHom (continuous_kernelConj_apply A.N continuous_const continuous_id) _ _ _
    (A.N.inj (by rw [← h3]; exact j_kernelConj _ _ _)) t
def IntertwinesKernelConj (J : Subgroup B') (α : P → P') : Prop := ∀ e, A.N.π e ∈ J → ∃ e', A'.N.π e' = A.N.π e ∧ A'.f e' = A.f e ∧
  ∀ q, KernelConj A'.N e' (α q) = α (KernelConj A.N e q)
def IsNormalisedCuspidalIso (α : P ≃* P') : Prop := Continuous α ∧ Continuous α.symm ∧ (∀ q, A'.φ (α q) = A.φ q) ∧
  (∀ k t, IsConj (A'.N.S.c k (ofAdd t)) (α (A.N.S.c k (ofAdd t)))) ∧
  ∀ t, α (A.N.S.c (Fin.last n) (ofAdd t)) = A'.N.S.c (Fin.last n) (ofAdd t)
theorem conjEquivariant_conj_of_phi_eq_one (J : Subgroup B') (α : P → P') (h : IntertwinesKernelConj A A' J α) (k : P') (hk : A'.φ k = 1) :
    IntertwinesKernelConj A A' J fun q => k * α q * k⁻¹ := by
  intro e he
  obtain ⟨e', h1, h2, h3⟩ := h e he
  refine ⟨A'.N.j k * e' * A'.N.j k⁻¹, by simp [Mx_proj_comp_j, h1], by simp [A'.fj, hk, h2], fun q => ?_⟩
  rw [map_mul (KernelConj A'.N), map_mul (KernelConj A'.N), kernelConj_j_eq_conj, kernelConj_j_eq_conj]
  beta_reduce
  rw [← h3]
  simp [mul_assoc]
theorem conjEquivariant_iff_exists_lift (J : Subgroup B') (α : P → P') : IntertwinesKernelConj A A' J α ↔ ∀ e, A.N.π e ∈ J → ∃ e', A'.N.π e' = id (A.N.π e) ∧ A'.f e' = A.f e ∧
    ∀ q s, e * A.N.j q * e⁻¹ = A.N.j s → e' * A'.N.j (α q) * e'⁻¹ = A'.N.j (α s) := by
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun e' => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h q s hs
    rw [← j_kernelConj] at hs ⊢
    rw [h, A.N.inj hs]
  · intro h q
    apply A'.N.inj
    rw [j_kernelConj]
    exact h _ _ (j_kernelConj _ _ _).symm
theorem exists_conj_normalised_of_ev [Pf P] [Pf P'] (J : Subgroup B') (α : P ≃ₜ* P') (h : IsAddedCuspEquivariantIso A A' id J α) :
    ∃ (k : P') (β : P ≃* P'), A'.φ k = 1 ∧ (∀ q, α q = k * β q * k⁻¹) ∧ IsNormalisedCuspidalIso A A' β ∧ IntertwinesKernelConj A A' J β := by
  obtain ⟨h1, h2, ⟨k, h3, h4⟩, h5⟩ := h
  have hc : Continuous (α.toMulEquiv.trans (MulAut.conj k⁻¹)) := by
    change Continuous fun x => k⁻¹ * α x * k⁻¹⁻¹
    fun_prop
  refine ⟨k, α.toMulEquiv.trans (MulAut.conj k⁻¹), h3, fun q => ?_, ⟨hc, ?_, fun q => ?_, fun i t => ?_, fun t => ?_⟩, ?_⟩
  · change α q = k * (k⁻¹ * α q * k⁻¹⁻¹) * k⁻¹
    group
  · change Continuous fun x => α.symm (k⁻¹⁻¹ * x * k⁻¹)
    fun_prop
  · change A'.φ (k⁻¹ * α q * k⁻¹⁻¹) = _
    simp [h3, h1]
  · refine isConj_map_ofAdd_of_isConj_one (α.toMulEquiv.trans (MulAut.conj k⁻¹)).toMonoidHom hc _ _ ?_ t
    exact (h2 i).trans (isConj_iff.2 ⟨k⁻¹, rfl⟩)
  · have := map_ofAdd_eq_ofAdd_mul_of_map_one (α.toMulEquiv.trans (MulAut.conj k⁻¹)).toMonoidHom hc (A.N.S.c (Fin.last n)) (A'.N.S.c (Fin.last n)) 1 (by
      change k⁻¹ * α _ * k⁻¹⁻¹ = _
      rw [h4]; group) t
    rwa [one_mul] at this
  · exact conjEquivariant_conj_of_phi_eq_one A A' J α ((conjEquivariant_iff_exists_lift A A' J α).2 h5) k⁻¹ (by simp [h3])
theorem key_exists_kernelConj_mul_inv_eq_conj (hCU : HyperbolicSurfaceCuspLemma) [Pf P'] (h : 2 < 2 * g + n) (J : Subgroup B') (β : P ≃* P') (hN : IsNormalisedCuspidalIso A A' β) (hE : IntertwinesKernelConj A A' J β)
    (e : E') (e' : E'') (he : e ∈ LastCuspNormalisingLifts A) (he' : e' ∈ LastCuspNormalisingLifts A') (hp : A.N.π e = A'.N.π e') (hJ : A.N.π e ∈ J) :
    ∃ t, KernelConj A'.N e' * (MulAut.congr β (KernelConj A.N e))⁻¹ = MulAut.conj (A'.N.S.c (Fin.last n) (ofAdd t)) := by
  obtain ⟨d, h1, -, h3⟩ := hE e hJ
  obtain ⟨q, hq⟩ := (A'.N.ex (e' * d⁻¹)).1 (by simp [h1, hp])
  have hd : MulAut.congr β (KernelConj A.N e) = KernelConj A'.N d := by
    ext x
    obtain ⟨y, rfl⟩ := β.surjective x
    rw [h3]; simp
  have h4 : KernelConj A'.N e' * (KernelConj A'.N d)⁻¹ = MulAut.conj q := by rw [← kernelConj_j_eq_conj A'.N, hq]; simp
  have h5 : ∀ x, KernelConj A'.N e' x = q * KernelConj A'.N d x * q⁻¹ := fun x => by
    rw [mul_inv_eq_iff_eq_mul.1 h4]; rfl
  have h6 := h5 (β (A.N.S.c (Fin.last n) (ofAdd (((χ (M.π (r (A.N.π e))))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))))
  rw [h3, he.2, hN.2.2.2.2, hN.2.2.2.2, he'.2, ← hp, Units.mul_inv] at h6
  obtain ⟨t, ht⟩ := ((hCU p g (n + 1) P' A'.N.S (by omega)).2.2 (Fin.last n)).2.1 q (mul_inv_eq_iff_eq_mul.1 h6.symm)
  exact ⟨toAdd t, by rw [hd, h4, ht]; rfl⟩
end ProPGrothendieck.CuspidalExtension
