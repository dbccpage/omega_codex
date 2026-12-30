import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.PullbackAlongSection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' B₁ P₁ E₁ B₂ P₂ E₂ : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group B₁] [TopologicalSpace B₁] [Group P₁] [TopologicalSpace P₁] [Group E₁] [TopologicalSpace E₁]
  [Group B₂] [TopologicalSpace B₂] [Group P₂] [TopologicalSpace P₂] [Group E₂] [TopologicalSpace E₂]
  {χ : B →* ℤ_[p]ˣ} {M : Mx χ g n F E} {r : B' →* E} {r₁ : B₁ →* E} {r₂ : B₂ →* E}
theorem addedCusp_iso_trans {A : AddedCusp M r P E'} {A₁ : AddedCusp M r₁ P₁ E₁} {A₂ : AddedCusp M r₂ P₂ E₂} {i : B' → B₁} {i' : B₁ → B₂} {J : Subgroup B'} {J' : Subgroup B₁}
    {α : P ≃ₜ* P₁} {β : P₁ ≃ₜ* P₂} (h : IsAddedCuspEquivariantIso A A₁ i J α) (h' : IsAddedCuspEquivariantIso A₁ A₂ i' J' β) (hJ : ∀ x ∈ J, i x ∈ J') : IsAddedCuspEquivariantIso A A₂ (i' ∘ i) J (α.trans β) := by
  obtain ⟨a1, a2, ⟨q, a3, a4⟩, a5⟩ := h
  obtain ⟨b1, b2, ⟨q', b3, b4⟩, b5⟩ := h'
  refine ⟨fun q => (b1 _).trans (a1 q), fun k => (b2 k).trans (β.toMulEquiv.toMonoidHom.map_isConj (a2 k)), ⟨β q * q', ?_, ?_⟩, fun e he => ?_⟩
  · rw [map_mul, b1, a3, b3, mul_one]
  · change β (α _) = _
    rw [a4, map_mul, map_mul, map_inv, b4]; group
  · obtain ⟨e', c1, c2, c3⟩ := a5 e he
    obtain ⟨e'', d1, d2, d3⟩ := b5 e' (c1 ▸ hJ _ he)
    exact ⟨e'', d1.trans (congrArg i' c1), d2.trans c2, fun q s h => d3 _ _ (c3 q s h)⟩
theorem exists_addedCusp_descent (hCU : HyperbolicSurfaceCuspLemma) [Pf E] [Pf P] [Pf E'] (A : AddedCusp M r P E') (H : Subgroup E) (hn : 2 < 2 * g + n) (hr : Continuous r) (rs : r.range = H) (hZ : ∀ x, r x = 1 → x ∈ A.Z) :
    ∃ (E'' : Type) (_ : Group E'') (_ : TopologicalSpace E'') (_ : Pf E'') (A' : AddedCusp M H.subtype P E''), IsAddedCuspEquivariantIso A A' (fun x => ⟨r x, rs.le ⟨x, rfl⟩⟩) ⊤ (.refl P) := by
  subst rs
  have rs := r.rangeRestrict_surjective
  let s : E' →* E := r.comp A.N.π.toMonoidHom
  have sc : Continuous s := hr.comp A.N.π.continuous
  let Z : Subgroup E' := (A.f.toMonoidHom.ker ⊓ s.ker) ⊓ (KernelConj A.N).ker
  have Zc : IsClosed (Z : Set E') := by
    refine ((isClosed_eq A.f.continuous continuous_const).inter (isClosed_eq sc continuous_const)).inter ?_
    have : ((KernelConj A.N).ker : Set E') = ⋂ q, {e | KernelConj A.N e q = q} := by
      ext e; simp [MulEquiv.ext_iff]
    change IsClosed ((KernelConj A.N).ker : Set E')
    rw [this]
    exact isClosed_iInter fun q => isClosed_eq (continuous_kernelConj_apply A.N continuous_id continuous_const) continuous_const
  obtain ⟨D, _, _, _, k, ks, kk⟩ := exists_profinite_quotient_ker_eq Z inferInstance Zc
  obtain ⟨π, p1, p2⟩ := hs_via (.id D) k.toMonoidHom s continuous_id k.continuous_toFun sc ks (kk.le.trans fun _ h => h.1.2)
  obtain ⟨f, f1, f2⟩ := hs_via (.id D) k.toMonoidHom A.f.toMonoidHom continuous_id k.continuous_toFun A.f.continuous ks (kk.le.trans fun _ h => h.1.1)
  replace p2 : ∀ e, π (k e) = r (A.N.π e) := fun e => p2 _ e rfl
  replace f2 : ∀ e, f (k e) = A.f e := fun e => f2 _ e rfl
  have ji : Function.Injective (k.comp A.N.j) := (injective_iff_map_eq_one (k.comp A.N.j)).2 fun q o => by
    have h : KernelConj A.N (A.N.j q) = 1 := (kk.le o).2
    rw [kernelConj_j_eq_conj] at h
    refine (hCU p g (n + 1) P A.N.S (by omega)).1.le (Subgroup.mem_center_iff.2 fun y => ?_)
    exact (mul_inv_eq_iff_eq_mul.1 (MulEquiv.congr_fun h y)).symm
  have pm : ∀ d, π d ∈ r.range := ks.forall.2 fun e => ⟨_, (p2 e).symm⟩
  refine ⟨D, _, _, ‹_›, ⟨⟨A.N.S, k.comp A.N.j, ⟨π.codRestrict _ pm, p1.subtype_mk _⟩, ji, rs.forall.2 (A.N.surj.forall.2 fun e => ⟨k e, Subtype.ext (p2 e)⟩), ks.forall.2 fun e => ⟨fun h => ?_, ?_⟩,
    ks.forall.2 fun e σ h => ?_⟩, ⟨f, f1⟩, A.φ, fun q => (f2 _).trans (A.fj q), ks.forall.2 fun e => ?_, A.onto, A.ker, A.old, A.orientationCompat, rs.forall.2 fun x => ?_⟩,
    fun _ => rfl, fun _ => IsConj.refl _, ⟨1, map_one _, by rw [one_mul, inv_one, mul_one]; rfl⟩, fun e _ => ⟨k e, Subtype.ext (p2 e), f2 e, fun q s h => ?_⟩⟩
  · obtain ⟨h1, e', h2, h3, h4⟩ := hZ _ ((p2 e).symm.trans (congrArg Subtype.val h))
    obtain ⟨q, hq⟩ := (A.N.ex (e * e'⁻¹)).1 (by simp [h2])
    have : k e' = 1 := kk.ge ⟨⟨h3, (congrArg r h2).trans h1⟩, MulEquiv.ext fun q => A.N.inj (by rw [j_kernelConj, (h4 q).eq]; simp)⟩
    exact ⟨q, (congrArg k hq).trans (by simp [this])⟩
  · rintro ⟨q, h⟩
    rw [← h]
    exact Subtype.ext ((p2 _).trans ((congrArg r (Mx_proj_comp_j A.N q)).trans (map_one r)))
  · have := A.N.mark e σ fun q => by
      rw [← j_kernelConj]
      refine congrArg _ (ji ((h q).trans ?_))
      change _ = k (A.N.j _)
      rw [j_kernelConj, map_mul, map_mul, map_inv]; rfl
    change A.N.S.HasCuspExponent σ (χ (M.π (π _)))
    rwa [p2]
  · change M.π (f _) = M.π (π _)
    rw [f2, p2, A.base]
  · obtain ⟨e, h1, h2, h3⟩ := A.pt x
    refine ⟨k e, Subtype.ext ((p2 e).trans (congrArg r h1)), (f2 e).trans h2, ?_⟩
    have := congrArg k h3
    rw [map_mul, map_mul, map_inv] at this
    exact this
  · have := congrArg k h
    rw [map_mul, map_mul, map_inv] at this
    exact this
end
theorem xv_of_cu_xu : HyperbolicSurfaceCuspLemma → MovingCuspUnique → PullbackSectionLemma2 := by
  intro cu xu p _ g n B F E _ _ _ _ _ _ _ _ _ χ M B' P E' P' E'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r A U hn hχ hr hF ⟨y, hy⟩ hZ
  have e : r.range = (r.range.map M.π.toMonoidHom).comap M.π.toMonoidHom := (Subgroup.comap_map_eq_self fun z hz => by
    obtain ⟨q, rfl⟩ := (M.ex z).1 hz
    exact hF q).symm
  obtain ⟨D, _, _, _, A', h⟩ := exists_addedCusp_descent cu A _ hn hr e hZ
  obtain ⟨α, h', -⟩ := xu p g n B F E P D P' E'' χ M _ A' U hn hχ ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, hy⟩
  exact ⟨_, (addedCusp_iso_trans h h' fun _ _ => trivial :)⟩
end ProPGrothendieck.CuspidalExtension
