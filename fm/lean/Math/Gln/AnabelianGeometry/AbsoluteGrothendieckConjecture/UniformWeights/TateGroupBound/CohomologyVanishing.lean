import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.CrossedHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.NormPropertyQuotient

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]
variable {U : Subgroup G} {x : G} {χ : G → ZMod p}

def restrictRepToSubgroup (U : Subgroup G) (r : Representation (ZMod p) G M) : Representation (ZMod p) U M := r.comp U.subtype

theorem restrictRepToSubgroup_apply (r : Representation (ZMod p) G M) (u : U) : restrictRepToSubgroup U r u = r u.1 := rfl

theorem smooth_restrict (r : Representation (ZMod p) G M) (hr : HasOpenStabilizers p r) : HasOpenStabilizers p (restrictRepToSubgroup U r) :=
  fun m => (hr m).preimage continuous_subtype_val

theorem H1_E (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G)) : firstCohomologyVanishes (restrictRepToSubgroup U (locConstRep p G M)) := by
  intro c hch
  have hdec := existsUnique_inv_pow_mul_mem hc
  choose jy hjy hju hjq using hdec
  have hjm : ∀ y, ∀ u ∈ U, jy (y * u) = jy y := fun y u hu =>
    (hjq (y * u) (jy y) (hjy y) (by rw [← mul_assoc]; exact U.mul_mem (hju y) hu)).symm
  let uy : G → U := fun y => ⟨(x ^ jy y)⁻¹ * y, hju y⟩
  let g0 : G → M := fun y => (c (uy y)).1 (x ^ jy y)
  have key : ∀ y, ∀ u : U, g0 (y * u) = g0 y + (c u).1 y := by
    intro y u
    have e1 : uy (y * u) = uy y * u := Subtype.ext (by
      show (x ^ jy (y * u))⁻¹ * (y * u) = (x ^ jy y)⁻¹ * y * u
      rw [hjm y u u.2, mul_assoc])
    show (c (uy (y * u))).1 (x ^ jy (y * u)) = _
    rw [e1, hch.2, hjm y u u.2]
    show (c (uy y)).1 (x ^ jy y) + (c u).1 (x ^ jy y * ((x ^ jy y)⁻¹ * y)) = _
    rw [mul_inv_cancel_left]
  have hW : IsOpen (Subtype.val '' {w : U | c w = 0}) := hUo.isOpenMap_subtype_val _ (hch.1.isOpen_fiber 0)
  have hlc : IsLocallyConstant g0 :=
    isLocallyConstant_of_mul_right_invariant₂ g0 _ hW ⟨1, moduleCrossedHom_one _ c hch, rfl⟩ (fun y w hw => by
      obtain ⟨w', hw', rfl⟩ := hw
      rw [key y w', show c w' = 0 from hw']; simp)
  refine ⟨⟨g0, hlc⟩, fun u => Subtype.ext (funext fun y => ?_)⟩
  show (c u).1 y = g0 (y * u) - g0 y
  rw [key]; abel

theorem isLocallyConstant_extendByZero {Y : Type*} [Zero Y] (hUo : IsOpen (U : Set G)) (F : U → Y) (hF : IsLocallyConstant F) :
    IsLocallyConstant (fun y : G => if h : y ∈ U then F ⟨y, h⟩ else 0) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  by_cases hy : y ∈ U
  · obtain ⟨O, hO, hyO, hc⟩ := (IsLocallyConstant.iff_exists_open F).1 hF ⟨y, hy⟩
    refine ⟨Subtype.val '' O, hUo.isOpenMap_subtype_val _ hO, ⟨_, hyO, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    simp only [dif_pos u.2, dif_pos hy]
    exact hc u hu
  · refine ⟨(U : Set G)ᶜ, (Subgroup.isClosed_of_isOpen U hUo).isOpen_compl, hy, fun y' hy' => ?_⟩
    simp only [dif_neg hy, dif_neg (show y' ∉ U from hy')]

def subgroupRightRegularRep (U : Subgroup G) : Representation (ZMod p) U (LocallyConstant U (ZMod p)) where
  toFun z :=
    { toFun := fun φ => ⟨fun y => φ (y * z), φ.isLocallyConstant.comp_continuous (continuous_mul_const z)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun φ => LocallyConstant.ext fun y => by
    show φ (y * 1) = φ y; rw [mul_one]
  map_mul' y z := LinearMap.ext fun φ => LocallyConstant.ext fun w => by
    show φ (w * (y * z)) = φ (w * y * z); rw [mul_assoc]

def cosetExtensionByZero (hUo : IsOpen (U : Set G)) (j : ℕ) (m : M) : LocallyConstant U (ZMod p) →ₗ[ZMod p] locConstFuns p G M where
  toFun φ := ⟨fun y => if h : (x ^ j)⁻¹ * y ∈ U then φ ⟨_, h⟩ • m else 0,
    (isLocallyConstant_extendByZero hUo (fun u => φ u • m) (φ.isLocallyConstant.comp (· • m))).comp_continuous
      (continuous_const_mul _)⟩
  map_add' φ ψ := Subtype.ext (funext fun y => by
    show (if h : (x ^ j)⁻¹ * y ∈ U then (φ ⟨_, h⟩ + ψ ⟨_, h⟩) • m else 0) =
      (if h : (x ^ j)⁻¹ * y ∈ U then φ ⟨_, h⟩ • m else 0) + (if h : (x ^ j)⁻¹ * y ∈ U then ψ ⟨_, h⟩ • m else 0)
    split_ifs <;> simp [add_smul])
  map_smul' c φ := Subtype.ext (funext fun y => by
    show (if h : (x ^ j)⁻¹ * y ∈ U then (c * φ ⟨_, h⟩) • m else 0) =
      c • (if h : (x ^ j)⁻¹ * y ∈ U then φ ⟨_, h⟩ • m else 0)
    split_ifs <;> simp [mul_smul])

theorem La_apply (hUo : IsOpen (U : Set G)) (j : ℕ) (m : M) (φ : LocallyConstant U (ZMod p)) (y : G) :
    (cosetExtensionByZero (x := x) hUo j m φ).1 y = if h : (x ^ j)⁻¹ * y ∈ U then φ ⟨_, h⟩ • m else 0 := rfl

theorem La_eq_of_isOpen (hUo : IsOpen (U : Set G)) (j : ℕ) (m : M) (u : U) (φ : LocallyConstant U (ZMod p)) :
    cosetExtensionByZero (x := x) hUo j m (subgroupRightRegularRep U u φ) = restrictRepToSubgroup U (locConstRep p G M) u (cosetExtensionByZero (x := x) hUo j m φ) := by
  refine Subtype.ext (funext fun y => ?_)
  rw [La_apply, restrictRepToSubgroup_apply, rE_app, La_apply]
  by_cases h : (x ^ j)⁻¹ * y ∈ U
  · have h' : (x ^ j)⁻¹ * (y * u) ∈ U := by rw [← mul_assoc]; exact U.mul_mem h u.2
    rw [dif_pos h, dif_pos h']
    show φ (⟨_, h⟩ * u) • m = _
    congr 2; exact Subtype.ext (by simp [mul_assoc])
  · have h' : (x ^ j)⁻¹ * (y * u) ∉ U := by rw [← mul_assoc, U.mul_mem_cancel_right u.2]; exact h
    rw [dif_neg h, dif_neg h']

theorem H2_E [CompactSpace G] (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G)) {d : ℕ}
    (ρ : Fin d → MonoidAlgebra (ZMod p) U)
    (h3 : ∀ (r : Representation (ZMod p) U (LocallyConstant U (ZMod p))),
      (∀ (z y : U) (f : LocallyConstant U (ZMod p)), r z f y = f (y * z)) →
      ∀ f : LocallyConstant U (ZMod p), ∃ φ : Fin d → LocallyConstant U (ZMod p),
        ∑ i : Fin d, r.asAlgebraHom (ρ i) (φ i) = f) :
    secondCohomologyVanishes ρ (restrictRepToSubgroup U (locConstRep p G M)) := by
  intro f
  let P : locConstFuns p G M → Prop := fun w => ∃ v : Fin d → locConstFuns p G M,
    ∑ i : Fin d, (restrictRepToSubgroup U (locConstRep p G M)).asAlgebraHom (ρ i) (v i) = w
  have hP0 : P 0 := ⟨0, by simp⟩
  have hPa : ∀ w w', P w → P w' → P (w + w') := by
    rintro w w' ⟨v, rfl⟩ ⟨v', rfl⟩
    exact ⟨v + v', by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
  have hPL : ∀ j (m : M) ψ, P (cosetExtensionByZero (x := x) hUo j m ψ) := by
    intro j m ψ
    obtain ⟨φ, hφ⟩ := h3 (subgroupRightRegularRep U) (fun _ _ _ => rfl) ψ
    have hal : ∀ i, cosetExtensionByZero (x := x) hUo j m ((subgroupRightRegularRep U).asAlgebraHom (ρ i) (φ i)) =
        (restrictRepToSubgroup U (locConstRep p G M)).asAlgebraHom (ρ i) (cosetExtensionByZero (x := x) hUo j m (φ i)) := fun i =>
      by
        have := @map_asAlgebraHom_of_equivariant p _ U _ _ _ (LocallyConstant U (ZMod p)) (locConstFuns p G M) _ _ _ _ (subgroupRightRegularRep U) (restrictRepToSubgroup U (locConstRep p G M))
          (cosetExtensionByZero (x := x) hUo j m) (La_eq_of_isOpen hUo j m) (ρ i) (φ i)
        exact this
    refine ⟨fun i => cosetExtensionByZero (x := x) hUo j m (φ i), ?_⟩
    show ∑ i : Fin d, (restrictRepToSubgroup U (locConstRep p G M)).asAlgebraHom (ρ i) (cosetExtensionByZero (x := x) hUo j m (φ i)) = cosetExtensionByZero hUo j m ψ
    rw [← hφ, map_sum]
    simp only [hal]
  have hfin := f.2.range_finite
  let T := hfin.toFinset
  have hψlc : ∀ (j : ℕ) (m : M), IsLocallyConstant (fun u : U => if f.1 (x ^ j * u.1) = m then (1 : ZMod p) else 0) := by
    intro j m
    have h1 : IsLocallyConstant (fun u : U => f.1 (x ^ j * u.1)) :=
      f.2.comp_continuous ((continuous_const_mul (x ^ j)).comp continuous_subtype_val)
    exact h1.comp (fun v => if v = m then (1 : ZMod p) else 0)
  let ψ : ℕ → M → LocallyConstant U (ZMod p) := fun j m => ⟨_, hψlc j m⟩
  have hsum : f = ∑ j ∈ Finset.range p, ∑ m ∈ T, cosetExtensionByZero (x := x) hUo j m (ψ j m) := by
    refine Subtype.ext (funext fun y => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [Submodule.coe_sum, Finset.sum_apply, La_apply]
    have e1 : ∀ j, ∑ m ∈ T, (if h : (x ^ j)⁻¹ * y ∈ U then (ψ j m ⟨_, h⟩) • m else 0) =
        if (x ^ j)⁻¹ * y ∈ U then f.1 y else 0 := by
      intro j
      by_cases h : (x ^ j)⁻¹ * y ∈ U
      · simp only [dif_pos h, if_pos h]
        show ∑ m ∈ T, (if f.1 (x ^ j * ((x ^ j)⁻¹ * y)) = m then (1 : ZMod p) else 0) • m = f.1 y
        simp only [mul_inv_cancel_left, ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq]
        rw [if_pos (hfin.mem_toFinset.2 ⟨y, rfl⟩)]
      · simp only [dif_neg h, if_neg h, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun j _ => e1 j)]
    obtain ⟨j0, hj0, hu0, hq0⟩ := existsUnique_inv_pow_mul_mem hc y
    rw [Finset.sum_eq_single j0]
    · rw [if_pos hu0]
    · intro b hb hne; rw [if_neg]; intro hm; exact hne (hq0 b (Finset.mem_range.1 hb) hm)
    · intro hn; exact absurd (Finset.mem_range.2 hj0) hn
  rw [hsum]
  exact Finset.sum_induction _ P hPa hP0 fun j _ => Finset.sum_induction _ P hPa hP0 fun m _ => hPL j m (ψ j m)

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
