import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.VanishingOnGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [TotallyDisconnectedSpace Γ]

def homsKillingSubgroup (V N : Subgroup F) : Submodule ℂ_[p] (ContinuousPadicComplexHoms p V) where
  carrier := {φ | ∀ u : V, (u : F) ∈ N → (φ : V → ℂ_[p]) u = 0}
  add_mem' := by
    intro f g hf hg u hu
    simp [hf u hu, hg u hu]
  zero_mem' := by intro u hu; simp
  smul_mem' := by
    intro c f hf u hu
    simp [hf u hu]

theorem exists_embedding_homsKillingSubgroup {V N : Subgroup F} (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π)
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b) :
    ∃ L : homsKillingSubgroup (p := p) V N →ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]), Function.Injective L := by
  classical
  choose s hs using hQ.2.1
  let L : homsKillingSubgroup (p := p) V N →ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]) :=
    { toFun := fun φ j => ((φ : ContinuousPadicComplexHoms p V) : V → ℂ_[p]) (s ((Sum.elim a b j : (⊤ : Subgroup Γ)) : Γ))
      map_add' := fun φ ψ => by funext j; rfl
      map_smul' := fun c φ => by funext j; rfl }
  refine ⟨L, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have h0 := zero_quo hV hQ ha ((φ : ContinuousPadicComplexHoms p V) : V → ℂ_[p]) (φ : ContinuousPadicComplexHoms p V).2 φ.2
    (fun j => ⟨s _, hs _, congrFun hφ j⟩)
  exact Subtype.ext (Subtype.ext h0)

theorem X_fd {V N : Subgroup F} (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π)
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b) :
    FiniteDimensional ℂ_[p] (homsKillingSubgroup (p := p) V N) := by
  obtain ⟨L, hL⟩ := exists_embedding_homsKillingSubgroup hV hQ ha
  exact FiniteDimensional.of_injective L hL

theorem finrank_homsKillingSubgroup_le {V N : Subgroup F} (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π)
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b) :
    Module.finrank ℂ_[p] (homsKillingSubgroup (p := p) V N) ≤ 2 * h := by
  classical
  obtain ⟨L, hL⟩ := exists_embedding_homsKillingSubgroup hV hQ ha
  have := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
  omega

def pullbackHomCp {V : Subgroup F} (π : V →* Γ) (l : Γ → ℤ_[p]) : V → ℂ_[p] := fun v => (rankOneBaseCp p).ι (l (π v))

theorem isHom_pullbackHomCp {V : Subgroup F} {π : V →* Γ} (hπ : Continuous π) {l : Γ → ℤ_[p]}
    (hl : IsHom p ⊤ l) : isContinuousHomToCp p V (pullbackHomCp π l) := by
  have hlc : Continuous l := by
    rw [← continuousOn_univ, ← Subgroup.coe_top]; exact hl.1
  refine ⟨(rankOneBaseCp p).ι_cont.comp (hlc.comp hπ), fun u v => ?_⟩
  show (rankOneBaseCp p).ι (l (π (u * v))) = (rankOneBaseCp p).ι (l (π u)) + (rankOneBaseCp p).ι (l (π v))
  rw [map_mul, hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _), map_add]

theorem pullbackHomCp_mem_homsKillingSubgroup {V N : Subgroup F} {π : V →* Γ} (hQ : UniformWeights.Quo V N π) {l : Γ → ℤ_[p]}
    (hl : IsHom p ⊤ l) : (⟨pullbackHomCp π l, isHom_pullbackHomCp hQ.1 hl⟩ : ContinuousPadicComplexHoms p V) ∈ homsKillingSubgroup (p := p) V N := by
  intro u hu
  show (rankOneBaseCp p).ι (l (π u)) = 0
  have h1 : l 1 = 0 := by
    have := hl.2 1 (Subgroup.mem_top _) 1 (Subgroup.mem_top _)
    rw [mul_one] at this
    exact left_eq_add.1 this
  rw [(hQ.2.2 u).2 hu, h1, map_zero]

theorem finrank_homsKillingSubgroup_eq {V N : Subgroup F} (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π)
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b) (h2 : 2 ≤ h) :
    Module.finrank ℂ_[p] (homsKillingSubgroup (p := p) V N) = 2 * h := by
  classical
  have hfd := X_fd hV hQ ha
  refine le_antisymm (finrank_homsKillingSubgroup_le hV hQ ha) ?_
  have hSΓ : SurfSys p (⊤ : Subgroup Γ) h a b := ⟨h2, ha.1, ha.2⟩
  obtain ⟨πd, hπd, hπde⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p hSΓ
  choose s hs using hQ.2.1
  let χ : Fin h ⊕ Fin h → homsKillingSubgroup (p := p) V N := fun j => ⟨_, pullbackHomCp_mem_homsKillingSubgroup hQ (hπd j)⟩
  let R : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] homsKillingSubgroup (p := p) V N :=
    { toFun := fun e => ∑ j, e j • χ j
      map_add' := by intro e e'; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c e; simp [Finset.smul_sum, smul_smul] }
  have hev : ∀ (e : Fin h ⊕ Fin h → ℂ_[p]) (k : Fin h ⊕ Fin h),
      (((R e : homsKillingSubgroup (p := p) V N) : ContinuousPadicComplexHoms p V) : V → ℂ_[p]) (s ((Sum.elim a b k : (⊤ : Subgroup Γ)) : Γ)) = e k := by
    intro e k
    have hι : ∀ (k j : Fin h ⊕ Fin h), (rankOneBaseCp p).ι (if k = j then 1 else 0) =
        if k = j then 1 else 0 := fun k j => by split_ifs <;> simp
    show (((∑ j, e j • χ j : homsKillingSubgroup (p := p) V N) : ContinuousPadicComplexHoms p V) : V → ℂ_[p]) _ = e k
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [χ, pullbackHomCp, hs, hπde, hι, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    funext k
    rw [← hev e k, he]
    rfl
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
  omega

theorem form_pullback_eq_mul_quotient_form {V N : Subgroup F} (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π)
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b) (h2 : 2 ≤ h)
    {gD : ℕ} {aD bD : Fin gD → V} (hSD : SurfSys p V gD aD bD) {l l' : F → ℤ_[p]}
    (hl : UniformWeights.IsContinuousHomKilling p V N l) (hl' : UniformWeights.IsContinuousHomKilling p V N l') (hne : om p aD bD l l' ≠ 0) :
    ∃ y : ℤ_[p], y ≠ 0 ∧ ∀ m m' : Γ → ℤ_[p], IsHom p ⊤ m → IsHom p ⊤ m' →
      om p (fun i => (⟨π (aD i), Subgroup.mem_top _⟩ : (⊤ : Subgroup Γ)))
        (fun i => (⟨π (bD i), Subgroup.mem_top _⟩ : (⊤ : Subgroup Γ))) m m' = y * om p a b m m' := by
  have hSΓ : SurfSys p (⊤ : Subgroup Γ) h a b := ⟨h2, ha.1, ha.2⟩
  let ψ : V →* (⊤ : Subgroup Γ) := π.codRestrict ⊤ (fun x => Subgroup.mem_top _)
  have hprod : (List.ofFn fun i => ψ (aD i) * ψ (bD i) * (ψ (aD i))⁻¹ * (ψ (bD i))⁻¹).prod = 1 := by
    have := congrArg ψ hSD.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at this
    simpa [Function.comp_def] using this
  obtain ⟨y, hy⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p Γ ⊤ h gD a b (fun i => ψ (aD i)) (fun i => ψ (bD i)) hSΓ hprod
  have hdesc : ∀ m : F → ℤ_[p], UniformWeights.IsContinuousHomKilling p V N m → ∃ mb : Γ → ℤ_[p], IsHom p ⊤ mb ∧ ∀ v : V, mb (π v) = m v := by
    intro m hm
    obtain ⟨mb, hmc, hma, hmv⟩ := exists_continuous_hom_descend_quotient hV hQ (fun v : V => m v) (continuousOn_iff_continuous_restrict.1 hm.1.1)
      (fun x y => hm.1.2 x x.2 y y.2) (fun v hv => hm.2 v hv)
    exact ⟨mb, ⟨hmc.continuousOn, fun x _ y _ => hma x y⟩, hmv⟩
  obtain ⟨lb, hlb, hlbv⟩ := hdesc l hl
  obtain ⟨lb', hlb', hlbv'⟩ := hdesc l' hl'
  refine ⟨y, fun hy0 => hne ?_, fun m m' hm hm' => hy m m' hm hm'⟩
  have e1 := hy lb lb' hlb hlb'
  rw [hy0, zero_mul] at e1
  rw [← e1]
  unfold om
  refine Finset.sum_congr rfl fun i _ => ?_
  show l (aD i) * l' (bD i) - l (bD i) * l' (aD i) =
    lb (π (aD i)) * lb' (π (bD i)) - lb (π (bD i)) * lb' (π (aD i))
  rw [hlbv, hlbv, hlbv', hlbv']

theorem X_nondeg {V N : Subgroup F} (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π)
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b) (h2 : 2 ≤ h)
    {gD : ℕ} {aD bD : Fin gD → V} {y : ℤ_[p]} (hy0 : y ≠ 0)
    (hy : ∀ m m' : Γ → ℤ_[p], IsHom p ⊤ m → IsHom p ⊤ m' →
      om p (fun i => (⟨π (aD i), Subgroup.mem_top _⟩ : (⊤ : Subgroup Γ)))
        (fun i => (⟨π (bD i), Subgroup.mem_top _⟩ : (⊤ : Subgroup Γ))) m m' = y * om p a b m m')
    (φ : ContinuousPadicComplexHoms p V) (hφ : φ ∈ homsKillingSubgroup (p := p) V N)
    (h0 : ∀ ψ ∈ homsKillingSubgroup (p := p) V N, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionBilinCp p aD bD φ ψ = 0) : φ = 0 := by
  classical
  have hSΓ : SurfSys p (⊤ : Subgroup Γ) h a b := ⟨h2, ha.1, ha.2⟩
  obtain ⟨f', hf'c, hf'a, hf'v⟩ := exists_continuous_hom_descend_quotient hV hQ (φ : V → ℂ_[p]) φ.2.1 φ.2.2 hφ
  set φb : (⊤ : Subgroup Γ) → ℂ_[p] := fun u => f' u.1 with hφbdef
  have hφb : isContinuousHomToCp p ⊤ φb := ⟨hf'c.comp continuous_subtype_val, fun x y => hf'a _ _⟩
  obtain ⟨πd, hπd, hπde⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p hSΓ
  have hspanΓ := fun (ψ : (⊤ : Subgroup Γ) → ℂ_[p]) (hψ : isContinuousHomToCp p ⊤ ψ) (u : (⊤ : Subgroup Γ)) =>
    AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_span p isOpen_univ hSΓ hπd hπde hψ u
  have hφv : ∀ v : V, (φ : V → ℂ_[p]) v =
      ∑ j, φb (Sum.elim a b j) * pullbackHomCp π (πd j) v := by
    intro v
    rw [← hf'v v]
    exact hspanΓ φb hφb ⟨π v, Subgroup.mem_top _⟩
  have hchi : ∀ i j, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp p aD bD (pullbackHomCp π (πd i)) (pullbackHomCp π (πd j)) =
      (rankOneBaseCp p).ι (y * om p a b (πd i) (πd j)) := by
    intro i j
    rw [← hy _ _ (hπd i) (hπd j)]
    unfold AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp om pullbackHomCp
    simp only [map_sum, map_sub, map_mul]
  have hyι : (rankOneBaseCp p).ι y ≠ 0 := fun h => hy0 (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_iota_inj p h)
  have hkey : ∀ j, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp p a b φb (fun u => (rankOneBaseCp p).ι (πd j u)) = 0 := by
    intro j
    have hj := h0 _ (pullbackHomCp_mem_homsKillingSubgroup hQ (hπd j))
    rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionBilinCp_apply] at hj
    rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp_sum_left p aD bD _ _ _ _ hφv] at hj
    simp only [hchi, map_mul] at hj
    rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp_sum_left p a b φb _ _ _ (hspanΓ φb hφb)]
    simp only [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp_coe]
    have : (rankOneBaseCp p).ι y * ∑ i, φb (Sum.elim a b i) * (rankOneBaseCp p).ι (om p a b (πd i) (πd j)) = 0 := by
      rw [Finset.mul_sum, ← hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    exact (mul_eq_zero.1 this).resolve_left hyι
  have hall : ∀ ψ : ContinuousPadicComplexHoms p (⊤ : Subgroup Γ), AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp p a b φb (ψ : (⊤ : Subgroup Γ) → ℂ_[p]) = 0 := by
    intro ψ
    rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp_sum_right p a b φb _ _ _ (hspanΓ _ ψ.2)]
    exact Finset.sum_eq_zero fun j _ => by rw [hkey j, mul_zero]
  have hz := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_nondeg p isOpen_univ hSΓ ⟨φb, hφb⟩ hall
  apply Subtype.ext
  funext v
  rw [← hf'v v]
  exact congrFun (congrArg Subtype.val hz) ⟨π v, Subgroup.mem_top _⟩

end
end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights
