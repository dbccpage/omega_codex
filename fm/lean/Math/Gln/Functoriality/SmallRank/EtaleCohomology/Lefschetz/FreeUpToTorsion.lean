import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.CompositionMaps
section
noncomputable section
namespace EtaleCohomologyTheory
theorem mod_split {Λ V : Type*} [CommRing Λ] [AddCommGroup V] [Module Λ V] {ι : Type*} [Fintype ι] (c : ι → V)
    (s : Λ) (gen : ∀ x : V, s • x ∈ Submodule.span Λ (Set.range c))
    (ind : ∀ r : ι → Λ, ∑ j, r j • c j = 0 → ∀ j, s * r j = 0) :
    ∃ lam : ι → (V →ₗ[Λ] Λ), ∀ x, ∑ j, lam j x • c j = (s * s) • x := by
  have hR : ∀ x : V, ∃ r : ι → Λ, ∑ j, r j • c j = s • x := fun x =>
    (Submodule.mem_span_range_iff_exists_fun Λ).1 (gen x)
  choose R hR using hR
  have key : ∀ (r r' : ι → Λ), ∑ j, r j • c j = ∑ j, r' j • c j → ∀ j, s * r j = s * r' j := by
    intro r r' h j
    have := ind (r - r') (by simp [sub_smul, Finset.sum_sub_distrib, h])
    simpa [mul_sub, sub_eq_zero] using this j
  refine ⟨fun j => { toFun := fun x => s * R x j, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    have := key (R (x + y)) (R x + R y) (by simp [add_smul, Finset.sum_add_distrib, hR, smul_add]) j
    simpa [mul_add] using this
  · intro a x
    have := key (R (a • x)) (a • R x) (by
      rw [hR]
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hR]
      exact smul_comm s a x) j
    simpa [mul_left_comm] using this
  · intro x
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp [mul_smul, ← Finset.smul_sum, hR]
theorem gen_transfer {Λ V V' : Type*} [CommRing Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V']
    {ι : Type*} [Fintype ι] (A : V →ₗ[Λ] V') (hA : Function.Injective A) (c : ι → V) (s : Λ)
    (gen : ∀ x : V', s • x ∈ Submodule.span Λ (Set.range (A ∘ c))) (x : V) :
    s • x ∈ Submodule.span Λ (Set.range c) := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).1 (gen (A x))
  refine (Submodule.mem_span_range_iff_exists_fun Λ).2 ⟨r, hA ?_⟩
  simpa [map_sum] using hr
theorem ind_transfer {Λ V V' : Type*} [CommRing Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V']
    {ι : Type*} [Fintype ι] (A : V →ₗ[Λ] V') (c : ι → V) (s : Λ)
    (ind : ∀ r : ι → Λ, ∑ j, r j • (A ∘ c) j = 0 → ∀ j, s * r j = 0) :
    ∀ r : ι → Λ, ∑ j, r j • c j = 0 → ∀ j, s * r j = 0 := by
  intro r hr
  exact ind r (by simpa [map_sum] using congrArg A hr)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
theorem exists_eq_ofD0_single_map {X : SmallScheme₂} {F G : Sh Λ X} (ψ : DerivedArrowOver (𝟙 X) 0 ((singleTerm₂ Λ X).obj F) ((singleTerm₂ Λ X).obj G)) :
    ∃ a : G ⟶ F, ψ = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a) := by
  obtain ⟨b, rfl⟩ := DerivedArrowOver.ofSh_bij.2 ψ
  exact ⟨(etalePullbackIdIso Λ X).inv.app G ≫ b, by rw [DerivedArrowOver.ofD_degreeZero_single_map, Iso.hom_inv_id_app_assoc]⟩
theorem ofD₀_zero' {X : SmallScheme₂} {K L : D Λ X} : DerivedArrowOver.ofD₀ (0 : L ⟶ K) = 0 := by
  show DerivedArrowOver.ofDEquiv K L 0 (ShiftedHom.mk₀ 0 rfl 0) = 0
  rw [ShiftedHom.mk₀_zero]
  exact map_zero _
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
instance Γ'_isEquivalence : (Γ' Λ (Sp Ω)).IsEquivalence := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  exact (cstAdj Λ (Sp Ω)).isEquivalence_right_of_isEquivalence_left
theorem pt_inj {F G : Sh Λ (Sp Ω)} (ψ : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((singleTerm₂ Λ _).obj F) ((singleTerm₂ Λ _).obj G))
    (h : ∀ x : EtaleHypercohomology ((singleTerm₂ Λ _).obj G) 0, ψ.comp x (𝟙 _) 0 = 0) : ψ = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_ofD0_single_map ψ
  have ha : (Γ' Λ (Sp Ω)).map a = 0 := by
    ext y
    obtain ⟨x, rfl⟩ := (h0Equiv G).surjective y
    rw [← h0Equiv_map, DerivedArrowOver.act_id_map _ _ (by omega), h x, map_zero]
    rfl
  have : a = 0 := (Γ' Λ (Sp Ω)).map_injective (by rw [ha, Functor.map_zero])
  rw [this, Functor.map_zero, ofD₀_zero']
theorem pt_surj {F G : Sh Λ (Sp Ω)} (T : EtaleHypercohomology ((singleTerm₂ Λ _).obj G) 0 →ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ _).obj F) 0) :
    ∃ ψ : DerivedArrowOver (𝟙 (Sp Ω)) 0 ((singleTerm₂ Λ _).obj F) ((singleTerm₂ Λ _).obj G), ∀ x, ψ.comp x (𝟙 _) 0 = T x := by
  let T' := (h0Equiv F).toLinearMap ∘ₗ T ∘ₗ (h0Equiv G).symm.toLinearMap
  obtain ⟨a, ha⟩ := (Γ' Λ (Sp Ω)).map_surjective (ModuleCat.ofHom T')
  refine ⟨DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map a), fun x => (h0Equiv F).injective ?_⟩
  rw [← DerivedArrowOver.act_id_map _ _ (by omega), h0Equiv_map, ha]
  change (h0Equiv F) (T ((h0Equiv G).symm ((h0Equiv G) x))) = _
  rw [LinearEquiv.symm_apply_apply]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Ω : Type} [Field Ω] [IsSepClosed Ω]
theorem top_split {L : D Λ (Sp Ω)} (n : ℤ) [L.IsGE n] [L.IsLE n] {ι : Type} [Fintype ι] (b : ι → EtaleHypercohomology L n) (s : Λ)
    (gen : ∀ x : EtaleHypercohomology L n, s • x ∈ Submodule.span Λ (Set.range b))
    (ind : ∀ r : ι → Λ, ∑ j, r j • b j = 0 → ∀ j, s * r j = 0) :
    ∃ h : ι → DerivedArrowOver (𝟙 (Sp Ω)) (-n) (done Λ _) L, ∑ j, (b j).comp (h j) (𝟙 _) 0 = (s * s) • DerivedArrowOver.id L := by
  obtain ⟨lam, hlam⟩ := mod_split b s gen ind
  obtain ⟨F, α, hα⟩ := exists_single_isCartesianOfDegree L n
  have hαp : α.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hα
  let A := α.lcomp (g := 𝟙 _) 0 n (done Λ _) (𝟙 _) (by simp) (by omega)
  have hA : Function.Bijective A := hαp 0 n (by omega) (done Λ _)
  have hc : ∀ j, ∃ c : EtaleHypercohomology ((singleTerm₂ Λ _).obj F) 0, α.comp c (𝟙 _) n = b j := fun j => hA.2 (b j)
  choose c hc using hc
  have hr : ∀ j, ∃ ψ : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ _) ((singleTerm₂ Λ _).obj F),
      ∀ x, ψ.comp x (𝟙 _) 0 = lam j (A x) • DerivedArrowOver.id (done Λ _) := fun j =>
    pt_surj (F := one Λ _) (G := F) ((LinearMap.toSpanSingleton Λ _ (DerivedArrowOver.id (done Λ _))) ∘ₗ (lam j) ∘ₗ A)
  choose ψ hψ using hr
  have hh : ∀ j, ∃ h : DerivedArrowOver (𝟙 (Sp Ω)) (-n) (done Λ _) L, h.comp α (𝟙 _) 0 = ψ j := fun j =>
    (hα.bij (𝟙 _) (𝟙 _) (by simp) (-n) 0 (by omega) (done Λ _)).2 (ψ j)
  choose h hh using hh
  have key : ∑ j, (c j).comp (ψ j) (𝟙 _) 0 = (s * s) • DerivedArrowOver.id ((singleTerm₂ Λ _).obj F) := by
    rw [← sub_eq_zero]
    apply pt_inj
    intro x
    rw [DerivedArrowOver.sub_comp', DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp, DerivedArrowOver.sum_comp', sub_eq_zero]
    have e2 : ∀ j, ((c j).comp (ψ j) (𝟙 _) 0).comp x (𝟙 _) 0 = lam j (A x) • c j := by
      intro j
      rw [DerivedArrowOver.assoc1 (a := 0) (b := 0) (c := 0) _ _ _ (by omega) (by omega) (by omega), hψ j,
        DerivedArrowOver.comp_smul, DerivedArrowOver.comp_id]
    rw [Finset.sum_congr rfl (fun j _ => e2 j)]
    apply hA.1
    rw [map_sum, map_smul]
    simp only [map_smul]
    rw [← hlam (A x)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hc j]
    rfl
  refine ⟨h, ?_⟩
  apply (hα.bij (𝟙 _) (𝟙 _) (by simp) 0 n (by omega) L).1
  simp only
  have e1 : ∀ j, ((b j).comp (h j) (𝟙 _) 0).comp α (𝟙 _) n = α.comp ((c j).comp (ψ j) (𝟙 _) 0) (𝟙 _) n := by
    intro j
    rw [DerivedArrowOver.assoc1 (a := 0) (b := 0) (c := n) (b j) (h j) α (by omega) (by omega) (by omega), hh j, ← hc j,
      DerivedArrowOver.assoc1 (a := n) (b := 0) (c := n) α (c j) (ψ j) (by omega) (by omega) (by omega)]
  calc (∑ j, (b j).comp (h j) (𝟙 _) 0).comp α (𝟙 _) n
      = ∑ j, ((b j).comp (h j) (𝟙 _) 0).comp α (𝟙 _) n :=
        DerivedArrowOver.sum_comp' _ _ _ _ _
    _ = ∑ j, α.comp ((c j).comp (ψ j) (𝟙 _) 0) (𝟙 _) n := Finset.sum_congr rfl (fun j _ => e1 j)
    _ = α.comp (∑ j, (c j).comp (ψ j) (𝟙 _) 0) (𝟙 _) n :=
        (DerivedArrowOver.comp_sum' _ _ _ _ _).symm
    _ = α.comp ((s * s) • DerivedArrowOver.id _) (𝟙 _) n := by rw [key]
    _ = ((s * s) • DerivedArrowOver.id L).comp α (𝟙 _) n := by rw [DerivedArrowOver.comp_smul, DerivedArrowOver.smul_comp, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
end EtaleCohomologyTheory
end
end
