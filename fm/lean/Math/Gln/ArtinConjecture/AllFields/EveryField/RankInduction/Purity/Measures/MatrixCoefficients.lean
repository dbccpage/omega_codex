import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.LetterModulesDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteRankMaps
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.AdicMatrixCoefficients
open CategoryTheory HomologicalComplex
open ArtinAllFields.OperatorCalculus (RankAt tens)
variable {A B k L V : Type} [CommRing A] [CommRing B] [Field k] [AddCommGroup V] {Y : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ}

def IsForm (Y : ArtinAllFields.OperatorCalculus.Cx A) (j : ℤ) (Φ : (Y.X j ⟶ Y.X j) → V) : Prop := (∀ i a, Φ (a ≫ Y.d i j) = 0) ∧ ∀ i b, Φ (Y.d j i ≫ b) = 0

theorem form_vec {Y : ArtinAllFields.OperatorCalculus.Cx k} (x : Y.homology j) (l : Y.homology j →ₗ[k] k) : ∃ Φ : _ →ₗ[k] k, IsForm Y j Φ ∧ ∀ T : Y ⟶ Y, Φ (T.f j) = l ((homologyMap T j).hom x) := by
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (Y.homologyπ j)).1 inferInstance x
  obtain ⟨r, e⟩ : ∃ r, Y.iCycles j ≫ r = 𝟙 _ := let ⟨r, e⟩ := (Y.iCycles j).hom.exists_leftInverse_of_injective (ModuleCat.ker_eq_bot_of_mono _)
    ⟨ModuleCat.ofHom r, ModuleCat.hom_ext e⟩
  obtain ⟨Φ, h⟩ : ∃ Φ : (Y.X j ⟶ Y.X j) →ₗ[k] k, ∀ E, Φ E = l ((Y.iCycles j ≫ E ≫ r ≫ Y.homologyπ j).hom x) :=
    ⟨⟨⟨fun E => l ((Y.iCycles j ≫ E ≫ r ≫ Y.homologyπ j).hom x), by simp⟩, by simp⟩, fun _ => rfl⟩
  refine ⟨Φ, ⟨fun i a => ?_, fun i b => ?_⟩, fun T => ?_⟩
  · rw [h, Category.assoc, ← Y.toCycles_i_assoc, reassoc_of% e, toCycles_comp_homologyπ]; simp
  · rw [h, Category.assoc, iCycles_d_assoc]; simp
  · rw [h, ← cyclesMap_i_assoc, reassoc_of% e, ← homologyπ_naturality]; rfl

theorem form_sub [Module k V] [Module.Finite k V] {Y : ArtinAllFields.OperatorCalculus.Cx k} {op : L → (Y ⟶ Y)} {ρ : L → Module.End k V} (h : Sub Y op ρ) (f : Module.End k V →ₗ[k] k) :
    ∃ j, ∃ Φ : _ →ₗ[k] k, IsForm Y j Φ ∧ ∀ l, Φ ((op l).f j) = f (ρ l) := by
  obtain ⟨j, N, π, top, h⟩ := h
  have b := Module.finBasis k V
  choose x mx ex using fun i => Submodule.mem_map.1 (top.ge (Submodule.mem_top (x := b i)))
  choose Φ hΦ e using fun i => form_vec (x i) (f ∘ₗ LinearMap.smulRightₗ (b.coord i) ∘ₗ π)
  refine ⟨j, ∑ i, Φ i, ⟨by simp [(hΦ _).1], by simp [(hΦ _).2]⟩, fun l => ?_⟩
  simp only [LinearMap.sum_apply, e, LinearMap.comp_apply, (h l _ (mx _)).2, ex, ← map_sum]
  exact congrArg f (b.ext fun i => by simp [Finsupp.single_apply])

theorem IsForm.tens {k : Type} [CommRing k] (g : A →+* k) {Y' : ArtinAllFields.OperatorCalculus.Cx k} (e : (tens g).cx.obj Y ≅ Y') {Φ : _ →ₗ[k] k} (h : IsForm Y' j Φ) :
    ∃ Ψ : _ →ₛₗ[g] k, IsForm Y j Ψ ∧ ∀ (T : Y ⟶ Y) (T' : Y' ⟶ Y'), (tens g).cx.map T ≫ e.hom = e.hom ≫ T' → Ψ (T.f j) = Φ (T'.f j) := by
  obtain ⟨F, comp, hd, hf⟩ : ∃ F : ∀ i j, (Y.X i ⟶ Y.X j) →ₛₗ[g] (((ArtinAllFields.OperatorCalculus.tens g).cx.obj Y).X i ⟶ ((ArtinAllFields.OperatorCalculus.tens g).cx.obj Y).X j), (∀ i j l a b, F i l (a ≫ b) = F i j a ≫ F j l b) ∧
      (∀ i j, F i j (Y.d i j) = HomologicalComplex.d _ i j) ∧ ∀ T : Y ⟶ Y, F j j (T.f j) = ((ArtinAllFields.OperatorCalculus.tens g).cx.map T).f j :=
    let := g.toAlgebra
    ⟨fun i j => ⟨⟨fun a => ModuleCat.ofHom (a.hom.baseChange k), fun a b => ModuleCat.hom_ext (LinearMap.baseChange_add a.hom b.hom)⟩,
      fun r a => ModuleCat.hom_ext ((LinearMap.baseChange_smul r a.hom).trans (algebraMap_smul k r _).symm)⟩,
      fun _ _ _ a b => ModuleCat.hom_ext (LinearMap.baseChange_comp a.hom b.hom), fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨Ψ, eq⟩ : ∃ Ψ : _ →ₛₗ[g] k, ∀ E, Ψ E = Φ (e.inv.f j ≫ F j j E ≫ e.hom.f j) :=
    ⟨(Φ ∘ₗ Linear.leftComp k _ (e.inv.f j) ∘ₗ Linear.rightComp k _ (e.hom.f j)).comp (F j j), fun _ => rfl⟩
  refine ⟨Ψ, ⟨fun i a => ?_, fun i b => ?_⟩, fun T T' c => ?_⟩
  · rw [eq, comp, hd, Category.assoc, ← e.hom.comm]; simp only [← Category.assoc]; exact h.1 ..
  · rw [eq, comp, hd, Category.assoc, e.inv.comm_assoc]; exact h.2 ..
  · rw [eq, hf, ← comp_f, ← comp_f, c, e.inv_hom_id_assoc]

theorem IsForm.finite {k : Type} [CommRing k] {g : A →+* k} {Φ : _ →ₛₗ[g] k} (h : IsForm Y j Φ) {u : A} {r} (rk : RankAt (.id A) (u • 𝟙 Y) j r) (ne : IsUnit (g u)) :
    ∃ Ψ : _ →ₛₗ[g] k, IsForm Y j Ψ ∧ (∀ T : Y ⟶ Y, Ψ (T.f j) = Φ (T.f j)) ∧ ∃ x : Fin r × Fin r → k, ∀ E, ∃ c : _ → A, Ψ E = ∑ i, g (c i) * x i := by
  obtain ⟨a, b, s, t, fac⟩ := Sh.Kunneth₂.rankAt_id_iff_exists_fac.1 rk
  generalize eG : _ - Y.d j (j + 1) ≫ b = G at fac
  change u • 𝟙 _ - _ - _ = G at eG
  have dG (i) : ∃ a', Y.d i j ≫ G = u • Y.d i j - a' ≫ Y.d (j - 1) j := ⟨Y.d i j ≫ a, by simp [← eG]⟩
  have Gd (i) : ∃ b', G ≫ Y.d j i = u • Y.d j i - Y.d j (j + 1) ≫ b' := ⟨b ≫ Y.d j i, by simp [← eG]⟩
  obtain ⟨Ψ, eq⟩ : ∃ Ψ : _ →ₛₗ[g] k, ∀ E, Ψ E = Ring.inverse (g u * g u) * Φ (G ≫ E ≫ G) :=
    ⟨Ring.inverse (g u * g u) • Φ.comp (Linear.leftComp A _ G ∘ₗ Linear.rightComp A _ G), fun _ => rfl⟩
  have r1 (i a) : Φ (a ≫ Y.d i j ≫ G) = 0 := by
    obtain ⟨_, e⟩ := dG i; rw [e, Preadditive.comp_sub, Linear.comp_smul, ← Category.assoc, map_sub, Φ.map_smulₛₗ, h.1, h.1]; simp
  refine ⟨Ψ, ⟨fun i a => by rw [eq, Category.assoc, ← Category.assoc, r1, mul_zero], fun i b => ?_⟩, fun T => ?_,
    fun i => Ring.inverse (g u * g u) * Φ (ModuleCat.ofHom ((s i.1).smulRight (t i.2))), fun E => ⟨fun i => s i.2 (E.hom (t i.1)), ?_⟩⟩
  · obtain ⟨_, e⟩ := Gd i; rw [eq, Category.assoc, reassoc_of% e]; simp [h.2]
  · rw [eq, Ring.inverse_mul_eq_iff_eq_mul _ _ _ (ne.mul ne)]
    nth_rw 1 [← eG]
    simp only [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, Category.assoc, map_sub, Φ.map_smulₛₗ, h.2]
    rw [← T.comm_assoc, ← Category.assoc a, r1, ← eG]
    simp only [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, T.comm_assoc, map_sub, Φ.map_smulₛₗ, h.2]
    rw [← Category.assoc, h.1]; simp [mul_assoc]
  · have : G ≫ E ≫ G = ∑ i : Fin r × Fin r, s i.2 (E.hom (t i.1)) • ModuleCat.ofHom ((s i.1).smulRight (t i.2)) := by
      ext v
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, fac v, map_sum, map_smul]
      simp [fac, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_comm]
    rw [eq, this, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Φ.map_smulₛₗ]; exact mul_left_comm ..

theorem exists_coords [Algebra B k] (inj : Function.Injective (algebraMap B k)) {N : Submodule B k} (fg : N.FG) :
    ∃ (m : ℕ) (x : Fin m → k) (c : Fin m → N →ₗ[B] B), ∀ z : N, z.1 = ∑ i, x i * algebraMap B k (c i z) := by
  have := inj.isDomain
  obtain ⟨n, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  obtain ⟨I, ind, mx⟩ := exists_maximal_linearIndepOn B v
  have all (i) : ∃ a : B, a ≠ 0 ∧ a • v i ∈ Submodule.span B (v '' I) := (em (i ∈ I)).elim (fun m => ⟨1, one_ne_zero, Submodule.subset_span ⟨i, m, by simp⟩⟩) (mx i)
  choose a ne mem using all
  have le : Submodule.span B (.range v) ≤ (Submodule.span B (.range fun i : I => v i)).comap (.lsmul B k (∏ i, a i)) := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply, e, mul_comm, mul_smul, ← Set.image_eq_range]; exact Submodule.smul_mem _ _ (mem i))
  have b := (Module.Basis.span ind).reindex (Finite.equivFin I)
  refine ⟨_, fun i => (algebraMap B k (∏ i, a i))⁻¹ * b i, fun i => b.coord i ∘ₗ LinearMap.restrict _ le, fun z => ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [eq_inv_mul_iff_mul_eq₀ ((map_ne_zero_iff _ inj).2 (Finset.prod_ne_zero_iff.2 fun i _ => ne i)), ← Algebra.smul_def]
  refine (congrArg Subtype.val (b.sum_repr (LinearMap.restrict _ le z))).symm.trans ((Submodule.coe_sum ..).trans (Finset.sum_congr rfl fun i _ => ?_))
  exact (Algebra.smul_def (A := k) ..).trans (mul_comm ..)

theorem IsForm.coords {g : A →+* B} {φ : B →+* k} {g'} (eg : φ.comp g = g') (inj : Function.Injective φ) {Φ : _ →ₛₗ[g'] k} (h : IsForm Y j Φ) {u v : A} {r}
    (rk : RankAt (.id A) (u • 𝟙 Y) j r) (nu : g' u ≠ 0) (nv : g' v ≠ 0) : ∃ (m : ℕ) (x : Fin m → k) (c : Fin m → (Y ⟶ Y) →+ B), ∀ T : Y ⟶ Y,
      Φ (T.f j) = ∑ i, x i * φ (c i T) ∧ ∀ J : Ideal A, RankAt (Ideal.Quotient.mk J) (v • T) j 0 → ∀ i, c i T ∈ J.map g := by
  obtain ⟨Ψ, h, eq, y, fin⟩ := h.finite rk nu.isUnit
  obtain ⟨m, x, c, sum, z⟩ : ∃ (m : ℕ) (x : Fin m → k) (c : Fin m → (Y.X j ⟶ Y.X j) →ₛₗ[g] B), (∀ E, Ψ E = ∑ i, x i * φ (c i E)) ∧ ∀ E i, Ψ E = 0 → c i E = 0 := by
    subst eg
    let := φ.toAlgebra
    obtain ⟨m, x, c, sum⟩ := exists_coords (B := B) inj (Submodule.fg_span (Set.finite_range y))
    let F : (Y.X j ⟶ Y.X j) →ₛₗ[g] Submodule.span B (.range y) := .codRestrict _ ⟨Ψ.1, Ψ.2⟩ fun E => (Submodule.mem_span_range_iff_exists_fun B).2 ⟨_, (fin E).choose_spec.symm⟩
    exact ⟨m, x, fun i => (c i).comp F, fun E => sum (F E), fun E i z => (congrArg (c i) (Subtype.ext z : F E = 0)).trans (map_zero _)⟩
  refine ⟨m, fun i => (g' v)⁻¹ * x i, fun i => .mk' (fun T => c i (v • T.f j)) (by simp), fun T => ⟨?_, fun J ⟨w, un, a, b, s, t, mem⟩ i => ?_⟩⟩
  · simp only [AddMonoidHom.mk'_apply, mul_assoc, ← Finset.mul_sum, ← sum]; simp [eq, nv]
  · have : c i _ ∈ J.map g := Submodule.smul_induction_on (p := (c i · ∈ J.map g)) mem
      (fun r m E _ => by rw [LinearMap.map_smulₛₗ]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mk_ker (I := J) ▸ m))) fun _ _ a b => by rw [map_add]; exact add_mem a b
    rw [show s = 0 by ext _ i; exact i.elim0, Limits.zero_comp, sub_zero, map_sub, map_sub, z _ i (h.1 ..), z _ i (h.2 ..), sub_zero, sub_zero, LinearMap.map_smulₛₗ,
      ← Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul, map_mul] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((un.map (Ideal.quotientMap (J.map g) g Ideal.le_comap_map)).mul_right_eq_zero.1 this)

end ArtinAllFields.EF.RankInduction₂.Purity₃.AdicMatrixCoefficients
