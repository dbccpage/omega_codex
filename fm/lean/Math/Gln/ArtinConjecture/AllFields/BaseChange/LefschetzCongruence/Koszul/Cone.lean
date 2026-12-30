import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.MooreSpace
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.SimplicialTensor
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
noncomputable section
namespace ArtinAllFields.Tr.SimplicialKoszul
open CategoryTheory Limits Opposite Simplicial AlgebraicTopology
open SimplexCategory (mkOfSucc)
set_option backward.isDefEq.respectTransparency false

variable {S M : Type} [CommRing S] [CommGroup M] {r : ℕ} (m : Fin (r + 2) → M) (θ : M →* S) (V : SimplicialModule S)

theorem isCone_of_shortExact {C : ShortComplex (ChainComplex (ModuleCat.{0} S) ℕ)} (hC : C.ShortExact) {E : ℕ → ModuleCat.{0} S} {f : S}
    (z₁ : IsZero (C.X₁.homology 0)) (z₂ : IsZero (C.X₂.homology 0)) (e₁ : ∀ i, C.X₁.homology (i + 1) ≃ₗ[S] E i)
    (e₂ : ∀ i, C.X₂.homology (i + 1) ≃ₗ[S] E i) (h : ∀ i x, e₂ i (HomologicalComplex.homologyMap C.f _ x) = f • e₁ i x) :
    IsCone f E fun i => C.X₃.homology i := by
  have x₁ i := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hC.homology_exact₁ (i + 1) i rfl)
  have x₂ i := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hC.homology_exact₂ i)
  have x₃ i := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hC.homology_exact₃ (i + 1) i rfl)
  have := hC.epi_g
  have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel C.g 0 (by simp)
  refine ⟨ModuleCat.subsingleton_of_isZero (z₂.of_epi (HomologicalComplex.homologyMap C.g 0)),
    fun i => (HomologicalComplex.homologyMap C.g _).hom ∘ₗ (e₂ i).symm.toLinearMap, fun i => (e₁ i).toLinearMap ∘ₗ (hC.δ (i + 2) (i + 1) rfl).hom,
    Function.Surjective.comp (g := (HomologicalComplex.homologyMap C.g 1).hom)
      (fun y => (x₃ 0 y).1 ((ModuleCat.subsingleton_of_isZero z₁).elim _ _)) (e₂ 0).symm.surjective, fun i => ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩⟩
  · rw [Set.mem_range, (e₂ _).surjective.exists]; simpa using! x₃ (i + 1) y
  · obtain ⟨y, rfl⟩ := (e₁ i).surjective y
    simpa [← h] using! x₁ (i + 1) y
  · obtain ⟨y, rfl⟩ := (e₂ i).surjective y
    rw [Set.mem_range, (e₁ _).surjective.exists]; simpa [← h] using x₂ (i + 1) y

def circle (S : Type) : StandardSimplexRelations S 1 where
  Z a := Cst a
  R _ _ _ := False
  Z_face _ _ h := h.face _
  R_face _ _ _ _ h := h

theorem circle_homology : IsZero ((Hh 0).obj ((circle S).simplicialTensor V)) ∧ Nonempty (∀ i, (Hh (i + 1)).obj ((circle S).simplicialTensor V) ≅ (Hh i).obj V) := by
  let f : V ⟶ (based S 1).simplicialTensor V := ⟨fun n => (based S 1).ι V n (SimplexCategory.const _ _ 1), fun m n φ => by rw [Pres.ι_map]; rfl⟩
  obtain ⟨g, hg⟩ := (based S 1).desc V _ ((circle S).ι V) (fun n a h => Pres.ι_zero _ _ ⟨_, h⟩) (fun _ _ _ _ h => h.elim) (by simp)
  have H := Pres.shortExact (f := f) (NatTrans.ext (funext fun n => (hg _ _).trans (Pres.ι_zero _ _ ⟨_, rfl⟩))) hg (fun n => by
    classical
    obtain ⟨l, hl⟩ := (based S 1).obj_desc V (n := n) (fun a => if (based S 1).Z a then 0 else 𝟙 _) (fun a h => if_pos h) fun _ _ _ h => h.elim
    refine ⟨l, (hl (SimplexCategory.const _ _ 1)).trans (if_neg fun h => ?_)⟩
    exact Nat.one_ne_zero (congrArg (fun a : n.unop ⟶ ⦋1⦌ => (a.toOrderHom 0).1) h))
    fun n N k hk => ⟨by
      rintro _ ⟨x : Fin 2, rfl⟩
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · rw [Pres.ι_zero, zero_comp]; exact rfl
      · exact hk, fun _ _ _ h => h.elim⟩
  have : Epi ((alternatingFaceMapComplex _).map g) := H.epi_g
  have : Epi ((Hh 0).map g) := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel ((alternatingFaceMapComplex _).map g) 0 (by simp)
  exact ⟨(isZero_based V 1 0).of_epi ((Hh 0).map g), ⟨fun i => H.δIso (i + 1) i rfl (isZero_based V 1 _) (isZero_based V 1 _)⟩⟩

def disc : StandardSimplexRelations S (r + 2) where
  Z a := Cst a
  R a s b := ∃ t i j, a = t ≫ mkOfSucc i ∧ b = t ≫ mkOfSucc j ∧ s = θ (m i / m j)
  Z_face _ _ h := h.face _
  R_face φ := by rintro _ _ _ ⟨t, i, j, rfl, rfl, rfl⟩; exact ⟨φ.unop ≫ t, i, j, rfl, rfl, rfl⟩

theorem disc_retract : ∃ s : (disc m θ).simplicialTensor V ⟶ (circle S).simplicialTensor V, (∀ i, IsIso ((Hh i).map s)) ∧
    ∀ n a, (disc m θ).ι V n a ≫ s.app n = ∑ j, θ (m j) • (circle S).ι V n (a ≫ proj j) := by
  have E (n t i) : ∑ j, θ (m j) • (circle S).ι V n ((t ≫ mkOfSucc i) ≫ proj j) = θ (m i) • (circle S).ι V n t := by
    rw [Fintype.sum_eq_single i, Category.assoc, edge_proj, Category.comp_id]
    intro j h
    rw [Pres.ι_zero, smul_zero]; exact edge_proj_ne h t
  obtain ⟨s, hs⟩ := (disc m θ).desc V ((circle S).simplicialTensor V) (fun n a => ∑ j, θ (m j) • (circle S).ι V n (a ≫ proj j))
    (fun n a h => Finset.sum_eq_zero fun j _ => by rw [Pres.ι_zero, smul_zero]; exact Cst.comp h _)
    (by rintro n _ _ _ ⟨t, i, j, rfl, rfl, rfl⟩; simp only [E, smul_smul, ← map_mul, div_mul_cancel])
    (by simp [Preadditive.sum_comp, Preadditive.comp_sum])
  obtain ⟨u, hu⟩ := (circle S).desc V ((disc m θ).simplicialTensor V) (fun n t => θ (m 0)⁻¹ • (disc m θ).ι V n (t ≫ mkOfSucc 0))
    (fun n a h => by rw [Pres.ι_zero, smul_zero]; exact Cst.comp h _) (fun _ _ _ _ h => h.elim) (by simp)
  have T n := telescope ((based S (r + 2)).ι V n) (Pres.ι_zero _ _ rfl)
  obtain ⟨A, hA⟩ := (disc m θ).desc V ((based S (r + 2)).simplicialTensor V) (fun n a => (based S _).ι V n a -
      ∑ j, ((based S _).ι V n (a ≫ proj j ≫ mkOfSucc j) - (based S (r + 2)).ι V n (SimplexCategory.const _ _ j.castSucc)))
    (fun n a h => by obtain ⟨t, i, rfl⟩ := Cst.exists_edge h; rw [T, sub_self])
    (by rintro n _ _ _ ⟨t, i, j, rfl, rfl, rfl⟩; rw [T, T, sub_self, sub_self, smul_zero])
    (by intros; simp only [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.sub_comp, Preadditive.comp_sub, Pres.ι_map]; rfl)
  obtain ⟨B, hB⟩ := (based S _).desc V _ ((disc m θ).ι V) (fun n a h => Pres.ι_zero _ _ ⟨_, h⟩) (fun _ _ _ _ h => h.elim) (by simp)
  have h₁ : u ≫ s = 𝟙 _ := Pres.hom_ext fun n t => by
    rw [NatTrans.comp_app, reassoc_of% hu, Linear.smul_comp, hs, E, smul_smul, ← map_mul]; simp
  have h₂ : s ≫ u = 𝟙 _ - A ≫ B := Pres.hom_ext fun n a => by
    simp only [NatTrans.comp_app, NatTrans.app_sub, NatTrans.id_app, Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.sum_comp,
      reassoc_of% hs, reassoc_of% hA, hB, Linear.smul_comp, hu, Category.comp_id, sub_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(disc m θ).ι_zero V (n := n) (cst_const _), sub_zero, smul_smul, ← map_mul, ← div_eq_mul_inv]
    exact ((disc m θ).ι_rel V (n := n) ⟨a ≫ proj j, j, 0, rfl, rfl, rfl⟩).symm
  refine ⟨s, fun i => ⟨(Hh i).map u, ?_, by rw [← Functor.map_comp, h₁, (Hh i).map_id]⟩, hs⟩
  rw [← Functor.map_comp, h₂, Functor.map_sub, (Hh i).map_id, Functor.map_comp, (isZero_based V _ i).eq_zero_of_src ((Hh i).map B),
    comp_zero, sub_zero]

def moore : StandardSimplexRelations S (r + 2) where
  Z a := Null a
  R a s b := ∃ μ, Glue m a μ b ∧ s = θ μ
  Z_face _ _ h := h.face _
  R_face _ _ _ _ := fun ⟨μ, h, e⟩ => ⟨μ, h.face _, e⟩

theorem isCone_moore : IsCone (∑ j, θ (m j)) (fun i => (Hh i).obj V) fun i => (Hh i).obj ((moore m θ).simplicialTensor V) := by
  obtain ⟨f, hf⟩ := (circle S).desc V ((disc m θ).simplicialTensor V) (fun n t => (disc m θ).ι V n (t ≫ SimplexCategory.diag _))
    (fun n a h => Pres.ι_zero _ _ (Cst.comp h _)) (fun _ _ _ _ h => h.elim) (by simp)
  obtain ⟨g, hg⟩ := (disc m θ).desc V _ ((moore m θ).ι V) (fun n a h => Pres.ι_zero _ _ (Or.inl h))
    (fun _ _ _ _ ⟨t, i, j, h, h', e⟩ => Pres.ι_rel _ _ ⟨_, .edge t i j h h', e⟩) (by simp)
  have h₀ : f ≫ g = 0 := Pres.hom_ext fun n t => by
    rw [NatTrans.comp_app, reassoc_of% hf, hg]
    exact (Pres.ι_zero _ _ (Or.inr ⟨t, rfl⟩)).trans comp_zero.symm
  have H := Pres.shortExact h₀ hg (fun n => by
    classical
    let w (a : n.unop ⟶ ⦋r + 2⦌) := if Null a then (circle S).ι V n (a ≫ proj 0) else 0
    have hw (t i) : w (t ≫ mkOfSucc i) = 0 := ite_eq_right_iff.2 fun h => Pres.ι_zero _ _ (((null_edge.1 h).comp _).comp _)
    obtain ⟨l, hl⟩ := (disc m θ).obj_desc V w (fun a h => by obtain ⟨t, i, rfl⟩ := Cst.exists_edge h; exact hw t i)
      (by rintro _ _ _ ⟨t, i, j, rfl, rfl, rfl⟩; rw [hw, hw, smul_zero])
    refine ⟨l, Pres.obj_ext fun t => ?_⟩
    rw [reassoc_of% hf, hl]
    exact (if_pos (Or.inr ⟨t, rfl⟩)).trans (by simp [diag_proj])) fun n N k hk => by
      have Z a (h : Null a) : (disc m θ).ι V n a ≫ k = 0 := by
        obtain h | ⟨t, rfl⟩ := h
        · rw [Pres.ι_zero, zero_comp]; exact h
        · rw [← hf, Category.assoc, hk, comp_zero]
      refine ⟨Z, ?_⟩
      rintro a _ b ⟨μ, _ | ⟨_, h, h'⟩ | ⟨t, i, j, h, h'⟩, rfl⟩
      · rw [map_one, one_smul]
      · rw [Z a h, Z b h', smul_zero]
      · rw [(disc m θ).ι_rel V ⟨t, i, j, h, h', rfl⟩, Linear.smul_comp]
  obtain ⟨z, ⟨e⟩⟩ := circle_homology V
  obtain ⟨s, _, hs⟩ := disc_retract m θ V
  have h : f ≫ s = (∑ j, θ (m j)) • 𝟙 _ := Pres.hom_ext fun n t => by
    rw [NatTrans.comp_app, reassoc_of% hf, hs]; simp [diag_proj, ← Finset.sum_smul]
  refine isCone_of_shortExact H z (z.of_iso (asIso ((Hh 0).map s))) (fun i => (e i).toLinearEquiv)
    (fun i => (asIso ((Hh _).map s) ≪≫ e i).toLinearEquiv) fun i x => ?_
  have : (Hh _).map f ≫ (Hh _).map s ≫ (e i).hom = (∑ j, θ (m j)) • (e i).hom := by
    rw [← Functor.map_comp_assoc, h, Hh_map_smul, (Hh _).map_id, Linear.smul_comp, Category.id_comp]
  exact ConcreteCategory.congr_hom this x

def multi {K : ℕ} (θ : Fin K → M →* S) : Pres S (fun n => Fin K → (n.unop ⟶ ⦋r + 2⦌)) fun _ _ φ a j => φ.unop ≫ a j where
  Z a := ∃ j, Null (a j)
  R a s b := ∃ μ : Fin K → M, (∀ j, Glue m (a j) (μ j) (b j)) ∧ s = ∏ j, θ j (μ j)
  Z_face _ _ := fun ⟨j, h⟩ => ⟨j, h.face _⟩
  R_face _ _ _ _ := fun ⟨μ, h, e⟩ => ⟨μ, fun j => (h j).face _, e⟩

theorem multi_zero (θ : Fin 0 → M →* S) : Nonempty (V ≅ (multi m θ).simplicialTensor V) := by
  obtain ⟨g, hg⟩ := (multi m θ).desc V V (fun _ _ => 𝟙 _) (fun _ _ h => h.choose.elim0) (by rintro n a _ b ⟨μ, -, rfl⟩; simp) (by simp)
  refine ⟨⟨fun n => (multi m θ).ι V n Fin.elim0, fun _ _ φ => ?_⟩, g, NatTrans.ext (funext fun n => hg _ _), Pres.hom_ext fun n a => ?_⟩
  · rw [Pres.ι_map]; exact _ ≫= congrArg _ (Subsingleton.elim _ _)
  · simp [reassoc_of% hg, Subsingleton.elim a Fin.elim0]

theorem multi_succ {K : ℕ} (θ : Fin (K + 1) → M →* S) :
    Nonempty ((multi m fun j : Fin K => θ j.succ).simplicialTensor ((moore m (θ 0)).simplicialTensor V) ≅ (multi m θ).simplicialTensor V) := by
  choose w hw using fun (n) (a : Fin K → _) => (moore m (θ 0)).obj_desc V (fun b => (multi m θ).ι V n (Fin.cons b a))
    (fun b h => Pres.ι_zero _ _ ⟨0, h⟩)
    fun b s c ⟨μ, h, e⟩ => Pres.ι_rel _ _ ⟨Fin.cons μ 1, Fin.cases h fun j => .refl _, by simp [Fin.prod_univ_succ, e]⟩
  obtain ⟨f, hf⟩ := (multi m fun j : Fin K => θ j.succ).desc _ ((multi m θ).simplicialTensor V) w
    (fun n a ⟨j, h⟩ => Pres.obj_ext fun b => by rw [hw, comp_zero]; exact Pres.ι_zero _ _ ⟨j.succ, h⟩)
    (fun n a s a' ⟨μ, h, e⟩ => Pres.obj_ext fun b => by
      rw [Linear.comp_smul, hw, hw]
      exact Pres.ι_rel _ _ ⟨Fin.cons 1 μ, Fin.cases (.refl _) h, by simp [Fin.prod_univ_succ, e]⟩)
    fun _ _ φ a => Pres.obj_ext fun b => by
      rw [reassoc_of% hw, Pres.ι_map_assoc, hw, Pres.ι_map]
      exact _ ≫= congrArg _ (funext (Fin.cases rfl fun _ => rfl))
  obtain ⟨g, hg⟩ := (multi m θ).desc V ((multi m fun j : Fin K => θ j.succ).simplicialTensor ((moore m (θ 0)).simplicialTensor V))
    (fun n a => (moore m (θ 0)).ι V n (a 0) ≫ Pres.ι _ _ n (Fin.tail a))
    (fun n a h => by
      obtain h | h := Fin.exists_fin_succ.1 h
      · rw [(moore m (θ 0)).ι_zero V h, zero_comp]
      · rw [(multi m _).ι_zero _ (a := Fin.tail a) h, comp_zero])
    (fun n a s b ⟨μ, h, e⟩ => by
      rw [(moore m (θ 0)).ι_rel V ⟨_, h 0, rfl⟩, (multi m _).ι_rel _ (a := Fin.tail a) (b := Fin.tail b) ⟨_, fun j => h j.succ, rfl⟩,
        Linear.smul_comp, Linear.comp_smul, smul_smul, e, Fin.prod_univ_succ])
    fun _ _ φ a => by rw [Category.assoc, Pres.ι_map, Pres.ι_map_assoc]; rfl
  exact ⟨f, g, Pres.hom_ext fun n a => Pres.obj_ext fun b => by simp [reassoc_of% hf, reassoc_of% hw, hg],
    Pres.hom_ext fun n a => by simp [reassoc_of% hg, hf, hw]⟩

theorem isKoszul_multi {K : ℕ} (θ : Fin K → M →* S) {U : SimplicialModule S} (e : (multi m θ).simplicialTensor V ≅ U) :
    IsKoszul (List.ofFn fun k => ∑ j, θ k (m j)) (fun i => (Hh i).obj V) fun i => (Hh i).obj U := by
  induction K generalizing V
  case zero => exact fun i => ⟨(Hh i).mapIso ((multi_zero m V θ).some ≪≫ e)⟩
  case succ K ih => rw [List.ofFn_succ]; exact ⟨_, isCone_moore m (θ 0) V, ih _ _ ((multi_succ m V θ).some ≪≫ e)⟩

theorem isKoszul_congr {l : List S} {E E' F F' : ℕ → ModuleCat.{0} S} (h : IsKoszul l E E') (e : ∀ i, E i ≃ₗ[S] F i)
    (e' : ∀ i, E' i ≃ₗ[S] F' i) : IsKoszul l F F' := by
  induction l generalizing E F
  case nil => exact fun i => ⟨(e i).symm.toModuleIso ≪≫ (h i).some ≪≫ (e' i).toModuleIso⟩
  case cons f l ih =>
    obtain ⟨E₁, ⟨z, α, β, s, x⟩, h⟩ := h
    refine ⟨E₁, ⟨z, fun i => α i ∘ₗ (e i).symm.toLinearMap, fun i => (e i).toLinearMap ∘ₗ β i, s.comp (e 0).symm.surjective,
      fun i => ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩⟩, ih h fun _ => .refl _ _⟩
    · rw [Set.mem_range, (e _).surjective.exists]; simpa using (x i).1 y
    · obtain ⟨y, rfl⟩ := (e i).surjective y
      simpa only [← map_smul, (e i).map_eq_zero_iff, Set.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, (e i).injective.eq_iff]
        using (x i).2.1 y
    · obtain ⟨y, rfl⟩ := (e i).surjective y
      rw [Set.mem_range, (e _).surjective.exists]; simpa [← map_smul] using (x i).2.2 y

end ArtinAllFields.Tr.SimplicialKoszul
