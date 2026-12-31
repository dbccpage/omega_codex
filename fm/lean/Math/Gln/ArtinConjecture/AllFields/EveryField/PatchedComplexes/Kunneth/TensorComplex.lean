import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteRankMaps
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Kunneth₂
open CategoryTheory MonoidalCategory Filter
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {A : Type} [CommRing A] {P Q P' Q' : ArtinAllFields.OperatorCalculus.Cx A} {a b n : ℤ} {N : Type} [AddCommGroup N] [Module A N]
open HomologicalComplex

variable (n) in
def tm : P.X a →ₗ[A] Q.X b →ₗ[A] (P ⊗ Q).X n := if h : a + b = n then TensorProduct.curry (ιTensorObj P Q a b n h).hom else 0

theorem tmul_eq_iotaTensorObj (h : a + b = n) (v : P.X a) (w : Q.X b) : tm n v w = (ιTensorObj P Q a b n h).hom (v ⊗ₜ w) := by rw [tm, dif_pos h]; rfl

theorem tensorObj_ext_tmul {f g : (P ⊗ Q).X n →ₗ[A] N} (h : ∀ b (v : P.X (n - b)) (w : Q.X b), f (tm n v w) = g (tm n v w)) : f = g :=
  congrArg ModuleCat.Hom.hom <| mapBifunctor.hom_ext (K₁ := P) (K₂ := Q) (F := curriedTensor _) (c := .up ℤ) (j := n) (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g)
    fun a b (e : a + b = n) => ModuleCat.hom_ext <| TensorProduct.ext' fun v w => by
      obtain rfl := eq_sub_of_add_eq e
      have := h b v w
      rwa [tmul_eq_iotaTensorObj e] at this

theorem tensorObj_map_mem_of_tmul (f : (P ⊗ Q).X n →ₗ[A] N) (Z : Submodule A N) (h : ∀ b (v : P.X (n - b)) (w : Q.X b), f (tm n v w) ∈ Z) (z) : f z ∈ Z := by
  simpa using LinearMap.congr_fun (tensorObj_ext_tmul (f := Z.mkQ ∘ₗ f) (g := 0) (by simpa using h)) z

theorem tensorObj_exists_lift (f : ∀ b, P.X (n - b) →ₗ[A] Q.X b →ₗ[A] N) : ∃ F : (P ⊗ Q).X n →ₗ[A] N, ∀ b v w, F (tm n v w) = f b v w := by
  let g (a b) (e : a + b = n) : P.X a ⊗ Q.X b ⟶ .of A N := ModuleCat.ofHom (TensorProduct.lift (f b ∘ₗ (P.XIsoOfEq (eq_sub_of_add_eq e)).hom.hom))
  refine ⟨(mapBifunctorDesc (F := curriedTensor _) (c := .up ℤ) (K₁ := P) (K₂ := Q) (j := n) g).hom, fun b v w => ?_⟩
  rw [tmul_eq_iotaTensorObj (sub_add_cancel n b)]
  exact congr($(ι_mapBifunctorDesc (F := curriedTensor _) (c := .up ℤ) (K₁ := P) (K₂ := Q) (j := n) g (n - b) b (sub_add_cancel n b)).hom (v ⊗ₜ w))

@[simp] theorem tensorHom_apply_tmul (f : P ⟶ P') (g : Q ⟶ Q') (v : P.X a) (w : Q.X b) : ((f ⊗ₘ g).f n).hom (tm n v w) = tm n ((f.f a).hom v) ((g.f b).hom w) := by
  by_cases h : a + b = n
  · rw [tmul_eq_iotaTensorObj h, tmul_eq_iotaTensorObj h]; exact congr($(ι_mapBifunctorMap f g (curriedTensor _) (.up ℤ) a b n h).hom (v ⊗ₜ w))
  · rw [tm, tm, dif_neg h, dif_neg h]; exact LinearMap.map_zero _

theorem tensorObj_d_tmul (h : a + b = n) (v : P.X a) (w : Q.X b) : ((P ⊗ Q).d n (n + 1)).hom (tm n v w) =
    tm (n + 1) ((P.d a (a + 1)).hom v) w + (a.negOnePow : ℤ) • tm (n + 1) v ((Q.d b (b + 1)).hom w) := by
  have h₁ : a + 1 + b = n + 1 := by omega
  have h₂ : a + (b + 1) = n + 1 := by omega
  have e := ιMapBifunctor P Q (curriedTensor _) (.up ℤ) a b n h ≫= mapBifunctor.d_eq P Q (curriedTensor _) (.up ℤ) n (n + 1)
  rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, mapBifunctor.d₁_eq _ _ _ (.up ℤ) (show (ComplexShape.up ℤ).Rel a (a + 1) from rfl) _ _ h₁,
    mapBifunctor.d₂_eq _ _ _ (.up ℤ) _ (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl) _ h₂, show ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (a, b) = 1 from rfl, one_smul] at e
  rw [tmul_eq_iotaTensorObj h, tmul_eq_iotaTensorObj h₁, tmul_eq_iotaTensorObj h₂]; exact congr($(e).hom (v ⊗ₜ w))

attribute [irreducible] tm

def tensorHomBilinear : (P ⟶ P') →ₗ[A] (Q ⟶ Q') →ₗ[A] P ⊗ Q ⟶ P' ⊗ Q' := by
  refine .mk₂ A (· ⊗ₘ ·) ?_ ?_ ?_ ?_ <;> exact fun _ _ _ => hom_ext _ _ fun n => ModuleCat.hom_ext (tensorObj_ext_tmul fun b v w => by simp)

theorem tensorHomBilinear_apply (f : P ⟶ P') (g : Q ⟶ Q') : tensorHomBilinear f g = f ⊗ₘ g := rfl

theorem htpy_tensor {f f' : P ⟶ P'} {g g' : Q ⟶ Q'} (h : Htpy f f') (k : Htpy g g') : Htpy (f ⊗ₘ g) (f' ⊗ₘ g') :=
  ⟨(mapBifunctorMapHomotopy₁ h.some g (curriedTensor _) (.up ℤ)).trans (mapBifunctorMapHomotopy₂ f' k.some (curriedTensor _) (.up ℤ))⟩

theorem htpy_scalar {f : P ⟶ P} {g : Q ⟶ Q} {u v : A} (h : Htpy (u • 𝟙 _) f) (k : Htpy (v • 𝟙 _) g) : Htpy ((u * v) • 𝟙 _) (f ⊗ₘ g) := by
  have := htpy_tensor h k
  rwa [← tensorHomBilinear_apply, LinearMap.map_smul₂, map_smul, smul_smul, tensorHomBilinear_apply, id_tensorHom_id] at this

variable {t : ℤ} (hP : Above t P)
include hP

theorem Above.tensor (hQ : Above t Q) : Above (t + t) (P ⊗ Q) := fun n l => tensorObj_map_mem_of_tmul .id ⊥ fun b v w => by
  by_cases k : t < b
  · simp [hQ b k w]
  · simp [hP _ (by omega) v]

theorem low_tensor {u : A} {J} {g : Q ⟶ Q} (h : g ∈ low u (J - t)) (f : P ⟶ P) : f ⊗ₘ g ∈ low u J := by
  obtain ⟨k, g', e, z⟩ := h
  refine ⟨k, f ⊗ₘ g', by rw [← tensorHomBilinear_apply, ← map_smul]; exact htpy_tensor ⟨.refl f⟩ e, fun n l => ModuleCat.hom_ext (tensorObj_ext_tmul fun b v w => ?_)⟩
  by_cases k : J - t ≤ b
  · simp [z b k]
  · simp [hP _ (by omega) v]

theorem Above.ext (hQ : Above t Q) {f g : (P ⊗ Q).X n →ₗ[A] N}
    (h : ∀ b ∈ Finset.Icc (n - t) t, ∀ (v : P.X (n - b)) (w : Q.X b), f (tm n v w) = g (tm n v w)) : f = g := tensorObj_ext_tmul fun b v w => by
  by_cases k : t < b
  · simp [hQ b k w]
  by_cases k : t < n - b
  · simp [hP _ k v]
  exact h b (Finset.mem_Icc.2 (by omega)) v w

omit hP in
theorem exists_linear_tm_extend_zero (f : P.X (n - b) →ₗ[A] Q.X b →ₗ[A] N) : ∃ F : (P ⊗ Q).X n →ₗ[A] N, (∀ v w, F (tm n v w) = f v w) ∧
    ∀ c, b ≠ c → ∀ (v : P.X (n - c)) (w : Q.X c), F (tm n v w) = 0 :=
  (tensorObj_exists_lift (P := P) (Q := Q) (n := n) (Pi.single b f)).imp fun F e => ⟨by simp [e], fun c ne => by simp [e, Pi.single_eq_of_ne' ne]⟩

theorem rank_tensor (hQ : Above t Q) {f : P ⟶ P} {g : Q ⟶ Q} {r r' : ℤ → ℕ} (hf : ∀ j ≥ n - t, Fac (r j) (f.f j)) (hg : ∀ j ≥ n - t, Fac (r' j) (g.f j)) :
    Fac (Fintype.card (Σ b : Finset.Icc (n - t) t, Fin (r (n - b)) × Fin (r' b))) ((f ⊗ₘ g).f n) := by
  choose! s y e using hf
  choose! s' y' e' using hg
  choose F F₁ F₀ using fun b l l' => exists_linear_tm_extend_zero (P := P) (Q := Q) ((s (n - b) l).smulRight (s' b l'))
  refine .of_sum (fun z => F z.1 z.2.1 z.2.2) (fun z => tm n (y _ z.2.1) (y' _ z.2.2)) (hP.ext hQ fun b m v w => ?_)
  have := Finset.mem_Icc.1 m
  rw [LinearMap.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single ⟨b, m⟩ fun c ne => by simp [F₀ _ _ _ b (Subtype.val_injective.ne ne)], tensorHom_apply_tmul,
    e _ (by omega), e' _ this.1]
  simp [F₁, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

end ArtinAllFields.EF.Sh.Kunneth₂
