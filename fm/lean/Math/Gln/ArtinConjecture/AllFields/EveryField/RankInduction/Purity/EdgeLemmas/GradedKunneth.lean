import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Kunneth
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
open CategoryTheory MonoidalCategory Limits HomologicalComplex FaceLemmas FaceLemmas.ProductConstituents FaceLemmas.FibreComplexes
open Sh.Kunneth₂ (tm tensorObj_map_mem_of_tmul htpy_tensor)
open ArtinAllFields.OperatorCalculus (Htpy tens)
open Pat (StageIndex₂)
variable {A k L V V' : Type} [CommRing A] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {Y Z : ArtinAllFields.OperatorCalculus.Cx k} {a : FreeAlgebra k L} {d : ℤ}

def Kill (a : FreeAlgebra k L) (d : ℤ) (op : L → (Y ⟶ Y)) : Prop := FreeAlgebra.lift k (fun l => hm d (op l)) a = 0

theorem zero_of_surj {σ : L → Module.End k V} {σ' : L → Module.End k V'} (H : FreeAlgebra.lift k σ a = 0) (φ : V →ₗ[k] V') (s : Function.Surjective φ) (h : ∀ l x, φ (σ l x) = σ' l (φ x)) :
    FreeAlgebra.lift k σ' a = 0 := LinearMap.ext (s.forall.2 fun x => by simp [← lift_comm φ h, H])

section
variable {op : L → (Y ⟶ Y)} {op' : L → (Z ⟶ Z)}

theorem Kill.push (H : Kill a d op) (φ : Y ⟶ Z) (ψ) (s : Htpy (ψ ≫ φ) (𝟙 _)) (h : ∀ l j, homologyMap (op l ≫ φ) j = homologyMap (φ ≫ op' l) j) : Kill a d op' := by
  have e := s.some.homologyMap_eq d
  simp only [homologyMap_comp, homologyMap_id] at e h
  exact zero_of_surj H (homologyMap φ d).hom (fun x => ⟨_, congr($(e).hom x)⟩) fun l x => congr($(h l d).hom x)

theorem Kill.iso (H : Kill a d op) (e : Y ≅ Z) (h : ∀ l, op l ≫ e.hom = e.hom ≫ op' l) : Kill a d op' := H.push e.hom e.inv ⟨.ofEq e.inv_hom_id⟩ fun l j => by rw [h]

theorem Kill.shift {j} (H : Kill a (d + j) op) : Kill a j fun l => (op l)⟦d⟧' :=
  let e := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} k) d j _ rfl
  zero_of_surj H (e.inv.app Y).hom (e.app Y).symm.toLinearEquiv.surjective fun l x => congr($(e.inv.naturality (op l)).hom x)

theorem Kill.of (H : ∀ x, FreeAlgebra.lift (A := Module.End k _) k (fun l => ((op l).f d).hom) a x = 0) : Kill a d op := by
  refine zero_of_surj (σ := fun l => (cyclesMap (op l) d).hom) (LinearMap.ext fun x => (ModuleCat.mono_iff_injective (Y.iCycles d)).1 inferInstance ?_)
    (Y.homologyπ d).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance) fun l x => congr($((homologyπ_naturality (op l) d).symm).hom x)
  exact (lift_comm (σ := fun l => (cyclesMap (op l) d).hom) (σ' := fun l => ((op l).f d).hom) (Y.iCycles d).hom (fun l x => congr($(cyclesMap_i (op l) d).hom x)) a x).trans (by simp [H])

variable {r : L → ℕ} {α : ∀ l, Fin (r l) → (Y ⟶ Y)} {β : ∀ l, Fin (r l) → (Z ⟶ Z)}

theorem Kill.chain (H : ∀ j, FreeAlgebra.lift k (fun l => ∑ i, ((α l i).f (d - j)).hom ⊗ₜ[k] ((β l i).f j).hom) a = 0) : Kill a d fun l => ∑ i, α l i ⊗ₘ β l i := by
  refine .of (tensorObj_map_mem_of_tmul _ ⊥ fun j v w => (Submodule.mem_bot k).2 ?_)
  refine (lift_comm (σ := fun l => Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (∑ i, ((α l i).f (d - j)).hom ⊗ₜ[k] ((β l i).f j).hom))
    (TensorProduct.lift (tm d)) (fun l x => ?_) a (v ⊗ₜ w)).symm.trans (by rw [lift_comp, H]; simp)
  have : (∑ i, α l i ⊗ₘ β l i).f d = ∑ i, (α l i ⊗ₘ β l i).f d := map_sum (Hom.fAddMonoidHom d) _ _
  exact x.inductionOn (by simp [this, Module.endTensorEndAlgHom_apply]) fun _ _ a b => by simp only [map_add, a, b]

theorem Kill.tensor (H : ∀ j, FreeAlgebra.lift k (fun l => ∑ i, hm (d - j) (α l i) ⊗ₜ[k] hm j (β l i)) a = 0) : Kill a d fun l => ∑ i, α l i ⊗ₘ β l i := by
  obtain ⟨ι, q, h, e⟩ := exists_flat Y
  obtain ⟨ι', q', h', e'⟩ := exists_flat Z
  have t := htpy_tensor h h'
  rw [← tensorHom_comp_tensorHom, id_tensorHom_id] at t
  refine (Kill.chain (α := fun l i => ι ≫ α l i ≫ q) (β := fun l i => ι' ≫ β l i ≫ q') (a := a) (d := d) (by simp only [e, e']; exact H)).push _ _ t fun l j => ?_
  simpa only [← tensorHom_comp_tensorHom, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.comp_id] using
    (t.some.compLeft ((ι ⊗ₘ ι') ≫ ∑ i, α l i ⊗ₘ β l i)).homologyMap_eq j
end

variable {p n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

seal Kill in
theorem kill_face {x : Sh.StageRingProduct R →+* A} {P P' P₁ P₂ : ArtinAllFields.OperatorCalculus.Cx A} {res : P ⟶ P'} {o} {o₁ : D.Ops n S R → (P₁ ⟶ P₁)} {o₂ : D.Ops n' S R → (P₂ ⟶ P₂)} {u s 𝒵 𝒵' ε}
    (fa : D.IsFace x (p * u) s res o o₁ o₂ 𝒵 𝒵' ε) {f : A →+* k} (un : p * f u ≠ 0) {Z₁ Z₂ : ArtinAllFields.OperatorCalculus.Cx k} {op₁ op₂} {T : L → _} {t : L → D.OperatorTensorSum n n' S R} (bd : ∀ l, (t l).IsBd s 𝒵 𝒵' (T l))
    (e₁ : (tens f).cx.obj P₁ ≅ Z₁) (e₂ : (tens f).cx.obj P₂ ≅ Z₂) (h₁ : Sh.Carries e₁.hom (fun X => (tens f).cx.map (o₁ X)) op₁) (h₂ : Sh.Carries e₂.hom (fun X => (tens f).cx.map (o₂ X)) op₂)
    (G : L → _) (hG : ∀ l, G l ≫ kernel.ι res = kernel.ι res ≫ o (T l))
    (H : ∀ j j' : ℤ, j + j' = ArtinAllFields.Cx.deg D.K * (n * n') + d → ∀ (r : L → ℕ) (c : ∀ l, Fin (r l) → ℕ → Sh.StageRingProduct R) (v : ∀ l, Fin (r l) → Module.End k (Z₂.homology j')),
      (∀ l, (t l).Expands (f.comp x) (fun X => hm j' (op₂ X)) (c l) (v l)) → FreeAlgebra.lift k (fun l => ∑ i, hm j (op₁ ((t l).comb (c l i))) ⊗ₜ[k] v l i) a = 0) :
    Kill a d fun l => (tens f).cx.map (G l) := by
  have un' : IsUnit (f (p * u)) := by simpa using un
  choose g hg r c z ex null using fun l => fa.bd k f ((left_ne_zero_of_mul un).isUnit.mul un') _ _ (bd l)
  obtain ⟨he, eq⟩ := fa.cone.isHomotopyEquivalence_coeff_map (tens f) un'
  obtain ⟨m, hm⟩ := exists_tensor f P₁ P₂
  let w (l) := ∑ i, o₁ ((t l).comb (c l i)) ⊗ₘ o₂ ((t l).pick (z l i))
  obtain rfl : g = G := funext fun l => (cancel_mono _).1 ((hg l).trans (hG l).symm)
  obtain rfl : op₁ = fun X => e₁.inv ≫ (tens f).cx.map (o₁ X) ≫ e₁.hom := funext fun X => e₁.eq_inv_comp.2 (h₁ X).symm
  obtain rfl : op₂ = fun X => e₂.inv ≫ (tens f).cx.map (o₂ X) ≫ e₂.hom := funext fun X => e₂.eq_inv_comp.2 (h₂ X).symm
  replace H := Kill.tensor fun j' => H _ j' (sub_add_cancel _ _) r c (fun l i => FaceLemmas.hm j' (e₂.inv ≫ (tens f).cx.map (o₂ ((t l).pick (z l i))) ≫ e₂.hom)) fun l a => by
    have := ex l a
    simp only [Functor.comp_map] at this
    have := HomotopyCategory.homotopyOfEq _ (∑ i, f.comp x (fun m => c l i (a m) m) • (tens f).cx.map (o₂ ((t l).pick (z l i))))
      (this.trans (by simp only [Functor.map_sum, Functor.map_smul] <;> rfl))
    have : homologyMapLinear j' _ = homologyMapLinear j' _ := congrArg ModuleCat.Hom.hom (((this.compRight e₂.hom).compLeft e₂.inv).homologyMap_eq j')
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum, map_smul] at this
    exact this
  replace H := H.iso (op' := fun l => (tens f).cx.map (w l)) (tensorIso e₁.symm e₂.symm ≪≫ m) fun l => by
      simp only [w, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc, hm,
        tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id]
  replace H := H.shift.iso (op' := fun l => (tens f).cx.map ((w l)⟦(ArtinAllFields.Cx.deg D.K * (n * n') : ℤ)⟧')) (((tens f).cx.commShiftIso (ArtinAllFields.Cx.deg D.K * (n * n') : ℤ)).app (P₁ ⊗ P₂)).symm
    fun l => ((tens f).cx.commShiftIso (ArtinAllFields.Cx.deg D.K * (n * n') : ℤ)).inv.naturality (w l)
  exact H.push he.hom he.inv ⟨he.homotopyInvHomId⟩ fun l j => by
    have := homology_null f (null l) (tens f) j
    rwa [Functor.map_sub, homologyMap_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, ← eq, eq_comm] at this

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
