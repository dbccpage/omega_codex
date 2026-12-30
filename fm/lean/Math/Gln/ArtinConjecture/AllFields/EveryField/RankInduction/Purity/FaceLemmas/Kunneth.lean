import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.ProductConstituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FibreComplexes
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteRankMaps
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.FibreComplexes
open CategoryTheory MonoidalCategory Limits HomologicalComplex ProductConstituents
open Sh.Kunneth₂ (tm tensorObj_map_mem_of_tmul htpy_tensor)
open ArtinAllFields.OperatorCalculus (Htpy tens)
open Pat (StageIndex₂)
variable {A k L C V : Type} [CommRing A] [Field k] [Ring C] [Algebra k C] [AddCommGroup V] [Module k V] [Nontrivial V] {Y Z Z' : ArtinAllFields.OperatorCalculus.Cx k}

def OccursInHomology (ρ : L → C) (op : L → (Y ⟶ Y)) : Prop := ∃ j, Hits ρ fun l => hm j (op l)

section
variable {ρ : L → C} {op : L → (Y ⟶ Y)} {op' : L → (Z ⟶ Z)}

theorem OccursInHomology.pull (H : OccursInHomology ρ op') (φ : Y ⟶ Z) (ψ) (s : Htpy (ψ ≫ φ) (𝟙 _)) (h : ∀ l j, homologyMap (op l ≫ φ) j = homologyMap (φ ≫ op' l) j) : OccursInHomology ρ op :=
  H.imp fun j H => by
    have e := s.some.homologyMap_eq j
    simp only [homologyMap_comp, homologyMap_id] at e h
    exact H.pull (homologyMap φ j).hom (fun x => ⟨_, congr($(e).hom x)⟩) fun l x => congr($(h l j).hom x)

theorem OccursInHomology.iso (H : OccursInHomology ρ op') (e : Y ≅ Z) (h : ∀ l, op l ≫ e.hom = e.hom ≫ op' l) : OccursInHomology ρ op := H.pull e.hom e.inv ⟨.ofEq e.inv_hom_id⟩ fun l j => by rw [h]

theorem OccursInHomology.shift {d : ℤ} (H : OccursInHomology ρ fun l => (op l)⟦d⟧') : OccursInHomology ρ op := H.elim fun j H =>
  let e := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} k) d j _ rfl
  ⟨d + j, H.pull (e.inv.app Y).hom (e.app Y).symm.toLinearEquiv.surjective fun l x => congr($(e.inv.naturality (op l)).hom x)⟩

theorem OccursInHomology.chain {r : L → ℕ} {α : ∀ l, Fin (r l) → (Y ⟶ Y)} {β : ∀ l, Fin (r l) → (Z ⟶ Z)} (H : OccursInHomology ρ fun l => ∑ i, α l i ⊗ₘ β l i) :
    ∃ j j', IsConstituentOf k ρ fun l => ∑ i, ((α l i).f j).hom ⊗ₜ[k] ((β l i).f j').hom := by
  obtain ⟨n, H⟩ := H
  let σ (l) : Module.End k _ := ((∑ i, α l i ⊗ₘ β l i).f n).hom
  obtain ⟨x, H⟩ := H.pull (σ := fun l => (cyclesMap (∑ i, α l i ⊗ₘ β l i) n).hom) ((Y ⊗ Z).homologyπ n).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    (fun l x => congr($((homologyπ_naturality (∑ i, α l i ⊗ₘ β l i) n).symm).hom x)) |>.push (σ' := σ) ((Y ⊗ Z).iCycles n).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance) fun l x => congr($(cyclesMap_i (∑ i, α l i ⊗ₘ β l i) n).hom x)
  unfold IsConstituentOf
  by_contra! no
  let N : Submodule k ((Y ⊗ Z).X n) := {
    carrier := {x | ∃ a, FreeAlgebra.lift k ρ a = 1 ∧ ∀ b, FreeAlgebra.lift k σ (a * b) x = 0}
    zero_mem' := ⟨1, map_one _, fun _ => map_zero _⟩
    smul_mem' := fun c _ ⟨a, e, z⟩ => ⟨a, e, fun b => by rw [map_smul, z, smul_zero]⟩
    add_mem' := fun ⟨a, e, z⟩ ⟨a', e', z'⟩ => ⟨a * a', by simp [e, e'], fun b => by rw [map_add, mul_assoc, z, map_mul, Module.End.mul_apply, z', map_zero, add_zero]⟩ }
  refine (tensorObj_map_mem_of_tmul .id N (fun j v w => (no (n - j) j).imp fun a e => ⟨e.1, fun b => ?_⟩) x).elim fun a e => H a e.1 (by simpa using e.2 1)
  refine (lift_comm (σ := fun l => Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (∑ i, ((α l i).f (n - j)).hom ⊗ₜ[k] ((β l i).f j).hom))
    (TensorProduct.lift (tm n)) (fun l x => ?_) (a * b) (v ⊗ₜ w)).symm.trans (by rw [lift_comp, map_mul, e.2]; simp)
  have : (∑ i, α l i ⊗ₘ β l i).f n = ∑ i, (α l i ⊗ₘ β l i).f n := map_sum (Hom.fAddMonoidHom n) _ _
  exact x.inductionOn (by simp [σ, this, Module.endTensorEndAlgHom_apply]) fun _ _ a b => by simp only [map_add, a, b]

theorem OccursInHomology.on {r : L → ℕ} {α : ∀ l, Fin (r l) → (Y ⟶ Y)} {β : ∀ l, Fin (r l) → (Z ⟶ Z)} (H : OccursInHomology ρ fun l => ∑ i, α l i ⊗ₘ β l i) :
    ∃ j j', IsConstituentOf k ρ fun l => ∑ i, hm j (α l i) ⊗ₜ[k] hm j' (β l i) := by
  obtain ⟨ι, q, h, e⟩ := exists_flat Y
  obtain ⟨ι', q', h', e'⟩ := exists_flat Z
  have t := htpy_tensor h h'
  rw [← tensorHom_comp_tensorHom, id_tensorHom_id] at t
  have := (H.pull (op := fun l => ∑ i, (ι ≫ α l i ≫ q) ⊗ₘ (ι' ≫ β l i ≫ q')) _ _ t fun l j => by
    simpa only [← tensorHom_comp_tensorHom, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.comp_id] using
      (t.some.compLeft ((ι ⊗ₘ ι') ≫ ∑ i, α l i ⊗ₘ β l i)).homologyMap_eq j).chain
  simp only [e, e'] at this
  exact this
end

theorem occursInHomology_kernel_baseChange {f : A →+* k} {P P' : ArtinAllFields.OperatorCalculus.Cx A} {res : P ⟶ P'} (sp : ∀ i, IsSplitEpi (res.f i)) {res' : Z ⟶ Z'} {op : L → (P ⟶ P)} {op' : L → (Z ⟶ Z)}
    (e : (tens f).cx.obj P ≅ Z) (e' : (tens f).cx.obj P' ≅ Z') (sq : (tens f).cx.map res ≫ e'.hom = e.hom ≫ res') (h : ∀ l, (tens f).cx.map (op l) ≫ e.hom = e.hom ≫ op' l)
    {ρ : L → Module.End k V} (H : SubKer res' op' ρ) {g : L → _} (hg : ∀ l, g l ≫ kernel.ι res = kernel.ι res ≫ op l) : OccursInHomology ρ fun l => (tens f).cx.map (g l) := by
  obtain ⟨g', hg', H⟩ := H
  obtain ⟨ψ, a⟩ : ∃ ψ, ψ ≫ (tens f).cx.map (kernel.ι res) = kernel.ι res' ≫ e.inv :=
    have s := shortExact_tens f res sp
    have := s.mono_f
    s.exact.lift' _ (show (kernel.ι res' ≫ e.inv) ≫ (tens f).cx.map res = 0 by rw [← cancel_mono e'.hom, Category.assoc, sq]; simp)
  obtain ⟨φ, b⟩ := kernel.lift' res' ((tens f).cx.map (kernel.ι res) ≫ e.hom) (by rw [Category.assoc, ← sq, ← Functor.map_comp_assoc]; simp)
  refine OccursInHomology.pull (op' := g') (H.imp fun _ => IsSubquotient₂.hits) φ ψ ⟨.ofEq ?_⟩ fun l j => congrArg (homologyMap · j) ?_ <;> rw [← cancel_mono (kernel.ι res')]
  · rw [Category.assoc, b, reassoc_of% a]; simp
  · rw [Category.assoc, Category.assoc, hg', b, reassoc_of% b, ← h, ← Functor.map_comp_assoc, hg, Functor.map_comp_assoc]

variable {p n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

def Serves (s : Bool) (𝒵 𝒵' : D.CentralCharacters R) (T : D.Ops (n + n') S R) (B : D.OperatorTensorSum n n' S R → Prop) : Prop := (∃ t, B t ∧ t.IsBd s 𝒵 𝒵' T) ∨
  ∃ 𝔉 : ∀ i : StageIndex₂, Filter (Sh.BdVal n n' (R i.1) D.X (D.lev S i.2)), (∀ᶠ i in Pat.StageUltrafilter₃, (T i).HasBdLoc s (𝒵 i) (𝒵' i) (𝔉 i)) ∧
    ∀ z : ∀ i : StageIndex₂, Set (Sh.BdVal n n' (R i.1) D.X (D.lev S i.2)), (∀ i, z i ∈ 𝔉 i) → ∃ t, B t ∧ ∀ i, t.at_ i ∈ z i

def InProd (x : Sh.StageRingProduct R →+* k) (s : Bool) (𝒵 𝒵' : D.CentralCharacters R) (op : D.Ops n S R → (Y ⟶ Y)) (op' : D.Ops n' S R → (Z ⟶ Z)) (T : L → D.Ops (n + n') S R) (ρ : L → C) : Prop :=
  ∀ B : L → _, (∀ l, Serves s 𝒵 𝒵' (T l) (B l)) → ∃ (j j' : ℤ) (t : L → D.OperatorTensorSum n n' S R) (r : L → ℕ) (c : ∀ l, Fin (r l) → ℕ → Sh.StageRingProduct R) (z : ∀ l, Fin (r l) → StageIndex₂ → ℕ),
    (∀ l, B l (t l)) ∧ (∀ l, (t l).Expands x (fun X => hm j' (op' X)) (c l) fun i => hm j' (op' ((t l).pick (z l i)))) ∧
    IsConstituentOf k ρ fun l => ∑ i, hm j (op ((t l).comb (c l i))) ⊗ₜ[k] hm j' (op' ((t l).pick (z l i)))

def homologyMapLinear (j : ℤ) : (Y ⟶ Y) →ₗ[k] Module.End k (Y.homology j) :=
  ⟨⟨hm j, fun _ _ => congrArg ModuleCat.Hom.hom (homologyMap_add ..)⟩, fun c φ => congrArg ModuleCat.Hom.hom (ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map φ) c)⟩

theorem inProd {x : Sh.StageRingProduct R →+* A} {P P' P₁ P₂ : ArtinAllFields.OperatorCalculus.Cx A} {res : P ⟶ P'} {o} {o₁ : D.Ops n S R → (P₁ ⟶ P₁)} {o₂ : D.Ops n' S R → (P₂ ⟶ P₂)} {u s 𝒵 𝒵' ε}
    (fa : D.IsFace x (p * u) s res o o₁ o₂ 𝒵 𝒵' ε) {f : A →+* k} (un : p * f u ≠ 0) {Z₁ Z₂ : ArtinAllFields.OperatorCalculus.Cx k} {res' : Z ⟶ Z'} {op op₁ op₂} {T : L → _} {ρ : L → Module.End k V}
    (H : SubKer res' op ρ) (e : (tens f).cx.obj P ≅ Z) (e' : (tens f).cx.obj P' ≅ Z') (e₁ : (tens f).cx.obj P₁ ≅ Z₁) (e₂ : (tens f).cx.obj P₂ ≅ Z₂)
    (sq : (tens f).cx.map res ≫ e'.hom = e.hom ≫ res') (h : ∀ l, (tens f).cx.map (o (T l)) ≫ e.hom = e.hom ≫ op l)
    (h₁ : Sh.Carries e₁.hom (fun X => (tens f).cx.map (o₁ X)) op₁) (h₂ : Sh.Carries e₂.hom (fun X => (tens f).cx.map (o₂ X)) op₂) :
    InProd (f.comp x) s 𝒵 𝒵' op₁ op₂ T ρ := fun B sv => by
  have un' : IsUnit (f (p * u)) := by simpa using un
  have ex (l) : ∃ t Bd, B l t ∧ D.IsFaceOf x (p * u) res o o₁ o₂ Bd ε ∧ Bd (T l) t := by
    obtain ⟨t, b, h⟩ | ⟨𝔉, h, late⟩ := sv l
    · exact ⟨t, _, b, fa.toIsFaceOf, h⟩
    obtain ⟨z, m, h⟩ := fa.loc _ 𝔉 h
    obtain ⟨t, b, m⟩ := late z m
    exact ⟨t, _, b, h, rfl, .of_forall m⟩
  choose t Bd b fo bd using ex
  choose g hg r c z ex null using fun l => (fo l).bd k f ((left_ne_zero_of_mul un).isUnit.mul un') _ _ (bd l)
  obtain ⟨he, eq⟩ := fa.cone.isHomotopyEquivalence_coeff_map (tens f) un'
  obtain ⟨m, hm⟩ := exists_tensor f P₁ P₂
  let w (l) := ∑ i, o₁ ((t l).comb (c l i)) ⊗ₘ o₂ ((t l).pick (z l i))
  have H := (occursInHomology_kernel_baseChange fa.split e e' sq h H hg).pull (op := fun l => (tens f).cx.map ((w l)⟦_⟧')) he.hom he.inv ⟨he.homotopyInvHomId⟩ fun l j => by
    have := homology_null f (null l) (tens f) j
    rwa [Functor.map_sub, homologyMap_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, ← eq, eq_comm] at this
  have H := (H.iso (op := fun l => ((tens f).cx.map (w l))⟦_⟧') (((tens f).cx.commShiftIso _).app _).symm fun l => ((tens f).cx.commShiftIso _).inv.naturality (w l)).shift
  obtain rfl : op₁ = fun X => e₁.inv ≫ (tens f).cx.map (o₁ X) ≫ e₁.hom := funext fun X => e₁.eq_inv_comp.2 (h₁ X).symm
  obtain rfl : op₂ = fun X => e₂.inv ≫ (tens f).cx.map (o₂ X) ≫ e₂.hom := funext fun X => e₂.eq_inv_comp.2 (h₂ X).symm
  obtain ⟨j, j', H⟩ := OccursInHomology.on (α := fun l i => e₁.inv ≫ (tens f).cx.map (o₁ ((t l).comb (c l i))) ≫ e₁.hom)
    (β := fun l i => e₂.inv ≫ (tens f).cx.map (o₂ ((t l).pick (z l i))) ≫ e₂.hom) <| H.iso (tensorIso e₁.symm e₂.symm ≪≫ m) fun l => by
      simp only [w, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc, hm,
        tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨j, j', t, r, c, z, b, fun l a => ?_, H⟩
  have := ex l a
  simp only [Functor.comp_map] at this
  have := HomotopyCategory.homotopyOfEq _ (∑ i, f.comp x (fun m => c l i (a m) m) • (tens f).cx.map (o₂ ((t l).pick (z l i))))
    (this.trans (by simp only [Functor.map_sum, Functor.map_smul] <;> rfl))
  have : homologyMapLinear j' _ = homologyMapLinear j' _ := congrArg ModuleCat.Hom.hom (((this.compRight e₂.hom).compLeft e₂.inv).homologyMap_eq j')
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum, map_smul] at this
  exact this

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.FibreComplexes
