import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheory.CellularComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.Tr.CellularHomologyTheory
open CategoryTheory Limits Simplicial SSet Function MonoidalCategory

variable {p : ℕ} [Fact p.Prime] (h : HomologyTheory p) {X Y Z : SSet.{0}} {i : ℤ} {n : ℕ}

def FiniteSubcomplexes (X : SSet.{0}) := {A : X.Subcomplex // SSet.Finite A.toSSet}
instance : Preorder (FiniteSubcomplexes X) := inferInstanceAs (Preorder (Subtype _))
instance : Nonempty (FiniteSubcomplexes X) := ⟨⟨_, (finite_iSup_iff Empty.elim).2 fun e => e.elim⟩⟩
instance : IsDirectedOrder (FiniteSubcomplexes X) := ⟨fun a b => let F (j) := (![a, b] j).1; ⟨⟨_, (finite_iSup_iff F).2 fun j => (![a, b] j).2⟩, le_iSup F 0, le_iSup F 1⟩⟩
theorem finiteSubcomplexes_monotone : Monotone fun A : FiniteSubcomplexes X => A.1 := fun _ _ l => l
theorem exists_finiteSubcomplex_mem (n x) : ∃ A : FiniteSubcomplexes X, x ∈ A.1.obj n := by
  obtain ⟨⟨n⟩⟩ := n
  exact ⟨⟨Subcomplex.range (X := Δ[n]) (SSet.yonedaEquiv.symm x), inferInstance⟩, ULift.up (𝟙 _), ConcreteCategory.congr_hom (X.map_id _) x⟩

variable (p) in
abbrev IsModPHomologyIso (f : X ⟶ Y) (j : ℕ) : Prop := IsIso (SSet.homologyMap f (ModuleCat.of (ZMod p) (ZMod p)) j)

section
variable (f : X ⟶ Y) [Mono f]
theorem surj_mono (hf : ∀ j < n, IsModPHomologyIso p f j) (v : Z ⟶ Y) (le : Subcomplex.range v ≤ fil (Subcomplex.range f) n) (y) : ∃ x, (h.H i).map f x = (h.H i).map v y := by
  have z := vanish _ (fun k (l : k < n) => acyc_range f fun j _ => hf j (by omega)) ((ofAbs ⟨Y, _, Subcomplex.range f⟩ v le).m (toG y))
  rw [m_m] at z
  obtain ⟨x, e⟩ := (seq_mono f le_top).ex₂ (toG ((h.H i).map v y)) (by rw [toG_map, m_m]; exact z)
  obtain ⟨x, rfl⟩ := toG_bijective.2 x
  exact ⟨x, toG_bijective.1 ((toG_map f x).trans e)⟩

theorem inj_mono (hf : ∀ j < n, IsModPHomologyIso p f j) (x) (e : (h.H i).map (Subcomplex.lift f (B := fil (Subcomplex.range f) n) le_sup_left) x = 0) : x = 0 := by
  replace e := congrArg (fun y => (ofAbs ⟨Y, fil (Subcomplex.range f) n, ⊥⟩ (fil (Subcomplex.range f) n).ι (Subfunctor.range_ι _).le).m (toG y)) e
  simp only [toG_map, m_m, map_zero] at e
  have s := seq_mono f (B := fil (Subcomplex.range f) n) le_sup_left
  obtain ⟨y, hy⟩ := s.ex₁ _ e
  have k := s.natural (seq_mono f le_top) (inc le_rfl le_rfl) (inc le_top le_rfl) bot_le rfl y
  rw [vanish _ (fun k (l : k < n) => acyc_range f fun j _ => hf j (by omega)), m_id rfl, hy, map_zero] at k
  exact toG_bijective.1 (k.symm.trans (map_zero _).symm)

theorem iso_mono (hf : ∀ j, IsModPHomologyIso p f j) : IsIso ((h.H i).map f) := by
  have mo : Monotone (fil (Subcomplex.range f)) := monotone_nat_of_le_succ fun _ => fil_le _
  have co (n x) : ∃ j, x ∈ (fil (Subcomplex.range f) j).obj n := ⟨_, .inr (Y.mem_skeleton (i := n.unop.len) x (Nat.lt_succ_self _))⟩
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, fun y => ?_⟩
  · obtain ⟨n, l, e⟩ := union_zero h mo co 0 ((h.H i).map (Subcomplex.lift f le_sup_left) x) ((mm h _ _ _).trans e)
    rw [mm] at e
    exact inj_mono h f (n := n) (fun j _ => hf j) x e
  · obtain ⟨n, y, rfl⟩ := union_surj h mo co y
    exact surj_mono h f (n := n) (fun j _ => hf j) _ (Subfunctor.range_ι _).le y
end

def Retr (r : Z ⟶ Y) : Prop := ∃ s, s ≫ r = 𝟙 Y ∧ Nonempty (SSet.Homotopy (𝟙 Z) (r ≫ s))

theorem Retr.hIso {r : Z ⟶ Y} (hr : Retr r) (j) : IsModPHomologyIso p r j :=
  let ⟨s, e, ⟨H⟩⟩ := hr
  ⟨SSet.homologyMap s _ j, by rw [← homologyMap_comp, ← H.congr_homologyMap, homologyMap_id], by rw [← homologyMap_comp, e, homologyMap_id]⟩
theorem Retr.cancel {r : Z ⟶ Y} (hr : Retr r) {g : X ⟶ Z} {j} (e : IsModPHomologyIso p (g ≫ r) j) : IsModPHomologyIso p g j :=
  have := hr.hIso (p := p) j; IsIso.of_isIso_fac_right (homologyMap_comp _ _ _ g r _ j).symm
theorem Retr.isIso {r : Z ⟶ Y} (hr : Retr r) (i) : IsIso ((h.H i).map r) := by
  obtain ⟨s, e, -⟩ := id hr
  have := mono_of_mono_fac e
  have := iso_mono h s (i := i) fun j => hr.cancel (by rw [e, IsModPHomologyIso, homologyMap_id]; infer_instance)
  exact IsIso.of_isIso_fac_left (show (h.H i).map s ≫ _ = 𝟙 _ by rw [← Functor.map_comp, e, (h.H i).map_id])

theorem retr_fst (c : Z _⦋0⦌) (K : Z ⊗ Δ[1] ⟶ Z) (k0 : ∀ n z, K.app n (z, stdSimplex.const 1 0 n) = z)
    (k1 : ∀ n z, K.app n (z, stdSimplex.const 1 1 n) = (SSet.const c).app n z) : Retr (SemiCartesianMonoidalCategory.fst Y Z) :=
  ⟨CartesianMonoidalCategory.lift (𝟙 Y) (SSet.const c), rfl,
    ⟨⟨(α_ _ _ _).hom ≫ Y ◁ K, hext fun n x => Prod.ext rfl (k0 n x.2), hext fun n x => Prod.ext rfl (k1 n x.2), hext fun _ x => x.1.2.elim⟩⟩⟩

theorem sup_comp {α β γ : Type} [Preorder α] [Preorder β] [SemilatticeSup γ] (a b : β →o γ) (c : α →o β) : a.comp c ⊔ b.comp c = (a ⊔ b).comp c := rfl
def join : (Δ[n] ⊗ Δ[n] : SSet.{0}) ⟶ Δ[n] :=
  ⟨fun _ => ↾fun x => stdSimplex.objMk (x.1.down.toOrderHom ⊔ x.2.down.toOrderHom), fun _ _ _ => ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ =>
    ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (sup_comp ..))⟩
theorem join_zero (k z) : join.app k (z, stdSimplex.const n 0 k) = z :=
  ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (sup_eq_left.2 fun _ => Fin.zero_le _))
theorem join_last (k z) : join.app k (z, stdSimplex.const n (Fin.last n) k) = (SSet.const (stdSimplex.const n (Fin.last n) _)).app k z :=
  ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (sup_eq_right.2 fun _ => Fin.le_last _))
theorem map_ι₀ : (h.H i).map (ι₀ (X := X)) = (h.H i).map ι₁ := by
  have := Retr.isIso h (retr_fst (Y := X) (Z := Δ[1]) _ join join_zero join_last) i
  rw [← cancel_mono ((h.H i).map (SemiCartesianMonoidalCategory.fst X Δ[1])), ← Functor.map_comp, ← Functor.map_comp, ι₀_fst, ι₁_fst]

theorem factor (f : X ⟶ Y) : ∃ (Z : SSet.{0}) (g : X ⟶ Z) (r : Z ⟶ Y), Mono g ∧ Retr r ∧ g ≫ r = f := by
  let C : SSet.{0} := ⟨fun n => ∀ m, (n ⟶ m) → X.obj m → Prop, fun α => ↾fun S m β => S m (α ≫ β),
    fun _ => ConcreteCategory.hom_ext _ _ fun S => funext₂ fun m β => congrArg (S m) (Category.id_comp β), fun _ _ => rfl⟩
  let j : X ⟶ C := ⟨fun n => ↾fun x m α y => X.map α x = y, fun _ _ α => ConcreteCategory.hom_ext _ _ fun x => funext₃ fun m β y =>
    show (X.map β (X.map α x) = y) = (X.map (α ≫ β) x = y) by simp⟩
  refine ⟨_, CartesianMonoidalCategory.lift f j, _, mono_of fun n x y e => ?_, retr_fst (Z := C) (fun _ _ _ => False)
    ⟨fun n => ↾fun z m α x => z.1 m α x ∧ z.2.down.toOrderHom (α.unop.toOrderHom 0) = 0, fun _ _ _ => rfl⟩
    (fun n z => funext₃ fun _ _ _ => propext (and_iff_left rfl)) fun n z => funext₃ fun _ _ _ => eq_false fun e => one_ne_zero (α := Fin 2) e.2, rfl⟩
  have : (X.map (𝟙 n) x = y) = (X.map (𝟙 n) y = y) := congrArg (fun z => z.2 n (𝟙 n) y) e
  simpa using this

end ArtinAllFields.Tr.CellularHomologyTheory
