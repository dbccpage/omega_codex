import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues
import Mathlib.CategoryTheory.Preadditive.SingleObj

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound Glue

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

universe u u₁ v₁ u₂ v₂

variable {B : Type u} [Ring B] {C : Type u₁} {C' : Type u₂} {D : Type*} [Category.{v₁} C] [Abelian C] [Category.{v₂} C'] [Abelian C'] [Category D]
  [Abelian D] {X : C} {X' : C'} (ρ : B →+* End X) (ρ' : B →+* End X') {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def act : B →+ (X ⟶ X) := ρ.toAddMonoidHom

@[reassoc (attr := simp)] theorem act_comp (a b : B) : act ρ b ≫ act ρ a = act ρ (a * b) := (ρ.map_mul a b).symm

@[simp] theorem act_one : act ρ 1 = 𝟙 X := ρ.map_one

def mapAction (G : C ⥤ D) [G.Additive] : B →+* End (G.obj X) := (RingHom.mk' (G.mapEnd X) fun _ _ => G.map_add).comp ρ

@[simp] theorem act_mapAction (G : C ⥤ D) [G.Additive] (b : B) : act (mapAction ρ G) b = G.map (act ρ b) := rfl

def mat (b : Matrix κ ι B) : (⨁ fun _ : ι => X) ⟶ ⨁ fun _ : κ => X := biproduct.matrix fun i j => act ρ (b j i)

def solved (a : ι → B) (b : Matrix κ ι B) : kernel (mat ρ b) ⟶ X := kernel.ι _ ≫ biproduct.desc fun i => act ρ (a i)

theorem mat_mul (a : Matrix μ κ B) (b : Matrix κ ι B) : mat ρ (a * b) = mat ρ b ≫ mat ρ a := by
  ext; simp [mat, Matrix.mul_apply, biproduct.lift_desc]

variable [SemiLength C] [SemiLength C']

theorem rank_mat_le {ν : Type} [Fintype ν] (a : Matrix μ κ B) (b : Matrix κ ι B) (c : Matrix ι ν B) : rank (mat ρ (a * b * c)) ≤ rank (mat ρ b) := by
  rw [mat_mul, mat_mul]; exact rank_comp_comp_le ..

theorem rank_solved (a : ι → B) (b : Matrix κ ι B) :
    rank (solved ρ a b) = rank (mat ρ (.of fun (j : Option κ) i => j.elim (a i) (b · i))) - rank (mat ρ b) := by
  have h := rank_comp_eq (mat ρ (.of fun (j : Option κ) i => j.elim (a i) (b · i))) (biproduct.lift fun j : κ => biproduct.π _ (some j))
  rw [show _ ≫ biproduct.lift _ = mat ρ b by ext; simp [mat]] at h
  rw [show kernel.ι (mat ρ b) ≫ mat ρ _ = solved ρ a b ≫ biproduct.ι (fun _ : Option κ => X) none from ?_, rank_comp_mono] at h
  · linarith
  ext (_ | j)
  · simp [mat, solved]
  · have := kernel.condition (mat ρ b) =≫ biproduct.π _ j
    rw [Category.assoc] at this
    simpa [mat, -kernel.condition_assoc] using this

theorem rank_mat_eq [DecidableEq μ] {e : μ → μ → B} (mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0) (sum : ∑ i, e i i = 1) (s : ι ↪ μ) (t : κ ↪ μ)
    (b : Matrix κ ι B) (c : ∀ k l j i, b j i * e k l = e k l * b j i) :
    rank (mat ρ b) = Fintype.card μ * rank (act ρ (∑ i, ∑ j, e (t j) (s i) * b j i)) := by
  classical
  have d (x : B) : rank (mat ρ (.diagonal fun _ : μ => x)) = Fintype.card μ * rank (act ρ x) := by
    rw [show mat ρ _ = biproduct.map fun _ => act ρ x by ext i j; by_cases h : i = j <;> simp [mat, h, Ne.symm]]; simp
  have m (i j k l) (x : B) : e i j * (e k l * x) = if j = k then e i l * x else 0 := by simp [← mul_assoc, mul]
  rw [← d]
  refine le_antisymm (le_of_eq_of_le ?_ (rank_mat_le ρ (.of fun j k => e k (t j)) _ (.of fun k i => e (s i) k)))
    (le_of_eq_of_le ?_ (rank_mat_le ρ (.of fun k j => e (t j) k) b (.of fun i l => e l (s i)))) <;> congr 2 <;> ext j i
  · rw [Matrix.mul_apply]; simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, c, m]; rw [← Finset.sum_mul, sum, one_mul]
  · by_cases h : j = i <;> simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc, c, m, h]

variable [Length D]

structure IsGenericMap (J : C ⥤ D) (J' : C' ⥤ D) (τ : J.obj X ⟶ J'.obj X') : Prop where
  comm (b : B) : J.map (act ρ b) ≫ τ = τ ≫ J'.map (act ρ' b)
  le_rank {Y : C} {Y' : C'} (p : Y ⟶ X) (q : X' ⟶ Y') {c : ℝ} :
    (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → B) (b : Matrix κ ι B), c ≤ rank (p ≫ cokernel.π (solved ρ a b)) + rank (solved ρ' a b ≫ q)) →
      c ≤ rank (J.map p ≫ τ ≫ J'.map q)

open scoped Freyd in
theorem exists_genericMap (K : Type) [CommRing K] [Algebra K B] [Linear K C] [Linear K C'] (h : ∀ k : K, act ρ (algebraMap K B k) = k • 𝟙 X)
    (h' : ∀ k : K, act ρ' (algebraMap K B k) = k • 𝟙 X') :
    ∃ (g : Common.{max 1 u u₁ v₁ u₂ v₂} K C C') (τ : _), IsGenericMap ρ ρ' g.J.toFunctor g.J'.toFunctor τ := by
  let F : SingleObj B ⥤ C := ⟨fun _ => X, act ρ, fun _ => act_one ρ, fun a b => (act_comp ρ b a).symm⟩
  let F' : SingleObj B ⥤ C' := ⟨fun _ => X', act ρ', fun _ => act_one ρ', fun a b => (act_comp ρ' b a).symm⟩
  have : F.Additive := ⟨map_add (act ρ) _ _⟩
  have : F'.Additive := ⟨map_add (act ρ') _ _⟩
  let : Linear K (Mat_ (SingleObj B)) :=
    { homModule M N := (inferInstance : Module K (M.ι → N.ι → B))
      smul_comp _ _ _ k (f : _ → _ → B) (g : _ → _ → B) := funext₂ fun i l => show ∑ j, g j l * k • f i j = k • ∑ j, g j l * f i j by simp [Finset.smul_sum]
      comp_smul _ _ _ (f : _ → _ → B) k (g : _ → _ → B) := funext₂ fun i l => show ∑ j, k • g j l * f i j = k • ∑ j, g j l * f i j by simp [Finset.smul_sum] }
  have : (Freyd.matLift F).Additive := ⟨by intros; ext; simp⟩
  have : (Freyd.matLift F').Additive := ⟨by intros; ext; simp⟩
  have : (Freyd.matLift F).Linear K := ⟨fun (f : _ → _ → B) k => show mat ρ (.of fun j i => k • f i j) = k • mat ρ (.of fun j i => f i j) by
    ext; simp [mat, Algebra.smul_def, -act_comp, ← act_comp, h]⟩
  have : (Freyd.matLift F').Linear K := ⟨fun (f : _ → _ → B) k => show mat ρ' (.of fun j i => k • f i j) = k • mat ρ' (.of fun j i => f i j) by
    ext; simp [mat, Algebra.smul_def, -act_comp, ← act_comp, h']⟩
  obtain ⟨g, gen⟩ := exists_generic K (Freyd.matLift F) (Freyd.matLift F')
  let V : Mat_ (SingleObj B) := ⟨Unit, fun _ => SingleObj.star B⟩
  refine ⟨g.toCommon, g.J.map (biproduct.ι (fun _ : Unit => X) ()) ≫ g.app V ≫ g.J'.map (biproduct.π (fun _ : Unit => X') ()), fun b => ?_, fun p q c le => ?_⟩
  · have n : g.J.map (mat ρ (.of fun _ _ : Unit => b)) ≫ g.app V = g.app V ≫ g.J'.map (mat ρ' (.of fun _ _ : Unit => b)) :=
      g.naturality (U := V) (V := V) fun _ _ => b
    rw [← Functor.map_comp_assoc, show act ρ b ≫ _ = biproduct.ι _ () ≫ mat ρ (.of fun _ _ : Unit => b) by ext; simp [mat], Functor.map_comp_assoc, reassoc_of% n]
    simp only [Category.assoc, ← Functor.map_comp]; congr 3; exact biproduct.hom_ext' _ _ (by simp [mat, F', V])
  refine (gen (V := V) (p ≫ biproduct.ι (fun _ : Unit => X) ()) (biproduct.π (fun _ : Unit => X') () ≫ q) fun {N Z} a b => ?_).trans
    (le_of_eq (congrArg rank (by simp)))
  have e : subformula (Freyd.matLift F) a b ≫ biproduct.π (fun _ : Unit => X) () = solved ρ (a · ()) (.of fun j i => b i j) :=
    (Category.assoc ..).trans (_ ≫= biproduct.matrix_π ..)
  have e' : subformula (Freyd.matLift F') a b ≫ biproduct.π (fun _ : Unit => X') () = solved ρ' (a · ()) (.of fun j i => b i j) :=
    (Category.assoc ..).trans (_ ≫= biproduct.matrix_π ..)
  refine (le (a · ()) (.of fun j i => b i j)).trans (add_le_add ?_ (congrArg rank ((e' =≫ q).symm.trans (Category.assoc ..))).le)
  refine le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_left _ (cokernel.desc _ (biproduct.π (fun _ : Unit => X) () ≫ cokernel.π _)
    ((Category.assoc ..).symm.trans ((e =≫ _).trans (cokernel.condition _)))))
  simp

theorem exists_genericMap_int : ∃ (g : Common.{max 1 u u₁ v₁ u₂ v₂} ℤ C C') (τ : _), IsGenericMap ρ ρ' g.J.toFunctor g.J'.toFunctor τ :=
  exists_genericMap ρ ρ' ℤ (fun k => by rw [Algebra.algebraMap_eq_smul_one, map_zsmul, act_one]) fun k => by
    rw [Algebra.algebraMap_eq_smul_one, map_zsmul, act_one]

namespace IsGenericMap

variable {ρ ρ'} {J : C ⥤ D} {J' : C' ⥤ D} {τ : J.obj X ⟶ J'.obj X'} (h : IsGenericMap ρ ρ' J J' τ) {c : ℝ}

include h

theorem le (l : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → B) (b : Matrix κ ι B), c + rank (solved ρ a b) ≤ len X + rank (solved ρ' a b)) :
    c ≤ rank τ := by
  refine (h.le_rank (𝟙 _) (𝟙 _) fun a b => ?_).trans (by simp)
  rw [Category.id_comp, Category.comp_id, rank_of_epi, len_cokernel]; linarith [l a b]

variable [Scales J 1] [Scales J' 1]

theorem isIso (e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι B), rank (mat ρ b) = rank (mat ρ' b)) : IsIso τ := by
  have l := e (1 : Matrix Unit Unit B)
  rw [show mat ρ 1 = 𝟙 _ by ext; simp [mat], show mat ρ' 1 = 𝟙 _ by ext; simp [mat]] at l
  replace l : len X = len X' := by simpa using l
  have := (rank_le_src τ).antisymm (h.le fun a b => by rw [len_obj J, one_mul, rank_solved, rank_solved, e, e])
  exact (isIso_iff_rank τ).2 ⟨this, by rw [this, len_obj J, len_obj J', l]⟩

omit h in
variable (B) in
def _root_.FormsAsCovers.Hall.HasSpectators : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] {ι : Type} [Finite ι] (b : ι → B),
  ∃ e : μ → μ → B, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∑ i, e i i = 1 ∧ ∀ k l i, b i * e k l = e k l * b i

theorem isIso_of_spectators (s : HasSpectators B) (e : ∀ b, rank (act ρ b) = rank (act ρ' b)) : IsIso τ := h.isIso fun {ι κ} _ _ b => by
  classical
  obtain ⟨u, mul, sum, c⟩ := s (Option (ι ⊕ κ)) fun x : κ × ι => b x.1 x.2
  rw [rank_mat_eq ρ mul sum (.trans .inl .some) (.trans .inr .some) b fun k l j i => c k l (j, i),
    rank_mat_eq ρ' mul sum (.trans .inl .some) (.trans .inr .some) b fun k l j i => c k l (j, i), e]

end IsGenericMap

end

end FormsAsCovers.Hall
