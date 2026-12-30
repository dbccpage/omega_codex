import Gln.GaussianModel.Ramanujan.Stability.Mass
import Gln.GaussianModel.Ramanujan.Stability.Heart
import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

noncomputable section

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {A B C X : D}

variable (D) in
structure RankFn where
  r {A B : D} : (A ⟶ B) → ℝ
  zero (A B : D) : r (0 : A ⟶ B) = 0
  left {A B C : D} (f : A ⟶ B) (g : B ⟶ C) : r (f ≫ g) ≤ r f
  right {A B C : D} (f : A ⟶ B) (g : B ⟶ C) : r (f ≫ g) ≤ r g
  add_le {A B : D} (f g : A ⟶ B) : r (f + g) ≤ r f + r g
  frobenius {A B C E : D} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E) : r (f ≫ g) + r (g ≫ h) ≤ r g + r (f ≫ g ≫ h)
  exact' {A B C : D} {f : A ⟶ B} {g : B ⟶ C} : IsTri f g → r f + r g = r (𝟙 B)

namespace RankFn

attribute [simp] zero

variable (F : RankFn D) {f : A ⟶ B} {g : B ⟶ C}

def dim (A : D) : ℝ := F.r (𝟙 A)

@[simp] theorem r_id (A : D) : F.r (𝟙 A) = F.dim A := rfl

theorem exact (t : IsTri f g) : F.r f + F.r g = F.dim B := F.exact' t

@[simp] theorem nonneg (f : A ⟶ B) : 0 ≤ F.r f := by simpa using F.left f (0 : B ⟶ B)

@[simp] theorem dim_nonneg (A : D) : 0 ≤ F.dim A := F.nonneg _

theorem le_src (f : A ⟶ B) : F.r f ≤ F.dim A := by simpa using F.left (𝟙 A) f

theorem le_tgt (f : A ⟶ B) : F.r f ≤ F.dim B := by simpa using F.right f (𝟙 B)

theorem sylvester (f : A ⟶ B) (g : B ⟶ C) : F.r f + F.r g ≤ F.dim B + F.r (f ≫ g) := by simpa using F.frobenius f (𝟙 B) g

theorem comp_inj (f : A ⟶ B) (h : F.r g = F.dim B) : F.r (f ≫ g) = F.r f := by linarith [F.sylvester f g, F.left f g]

theorem onto_comp (h : F.r f = F.dim B) (g : B ⟶ C) : F.r (f ≫ g) = F.r g := by linarith [F.sylvester f g, F.right f g]

theorem inj (t : IsTri f g) (h : F.dim A = 0) : F.r g = F.dim B := by linarith [F.exact t, F.le_src f, F.nonneg f]

theorem onto (t : IsTri f g) (h : F.dim C = 0) : F.r f = F.dim B := by linarith [F.exact t, F.le_tgt g, F.nonneg g]

theorem inj' (t : IsTri f g) (h : F.dim (C⟦(-1 : ℤ)⟧) = 0) : F.r f = F.dim A := F.inj t.inv.choose_spec h

theorem onto' (t : IsTri f g) (h : F.dim (A⟦(1 : ℤ)⟧) = 0) : F.r g = F.dim C := F.onto t.rot.choose_spec h

@[simp] theorem iso_comp (f : A ⟶ B) [IsIso f] (g : B ⟶ C) : F.r (f ≫ g) = F.r g :=
  (F.right ..).antisymm (by simpa using F.right (inv f) (f ≫ g))

@[simp] theorem comp_iso (f : A ⟶ B) (g : B ⟶ C) [IsIso g] : F.r (f ≫ g) = F.r f :=
  (F.left ..).antisymm (by simpa using F.left (f ≫ g) (inv g))

theorem dim_iso (e : A ≅ B) : F.dim A = F.dim B := by
  rw [dim, dim, ← F.comp_iso (𝟙 A) e.hom, ← F.iso_comp e.hom (𝟙 B), Category.id_comp, Category.comp_id]

theorem dim_zero (h : IsZero A) : F.dim A = 0 := by rw [dim, h.eq_of_src (𝟙 A) 0, F.zero]

@[simp] theorem neg (f : A ⟶ B) : F.r (-f) = F.r f :=
  le_antisymm (by simpa using F.left f (-𝟙 B)) (by simpa using F.left (-f) (-𝟙 B))

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) : F.r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, F.r (f i) :=
  Finset.le_sum_of_subadditive _ (F.zero A B).le F.add_le s f

theorem dim_le (t : IsExt A B C) : F.dim B ≤ F.dim A + F.dim C := by
  obtain ⟨f, g, t⟩ := t
  linarith [F.exact t, F.le_src f, F.le_tgt g]

theorem dim_biprod (A B : D) : F.dim (A ⊞ B) = F.dim A + F.dim B := by
  refine (F.dim_le (.biprod A B)).antisymm ?_
  rw [← F.exact (.biprod A B)]
  exact add_le_add (by simpa using F.left (biprod.inl : A ⟶ A ⊞ B) biprod.fst) (by simpa using F.right biprod.inr (biprod.snd : A ⊞ B ⟶ B))

theorem dim_biproduct_le {ι : Type} [Fintype ι] (A : ι → D) : F.dim (⨁ A) ≤ ∑ i, F.dim (A i) := by
  rw [dim, ← biproduct.total]
  exact (F.sum_le ..).trans (Finset.sum_le_sum fun i _ => (F.left ..).trans (F.le_tgt _))

def comap (U : D' ⥤ D) [U.CommShift ℤ] [U.IsTriangulated] : RankFn D' where
  r f := F.r (U.map f)
  zero := by simp
  left _ _ := by simpa using F.left ..
  right _ _ := by simpa using F.right ..
  add_le _ _ := by simpa using F.add_le ..
  frobenius _ _ _ := by simpa using F.frobenius ..
  exact' t := by simpa using F.exact (t.map U)

@[simp] theorem comap_r (U : D' ⥤ D) [U.CommShift ℤ] [U.IsTriangulated] {A B : D'} (f : A ⟶ B) : (F.comap U).r f = F.r (U.map f) := rfl

@[simp] theorem comap_dim (U : D' ⥤ D) [U.CommShift ℤ] [U.IsTriangulated] (A : D') : (F.comap U).dim A = F.dim (U.obj A) :=
  congrArg F.r (U.map_id A)

end RankFn

variable [IsTriangulated D] (σ : Stability D) (θ : ℝ)

def Centred := σ.Heart (θ - π / 2)

instance : Category (Centred σ θ) := inferInstanceAs (Category (σ.Heart _))
instance : Abelian (Centred σ θ) := inferInstanceAs (Abelian (σ.Heart _))

private theorem between (X : Centred σ θ) : σ.Between (θ - π / 2) (θ + π / 2) X.obj := Between.mono X.2

instance : SemiLength (Centred σ θ) where
  len X := σ.rk θ X.obj
  len_nonneg _ := by simp
  len_add S h := by
    simp only [σ.rk_eq_proj (between σ θ _)]
    exact σ.proj_additive θ ((Heart.shortExact_iff (S := S)).1 h).isExt

def cohomology : D ⥤ Centred σ θ := (σ.heart (θ - π / 2)).lift (σ.sliceFunctor (θ - π / 2) (θ - π / 2 + π)) (σ.between_slice _ _)

instance : (cohomology σ θ).Additive := ⟨ObjectProperty.hom_ext _ (σ.sliceFunctor _ _).map_add⟩

theorem len_cohomology (A : D) : len ((cohomology σ θ).obj A) = σ.rk θ A := (σ.rk_hi _).trans (σ.rk_lo _)

private theorem right_exact {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (a : σ.below (θ - π / 2 + π) A) (b : σ.below (θ - π / 2 + π) B) :
    σ.rk θ B ≤ rank ((cohomology σ θ).map f) + σ.rk θ C := by
  have := isIso_loι.2 a; have := isIso_loι.2 b
  have l := len_cokernel ((cohomology σ θ).map f)
  have z := cokernel.condition ((cohomology σ θ).map f)
  have e : rank (cokernel.π ((cohomology σ θ).map f)) = len (cokernel ((cohomology σ θ).map f)) := by
    simpa using rank_epi_comp (cokernel.π ((cohomology σ θ).map f)) (𝟙 _)
  generalize cokernel.π ((cohomology σ θ).map f) = p at z e
  generalize cokernel ((cohomology σ θ).map f) = Z at l p z e
  obtain ⟨w, hw⟩ : ∃ w : σ.slice (θ - π / 2) (θ - π / 2 + π) B ⟶ Z.obj, p.hom = w := ⟨_, rfl⟩
  replace z : σ.hiMap _ (σ.loMap _ f) ≫ w = 0 := hw ▸ congrArg (·.hom) z
  obtain ⟨v, k⟩ := t.desc (inv (σ.loι _ B) ≫ σ.hiπ _ _ ≫ w) <| by
    rw [← cancel_epi (σ.loι (θ - π / 2 + π) A), ← loMap_ι_assoc, IsIso.hom_inv_id_assoc, ← π_hiMap_assoc, z]; simp
  let u : (cohomology σ θ).obj C ⟶ Z := ObjectProperty.homMk (Z.2.1.desc (σ.loι _ _ ≫ v))
  have : (cohomology σ θ).map g ≫ u = p := by
    refine ObjectProperty.hom_ext _ (Eq.trans ?_ hw.symm)
    change σ.hiMap _ (σ.loMap _ g) ≫ Z.2.1.desc (σ.loι _ _ ≫ v) = w
    exact Z.2.1.hom_ext (by simp [k])
  have := this ▸ (rank_comp_le_right _ u).trans (rank_le_src u)
  rw [len_cohomology] at l this; linarith

private theorem le_add {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) : σ.rk θ B ≤ rank ((cohomology σ θ).map f) + rank ((cohomology σ θ).map g) := by
  obtain ⟨K, I, k, p, i, s, a, e, l⟩ : ∃ (K I : D) (k : K ⟶ σ.slice (θ - π / 2) (θ - π / 2 + π) B) (p : _ ⟶ I) (i : I ⟶ _), IsTri k p ∧
      σ.below (θ - π / 2 + π) K ∧ p ≫ i = σ.hiMap _ (σ.loMap _ g) ∧ σ.rk θ I = rank ((cohomology σ θ).map g) :=
    let u : (_ : σ.Heart _) ⟶ _ := ((σ.heart (θ - π / 2)).lift (σ.sliceFunctor (θ - π / 2) (θ - π / 2 + π)) (σ.between_slice _ _)).map g
    ⟨_, _, _, _, (image.ι u).hom, Heart.isTri_toImage u, (kernel u).2.2, congrArg (·.hom) (image.fac u), rfl⟩
  obtain ⟨N, n, s'⟩ := IsTri.cocone (σ.hiπ _ _ ≫ p)
  obtain ⟨_, _, o, -⟩ := (σ.isTri _ _).octahedral_cocone s s'
  have b : σ.below (θ - π / 2 + π) N := o.isExt.below₂ (σ.below_lo ..).mono a
  obtain ⟨v, hv⟩ := (σ.isTri (θ - π / 2) _).lift (n ≫ σ.loMap _ g) (by
    rw [Category.assoc, ← π_hiMap, ← e]; simpa using s'.zero_assoc i)
  obtain ⟨M, m, s''⟩ := IsTri.cocone v
  obtain ⟨w, hw⟩ := t.lift (m ≫ n ≫ σ.loι _ _) (by
    rw [Category.assoc, Category.assoc, ← loMap_ι, ← reassoc_of% hv, s''.zero_assoc, zero_comp])
  have h₁ := right_exact σ θ s' b (σ.below_lo ..)
  have h₂ := right_exact σ θ s'' (s''.isExt.below₁ b (σ.below_lo ..)) b
  rw [σ.rk_lo _ (by angles)] at h₁
  rw [σ.rk_of_below (σ.below_lo (θ - π / 2) _)] at h₂
  have : IsIso ((cohomology σ θ).map (σ.loι (θ - π / 2 + π) B)) := by
    have e : σ.loMap (θ - π / 2 + π) (σ.loι (θ - π / 2 + π) B) = σ.loι _ _ := (σ.below_lo ..).hom_ext (by simp)
    have : IsIso (σ.loMap (θ - π / 2 + π) (σ.loι (θ - π / 2 + π) B)) := e ▸ isIso_loι.2 (σ.below_lo ..)
    exact (ObjectProperty.isoMk (σ.heart (θ - π / 2)) (X := (cohomology σ θ).obj _) (Y := (cohomology σ θ).obj B)
      ((σ.hiFunctor (θ - π / 2)).mapIso (asIso (σ.loMap (θ - π / 2 + π) (σ.loι (θ - π / 2 + π) B))))).isIso_hom
  have h₃ := rank_comp_le_right ((cohomology σ θ).map w) ((cohomology σ θ).map f)
  rw [← Functor.map_comp, hw, ← Category.assoc, Functor.map_comp, rank_comp_mono, Functor.map_comp] at h₃
  have h₄ := rank_sylvester ((cohomology σ θ).map m) ((cohomology σ θ).map n)
  rw [len_cohomology] at h₄; linarith

def _root_.RamanujanBound.Stability.rankFn : RankFn D where
  r f := rank ((cohomology σ θ).map f)
  zero := by simp
  left _ _ := by simpa using rank_comp_le_left ..
  right _ _ := by simpa using rank_comp_le_right ..
  add_le _ _ := by simpa using rank_add_le ..
  frobenius f g h := by
    simp only [Functor.map_comp]; linarith [rank_frobenius ((cohomology σ θ).map f) ((cohomology σ θ).map g) ((cohomology σ θ).map h)]
  exact' {A B C f g} t := by
    have := rank_sylvester ((cohomology σ θ).map f) ((cohomology σ θ).map g)
    simp [← Functor.map_comp, t.zero, len_cohomology] at this ⊢
    linarith [le_add σ θ t]

@[simp] theorem dim_rankFn (A : D) : (σ.rankFn θ).dim A = σ.rk θ A := by
  change rank ((cohomology σ θ).map (𝟙 A)) = _
  simp [len_cohomology]

variable {σ θ} {f : A ⟶ B} {g : B ⟶ C} {a : ℝ}

theorem rank_of_above (t : IsTri f g) (h : σ.above a C) (l : θ - π / 2 ≤ a := by angles) : (σ.rankFn θ).r f = (σ.rankFn θ).dim A :=
  RankFn.inj' _ t (by rw [dim_rankFn]; exact σ.rk_of_above (h.shift (θ := θ + π / 2) _))

theorem rank_of_above' (t : IsTri f g) (h : σ.above a A) (l : θ + π / 2 ≤ a := by angles) : (σ.rankFn θ).r g = (σ.rankFn θ).dim B :=
  RankFn.inj _ t (by rw [dim_rankFn]; exact σ.rk_of_above h)

theorem rank_of_below (t : IsTri f g) (h : σ.below a C) (l : a ≤ θ - π / 2 := by angles) : (σ.rankFn θ).r f = (σ.rankFn θ).dim B :=
  RankFn.onto _ t (by rw [dim_rankFn]; exact σ.rk_of_below h)

theorem rank_of_below' (t : IsTri f g) (h : σ.below a A) (l : a ≤ θ + π / 2 := by angles) : (σ.rankFn θ).r g = (σ.rankFn θ).dim C :=
  RankFn.onto' _ t (by rw [dim_rankFn]; exact σ.rk_of_below (h.shift (θ := θ - π / 2) _))

end FormsAsCovers.Hall.Angles
