import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Pencil

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound

variable {V M D R : Type*} [Category V] [Abelian V] [Category M] [Abelian M] [Category D] [Abelian D] [Ring R] {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable [SemiLength M] {W X Y Z : M}

def rankMod (m : X ⟶ Z) (h : Y ⟶ Z) : ℝ := rank (h ≫ cokernel.π m)

theorem rankMod_eq_of_exact {S : ShortComplex M} (e : S.Exact) (h : Y ⟶ S.X₂) : rankMod S.f h = rank (h ≫ S.g) := by
  have := e.mono_cokernelDesc
  rw [rankMod, ← rank_comp_mono _ (cokernel.desc _ _ S.zero), Category.assoc, cokernel.π_desc]

theorem rank_biprod_desc (m : X ⟶ Z) (h : Y ⟶ Z) : rank (biprod.desc m h) = rank m + rankMod m h := by
  have z := cokernel.condition (biprod.desc m h)
  have a : m ≫ cokernel.π (biprod.desc m h) = 0 := by simpa [-cokernel.condition] using biprod.inl ≫= z
  have b : h ≫ cokernel.π (biprod.desc m h) = 0 := by simpa [-cokernel.condition] using biprod.inr ≫= z
  have := len_congr (X := cokernel (biprod.desc m h)) (Y := cokernel (h ≫ cokernel.π m))
    ⟨cokernel.desc _ (cokernel.π m ≫ cokernel.π _) (by ext; simp; rw [biprod.inr_desc_assoc, ← Category.assoc, cokernel.condition, comp_zero]),
      cokernel.desc _ (cokernel.desc _ _ a) (by simpa), by ext; simp, by ext; simp⟩
  simp only [len_cokernel] at this; rw [rankMod]; linarith

theorem rank_le_rankMod_add (m : X ⟶ Z) (h : Y ⟶ Z) (q : Z ⟶ W) : rank (h ≫ q) ≤ rankMod m h + rank (m ≫ q) := by
  have a := rank_frobenius biprod.inl (biprod.desc m h) q
  have b := rank_comp_le_right biprod.inr (biprod.desc m h ≫ q)
  simp only [biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, rank_biprod_desc] at a b; linarith

theorem rankMod_of_comp {m : X ⟶ Z} {h : Y ⟶ Z} (k : X ⟶ Y) (e : k ≫ h = m) : rankMod m h = rank h - rank m := by
  have : Epi (biprod.desc k (𝟙 Y)) := epi_of_epi_fac (biprod.inr_desc ..)
  have := rank_epi_comp (biprod.desc k (𝟙 Y)) h
  rw [show biprod.desc k (𝟙 Y) ≫ h = biprod.desc m h by ext <;> simp [e], rank_biprod_desc] at this; linarith

theorem rankMod_map (G : D ⥤ M) [G.Additive] [PreservesFiniteColimits G] {X Z : D} (m : X ⟶ Z) (h : Y ⟶ G.obj Z) :
    rankMod (G.map m) h = rank (h ≫ G.map (cokernel.π m)) := by
  rw [rankMod, ← rank_comp_mono _ (cokernelComparison m G), Category.assoc, π_comp_cokernelComparison]

theorem rankMod_comm (m : X ⟶ Z) (h : Y ⟶ Z) : rank m + rankMod m h = rank h + rankMod h m := by
  rw [← rank_biprod_desc, ← rank_biprod_desc, ← rank_epi_comp (biprod.braiding Y X).hom]; congr 1; ext <;> simp

theorem rank_le_rankMod {m : X ⟶ Z} {q : Z ⟶ W} (z : m ≫ q = 0) (h : Y ⟶ Z) : rank (h ≫ q) ≤ rankMod m h := by simpa [z] using rank_le_rankMod_add m h q

theorem rank_desc_split {e : Z ⟶ Z} {d : Y ⟶ Y} {m : X ⟶ Z} {h : Y ⟶ Z} (i : e ≫ e = e) (a : m ≫ e = m) (b : d ≫ h = h ≫ e) :
    rank (biprod.desc m h) = rank (biprod.desc m (h ≫ e)) + rank (h ≫ (𝟙 Z - e)) := by
  rw [← rank_epi_comp (biprod.snd (X := X)) (h ≫ _), ← rank_add_of_orthogonal (biprod.map (𝟙 _) d) (𝟙 Z - e)]
  · congr 1; ext <;> simp
  all_goals ext <;> simp [i, a, b, reassoc_of% b]

end

structure Action (R : Type*) [Ring R] (T : V ⥤ M) where
  ρ (X : V) : R →+* End (T.obj X)
  natural {X Y : V} (f : X ⟶ Y) (x : R) : act (ρ X) x ≫ T.map f = T.map f ≫ act (ρ Y) x

namespace Action

variable {T : V ⥤ M} [T.Additive] (a : Action R T) {X Y Z : V}

def tens : (X ⟶ Y) →+ R →+ (T.obj X ⟶ T.obj Y) := .mk' (fun f => .mk' (fun x => T.map f ≫ act (a.ρ Y) x) fun _ _ => by rw [map_add, Preadditive.comp_add])
  fun _ _ => AddMonoidHom.ext fun _ => (T.map_add =≫ _).trans (Preadditive.add_comp ..)

theorem tens_apply (f : X ⟶ Y) (x : R) : a.tens f x = T.map f ≫ act (a.ρ Y) x := rfl

@[reassoc (attr := simp)] theorem tens_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x y : R) : a.tens f x ≫ a.tens g y = a.tens (f ≫ g) (y * x) := by
  simp [tens_apply, reassoc_of% a.natural g x]

theorem tens_one (f : X ⟶ Y) : a.tens f 1 = T.map f := by simp [tens_apply]

theorem tens_id (x : R) : a.tens (𝟙 X) x = act (a.ρ X) x := by simp [tens_apply]

def mat (y : ι → R) (f : ι → (X ⟶ Y)) : T.obj X ⟶ T.obj Y := ∑ i, a.tens (f i) (y i)

def map (G : M ⥤ D) [G.Additive] : Action R (T ⋙ G) := ⟨fun X => mapAction (a.ρ X) G, fun f x => by simpa using G.congr_map (a.natural f x)⟩

theorem map_tens (G : M ⥤ D) [G.Additive] (f : X ⟶ Y) (x : R) : (a.map G).tens f x = G.map (a.tens f x) := (G.map_comp ..).symm

theorem map_mat (G : M ⥤ D) [G.Additive] (y : ι → R) (f : ι → (X ⟶ Y)) : (a.map G).mat y f = G.map (a.mat y f) := 
  (Finset.sum_congr rfl fun _ _ => a.map_tens ..).trans (G.map_sum ..).symm

def gain [SemiLength M] (e : R) (y : ι → R) (f : ι → (X ⟶ Z)) (u : Y ⟶ Z) : ℝ := rankMod (a.mat y f) (a.tens u e)

theorem gain_le [SemiLength M] {e e' : R} {y x : ι → R} {f : κ → R} (f' : κ → R) (hx : ∀ i, e' * x i = x i) (l : ∀ k, e' * f k = f k) (r : ∀ k, f k * e = f k)
    {A A' : Pencil ι V} {s : κ → A.Hom A'} (c : Pencil.Cut s 1) :
    a.gain e' x c.B'.map (c.u' 0).tgt - a.gain e y c.B.map (c.u 0).tgt ≤ rank (a.tens (𝟙 A'.tgt) e') - rank (biprod.desc (a.mat x A'.map) (a.mat f (s · |>.tgt))) +
      ∑ k, ∑ i, rank (a.tens (c.B.map i ≫ (c.t k).tgt) (f k * y i - x i * f' k)) := by
  let π := cokernel.π (a.mat x c.B'.map)
  have h₁ := rank_le_rankMod_add (biprod.desc (a.mat x A'.map) (a.mat f (s · |>.tgt))) (a.tens (𝟙 _) e') (a.tens (c.u' 0).tgt 1 ≫ π)
  have h₂ := rank_le_rankMod_add (a.mat y c.B.map) (a.tens (c.u 0).tgt e) (a.mat f (c.t · |>.tgt) ≫ π)
  have e₁ : a.mat x A'.map ≫ a.tens (c.u' 0).tgt 1 = a.tens (c.u' 0).src 1 ≫ a.mat x c.B'.map := by
    simp [mat, Preadditive.sum_comp, Preadditive.comp_sum, Pencil.Hom.comm]
  have e₂ : a.mat f (s · |>.tgt) ≫ a.tens (c.u' 0).tgt 1 = a.tens (c.u 0).tgt e ≫ a.mat f (c.t · |>.tgt) := by
    simp [mat, Preadditive.sum_comp, Preadditive.comp_sum, c.comm, r]
  have e₃ : a.mat y c.B.map ≫ a.mat f (c.t · |>.tgt) =
      (∑ k, ∑ i, a.tens (c.B.map i ≫ (c.t k).tgt) (f k * y i - x i * f' k)) + ∑ k, a.tens (c.t k).src (f' k) ≫ a.mat x c.B'.map := by
    rw [mat.eq_1 a f, Preadditive.comp_sum, ← Finset.sum_add_distrib]
    simp [mat, Preadditive.sum_comp, Preadditive.comp_sum, Pencil.Hom.comm]
  rw [rankMod_of_comp (biprod.desc (a.mat x A'.map) (a.mat f (s · |>.tgt))) (by ext <;> simp [mat, Preadditive.sum_comp, hx, l]),
    show biprod.desc (a.mat x A'.map) (a.mat f (s · |>.tgt)) ≫ a.tens (c.u' 0).tgt 1 ≫ π = biprod.snd ≫ a.tens (c.u 0).tgt e ≫ a.mat f (c.t · |>.tgt) ≫ π by
      ext <;> simp [reassoc_of% e₁, reassoc_of% e₂, π], rank_epi_comp biprod.snd, tens_comp_assoc, Category.id_comp, one_mul] at h₁
  rw [reassoc_of% e₃, Preadditive.add_comp, show (∑ k, a.tens (c.t k).src (f' k) ≫ a.mat x c.B'.map) ≫ π = 0 by simp [Preadditive.sum_comp, π], add_zero] at h₂
  have h₃ := (rank_comp_le_left (∑ k, ∑ i, a.tens (c.B.map i ≫ (c.t k).tgt) (f k * y i - x i * f' k)) π).trans
    ((rank_sum_le ..).trans (Finset.sum_le_sum fun _ _ => rank_sum_le ..))
  rw [gain, gain, rankMod]; linarith

end Action

end FormsAsCovers.Hall.Angles
