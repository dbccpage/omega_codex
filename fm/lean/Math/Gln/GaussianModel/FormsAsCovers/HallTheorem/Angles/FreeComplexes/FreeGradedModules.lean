import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.LaurentMonomials

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes MvPolynomial Signs

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)]
  {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] {W Y : C} {a b : G} {d : V → ℤ} {M N : GrMod (Deg ω) C}

abbrev Fr (ω : V → G) [GradedRing (Deg ω)] (a : G) : C ⥤ GrMod (Deg ω) C := (poly ω a).functor C

abbrev gen (ω : V → G) [GradedRing (Deg ω)] (a : G) (W : C) : W ⟶ ((Fr ω a).obj W).obj a := (poly ω a).ι W a 0

def lift (v : W ⟶ M.obj a) : (Fr ω a).obj W ⟶ M := (Fr ω a).map v ≫ (counit C a).app M

@[reassoc (attr := simp)] theorem gen_lift (v : W ⟶ M.obj a) : gen ω a W ≫ (lift v).app a = v :=
  (ι_map_assoc ..).trans ((_ ≫= unit_counit M).trans (Category.comp_id _))

theorem gen_act (m) : gen ω a W ≫ ((Fr ω a).obj W).act a b (monomial m 1) = (poly ω a).ι W b (expo m) :=
  (ι_act (has_poly.2 ⟨0, by simp⟩) m 1).trans (by simp)

theorem free_ext {f g : (Fr ω a).obj W ⟶ M} (h : gen ω a W ≫ f.app a = gen ω a W ≫ g.app a) : f = g :=
  GrMod.hom_ext fun b => Signs.hom_ext fun d k => by
    obtain ⟨m, rfl, -⟩ := has_poly.1 k
    rw [← gen_act, Category.assoc, Category.assoc, f.comm, g.comm, reassoc_of% h]

theorem lift_comp (v : W ⟶ M.obj a) (f : M ⟶ N) : lift v ≫ f = lift (v ≫ f.app a) :=
  free_ext ((gen_lift_assoc v _).trans (gen_lift _).symm)

theorem map_lift (f : Y ⟶ W) (v : W ⟶ M.obj a) : (Fr ω a).map f ≫ lift v = lift (f ≫ v) := ((Fr ω a).map_comp_assoc ..).symm

@[simp] theorem lift_zero : lift (0 : W ⟶ M.obj a) = 0 := by rw [lift, Functor.map_zero, zero_comp]

theorem lift_sum {ι : Type*} (s : Finset ι) (v : ι → (W ⟶ M.obj a)) : lift (∑ i ∈ s, v i) = ∑ i ∈ s, lift (v i) := by
  rw [lift, Functor.map_sum, Preadditive.sum_comp]; rfl

def timesFr (ω : V → G) [GradedRing (Deg ω)] (y : MvPolynomial V ℤ) (a b : G) : Fr (C := C) ω b ⟶ Fr ω a where
  app W := lift (gen ω a W ≫ ((Fr ω a).obj W).act a b y)
  naturality W Y f := by
    rw [map_lift, lift_comp, Category.assoc, ((Fr ω a).map f).comm]
    exact congrArg _ (ι_map_assoc ..).symm

class Height (ω : V → G) where
  ht : G →+ ℤ
  ht_eq (s) : ht (ω s) = 1

export Height (ht)

variable [Height ω]

namespace Signs

theorem Has.sum (h : (poly ω a).Has b d) : ∑ s, d s + ht ω a = ht ω b := by simp [← h.2, wt, Height.ht_eq]

theorem Has.nonneg (h : (poly ω a).Has b d) (s) : 0 ≤ d s := h.1.1 s (Finset.mem_univ _)

theorem Has.le (h : (poly ω a).Has b d) (s) : d s ≤ ht ω b - ht ω a := by
  linarith [h.sum, Finset.single_le_sum (fun s _ => h.nonneg s) (Finset.mem_univ s)]

theorem Has.eq_zero (h : (poly ω a).Has b d) (l : ht ω b ≤ ht ω a) : d = 0 :=
  funext fun s => le_antisymm (show _ ≤ (0 : ℤ) by linarith [h.le s]) (h.nonneg s)

theorem Has.eq (h : (poly ω a).Has b d) (l : ht ω b ≤ ht ω a) : a = b := by simpa [h.eq_zero l] using h.2

end Signs

abbrev Mon (ω : V → G) (a b : G) := {d // (poly ω a).Has b d}

instance : Fintype (Mon ω a b) := ((Set.finite_Icc (0 : V → ℤ) fun _ => ht ω b - ht ω a).subset (s := Set.Icc _ _)
  (t := {d | (poly ω a).Has b d}) fun _ h => ⟨Has.nonneg h, Has.le h⟩).fintype

instance : IsIso (gen ω a W) := by
  refine ⟨desc _ a fun _ => 𝟙 W, ι_desc (has_poly.2 ⟨0, by simp⟩) _, Signs.hom_ext fun d h => ?_⟩
  obtain rfl := h.eq_zero le_rfl
  simp [ι_desc_assoc h]

def coef (W : C) (d : Mon ω a b) : (poly ω a).part W b ⟶ W := desc _ b fun e => if e = d.1 then 𝟙 W else 0

@[reassoc] theorem ι_coef (d e : Mon ω a b) : ι _ W b d.1 ≫ coef W e = if d = e then 𝟙 W else 0 := by simp [coef, ι_desc d.2, Subtype.ext_iff]

theorem coef_total (W : C) : ∑ d : Mon ω a b, coef W d ≫ ι _ W b d.1 = 𝟙 ((poly ω a).part W b) :=
  Signs.hom_ext fun d h => by simp [Preadditive.comp_sum, ι_coef_assoc ⟨d, h⟩, ite_comp]

theorem coef_ext {f g : Y ⟶ (poly ω a).part W b} (h : ∀ d, f ≫ coef W d = g ≫ coef W d) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← coef_total]
  simp only [Preadditive.comp_sum, reassoc_of% h]

@[reassoc] theorem map_coef (f : W ⟶ Y) (d : Mon ω a b) : (poly ω a).map f b ≫ coef Y d = coef W d ≫ f :=
  Signs.hom_ext fun e h => by simp [ι_coef_assoc ⟨e, h⟩, ι_coef ⟨e, h⟩, ite_comp, comp_ite]

attribute [local instance] Abelian.hasFiniteBiproducts

def partIso (ω : V → G) [GradedRing (Deg ω)] [Height ω] (a b : G) (W : C) : (poly ω a).part W b ≅ ⨁ fun _ : Mon ω a b => W := (biproduct.isoCoproduct _).symm

theorem shortExact_free {S : ShortComplex C} (h : S.ShortExact) (a : G) : (S.map (Fr ω a)).ShortExact := by
  have := h.mono_f
  have := h.epi_g
  refine (GrMod.shortExact_iff _).2 fun b => ?_
  have m : Mono ((poly ω a).map S.f b) := ⟨fun u v e => coef_ext fun d => (cancel_mono S.f).1 (by simpa [map_coef] using e =≫ coef _ d)⟩
  refine .mk' ((ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A (x : A ⟶ (poly ω a).part S.X₂ b) (z : x ≫ (poly ω a).map S.g b = 0) => ?_) m
    (show Epi ((poly ω a).map S.g b) from ⟨fun u v e => Signs.hom_ext fun d _ => (cancel_epi S.g).1 (by simpa using ι _ _ b d ≫= e)⟩)
  choose y e using fun d => h.exact.lift' (x ≫ coef _ d) (by rw [Category.assoc, ← map_coef, reassoc_of% z, zero_comp])
  refine ⟨A, 𝟙 _, inferInstance, ∑ d, y d ≫ (poly ω a).ι S.X₁ b d.1, ?_⟩
  show 𝟙 A ≫ x = (∑ d, y d ≫ (poly ω a).ι S.X₁ b d.1) ≫ (poly ω a).map S.f b
  simp [Preadditive.sum_comp, reassoc_of% e, ← Preadditive.comp_sum, coef_total]

end FormsAsCovers.Hall.Angles.Free
