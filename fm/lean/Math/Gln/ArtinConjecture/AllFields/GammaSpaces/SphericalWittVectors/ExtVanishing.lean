import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.WeightOneCocycles
noncomputable section
open CategoryTheory Limits
namespace ArtinAllFields.GammaSpaceModel.Witt

open Abelian in
theorem ext_eq_zero_aux {C : Type*} [Category* C] [Abelian C] [HasExt C] (Y : C) (n : ℕ) : ∀ (X : C) (P : ℕ → C)
    (_ : ∀ n, Projective (P n)) (d : ∀ n, P (n + 1) ⟶ P n) (ε : P 0 ⟶ X) (_ : Epi ε) (w₀ : d 0 ≫ ε = 0) (w : ∀ n, d (n + 1) ≫ d n = 0),
    (ShortComplex.mk _ _ w₀).Exact → (∀ n, (ShortComplex.mk _ _ (w n)).Exact) →
    (∀ c : P (n + 1) ⟶ Y, d (n + 1) ≫ c = 0 → ∃ b, d n ≫ b = c) → ∀ x : Ext X Y (n + 1), x = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro X P _ d ε _ w₀ w e₀ e H x
  have hS : (ShortComplex.mk _ _ (kernel.condition ε)).ShortExact := { exact := ShortComplex.exact_kernel ε }
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _) (add_comm 1 n)
  have ep : Epi (kernel.lift ε _ w₀) := e₀.epi_kernelLift
  have w₁ : d 1 ≫ kernel.lift ε _ w₀ = 0 := by ext; simp [w 0]
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨b, hb⟩ := H (kernel.lift ε _ w₀ ≫ f) (by simp [reassoc_of% w₁])
    obtain rfl : f = kernel.ι ε ≫ b := by rw [← cancel_epi (kernel.lift ε _ w₀), ← hb]; simp
    rw [← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc _
  | succ n =>
    have e₁ : (ShortComplex.mk _ _ w₁).Exact := by
      let φ : ShortComplex.mk _ _ w₁ ⟶ ShortComplex.mk _ _ (w 0) := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι ε }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (e 0)
    rw [ih n n.lt_succ_self (kernel ε) (fun n => P (n + 1)) inferInstance (fun n => d (n + 1)) _ ep w₁ (fun n => w (n + 1)) e₁
      (fun n => e (n + 1)) H y, Ext.comp_zero]

theorem exact_of_app {k 𝒟 : Type} [CommRing k] [SmallCategory 𝒟] (S : ShortComplex (𝒟 ⥤ ModuleCat.{0} k))
    (h : ∀ X, Function.Exact (S.f.app X) (S.g.app X)) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  refine Functor.isZero _ fun X => IsZero.of_iso ?_ (S.mapHomologyIso ((evaluation _ _).obj X)).symm
  rw [← ShortComplex.exact_iff_isZero_homology, ShortComplex.moduleCat_exact_iff]
  exact fun x => (h X x).1

variable {p : ℕ} [hp : Fact p.Prime] {𝒯 : Type*} [Category.{0} 𝒯] {T : 𝒯 ⥤ ModuleCat.{0} (ZMod p)} {F : 𝒯}
  {M O : Type} [CommMonoid M] [CommRing O] [Algebra (ZMod p) O]

variable (T F M O) in
structure FreePair {𝒟 : Type*} [Category.{0} 𝒟] (U : 𝒟 ⥤ 𝒯) (P A : 𝒟) where
  S : FreeRing T F (U.obj A) M O
  sub : ∀ w, ∃ f, U.map f = S.sub w
  mul : ∀ m, ∃ f, U.map f = S.mul m
  η : F ⟶ U.obj P
  univ : ∀ X, Function.Bijective fun f : P ⟶ X => η ≫ U.map f
  ι : P ⟶ A
  η_ι : η ≫ U.map ι = S.η
  π : U.obj A ⟶ U.obj P
  ι_π : U.map ι ≫ π = 𝟙 _
  sub_π : ∀ g : P ⟶ P, S.sub ((η ≫ U.map g) ≫ U.map ι) ≫ π = π ≫ U.map g

variable {𝒟 : Type} [SmallCategory 𝒟]

def FreePair.comap {𝒟' : Type*} [Category.{0} 𝒟'] {U : 𝒟' ⥤ 𝒯} (G : 𝒟 ⥤ 𝒟') (hG : G.FullyFaithful) {P A : 𝒟}
    (h : FreePair T F M O U (G.obj P) (G.obj A)) : FreePair T F M O (G ⋙ U) P A where
  S := h.S
  sub w := hG.map_surjective.exists.1 (h.sub w)
  mul w := hG.map_surjective.exists.1 (h.mul w)
  η := h.η
  univ X := (h.univ (G.obj X)).comp (hG.map_bijective P X)
  ι := hG.preimage h.ι
  η_ι := by simpa using h.η_ι
  π := h.π
  ι_π := by simpa using h.ι_π
  sub_π g := by simpa using h.sub_π (G.map g)

section
variable (k : Type) [CommRing k] (F) (U : 𝒟 ⥤ 𝒯) (B : Type)

abbrev frF : 𝒟 ⥤ ModuleCat.{0} k where
  obj X := .of k (Fr k B (F ⟶ U.obj X))
  map f := ModuleCat.ofHom (fmap (U.map f))
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by simp

variable {k F U B} {P : 𝒟} {η : F ⟶ U.obj P} (univ : ∀ X, Function.Bijective fun f : P ⟶ X => η ≫ U.map f) {G : 𝒟 ⥤ ModuleCat.{0} k}

theorem app_fmap (a : frF F k U B ⟶ G) {X Y} (f : X ⟶ Y) (x : Fr k B (F ⟶ U.obj X)) :
    a.app Y (fmap (U.map f) x) = G.map f (a.app X x) := by
  have := ConcreteCategory.congr_hom (a.naturality f) x
  exact this

include univ

theorem freeFunctor_hom_ext {a b : frF F k U B ⟶ G} (h : ∀ i, a.app P (gen k i η) = b.app P (gen k i η)) : a = b := by
  refine NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ fun x => ?_)
  induction x using Fr.ind with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | gen c i v =>
    obtain ⟨f, rfl⟩ := (univ X).2 v
    simp only [map_smul, ← fmap_gen]
    rw [app_fmap a f, app_fmap b f, h]

theorem freeFunctor_exists_hom (g : B → G.obj P) : ∃ a : frF F k U B ⟶ G, ∀ i, a.app P (gen k i η) = g i := by
  obtain ⟨s, hs⟩ : ∃ s : ∀ X, (F ⟶ U.obj X) → (P ⟶ X), ∀ X f, s X (η ≫ U.map f) = f :=
    ⟨fun X => (Equiv.ofBijective _ (univ X)).symm, fun X => (Equiv.ofBijective _ (univ X)).symm_apply_apply⟩
  refine ⟨⟨fun X => ModuleCat.ofHom (ev k fun i v => G.map (s X v) (g i)), fun X Y f => ConcreteCategory.hom_ext _ _ fun x => ?_⟩, fun i => ?_⟩
  · induction x using Fr.ind with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | gen c i v =>
      obtain ⟨f', rfl⟩ := (univ X).2 v
      have := hs _ (f' ≫ f)
      rw [U.map_comp] at this
      simp [hs, this]
  · simp [show s P η = 𝟙 P by simpa using hs P (𝟙 P)]

theorem freeFunctor_projective : Projective (frF F k U B) := ⟨fun {E X} f e _ => by
  choose g hg using fun i => (ModuleCat.epi_iff_surjective (e.app P)).1 inferInstance (f.app P (gen k i η))
  obtain ⟨a, ha⟩ := freeFunctor_exists_hom univ g
  exact ⟨a, freeFunctor_hom_ext univ fun i => (congrArg (e.app P) (ha i)).trans (hg i)⟩⟩
end

theorem FreePair.ext_eq_zero [HasExt (𝒟 ⥤ ModuleCat.{0} (ZMod p))] {U : 𝒟 ⥤ 𝒯} {P A : 𝒟} (H : FreePair T F M O U P A) (R : Res F T)
    (n : ℕ) : ∀ x : Abelian.Ext (U ⋙ T) (U ⋙ T) (n + 1), x = 0 := by
  let d (n) : frF F (ZMod p) U (R.B (n + 1)) ⟶ frF F (ZMod p) U (R.B n) :=
    ⟨fun X => ModuleCat.ofHom (R.d n _), fun X Y f => ConcreteCategory.hom_ext _ _ (R.d_nat n _)⟩
  let ε : frF F (ZMod p) U (R.B 0) ⟶ U ⋙ T := ⟨fun X => ModuleCat.ofHom (R.ε _), fun X Y f => ConcreteCategory.hom_ext _ _ (R.ε_nat _)⟩
  have ep (X) : Epi (ε.app X) := (ModuleCat.epi_iff_surjective _).2 (R.surj _)
  refine ext_eq_zero_aux _ n _ (fun n => frF F (ZMod p) U (R.B n)) (fun _ => freeFunctor_projective H.univ) d ε (NatTrans.epi_of_epi_app _)
    (NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ (R.exact₀ _).apply_apply_eq_zero))
    (fun n => NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ (R.exact n _).apply_apply_eq_zero))
    (exact_of_app _ fun X => R.exact₀ _) (fun n => exact_of_app _ fun X => R.exact n _) fun c hc => ?_
  let c' (X) : Fr (ZMod p) (R.B (n + 1)) (F ⟶ U.obj X) →ₗ[ZMod p] T.obj (U.obj X) := (c.app X).hom
  have nat {X Y} (f : X ⟶ Y) (x) : c' Y (fmap (U.map f) x) = T.map (U.map f) (c' X x) := app_fmap c f x
  obtain ⟨h, eq, hh⟩ := H.S.exists_homotopy R n (c' A) (fun m x => by obtain ⟨f, hf⟩ := H.mul m; rw [← hf, nat])
    (ConcreteCategory.congr_hom (congr_app hc A))
  obtain ⟨b, hb⟩ := freeFunctor_exists_hom (G := U ⋙ T) H.univ fun i : R.B n => T.map H.π (c' A (h (gen _ i H.S.η)))
  let b' : Fr (ZMod p) (R.B n) (F ⟶ U.obj P) →ₗ[ZMod p] T.obj (U.obj P) := (b.app P).hom
  have nat' (f : P ⟶ P) (x) : b' (fmap (U.map f) x) = T.map (U.map f) (b' x) := app_fmap b f x
  have hb (i) : b' (gen _ i H.η) = T.map H.π (c' A (h (gen _ i H.S.η))) := hb i
  have TT {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (x) : T.map g (T.map f x) = T.map (f ≫ g) x := by simp
  have key (x) : b' x = T.map H.π (c' A (h (fmap (U.map H.ι) x))) := by
    induction x using Fr.ind with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | gen r i v =>
      obtain ⟨g, rfl⟩ := (H.univ P).2 v
      obtain ⟨f, hf⟩ := H.sub ((H.η ≫ U.map g) ≫ U.map H.ι)
      simp only [map_smul]
      rw [fmap_gen, ← fmap_gen (U.map g), nat', hb, TT, ← H.sub_π, ← TT, ← hf, ← nat, hf, ← eq, fmap_gen, H.S.η_sub]
  refine ⟨b, freeFunctor_hom_ext H.univ fun i => ?_⟩
  show b' (R.d n _ (gen _ i H.η)) = c' P (gen _ i H.η)
  rw [key, ← R.d_nat, hh, nat, TT, H.ι_π, T.map_id]; rfl

end ArtinAllFields.GammaSpaceModel.Witt
