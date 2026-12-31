import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Limits Sh CochainComplex HomComplex
variable (R : Type) [CommRing R] {ι : Type} {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] [Category 𝒟] [Preadditive 𝒟] [Linear R 𝒟]
  [Category ℰ] [Preadditive ℰ] [Linear R ℰ]

scoped notation:80 f:81 " ◃ " z:80 => Cochain.comp (Cochain.ofHom f) z (zero_add _)
scoped notation:80 z:81 " ▹ " f:81 => Cochain.comp z (Cochain.ofHom f) (add_zero _)

structure Dg (Φ : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒟 ℤ) where
  map : ∀ {V W n}, Cochain V W n →ₗ[R] Cochain (Φ.obj V) (Φ.obj W) n
  map_δ : ∀ {V W n m} (z : Cochain V W n), n + 1 = m → map (δ n m z) = δ n m (map z)
  ofHom : ∀ {V W} (f : V ⟶ W), map (.ofHom f) = .ofHom (Φ.map f)
  pre : ∀ {U V W n} (f : U ⟶ V) (z : Cochain V W n), map (f ◃ z) = Φ.map f ◃ map z
  post : ∀ {U V W n} (z : Cochain U V n) (f : V ⟶ W), map (z ▹ f) = map z ▹ Φ.map f

variable {R} {Φ : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒟 ℤ} {Ψ : CochainComplex 𝒟 ℤ ⥤ CochainComplex ℰ ℤ}

def Dg.Nat (a : Dg R Φ) (T : ∀ V, Φ.obj V ⟶ Φ.obj V) : Prop := ∀ ⦃V W n⦄ (z : Cochain V W n), T V ◃ a.map z = a.map z ▹ T W

def Dg.comp (a : Dg R Φ) (b : Dg R Ψ) : Dg R (Φ ⋙ Ψ) where
  map := b.map ∘ₗ a.map
  map_δ z h := (congrArg b.map (a.map_δ z h)).trans (b.map_δ _ h)
  ofHom f := (congrArg b.map (a.ofHom f)).trans (b.ofHom _)
  pre f z := (congrArg b.map (a.pre f z)).trans (b.pre _ _)
  post z f := (congrArg b.map (a.post z f)).trans (b.post _ _)

theorem Dg.additive (a : Dg R Φ) : Φ.Additive := ⟨Cochain.ofHom_injective (by simp only [Cochain.ofHom_add, ← a.ofHom, map_add])⟩

theorem ofHom_smul {V W : CochainComplex 𝒞 ℤ} (r : R) (f : V ⟶ W) : Cochain.ofHom (r • f) = r • Cochain.ofHom f := by ext; simp

theorem Dg.linear (a : Dg R Φ) : Φ.Linear R := ⟨fun _ _ => Cochain.ofHom_injective (by simp only [ofHom_smul, ← a.ofHom, map_smul])⟩

def Dg.termwiseGradedAction (F : 𝒞 ⥤ 𝒟) [F.Additive] [F.Linear R] : Dg R (Sh.onComplexes F) where
  map := ⟨⟨(·.map F), by simp⟩, fun r z => Cochain.ext _ _ fun _ _ _ => F.map_smul r _⟩
  map_δ z _ := (δ_map _ _ z F).symm
  ofHom f := Cochain.map_ofHom _ _ f F
  pre f z := by simp
  post z f := by simp

theorem exists_gradedMapAction_tot (F : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [F.Additive] [F.Linear R] : ∃ a : Dg R (tot F), ∀ T : F ⟶ F, a.Nat (totMap T).app := by
  obtain ⟨m, hm⟩ : ∃ m : ∀ {V W n}, Cochain V W n → Cochain ((tot F).obj V) ((tot F).obj W) n, ∀ {V W n} (z : Cochain V W n) {a b i j a'} (_ : a + b = i)
      (k : a + n = a') (h : i + n = j), totOf F V a b i ≫ (m z).v i j h = (F.map (z.v a a' k)).f b ≫ totOf F W a' b j :=
    ⟨fun {V W n} z => .mk fun i j _ => totDesc F i fun a b => (F.map (z.v a _ rfl)).f b ≫ totOf F W (a + n) b j, by
      rintro V W n z a b i j _ e rfl h; exact totOf_desc e _⟩
  have hm' := fun {V W n} (z : Cochain V W n) {a b i j a'} (e : a + b = i) (k : a + n = a') (h : i + n = j) {Z} (g : _ ⟶ Z) => hm z e k h =≫ g
  simp only [Category.assoc] at hm'
  refine ⟨⟨⟨⟨m, fun x y => ?_⟩, fun r x => ?_⟩, fun {V W n n'} z hn => ?_, fun f => Cochain.ext₀ _ _ fun i => tot_ext fun a b e => by
    simp [hm _ e (add_zero a)], fun f z => ?_, fun z f => ?_⟩, fun T V W n z => ?_⟩ <;> refine Cochain.ext _ _ fun i j h => tot_ext fun a b e => ?_
  · simp [hm _ e rfl]
  · simp [hm _ e rfl]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hm _ e rfl, δ_v n n' hn _ _ _ _ (a + n) _ (by omega) rfl, δ_v n n' hn _ _ _ _ (i + n) _ (by omega) rfl, Preadditive.comp_add, hm' _ e rfl,
      totOf_d (a' := a + n') (by omega) (by omega) rfl (by omega), Linear.comp_units_smul, totOf_d_assoc e rfl rfl rfl]
    simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
    rw [hm (a' := a + n') z (by omega) (by omega), hm z (by omega) rfl]
    subst hn
    simp [Int.negOnePow_add, smul_smul, mul_comm]
    abel
  · simp [hm _ e rfl]
  · simp [hm _ e rfl, hm' _ e rfl]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, totOf_totMap_assoc,
      hm _ e rfl, hm' _ e rfl, totOf_totMap, ← HomologicalComplex.comp_f_assoc, T.naturality]

variable [HasBinaryBiproducts 𝒟] {A B C : CochainComplex 𝒟 ℤ} (u : A ⟶ A) (v : B ⟶ B) (w : C ⟶ C) {n m : ℤ}
open mappingCone

def coneCo (z : Cochain A B n) : Cochain (mappingCone u) (mappingCone v) n := .mk fun i j h =>
  n.negOnePow • (fst u).1.v i _ rfl ≫ z.v (i + 1) (j + 1) (by omega) ≫ (inl v).v _ j (by omega) + (snd u).v i i (add_zero i) ≫ z.v i j h ≫ (inr v).f j

theorem coneCo_comp {k} (z : Cochain A B n) (y : Cochain B C m) (h : n + m = k) : coneCo u w (z.comp y h) = (coneCo u v z).comp (coneCo v w y) h := by
  subst h
  ext i j h
  rw [Cochain.comp_v _ _ _ i (i + n) j rfl (by omega)]
  simp [coneCo, Cochain.comp_v z y rfl i (i + n) j rfl (by omega), Cochain.comp_v z y rfl (i + 1) (i + n + 1) (j + 1) (by omega) (by omega),
    Int.negOnePow_add, smul_smul, mul_comm]

theorem coneCo_ofHom (f : A ⟶ B) (h) : Cochain.ofHom (mappingCone.map u v f f h) = coneCo u v (.ofHom f) := by
  ext i
  simp [ext_from_iff u (i + 1) i rfl, coneCo, mappingCone.map]

theorem coneCo_δ (z : Cochain A B n) (c : u ◃ z = z ▹ v) (h : n + 1 = m) : coneCo u v (δ n m z) = δ n m (coneCo u v z) := by
  subst h
  ext i j h
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := Cochain.congr_v c (i + 1) (j + 1) (by omega)
  simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at this
  rw [δ_v n _ rfl _ i _ h j _ (by omega) rfl]
  simp [ext_from_iff u (i + 1) i rfl, ext_to_iff v (j + 1) _ rfl, coneCo, δ_v n _ rfl z i _ h j _ (by omega) rfl,
    δ_v n _ rfl z (i + 1) (j + 1 + 1) (by omega) (j + 1) _ (by omega) rfl, inl_v_d v (j + 1) j (j + 1 + 1) (by omega) (by omega),
    inl_v_d_assoc u (i + 1) i (i + 1 + 1) (by omega) (by omega), Int.negOnePow_succ, this, smul_smul]
  abel

abbrev under : Kos ι 𝒟 ⥤ CochainComplex 𝒟 ℤ := { obj := Kos.C, map := Subtype.val }

theorem exists_gradedMapAction_cone (Z : CochainComplex 𝒞 ℤ ⥤ Kos ι 𝒟) (k : ι) : (∃ a : Dg R (Z ⋙ under), ∀ i, a.Nat fun V => (Z.obj V).U i) →
    ∃ a : Dg R ((Z ⋙ Kos.cone k) ⋙ under), ∀ i, a.Nat fun V => ((Z ⋙ Kos.cone k).obj V).U i := by
  rintro ⟨a, h⟩
  have pre : ∀ {A B C : CochainComplex 𝒟 ℤ} (u v w) {n} (f : A ⟶ B) (z : Cochain B C n) (h),
    coneCo u w (f ◃ z) = mappingCone.map u v f f h ◃ coneCo v w z := fun u v w _ f z h => by rw [coneCo_ofHom, coneCo_comp]
  have post : ∀ {A B C : CochainComplex 𝒟 ℤ} (u v w) {n} (f : B ⟶ C) (z : Cochain A B n) (h),
    coneCo u w (z ▹ f) = coneCo u v z ▹ mappingCone.map v w f f h := fun u v w _ f z h => by rw [coneCo_ofHom, coneCo_comp]
  let L : ∀ {A B : CochainComplex 𝒟 ℤ} (u : A ⟶ A) (v : B ⟶ B) {n}, Cochain A B n →ₗ[R] Cochain (mappingCone u) (mappingCone v) n := fun u v n =>
    ⟨⟨coneCo u v, fun _ _ => by ext; simp [coneCo]; abel⟩, fun r _ => by ext; simp [coneCo, smul_comm r]⟩
  exact ⟨⟨fun {V W n} => L ((Z.obj V).U k) ((Z.obj W).U k) ∘ₗ a.map,
    fun z e => (congrArg (coneCo _ _) (a.map_δ z e)).trans (coneCo_δ _ _ _ (h k z) e),
    fun f => (congrArg (coneCo _ _) (a.ofHom f)).trans (coneCo_ofHom _ _ _ ((Z.map f).2 k)).symm,
    fun f z => (congrArg (coneCo _ _) (a.pre f z)).trans (pre _ _ _ _ _ ((Z.map f).2 k)),
    fun z f => (congrArg (coneCo _ _) (a.post z f)).trans (post _ _ _ _ _ ((Z.map f).2 k))⟩,
    fun i V W n z => (pre _ _ _ _ _ ((Z.obj V).comm k i)).symm.trans ((congrArg (coneCo _ _) (h i z)).trans (post _ _ _ _ _ ((Z.obj W).comm k i)))⟩

theorem nonempty_gradedMapAction_koszul [Fintype ι] (Z : CochainComplex 𝒞 ℤ ⥤ Kos ι 𝒟) (a : Dg R (Z ⋙ under)) (h : ∀ i, a.Nat fun V => (Z.obj V).U i) :
    Nonempty (Dg R (Z ⋙ kos)) := by
  suffices ∀ l, ∃ a : Dg R ((Z ⋙ Kos.cones l) ⋙ under), ∀ i, a.Nat fun V => ((Z ⋙ Kos.cones l).obj V).U i from ⟨(this Finset.univ.toList).choose⟩
  intro l
  induction l with
  | nil => exact ⟨a, h⟩
  | cons k l ih => exact exists_gradedMapAction_cone _ k ih
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
