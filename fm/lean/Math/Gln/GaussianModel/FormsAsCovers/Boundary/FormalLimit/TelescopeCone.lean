import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.Defs
import Gln.GaussianModel.Ramanujan.Stability.Milnor
import Gln.GaussianModel.Ramanujan.Module.Large.Sums

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open CochainComplex (mappingCone)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A : ℕ → D} [HasCoproduct A] {f : ∀ n, A n ⟶ A (n + 1)} {L W : D} {i : ∀ n, A n ⟶ L}

theorem isIso_of_constant (h : IsHocolim f i) (w : ∀ n, W ⟶ A n) (mono : ∀ n, Mono (w n)) (comm : ∀ n, w n ≫ f n = w (n + 1))
    (fac : ∀ n, ∃ p, p ≫ w (n + 1) = f n) : IsIso (w 0 ≫ i 0) := by
  choose p fac using fac
  have one (n) : w n ≫ p n = 𝟙 W := by rw [← cancel_mono (w (n + 1)), Category.assoc, fac, comm, Category.id_comp]
  have same (n) : w n ≫ i n = w 0 ≫ i 0 := by induction n with | zero => rfl | succ n e => rw [← comm, Category.assoc, h.comm, e]
  obtain ⟨v, e⟩ := h.desc p fun n => by rw [← fac, Category.assoc, one, Category.comp_id]
  have : Mono (hocolimMap f) := mono_of_mono_fac (h := 𝟙 _)
    (f := Sigma.desc fun n => Sigma.ι A n - p n ≫ ∑ k ∈ .range n, w (k + 1) ≫ Sigma.ι A (k + 1)) <| by
      ext n; simp [hocolimMap, ← fac, reassoc_of% one, Finset.sum_range_succ]
  have : Epi (Sigma.desc i) := Pretriangulated.Triangle.epi₂ _ h.choose_spec (Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ h.choose_spec this)
  refine ⟨v, by rw [Category.assoc, e, one], (cancel_epi (Sigma.desc i)).1 ?_⟩
  ext n; simp [reassoc_of% e, ← same (n + 1), reassoc_of% fac, h.comm]

end

theorem preserves_of_sum {J C D : Type*} [Category J] [Category C] [Category D] [Preadditive D] {F F₁ F₂ : C ⥤ D} (i₁ : F₁ ⟶ F) (i₂ : F₂ ⟶ F)
    (p₁ : F ⟶ F₁) (p₂ : F ⟶ F₂) (e : ∀ X, p₁.app X ≫ i₁.app X + p₂.app X ≫ i₂.app X = 𝟙 _) (_ : PreservesColimitsOfShape J F₁)
    (_ : PreservesColimitsOfShape J F₂) : PreservesColimitsOfShape J F := ⟨fun {K} => ⟨fun {c} h =>
  have a := isColimitOfPreserves F₁ h
  have b := isColimitOfPreserves F₂ h
  let u (s : Cocone (K ⋙ F)) : F₁.obj c.pt ⟶ s.pt := a.desc ((Cocone.precompose (K.whiskerLeft i₁)).obj s)
  let v (s : Cocone (K ⋙ F)) : F₂.obj c.pt ⟶ s.pt := b.desc ((Cocone.precompose (K.whiskerLeft i₂)).obj s)
  have fa (s j) : F₁.map (c.ι.app j) ≫ u s = i₁.app _ ≫ s.ι.app j := a.fac _ j
  have fb (s j) : F₂.map (c.ι.app j) ≫ v s = i₂.app _ ≫ s.ι.app j := b.fac _ j
  ⟨fun s => (p₁.app _ ≫ u s + p₂.app _ ≫ v s : F.obj c.pt ⟶ s.pt), fun s j => by simpa [fa, fb] using e (K.obj j) =≫ s.ι.app j, fun s (m : F.obj c.pt ⟶ s.pt) w => by
    have x : i₁.app _ ≫ m = u s := a.hom_ext fun j => (i₁.naturality_assoc _ m).trans ((_ ≫= w j).trans (fa s j).symm)
    have y : i₂.app _ ≫ m = v s := b.hom_ext fun j => (i₂.naturality_assoc _ m).trans ((_ ≫= w j).trans (fb s j).symm)
    simpa [x, y] using (e c.pt =≫ m).symm⟩⟩⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] (y : Form 𝒜)

abbrev twistOn (g : G) : CochainComplex (GrMod 𝒜 C) ℤ ⥤ CochainComplex (GrMod 𝒜 C) ℤ := (GrMod.twistF 𝒜 C g).mapHomologicalComplex _

abbrev timesOn (K : CochainComplex (GrMod 𝒜 C) ℤ) : K ⟶ (twistOn y.g).obj K := ((toTwistF 𝒜 C y.cen y.g).mapHomologicalComplex _).app K

theorem timesOn_comm {K L : CochainComplex (GrMod 𝒜 C) ℤ} (f : K ⟶ L) : timesOn y K ≫ (twistOn y.g).map f = f ≫ timesOn y L :=
  (((toTwistF 𝒜 C y.cen y.g).mapHomologicalComplex _).naturality f).symm

@[simps] def formConeFunctor : CochainComplex (GrMod 𝒜 C) ℤ ⥤ CochainComplex (GrMod 𝒜 C) ℤ where
  obj K := mappingCone (timesOn y K)
  map f := mappingCone.map _ _ _ _ (timesOn_comm y f)
  map_id _ := mappingCone.map_id _
  map_comp f g := mappingCone.map_comp _ _ _ _ _ (timesOn_comm y f) _ _ (timesOn_comm y g)

instance : (formConeFunctor (C := C) y).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun n => by simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]

theorem preservesColimits_formConeFunctor (R : Type) [Ring R] : PreservesColimitsOfShape (Discrete ℕ) (formConeFunctor (C := ModuleCat.{0} R) y) :=
  have : PreservesColimitsOfShape (Discrete ℕ) (GrMod.twistF 𝒜 (ModuleCat.{0} R) y.g) :=
    ⟨⟨fun h => ⟨GrMod.isColimit fun a => isColimitOfPreserves (GrMod.eval 𝒜 _ (a + y.g)) h⟩⟩⟩
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
    preserves_of_sum (F₁ := HomologicalComplex.eval _ _ (n + 1)) (F₂ := HomologicalComplex.eval _ _ n ⋙ GrMod.twistF 𝒜 _ y.g)
      ⟨fun K => (mappingCone.inl (timesOn y K)).v (n + 1) n (by omega), fun _ _ _ => by simp [mappingCone.map]⟩
      ⟨fun K => (mappingCone.inr (timesOn y K)).f n, fun _ _ _ => by simp [mappingCone.map]⟩
      ⟨fun K => (mappingCone.fst (timesOn y K)).1.v n (n + 1) rfl, fun _ _ _ => by simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]⟩
      ⟨fun K => (mappingCone.snd (timesOn y K)).v n n (add_zero n), fun _ _ _ => by simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]⟩
      (fun K => mappingCone.id_X (timesOn y K) n (n + 1) rfl) inferInstance inferInstance

theorem cone_comm {A A' : Type*} [Category A] [Abelian A] [Category A'] [Abelian A'] (F : A ⥤ A') [F.Additive] {K L K' L' : CochainComplex A ℤ}
    {f : K ⟶ L} {f' : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'} (w w') :
    (F.mapHomologicalComplex _).map (mappingCone.map f f' a b w) ≫ (mappingCone.mapHomologicalComplexIso f' F).hom =
      (mappingCone.mapHomologicalComplexIso f F).hom ≫ mappingCone.map _ _ ((F.mapHomologicalComplex _).map a) ((F.mapHomologicalComplex _).map b) w' := by
  ext n
  have x : (mappingCone.map f f' a b w).f n ≫ (mappingCone.fst f').1.v n (n + 1) rfl = (mappingCone.fst f).1.v n (n + 1) rfl ≫ a.f _ := by
    simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]
  have z : (mappingCone.map f f' a b w).f n ≫ (mappingCone.snd f').v n n (add_zero n) = (mappingCone.snd f).v n n (add_zero n) ≫ b.f _ := by
    simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]
  change F.map _ ≫ (mappingCone.mapHomologicalComplexXIso f' F n).hom = (mappingCone.mapHomologicalComplexXIso f F n).hom ≫ _
  simp only [mappingCone.mapHomologicalComplexXIso, mappingCone.mapHomologicalComplexXIso'_hom, Preadditive.comp_add, ← F.map_comp_assoc, x, z]
  simp [mappingCone.map]

def coneIso (F : C ⥤ C') [F.Additive] : formConeFunctor y ⋙ (GrMod.mapCoefficientsFunctor 𝒜 F).mapHomologicalComplex _ ≅ (GrMod.mapCoefficientsFunctor 𝒜 F).mapHomologicalComplex _ ⋙ formConeFunctor y :=
  NatIso.ofComponents (fun K => mappingCone.mapHomologicalComplexIso (timesOn y K) (GrMod.mapCoefficientsFunctor 𝒜 F)) fun f =>
    cone_comm _ (timesOn_comm y f) (timesOn_comm y (((GrMod.mapCoefficientsFunctor 𝒜 F).mapHomologicalComplex _).map f))

variable {R : Type} [Ring R] [BigLength R] {K : ℕ → GradedComplex 𝒜 R} (f : ∀ k, K k ⟶ K (k + 1))

def scopeMap : ∐ K ⟶ ∐ K := Sigma.desc fun n => Sigma.ι K n - f n ≫ Sigma.ι K (n + 1)

variable (𝔸) in
def scope : 𝔸.Large R := (𝔸.Q R).obj (mappingCone (scopeMap f))

theorem exists_hocolim (F : GradedComplex 𝒜 R ⥤ 𝔸.Large R) [F.Additive] [PreservesColimitsOfShape (Discrete ℕ) F] {L} {p : _ ⟶ L}
    (t : IsTri (F.map (scopeMap f)) p) {A : ℕ → 𝔸.Large R} {g : ∀ k, A k ⟶ A (k + 1)} (e : ∀ k, A k ≅ F.obj (K k))
    (comm : ∀ k, g k ≫ (e (k + 1)).hom = (e k).hom ≫ F.map (f k)) : ∃ i : ∀ k, A k ⟶ L, IsHocolim g i := by
  let s := Sigma.mapIso e ≪≫ asIso (sigmaComparison F K)
  have h (k) : Sigma.ι A k ≫ s.hom = (e k).hom ≫ F.map (Sigma.ι K k) := by simp [s]
  refine ⟨fun k => Sigma.ι A k ≫ s.hom ≫ p, t.of_iso s.symm s.symm (.refl _) ?_ ?_⟩
  · rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    ext k
    rw [reassoc_of% h, ← F.map_comp, scopeMap, Sigma.ι_comp_desc]
    simp [hocolimMap, h, reassoc_of% comm]
  · rw [Iso.symm_hom, Iso.eq_inv_comp]; ext k; simp

theorem scope_kills {b : Form 𝒜} (h : ∀ k, Kills b (𝟙 ((𝔸.Q R).obj (K k)))) : Kills (b * b) (𝟙 (scope 𝔸 f)) :=
  have ⟨_, t⟩ := exists_hocolim f (𝔸.Q R) (𝔸.isTri_cone _) (g := fun k => (𝔸.Q R).map (f k)) (fun _ => .refl _) (by simp)
  have k : Kills b (𝟙 (∐ fun k => (𝔸.Q R).obj (K k))) := kills_id.2 <| Sigma.hom_ext _ _ fun k => by rw [comp_times, kills_id.1 (h k), zero_comp, comp_zero]
  Mods.kills_ext (IsTri.isExt t).rot k ((kills_shift 1).2 k)

theorem scope_cone {A : ℕ → 𝔸.Large R} {g : ∀ k, A k ⟶ A (k + 1)} (e : ∀ k, A k ≅ (formConeFunctor y ⋙ 𝔸.Q R).obj (K k))
    (comm : ∀ k, g k ≫ (e (k + 1)).hom = (e k).hom ≫ (formConeFunctor y ⋙ 𝔸.Q R).map (f k)) : ∃ i : ∀ k, A k ⟶ on y (scope 𝔸 f), IsHocolim g i :=
  have := preservesColimits_formConeFunctor y R
  exists_hocolim f (formConeFunctor y ⋙ 𝔸.Q R) ((𝔸.isTri_cone _).comp_iso (timesSquare y (scopeMap f) (.refl (scope 𝔸 f))).inv) e comm

theorem scope_avoids (h : ∀ k, IsZero ((formConeFunctor y ⋙ 𝔸.Q R).obj (K k))) : Avoids y (scope 𝔸 f) :=
  have ⟨_, t⟩ := scope_cone y f (g := fun k => (formConeFunctor y ⋙ 𝔸.Q R).map (f k)) (fun _ => .refl _) fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  have z : IsZero (∐ fun k => (formConeFunctor y ⋙ 𝔸.Q R).obj (K k)) := (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun k => (h k).eq_of_src ..)
  avoids_iff.2 ((IsTri.isExt t).rot.isZero z (Functor.map_isZero _ z))

end FormsAsCovers.Boundary.Tower
