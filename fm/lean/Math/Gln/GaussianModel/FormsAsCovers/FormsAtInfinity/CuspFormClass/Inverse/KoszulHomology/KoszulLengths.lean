import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.ConesCommute
import Gln.GaussianModel.AllRanks.Complexes.ProjectiveCone

noncomputable section

namespace FormsAsCovers.Infinity.True.Inverse.Down

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Function HomologicalComplex
open CochainComplex (mappingCone)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

section

open CochainComplex

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {K L M K' L' M' : CochainComplex C ℤ}

def coneIso {f : K ⟶ L} {f' : K' ⟶ L'} (e : K ≅ K') (e' : L ≅ L') (w : f ≫ e'.hom = e.hom ≫ f') : mappingCone f ≅ mappingCone f' where
  hom := mappingCone.map _ _ e.hom e'.hom w
  inv := mappingCone.map _ _ e.inv e'.inv (by rw [Iso.eq_inv_comp, ← reassoc_of% w]; simp)
  hom_inv_id := by simp [← mappingCone.map_comp, mappingCone.map_id]
  inv_hom_id := by simp [← mappingCone.map_comp, mappingCone.map_id]

def Tri (K L M : CochainComplex C ℤ) : Prop := ∃ f : K ⟶ L, Nonempty (M ≅ mappingCone f)

theorem tri_cone (f : K ⟶ L) : Tri K L (mappingCone f) := ⟨f, ⟨.refl _⟩⟩

theorem Tri.map (T : C ⥤ D) [T.Additive] : Tri K L M → Tri ((T.mapHomologicalComplex _).obj K) ((T.mapHomologicalComplex _).obj L) ((T.mapHomologicalComplex _).obj M)
  | ⟨f, ⟨e⟩⟩ => ⟨_, ⟨Functor.mapIso _ e ≪≫ mappingCone.mapHomologicalComplexIso f T⟩⟩

theorem cone_exact (f : K ⟶ L) (j : ℤ) : ∃ (g : L.homology j ⟶ (mappingCone f).homology j) (δ : _ ⟶ K.homology (j + 1)) (u v w : _),
    (ShortComplex.mk (homologyMap f j) g u).Exact ∧ (ShortComplex.mk g δ v).Exact ∧ (ShortComplex.mk δ (homologyMap f (j + 1)) w).Exact :=
  have t := DerivedCategory.mappingCone_triangle_distinguished f
  ⟨_, _, _, _, _, homologyMap_exact₂_of_distTriang _ t j, homologyMap_exact₃_of_distTriang _ t j _ rfl, homologyMap_exact₁_of_distTriang _ t j _ rfl⟩

end

variable {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : ℤ → S} [GradedRing 𝒜]
  {B' S' : Type} [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : ℤ → S'} [GradedRing 𝒜'] {R : Type} [Ring R] {K L M : GradedComplex 𝒜 R} {a j : ℤ} {c : ℝ≥0∞}
  (y : Subring.center B) {l : List (Subring.center B)}

def twistMulHom : GrMod.twistF 𝒜 (ModuleCat.{0} R) (-1) ⟶ 𝟭 _ where
  app N := GrMod.homMk (fun a => N.act _ a y) fun _ _ x h => (N.act_comp (by simpa) _ _).trans (.trans (by rw [Subring.mem_center_iff.1 y.2]) (N.act_comp' h _ _).symm)
  naturality _ _ f := GrMod.hom_ext fun _ => (f.comm ..).symm

def twistMulComplexHom (K : GradedComplex 𝒜 R) : (twistComplex 𝒜 R (-1)).obj K ⟶ K := ((twistMulHom y).mapHomologicalComplex _).app K

theorem twistMulComplexHom_comm (f : K ⟶ L) : (twistComplex 𝒜 R (-1)).map f ≫ twistMulComplexHom y L = twistMulComplexHom y K ≫ f := hom_ext _ _ fun _ => (twistMulHom y).naturality _

abbrev koszul (K : GradedComplex 𝒜 R) : GradedComplex 𝒜 R := mappingCone (twistMulComplexHom y K)

def koszulIso (e : K ≅ L) : koszul y K ≅ koszul y L := coneIso (Functor.mapIso _ e) e (twistMulComplexHom_comm y _).symm

open CochainComplex.mappingCone in
theorem Tri.koszul : Tri K L M → Tri (koszul y K) (koszul y L) (koszul y M) := fun ⟨f, ⟨e⟩⟩ => by
  refine ⟨_, ⟨koszulIso y e ≪≫ coneIso (mapHomologicalComplexIso f _) (.refl _) (hom_ext _ _ fun p => ?_) ≪≫ Tests.Mods.exchangeIso (twistMulComplexHom_comm y f)⟩⟩
  have := (twistMulHom y).app _ ≫= id_X f p (p + 1) rfl
  have n {U V W : GrMod 𝒜 (ModuleCat.{0} R)} (u : U ⟶ V) (v : V ⟶ W) : (twistMulHom y).app U ≫ u ≫ v = (GrMod.twistF 𝒜 _ (-1)).map u ≫ (twistMulHom y).app V ≫ v :=
    ((twistMulHom y).naturality_assoc u v).symm
  rw [Preadditive.comp_add, n, n] at this
  refine this.symm.trans ?_
  have x := Tests.Mods.inl_map (twistMulComplexHom_comm y f) (p + 1) p (by omega) (𝟙 _)
  have z := Tests.Mods.inr_map (twistMulComplexHom_comm y f) p (𝟙 _)
  simp only [Category.comp_id] at x z
  change _ = (_ ≫ _ + _ ≫ _) ≫ _
  rw [Preadditive.add_comp, Category.assoc, Category.assoc]
  exact congrArg₂ (_ ≫ · + _ ≫ ·) x.symm z.symm

variable [BigLength R]

def rl (K : GradedComplex 𝒜 R) (a j : ℤ) : ℝ≥0∞ := elen ((K.homology j).obj a)

def kl : List (Subring.center B) → GradedComplex 𝒜 R → ℤ → ℤ → ℝ≥0∞
  | [], K => rl K
  | y :: l, K => kl l (koszul y K)

theorem gradedHomologyLength_eq_elength_part : rl K a j = elen (((part 𝒜 R a).obj K).homology j) := (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app K)).symm

theorem kl_iso (e : K ≅ L) : kl l K = kl l L := by
  induction l generalizing K L with
  | nil => exact funext₂ fun a j => objectLength_congr ((homologyFunctor _ _ j ⋙ GrMod.eval 𝒜 _ a).mapIso e)
  | cons y l ih => exact ih (koszulIso y e)

theorem Tri.le (t : Tri K L M) (l a j) : kl l L a j ≤ kl l K a j + kl l M a j ∧ kl l M a j ≤ kl l L a j + kl l K a (j + 1) ∧
    kl l K a (j + 1) ≤ kl l M a j + kl l L a (j + 1) := by
  induction l generalizing K L M with
  | cons y l ih => exact ih (t.koszul y)
  | nil =>
    obtain ⟨f, ⟨e⟩⟩ := t
    obtain ⟨_, _, _, _, _, u, v, w⟩ := cone_exact f j
    have le {T : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (e : T.Exact) : elen (T.X₂.obj a) ≤ elen (T.X₁.obj a) + elen (T.X₃.obj a) :=
      (moduleLength_eq_ker_add_range (T.g.app a).hom).trans_le (add_le_add ((moduleLength_mono ((GrMod.exact_iff _).1 e a).moduleCat_range_eq_ker.ge).trans (moduleLength_range_le _)) (imageLength_le_tgt _))
    rw [kl_iso e]; exact ⟨le u, le v, le w⟩

theorem Tri.le_left (t : Tri K L M) (l a j) : kl l K a j ≤ kl l M a (j - 1) + kl l L a j := by simpa using (t.le l a (j - 1)).2.2

theorem gradedHomologyLength_twist : rl ((twistComplex 𝒜 R (-1)).obj K) a j = rl K (a - 1) j := gradedHomologyLength_eq_elength_part.trans (gradedHomologyLength_eq_elength_part (K := K) (a := a - 1)).symm

theorem gradedHomologyLength_koszul_le (K : GradedComplex 𝒜 R) (a j) : rl K a j ≤ rl K (a - 1) j + rl (koszul y K) a j ∧ rl (koszul y K) a j ≤ rl K a j + rl K (a - 1) (j + 1) := by
  simpa only [kl, gradedHomologyLength_twist] using ((tri_cone (twistMulComplexHom y K)).le [] a j).imp_right And.left

theorem kl_le (h : ∀ b k, a - l.length ≤ b → b ≤ a → j ≤ k → k ≤ j + l.length → rl K b k ≤ c) : kl l K a j ≤ 2 ^ l.length * c := by
  induction l generalizing K c with
  | nil => simpa [kl] using h a j
  | cons y l ih =>
    rw [List.length_cons] at h ⊢
    refine (ih (c := c + c) fun b k _ _ _ _ => (gradedHomologyLength_koszul_le y K b k).2.trans (add_le_add ?_ ?_)).trans_eq (by ring) <;> apply h <;> omega

theorem kl_eq_zero (h : ∀ b k, a - l.length ≤ b → b ≤ a → j ≤ k → k ≤ j + l.length → rl K b k = 0) : kl l K a j = 0 := by simpa using kl_le (c := 0) (K := K) (by simpa using h)

theorem kl_append {m : List _} (h : ∀ b k, a - m.length ≤ b → b ≤ a → kl l K b k ≤ c) : kl (l ++ m) K a j ≤ 2 ^ m.length * c := by
  induction l generalizing K with
  | nil => exact kl_le fun b k p q _ _ => h b k p q
  | cons y l ih => exact ih h

theorem kl_low (h : ∀ b < a, ∀ j, rl K b j = 0) : kl l K a j = rl K a j := by
  induction l generalizing K with
  | nil => rfl
  | cons y l ih =>
    have e b (p : b ≤ a) j : rl (koszul y K) b j = rl K b j := by simpa [h (b - 1) (by omega), ← le_antisymm_iff] using (gradedHomologyLength_koszul_le y K b j).symm
    exact (ih fun b p j => (e b p.le j).trans (h b p j)).trans (e a le_rfl j)

theorem gradedHomologyLength_le_pow_mul {b : ℕ} (low : ∀ a < 0, ∀ j, rl K a j = 0) (h : ∀ a ≤ (b : ℤ), kl l K a j ≤ c) (p : a ≤ b) : rl K a j ≤ (b + 1) ^ l.length * c := by
  induction l generalizing K a with
  | nil => simpa [kl] using h a p
  | cons y l ih =>
    have this (n : ℕ) : ∀ a < (n : ℤ), a ≤ b → rl K a j ≤ n * ((b + 1) ^ l.length * c) := by
      induction n with
      | zero => exact fun a p _ => (low a p j).trans_le zero_le
      | succ n k => exact fun a p q => (gradedHomologyLength_koszul_le y K a j).1.trans ((add_le_add (k _ (by omega) (by omega))
          (ih (fun a p _ => kl_eq_zero (l := [y]) fun b k _ _ _ _ => low b (by omega) k) h q)).trans_eq (by push_cast; ring))
    exact (this (b + 1) a (by omega) p).trans_eq (by rw [List.length_cons]; push_cast; ring)

theorem Tri.kl_eq (t : Tri K L M) (h : ∀ j, kl l M a j = 0) : kl l K a j = kl l L a j :=
  le_antisymm (by simpa [h] using t.le_left l a j) (by simpa [h] using (t.le l a j).1)

theorem Tri.kl_cone (t : Tri K L M) (h : ∀ j, kl l K a j = 0) : kl l M a j = kl l L a j :=
  le_antisymm (by simpa [h] using (t.le l a j).2.1) (by simpa [h] using (t.le l a j).1)

theorem gradedHomologyLength_cone (f : K ⟶ L) : rl (mappingCone f) a j = elen ((mappingCone ((part 𝒜 R a).map f)).homology j) :=
  gradedHomologyLength_eq_elength_part.trans (objectLength_congr ((homologyFunctor _ _ j).mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f _)))

theorem gradedHomologyLength_cone_eq_zero {f : K ⟶ L} (h : QuasiIso ((part 𝒜 R a).map f)) : rl (mappingCone f) a j = 0 := by
  obtain ⟨_, _, u, _, w, -, e, -⟩ := cone_exact ((part 𝒜 R a).map f) j
  exact (gradedHomologyLength_cone f).trans (elength_zero (e.isZero_X₂ (zero_of_epi_comp _ u) (zero_of_comp_mono _ w)))

theorem kl_quotient (p : K ⟶ L) (h : ∀ j a, Injective ((K.X j).act (a + -1) a y) ∧ Exact ((K.X j).act (a + -1) a y) ((p.f j).app a) ∧ Surjective ((p.f j).app a)) :
    kl (y :: l) K a j = kl l L a j := by
  let T := ShortComplex.mk (twistMulComplexHom y K) p (hom_ext _ _ fun j => GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext (h j a).2.1.apply_apply_eq_zero))
  have := CochainComplex.mappingCone.quasiIso_descShortComplex (S := T) (shortExact_of_degreewise_shortExact _ fun j => .mk'
    ((GrMod.exact_iff _).2 fun a => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (h j a).2.1)
    ((GrMod.mono_iff _).2 fun a => (ModuleCat.mono_iff_injective _).2 (h j a).1) ((GrMod.epi_iff _).2 fun a => (ModuleCat.epi_iff_surjective _).2 (h j a).2.2))
  exact (tri_cone (CochainComplex.mappingCone.descShortComplex T)).kl_eq fun _ => kl_eq_zero fun _ _ _ _ _ _ => gradedHomologyLength_cone_eq_zero inferInstance

theorem kl_res (φ : B' →+* B) (mem) {l' : List (Subring.center B')} (h : l'.Forall₂ (fun (y' : Subring.center B') (y : Subring.center B) => y'.1 ∈ 𝒜' 1 ∧ φ y' = y.1) l) :
    kl l' (((GrMod.restrictF (𝒜 := 𝒜) (𝒜' := 𝒜') (ModuleCat.{0} R) (.id ℤ) φ mem).mapHomologicalComplex _).obj K) a j = kl l K a j := by
  induction h generalizing K with
  | nil => exact gradedHomologyLength_eq_elength_part.trans (gradedHomologyLength_eq_elength_part (K := K)).symm
  | @cons y' y _ _ h _ ih =>
    rw [kl, kl]
    refine .trans (congrFun₂ (kl_iso (.symm (CochainComplex.mappingCone.mapHomologicalComplexIso (twistMulComplexHom y K)
      (GrMod.restrictF (𝒜 := 𝒜) (𝒜' := 𝒜') (ModuleCat.{0} R) (.id ℤ) φ mem) ≪≫ coneIso (f' := twistMulComplexHom y' _)
      (HomologicalComplex.Hom.isoOfComponents (fun j => Axes.Hom.isoMk' (fun _ => .refl _) fun a b x m => ?_) fun _ _ _ => rfl) (.refl _)
      (hom_ext _ _ fun j => GrMod.hom_ext fun a => ?_)))) a j) (ih (K := koszul y K))
    · exact (((K.X j).twist (-1)).restrict_act (.id ℤ) φ mem m).trans ((K.X j).restrict_act (.id ℤ) φ mem (a := a + -1) (b := b + -1) (by simpa)).symm
    · exact (((K.X j).restrict_act (.id ℤ) φ mem (a := a + -1) (b := a) (by simpa using h.1)).trans (congrArg _ h.2)).symm

end FormsAsCovers.Infinity.True.Inverse.Down
