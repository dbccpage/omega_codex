import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.LongExactSequence
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

open HomologicalComplex
variable (R : Type) [CommRing R]

namespace Formal

lemma mem_boundary {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{0}).obj m) :
    x ∈ (SSet.boundary n).obj m ↔ ∃ j, ∀ i, SSet.stdSimplex.asOrderHom x i ≠ j := by
  change ¬ Function.Surjective _ ↔ _
  simp [Function.Surjective]

lemma horn_le (n : ℕ) : SSet.horn.{0} (n + 1) 0 ≤ SSet.boundary (n + 1) := fun _ x h =>
  let ⟨_, h⟩ := (mem_horn x).1 h; (mem_boundary x).2 ⟨_, h⟩

lemma horn_pushout (n : ℕ) : ∃ a b, IsPushout (SSet.boundary.{0} n).ι a b (SSet.Subcomplex.homOfLE (horn_le n)) := by
  let d : (Δ[n] : SSet.{0}) ⟶ Δ[n + 1] := SSet.stdSimplex.δ 0
  have hd {m} (x : (Δ[n] : SSet.{0}).obj m) (i) : SSet.stdSimplex.asOrderHom (d.app m x) i = (SSet.stdSimplex.asOrderHom x i).succ := rfl
  have ext {n m} {x y : (Δ[n] : SSet.{0}).obj m} (h : ∀ i, SSet.stdSimplex.asOrderHom x i = SSet.stdSimplex.asOrderHom y i) : x = y :=
    SSet.stdSimplex.ext (d := m.unop.len) x y h
  have h₁ {m} (x) : d.app m x ∈ (SSet.horn (n + 1) 0).obj m ↔ x ∈ (SSet.boundary n).obj m := by
    simp only [mem_horn, mem_boundary, hd, ne_eq, Fin.succ_inj]
  have h₂ {m} (x) : d.app m x ∈ (SSet.boundary (n + 1)).obj m := (mem_boundary _).2 ⟨0, fun i => by simp [hd]⟩
  refine ⟨⟨fun m => ↾fun x => ⟨_, (h₁ x.1).2 x.2⟩, fun _ _ _ => rfl⟩, ⟨fun m => ↾fun x => ⟨_, h₂ x⟩, fun _ _ _ => rfl⟩,
    .of_forall_isPushout_app fun m => IsPushout.flip (Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_)⟩
  · rw [Types.isPullback_iff]
    refine ⟨rfl, fun x y h => Subtype.ext h.2, ?_⟩
    rintro ⟨x, hx⟩ y e
    obtain rfl : x = d.app m y := congrArg Subtype.val e
    exact ⟨⟨y, (h₁ y).1 hx⟩, rfl, rfl⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain h | h := Fin.exists_fin_succ.1 ((mem_boundary _).1 x.2)
    · exact .inr ⟨(SSet.stdSimplex.σ 0).app m x.1, Subtype.ext (ext fun i => Fin.succ_predAbove_zero (h i))⟩
    · exact .inl ⟨⟨x.1, (mem_horn _).2 h⟩, rfl⟩
  · intro x y _ _ e
    have e : d.app m x = d.app m y := congrArg Subtype.val e
    exact ext fun i => Fin.succ_injective _ (by rw [← hd, ← hd, e])

section
variable {C E : Type*} [Category* C] [Category* E] [Abelian C] (T : SSet.{0} ⥤ E ⥤ ChainComplex C ℕ) [T.PreservesMonomorphisms]

def rel (n i : ℕ) : E ⥤ C := cokernel (T.map (SSet.boundary n).ι) ⋙ homologyFunctor C _ i

def homologyNatIso {F G : E ⥤ ChainComplex C ℕ} (f : F ⟶ G) (_ : ∀ X, QuasiIso (f.app X)) (i : ℕ) :
    F ⋙ homologyFunctor C _ i ≅ G ⋙ homologyFunctor C _ i :=
  NatIso.ofComponents (fun X => asIso (homologyMap (f.app X) i)) fun u => (Functor.whiskerRight f (homologyFunctor C _ i)).naturality u

lemma shortExact_app {A B : SSet.{0}} (f : A ⟶ B) [Mono f] (X : E) :
    (ShortComplex.mk ((T.map f).app X) ((cokernel.π (T.map f)).app X) (congr_app (cokernel.condition (T.map f)) X)).ShortExact :=
  (shortExact_cokernel (T.map f)).map_of_exact ((evaluation _ _).obj X)

variable [PreservesColimitsOfSize.{0, 0} T]

lemma rel_succ (n : ℕ) (h : ∀ X, QuasiIso ((T.map (SSet.horn (n + 1) 0).ι).app X)) :
    IsZero (rel T (n + 1) 0) ∧ ∀ i, Nonempty (rel T (n + 1) (i + 1) ≅ rel T n i) := by
  obtain ⟨u, v, w, hS⟩ := shortExact_triple (T.map (SSet.Subcomplex.homOfLE (horn_le n))) (T.map (SSet.boundary (n + 1)).ι)
    (h := T.map (SSet.horn (n + 1) 0).ι) (T.map_comp _ _).symm
  obtain ⟨z, e⟩ := shift_of_shortExact hS fun X => (quasiIso_f_iff (shortExact_app T (SSet.horn (n + 1) 0).ι X)).1 (h X)
  obtain ⟨a, b, s⟩ := horn_pushout n
  exact ⟨z, fun i => ⟨(e i).some ≪≫ Functor.isoWhiskerRight (@asIso _ _ _ _ _ (isIso_cokernel_map_of_isPushout (s.map T))).symm _⟩⟩

lemma rel_spec (h : ∀ n X, QuasiIso ((T.map (SSet.horn (n + 1) 0).ι).app X)) (n : ℕ) :
    (∀ i < n, IsZero (rel T n i)) ∧ ∀ i, Nonempty (rel T n (i + n) ≅ T.obj Δ[0] ⋙ homologyFunctor C _ i) := by
  induction n with
  | zero =>
    have : T.map (SSet.boundary 0).ι = 0 := by
      rw [SSet.boundary_zero]
      exact (SSet.Subcomplex.isInitialBot.isInitialObj T _).hom_ext _ _
    exact ⟨by simp, fun i => ⟨Functor.isoWhiskerRight (cokernelIsoOfEq this ≪≫ cokernelZeroIsoTarget) _⟩⟩
  | succ n ih =>
    obtain ⟨z, e⟩ := rel_succ T n (h n)
    refine ⟨fun i hi => ?_, fun i => ⟨(e _).some ≪≫ (ih.2 i).some⟩⟩
    cases i with
    | zero => exact z
    | succ i => exact (ih.1 i (by omega)).of_iso (e i).some
end

instance mono_cst_whisker {A B : SSet.{0}} (f : A ⟶ B) [Mono f] (X : GSp) : Mono (cst.map f ▷ X) :=
  (GSp.mono_iff _).2 fun n _ => ((mono_iff_injective (f.app n)).1 inferInstance).prodMap Function.injective_id

instance preservesColimits_cst_tensor (X : GSp) : PreservesColimitsOfSize.{0, 0} (cst ⋙ tensorRight X) :=
  preservesColimits_of_evaluation _ fun n => preservesColimits_of_evaluation _ fun K =>
    inferInstanceAs (PreservesColimitsOfSize.{0, 0} ((evaluation _ Type).obj n ⋙ tensorRight ((X.obj n).obj K)))

def smashChains : SSet.{0} ⥤ GSp ⥤ ChainComplex (ModuleCat.{0} R) ℕ := cst ⋙ curriedTensor GSp ⋙ (Functor.whiskeringRight _ _ _).obj (ch R)

instance mono_smashChains : (smashChains R).PreservesMonomorphisms :=
  ⟨fun f _ => (NatTrans.mono_iff_mono_app _).2 fun X => (ch R).map_mono (cst.map f ▷ X)⟩

instance colimits_smashChains : PreservesColimitsOfSize.{0, 0} (smashChains R) :=
  preservesColimits_of_evaluation _ fun X => inferInstanceAs (PreservesColimitsOfSize.{0, 0} ((cst ⋙ tensorRight X) ⋙ ch R))

def smashToRel {A B : SSet.{0}} (f : A ⟶ B) : smashPair f ⋙ ch R ⟶ cokernel ((smashChains R).map f) where
  app X := collapse.desc (cst.map f ▷ X) ((cokernel.π ((smashChains R).map f)).app X) (congr_app (cokernel.condition ((smashChains R).map f)) X)
  naturality _ _ u := collapse.desc_naturality _ _ _ _ _ _ _ ((cokernel.π ((smashChains R).map f)).naturality u)

lemma quasiIso_smashToRel {A B : SSet.{0}} (f : A ⟶ B) [Mono f] (X : GSp) : QuasiIso ((smashToRel R f).app X) :=
  collapse.quasiIso_desc _ _ _ (shortExact_app (smashChains R) f X)

lemma isEqv_horn_ι (n : ℕ) (X : GSp) : IsEqv R (cst.map (SSet.horn (n + 1) 0).ι ▷ X) := by
  have a : QuasiIso _ := isEqv_simplex R (n + 1) X
  have b : QuasiIso _ := isEqv_horn R n X
  rwa [← CartesianMonoidalCategory.whiskerRight_snd (cst.map (SSet.horn (n + 1) 0).ι), Functor.map_comp, quasiIso_iff_comp_right] at b

def suspRel (n i : ℕ) : susp n ⋙ H R i ≅ rel (smashChains R) n i := homologyNatIso _ (quasiIso_smashToRel R (SSet.boundary n).ι) i

lemma exists_suspIso (n i : ℕ) : Nonempty (susp n ⋙ H R (i + n) ≅ H R i) :=
  ⟨suspRel R n _ ≪≫ ((rel_spec (smashChains R) (isEqv_horn_ι R) n).2 i).some ≪≫
    homologyNatIso (F := (smashChains R).obj Δ[0]) (G := ch R) (Functor.whiskerRight (G := tensorLeft (cst.obj Δ[0])) (H := 𝟭 GSp)
      ⟨fun X => CartesianMonoidalCategory.snd _ X, fun _ _ _ => rfl⟩ (ch R)) (isEqv_simplex R 0) i⟩

end Formal

def HSuspIso (n i : ℕ) : susp n ⋙ H R (i + n) ≅ H R i := (Formal.exists_suspIso R n i).some

theorem isZero_H_susp {n i : ℕ} (h : i < n) (X : GSp) : IsZero ((H R i).obj ((susp n).obj X)) :=
  (((Formal.rel_spec (Formal.smashChains R) (Formal.isEqv_horn_ι R) n).1 i h).of_iso (Formal.suspRel R n i)).obj X

theorem isEqv_susp_iff (n : ℕ) {X Y : GSp} (f : X ⟶ Y) : IsEqv R ((susp n).map f) ↔ IsEqv R f := by
  simp only [isEqv_iff_isIso]
  refine ⟨fun h i => (NatIso.isIso_map_iff (HSuspIso R n i) f).1 (h _), fun h i => ?_⟩
  obtain hi | hi := lt_or_ge i n
  · exact (isZero_H_susp R hi X).isIso (isZero_H_susp R hi Y) _
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact (NatIso.isIso_map_iff (HSuspIso R n i) f).2 (h _)

end ArtinAllFields.GammaSpaceModel
