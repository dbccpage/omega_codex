import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.PatchedFaces
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FibreComplexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

namespace PerfectFace
open Limits HomologicalComplex
open ArtinAllFields.OperatorCalculus (tens)
variable {k L V : Type} [Field k] [AddCommGroup V] [Module k V] {ρ : L → Module.End k V}

theorem sub_iso {Y Z : ArtinAllFields.OperatorCalculus.Cx k} {a : L → (Y ⟶ Y)} (e : Y ≅ Z) : Sub Y a ρ → Sub Z (fun l => e.inv ≫ a l ≫ e.hom) ρ := by
  refine fun ⟨j, N, π, s, h⟩ => ⟨j, N.comap (homologyMap e.inv j).hom, π ∘ₗ (homologyMap e.inv j).hom, ?_, fun l x m => ?_⟩
  · rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective ((ModuleCat.epi_iff_surjective _).1 inferInstance)]
  have c : homologyMap (e.inv ≫ a l ≫ e.hom) j ≫ homologyMap e.inv j = homologyMap e.inv j ≫ homologyMap (a l) j := by simp [← homologyMap_comp]
  have c := congr($(c).hom x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Submodule.mem_comap] at c ⊢
  rw [c]; exact h l _ m

theorem subKer {𝒞 : Type*} [Category 𝒞] {f : R →+* k} {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} {Ψ} (η : Φ ⋙ (tens f).cx ≅ Ψ) {Y Z : 𝒞} {r : Y ⟶ Z} {a : L → (Y ⟶ Y)} {o}
    (c : Sh.Carries (kernel.ι (Φ.map r)) o fun l => Φ.map (a l)) (sp : ∀ j, IsSplitEpi ((Φ.map r).f j)) (h : Sub _ (fun l => (tens f).cx.map (o l)) ρ) :
    SubKer (Ψ.map r) (fun l => Ψ.map (a l)) ρ := by
  obtain ⟨t, nat⟩ : ∃ t : ∀ Y, (tens f).cx.obj (Φ.obj Y) ≅ Ψ.obj Y, ∀ {Y Z} (g : Y ⟶ Z), (tens f).cx.map (Φ.map g) ≫ (t Z).hom = (t Y).hom ≫ Ψ.map g :=
    ⟨η.app, fun g => η.hom.naturality g⟩
  obtain ⟨e, k⟩ : ∃ e : _ ≅ kernel ((tens f).cx.map (Φ.map r)), e.hom ≫ kernel.ι _ = (tens f).cx.map (kernel.ι (Φ.map r)) :=
    ⟨_, IsLimit.conePointUniqueUpToIso_hom_comp (FaceLemmas.FibreComplexes.shortExact_tens f _ sp).fIsKernel (limit.isLimit _) .zero⟩
  obtain ⟨e, k⟩ : ∃ e : _ ≅ kernel (Ψ.map r), e.hom ≫ kernel.ι _ = (tens f).cx.map (kernel.ι (Φ.map r)) ≫ (t Y).hom :=
    ⟨e ≪≫ kernel.mapIso _ _ (t Y) (t Z) (nat r), by simp [reassoc_of% k]⟩
  refine ⟨_, fun l => ?_, sub_iso e h⟩
  simp only [Category.assoc, Iso.inv_comp_eq, k, reassoc_of% k, ← nat, ← Functor.map_comp_assoc, c l]

theorem isFin {Ω : Type*} [Monoid Ω] {X : OrdinaryComplexParts B Ω} {Z} {r : X.X ⟶ Z} {o u} (c : Sh.Carries (kernel.ι r) o X.op) (pf : Sh.Perf u (kernel r))
    {b} (ab : ∀ j > b, Subsingleton (X.X.X j)) (one : X.op 1 = 𝟙 _) (mul : ∀ T U, X.op (T * U) = X.op U ≫ X.op T) (f : B →+* R) (un : IsUnit (f u)) :
    (OrdinaryComplexParts.bc ⟨kernel r, o⟩ f).IsFin := by
  have o1 : o 1 = 𝟙 _ := by simp [← cancel_mono (kernel.ι r), c 1, one]
  have om (T U) : o (T * U) = o U ≫ o T := by simp [← cancel_mono (kernel.ι r), c _, reassoc_of% c U, mul]
  refine ⟨⟨_, un, pf.imp fun _ h => h.coeff (tens f)⟩, ⟨b, fun j l => ?_⟩, ⟨⟨fun T => (tens f).cx.map (o T), by simp [o1]⟩, by simp [om]⟩, rfl⟩
  have := ab j l
  exact ModuleCat.subsingleton_of_isZero ((tens f).F.map_isZero (.of_mono ((kernel.ι r).f j) (ModuleCat.isZero_of_subsingleton _)))

variable (B) in
local instance isCNL_ultrapower_ring [IsCNL B] : IsCNL (OO B) := show IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing B)) from {}

variable (B) in
theorem isLim_id [IsCNL B] : Pat.IsLim (Λ := OO B) Pat.StageUltrafilter₃ ((RingHom.id _).comp (Sh.lim B)) := Sh.isLim_lim B

theorem edge_lt (C : Cut n) : C.edge < n := by obtain ⟨k, k', _ | _, e⟩ := C <;> simp only [Cut.edge, cond] <;> omega

end PerfectFace

attribute [local irreducible] Sh.patchingFunctor Sh.tot
variable (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (C : Cut n) (dp : S.IsDeep) (hS : S.Large) (s : Bool)
include dp hS

theorem exists_face (hb : b + 2 * D.b ≤ C.k) (h : C.c + b + D.N ≤ n + 1) {t : Test} (ne : t ≠ .ord) : letI X 𝔈 := blockFaceComplex ν C h t 𝔈 (.id _)
    ∃ (F : OrdinaryComplexParts _ _) (i : F.X ⟶ (X {s}).X) (r : _ ⟶ (X ∅).X), IsFace (C.c + b) ν C t s F ∧ CyclicPatchedModules.IsSplit i r ∧ Sh.Carries i F.op (X {s}).op ∧ Sh.Carries r (X {s}).op (X ∅).op ∧
      Sh.Perf (p * Sh.lim _ ν.y.st.disc) F.X := by
  have lt := PerfectFace.edge_lt C
  have : NeZero (n - C.edge) := ⟨by omega⟩
  obtain ⟨tw, -, c, sl⟩ := ν.isTest (b := C.c + b) dp t
  have _ := PerfectFace.isCNL_ultrapower_ring ν.Λ
  obtain ⟨sp, pf, nil⟩ := PerfectFace.blk 𝔱.𝔫 (A := OO ν.Λ) (R := Sh.TruncatedStageRing ν.Λ) (n := C.edge + 1) (n' := n - C.edge) (PerfectFace.isLim_id ν.Λ) (ν.isOk dp) hS.toFull ν.numbered
    (by omega) s (B := block 𝔱 h) (o := C.c + b) (fun _ => rfl) 𝔱.V.set_le tw sl (sh (k := C.k') C.c') (by
      have v (i : Fin (C.k' + 1)) : (sh (n := n) C.c' i).1 = C.c' + i := Nat.mod_eq_of_lt (by have := C.sum; unfold Cut.c'; cases C.first <;> simp only [cond] <;> omega)
      have := C.sum
      simp only [v]
      have : D.N = 2 * D.b + 1 := rfl
      simp only [Cut.c, Cut.c', Cut.edge]
      cases C.first <;> simp <;> omega)
  let X 𝔈 := blockFaceComplex ν C h t 𝔈 (.id _)
  let r : (X {s}).X ⟶ (X ∅).X := (Sh.patchRes _ _ _ _ (𝔱.𝔫.faces_mono (Set.empty_subset {s}))).app (ν.test (C.c + b) t)
  have cr : Sh.Carries r (X {s}).op (X ∅).op := fun T =>
    NatTrans.congr_app (Sh.patchRes_op _ _ _ _ _ (𝔱.𝔫.faces_mono (Set.empty_subset {s})) (fun m => ⟨𝔱.𝔫.faces_isSupp _ m, 𝔱.𝔫.faces_isSupp _ m⟩) _) (ν.test (C.c + b) t)
  obtain ⟨o, co⟩ : ∃ o, Sh.Carries (Limits.kernel.ι r) o (X {s}).op := ⟨fun T => Limits.kernel.map _ _ _ _ (cr T).symm, fun _ => Limits.kernel.lift_ι ..⟩
  refine ⟨⟨_, o⟩, Limits.kernel.ι r, r, ⟨fun f un => ?_, fun f un a m j => ⟨1, ?_⟩, fun 𝔞 M f ov d k => ⟨ov, d, (absurd · ne), fun _ => ⟨h, ?_⟩⟩⟩, Sh.OperatorProjectors.isSplit_ker sp, co, cr, pf⟩
  · obtain ⟨top, w⟩ := tw.within
    exact PerfectFace.isFin co pf (b := top) (Sh.patch_above _ _ _ _ _ fun i k _ => w i k (by omega)) (PerfectFace.bop_push_one 𝔱.𝔫 _ (𝔱.𝔫.faces_isSupp _)) (PerfectFace.bop_push_mul 𝔱.𝔫 _) f
      (by rwa [map_mul, map_natCast])
  · rw [pow_one]; exact nil a m f (by rwa [map_mul, map_natCast]) j
  · exact PerfectFace.subKer (Ψ := Sh.patchingFunctor (f.comp (Sh.lim _))) (Sh.nonempty_patF_comp_tens_iso ((RingHom.id _).comp (Sh.lim ν.Λ)) f).some (fun l => co (𝔞.ops n l)) sp k

theorem perf_ordinaryFaceComplex {h : b + D.N ≤ n + 1} [IsLocalRing B] {f : OO ν.Λ →+* B} (ap : Apart ν C h ((residue B).comp f)) : Sh.Perf (p : B) (ordinaryFaceComplex ν C {s} f).X := by
  have lt := PerfectFace.edge_lt C
  have : NeZero (n - C.edge) := ⟨by omega⟩
  refine PerfectFace.ord 𝔱.𝔫 (n := C.edge + 1) (n' := n - C.edge) (Sh.isLim_lim _) (ν.isOk dp) hS.toFull ν.numbered (by omega) s f ap.disc.ne_zero fun J c => ?_
  obtain ⟨e, k⟩ | ⟨-, a, m, u⟩ := ap.fam J c.1
  · exact ⟨e, funext fun v => Finset.ext fun i => by simp [Sh.faceFam, k]⟩
  · have k := congrArg Units.val (c.2 a m)
    rw [Sh.Datum.torChr, Units.coe_prod] at k
    rw [map_prod, map_prod] at u
    exact (u.ne_zero (sub_eq_zero.2 k)).elim

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
