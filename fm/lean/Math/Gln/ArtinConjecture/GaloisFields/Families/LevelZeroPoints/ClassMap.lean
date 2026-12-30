import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.Cohomology
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.Presentations
set_option autoImplicit false
open Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ)

def extendedClassMap : (Fin (C.rk 0 i) → Ql B.p) →ₗ[Ql B.p] LevelZeroCohomology C f0 i := (LinearMap.exists_extend (LevelZeroBoundaries C f0 i).mkQ).choose

theorem extendedClassMap_eq_cls (x : Fin (C.rk 0 i) → Ql B.p) (hx : x ∈ Z0 f0 C.rk C.d i) : extendedClassMap C f0 i x = cls C f0 i x hx :=
  LinearMap.congr_fun (LinearMap.exists_extend (LevelZeroBoundaries C f0 i).mkQ).choose_spec ⟨x, hx⟩

theorem extendedClassMap_eq_zero_iff (x : Fin (C.rk 0 i) → Ql B.p) (hx : x ∈ Z0 f0 C.rk C.d i) :
    extendedClassMap C f0 i x = 0 ↔ x ∈ B0 f0 C.rk C.d i := by
  rw [extendedClassMap_eq_cls C f0 i x hx]
  exact Submodule.Quotient.mk_eq_zero _

abbrev pt0 (g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) : bT D c →+* Ql B.p := g.comp (evN 0)

def tr (g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) (rk : ℕ → ℕ) : (Fin (rankAtPoint (pt0 g) rk) → Ql B.p) →ₗ[Ql B.p] (Fin (rk 0) → Ql B.p) :=
  LinearMap.funLeft (Ql B.p) (Ql B.p) (Fin.cast (ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval 0 g rk).symm)

variable {C f0 i} {g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p}

theorem tr_bij (rk : ℕ → ℕ) : Function.Bijective (tr g rk) :=
  ⟨fun x x' h => funext fun a => by
      have := congrFun h (Fin.cast (ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval 0 g rk) a)
      simpa [tr, LinearMap.funLeft] using this,
   fun x => ⟨fun a => x (Fin.cast (ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval 0 g rk) a), funext fun a => by simp [tr, LinearMap.funLeft]⟩⟩

variable (hg0 : g.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0)) = f0)
include hg0

theorem tr_mat {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (x : Fin (rankAtPoint (pt0 g) rk) → Ql B.p) :
    tr g rk' (matrixFamilyAtPoint (pt0 g) M *ᵥ x) = (M 0).map f0 *ᵥ tr g rk x := by
  funext a
  simp only [tr, LinearMap.funLeft_apply, mulVec, dotProduct]
  rw [← (finCongr (ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval 0 g rk).symm).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [ArtinGaloisProofs.ComplexRankBound.matrixAtPoint_comp_eval 0 g M _ _ a b rfl rfl, Matrix.map_apply, ← hg0]
  rfl

theorem mem_cocycles_iff_tr_mem (x) : x ∈ C.CyclesAtPoint (pt0 g) i ↔ tr g (fun n => C.rk n i) x ∈ Z0 f0 C.rk C.d i := by
  show x ∈ CyclesAtPoint₂ (pt0 g) C.rk C.d i ↔ _
  rw [CyclesAtPoint₂, Z0, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
  have h := tr_mat hg0 (fun n => C.d n i) x
  constructor
  · intro e; rw [← h, e, map_zero]
  · intro e; refine (tr_bij (g := g) fun n => C.rk n (i + 1)).1 ?_; rw [h, map_zero]; exact e

theorem tr_By (x) : x ∈ C.Bc (pt0 g) i ↔ tr g (fun n => C.rk n i) x ∈ B0 f0 C.rk C.d i := by
  show x ∈ BoundariesAtPoint₂ (pt0 g) C.rk C.d i ↔ _
  cases i with
  | zero =>
    simp only [BoundariesAtPoint₂, B0, Submodule.mem_bot]
    exact ⟨fun e => by rw [e, map_zero], fun e => (tr_bij (g := g) fun n => C.rk n 0).1 (e.trans (map_zero _).symm)⟩
  | succ i =>
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨tr g (fun n => C.rk n i) z, (tr_mat hg0 (fun n => C.d n i) z).symm⟩
    · rintro ⟨z, hz⟩
      obtain ⟨z', rfl⟩ := (tr_bij (g := g) fun n => C.rk n i).2 z
      exact ⟨z', (tr_bij (g := g) fun n => C.rk n (i + 1)).1 ((tr_mat hg0 (fun n => C.d n i) z').trans hz)⟩

abbrev kap (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ) (g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) :
    (Fin (rankAtPoint (pt0 g) fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] LevelZeroCohomology C f0 i :=
  (extendedClassMap C f0 i).comp (tr g fun n => C.rk n i)

theorem kap_pres : Pres (C.CyclesAtPoint (pt0 g) i) (C.Bc (pt0 g) i) (kap C f0 i g) :=
  ⟨fun x hx => (mem_cocycles_iff_tr_mem hg0 x).2 (b0_le C f0 i ((tr_By hg0 x).1 hx)),
   fun x hx => (extendedClassMap_eq_zero_iff C f0 i _ ((mem_cocycles_iff_tr_mem hg0 x).1 hx)).trans (tr_By hg0 x).symm⟩

theorem kap_surj (w : LevelZeroCohomology C f0 i) : ∃ x ∈ C.CyclesAtPoint (pt0 g) i, kap C f0 i g x = w := by
  obtain ⟨z, hz, rfl⟩ := cls_surj C f0 i w
  obtain ⟨x, rfl⟩ := (tr_bij (g := g) fun n => C.rk n i).2 z
  exact ⟨x, (mem_cocycles_iff_tr_mem hg0 x).2 hz, extendedClassMap_eq_cls C f0 i _ hz⟩

theorem kap_acts (u : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (hu : IsChain (C.d 0) (u 0)) :
    Acts (C.CyclesAtPoint (pt0 g) i) (kap C f0 i g) (matrixFamilyAtPoint (pt0 g) fun n => u n i) (opQ C f0 i (u 0) hu) := by
  intro x hx
  have hz := (mem_cocycles_iff_tr_mem hg0 x).1 hx
  have hm := chain_z C f0 i hu _ hz
  refine ⟨(mem_cocycles_iff_tr_mem hg0 _).2 (by rw [tr_mat hg0]; exact hm), ?_⟩
  simp only [LinearMap.comp_apply, tr_mat hg0, extendedClassMap_eq_cls C f0 i _ hm, extendedClassMap_eq_cls C f0 i _ hz, opQ_cls]

theorem kap_GE (x) : x ∈ C.GeneralizedEigenvectorsAtPoint (pt0 g) i ↔ x ∈ C.CyclesAtPoint (pt0 g) i ∧ kap C f0 i g x ∈ jointGenEigenspace (Phi C f0 i) g := by
  show x ∈ GEy (pt0 g) C.rk C.d C.opT i ↔ _
  refine and_congr_right fun hx => ?_
  rw [mem_jointGenEigenspace]
  have key : ∀ (t : bT D c) (k : ℕ),
      ((matrixFamilyAtPoint (pt0 g) fun n => C.opT n (t.at n) i) - (pt0 g) t • 1) ^ k *ᵥ x ∈ BoundariesAtPoint₂ (pt0 g) C.rk C.d i ↔
        ((Phi C f0 i (t.at 0) - g (t.at 0) • 1) ^ k) (kap C f0 i g x) = 0 := fun t k => by
    obtain ⟨h1, h2⟩ := (kap_acts hg0 (fun n => C.opT n (t.at n)) (C.opT_isChain 0 _)).pow (g (t.at 0)) k x hx
    exact ((kap_pres hg0).ker _ h1).symm.trans (by rw [h2]; rfl)
  constructor
  · intro h t0
    obtain ⟨k, hk⟩ := h (show ∀ n, AbstractLevelHeckeAlgebra D c n from Function.update (fun n => (0 : AbstractLevelHeckeAlgebra D c n)) 0 t0)
    exact ⟨k, by simpa [bT.at] using (key _ k).1 hk⟩
  · intro h t
    obtain ⟨k, hk⟩ := h (t.at 0)
    exact ⟨k, (key t k).2 hk⟩

theorem occ_iff_genE_ne_bot : C.OccursInDegree i (pt0 g) ↔ jointGenEigenspace (Phi C f0 i) g ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hB⟩
    obtain ⟨h1, h2⟩ := (kap_GE hg0 x).1 hx
    exact ⟨_, h2, fun e => hB (((kap_pres hg0).ker x h1).1 e)⟩
  · rintro ⟨w, hw, hne⟩
    obtain ⟨x, hx, rfl⟩ := kap_surj hg0 w
    exact ⟨x, (kap_GE hg0 x).2 ⟨hx, hw⟩, fun hB => hne (((kap_pres hg0).ker x hx).2 hB)⟩

omit hg0

variable {y : bT D c →+* Ql B.p} {ι : (Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] (Fin (C.rk 0 i) → Ql B.p)}
  (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) (hR : ∀ i, Bdd fun n => C.rk n i)

abbrev classMapComp (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ)
    (ι : (Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] (Fin (C.rk 0 i) → Ql B.p)) :
    (Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] LevelZeroCohomology C f0 i := (extendedClassMap C f0 i).comp ι

include hem

theorem classMap_eq_cohomologyEmbedding (x : Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) (hx : x ∈ C.CyclesAtPoint y i) :
    classMapComp C f0 i ι x = iot hem ⟨x, hx⟩ := extendedClassMap_eq_cls C f0 i _ (hem.1 x hx)

include hR

theorem pres_classMapComp : Pres (C.CyclesAtPoint y i) (C.Bc y i) (classMapComp C f0 i ι) :=
  ⟨coboundaries_le_cocycles_at_point y hR C.dd i, fun x hx => (extendedClassMap_eq_zero_iff C f0 i _ (hem.1 x hx)).trans ⟨hem.2.2.1 x hx, hem.2.1 x⟩⟩

theorem acts_classMapComp (u : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (hu : ∀ n, IsChain (C.d n) (u n))
    (h : ∀ x ∈ C.CyclesAtPoint y i, ι ((matrixFamilyAtPoint y fun n => u n i) *ᵥ x) - (u 0 i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i) :
    Acts (C.CyclesAtPoint y i) (classMapComp C f0 i ι) (matrixFamilyAtPoint y fun n => u n i) (opQ C f0 i (u 0) (hu 0)) := by
  intro x hx
  have hm := matY_mulVec_mem_Zy y hR u hu i hx
  refine ⟨hm, ?_⟩
  rw [classMap_eq_cohomologyEmbedding hem _ hm, classMap_eq_cohomologyEmbedding hem x hx]
  exact iot_mulVec_eq_opQ hem (hu 0) h ⟨x, hx⟩ hm

theorem classMapComp_mulVec_sub_mem (P : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)) (t : bT D c) {x} (hx : x ∈ C.CyclesAtPoint y i) (z : LevelZeroCohomology C f0 i)
    (h : ∀ᶠ n in NatHyperfilter₂, Phi C f0 i (psi n (t.at n)) (classMapComp C f0 i ι x) - z ∈ P) :
    classMapComp C f0 i ι ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) *ᵥ x) - z ∈ P := by
  have hm := matY_mulVec_mem_Zy y hR (fun n => C.opT n (t.at n)) (fun n => C.opT_isChain n _) i hx
  rw [classMap_eq_cohomologyEmbedding hem x hx] at h
  rw [classMap_eq_cohomologyEmbedding hem _ hm]
  exact emb_mem hem P ⟨x, hx⟩ t hm z h

theorem exists_limit_classMapComp_sub_smul_mem (P : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)) {x} (hx : x ∈ C.CyclesAtPoint y i) (hxP : classMapComp C f0 i ι x ∉ P) (t : bT D c)
    (a : ℕ → Ql B.p) (h : ∀ n, Phi C f0 i (psi n (t.at n)) (classMapComp C f0 i ι x) - a n • classMapComp C f0 i ι x ∈ P) :
    ∃ e, Tendsto a NatHyperfilter₂ (𝓝 e) ∧ classMapComp C f0 i ι ((matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) *ᵥ x) - e • classMapComp C f0 i ι x ∈ P := by
  have hm := matY_mulVec_mem_Zy y hR (fun n => C.opT n (t.at n)) (fun n => C.opT_isChain n _) i hx
  rw [classMap_eq_cohomologyEmbedding hem x hx] at hxP h ⊢
  rw [classMap_eq_cohomologyEmbedding hem _ hm]
  exact emb_scal hem P ⟨x, hx⟩ hxP t hm a h

end ArtinGaloisProofs.f7_72
