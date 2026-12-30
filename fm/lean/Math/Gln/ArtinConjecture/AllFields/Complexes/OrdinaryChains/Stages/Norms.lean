import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalSymbol
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GaloisDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
noncomputable section
open scoped Classical
open ArtinSoluble NumberField Function
open ArtinSoluble.C.Zeta (pl grp)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt)
namespace ArtinAllFields.StageFunctoriality
open Cx Cx.Lc

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* L)

def normAt (v : Pl K) : Af L →* v.adicCompletion K :=
  ∏ w : WeilDeligneTheory.F.PlacesOverHom i v, letI := (WeilDeligneTheory.F.exT w).toAlgebra; (Algebra.norm (v.adicCompletion K)).comp (ev w.1).toMonoidHom

theorem normAt_apply (v x) : normAt i v x = ∏ w : WeilDeligneTheory.F.PlacesOverHom i v, letI := (WeilDeligneTheory.F.exT w).toAlgebra; Algebra.norm (v.adicCompletion K) (ev w.1 x) :=
  MonoidHom.finsetProd_apply ..

theorem mem_placesAbove_iff {v w} : w ∈ WeilDeligneTheory.F.PlacesOverHom i v ↔ below i w = v := WeilDeligneTheory.F.mem_placesOverHom.trans (IsDedekindDomain.HeightOneSpectrum.ext_iff (x := below i w)).symm

theorem continuous_normAt (v) : Continuous (normAt i v) := by
  rw [funext (normAt_apply i v)]
  exact continuous_finsetProd _ fun w _ => (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w).continuous_completion_norm₂.comp (Z.K.Ad.continuous_ev _)

theorem continuous_locMap (w) : Continuous (locMap i w) :=
  letI := i.toAlgebra; IsDedekindDomain.HeightOneSpectrum.Extension.adicCompletionSemialgHom_continuous K L (⟨w, rfl⟩ : (below i w).Extension (𝓞 L))

theorem ev_of_ex {v w} {f : IsDedekindDomain.HeightOneSpectrum.adicCompletion K v →+* IsDedekindDomain.HeightOneSpectrum.adicCompletion L w} (h : WeilDeligneTheory.F.Ex i f) (x) :
    f (ev v x) = ev w (finiteAdeleEmbeddingMap i x) :=
  congrFun (Z.K.Ad.denseRange_algebraMap.equalizer (h.1.comp (Z.K.Ad.continuous_ev _)) ((Z.K.Ad.continuous_ev _).comp (continuous_finiteAdeleEmbeddingMap i))
    (funext fun a => by simpa only [comp_apply, finiteAdeleEmbeddingMap_algebraMap, ev_alg] using h.2 a)) x

theorem norm_eq_prod {C : Type} [Group C] [Fintype C] [MulSemiringAction C L] (h : Cx.IsFixed i C) (a : L) :
    letI := i.toAlgebra; i (Algebra.norm K a) = ∏ σ : C, σ • a := by
  let _ := i.toAlgebra
  have : IsGaloisGroup C K L := ⟨h.faithful, ⟨fun σ k x => show σ • (i k * x) = i k * σ • x by rw [smul_mul', (h.range _).1 ⟨k, rfl⟩]⟩, ⟨fun x => (h.range x).2⟩⟩
  have := IsGaloisGroup.isGalois C K L
  exact (Algebra.norm_eq_prod_automorphisms K a).trans ((IsGaloisGroup.mulEquivAlgEquiv C K L).bijective.prod_comp fun σ => σ a).symm

structure IsNorm (n : (Af L)ˣ →* (Af K)ˣ) : Prop where
  princ : ∀ a, ∃ b, n (princ a) = princ b
  part : ∀ T x, n (part (below i ⁻¹' T) x) = part T (n x)
  sunit : ∀ T x, IsSUnit (below i ⁻¹' T) x → IsSUnit T (n x)
  gal : ∀ (C : Type) [Group C] [Fintype C] [MulSemiringAction C L], Cx.IsFixed i C → ∀ x, ideleMap i (n x) = ∏ σ : C, ideleMap (gal L σ) x

theorem isNorm_of {n : (Af L)ˣ →* (Af K)ˣ} (e : ∀ x v, ev v (n x).1 = normAt i v x.1)
    (g : ∀ v a, normAt i v (algebraMap L _ a) = algebraMap K _ (letI := i.toAlgebra; Algebra.norm K a)) : IsNorm i n where
  princ a := ⟨letI := i.toAlgebra; Units.map (Algebra.norm K) a, idele_ext fun v => Units.ext ((e _ v).trans ((g v a).trans (ev_alg v _).symm))⟩
  part T x := idele_ext fun v => Units.ext <| by
    have k (w : WeilDeligneTheory.F.PlacesOverHom i v) : below i w = v := (mem_placesAbove_iff i).1 w.2
    by_cases h : v ∈ T <;> simp [val_evalUnits, ev_part, e, normAt_apply, k, h]
  sunit T x h v m := by
    have le (x : (Af L)ˣ) (h : IsSUnit (below i ⁻¹' T) x) : Z.K.Ad.val v (n x).1 ≤ 1 := by
      rw [Z.K.Ad.val_eq, e, normAt_apply, map_prod]
      exact Finset.prod_le_one' fun w _ => (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w).completion_norm_integral₂ (h w (by rwa [Set.mem_preimage, (mem_placesAbove_iff i).1 w.2])).le
    exact eq_one_of_one_le_mul_left (le x h) (le x⁻¹ fun w k => by simpa using h w k) (by rw [← map_mul, map_inv, Units.mul_inv, map_one])
  gal C _ _ _ h x := idele_ext fun w => Units.ext <| by
    rw [val_evalUnits, val_evalUnits, Units.coe_prod]
    refine (congrArg (locMap i w) (e x _)).trans (congrFun (Z.K.Ad.denseRange_algebraMap.equalizer ((continuous_locMap i w).comp (continuous_normAt i _))
      ((Z.K.Ad.continuous_ev w).comp (f := fun x => ∏ σ : C, finiteAdeleEmbeddingMap (gal L σ) x) (by fun_prop)) (funext fun a => ?_)) x.1)
    simp only [comp_apply]
    rw [g, ← ev_alg, ← ev_finiteAdeleEmbeddingMap, finiteAdeleEmbeddingMap_algebraMap, norm_eq_prod i h]; simp
end

theorem exists_norm {K L : IntermediateField ℚ Qb} [NumberField K] [NumberField L] (h : K ≤ L) : ∃ n, IsNorm (IntermediateField.inclusion h).toRingHom n ∧
    ∀ u x (w : (pt L u).W), WeilDeligneTheory.weilReciprocityMap _ w = evU (pl L u) x → ∃ w' : (pt K u).W, w'.1 = w.1 ∧ WeilDeligneTheory.weilReciprocityMap _ w' = evU (pl K u) (n (part {pl L u} x)) := by
  have k (v x) : normAt (IntermediateField.inclusion h).toRingHom v x = ∏ w ∈ WeilDeligneTheory.placesOver₅ h v, (WeilDeligneTheory.ptV K v).nm (WeilDeligneTheory.ptV L w) (ev w x) := by
    refine (normAt_apply ..).trans (.trans ?_ (Finset.prod_coe_sort ..))
    exact Finset.prod_congr rfl fun w _ => (WeilDeligneTheory.F.localNorm_eq₂ (x := WeilDeligneTheory.ptV K v) (y := WeilDeligneTheory.ptV L w) h (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w) _).symm
  have ex (x : (Af L)ˣ) : ∃ y : (Af K)ˣ, ∀ v, ev v y.1 = normAt (IntermediateField.inclusion h).toRingHom v x.1 :=
    let ⟨a, e, _⟩ := WeilDeligneTheory.exists_idele_norm h (1, x); ⟨a.2, fun v => (e v).trans (k v x.1).symm⟩
  choose n e using ex
  refine ⟨.mk' n fun x y => idele_ext fun v => Units.ext (by simp only [val_evalUnits, Units.val_mul, RingHom.map_mul, e]; exact MonoidHom.map_mul ..),
    isNorm_of _ e fun v a => (k v _).trans (WeilDeligneTheory.norm_eq_prod_localNorm₂ h v a).symm, fun u x w r => ⟨⟨w, WeilDeligneTheory.weilGroup_le_of_le h w.2⟩, rfl, Units.ext ?_⟩⟩
  have le : (pt K u).IsLocalExtension (pt L u) := ⟨h, rfl⟩
  let z : WeilDeligneTheory.F.PlacesOverHom (IntermediateField.inclusion h).toRingHom (pl K u) := ⟨pl L u, WeilDeligneTheory.F.mem_placesOverHom.2 (WeilDeligneTheory.F.liesOver_inclusion_of_le le)⟩
  refine (WeilDeligneTheory.F.rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity _ _ le _ w rfl).trans (.trans ?_ (e _ _).symm)
  rw [normAt_apply, Fintype.prod_eq_single z fun y ne => by rw [ev_part, if_neg (show y.1 ∉ ({pl L u} : Set _) from fun e => ne (Subtype.ext e)), MonoidHom.map_one], ev_part, if_pos (by rfl), r]
  exact WeilDeligneTheory.F.localNorm_eq₂ (x := pt K u) (y := pt L u) h (WeilDeligneTheory.F.isContinuousExtension_placesOverHom z) _

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' F'' : Fld E} {m : ℕ} {s t : GQ} {i i' : F.StageField m →+* F'.StageField m}

def Lifts (s : GQ) (i : F.StageField m →+* F'.StageField m) : Prop := ∀ x, F'.toAlgebraicClosure m (i x) = s (F.toAlgebraicClosure m x)

theorem lifts_id : Lifts s (.id (F.StageField m)) ↔ s ∈ grp (F.field m) := ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩

theorem exists_lifts (h : ∀ a ∈ grp (F'.field m), s⁻¹ * a * s ∈ grp (F.field m)) : ∃ i : F.StageField m →+* F'.StageField m, Lifts s i :=
  ⟨((s : Qb →+* Qb).comp (F.toAlgebraicClosure m)).codRestrict (F'.field m) fun x =>
    (InfiniteGalois.fixedField_fixingSubgroup _).le fun a => s.symm_apply_eq.1 (h a a.2 x), fun _ => rfl⟩

namespace Lifts
theorem unique (h : Lifts s i) (k : Lifts s i') : i = i' := RingHom.ext fun x => (F'.toAlgebraicClosure m).injective ((h x).trans (k x).symm)

theorem comp {j : F'.StageField m →+* F''.StageField m} (k : Lifts t j) (h : Lifts s i) : Lifts (t * s) (j.comp i) := fun x => (k _).trans (congrArg t (h x))

theorem pow {G : Type} [Group G] [MulSemiringAction G (F.StageField m)] {σ : G} (h : Lifts s (gal (F.StageField m) σ)) : ∀ j : ℕ, Lifts (s ^ j) (gal (F.StageField m) (σ ^ j))
  | 0 => by rw [pow_zero, pow_zero, gal_one]; exact fun _ => rfl
  | j + 1 => by rw [pow_succ, pow_succ, gal_mul]; exact (h.pow j).comp h

theorem below (h : Lifts s i) (u) : below i (F'.under m (s • u)) = F.under m u :=
  IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.F.liesOver_of_smul_eq (x := pt (F.field m) u) (y := pt (F'.field m) (s • u)) i s h rfl)

theorem le (h : Lifts 1 i) : F.field m ≤ F'.field m := fun x k => (show (i ⟨x, k⟩).1 = x from h ⟨x, k⟩) ▸ (i ⟨x, k⟩).2
end Lifts

theorem exists_aut (i : F.StageField m →+* F.StageField m) : ∃ σ : RingAut (F.StageField m), gal (F.StageField m) σ = i := ⟨.ofBijective i i.toRatAlgHom.bijective, rfl⟩

variable (F F' m) in
def up (s : GQ) : (Af (F.StageField m))ˣ →* (Af (F'.StageField m))ˣ := if h : ∃ i : F.StageField m →+* F'.StageField m, Lifts s i then ideleMap h.choose else 1

variable (F F' m) in
def nm : (Af (F'.StageField m))ˣ →* (Af (F.StageField m))ˣ := if h : F.field m ≤ F'.field m then (exists_norm h).choose else 1

theorem Lifts.up (h : Lifts s i) : up F F' m s = ideleMap i := by
  have k : ∃ i : F.StageField m →+* F'.StageField m, Lifts s i := ⟨i, h⟩
  rw [StageFunctoriality.up, dif_pos k, k.choose_spec.unique h]

theorem Lifts.up_up {j : F'.StageField m →+* F''.StageField m} (k : Lifts t j) (h : Lifts s i) (x) : StageFunctoriality.up F' F'' m t (StageFunctoriality.up F F' m s x) = StageFunctoriality.up F F'' m (t * s) x := by
  rw [k.up, h.up, (k.comp h).up]; exact Units.ext (RingHom.congr_fun (finiteAdeleEmbeddingMap_comp i j) x.1).symm

theorem Lifts.isNorm (h : Lifts 1 i) : IsNorm i (nm F F' m) := by
  rw [show nm F F' m = _ from dif_pos h.le]
  exact (h.unique (i' := (IntermediateField.inclusion h.le).toRingHom) fun _ => rfl).substr (p := fun i => IsNorm (K := F.StageField m) (L := F'.StageField m) i _) (exists_norm h.le).choose_spec.1

structure Carries (s : GQ) (f : (Af (F'.StageField m))ˣ →* (Af (F.StageField m))ˣ) : Prop where
  loc : ∃ β : Pl (F'.StageField m) → Pl (F.StageField m), (∀ u, β (F'.under m u) = F.under m (s • u)) ∧ ∀ T x, f (part (β ⁻¹' T) x) = part T (f x)
  sym : ∀ u x g, Sym u x g → Sym (s • u) (f (part {F'.under m u} x)) (s * g * s⁻¹)

theorem Lifts.carries_norm (h : Lifts 1 i) : Carries 1 (nm F F' m) := by
  refine ⟨⟨Cx.below i, by simpa using h.below, h.isNorm.part⟩, ?_⟩
  rintro u x _ ⟨w, rfl, e⟩
  rw [one_smul, one_mul, inv_one, mul_one, show nm F F' m = _ from dif_pos h.le]
  exact (exists_norm h.le).choose_spec.2 u x w e

theorem Lifts.carries {i : F.StageField m →+* F.StageField m} (h : Lifts s i) : Carries s (StageFunctoriality.up F F m s) := by
  obtain ⟨σ, rfl⟩ := exists_aut i
  rw [h.up]
  refine ⟨⟨Cx.below (gal _ σ⁻¹), fun u => ?_, fun T x => ?_⟩, fun u x g k => ?_⟩
  · rw [← h.below u, ← below_comp, ← gal_mul, mul_inv_cancel, gal_one, below_id]
  · simp only [ideleMap_part, Set.preimage_preimage, ← below_comp, ← gal_mul, mul_inv_cancel, gal_one, below_id, Set.preimage_id']
  obtain ⟨w, rfl, e⟩ := k.congr (y := part {F.under m u} x) (by simp)
  obtain ⟨f, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := pt (F.field m) u) (x' := pt (F.field m) (s • u)) (σ := σ) (s := s) h rfl
  obtain ⟨w', a, b⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity w
  rw [e] at b
  exact ⟨w', a, b.trans (Units.ext (ev_of_ex _ t.ex _))⟩

end ArtinAllFields.StageFunctoriality
