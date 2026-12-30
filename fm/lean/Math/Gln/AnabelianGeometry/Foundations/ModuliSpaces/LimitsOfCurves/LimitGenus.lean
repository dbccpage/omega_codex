import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.RigidRange
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.LimitOrder
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedConstants
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.ReductionToSpecialization

noncomputable section

namespace PadicSections
namespace G
namespace ModCC7A

open B B.UnivA B.UnivB B.UnivC UltralimitFunctionField FrattiniFrame FamilyLimitIsomorphism

variable {F : Fam} {U : Ultrafilter ℕ} {ix : ℕ → F.I}

theorem mem_riemannRochSpace_iff_eventually (D : GeneralUltralimitData F U ix) (P : ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F ix i)) (j : ℤ) (x : D.Sf)
    (w : ∀ i, F.L (ix i)) (hw : D.iota x = UltralimitFunctionField.mk U w) :
    x ∈ LSp (K := UP U (kS F)) (F := D.Sf) (Finsupp.single (D.pl P) j) ↔
      ∀ᶠ i in (U : Filter ℕ), w i ∈ LSp (K := F.k) (F := F.L (ix i)) (Finsupp.single (P i) j) := by
  obtain ⟨hs, -, -, -, -, -, -, -, hran, hplm, -⟩ := D.lay
  obtain ⟨S, pl, hS, -, h3, h4⟩ := ultralimit_function_field U (F.g : ℤ) hs
  have hmem : ∀ y : D.Sf, D.iota y ∈ S := by
    intro y
    have : D.iota y ∈ (S : Set (UP U (GeneralFunctionFieldSequence F ix))) := by rw [hS, ← hran]; exact ⟨y, rfl⟩
    exact this
  let g0 : D.Sf →+* S := (D.iota : D.Sf →+* UP U (GeneralFunctionFieldSequence F ix)).codRestrict S hmem
  have hsurj : Function.Surjective g0 := by
    rintro ⟨z, hz⟩
    have : z ∈ Set.range D.iota := by rw [hran, ← hS]; exact hz
    obtain ⟨y, rfl⟩ := this
    exact ⟨y, rfl⟩
  let e : D.Sf ≃+* S := RingEquiv.ofBijective g0 ⟨g0.injective, hsurj⟩
  have he : ∀ c, e (algebraMap (UP U (kS F)) D.Sf c) =
      algebraMap (UP U (kS F)) S ((RingEquiv.refl (UP U (kS F))) c) :=
    fun c => Subtype.ext (D.iota.commutes c)
  have hP : pmap (RingEquiv.refl _) e he (D.pl P) = pl P := by
    apply Subtype.ext
    ext a
    rw [mem_pmap, hplm, h3.1]
    obtain ⟨y, rfl⟩ := (RingEquiv.surjective e) a
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hdL : divLim pl (fun _ : Fin 1 => P) (fun _ => j) = Finsupp.single (pl P) j := by
    simp [divLim]
  have hdA : ∀ i, divAt (k := kS F) (L := GeneralFunctionFieldSequence F ix) (fun _ : Fin 1 => P) (fun _ => j) i =
      Finsupp.single (P i) j := fun i => by simp [divAt]
  have hmap := riemannRochSpace_map_lmap (RingEquiv.refl _) e he (Finsupp.single (D.pl P) j)
  rw [Finsupp.mapDomain_single, hP] at hmap
  have h4' := (h4 1 (fun _ => P) (fun _ => j)).1 (e x)
  rw [hdL, ← hmap] at h4'
  have hex : ((e x : S) : UP U (GeneralFunctionFieldSequence F ix)) = D.iota x := rfl
  constructor
  · intro hx
    obtain ⟨f, hf, hfa⟩ := h4'.1 (Submodule.mem_map_of_mem hx)
    rw [hex, hw, LimitValuationOrder.mk_eq_iff] at hf
    filter_upwards [hf, hfa] with i h1 h2
    rw [hdA i] at h2
    rw [← h1]; exact h2
  · intro hx
    obtain ⟨y, hy, hyx⟩ := h4'.2 ⟨w, by rw [hex, hw], by
      filter_upwards [hx] with i hi
      rw [hdA i]; exact hi⟩
    have : y = x := e.injective hyx
    rw [← this]; exact hy


theorem alg_mk (c : ∀ i, F.k) : algebraMap (UP U (kS F)) (UP U (GeneralFunctionFieldSequence F ix)) (UltralimitFunctionField.mk U c) =
    UltralimitFunctionField.mk U (fun i => algebraMap F.k (F.L (ix i)) (c i)) := rfl

theorem valAt_iff (D : GeneralUltralimitData F U ix) (P : ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F ix i)) (x : D.Sf)
    (w : ∀ i, F.L (ix i)) (hw : D.iota x = UltralimitFunctionField.mk U w) (a : ∀ i, F.k) :
    HR.ValAt (D.pl P) x (UltralimitFunctionField.mk U a) ↔ ∀ᶠ i in (U : Filter ℕ), HR.ValAt (P i) (w i) (a i) := by
  obtain ⟨-, -, -, -, -, -, -, -, hran, hplm, -⟩ := D.lay
  have hL : LimitValuationOrder.IsLimitPlaceValuation D.iota P (D.pl P).1 := ⟨hran, hplm P⟩
  have hm := hL.memRep hw
  have hd : D.iota (x - algebraMap _ _ (UltralimitFunctionField.mk U a)) =
      UltralimitFunctionField.mk U (fun i => w i - algebraMap F.k (F.L (ix i)) (a i)) := by
    rw [map_sub, D.iota.commutes, hw, alg_mk]; rfl
  have hv := hL.lt1 hd
  have h0 : UltralimitFunctionField.mk U a = 0 ↔ ∀ᶠ i in (U : Filter ℕ), a i = 0 := LimitValuationOrder.mk_eq_zero_iff a
  unfold HR.ValAt
  rw [hm, hv, h0]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hA : ∀ᶠ i in (U : Filter ℕ), w i ∈ (P i).1
    · filter_upwards [hA, h1 hA] with i hi h
      exact ⟨fun _ => h, fun hn => absurd hi hn⟩
    · have hn := Ultrafilter.eventually_not.2 hA
      filter_upwards [hn, h2 hA] with i hi h
      exact ⟨fun h' => absurd h' hi, fun _ => h⟩
  · intro h
    refine ⟨fun hA => ?_, fun hA => ?_⟩
    · filter_upwards [h, hA] with i h1 h2
      exact h1.1 h2
    · filter_upwards [h, Ultrafilter.eventually_not.2 hA] with i h1 h2
      exact h1.2 h2

theorem poleEx_iff (D : GeneralUltralimitData F U ix) (P : ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F ix i)) (j : ℕ) (x : D.Sf)
    (w : ∀ i, F.L (ix i)) (hw : D.iota x = UltralimitFunctionField.mk U w) :
    HR.PoleEx (D.pl P) j x ↔ ∀ᶠ i in (U : Filter ℕ), HR.PoleEx (P i) j (w i) := by
  simp only [HR.PoleEx, OnePlaceRiemannRochSpace.single_smul, mem_riemannRochSpace_iff_eventually D P _ x w hw, Filter.eventually_and,
    Ultrafilter.eventually_not]

theorem curve (D : GeneralUltralimitData F U ix) : IsAlgClosed (UP U (kS F)) ∧ IsFunField (UP U (kS F)) D.Sf ∧
    IsGenus (UP U (kS F)) D.Sf (F.g : ℤ) := by
  obtain ⟨hs, -, -, -, -, -, -, -, hran, -, -⟩ := D.lay
  obtain ⟨S, pl, hS, h2, -, -⟩ := ultralimit_function_field U (F.g : ℤ) hs
  have hmem : ∀ y : D.Sf, D.iota y ∈ S := by
    intro y
    have : D.iota y ∈ (S : Set (UP U (GeneralFunctionFieldSequence F ix))) := by rw [hS, ← hran]; exact ⟨y, rfl⟩
    exact this
  let g0 : D.Sf →+* S := (D.iota : D.Sf →+* UP U (GeneralFunctionFieldSequence F ix)).codRestrict S hmem
  have hsurj : Function.Surjective g0 := by
    rintro ⟨z, hz⟩
    have : z ∈ Set.range D.iota := by rw [hran, ← hS]; exact hz
    obtain ⟨y, rfl⟩ := this
    exact ⟨y, rfl⟩
  let e : D.Sf ≃+* S := RingEquiv.ofBijective g0 ⟨g0.injective, hsurj⟩
  have he : ∀ c, e.symm (algebraMap (UP U (kS F)) S c) =
      algebraMap (UP U (kS F)) D.Sf ((RingEquiv.refl (UP U (kS F))) c) := by
    intro c
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact (Subtype.ext (D.iota.commutes c)).symm
  exact ⟨ultraproductAlgClosed_U1 U (kS F) (fun i => (hs i).1),
    isFunField_transfer (RingEquiv.refl _) e.symm he h2.1,
    TwistedConstantsFunctionField.isGenus_transfer (RingEquiv.refl _) e.symm he h2.2⟩

end ModCC7A
end G
end PadicSections
