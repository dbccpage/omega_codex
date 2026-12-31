import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.AddedPoints
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.ModelEmbedding
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.PlacesOverModel
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForthLimit

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections CountableModels FamilyLimitIsomorphism GeneralFamilyTypeFiniteness CurveSequenceStatements PointSequenceExtension ModelClosureEmbedding PlacesOverModel

theorem side (hM1 : ConstantExtensionModels.ConstantExtensionRestrictionIso) (hM2 : CountableModels.AuxiliaryStatementFifteen) (F : Fam) (hF : PrimeCharFamilyHypotheses F)
    (U : Ultrafilter ℕ) (n : ℕ) (s : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n)
    (D : GeneralUltralimitData F U fun i => (s i).i) (hunc : Uncountable (UP U (kS F)))
    (hD : FramedObjectHypotheses (A := D.As) F.l F.m F.b (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL
      (mk U fun i => F.ze (s i).i) (fun a => D.pl (PS F s hs a)))
    (z : ℕ → HPlace (UP U (kS F)) D.Sf) (hz : Function.Injective z)
    (hzn : ∀ N, z N ∉ labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a)))
    (Md : Mod (UP U (kS F)) D.Sf D.As)
    (hC1b : ∀ V : HPlace (UP U (kS F)) D.Sf, Off (F1 := Md.L1) V ∨ ∃ x : HPlace Md.k1 Md.L1, Over x V)
    (heU : ∀ (x : HPlace Md.k1 Md.L1) (V : HPlace (UP U (kS F)) D.Sf), Over x V → Md.e x = V)
    (hY : mk U (fun i => F.ze (s i).i) ∈ Set.range (algebraMap Md.k1 (UP U (kS F))))
    (hoff : ∀ V : HPlace (UP U (kS F)) D.Sf, ¬ Off (F1 := Md.L1) V ↔
      V ∈ labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a)) ∪ Set.range z) :
    ∃ (S1 : Fin F.n → HPlace Md.k1 Md.L1)
      (P1 : Fin n → HPlace Md.k1 Md.L1) (ze1 : Md.k1) (z1 : ℕ → HPlace Md.k1 Md.L1)
      (rh : towerGaloisGroup₂ (UP U (kS F)) D.Sf D.As F.l (Sst (GeneralLabelSequence F _) D.Sf D.pl) ≃*
        towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 F.l (Set.range S1)),
      (∀ c, Md.e (S1 c) = D.pl (GeneralLabelSequence F _ c)) ∧ (∀ a, Md.e (P1 a) = D.pl (PS F s hs a)) ∧
      algebraMap Md.k1 _ ze1 = mk U (fun i => F.ze (s i).i) ∧ IsModelRestriction F.l Md rh.toMonoidHom ∧
      (∀ N, FramedObjectHypotheses (A := Md.A1) F.l F.m F.b S1 (D.nuL.comp rh.symm.toMonoidHom) ze1 (AppendedPlaces P1 z1 N)) ∧
      CharP Md.k1 F.p ∧ Function.Injective z1 ∧ (∀ N, z1 N ∉ labelledPlaces S1 P1) ∧
      labelledPlaces S1 P1 ∪ Set.range z1 = Set.univ ∧
      ∀ N j, Same (dat (UP U (kS F)) D.Sf D.As F.l F.m F.b j (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL
          (mk U fun i => F.ze (s i).i) (AppendedPlaces (fun a => D.pl (PS F s hs a)) z N))
        (dat Md.k1 Md.L1 Md.A1 F.l F.m F.b j S1 (D.nuL.comp rh.symm.toMonoidHom) ze1
          (AppendedPlaces P1 z1 N)) := by
  obtain ⟨hFam, hp⟩ := hF
  have : CharP F.k F.p := hFam.2.1
  have hcK : CharP (UP U (kS F)) F.p := ultraproductAlgClosed_U1c U (kS F) F.p (fun _ => hFam.2.1)
  have hlp : F.l ≠ F.p := by
    intro h
    apply hFam.2.2.2.2.1
    rw [h]
    exact CharP.cast_eq_zero _ _
  have hMH : CountableModelHypotheses (UP U (kS F)) D.Sf D.As F.p F.l :=
    ⟨hD.1, hcK, hp, hFam.2.2.2.1, hlp, hD.2.1, hD.2.2.1, hD.2.2.2.1⟩
  have lift : ∀ V, V ∈ labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a)) ∪
      Set.range z → ∃ x : HPlace Md.k1 Md.L1, Md.e x = V := by
    intro V hV
    rcases hC1b V with hO | ⟨x, hx⟩
    · exact absurd hO ((hoff V).2 hV)
    · exact ⟨x, heU x V hx⟩
  have hS : ∀ c, ∃ x : HPlace Md.k1 Md.L1, Md.e x = D.pl (GeneralLabelSequence F _ c) :=
    fun c => lift _ (Or.inl (Or.inl ⟨c, rfl⟩))
  have hP : ∀ a, ∃ x : HPlace Md.k1 Md.L1, Md.e x = D.pl (PS F s hs a) :=
    fun a => lift _ (Or.inl (Or.inr ⟨a, rfl⟩))
  have hZ : ∀ N, ∃ x : HPlace Md.k1 Md.L1, Md.e x = z N := fun N => lift _ (Or.inr ⟨N, rfl⟩)
  choose S1 hS1 using hS
  choose P1 hP1 using hP
  choose z1 hz1 using hZ
  obtain ⟨ze1, hze1⟩ := hY
  have hSc : Md.e ∘ S1 = fun c => D.pl (GeneralLabelSequence F _ c) := funext hS1
  have hPc : Md.e ∘ P1 = fun a => D.pl (PS F s hs a) := funext hP1
  have hzc : Md.e ∘ z1 = z := funext hz1
  obtain ⟨rh, hR⟩ := m1_at hM1 hMH Md S1 _ hSc
  have hov : ∀ x : HPlace Md.k1 Md.L1, Over x (Md.e x) := Md.he
  have einj : ∀ x y : HPlace Md.k1 Md.L1, Md.e x = Md.e y → x = y := fun x y h =>
    over_inj (hov x) (h ▸ hov y)
  have hm2 : ∀ N, FramedObjectHypotheses (A := Md.A1) F.l F.m F.b S1 (D.nuL.comp rh.symm.toMonoidHom) ze1
      (AppendedPlaces P1 z1 N) ∧ ∀ j, Same (dat (UP U (kS F)) D.Sf D.As F.l F.m F.b j
        (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL (mk U fun i => F.ze (s i).i)
        (AppendedPlaces (fun a => D.pl (PS F s hs a)) z N))
      (dat Md.k1 Md.L1 Md.A1 F.l F.m F.b j S1 (D.nuL.comp rh.symm.toMonoidHom) ze1
        (AppendedPlaces P1 z1 N)) := fun N =>
    m2_at hM2 hMH hunc Md S1 (AppendedPlaces P1 z1 N) ze1 _ _ _ hSc
      (by rw [comp_PZ_eq_PZ_comp, hPc, hzc]) hze1 D.nuL rh hR (dHyp_PZ_of_dHyp hD z hz hzn N)
  refine ⟨S1, P1, ze1, z1, rh, hS1, hP1, hze1, hR, fun N => (hm2 N).1,
    ⟨fun x => by rw [← CharP.cast_eq_zero_iff (UP U (kS F)) F.p x, ← map_natCast (algebraMap Md.k1 (UP U (kS F))) x, map_eq_zero_iff _ (algebraMap Md.k1 (UP U (kS F))).injective]⟩, ?_, ?_, ?_,
    fun N => (hm2 N).2⟩
  · intro a b h
    apply hz
    rw [← hz1 a, ← hz1 b, h]
  · intro N hN
    apply hzn N
    rw [← hz1 N]
    rcases hN with ⟨c, hc⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨c, by rw [← hc, hS1]⟩
    · exact Or.inr ⟨a, by rw [← ha, hP1]⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    have hx := (hoff (Md.e x)).1 (over_not_off (hov x))
    rcases hx with (⟨c, hc⟩ | ⟨a, ha⟩) | ⟨N, hN⟩
    · exact Or.inl (Or.inl ⟨c, einj _ _ ((hS1 c).trans hc)⟩)
    · exact Or.inl (Or.inr ⟨a, einj _ _ ((hP1 a).trans ha)⟩)
    · exact Or.inr ⟨N, einj _ _ ((hz1 N).trans hN)⟩

end BackAndForthLimit
end G
end PadicSections
