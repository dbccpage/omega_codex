import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobiStatement
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem abelJacobi_is_morphism : FixedAdjoinField.AbelJacobiIsMorphism := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT Φ d η i hJd
  have hC0 : C.IsCurveModel := hC.1
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have : IsAlgClosed Ω := hU.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.2.2.2.2.1
  have hmemV : ∀ V : C.CurvePlace₂, C.pnt V - C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F := by
    intro V
    show B.degHom Ω C.F (C.pnt V - C.pnt C.inf) = 0
    rw [map_sub]
    show B.HDiv.deg (C.pnt V) - B.HDiv.deg (C.pnt C.inf) = 0
    unfold Cv.pnt B.HDiv.deg
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hdeg1, hdeg1]
    simp
  let yV : C.CurvePlace₂ → T.M := fun V => i.symm ⟨_, hmemV V⟩
  have hiyV : ∀ V, (i (yV V) : C.Dv) = C.pnt V - C.pnt C.inf := fun V => by
    show ((i (i.symm ⟨_, hmemV V⟩)) : C.Dv) = _
    rw [AddEquiv.apply_symm_apply]
  have hyinj : ∀ (y : T.M) (V : C.CurvePlace₂), (i y : C.Dv) = C.pnt V - C.pnt C.inf → y = yV V :=
    fun y V h => i.injective (Subtype.ext (h.trans (hiyV V).symm))
  have hPtbot : C.IsRationalPointOver ⊥ C.inf := hC0.2.2.2.2.2.2.2.1
  have hPv := placeDivisorSecondStatement_holds p K k Ω hp hU C hC0
  have hclΛ : ∀ a b : T.M, -a + b ∈ T.Λ → ZarhinThetaJacobians.cl T a = ZarhinThetaJacobians.cl T b := fun a b h =>
    (QuotientAddGroup.eq).2 h
  refine ⟨fun V => ZarhinThetaJacobians.cl T (yV V), ?_, fun V => ⟨yV V, rfl, hiyV V⟩⟩
  intro V y hy
  have hyy : -(yV V) + y ∈ T.Λ := (QuotientAddGroup.eq).1 hy
  refine ⟨?_, ?_, ?_⟩
  ·
    have e : y = yV V - (-(-(yV V) + y)) := by abel
    have h1 : T.fl y ≤ T.fl (yV V) := by
      rw [e]
      refine (hT.o5d _ _).trans ?_
      rw [hT.o5c _ (T.Λ.neg_mem hyy), sup_bot_eq]
    refine h1.trans ?_
    rw [hJd.2.2.2.2.2.2.1 (yV V), hiyV V]
    refine (JacobianConstruction.jp p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) V) _ ?_).2.2 (hmemV V)
    intro W hW
    have hsub := Finsupp.support_sub hW
    rw [Finset.mem_union] at hsub
    rcases hsub with h | h
    · have : W = V := by
        unfold Cv.pnt at h
        exact Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      subst this
      refine (hPv _ W).2 fun f hf hfW => ?_
      exact IntermediateField.subset_adjoin K _
        (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfW, rfl⟩)
    · have : W = C.inf := by
        unfold Cv.pnt at h
        exact Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      subst this
      exact RationalSupport.pt_mono ⊥ _ bot_le hPv _ hPtbot
  ·
    intro σ hσ
    have hbot : ∀ c ∈ (⊥ : IntermediateField K Ω), σ c = c := by
      intro c hc
      obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hc
      exact σ.commutes r
    have hinf : C.gp σ C.inf = C.inf :=
      ((JacobianConstruction.ac p K k Ω hp hU C hC0).2.2 σ).2.2 ⊥ C.inf hPtbot hbot
    have hgs : (i (σ • yV V) : C.Dv) = C.pnt (C.gp σ V) - C.pnt C.inf := by
      rw [hJd.2.2.2.2.2.1 σ (yV V), hiyV V]
      show B.HDiv.push (C.lift σ) (Finsupp.single V 1 - Finsupp.single C.inf 1) = _
      rw [map_sub]
      simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
      conv_rhs => rw [← hinf]
      rfl
    show ZarhinThetaJacobians.cl T (yV (C.gp σ V)) = ZarhinThetaJacobians.cl T (σ • y)
    rw [← hyinj _ _ hgs]
    apply hclΛ
    have : -(σ • yV V) + σ • y = σ • (-(yV V) + y) := by rw [smul_add, smul_neg]
    rw [this]; exact (hT.o4 σ).1 _ hyy
  ·
    intro s u rd rp hs hR
    obtain ⟨u', rd', rp', hR', hred⟩ := hJd.2.2.2.2.2.2.2 s hs
    have hj8 := JacobianConstruction.j8 p K k Ω hp hU C hC0 s u rd rp hs hR
    have hj8' := JacobianConstruction.j8 p K k Ω hp hU C hC0 s u' rd' rp' hs hR'
    have hrr : ∀ W, rp' W = rp W := fun W => ((hj8.1 W (rp' W)).2 ((hj8'.1 W (rp' W)).1 rfl)).symm
    have hPtk0 : C.IsRationalPointOver (k0 K k Ω) C.inf := RationalSupport.pt_mono ⊥ _ bot_le hPv _ hPtbot
    have hI : rp' C.inf = C.inf := hj8'.2.1 (k0 K k Ω) C.inf hs hL hPtk0
    have hr : (i (T.red s (yV V)) : C.Dv) = C.pnt (rp V) - C.pnt C.inf := by
      rw [hred, hiyV V, Finsupp.mapDomain_sub]
      unfold Cv.pnt
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, hI, hrr]
    show ZarhinThetaJacobians.cl T (yV (rp V)) = ZarhinThetaJacobians.cl T (T.red s y)
    rw [← hyinj _ _ hr]
    apply hclΛ
    have : -(T.red s (yV V)) + T.red s y = T.red s (-(yV V) + y) := by rw [map_add, map_neg]
    rw [this]; exact (hT.o8 s hs).1 _ hyy

end PadicSections.G.Mv
