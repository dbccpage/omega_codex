import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.DivisorReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem reduction_embedding_point (hRP : Api_RedPlace5G.{0}) (hRU : Api_RedUnit5G.{0})
    {k Om : Type} [Field k] [IsAlgClosed k] [Field Om] [Algebra k Om]
    {O : ValuationSubring Om} (hset : IsClosedEquicharRankOneValuedField Om O) (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    {L : Type} [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L]
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (hL : IsFunField k L) {F : Type} [Field F] [Algebra Om F] [Algebra L F]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤)
    (G : GoodRed Om O F L) (hND : G.NoDefect)
    (hG : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (xi : L →ₐ[k] Om) (P : HPlace Om F)
    (hP : ∀ a : L, P.1.valuation (algebraMap L F a - algebraMap Om F (xi a)) < 1)
    (W : HPlace (IsLocalRing.ResidueField O) L) (hW : W.1 = O.comap xi.toRingHom) :
    G.RedAt P W := by
  classical
  have hcl : ClosedRk1G Om O := isClosedEquicharValuedField_iff_closedRankOne.1 hset
  haveI : IsAlgClosed Om := hset.1
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  have hRPs : G.DegreeOnePlaceReductionUnique := hRP Om O F L hcl inferInstance G hND
  obtain ⟨instF, hTF, hfdF⟩ := PadicSections.K.ClTorA_setup G.fun_F
  letI := instF
  haveI := hTF
  haveI := hfdF
  obtain ⟨instL, hTL, hfdL⟩ := PadicSections.K.ClTorA_setup hL
  letI := instL
  haveI := hTL
  haveI := hfdL
  have hdegF : ∀ V : HPlace Om F, V.deg = 1 := PadicSections.V.CPDeg1_main Om F G.fun_F
  obtain ⟨⟨W0, hW0, -⟩, -⟩ := hRPs P (hdegF P)
  by_contra hne
  have hW0W : W0 ≠ W := fun h => hne (h ▸ hW0)
  have hkon : ∀ V : HPlace (IsLocalRing.ResidueField O) L, ∀ c : k, algebraMap k L c ∈ V.1 :=
    fun V c => by rw [← hres c (hkO c)]; exact V.2.1 _
  let toK : HPlace (IsLocalRing.ResidueField O) L → HPlace k L := fun V => ⟨V.1, hkon V, V.2.2⟩
  have htoK : ∀ V V', toK V = toK V' → V = V' :=
    fun V V' h => Subtype.ext (show V.1 = V'.1 from congr_arg (fun X : HPlace k L => X.1) h)
  haveI : Infinite (HPlace k L) := CPBase_inf
  obtain ⟨Q0k, hQ0k⟩ := Infinite.exists_notMem_finset ({toK W, toK W0} : Finset (HPlace k L))
  have hQ1 : toK W ≠ Q0k := fun h => hQ0k (by simp [h])
  have hQ2 : toK W0 ≠ Q0k := fun h => hQ0k (by simp [h])
  have hQ3 : toK W0 ≠ toK W := fun h => hW0W (htoK _ _ h)
  obtain ⟨u, hreg, huW, huW0⟩ := exists_function_separating_places₂ k L hL Q0k (toK W) (toK W0) hQ1 hQ2 hQ3
  have hu0 : u ≠ 0 := by rintro rfl; exact huW0 (by simp)
  have huWm : u ∈ W.1 := ((toK W).1.valuation_le_one_iff u).1 huW.le
  have hxO : xi u ∈ O := by
    have := huWm; rw [hW] at this; exact this
  have hres0 : IsLocalRing.residue O ⟨xi u, hxO⟩ = 0 := by
    by_contra hne'
    have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hne'
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hunit
    have hxu0 : xi u ≠ 0 := (map_ne_zero xi).2 hu0
    have hw' : (w : Om) = xi u⁻¹ := by
      have : xi u * (w : Om) = 1 := congr_arg Subtype.val hw
      rw [map_inv₀]; field_simp; linear_combination this
    have hinvW : u⁻¹ ∈ W.1 := by rw [hW]; show xi u⁻¹ ∈ O; rw [← hw']; exact w.2
    have h1 : W.1.valuation (u * u⁻¹) < 1 := by
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le huW ((W.1.valuation_le_one_iff _).2 hinvW)
    rw [mul_inv_cancel₀ hu0, map_one] at h1
    exact lt_irrefl _ h1
  have hxA : algebraMap Om F (xi u) ∈ G.A := (G.int_iff _).2 hxO
  have hA : algebraMap L F u - algebraMap Om F (xi u) ∈ G.A := sub_mem (hG u).1 hxA
  have hred : G.res ⟨_, hA⟩ = u := by
    have e : (⟨_, hA⟩ : G.A) = ⟨_, (hG u).1⟩ - ⟨_, hxA⟩ := rfl
    rw [e, map_sub, (hG u).2, G.res_const (xi u) hxO, hres0, map_zero, sub_zero]
  have hredF : G.red (algebraMap L F u - algebraMap Om F (xi u)) = u := by
    rw [Defs_red_mem G hA]; exact hred
  have hval1 : G.A.valuation (algebraMap L F u - algebraMap Om F (xi u)) = 1 := by
    rcases ((G.A.valuation_le_one_iff _).2 hA).lt_or_eq with hlt | heq
    · exfalso
      have := (G.res_eq_zero ⟨_, hA⟩).2 hlt
      rw [hred] at this; exact hu0 this
    · exact heq
  have hh0 : algebraMap L F u - algebraMap Om F (xi u) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hval1; exact zero_ne_one hval1
  obtain ⟨Dh, hDh⟩ := CPBase_div (k := Om) (F := F) _ hh0
  have hdiv := hRU Om O F L hcl inferInstance G hND hRPs _ Dh hA hval1 hDh (fun V _ => hdegF V)
  rw [hredF] at hdiv
  have hPpos : 0 < Dh P := by
    obtain ⟨t, ht⟩ := CPBase_unif (k := Om) (F := F) P
    have hlt := hP u
    rw [hDh P t ht] at hlt
    exact (valuation_zpow_lt_one_iff_of_isUnif P ht _).1 hlt
  have homologyReduction_uniq : ∀ (V : HPlace Om F) (Wb : HPlace (IsLocalRing.ResidueField O) L),
      G.RedAt V Wb → G.redPt2 hRPs V (hdegF V) = Wb := by
    intro V Wb hV
    unfold GoodRed.redPt2
    exact (hRPs V (hdegF V)).2 _ _ (hRPs V (hdegF V)).1.choose_spec.1 hV
  have hpos : ∀ V : HPlace Om F, G.redPt2 hRPs V (hdegF V) = W0 → 0 ≤ Dh V := by
    intro V hV
    by_contra hneg
    obtain ⟨t, ht⟩ := CPBase_unif (k := Om) (F := F) V
    have hhV : algebraMap L F u - algebraMap Om F (xi u) ∉ V.1 := by
      intro hmem
      have := (V.1.valuation_le_one_iff _).2 hmem
      rw [hDh V t ht, valuation_zpow_le_one_iff_of_isUnif V ht] at this
      exact hneg this
    have huV : algebraMap L F u ∉ V.1 := fun hmem => hhV (sub_mem hmem (V.2.1 _))
    have hC : ∀ c : k, algebraMap k L c ∈ V.1.comap (algebraMap L F) := fun c => by
      show algebraMap L F (algebraMap k L c) ∈ V.1
      rw [← hc]; exact V.2.1 _
    have hCtop : V.1.comap (algebraMap L F) ≠ ⊤ := fun h' => huV (by
      have : u ∈ V.1.comap (algebraMap L F) := by rw [h']; exact ValuationSubring.mem_top _
      exact this)
    let C : HPlace k L := ⟨_, hC, hCtop⟩
    have hCQ : C = Q0k := by
      by_contra hCQ; exact huV (hreg C hCQ)
    have hQ0κ : ∀ b : IsLocalRing.ResidueField O,
        algebraMap (IsLocalRing.ResidueField O) L b ∈ Q0k.1 := by
      intro b
      obtain ⟨c, hc1, rfl⟩ := hsurj b
      rw [hres]; exact Q0k.2.1 c
    let Q0 : HPlace (IsLocalRing.ResidueField O) L := ⟨Q0k.1, hQ0κ, Q0k.2.2⟩
    have hVQ0 : V.1.comap (algebraMap L F) = Q0.1 :=
      congr_arg (fun X : HPlace k L => X.1) hCQ
    have hRA := reduction_constant_point hkO hres hL hc hli htop G hG V Q0 hVQ0
    have e1 := homologyReduction_uniq V Q0 hRA
    rw [hV] at e1
    apply hQ2
    rw [e1]
    exact Subtype.ext rfl
  have hPW0 : G.redPt2 hRPs P (hdegF P) = W0 := homologyReduction_uniq P W0 hW0
  have hcoef := le_reducedDivisor_coeff G hRPs hdegF Dh W0 P hPW0 hpos
  obtain ⟨t0, ht0⟩ := CPBase_unif (k := k) (F := L) (toK W0)
  have hv0 := hdiv W0 t0 ht0
  apply huW0
  show W0.1.valuation u < 1
  rw [hv0]
  exact (valuation_zpow_lt_one_iff_of_isUnif (toK W0) ht0 _).2 (by omega)

end G
end PadicSections
