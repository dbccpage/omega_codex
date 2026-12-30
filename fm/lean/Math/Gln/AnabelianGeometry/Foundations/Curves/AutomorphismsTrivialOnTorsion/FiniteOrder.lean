import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.RiemannRochEigenvector
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.BoundedEffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.InfiniteTorsionClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.ManyFixedPlacesIdentity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section

namespace PadicSections.G

open B V

theorem genRigOneF2 : AutFiniteOrderOfCanonicalClass := by
  classical
  intro K F _ _ _ p l g s hyp hW
  obtain ⟨W, hRR, hWp⟩ := hW
  obtain ⟨hK, hF, hp, hc, hl, hlp, hPic, hg2, hgen, hs, hT⟩ := hyp
  have : IsAlgClosed K := hK
  have hdeg : ∀ V : HPlace K F, V.deg = 1 := CPDeg1_all K F hF
  have hdp : PrincipalDivisorDegreeZero₄.{0} := principalDegreeZeroOfBaseFacts_holds CBaseT_base PadicSections.K.riemannRoch_by_repartitions
  have hdegAdd : ∀ X Y : HDiv K F, HDiv.deg (X + Y) = HDiv.deg X + HDiv.deg Y :=
    fun X Y => (degHom K F).map_add X Y
  have hdegSub : ∀ X Y : HDiv K F, HDiv.deg (X - Y) = HDiv.deg X - HDiv.deg Y :=
    fun X Y => (degHom K F).map_sub X Y
  have hd0 : HDiv.deg (0 : HDiv K F) = 0 := by simp [HDiv.deg]
  have hWdeg : HDiv.deg W = 2 * g - 2 := by
    have h0 := hRR 0
    have h1 := hRR W
    rw [sub_zero, hd0] at h0
    rw [sub_self] at h1
    linarith
  set d : ℤ := 2 * g - 2 with hd
  set N : ℕ := d.toNat.factorial with hN
  set t : ConstantPreservingAut₃ K F := O.ConstantPreservingAutPowers.pow s N with ht
  have htK : ∀ c : K, t.σ (algebraMap K F c) = algebraMap K F c :=
    fun c => O.ConstantPreservingAutPowers.pow_fix s _ (hs c) N
  set T : Set (PicardZero K F) := {y | ∃ n : ℕ, (l ^ n) • y = 0} with hTdef
  have hE : ∀ y ∈ T, ∃ E : HDiv K F, 0 ≤ E ∧ E - (W + picZeroRepresentative y) ∈ Prin K F ∧
      HDiv.push s E = E := by
    rintro y ⟨n, hn⟩
    set A := W + picZeroRepresentative y
    have hA : HDiv.push s A - A ∈ Prin K F := by
      have e : HDiv.push s A - A = (HDiv.push s W - W) +
          (HDiv.push s (picZeroRepresentative y) - picZeroRepresentative y) := by
        simp only [A, map_add]; abel
      rw [e]
      exact (Prin K F).add_mem hWp
        (hT n _ (picZeroRepresentative_deg y) (picZeroRepresentative_tors hn))
    have hMeanInnerSubDegree : HDiv.deg A = 2 * g - 2 := by
      simp only [A]; rw [hdegAdd, hWdeg, picZeroRepresentative_deg, add_zero]
    have hRA := hRR A
    rw [hMeanInnerSubDegree] at hRA
    have hpos : 0 < Module.finrank K (LSp A) := by
      have : (0 : ℤ) ≤ Module.finrank K (LSp (W - A)) := Nat.cast_nonneg _
      have : (0 : ℤ) < Module.finrank K (LSp A) := by linarith
      exact_mod_cast this
    exact exists_effective_linEquiv_push_eq hF s hs hA (hgen.1 A).1 hpos
  choose! E hE0 hEP hEs using hE
  have hEdeg : ∀ y ∈ T, HDiv.deg (E y) = d := by
    intro y hy
    have h1 := hdp K F hF _ (hEP y hy)
    rw [hdegSub, hdegAdd, hWdeg, picZeroRepresentative_deg] at h1
    rw [hd]; linarith
  have hinf : {V : HPlace K F | HPlace.push t V = V}.Infinite := by
    intro hfin
    set S0 := hfin.toFinset
    have hsub : ∀ y ∈ T, E y ∈ {X : HDiv K F | 0 ≤ X ∧ X.support ⊆ S0 ∧ ∀ V, X V ≤ d} := by
      intro y hy
      refine ⟨hE0 y hy, ?_, fun V => (hEdeg y hy) ▸ coeff_le_deg_of_nonneg hdeg (hE0 y hy) V⟩
      intro V hV
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ht, genRigOneGlue_pushPlace_pow]
      refine iterate_factorial_eq_self_of_mapsTo (HPlace.push s) (HPlace.push_injective s) (E y).support
        ?_ V hV d.toNat ?_
      · intro V' hV'
        have e := HDiv.push_apply s (E y) V'
        rw [hEs y hy] at e
        rw [Finsupp.mem_support_iff] at hV' ⊢
        rwa [e]
      · have := card_support_le_deg hdeg (hE0 y hy)
        rw [hEdeg y hy] at this
        omega
    have hinj : Set.InjOn E T := by
      intro y hy y' hy' he
      have h := (Prin K F).sub_mem (hEP y' hy') (hEP y hy)
      rw [he] at h
      have e : E y' - (W + picZeroRepresentative y') - (E y' - (W + picZeroRepresentative y)) =
          picZeroRepresentative y - picZeroRepresentative y' := by abel
      rw [e] at h
      exact picZeroRepresentative_inj h
    have hTfin : T.Finite :=
      Set.Finite.of_finite_image ((finite_effective_support_subset_coeff_le S0 d).subset (by
        rintro _ ⟨y, hy, rfl⟩; exact hsub y hy)) hinj
    obtain ⟨hPH, hcard⟩ := hPic K F p l g hK hp hc hl hlp hF hgen
    exact infinite_primePow_torsion_picZero hl hPH (m := 2 * g.toNat) (by omega) hcard hTfin
  obtain ⟨S, hS, hScard⟩ := hinf.exists_subset_card_eq (2 * g + 3).toNat
  refine ⟨N, Nat.factorial_pos _, ?_⟩
  exact O.autFixedPlacesBound_of_degPrin CBaseT_base hdp K F hF g hgen hg2 t htK S (fun V hV => hS hV)
    (by rw [hScard]; omega)

end PadicSections.G
