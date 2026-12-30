import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.BoundedParameters
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepBdS
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction (Chr ov ch IsSplitCompletionIso pull cN ip tw nu lch)

section loc
variable {x : WeilDeligneTheory.Pt}

theorem ip_ne_zero_of_mem_of_mem {S T : Multiset (Cl x)} {a : Cl x} (ha : a ∈ S) (hb : a ∈ T) : ip S T ≠ 0 := by
  unfold BaseChangeAndInduction.ip; intro h
  exact (Multiset.count_ne_zero.2 hb) (Multiset.sum_eq_zero_iff.1 h _ (Multiset.mem_map_of_mem _ ha))

theorem ip_eq_zero_of_disjoint {S T : Multiset (Cl x)} (h : ∀ a ∈ S, a ∉ T) : ip S T = 0 := by
  unfold BaseChangeAndInduction.ip
  refine Multiset.sum_eq_zero fun i hi => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
  exact Multiset.count_eq_zero.2 (h a ha)

theorem nx_tw_eq_of_norm_eq_rpow {b : Cl x} (hb : Cu b) (h0 : nx b = 0) {χ : Chr x} (k : Continuous χ) {r : ℝ}
    (hχ : ∀ u, ‖(χ u : ℂ)‖ = ‖(u : x.K)‖ ^ r) : nx (tw χ b) = r := by
  have e : AutomorphicTensorProduct.Ex b 0 := h0 ▸ AutomorphicTensorProduct.hasCentralExponent_of_cuspidal hb
  have e2 := AutomorphicTensorProduct.TensorLocalData.ex_tw k hb.pos e hχ
  rw [zero_add] at e2
  exact AutomorphicTensorProduct.Ex.nx (by rw [BaseChangeAndInduction.rank_class_twist k]; exact hb.pos) e2

theorem norm_nu_re (r : ℝ) (u : x.Kˣ) : ‖(nu x (r : ℂ) u : ℂ)‖ = ‖(u : x.K)‖ ^ r := by
  rw [AutomorphicTensorProduct.TensorLocalData.norm_nu, Complex.ofReal_re]

end loc

theorem cuspidal_of_mem_isobaricSupport {K : Fld} [NumberField K] {B : Isob K} {u : AutomorphicTensorProduct.Pl K} {c : Cl (ptV K u)} (hc : c ∈ isobaricSupport B u) :
    Cu c := by
  obtain ⟨π, -, hc⟩ := Multiset.mem_bind.1 hc
  obtain ⟨-, -, -, d, -⟩ := BaseChangeAndInduction.Main.glob K _ π.f u π.2
  exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [d]; exact π.2) c hc

theorem mem_str {x : WeilDeligneTheory.Pt} (p : Cl x × ℕ) (i : ℕ) (hi : i ≤ p.2) :
    tw (nu x ((i : ℂ) - (p.2 : ℂ) / 2)) p.1 ∈ AutomorphicTensorProduct.str p := by
  unfold AutomorphicTensorProduct.str
  exact Multiset.mem_map.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩

theorem str_zero' {x : WeilDeligneTheory.Pt} (a : Cl x) (n : ℕ) (h : n = 0) : AutomorphicTensorProduct.str (a, n) = {a} := by
  unfold AutomorphicTensorProduct.str
  subst h
  simp [AutomorphicTensorProduct.tw_nu_zero]

theorem str_zero {x : WeilDeligneTheory.Pt} (p : Cl x × ℕ) (h : p.2 = 0) : AutomorphicTensorProduct.str p = {p.1} := str_zero' p.1 p.2 h

theorem orth {K : Fld} [NumberField K] {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) (u : AutomorphicTensorProduct.Pl K) :
    (∀ c ∈ isobaricSupport B u, nx c = 0) ↔
      ∀ r : ℝ, r ≠ 0 → ip (isobaricSupport B u) ((isobaricSupport B u).map (tw (nu _ (r : ℂ)))) = 0 := by
  constructor
  · intro h r hr
    refine ip_eq_zero_of_disjoint fun a ha hm => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hm
    have := nx_tw_eq_of_norm_eq_rpow (cuspidal_of_mem_isobaricSupport hb) (h b hb) (BaseChangeAndInduction.nu_cont _) (norm_nu_re r)
    rw [h _ ha] at this
    exact hr this.symm
  · intro h c hc
    by_contra hne
    obtain ⟨π, hπ, hc'⟩ := Multiset.mem_bind.1 hc
    obtain ⟨g, -, G, d, gp, -⟩ := BaseChangeAndInduction.Main.glob K _ π.f u π.2
    have hpos : 0 < dm (localComponentClass π.f u) := d.symm ▸ π.2
    obtain ⟨M, s⟩ := AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G hpos gp
    have dd := AutomorphicTensorProduct.isDual_conj_of_unitary (x := ptV K u) g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc (uB π hπ) ((LocalHarmonicAnalysis.locAll.1 K _ π.f u).1))
    have inS : ∀ a ∈ M.bind AutomorphicTensorProduct.str, a ∈ isobaricSupport B u := fun a ha =>
      Multiset.mem_bind.2 ⟨π, hπ, by rw [s.supp]; exact ha⟩
    rw [s.supp] at hc'
    obtain ⟨p, hp, hcp⟩ := Multiset.mem_bind.1 hc'
    have inSp : ∀ q ∈ M, ∀ a ∈ AutomorphicTensorProduct.str q, a ∈ isobaricSupport B u := fun q hq a ha => inS a (Multiset.mem_bind.2 ⟨q, hq, ha⟩)
    rcases Nat.eq_zero_or_pos p.2 with h0 | h1
    · rw [str_zero p h0, Multiset.mem_singleton] at hcp
      subst hcp
      have hq := AutomorphicTensorProduct.hermitian_segments_symmetric π.2 g dd s hp
      set e := nx p.1 with he
      have hb : tw (nu _ (-((2 * e : ℝ) : ℂ))) p.1 ∈ isobaricSupport B u :=
        inSp _ hq _ (by rw [str_zero' _ _ h0]; exact Multiset.mem_singleton_self _)
      have h2 : (2 * e : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hne
      refine ip_ne_zero_of_mem_of_mem hc (Multiset.mem_map.2 ⟨_, hb, ?_⟩) (h _ h2)
      rw [AutomorphicTensorProduct.tw_nu_nu]; simp [AutomorphicTensorProduct.tw_nu_zero]
    · have a0 := inSp p hp _ (mem_str p 0 (Nat.zero_le _))
      have a1 := inSp p hp _ (mem_str p 1 h1)
      refine ip_ne_zero_of_mem_of_mem a1 (Multiset.mem_map.2 ⟨_, a0, ?_⟩) (h 1 one_ne_zero)
      rw [AutomorphicTensorProduct.tw_nu_nu]; congr 2; push_cast; ring
