import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.WeakStatement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ConjugateDegrees
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.TransferOpenKernel

namespace PadicSections
namespace G

open CharacterTransfer CharacterTransferSum CharacterTransferOpenKernel

theorem transferCharNonvanishing_of_kummerChar (hK : KummerCharOnCyclotomicSubgroup) : TransferCharNonvanishing := by
  intro p _ N hN W hI hS
  obtain ⟨r₁, hr₁⟩ := hK p N hN W hI hS
  refine ⟨r₁, fun r hr hrl => ?_⟩
  obtain ⟨N₁, hN₁, hle, hpos, hlt, ch, φ₁, hch, hφ, hkey⟩ := hr₁ r hr hrl
  have : Fact r.Prime := ⟨hr⟩
  have : N.Normal := hN.2
  have : N₁.Normal := hN₁.2
  have : (N₁.subgroupOf N).FiniteIndex := ⟨by rw [← Subgroup.relIndex]; omega⟩
  refine ⟨transferCharacterFun N N₁ ch hch, ⟨fun x hx y hy => transferCharacterFun_mul hch hx hy, isOpen_ker_transferCharacterFun hch hN₁.1 hle⟩, ?_, ?_⟩
  · intro y hyN hyP hyK a ha har
    classical
    have hy1 : y ∈ N₁ := PlaceActionConjDegree.mem_of_isProRElement_of_relIndex_lt N N₁ hN₁ hr hpos hlt y hyN hyP
    obtain ⟨ι, _, δ, hδN, ⟨i₀, hi₀⟩, hcard, hsum⟩ := transferCharacterFun_eq_sum hch hle hy1
    rw [hsum]
    have hterm : ∀ i, ch ((δ i)⁻¹ * y * δ i) =
        if (∃ n ∈ N₁, ∃ s, HE.CKeeps s W ∧ (δ i)⁻¹ = n * s) then φ₁ a else 0 := by
      intro i
      have hy' : (δ i)⁻¹ * y * (δ i)⁻¹⁻¹ ∈ N₁ := hN₁.2.conj_mem y hy1 _
      rw [inv_inv] at hy'
      have hK' : HE.CKeeps ((δ i)⁻¹ * y * (δ i)⁻¹⁻¹) (HE.act (δ i)⁻¹ W) :=
        ProRElementsKeptPlaces.keeps_conj hyK _
      rw [inv_inv] at hK'
      split_ifs with hP
      · obtain ⟨n, hn, s, hs, he⟩ := hP
        have hact : HE.act (δ i)⁻¹ W = HE.act n W := by
          rw [he, PlaceActionConjDegree.act_mul, PlaceActionConjDegree.act_keeps hs]
        rw [hact] at hK'
        have hd := PlaceActionConjDegree.cDegIs_conj p ha (δ i)⁻¹
        rw [inv_inv] at hd
        exact (hkey n _ hy' hK').2 hn a hd
      · exact (hkey _ _ hy' hK').1 (fun n hn s hs he => hP ⟨n, hn, s, hs, he⟩)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    refine mul_ne_zero ?_ (hφ a har)
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have h1 := Nat.le_of_dvd (Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (δ i₀)⁻¹, N₁.inv_mem hi₀, 1, fun b => Iff.rfl, (mul_one _).symm⟩⟩) hd
    have h2 := Finset.card_le_univ (Finset.univ.filter
      fun i => ∃ n ∈ N₁, ∃ s, HE.CKeeps s W ∧ (δ i)⁻¹ = n * s)
    rw [← Nat.card_eq_fintype_card] at h2
    omega
  · intro g hg y hyN hyP hyK
    have hy1 : y ∈ N₁ := PlaceActionConjDegree.mem_of_isProRElement_of_relIndex_lt N N₁ hN₁ hr hpos hlt y hyN hyP
    obtain ⟨ι, _, δ, hδN, -, -, hsum⟩ := transferCharacterFun_eq_sum hch hle hy1
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i _
    have hy' : (δ i)⁻¹ * y * (δ i)⁻¹⁻¹ ∈ N₁ := hN₁.2.conj_mem y hy1 _
    rw [inv_inv] at hy'
    have hK' : HE.CKeeps ((δ i)⁻¹ * y * (δ i)⁻¹⁻¹) (HE.act (δ i)⁻¹ (HE.act g W)) :=
      ProRElementsKeptPlaces.keeps_conj hyK _
    rw [inv_inv, ← PlaceActionConjDegree.act_mul] at hK'
    apply (hkey ((δ i)⁻¹ * g) _ hy' hK').1
    intro n hn s hs he
    apply hg
    rw [inv_mul_eq_iff_eq_mul.1 he]
    exact N.mul_mem (hδN i) (N.mul_mem (hle hn) (hS s hs))

end G
end PadicSections
