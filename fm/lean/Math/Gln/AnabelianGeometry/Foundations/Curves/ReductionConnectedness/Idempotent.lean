import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.ReductionPlace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

theorem self_mem_adjoinIntegralClosure {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (z : L) :
    z ∈ adjoinIntegralClosure (k₁ := k₁) z :=
  isIntegral_algebraMap (x := (⟨z, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k₁ {z}))

theorem GrdNineCIdE_one {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (z t : L) (n : Ideal (integralGaussSubring O z t)) (hn : n.IsMaximal) (b : integralGaussSubring O z t) (c c' : O)
    (hc : b - ⟨_, GrdNineCIdD_cS O z t c⟩ ∈ n) (hc' : b - ⟨_, GrdNineCIdD_cS O z t c'⟩ ∈ n) :
    IsLocalRing.residue O c = IsLocalRing.residue O c' := by
  by_contra hne
  have hne' : IsLocalRing.residue O (c - c') ≠ 0 := by rw [map_sub]; exact sub_ne_zero.2 hne
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hne'
  have hmem : (⟨_, GrdNineCIdD_cS O z t (c - c')⟩ : integralGaussSubring O z t) ∈ n := by
    have e : (⟨_, GrdNineCIdD_cS O z t (c - c')⟩ : integralGaussSubring O z t) =
        (b - ⟨_, GrdNineCIdD_cS O z t c'⟩) - (b - ⟨_, GrdNineCIdD_cS O z t c⟩) := by
      apply Subtype.ext
      show algebraMap k₁ L ((c - c' : O) : k₁) =
        ((b : L) - algebraMap k₁ L (c' : k₁)) - ((b : L) - algebraMap k₁ L (c : k₁))
      have : ((c - c' : O) : k₁) = (c : k₁) - (c' : k₁) := rfl
      rw [this, map_sub]; ring
    rw [e]; exact n.sub_mem hc' hc
  obtain ⟨u, hu'⟩ := hu.exists_left_inv
  apply hn.ne_top
  rw [Ideal.eq_top_iff_one]
  have e1 : (1 : integralGaussSubring O z t) =
      ⟨_, GrdNineCIdD_cS O z t u⟩ * ⟨_, GrdNineCIdD_cS O z t (c - c')⟩ := by
    apply Subtype.ext
    show (1 : L) = algebraMap k₁ L (u : k₁) * algebraMap k₁ L ((c - c' : O) : k₁)
    rw [← map_mul]
    have : (u : k₁) * ((c - c' : O) : k₁) = ((u * (c - c') : O) : k₁) := rfl
    rw [this, hu']
    simp
  rw [e1]
  exact n.mul_mem_left _ hmem

theorem GrdNineCIdem_of (hInt : IntegralOverPolynomialRing) : ExistsIndicatorReduction := by
  intro k₁ L _ _ _ p O z hS ι _ Wv Fb _ _ res hD I hno
  have hW := hD.2.1
  have hzS : z ∈ integralGaussSubring O z z := ⟨self_mem_adjoinIntegralClosure z, fun W hW' => gauss_parameter_mem hW'⟩
  let φ : ∀ i, integralGaussSubring O z z →+* Fb i := fun i => grdNineCPhi O z z (hW i) (res i)
  have hplace : ∀ i (n : Ideal (integralGaussSubring O z z)), n.IsMaximal → RingHom.ker (φ i) ≤ n →
      ∃ x : HPlace (IsLocalRing.ResidueField O) (Fb i), ∀ b : integralGaussSubring O z z, ∃ c : O,
        b - ⟨_, GrdNineCIdD_cS O z z c⟩ ∈ n ∧
        x.1.valuation (res i ⟨b, integralGaussSubring_le (hW i) b.2⟩ - algebraMap _ (Fb i) (IsLocalRing.residue O c)) < 1 :=
    fun i n hn hk => GrdNineCIdD_place hS.1 O z z (hW i) (hD.2.2.2 i).2.2.2 (res i)
      (hD.2.2.2 i).2.2.1 hzS
      (GrdNineCIdC_trans O (hW i) (res i) (hD.2.2.2 i).2.1 (hD.2.2.2 i).2.2.1)
      (fun b hb => hInt k₁ L p O z hS b hb) n hn hk
  let J₁ : Ideal (integralGaussSubring O z z) := (Finset.univ.filter (· ∈ I)).inf (fun i => RingHom.ker (φ i))
  let J₂ : Ideal (integralGaussSubring O z z) := (Finset.univ.filter (· ∉ I)).inf (fun i => RingHom.ker (φ i))
  have htop : J₁ ⊔ J₂ = ⊤ := by
    by_contra h
    obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨i, hi, hki⟩ := (Ideal.IsPrime.inf_le' hn.isPrime).1 (le_sup_left.trans hle)
    obtain ⟨j, hj, hkj⟩ := (Ideal.IsPrime.inf_le' hn.isPrime).1 (le_sup_right.trans hle)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨x, hx⟩ := hplace i n hn hki
    obtain ⟨y, hy⟩ := hplace j n hn hkj
    have key : ∀ b : integralGaussSubring O z z, ∃ c : O, GrdAt O Wv Fb res i x b c ∧ GrdAt O Wv Fb res j y b c := by
      intro b
      obtain ⟨c, hcn, hcx⟩ := hx b
      obtain ⟨c', hcn', hcy⟩ := hy b
      have hres := GrdNineCIdE_one O z z n hn b c c' hcn hcn'
      exact ⟨c, ⟨integralGaussSubring_le (hW i) b.2, hcx⟩, ⟨integralGaussSubring_le (hW j) b.2, by rw [hres]; exact hcy⟩⟩
    apply hno ⟨i, x⟩ ⟨j, y⟩ hi hj
    left
    obtain ⟨cz, hz1, hz2⟩ := key ⟨z, hzS⟩
    exact ⟨⟨cz, hz1⟩, ⟨cz, hz2⟩, fun b hb => key ⟨b, hb⟩⟩
  have h1 : (1 : integralGaussSubring O z z) ∈ J₁ ⊔ J₂ := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.1 h1
  refine ⟨y₂, y₂.2, fun i h => ?_⟩
  have hφ : res i ⟨y₂, h⟩ = φ i y₂ := rfl
  rw [hφ]
  split_ifs with hi
  · have h0 : φ i y₁ = 0 := RingHom.mem_ker.1
      (Finset.inf_le (f := fun i => RingHom.ker (φ i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) hy₁)
    have e := congrArg (φ i) hsum
    rwa [map_add, map_one, h0, zero_add] at e
  · exact RingHom.mem_ker.1
      (Finset.inf_le (f := fun i => RingHom.ker (φ i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) hy₂)

end G
end PadicSections
