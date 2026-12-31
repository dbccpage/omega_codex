import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ReductionPlace
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ClassCounting
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem generator_mem_grdB {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (z : F) : z ∈ gaussIntegralClosure O z := by
  refine ⟨?_, fun W hW => ?_⟩
  · change IsIntegral (Algebra.adjoin k₁ {z}) z
    have := isIntegral_algebraMap (R := Algebra.adjoin k₁ {z}) (A := F)
      (x := ⟨z, Algebra.subset_adjoin (Set.mem_singleton z)⟩)
    exact this
  · have h := hW.2 Polynomial.X (fun i => by
        rw [Polynomial.coeff_X]; split_ifs
        · exact O.one_mem
        · exact O.zero_mem)
      ⟨1, by rw [Polynomial.coeff_X_one, map_one]⟩
    rw [Polynomial.aeval_X] at h
    exact (W.valuation_le_one_iff z).1 h.le

theorem genusBoundOnPoints_holds : GenusBoundOnPoints := by
  intro k₁ F _ _ _ p O z hset ι _ Wv hinj hG hcov g hg gv hgv cl hd hE hS
  have hov : ∀ i, valuationLiesOverAlong (algebraMap k₁ F) O (Wv i) := fun i c => by
    rw [← (hG i).1]; rfl
  letI inst : ∀ i, Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (Wv i)) :=
    fun i => (grdOneResHom (algebraMap k₁ F) O (Wv i) (hov i)).toAlgebra
  have hcomp : ∀ i (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ F c ∈ Wv i),
      IsLocalRing.residue (Wv i) ⟨_, h⟩ =
        algebraMap _ (IsLocalRing.ResidueField (Wv i)) (IsLocalRing.residue O ⟨c, hc⟩) := by
    intro i c hc h
    show _ = grdOneResHom (algebraMap k₁ F) O (Wv i) (hov i) _
    simp only [grdOneResHom, IsLocalRing.ResidueField.map_residue]
    rfl
  have hdata : GrdData O z Wv (fun i => IsLocalRing.ResidueField (Wv i))
      (fun i => IsLocalRing.residue (Wv i)) := by
    refine ⟨hinj, hG, hcov, fun i => ⟨IsLocalRing.residue_surjective, fun a => ?_, hcomp i, ?_⟩⟩
    · rw [IsLocalRing.residue_eq_zero_iff]; exact (Wv i).valuation_lt_one_iff a
    · obtain ⟨h, hf, _⟩ := hgv i; exact hf
  have hgv' : ∀ i, IsGenus (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (Wv i)) (gv i) :=
    fun i => by obtain ⟨h, _, hgg⟩ := hgv i; exact hgg
  have hpt : ∀ u : pointsBelowGaussRings O z, ∃ i, (u : ValuationSubring F) < Wv i := fun u => by
    obtain ⟨_, W, hW, hlt⟩ := u.2; obtain ⟨i, rfl⟩ := hcov W hW; exact ⟨i, hlt⟩
  let pl : ∀ (u : pointsBelowGaussRings O z) (i : ι), (u : ValuationSubring F) < Wv i →
      GrdPt O (fun i => IsLocalRing.ResidueField (Wv i)) := fun u i hu =>
    ⟨i, residueFieldPlaceOfPoint O (Wv i) (hcomp i) u hu u.2.1⟩
  let ψ : pointsBelowGaussRings O z → GrdPt O (fun i => IsLocalRing.ResidueField (Wv i)) := fun u =>
    pl u (Classical.choose (hpt u)) (Classical.choose_spec (hpt u))
  have hplinj : ∀ (u u' : pointsBelowGaussRings O z) i j (hu : (u : ValuationSubring F) < Wv i)
      (hu' : (u' : ValuationSubring F) < Wv j), pl u i hu = pl u' j hu' → u = u' := by
    intro u u' i j hu hu' he
    obtain rfl : i = j := congrArg Sigma.fst he
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 he).2
    exact Subtype.ext (residueFieldPlaceOfPoint_injective O (Wv i) (hcomp i) u u' hu hu' u.2.1 u'.2.1 h2)
  have hψinj : Function.Injective ψ := fun u u' he => hplinj u u' _ _ _ _ he
  have hfwd : ∀ (u : pointsBelowGaussRings O z) i (hu : (u : ValuationSubring F) < Wv i) b c (hc : c ∈ O),
      hasValueAtPoint (u : ValuationSubring F) b c →
      GrdAt O Wv (fun i => IsLocalRing.ResidueField (Wv i)) (fun i => IsLocalRing.residue (Wv i))
        (pl u i hu).1 (pl u i hu).2 b ⟨c, hc⟩ := fun u i hu b c hc h =>
    residueFieldPlaceOfPoint_valuation_sub_lt_one O (Wv i) (hcomp i) u hu u.2.1 b c hc h
  have hfin : ∀ (u : pointsBelowGaussRings O z) i (hu : (u : ValuationSubring F) < Wv i),
      GrdFin O z Wv (fun i => IsLocalRing.ResidueField (Wv i)) (fun i => IsLocalRing.residue (Wv i))
        (pl u i hu) → z ∈ (u : ValuationSubring F) := fun u i hu h => by
    obtain ⟨c, hc⟩ := h
    exact mem_of_residueFieldPlace_valuation_lt_one O (Wv i) (hcomp i) u hu u.2.1 z c hc
  have hsame : ∀ u u' : pointsBelowGaussRings O z, samePointClass O z u u' →
      GrdSame O z Wv (fun i => IsLocalRing.ResidueField (Wv i)) (fun i => IsLocalRing.residue (Wv i))
        (ψ u) (ψ u') := by
    intro u u' h
    rcases h with ⟨hz, hz', hb⟩ | ⟨hz, hz', hb⟩
    · left
      obtain ⟨cz, hcz, hzu, hzu'⟩ := hb z (generator_mem_grdB O z)
      refine ⟨⟨⟨cz, hcz⟩, hfwd u _ _ z cz hcz hzu⟩, ⟨⟨cz, hcz⟩, hfwd u' _ _ z cz hcz hzu'⟩,
        fun b hbB => ?_⟩
      obtain ⟨c, hc, h1, h2⟩ := hb b hbB
      exact ⟨⟨c, hc⟩, hfwd u _ _ b c hc h1, hfwd u' _ _ b c hc h2⟩
    · right
      refine ⟨fun h => hz (hfin u _ _ h), fun h => hz' (hfin u' _ _ h), fun b hbB => ?_⟩
      obtain ⟨c, hc, h1, h2⟩ := hb b hbB
      exact ⟨⟨c, hc⟩, hfwd u _ _ b c hc h1, hfwd u' _ _ b c hc h2⟩
  obtain ⟨cl', hd', hcl', hsum⟩ := exists_partition_image_sum_card_sub_one_le cl hd (pointsBelowGaussRings O z) hE ψ hψinj
  have hS' : ∀ K ∈ cl', ∀ P ∈ K, ∀ Q ∈ K,
      GrdSame O z Wv (fun i => IsLocalRing.ResidueField (Wv i)) (fun i => IsLocalRing.residue (Wv i))
        P Q := by
    intro K' hK' P hP Q hQ
    obtain ⟨K, hK, hK'K⟩ := hcl' K' hK'
    obtain ⟨u, hu, rfl⟩ := hK'K P hP
    obtain ⟨u', hu', rfl⟩ := hK'K Q hQ
    exact hsame u u' (hS K hK u hu u' hu')
  have := GrdNineB_holds k₁ F p O z hset ι Wv (fun i => IsLocalRing.ResidueField (Wv i))
    (fun i => IsLocalRing.residue (Wv i)) hdata g hg gv hgv' cl' hd' hS'
  linarith

end G
end PadicSections
