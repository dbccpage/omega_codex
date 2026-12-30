import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.DiscPointProducts
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.AgreementModuloFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem discPointClassesDense_of_weilBoundSetting (hN1 : N1) (hW1 : W1) : DiscPointClassesDense := by
  intro l f r _ k ρ R Ω κ F _ _ _ _ _ P b M τ S X z n δ hδ
  have hN := hN1 S.K S.C.toCe
  have hA : IsAlgClosed Ω := X.pl.1.1.ff.1
  obtain ⟨z0, hz0h, hz0, -, e0⟩ := ((hN.2.2 1 zero_le_one).1 _).1 (z.1 n).2
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  choose ap hap1 hap2 hap3 using exists_approx_norm_sub_le_and_norm_le b (min δ (1 / 2)) hδ'
  let g : LaurentCoefficientFamily r ℂ_[l] := fun j i => b.j (ap (S.C.co z0 j i))
  have hco0 := fun j i => ((S.C.nr z0 ‖z0‖ (norm_nonneg _)).1 le_rfl) j i
  have hex : ∃ x, S.C.co x = g := by
    rw [S.C.rg]
    refine ⟨⟨‖z0‖, fun j i => (hap2 _).trans (hco0 j i)⟩, fun j => ?_⟩
    have h0 := ((S.C.rg (S.C.co z0)).1 ⟨z0, rfl⟩).2 j
    exact squeeze_zero_norm (fun i => hap2 _) (by simpa using h0.norm)
  have hco1 : S.C.co (S.C.of g) = g := epsilon_spec hex
  have hz1h : S.C.h (S.C.of g) = S.C.of g := by
    obtain ⟨h1, h2⟩ := (S.C.ft z0).2.2.2.1 hz0h
    refine (S.C.ft _).2.2.2.2 ⟨fun j i hi => ?_, fun p hp => ?_⟩
    · rw [hco1]; exact hap3 _ (h1 j i hi)
    · unfold po at *; rw [hco1]; exact hap3 _ (h2 p hp)
  have hz1 : ‖S.C.of g‖ < 1 := by
    refine lt_of_le_of_lt ((S.C.nr _ ‖z0‖ (norm_nonneg _)).2 fun j i => ?_) hz0
    rw [hco1]; exact (hap2 _).trans (hco0 j i)
  have hd : ‖z0 - S.C.of g‖ ≤ min δ (1 / 2) := by
    refine (S.C.nr _ _ hδ'.le).2 fun j i => ?_
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, hco1, norm_sub_rev]
    exact hap1 _
  let F' : Subfield ℂ_[l] := b.j.fieldRange
  have hF' : IsAlgClosed F' := by
    have e : Ω ≃+* F' := RingEquiv.ofBijective b.j.rangeRestrictField
      ⟨fun x y h => b.j.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
        exact ⟨x, rfl⟩⟩
    exact IsAlgClosed.of_ringEquiv Ω F' e
  obtain ⟨Nw, hNw, hW⟩ := hW1 r (IntegerSubring₃ k) S.D
  obtain ⟨y, hy, hprod⟩ := hW ℂ_[l] S.K S.C F' (S.C.of g) hF' hz1h hz1 (fun j i => by
    rw [hco1]; exact RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
  rw [← Fintype.prod_prod_type'] at hprod
  obtain ⟨-, x, hx, ex⟩ := isUnit_prod_pt_and_exists_io_eq_cl hN1 X Finset.univ Prod.fst (fun p => y p.1 p.2) (fun p _ => by
    obtain ⟨h1, h2⟩ := hy p.1 p.2
    refine ⟨?_, RingHom.mem_fieldRange.1 h1⟩
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.pos_iff_ne_zero.1 hNw)).1 (h2.trans_lt hz1))
  refine ⟨x, hx, ?_⟩
  rw [ex, show (∏ p ∈ Finset.univ, S.C.pt (Prod.fst p) ((fun p => y p.1 p.2) p)) = 1 + S.C.of g from hprod.symm]
  show (z.1 n).1 - _ ∈ _
  rw [e0]
  exact (ringClassFiltration_mono S.C.toCe (min_le_left _ _))
    (((hN.2.2 _ hδ'.le).2 z0 _ hz0h hz1h hz0 hz1).2 hd)
end PadicSections.G.LocalCurveModels
