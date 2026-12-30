import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualSums.InductionTransitivity
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.SolvableCase
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisClosureInductionLayers
open ArtinGalois.Pair ArtinGalois.Aut ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open DworkFamily.St (Fld)

section gen
variable {F : Type} [Field F] [NumberField F]

theorem virtual_of_ae_eq {a b : Dat F} (h : EqAtAlmostAllPlaces a b) (hb : IsVirtualSum b) : IsVirtualSum a := by
  obtain ⟨r, f, n, hf, hA⟩ := hb
  exact ⟨r, f, n, hf, ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans h hA⟩

theorem virtual_int_combination {k : ℕ} (z : Fin k → ℤ) (a : Fin k → Dat F) (h : ∀ i, IsVirtualSum (a i)) :
    IsVirtualSum fun v m => ∑ i, (z i : ℂ) * a i v m := by
  choose r f n hf hA using h
  let e : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) := finSigmaFinEquiv
  refine ⟨∑ i, r i, fun j => f (e.symm j).1 (e.symm j).2, fun j => z (e.symm j).1 * n (e.symm j).1 (e.symm j).2,
    fun j => hf _ _, ?_⟩
  filter_upwards [eventually_all.2 hA] with v hv m hm
  have h2 : ∀ i, (z i : ℂ) * a i v m = ∑ j, ((z i * n i j : ℤ) : ℂ) * cuspFormDatum (f i j) v m := fun i => by
    rw [hv i m hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  exact ArtinGaloisProofs.SolvableBaseChangeClauses.reindex e fun i j => ((z i * n i j : ℤ) : ℂ) * cuspFormDatum (f i j) v m

theorem virtual_sumDatum {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) : IsVirtualSum (isobaricSumDatum S) :=
  ⟨S.r, S.f, fun _ => 1, hS.2, Eventually.of_forall fun v m _ => by
    rw [ArtinGaloisProofs.SolvableBaseChangeClauses.isobaric_data_of_isSum hS]; simp⟩

theorem sumDatum_single_form (g : RamanujanSelberg.Form F) : isobaricSumDatum (single g) = cuspFormDatum g := by
  funext v m
  show (∑ _i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum g v m) = _
  simp

theorem single_rank (g : RamanujanSelberg.Form F) : (single g).rank = g.n := by
  show (∑ _i : Fin 1, g.n) = g.n
  simp

theorem ofForm_sph {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : Sph f.φ := by
  obtain ⟨-, π, ψ, ⟨-, -, hev⟩, -⟩ := h
  exact hev.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩

theorem deg_pow {x : LocalCorrespondence.LF} (w : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (w ^ m) = m * LocalCorrespondence.LF.deg w := by
  induction m with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ, show LocalCorrespondence.LF.deg (w ^ k * w) = LocalCorrespondence.LF.deg (w ^ k) + LocalCorrespondence.LF.deg w from rfl, ih]
    push_cast; ring

theorem exists_deg (hL : LocalCorrespondence.LLC) (x : LocalCorrespondence.LF) (m : ℕ) :
    ∃ w : x.W, LocalCorrespondence.LF.deg w = -(m : ℤ) := by
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 x).2.2
  exact ⟨Φ ^ m, by rw [deg_pow, hΦ]; ring⟩

end gen

theorem virtual_induced_character (hM : Main) (hB : Base) (hD : BrauerD) {F : Fld} [NumberField F] (hH : CharacterInductionHypothesis F)
    (E : Fld) [NumberField E] (h : F ≤ E) (χ : RamanujanSelberg.Form E) (hn : χ.n = 1) (hχ : Sph χ.φ) :
    IsVirtualSum (ArtinGalois.InducedConverseTheorem.inductionAlongInclusion h (cuspFormDatum χ)) := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨L, hLn, hEL, hG⟩ := exists_galois E
  obtain ⟨k, n, M, hMn, hEM, ξ, hξ, h1, -⟩ := hD a ε r hL E L hEL (galOver_of hEL hG)
  letI := ArtinGalois.alg h
  have hv : ∀ i, IsVirtualSum (ind F (ArtinGalois.InducedConverseTheorem.inductionAlongInclusion (hEM i) (cuspFormDatum (ξ i)) * cuspFormDatum χ)) := by
    intro i
    letI := ArtinGalois.alg (hEM i)
    letI := ArtinGalois.alg (h.trans (hEM i))
    haveI : IsScalarTower F E (M i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨g, hg⟩ := hM.norm E (M i) χ hn hχ
    have hw : WeakBC χ (single g) := hg.1
    have hs := (hB.dict E (M i)).2.2.2 _ _ hw
    have hgA := ((hB.dict E (M i)).2.1 _ _ hχ hs).1 hw
    have hgn : g.n = 1 := (single_rank g).symm.trans (hw.2.2.1.trans hn)
    have hgs : Sph g.φ := hs.2 ⟨0, Nat.one_pos⟩
    obtain ⟨g', hg's, hg'n, hg'A⟩ := (hB.tw (M i)).1 g (ξ i) hgs (hξ i).2.1.2.1 (hξ i).2.1.1
    obtain ⟨S, hS⟩ := hH (M i) (h.trans (hEM i)) (layer_of hG (hξ i).1) g' hg's (hg'n.trans hgn)
    have hSs := (hB.dict F (M i)).2.2.1 _ _ hS
    have hSA := ((hB.dict F (M i)).1 _ _ hg's hSs).1 hS
    refine virtual_of_ae_eq ?_ (virtual_sumDatum hSs)
    refine ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans ?_ (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_symm hSA)
    rw [← ind_ind (F := F) (K := E) (M := M i) (cuspFormDatum g')]
    refine ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := F) ?_
    refine ArtinGaloisProofs.SolvableBaseChangeClauses.ae_trans (b := ind E (cuspFormDatum (ξ i) * res (M i) (cuspFormDatum χ))) ?_ (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := E) ?_)
    · exact Eventually.of_forall fun v m hm => ((hB.adj E (M i)).2.2.2.1 _ _ v m hm).symm
    · filter_upwards [hg'A, hgA] with v e1 e2 m hm
      rw [e1 m hm, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ← e2 m hm, sumDatum_single_form, mul_comm]
  refine virtual_of_ae_eq ?_ (virtual_int_combination n _ hv)
  show EqAtAlmostAllPlaces (ind F (cuspFormDatum χ)) _
  rw [← ind_sum (F := F) (fun i => (n i : ℂ)) fun i => ArtinGalois.InducedConverseTheorem.inductionAlongInclusion (hEM i) (cuspFormDatum (ξ i)) * cuspFormDatum χ]
  refine ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := F) ?_
  filter_upwards [h1] with v hv m hm
  simp only [Pi.mul_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [hv m hm]
  simp

end ArtinGaloisProofs.GaloisClosureInductionLayers
