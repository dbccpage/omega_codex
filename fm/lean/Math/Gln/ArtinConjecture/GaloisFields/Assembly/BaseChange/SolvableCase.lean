import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SolvableBaseChangeClauses
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem isobaric_data_of_isSum {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) (v : RamanujanSelberg.Pl F) (m : ℕ) : isobaricSumDatum S v m = ∑ i, cuspFormDatum (S.f i) v m := by
  simp [isobaricSumDatum, hS.1 _]

theorem reindex {ι : Type} [Fintype ι] {N : ℕ} {k : ι → ℕ} (e : (Σ i, Fin (k i)) ≃ Fin N) (f : ∀ i, Fin (k i) → ℂ) :
    ∑ i, ∑ j, f i j = ∑ j, f (e.symm j).1 (e.symm j).2 := by
  rw [← Fintype.sum_sigma' f]
  exact (e.symm.sum_comp fun p : Σ i, Fin (k i) => f p.1 p.2).symm

theorem sum_auto {r : ℕ} (a : Fin r → Dat F) (h : ∀ i, Auto (a i)) : Auto fun v m => ∑ i, a i v m := by
  choose S hS hA using h
  let e : (Σ i, Fin (S i).r) ≃ Fin (∑ i, (S i).r) := finSigmaFinEquiv
  let T : RamanujanSelberg.RealIsobaricSum F := ⟨∑ i, (S i).r, fun j => (S (e.symm j).1).f (e.symm j).2, fun _ => 0⟩
  have hT : IsSum T := ⟨fun _ => rfl, fun j => (hS (e.symm j).1).2 _⟩
  refine ⟨T, hT, ?_⟩
  filter_upwards [eventually_all.2 hA] with v hv m hm
  rw [isobaric_data_of_isSum hT]
  rw [Finset.sum_congr rfl fun i _ => (hv i m hm).trans (isobaric_data_of_isSum (hS i) v m)]
  exact reindex e fun i j => cuspFormDatum ((S i).f j) v m

theorem ae_res {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res K a) (res K b) := by
  filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) h] with w hw m hm
  exact hw _ (Nat.mul_pos (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w) hm)

theorem ae_ind {b b' : Dat K} (h : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (ind F b) (ind F b') := by
  have hfin := (Filter.eventually_cofinite.1 h).image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)
  filter_upwards [hfin.compl_mem_cofinite] with v hv m hm
  refine finsum_mem_congr rfl fun w hw => ?_
  split_ifs with hd
  · congr 1
    by_contra hne
    exact hv ⟨w, fun hall => hne (hall _ (Nat.div_pos (Nat.le_of_dvd hm hd) (Ideal.inertiaDeg_pos _ _))), hw⟩
  · rfl

theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h, h'] with v x y m hm
  exact (x m hm).trans (y m hm)

theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := by
  filter_upwards [h] with v x m hm
  exact (x m hm).symm

theorem ind_sum {r : ℕ} (b : Fin r → Dat K) :
    ind F (fun w m => ∑ i, b i w m) = fun v m => ∑ i, ind F (b i) v m := by
  funext v m
  simp only [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [Finset.mul_sum]

theorem auto_ind (hD : WeakTransferIffDataEq) (h1 : RamanujanSelberg.C1 F K) {b : Dat K} (hb : Auto b) : Auto (ind F b) := by
  obtain ⟨S, hS, hA⟩ := hb
  obtain ⟨T, hT, hTA⟩ := sum_auto (fun i => ind F (cuspFormDatum (S.f i))) fun i => by
    obtain ⟨T, hr, hU, hsat, -⟩ := h1 (S.f i)
    have hw : WeakInd (S.f i) T := ⟨hS.2 i, hU, hr, Filter.Eventually.of_forall fun v b hb => hsat v b hb⟩
    have hs := (hD F K).2.2.1 _ _ hw
    exact ⟨T, hs, ae_symm (((hD F K).1 _ _ (hS.2 i) hs).1 hw)⟩
  refine ⟨T, hT, ae_trans (ae_ind (F := F) hA) ?_⟩
  rw [show isobaricSumDatum S = fun w m => ∑ i, cuspFormDatum (S.f i) w m from funext₂ (isobaric_data_of_isSum hS), ind_sum]
  exact hTA

theorem auto_res (hD : WeakTransferIffDataEq) (h6 : RamanujanSelberg.BaseChangeExists F K) {a : Dat F} (ha : Auto a) : Auto (res K a) := by
  obtain ⟨S, hS, hA⟩ := ha
  obtain ⟨T, hT, hTA⟩ := sum_auto (fun i => res K (cuspFormDatum (S.f i))) fun i => by
    obtain ⟨T, hr, hU, hsat, -⟩ := h6 (S.f i)
    have hw : WeakBC (S.f i) T := ⟨hS.2 i, hU, hr, Filter.Eventually.of_forall fun w a ha => hsat w a ha⟩
    have hs := (hD F K).2.2.2 _ _ hw
    exact ⟨T, hs, ae_symm (((hD F K).2.1 _ _ (hS.2 i) hs).1 hw)⟩
  refine ⟨T, hT, ae_trans (ae_res (K := K) hA) ?_⟩
  rw [show isobaricSumDatum S = fun w m => ∑ i, cuspFormDatum (S.f i) w m from funext₂ (isobaric_data_of_isSum hS)]
  exact hTA

theorem exists_baseChange_unramified (hM : Main) (hD : WeakTransferIffDataEq) (hNP : NearPar) (h6 : RamanujanSelberg.BaseChangeExists F K) (g : RamanujanSelberg.Form F) (hg : Sph g.φ) :
    ∃ S : RamanujanSelberg.RealIsobaricSum K, IsSum S ∧ EqAtAlmostAllPlaces (isobaricSumDatum S) (res K (cuspFormDatum g)) ∧
      ∀ (w : RamanujanSelberg.Pl K) i, Unr (w.under (𝓞 F)) g.φ → Unr w (S.f i).φ := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φ, θ, hθ, -⟩ := (hM.comp a ε r hL F (single g) fun _ => hg).1
  obtain ⟨-, -, hu, g', hg', hn, hg'u⟩ := hNP a ε r hL F g _ (hθ ⟨0, Nat.one_pos⟩)
  obtain ⟨S, hr, hU, hsat, -⟩ := h6 g'
  have hw : WeakBC g' S := ⟨hg', hU, hr, Filter.Eventually.of_forall fun w a ha => hsat w a ha⟩
  have hS := (hD F K).2.2.2 _ _ hw
  refine ⟨S, hS, ae_trans (((hD F K).2.1 _ _ hg' hS).1 hw) (ae_res (K := K) (ae_symm hn)), fun w i hun => ?_⟩
  obtain ⟨a', ha'⟩ := hg'u _ ((hu _).2 hun)
  obtain ⟨b, hb, -⟩ := hsat w a' ha'
  exact ⟨hS.2 i, (S.f i).φ, Submodule.subset_span ⟨hS.2 i, (S.f i).cusp,
    Filter.Eventually.of_forall fun _ _ h => h⟩, (S.f i).cusp.ne, b i, hb i⟩

theorem clauses (hM : Main) (hF : IsTotallyComplex F ∨ SolubleTowers.Admissible F) (ht : SolubleTowers.IsTower F K) :
    RamanujanSelberg.C1 F K ∧ RamanujanSelberg.BaseChangeExists F K := by
  rcases hF with hF | hF
  · exact (hM.ac.1 F K).1 ht
  · exact (hM.ac.2 F K hF).1 ht

end ArtinGaloisProofs.SolvableBaseChangeClauses

open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.E ArtinGalois.BaseChangeIntermediate

theorem ArtinGalois.EN.solvable_baseChange_reduction : ArtinGalois.EN.TowerBaseChangeReduction₂ := by
  intro hM hD _ hNP F K _ _ _ _ _ hF
  refine ⟨fun ht => ⟨fun a ha => ArtinGaloisProofs.SolvableBaseChangeClauses.auto_res hD (ArtinGaloisProofs.SolvableBaseChangeClauses.clauses hM hF ht).2 ha,
    fun b hb => ArtinGaloisProofs.SolvableBaseChangeClauses.auto_ind hD (ArtinGaloisProofs.SolvableBaseChangeClauses.clauses hM hF ht).1 hb⟩, ?_⟩
  intro σ _ g hg M _ _ _ ht
  exact ArtinGaloisProofs.SolvableBaseChangeClauses.exists_baseChange_unramified hM hD hNP (ArtinGaloisProofs.SolvableBaseChangeClauses.clauses hM hF ht).2 g hg.1
