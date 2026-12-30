import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.GammaShifts
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entLocC
open ArtinGalois.Par

theorem fibFin {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] (h : k ≤ K) (v : RamanujanSelberg.Pl k) :
    letI := ArtinGalois.alg h
    {w : RamanujanSelberg.Pl K | w.under (𝓞 k) = v}.Finite := by
  let _ := ArtinGalois.alg h
  have := v.isMaximal
  have hf := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  exact (hf.preimage (f := fun w : RamanujanSelberg.Pl K => w.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h).subset
    fun w hw => show w.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) from
      ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩⟩

theorem rank_eq {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] (h : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (SK : RamanujanSelberg.RealIsobaricSum K) (hBC : ArtinGalois.EntirenessBoundedConductor.IsBC h t SK) (N : ℕ)
    (ht : ∀ v, (t v).card = N) : SK.rank = N := by
  let _ := ArtinGalois.alg h
  have : Infinite (RamanujanSelberg.Pl K) := ArtinGaloisProofs.e_e51.infinite_places₄ K
  have hfin : {w : RamanujanSelberg.Pl K | w.under (𝓞 k) ∈ S}.Finite := by
    have e : {w : RamanujanSelberg.Pl K | w.under (𝓞 k) ∈ S} = ⋃ v ∈ S, {w : RamanujanSelberg.Pl K | w.under (𝓞 k) = v} := by
      ext w; simp
    rw [e]
    exact S.finite_toSet.biUnion fun v _ => fibFin h v
  obtain ⟨w, hw, hwS⟩ := (hBC.and hfin.eventually_cofinite_notMem).exists
  obtain ⟨b, hb, ha⟩ := hw ⟨w.under (𝓞 k), hwS⟩ rfl
  have hc := congrArg Multiset.card ha
  rw [Multiset.card_map, ht, Multiset.card_sum] at hc
  rw [hc, RamanujanSelberg.RealIsobaricSum.rank]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.card_map, (hb i).1]

def AllowedShiftMultisets (Z : Finset ℂ) (B : ℕ) : Finset (Multiset ℂ) :=
  ((Finset.range (B + 1)).biUnion fun n => (Z.sym n).image fun s : Sym ℂ n => s.1).filter
    fun μ => (∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) ∧ 2 * μ.card ≤ B

theorem isAllowedGammaShifts_Gs (Z : Finset ℂ) (N C : ℕ) : ArtinGalois.InducedOftenGood.IsAllowedGammaShifts (AllowedShiftMultisets Z (N * C)) N C := by
  intro μ hμ
  exact (Finset.mem_filter.1 hμ).2

theorem mem_allowedShiftMultisets {Z : Finset ℂ} {B : ℕ} {μ : Multiset ℂ} (hZ : ∀ m ∈ μ, m ∈ Z)
    (hre : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) (hc : 2 * μ.card ≤ B) : μ ∈ AllowedShiftMultisets Z B := by
  have h1 : (⟨μ, rfl⟩ : Sym ℂ μ.card).1 ∈ (Z.sym μ.card).image (fun s : Sym ℂ μ.card => s.1) :=
    Finset.mem_image_of_mem _ (Finset.mem_sym_iff.2 fun a ha => hZ a ha)
  exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨μ.card, Finset.mem_range.2 (by omega), h1⟩, hre, hc⟩

def PossibleShifts {K : Type} [Field K] [NumberField K] (A Bm : InfinitePlace K → Multiset ℂ) (M : ℕ) : Finset ℂ :=
  Finset.univ.biUnion fun w => (((A w).toFinset ×ˢ (Bm w).toFinset) ×ˢ Finset.Icc (-(M : ℤ)) M).image
    fun p => -(p.1.1 + p.1.2) / 2 + (((p.2 - ⌊(p.1.1 - p.1.2).re⌋).natAbs : ℕ) : ℂ) / 2

theorem mem_possibleShifts {K : Type} [Field K] [NumberField K] (A Bm : InfinitePlace K → Multiset ℂ) (M : ℕ)
    (w : InfinitePlace K) (b : ℤ × ℂ) (hA : b.2 + (b.1 : ℂ) / 2 ∈ A w) (hB : b.2 - (b.1 : ℂ) / 2 ∈ Bm w)
    (a : ℤ) (ha : a.natAbs ≤ M) : -b.2 + (((a - b.1).natAbs : ℕ) : ℂ) / 2 ∈ PossibleShifts A Bm M := by
  refine Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_image.2
    ⟨((b.2 + (b.1 : ℂ) / 2, b.2 - (b.1 : ℂ) / 2), a), ?_, ?_⟩⟩
  · simp only [Finset.mem_product, Multiset.mem_toFinset, Finset.mem_Icc]
    exact ⟨⟨hA, hB⟩, by omega, by omega⟩
  · have e1 : b.2 + (b.1 : ℂ) / 2 - (b.2 - (b.1 : ℂ) / 2) = (b.1 : ℂ) := by ring
    have e2 : ⌊((b.1 : ℂ)).re⌋ = b.1 := by simp
    simp only [e1, e2]
    ring

end ArtinGaloisProofs.entLocC
