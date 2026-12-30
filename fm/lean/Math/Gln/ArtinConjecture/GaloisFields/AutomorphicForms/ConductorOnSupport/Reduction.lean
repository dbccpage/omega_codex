import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

def CCDual : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ τ : LocalCorrespondence.Irr x n) (U : Subgroup (x.G n)), IsCompact (U : Set (x.G n)) →
  σ.IsDual τ → (∃ y : τ.V, y ≠ 0 ∧ ∀ u ∈ U, τ.π u y = y) → ∃ a : σ.V, a ≠ 0 ∧ ∀ u ∈ U, σ.π u a = a

def ConductorOfSumBound : Prop := ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → WeilDeligneDictionary.Conductors → LocalCorrespondence.LLC → AllL fun _ ε _ =>
  ∀ (x : LocalCorrespondence.LF) (n m : ℕ) (d : Fin m → ℕ) (U : ∀ i, WD x (d i)) (V : WD x n),
    WD.IsSum U 0 V → ∑ i, weilDeligneArtinConductor ε (U i) ≤ weilDeligneArtinConductor ε V

def CCPlace : Prop := Tree → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent → WeilDeligneDictionary.Conductors → ∀ r : ℕ, 0 < r → ∃ C0 : ℕ, AllL fun _ ε rec =>
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (v : RamanujanSelberg.Pl k) (L : ℕ), 0 < L →
  ∃ U : Subgroup ((lf v).G r), IsOpen (U : Set ((lf v).G r)) ∧ IsCompact (U : Set ((lf v).G r)) ∧
    (∀ w : RamanujanSelberg.G k r → ℂ, Lev L w → ∀ y ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v y) = w g) ∧
    ∀ σ : LocalCorrespondence.Irr (lf v) r, σ.Generic → (∃ a : σ.V, a ≠ 0 ∧ ∀ u ∈ U, σ.π u a = a) →
      ∃ e : ℕ, Valued.v (L : v.adicCompletion k) ≤ WithZero.exp (-(e : ℤ)) ∧ weilDeligneArtinConductor ε (rec _ r σ) ≤ C0 * e

def CCCarrier : Prop := SMb' → TrMeas → AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ,
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν : Measure (Dat k)) (d : Dat k → ℂ)
    (v : RamanujanSelberg.Pl k) (U : Subgroup ((lf v).G r)), Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w →
    Z.IsWhittakerSpectralMeasure Sg w ν d → v ∈ Sg → (∀ y ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v y) = w g) → IsOpen (U : Set ((lf v).G r)) →
    IsCompact (U : Set ((lf v).G r)) → ∀ᵐ x ∂ν, d x ≠ 0 → ∀ (S : RamanujanSelberg.RealIsobaricSum k) (σ σ' : LocalCorrespondence.Irr (lf v) r),
      IsDatumOfIsobaricSum Sg r S x → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → ∃ y : σ'.V, y ≠ 0 ∧ ∀ u ∈ U, σ'.π u y = y

def CCNorm : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] (L C0 : ℕ) (c e : RamanujanSelberg.Pl k → ℕ), 0 < L →
  (∀ v, Valued.v (L : v.adicCompletion k) ≤ WithZero.exp (-(e v : ℤ))) → (∀ v, c v ≤ C0 * e v) →
  ∏ᶠ v, RamanujanSelberg.q v ^ c v ≤ (L : ℝ) ^ ((C0 * Module.finrank ℚ k : ℕ) : ℝ)

section assembly
variable {F : Type} [Field F] [NumberField F]

theorem _root_.ArtinGaloisProofs.ConductorCarrier.aExp_le {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) {f : RamanujanSelberg.Form F}
    {v : RamanujanSelberg.Pl F} {V : WD (lf v) f.n} (hV : HasFiniteLocalParameter rec v f.φ V) : aExp f v ≤ weilDeligneArtinConductor ε V := by
  unfold aExp
  by_cases hne : {c : ℕ | ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, HasFiniteLocalParameter r v f.φ V → weilDeligneArtinConductor ε V = c}.Nonempty
  · obtain ⟨c, hc⟩ := hne
    exact le_of_le_of_eq (Nat.sInf_le hc) (hc a ε rec hL V hV).symm
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty]
    exact Nat.zero_le _

theorem _root_.ArtinGaloisProofs.ConductorCarrier.val_natCast_le_one (v : RamanujanSelberg.Pl F) (L : ℕ) :
    Valued.v (L : v.adicCompletion F) ≤ 1 := by
  have h : (L : v.adicCompletion F) ∈ v.adicCompletionIntegers F := natCast_mem _ L
  exact (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) (K := F) v).1 h

end assembly

theorem _root_.ArtinGaloisProofs.ConductorCarrier.conductorBoundOfArtinConductor_of_pieces (hD : CCDual) (hSu : ConductorOfSumBound) (hP : CCPlace) (hCa : CCCarrier) (hN : CCNorm) :
    ArtinGalois.AutomorphicHeckeAnalysis.L4.ConductorBoundOfArtinConductor := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.ConductorBoundOfArtinConductor ArtinGalois.AutomorphicHeckeAnalysis.L4.CondCar
  intro hAw hC hT hTr hSMb k _ _ r Z hr
  obtain ⟨a, ε, rec, hL⟩ := hT.llc.2.2.1
  obtain ⟨C0, hC0⟩ := hP hT hAw hC r hr
  obtain ⟨j, hj⟩ := hCa hSMb hTr a ε rec hL k r Z hr
  refine ⟨j, ((C0 * Module.finrank ℚ k : ℕ) : ℝ), by positivity, ?_⟩
  intro Sg w L B ν d hU hH hL0 hLev hSob hSM
  have hPv := fun v => hC0 a ε rec hL k v L hL0
  choose U hUo hUc hUw hUb using hPv
  have hae : ∀ᵐ x ∂ν, ∀ v ∈ Sg, d x ≠ 0 → ∀ (S : RamanujanSelberg.RealIsobaricSum k) (σ σ' : LocalCorrespondence.Irr (lf v) r), IsDatumOfIsobaricSum Sg r S x →
      IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → ∃ y : σ'.V, y ≠ 0 ∧ ∀ u ∈ U v, σ'.π u y = y := by
    rw [Filter.eventually_all_finset]
    intro v hv
    exact hj Sg w L B ν d v (U v) hU hH hL0 hLev hSob hSM hv (hUw v w hLev) (hUo v) (hUc v)
  filter_upwards [hae] with x hx hdx S hS
  have hoff : ∀ v ∉ Sg, ∀ i, aExp (S.f i) v = 0 := by
    intro v hv i
    obtain ⟨hsum, -, -, hsat⟩ := hS
    obtain ⟨A, ⟨bb, hbb, -⟩, -⟩ := hsat v hv
    have hsph : Sph (S.f i).φ := hsum.2 i
    obtain ⟨ψ, hψ, hψ0, hψs⟩ := hbb i
    exact ((hT.conductorInfCharCompat₂ k (S.f i) hsph).1 v).2 ⟨hsph, ψ, hψ, hψ0, _, hψs⟩
  have hloc : ∀ v ∈ Sg, ∃ e : ℕ, Valued.v (L : v.adicCompletion k) ≤ WithZero.exp (-(e : ℤ)) ∧
      ∑ i, aExp (S.f i) v ≤ C0 * e := by
    intro v hv
    obtain ⟨hex, -⟩ := hTr a ε rec hL k r Z hr Sg v hv
    obtain ⟨σ, hσS, hσg, ⟨σ', hσσ'⟩, -⟩ := hex S x hS
    obtain ⟨y, hy0, hyU⟩ := hx v hv hdx S σ σ' hS hσS hσσ'
    obtain ⟨b, hb0, hbU⟩ := hD (lf v) r σ σ' (U v) (hUc v) hσσ' ⟨y, hy0, hyU⟩
    obtain ⟨e, he, hae⟩ := hUb v σ hσg ⟨b, hb0, hbU⟩
    refine ⟨e, he, le_trans ?_ hae⟩
    obtain ⟨Uf, hUf, hsum⟩ := hσS
    have hx0 : (fun i => (S.x i : ℂ)) = 0 := funext fun i => by simp [hS.1.1 i]
    rw [hx0] at hsum
    have h1 := hSu hAw hC hT.llc a ε rec hL (lf v) r S.r (fun i => (S.f i).n) Uf (rec _ r σ) hsum
    exact le_trans (Finset.sum_le_sum fun i _ => ArtinGaloisProofs.ConductorCarrier.aExp_le hL (hUf i)) h1
  choose! e he1 he2 using hloc
  have hq : ∀ i, L4.finiteConductor (S.f i) = ∏ v ∈ Sg, RamanujanSelberg.q v ^ aExp (S.f i) v := by
    intro i
    unfold L4.finiteConductor
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra h
    exact hv (by simp [hoff v h i])
  have hc : ∏ᶠ v, RamanujanSelberg.q v ^ (∑ i, aExp (S.f i) v) = ∏ v ∈ Sg, RamanujanSelberg.q v ^ (∑ i, aExp (S.f i) v) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra h
    exact hv (by simp [hoff v h])
  have hprod : ∏ i, L4.finiteConductor (S.f i) = ∏ᶠ v, RamanujanSelberg.q v ^ (∑ i, aExp (S.f i) v) := by
    rw [hc, Finset.prod_congr rfl (fun i _ => hq i), Finset.prod_comm]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _
  rw [hprod]
  refine hN k L C0 (fun v => ∑ i, aExp (S.f i) v) (fun v => if v ∈ Sg then e v else 0) hL0 ?_ ?_
  · intro v
    by_cases hv : v ∈ Sg
    · simpa [hv] using he1 v hv
    · simpa [hv] using ArtinGaloisProofs.ConductorCarrier.val_natCast_le_one v L
  · intro v
    by_cases hv : v ∈ Sg
    · simpa [hv] using he2 v hv
    · simp [hv, hoff v hv]

end ArtinGalois.AutomorphicHeckeAnalysis
