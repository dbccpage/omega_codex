import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.WeilDeligneSatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalComponent
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memShape
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

variable {F : Type} [Field F] [NumberField F]

theorem rep_eq {n : ℕ} {π π' : AutomorphicRepresentation.Rep F n} (hc : π.Cuspidal) (hc' : π'.Cuspidal)
    (hu : π.Unitary) (hu' : π'.Unitary)
    (h : ∀ᶠ v in cofinite, ∃ a, π.HasSatakeParameters v a ∧ π'.HasSatakeParameters v a) : π = π' := by
  have hV : π.V = π'.V := AutomorphicRepMainTheorems.checks.1.2.2.1 F n π π' hc hc' h
  have hW : π.W = ⊥ := hc.2.1
  have hW' : π'.W = ⊥ := hc'.2.1
  cases π; cases π'
  simp only at hV hW hW'
  subst hV hW hW'
  rfl

theorem rep_sat (f : RamanujanSelberg.Form F) {π : AutomorphicRepresentation.Rep F f.n} (hπ : RepOf f π) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v f.φ a) : π.HasSatakeParameters v a := by
  obtain ⟨π', hc, hu, hs⟩ := (AutomorphicRepMainTheorems.checks.1.2.1 F).2 f
  have e : π = π' := by
    refine rep_eq hπ.1 hc hπ.2.1 hu ?_
    filter_upwards [hπ.2.2] with u ⟨b, hb, hb'⟩
    exact ⟨b, hb', hs u b hb⟩
  exact e ▸ hs v a ha

theorem sat_roots {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {n : ℕ} {π : AutomorphicRepresentation.Rep F n}
    {ψ : AutomorphicRepresentation.Fam F n} (h : π.Rec r ψ) (v : RamanujanSelberg.Pl F) :
    ((ψ.fin v).Unr ↔ ∃ b, π.HasSatakeParameters v b) ∧ ∀ b, π.HasSatakeParameters v b → ArtinGaloisProofs.InducedSatakeParameters.UnrAt (ψ.fin v) b := by
  obtain ⟨h1, h2⟩ := AutomorphicRepMainTheorems.checks.2.1.2.2.1 a ε r hL F n π ψ h.1 v
  exact ⟨h1, fun b hb => ⟨h1.2 ⟨b, hb⟩, h2 b hb⟩⟩

theorem unr_iso {x : LocalCorrespondence.LF} {n : ℕ} {U V : LocalCorrespondence.WD x n} (h : U.Iso V) {b : Multiset ℂ}
    (hV : ArtinGaloisProofs.InducedSatakeParameters.UnrAt V b) : ArtinGaloisProofs.InducedSatakeParameters.UnrAt U b := by
  obtain ⟨X, hN, hX⟩ := h
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * X.val = X.val * B → B = X⁻¹.val * A * X.val :=
    fun A B h => by rw [mul_assoc, h, ← mul_assoc, X.inv_mul, one_mul]
  refine ⟨⟨?_, (WeilDeligneDictionary.WeilDeligneTempered.inv_top U).2 fun w hw => ?_⟩, fun Φ hΦ => ?_⟩
  · rw [key _ _ hN, hV.1.1, mul_zero, zero_mul]
  · rw [key _ _ (hX w), (WeilDeligneDictionary.WeilDeligneTempered.inv_top V).1 hV.1.2 w hw, mul_one, X.inv_mul]
  · rw [key _ _ (hX Φ)]
    have e := Matrix.charpoly_units_conj' X (V.ρ Φ)
    simp only [Matrix.coe_units_inv] at e ⊢
    rw [e]
    exact hV.2 Φ hΦ

theorem form_unr {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} {φ : Fam F}
    (h : OfForm r f φ) {v : RamanujanSelberg.Pl F} {b : Multiset ℂ} (hb : RamanujanSelberg.Sat v f.φ b) :
    ArtinGaloisProofs.InducedSatakeParameters.UnrAt (φ.fin v) b := by
  obtain ⟨m, fin, re, co, dR, dC, un⟩ := φ
  obtain ⟨hn, π, ψ, hπ, hrec, hX⟩ := h
  simp only at hn
  subst hn
  exact unr_iso (hX.1 v) ((sat_roots hL hrec v).2 b (rep_sat f hπ hb))

theorem regular_norm (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) {k : Type} [Field k] [NumberField k]
    [IsCMField k] (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (τ : InfinitePlace k) (l : Multiset ℤ)
    (hl : RamanujanSelberg.HasInfinitesimalCharacter τ.embedding f.φ (l.map fun m : ℤ => (m : ℂ))) {v : RamanujanSelberg.Pl k} {b : Multiset ℂ}
    (hb : RamanujanSelberg.Sat v f.φ b) : ∀ z ∈ b, ‖z‖ = 1 := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.e_r1.ofForm_ex hM hL f hf
  have hw : τ.IsComplex := IsTotallyComplex.isComplex τ
  obtain ⟨h0, h1, h2⟩ := hT.conductorInfCharCompat₂ k f hf
  have hS : ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ.embedding (l.map fun m : ℤ => (m : ℂ)) :=
    ⟨f.φ, Submodule.subset_span ⟨hf, f.cusp, Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hl⟩
  have hex : ∃ l', ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ.embedding l' := ⟨_, hS⟩
  have hc : ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ.embedding = l.map fun m : ℤ => (m : ℂ) := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter
    rw [dif_pos hex]
    exact (h1 τ.embedding).unique hex.choose_spec hS
  have hi := (h2 a ε r hL φ hφ τ hw).1
  rw [hc] at hi
  obtain ⟨m, fin, re, co, dR, dC, un⟩ := φ
  obtain ⟨hn, π, ψ, hπ, hrec, hX⟩ := hφ
  simp only at hn hi
  subst hn
  have key : ∀ w' (h' : w'.IsComplex), w' = τ → co w' h' = co τ hw := fun w' h' e => by subst e; rfl
  have hco := hX.2.2 τ.embedding ((InfinitePlace.mk_embedding τ).symm ▸ hw)
  simp only at hco
  rw [if_pos (by rw [InfinitePlace.mk_embedding]), key _ _ (InfinitePlace.mk_embedding τ)] at hco
  obtain ⟨bb, ll, ss, hwt, hsum⟩ := hco
  have hint : ∀ i, ∃ m : ℤ, ss i + (ll i : ℂ) / 2 = m := by
    intro i
    have hmem : ss i + (ll i : ℂ) / 2 ∈ l.map fun m : ℤ => (m : ℂ) := by
      rw [hi]
      refine Multiset.mem_map.2 ⟨(ll i, ss i), ?_, rfl⟩
      rw [hsum]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
    obtain ⟨m, -, e⟩ := Multiset.mem_map.1 hmem
    exact ⟨m, e.symm⟩
  have hR := ((AutomorphicRepMainTheorems.functoriality.1.2.2 a ε r hL).2.2.2 (maximalRealSubfield k)).2.2.2.2 k (Or.inr inferInstance)
  refine (hR.1 f.n π ψ hπ.1 hπ.2.1 hrec (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨τ.embedding, bb, ll, ss, hwt, fun i j => ?_⟩))))))).2.2 v b (rep_sat f hπ hb)
  obtain ⟨x, hx⟩ := hint i
  obtain ⟨y, hy⟩ := hint j
  exact ⟨x - y, by rw [hx, hy]; simp⟩

end ArtinGaloisProofs.memShape
