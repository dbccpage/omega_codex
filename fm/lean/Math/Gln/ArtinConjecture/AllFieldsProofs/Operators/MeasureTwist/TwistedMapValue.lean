import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.IsotypicSum
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistedMapValue.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


variable (N) in
theorem val_T (hS : S.IsUniv) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (η : G →* Oˣ) (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O)
    (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) (ι : O →+* ℂ_[p]) (hi : Function.Injective ι) (hι : IsPoint ι)
    (hz : ∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) (θ : Chars G ℂ_[p]) (hθ : ∀ g, (θ g : ℂ_[p]) = ι (η g)) (hlc : IsLocallyConstant θ) (hθ1 : ∀ g, ‖(θ g : ℂ_[p]) - 1‖ < 1) (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) :
    ∃ uT : Pt K × Chars G ℂ_[p] → ℂ_[p], ∀ V : Set (GL (Fin N) K), IsTest .univ V → V ⊆ cpt K N → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) →
      ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → uT y ≠ 0 ∧ ∀ α,
        dilate (y.1.n / 2 : ℕ) (tf F (triv N) s (y.1.χ * θ.comp S.π) (isotypicSum F N Z' χ V)) α = uT y * ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mT F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2 := by
  classical
  let _ : Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Fintype.ofFinite _
  have hfo : IsOfFinOrder (χ⁻¹) := ArtinAllFieldsProofs.TranslateIndicatorValues.chi_inv_finOrder Z' χ hZ'
  refine ⟨fun y => (vecs F N).u s χ⁻¹ y.1.n (y.1.χ * θ.comp S.π), ?_⟩
  intro V hV hVc hVZ
  have hw : ∀ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ∃ n, 0 < n ∧ ((χ (Quotient.out d))⁻¹ : ℂ_[p]ˣ).val ^ n = 1 := fun d => ArtinAllFieldsProofs.TranslateIndicatorValues.chi_val_pow Z' χ hZ' _
  have hh : ∀ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), IsCc (fun k : GL (Fin N) K => if cen N F (Quotient.out d) * k ∈ V then (1 : O) else 0) := fun d => ArtinAllFieldsProofs.TranslateIndicatorValues.isCc_ind O V hV _
  have hs : ∀ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), support (fun k : GL (Fin N) K => if cen N F (Quotient.out d) * k ∈ V then (1 : O) else 0) ⊆ cpt K N := fun d => ArtinAllFieldsProofs.TranslateIndicatorValues.supp_ind F O V hVc _
  have hΦ : IsCc (isotypicSum F N Z' χ V) := ArtinAllFieldsProofs.TranslateIndicatorValues.isCompactlySupported_isotypicSum F Z' χ V hV
  have hneb : ∀ z k, (((χ⁻¹) z : ℂ_[p]ˣ) : ℂ_[p]) • isotypicSum F N Z' χ V (cen N F z * k) = isotypicSum F N Z' χ V k := ArtinAllFieldsProofs.TranslateIndicatorValues.isotypicSum_central_translate F Z' χ hZ' V hVZ
  have hc : ∀ k, ∑ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out d))⁻¹ : ℂ_[p]ˣ).val * ι (if cen N F (Quotient.out d) * k ∈ V then (1 : O) else 0) = coef (triv N) (isotypicSum F N Z' χ V) k := ArtinAllFieldsProofs.TranslateIndicatorValues.coefficient_isotypicSum F Z' χ V O ι
  have hK := val_K (S := S) F s N O ι hi hι hz χ⁻¹ (fun d k => if cen N F (Quotient.out d) * k ∈ V then (1 : O) else 0) hh hs (fun d => ((χ (Quotient.out d))⁻¹ : ℂ_[p]ˣ).val) hw (isotypicSum F N Z' χ V) hΦ hneb hc
  have hsh := far_shift (N := N) F s S θ hlc hθ1
  have hov : ∀ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ∃ c, ∀ α, ∃ m, ArtinSoluble.L.Bdry.Over c m (mu F s S O (fun x => if cen N F (Quotient.out d) * x ∈ V then (1 : E.𝔸 O) else 0) α) := fun d => ArtinAllFieldsProofs.TranslateIndicatorValues.over_mu F s S O V hV _
  choose cd hcd using hov
  have htw : ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ∀ m (x : E.𝔸 O), ArtinSoluble.L.Bdry.Over (cd d) m x → E.val ι (E.twist η hη x) y.2 = E.val ι x (θ * y.2) := by
    have e : ∀ g, ι (η g) = algebraMap ℂ_[p] ℂ_[p] (θ g) := fun g => (hθ g).symm
    have h1 : ∀ᶠ χ' in Edge.near ℂ_[p] E, ∀ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ∀ m (x : E.𝔸 O), ArtinSoluble.L.Bdry.Over (cd d) m x → E.val ι (E.twist η hη x) χ' = E.val ι x (θ * χ') :=
      Filter.eventually_all.2 fun d => E.val_twist_uniform hι η hη θ e (cd d)
    exact ((tendsto_snd).mono_left inf_le_left).eventually h1
  have hnz : ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) (y.1.χ * θ.comp S.π) → (vecs F N).u s χ⁻¹ y.1.n (y.1.χ * θ.comp S.π) ≠ 0 := by
    have h2 := (hsh.1.eventually (((tendsto_fst).mono_left inf_le_left).eventually (((vecs F N).isScalars).ne_zero s χ⁻¹ hfo)))
    exact h2
  filter_upwards [hsh.1.eventually hK, htw, hnz] with y hy ht hn hpos
  have hpos' := (hsh.2 y.1.χ).2 hpos
  refine ⟨hn hpos', fun α => ?_⟩
  rw [hy hpos' α, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  obtain ⟨m, hm⟩ := hcd d α
  rw [mT, ht d m _ hm]
  congr 2
  funext g
  split_ifs <;> simp

end ArtinAllFieldsProofs.CentralActionTwist
