import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.SpecialisedMinors
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.OverconvergentIndicators
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.IdentityTheorem
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.Ratio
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
theorem pt_minor [IsLocalRing (UnivRing p G)] [IsNoetherianRing (UnivRing p G)]
    [IsAdicComplete (maximalIdeal (UnivRing p G)) (UnivRing p G)] [PComplete p (UnivRing p G)] (hS : S.IsUniv)
    (hu : ∀ g, ((ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing p G) - 1) ∈ maximalIdeal (UnivRing p G))
    (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker)
    (V W : Set (GL (Fin N) K)) (hV : IsTest .univ V) (hW : IsTest .univ W) (hV' : ∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V)
    (hW' : ∀ z ∈ Z', ∀ x, cen N F z * x ∈ W ↔ x ∈ W) (i j : Pole p (F.Idx N)) :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
      [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (ι : O →+* ℂ_[p]), Function.Injective ι → IsPoint ι →
      (∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) → ∀ (ψ : UnivRing p G →+* O) [IsLocalHom ψ]
      (hψ : ∀ z : Z2 p, ψ (algebraMap _ _ z) = algebraMap _ O z), (∃ n, 0 < n ∧ ∀ g, (ψ (ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing p G)) ^ n = 1) → letI := act F N; LinearMap.rTensor ℂ_[p] (specLin ψ hψ)
      (twSum₂ Z' χ (mE F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0) i *
        twSum₂ Z' χ (mT F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ W then (1 : E.𝔸 (UnivRing p G)) else 0) j -
       twSum₂ Z' χ (mT F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ V then (1 : E.𝔸 (UnivRing p G)) else 0) i *
        twSum₂ Z' χ (mE F s N S (UnivRing p G) (ArtinSoluble.Iwasawa.univChar (Z2 p) G) hu) (fun x => if x ∈ W then (1 : E.𝔸 (UnivRing p G)) else 0) j) = 0 := by
  intro O _ _ _ _ _ _ _ ι hi hp hz ψ _ hψ hfin
  letI := act F N
  have hO : ∀ g, (((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G) g : Oˣ) : O) - 1 ∈ maximalIdeal O := fun g => by
    simpa using map_nonunit ψ _ (hu g)
  have hfinO : ∃ n, 0 < n ∧ ∀ g, ((Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G)) g ^ n = 1 :=
    hfin.imp fun n h => ⟨h.1, fun g => Units.ext (by simpa using h.2 g)⟩
  rw [spec_minor F s N S hu O ψ hψ hO Z' χ V W hV hW i j]
  generalize (Units.map ψ.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar (Z2 p) G) = η at hO hfinO ⊢
  have : Finite ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Subgroup.quotient_finite_of_isOpen _ Z'.isOpen
  letI := Fintype.ofFinite ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))
  have e1 : ∀ (m : (GL (Fin N) K → E.𝔸 O) → Pole p (F.Idx N) → E.𝔸 O) (V' : Set (GL (Fin N) K)) (k : Pole p (F.Idx N)),
      twSum₂ Z' χ m (fun x => if x ∈ V' then (1 : E.𝔸 O) else 0) k = ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ),
        m (fun x => if cen N F (Quotient.out c) * x ∈ V' then (1 : E.𝔸 O) else 0) k ⊗ₜ[Z2 p] ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val := fun m V' k => finsum_eq_sum_of_fintype _
  rw [e1, e1, e1, e1, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, ← Finset.sum_sub_distrib, ← TensorProduct.sub_tmul]
  rw [← Fintype.sum_prod_type']
  have hω : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val ^ Nat.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) = 1 := by
    intro c
    have h1 : Quotient.out c ^ Nat.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) ∈ (Z' : Subgroup (Z2 p)ˣ) := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.out_eq', pow_card_eq_one']
    have h2 : χ (Quotient.out c ^ Nat.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))) = 1 := hZ' h1
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← map_pow, h2, inv_one, Units.val_one]
  have hov := fun (V' : Set (GL (Fin N) K)) (hV' : IsTest .univ V') (z : (Z2 p)ˣ) (α : Pole p (F.Idx N)) =>
    over_maps F s N S O η hO hfinO V' hV' z α
  refine ident F s N S hS O ι hi _ (fun d => (hov V hV _ i).1.mul (hov W hW _ j).2 |>.sub ((hov V hV _ i).2.mul (hov W hW _ j).1)) _
    (fun d => ⟨Nat.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)), Nat.card_pos, by rw [mul_pow, hω, hω, one_mul]⟩) ?_
  intro ι' hi' hp' hz'
  obtain ⟨r, hr⟩ := ratio F s N S hS O η hO hfinO ι' hi' hp' hz' Z' χ hZ'
  have hnear : Tendsto (fun y : Pt K × Chars G ℂ_[p] => y.2) (S.far 𝔈 ℂ_[p]) (E.near ℂ_[p]) := tendsto_snd.mono_left inf_le_left
  have hlin : ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ c c' : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ),
      E.val ι' (mE F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) i *
          mT F s N S O η hO (fun x => if cen N F (Quotient.out c') * x ∈ W then (1 : E.𝔸 O) else 0) j -
        mT F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) i *
          mE F s N S O η hO (fun x => if cen N F (Quotient.out c') * x ∈ W then (1 : E.𝔸 O) else 0) j) y.2 =
      E.val ι' (mE F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) i) y.2 *
          E.val ι' (mT F s N S O η hO (fun x => if cen N F (Quotient.out c') * x ∈ W then (1 : E.𝔸 O) else 0) j) y.2 -
        E.val ι' (mT F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) i) y.2 *
          E.val ι' (mE F s N S O η hO (fun x => if cen N F (Quotient.out c') * x ∈ W then (1 : E.𝔸 O) else 0) j) y.2 := by
    refine Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun c' => ?_
    filter_upwards [hnear.eventually <| E.val_sub hp' ((hov V hV _ i).1.mul (hov W hW _ j).2) ((hov V hV _ i).2.mul (hov W hW _ j).1),
      hnear.eventually <| E.val_mul hp' (hov V hV (Quotient.out c) i).1 (hov W hW (Quotient.out c') j).2,
      hnear.eventually <| E.val_mul hp' (hov V hV (Quotient.out c) i).2 (hov W hW (Quotient.out c') j).1] with y h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [hr V hV hV', hr W hW hW', hlin] with y hV1 hW1 hl hpos
  have eV := hV1 hpos i
  have eW := hW1 hpos j
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at eV eW
  rw [Fintype.sum_prod_type]
  simp only [hl]
  calc _ = (∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι' (mE F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) i) y.2) *
        (∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι' (mT F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ W then (1 : E.𝔸 O) else 0) j) y.2) -
      (∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι' (mT F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) i) y.2) *
        (∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι' (mE F s N S O η hO (fun x => if cen N F (Quotient.out c) * x ∈ W then (1 : E.𝔸 O) else 0) j) y.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c' _ => ?_
        ring
    _ = 0 := by rw [eV, eW]; ring

end ArtinAllFieldsProofs.CentralActionTwist
