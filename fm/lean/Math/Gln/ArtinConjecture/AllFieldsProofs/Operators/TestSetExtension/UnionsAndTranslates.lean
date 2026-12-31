import Gln.ArtinConjecture.AllFieldsProofs.Operators.TestSetExtension.SchwartzValues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.IndicatorTwistValues
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op ArtinAllFieldsProofs.CentralActionTwist
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
open ArtinAllFields.Cx.Lc (IsSch)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  {N : ℕ} [NeZero N]
  {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

def ind (z : (Z2 p)ˣ) (V : Set (GL (Fin N) K)) (k : GL (Fin N) K) : Λ := if cen N F z * k ∈ V then 1 else 0

def translateIndicatorTwist (η : G →* Λˣ) (z : (Z2 p)ˣ) (V : Set (GL (Fin N) K)) (k : GL (Fin N) K) : Λ :=
  if cen N F z * k ∈ V then ((η (S.π k.det))⁻¹ : Λˣ).val else 0

theorem isSch_ind (z : (Z2 p)ˣ) {V : Set (GL (Fin N) K)} (hV : IsTest .univ V) : IsSch .univ (ind (Λ := Λ) F z V) :=
  ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isSch_ite (ArtinAllFieldsProofs.TranslateIndicatorValues.test_pre V hV (cen N F z)) (IsLocallyConstant.const (1 : Λ))

theorem isSchwartz_translateIndicatorTwist (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1)
    (z : (Z2 p)ˣ) {V : Set (GL (Fin N) K)} (hV : IsTest .univ V) : IsSch .univ (translateIndicatorTwist F S η z V) :=
  ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isSch_ite (ArtinAllFieldsProofs.TranslateIndicatorValues.test_pre V hV (cen N F z)) (ArtinAllFieldsProofs.FiniteOrderDeterminantChar.isLocallyConstant_char S η hη hfin)

theorem supp_cpt {f : GL (Fin N) K → Λ} (z : (Z2 p)ˣ) {V : Set (GL (Fin N) K)} (hVc : V ⊆ cpt K N)
    (hf : ∀ k, f k ≠ 0 → cen N F z * k ∈ V) : support f ⊆ cpt K N := fun k hk =>
  GroupRingFactorisation.cen_mul_mem.1 (hVc (hf k hk))

theorem side_E (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (ι : Λ →+* ℂ_[p]) (V : Set (GL (Fin N) K))
    (z : (Z2 p)ˣ) (α : Pole p (F.Idx N)) (δ : Chars G ℂ_[p]) :
    E.val ι (mE F s N S Λ η hη (fun x => if cen N F z * x ∈ V then (1 : E.𝔸 Λ) else 0) α) δ = vl F s S ι (translateIndicatorTwist F S η z V) δ α := by
  have e : (fun g : GL (Fin N) K => (η (S.π g.det))⁻¹.val • E.twist η hη (if cen N F z * g ∈ V then (1 : E.𝔸 Λ) else 0)) =
      fun g => algebraMap Λ (E.𝔸 Λ) (translateIndicatorTwist F S η z V g) := funext fun g => by
    unfold translateIndicatorTwist
    by_cases h : cen N F z * g ∈ V
    · rw [if_pos h, if_pos h, map_one, Algebra.smul_def, mul_one]
    · rw [if_neg h, if_neg h, map_zero, smul_zero, map_zero]
  unfold mE vl
  rw [e]

theorem side_T {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (θ : Chars G ℂ_[p]) (hθ : ∀ g, (θ g : ℂ_[p]) = ι (η g)) (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) (z : (Z2 p)ˣ) :
    ∀ᶠ δ in E.near ℂ_[p], ∀ α, E.val ι (mT F s N S Λ η hη (fun x => if cen N F z * x ∈ V then (1 : E.𝔸 Λ) else 0) α) δ =
      vl F s S ι (ind F z V) (θ * δ) α := by
  obtain ⟨c, hc⟩ := ArtinAllFieldsProofs.TranslateIndicatorValues.over_mu F s S Λ V hV (cen N F z)
  have e : ∀ g, ι (η g) = algebraMap ℂ_[p] ℂ_[p] (θ g) := fun g => (hθ g).symm
  filter_upwards [E.val_twist_uniform hι η hη θ e c] with δ hδ α
  obtain ⟨m, hm⟩ := hc α
  rw [mT, hδ m _ hm]
  simp only [vl, ind]
  congr 2
  funext g
  split_ifs <;> simp

theorem near_far {P : Chars G ℂ_[p] → Prop} (h : ∀ᶠ δ in E.near ℂ_[p], P δ) : ∀ᶠ y in S.far 𝔈 ℂ_[p], P y.2 :=
  ((tendsto_snd).mono_left inf_le_left).eventually h

variable (Z' : OpenSubgroup (Z2 p)ˣ) [Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))]

variable (N) in
def PP (ι : Λ →+* ℂ_[p]) (η : G →* Λˣ) (θ : Chars G ℂ_[p]) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (r : Pt K × Chars G ℂ_[p] → ℂ_[p])
    (V : Set (GL (Fin N) K)) : Prop :=
  ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → ∀ α,
    ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * vl F s S ι (ind (Λ := Λ) F (Quotient.out c) V) (θ * y.2) α =
      r y * ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * vl F s S ι (translateIndicatorTwist F S η (Quotient.out c) V) y.2 α

theorem eqv {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (θ : Chars G ℂ_[p]) (hθ : ∀ g, (θ g : ℂ_[p]) = ι (η g)) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) :
    ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ α,
      ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mT F s N S Λ η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 Λ) else 0) α) y.2 =
        ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * vl F s S ι (ind (Λ := Λ) F (Quotient.out c) V) (θ * y.2) α ∧
      ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mE F s N S Λ η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 Λ) else 0) α) y.2 =
        ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * vl F s S ι (translateIndicatorTwist F S η (Quotient.out c) V) y.2 α := by
  filter_upwards [near_far (𝔈 := 𝔈) S (Filter.eventually_all.2 fun c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) =>
    side_T F s S hι η hη θ hθ V hV (Quotient.out c))] with y hy α
  constructor
  · rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun c _ => by rw [hy c α]
  · rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun c _ => by rw [side_E F s S η hη ι V (Quotient.out c) α y.2]

theorem pp_union_of_disjoint {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) (θ : Chars G ℂ_[p]) (hlc : IsLocallyConstant θ) (hθ1 : ∀ g, ‖(θ g : ℂ_[p]) - 1‖ < 1)
    (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (r : Pt K × Chars G ℂ_[p] → ℂ_[p])
    {A B : Set (GL (Fin N) K)} (hA : IsTest .univ A) (hB : IsTest .univ B) (hAB : Disjoint A B)
    (PA : PP F s S N Z' ι η θ χ r A) (PB : PP F s S N Z' ι η θ χ r B) : PP F s S N Z' ι η θ χ r (A ∪ B) := by
  have hsh := far_shift (N := N) F s S θ hlc hθ1
  have eI : ∀ z : (Z2 p)ˣ, ind (Λ := Λ) F z (A ∪ B) = fun k => ind F z A k + ind F z B k := fun z => funext fun k => by
    unfold ind
    by_cases ha : cen N F z * k ∈ A
    · have hb : cen N F z * k ∉ B := fun hb => Set.disjoint_left.1 hAB ha hb
      simp [ha, hb]
    · by_cases hb : cen N F z * k ∈ B <;> simp [ha, hb]
  have eE : ∀ z : (Z2 p)ˣ, translateIndicatorTwist F S η z (A ∪ B) = fun k => translateIndicatorTwist F S η z A k + translateIndicatorTwist F S η z B k := fun z => funext fun k => by
    unfold translateIndicatorTwist
    by_cases ha : cen N F z * k ∈ A
    · have hb : cen N F z * k ∉ B := fun hb => Set.disjoint_left.1 hAB ha hb
      simp [ha, hb]
    · by_cases hb : cen N F z * k ∈ B <;> simp [ha, hb]
  have h1 := hsh.1.eventually (near_far (𝔈 := 𝔈) S (Filter.eventually_all.2 fun c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) =>
    measureValue_add F s S hι (isSch_ind F (Quotient.out c) hA) (isSch_ind F (Quotient.out c) hB)))
  have h2 := near_far (𝔈 := 𝔈) S (Filter.eventually_all.2 fun c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) =>
    measureValue_add F s S hι (isSchwartz_translateIndicatorTwist F S η hη hfin (Quotient.out c) hA) (isSchwartz_translateIndicatorTwist F S η hη hfin (Quotient.out c) hB))
  filter_upwards [PA, PB, h1, h2] with y ha hb e1 e2 hpos α
  simp only [eI, eE]
  have l1 : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), vl F s S ι (fun k => ind (Λ := Λ) F (Quotient.out c) A k + ind F (Quotient.out c) B k) (θ * y.2) α =
      vl F s S ι (ind F (Quotient.out c) A) (θ * y.2) α + vl F s S ι (ind F (Quotient.out c) B) (θ * y.2) α := fun c => e1 c α
  have l2 : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), vl F s S ι (fun k => translateIndicatorTwist F S η (Quotient.out c) A k + translateIndicatorTwist F S η (Quotient.out c) B k) y.2 α =
      vl F s S ι (translateIndicatorTwist F S η (Quotient.out c) A) y.2 α + vl F s S ι (translateIndicatorTwist F S η (Quotient.out c) B) y.2 α := fun c => e2 c α
  simp only [l1, l2, mul_add, Finset.sum_add_distrib, ha hpos α, hb hpos α]

theorem pp_translate {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) (θ : Chars G ℂ_[p]) (hθ : ∀ g, (θ g : ℂ_[p]) = ι (η g)) (hlc : IsLocallyConstant θ)
    (hθ1 : ∀ g, ‖(θ g : ℂ_[p]) - 1‖ < 1) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (r : Pt K × Chars G ℂ_[p] → ℂ_[p])
    {W : Set (GL (Fin N) K)} (hW : IsTest .univ W) (hWc : W ⊆ cpt K N) (g : GL (Fin N) K)
    (PW : PP F s S N Z' ι η θ χ r W) : PP F s S N Z' ι η θ χ r {x | g * x ∈ W} := by
  have hsh := far_shift (N := N) F s S θ hlc hθ1
  set t : Λ := ((η (S.π g.det) : Λˣ) : Λ) with ht
  have sI : ∀ z : (Z2 p)ˣ, IsSch (cpt K N) (ind (Λ := Λ) F z W) := fun z =>
    ⟨(isSch_ind F z hW).smooth, (isSch_ind F z hW).compact, supp_cpt F z hWc fun k hk => by
      unfold ind at hk; split_ifs at hk with h1; exacts [h1, (hk rfl).elim]⟩
  have sE : ∀ z : (Z2 p)ˣ, IsSch (cpt K N) (fun k => t * translateIndicatorTwist F S η z W k) := fun z =>
    ⟨((isSchwartz_translateIndicatorTwist F S η hη hfin z hW).smooth.comp (fun v => t * v)), (isSchwartz_translateIndicatorTwist F S η hη hfin z hW).compact.comp_left (g := fun v => t * v) (mul_zero t),
      supp_cpt F z hWc fun k hk => by
        unfold translateIndicatorTwist at hk; split_ifs at hk with h1; exacts [h1, (hk (mul_zero t)).elim]⟩
  have fI : ∀ z : (Z2 p)ˣ, ind (Λ := Λ) F z {x | g * x ∈ W} = fun k => ind F z W (g * k) := fun z => funext fun k => by
    unfold ind
    simp only [Set.mem_ofPred_eq]
    have e : g * (cen N F z * k) = cen N F z * (g * k) := by
      rw [← mul_assoc, ← mul_assoc, ArtinAllFieldsProofs.UnitDeterminantTranslate.cen_comm F z g]
    simp only [e]
  have fE : ∀ z : (Z2 p)ˣ, translateIndicatorTwist F S η z {x | g * x ∈ W} = fun k => t * translateIndicatorTwist F S η z W (g * k) := fun z => funext fun k => by
    unfold translateIndicatorTwist
    simp only [Set.mem_ofPred_eq]
    have e : g * (cen N F z * k) = cen N F z * (g * k) := by
      rw [← mul_assoc, ← mul_assoc, ArtinAllFieldsProofs.UnitDeterminantTranslate.cen_comm F z g]
    simp only [e]
    split_ifs
    · rw [ht, ← Units.val_mul, map_mul Matrix.GeneralLinearGroup.det, map_mul S.π, map_mul η, mul_inv, mul_inv_cancel_left]
    · rw [mul_zero]
  have hA := hsh.1.eventually (near_far (𝔈 := 𝔈) S (Filter.eventually_all.2 fun c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) =>
    measureValue_translate F s S hι (sI (Quotient.out c)) g))
  have hB := near_far (𝔈 := 𝔈) S (Filter.eventually_all.2 fun c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) =>
    measureValue_translate F s S hι (sE (Quotient.out c)) g)
  have hM := near_far (𝔈 := 𝔈) S (Filter.eventually_all.2 fun c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) =>
    measureValue_mul F s S hι t (isSchwartz_translateIndicatorTwist F S η hη hfin (Quotient.out c) hW))
  filter_upwards [PW, hA, hB, hM] with y hP ha hb hm hpos β
  simp only [fI, fE]
  set D : ℂ_[p] := (y.2 (S.π g.det) : ℂ_[p]) with hD
  set M : Pole p (F.Idx N) → ℂ_[p] := fun α => ι (algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 (1 : GL (Fin N) K).1) α β)) with hMdef
  have hth : (((θ * y.2) (S.π g.det) : ℂ_[p]ˣ) : ℂ_[p]) = ι t * D := by
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, hθ, ht]
  have L := hasSum_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) => (ha c β).mul_left (((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val)
  have R := hasSum_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) => (hb c β).mul_left (((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val)
  have key : (fun α => ∑ c ∈ (Finset.univ : Finset ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val *
      ((((θ * y.2) (S.π g.det) : ℂ_[p]ˣ) : ℂ_[p]) * (M α * vl F s S ι (ind (Λ := Λ) F (Quotient.out c) W) (θ * y.2) α))) =
      fun α => r y * ∑ c ∈ (Finset.univ : Finset ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val *
      (D * (M α * vl F s S ι (fun k => t * translateIndicatorTwist F S η (Quotient.out c) W k) y.2 α)) := funext fun α => by
    have e1 : ∑ c ∈ (Finset.univ : Finset ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val *
        ((((θ * y.2) (S.π g.det) : ℂ_[p]ˣ) : ℂ_[p]) * (M α * vl F s S ι (ind (Λ := Λ) F (Quotient.out c) W) (θ * y.2) α)) =
        (ι t * D * M α) * ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val *
          vl F s S ι (ind (Λ := Λ) F (Quotient.out c) W) (θ * y.2) α := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [hth]; ring
    have e2 : ∑ c ∈ (Finset.univ : Finset ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val *
        (D * (M α * vl F s S ι (fun k => t * translateIndicatorTwist F S η (Quotient.out c) W k) y.2 α)) =
        (ι t * D * M α) * ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val *
          vl F s S ι (translateIndicatorTwist F S η (Quotient.out c) W) y.2 α := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [hm c α]; ring
    rw [e1, e2, hP hpos α]; ring
  rw [key] at L
  exact L.unique (R.mul_left (r y))


theorem claim_iff {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (θ : Chars G ℂ_[p]) (hθ : ∀ g, (θ g : ℂ_[p]) = ι (η g)) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (r : Pt K × Chars G ℂ_[p] → ℂ_[p])
    (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) :
    (∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → ∀ α, ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mT F s N S Λ η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 Λ) else 0) α) y.2 = r y * ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mE F s N S Λ η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 Λ) else 0) α) y.2) ↔
      PP F s S N Z' ι η θ χ r V := by
  constructor
  · intro h
    filter_upwards [h, eqv F s S Z' hι η hη θ hθ χ V hV] with y h1 h2 hpos α
    rw [← (h2 α).1, ← (h2 α).2]
    exact h1 hpos α
  · intro h
    filter_upwards [h, eqv F s S Z' hι η hη θ hθ χ V hV] with y h1 h2 hpos α
    rw [(h2 α).1, (h2 α).2]
    exact h1 hpos α

end ArtinAllFieldsProofs.IndicatorTwistValues
