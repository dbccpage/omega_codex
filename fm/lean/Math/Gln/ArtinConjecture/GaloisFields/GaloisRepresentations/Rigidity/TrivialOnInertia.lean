import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.OneStepLemma
set_option autoImplicit false
open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
noncomputable section
namespace ArtinGaloisProofs.TrivialOnInertia₂
variable {p : ℕ} [Fact p.Prime]

theorem same_under (F : Fld) (P P' : Ideal Zb) (h : Same F P P') : P.under (𝓞 F) = P'.under (𝓞 F) := by
  obtain ⟨g, hg, rfl⟩ := h
  ext x
  simp only [Ideal.under, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hg' : g⁻¹ ∈ Gal F := inv_mem hg
  have hx : g⁻¹ • algebraMap (𝓞 F) Zb x = algebraMap (𝓞 F) Zb x := by
    apply NumberField.RingOfIntegers.ext
    show g⁻¹ ((algebraMap (𝓞 F) Zb x : Zb) : Qb) = ((algebraMap (𝓞 F) Zb x : Zb) : Qb)
    have hmem : ((algebraMap (𝓞 F) Zb x : Zb) : Qb) ∈ F := by
      show (((x : F)) : Qb) ∈ F
      exact (x : F).2
    exact (IntermediateField.mem_fixingSubgroup_iff F g⁻¹).1 hg' _ hmem
  rw [hx]

omit [Fact p.Prime] in
theorem ev_not_S (F : Fld) (gs : Finset DworkFamily.St.AbsGaloisRat) (q : DworkFamily.St.AbsGaloisRat → ℕ → Ideal DworkFamily.St.Zb)
    (dist : ∀ g ∈ gs, ∀ g' ∈ gs, ∀ (n n' : ℕ), LieOverSamePlace F (q g n) (q g' n') → g = g' ∧ n = n')
    (Q : ℕ → FrobeniusTameData gs) (hQ : ∀ m g, (Q m).P g = q g m) (P : Ideal Zb) (hp : (p : Zb) ∉ P) :
    ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ¬ (Q n).S p F P := by
  have hsub : {n : ℕ | ∃ i, Same F ((Q n).P i) P}.Subsingleton := by
    rintro n ⟨i, hi⟩ n' ⟨i', hi'⟩
    have h1 := same_under F _ _ hi
    have h2 := same_under F _ _ hi'
    rw [hQ] at h1 h2
    exact (dist i.1 i.2 i'.1 i'.2 n n' (show _ = _ from h1.trans h2.symm)).2
  have hc := hsub.finite.compl_mem_hyperfilter
  filter_upwards [hc] with n hn
  rintro (h | h)
  · exact hp h
  · exact hn h

theorem th_one {n : ℕ} {A : Type} [CommRing A] (u : ℤˣ) : th u (1 : GL (Fin n) A) = 1 := by
  unfold th
  split_ifs
  · rfl
  · ext a b
    simp [inverseTranspose₆]

theorem rho_fix {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] {δ s : Qb} {F : Fld} {ι : Type}
    {Q : ℕ → FrobeniusTameData ι} {r0 : AutomorphyLiftingStatement.Rep p (OE E)} {d : ι → A} {ρ : (ℕ → G) → GL (Fin p) A}
    (hT : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) (P : Ideal Zb) (hP : P.IsMaximal)
    (hS : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ¬ (Q n).S p F P) (u : G) (hu : u ∈ Ine P ⊓ Gal F)
    (g : G) (hg : g ∈ Gal F) : ρ (fun _ => g * u) = ρ (fun _ => g) ∧ u δ = δ := by
  obtain ⟨A₀, f, ρ₀, -, -, hL, hρ, -⟩ := hT.model
  have hu' : u ∈ Gal F := (Subgroup.mem_inf.1 hu).2
  have key : ∀ j : ℕ, (∀ a b, (ρ₀ fun _ => u).val a b - (1 : Matrix (Fin p) (Fin p) A₀.R) a b ∈
      Ring.jacobson A₀.R ^ j) ∧ u δ = δ := by
    intro j
    obtain ⟨σ, h1, h2⟩ := hL.lev j
    have h3 := h2 (fun _ => u) (Filter.Eventually.of_forall fun _ => hu')
    obtain ⟨n, ⟨-, hU⟩, hm, hn⟩ := (h1.and (h3.and hS)).exists
    obtain ⟨h1u, hδ⟩ := hU P hP hn u hu
    refine ⟨fun a b => ?_, hδ⟩
    rw [← Ideal.Quotient.eq]
    have := congrArg (fun M : GL (Fin p) (A₀.R ⧸ Ring.jacobson A₀.R ^ j) => M.val a b) (hm.trans h1u)
    have e : (Ideal.Quotient.mk (Ring.jacobson A₀.R ^ j)) ((1 : Matrix (Fin p) (Fin p) A₀.R) a b) =
        (1 : Matrix (Fin p) (Fin p) (A₀.R ⧸ Ring.jacobson A₀.R ^ j)) a b := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [e]
    exact this
  have h1 : (ρ₀ fun _ => u) = 1 := by
    ext a b
    have hJ := IsLocalRing.ringJacobson_eq_maximalIdeal (R := A₀.R)
    have hm : (ρ₀ fun _ => u).val a b - (1 : Matrix (Fin p) (Fin p) A₀.R) a b ∈
        ⨅ j, (IsLocalRing.maximalIdeal A₀.R) ^ j :=
      (Submodule.mem_iInf _).2 fun j => hJ ▸ (key j).1 a b
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top] at hm
    exact sub_eq_zero.1 ((Submodule.mem_bot _).1 hm)
  refine ⟨?_, (key 0).2⟩
  have hgU : (fun _ : ℕ => g) ∈ EventuallyGaloisSequences F := Filter.Eventually.of_forall fun _ => hg
  have huU : (fun _ : ℕ => u) ∈ EventuallyGaloisSequences F := Filter.Eventually.of_forall fun _ => hu'
  have hgu : (fun _ : ℕ => g * u) = (fun _ : ℕ => g) * (fun _ : ℕ => u) := rfl
  rw [hρ _ (hgu ▸ mul_mem hgU huU), hρ _ hgU, hgu, hL.hom _ hgU _ huU, h1, th_one, mul_one]
