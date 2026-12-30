import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.Coefficients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.InfiniteOrder
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.Strassmann
import Gln.ArtinConjecture.AllFields.EveryField.Companions.TameTwists.TaylorCoefficient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}


theorem exists_ne_zero_norm_lt : ∀ ε > (0 : ℝ), ∃ x : C.C, x ≠ 0 ∧ ‖x‖ < ε := by
  intro ε hε
  have e : ((p : ℕ) : C.C) = algebraMap ℂ_[p] C.C (p : ℂ_[p]) := by simp
  have hlt : ‖((p : ℕ) : C.C)‖ < 1 := by rw [e, norm_algebraMap']; exact ArtinSoluble.C.Rec.Ser.norm_p_lt
  have hne : ((p : ℕ) : C.C) ≠ 0 := by
    rw [e]
    refine (map_ne_zero (algebraMap ℂ_[p] C.C)).2 ?_
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hε hlt
  exact ⟨((p : ℕ) : C.C) ^ n, pow_ne_zero _ hne, by rw [norm_pow]; exact hn'⟩

theorem spreadA_pt_zero {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯' : Torus K} {m₁ : Emb p K → ℤ}
    (γ₁ : Path 𝒯' t C m₁) : γ₁.pt 0 = γ₁.χ := by
  set dd : 𝒯'.G → C.C := fun g => (algebraMap ℂ_[p] C.C) (P.padicLogarithm ↑(γ₁.κ g)) with hdd
  have h1 : ∃ χ : Chars 𝒯'.G C.C, ∀ g, (χ g : C.C) = NormedSpace.exp (((0 : C.C) • dd) g) :=
    ⟨1, fun g => by simp⟩
  have h2 := Classical.epsilon_spec h1
  have h3 : An.expChar ((0 : C.C) • dd) = 1 := by
    ext g
    have := h2 g
    simp only [zero_smul, Pi.zero_apply, NormedSpace.exp_zero] at this
    simpa [An.expChar] using this
  change γ₁.χ * An.expChar ((0 : C.C) • dd) = γ₁.χ
  rw [h3, mul_one]

theorem spreadA_lead_nowhere (anti : StrictAnti w) (pt : IsPt p ι) {b : ℤ} (low : ∀ i, 1 ≤ w i + b) (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ)
    (np : ∃ σ τ, m σ ≠ m τ) {ω : Rˣ} {k : ℕ} {γ : Path 𝒯 t C m} {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir) (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g))
    {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) {Φ : MC.𝔸 R 𝒯₂.G} {f f' : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (c' : 𝒯₂.Continues M t (b - e) (An.ref R (w · + e)) ω (tw a₂ Φ) ⟨C, ι, pt⟩ f')
    (rel : ∀ χ χ' : Chars 𝒯₂.G C, (∀ g, (χ' g : C) = χ g * restrictToBase ι (a₂ g)) → f' χ = f χ')
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (h₀ : ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r₀)))
    (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g)) (j : ℕ)
    (low' : ∀ i < j, ∀ r, spreadCoeff (X := X) (S := S) γ γ' q f A i r = 0)
    (U : Set (CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T')) (hU : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ r ∈ U, spreadCoeff (X := X) (S := S) γ γ' q f A j r = 0) :
    ∀ r, spreadCoeff (X := X) (S := S) γ γ' q f A j r = 0 := by
  obtain ⟨s, τ, ε, ρ, cf, hε, hρ0, hρ1, hker, hdec, hWb, hsum, hWc, hjet, hbox⟩ :=
    spreadA_expand anti pt low hb np has small loc dir eq dp P c c' rel r₀ h₀ A hA
  have hT : ∀ r i, (∀ a < i, ∀ k, cf a k = 0) →
      HasSum (fun k : Fin s → ℕ => cf i k * ∏ l, ((γ'.pt 0 (q r (τ l) / q r₀ (τ l)) : C) - 1) ^ k l)
        (spreadCoeff (X := X) (S := S) γ γ' q f A i r) := by
    intro r i hi
    obtain ⟨bser, hbser⟩ := hjet r
    have hcoef := spreadA_jet_coeff exists_ne_zero_norm_lt γ' (fun χ => f (χ.comp (q r) * A)) bser hbser
    rw [spreadA_coeff_eq γ γ' dir q f A i r, hcoef i]
    have hW0 : ContinuousAt (fun x : C => fun l => ((γ'.pt x (q r (τ l) / q r₀ (τ l)) : C) - 1)) 0 :=
      continuousAt_pi.2 fun l => (hWc r l).sub continuousAt_const
    exact (ArtinAllFields.EF.Companions₂.TameTwists.taylor_lead exists_ne_zero_norm_lt hε cf hdec _ (fun x hx l => hWb r x hx l) hW0 _ (hsum r) i hi bser hbser).2
  have hZ : ∀ i, (∀ a < i, ∀ k, cf a k = 0) → ∀ U' : Set (CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T'), IsOpen U' →
      U'.Nonempty → (∀ r ∈ U', spreadCoeff (X := X) (S := S) γ γ' q f A i r = 0) → ∀ k, cf i k = 0 := by
    intro i hi U' hU' hne' hzero
    obtain ⟨Bs, hBs, hreal⟩ := hbox U' hU' hne'
    let Z : Fin s → Set C := fun l => (fun g => ((γ'.χ g : C) - 1)) '' (Bs l ∩ {g | 𝒯.an.d g = 1})
    have hZinf : ∀ l, (Z l).Infinite := fun l => spreadA_inf_order np γ' (Bs l) (hBs l).1 (hBs l).2
    have hreal' : ∀ g : Fin s → 𝒯.G, (∀ l, g l ∈ Bs l ∧ 𝒯.an.d (g l) = 1) →
        ∃ r ∈ U', ∀ l, q r (τ l) / q r₀ (τ l) = g l := hreal
    have hZb : ∀ l, Z l ⊆ Metric.closedBall 0 ρ := by
      rintro l _ ⟨g, ⟨hgB, hgd⟩, rfl⟩
      choose g0 hg0 using fun l' => (hBs l').2
      have hall : ∀ l', (Function.update g0 l g) l' ∈ Bs l' ∧ 𝒯.an.d ((Function.update g0 l g) l') = 1 := by
        intro l'
        by_cases h : l' = l
        · subst h; simp only [Function.update_self]; exact ⟨hgB, hgd⟩
        · simp only [Function.update_of_ne h]; exact ⟨(hg0 l').1, (hg0 l').2⟩
      obtain ⟨r, -, hr⟩ := hreal' _ hall
      have := hWb r 0 (by simpa using hε.le) l
      rw [hr l, Function.update_self, spreadA_pt_zero] at this
      simpa using this
    have hdec' : Tendsto (fun k : Fin s → ℕ => ‖cf i k‖ * ρ ^ (∑ l, k l)) cofinite (𝓝 0) := by
      have hinj : Function.Injective (fun k : Fin s → ℕ => (i, k)) := fun k k' h => by simpa using congrArg Prod.snd h
      have h1 := hdec.comp hinj.tendsto_cofinite
      have h2 := h1.mul_const ((ε ^ i)⁻¹)
      rw [zero_mul] at h2
      refine Tendsto.congr (fun k => ?_) h2
      have : ε ^ i ≠ 0 := by positivity
      simp only [Function.comp]
      field_simp
    obtain ⟨x₀, hx₀, hx₀1⟩ := exists_ne_zero_norm_lt (C := C) 1 one_pos
    letI : NontriviallyNormedField C.C :=
      { (inferInstance : NormedField C.C) with
        non_trivial := ⟨x₀⁻¹, by rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hx₀, hx₀1⟩⟩ }
    refine spreadA_box (fun k => cf i k) hρ0 hdec' Z hZinf hZb (fun tt htt => ?_)
    choose g hg hgt using htt
    obtain ⟨r, hrU, hr⟩ := hreal' g (fun l => ⟨(hg l).1, (hg l).2⟩)
    have h4 := hT r i hi
    rw [hzero r hrU] at h4
    convert h4 using 2 with k
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hr l, spreadA_pt_zero, ← hgt l]
  have hcf : ∀ i < j, ∀ k, cf i k = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      exact hZ i (fun a ha => ih a ha (ha.trans hi)) Set.univ isOpen_univ ⟨r₀, trivial⟩ (fun r _ => low' i hi r)
  have hcj := hZ j hcf U hU hne hz
  intro r
  have h5 := hT r j hcf
  simp only [hcj, zero_mul] at h5
  exact (hasSum_zero.unique h5).symm

end ArtinAllFieldsProofs.RetractionTameTwist
