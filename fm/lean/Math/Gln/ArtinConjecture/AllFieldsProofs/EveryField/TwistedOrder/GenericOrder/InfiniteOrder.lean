import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.LeadingCoefficient
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.TameCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.PowerSeriesFamily
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.TwistedPoint
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Companions.TameTwists.KernelSize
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


theorem spreadA_expand (anti : StrictAnti w) (pt : IsPt p ι) {b : ℤ} (low : ∀ i, 1 ≤ w i + b) (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ)
    (np : ∃ σ τ, m σ ≠ m τ) {ω : Rˣ} {k : ℕ} {γ : Path 𝒯 t C m} {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0))
    {γ' : Path 𝒯 t C (m · - e)} (dir : γ'.toDir = γ.toDir) (eq : ∀ g, γ'.χ (𝒯.π g) * restrictToBase ι (a (B.loc F.K u.emb g)) = γ.χ (𝒯.π g))
    {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) {Φ : MC.𝔸 R 𝒯₂.G} {f f' : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (c' : 𝒯₂.Continues M t (b - e) (An.ref R (w · + e)) ω (tw a₂ Φ) ⟨C, ι, pt⟩ f')
    (rel : ∀ χ χ' : Chars 𝒯₂.G C, (∀ g, (χ' g : C) = χ g * restrictToBase ι (a₂ g)) → f' χ = f χ')
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (h₀ : ¬ PowerSeries.X ^ (k + 1) ∣ γ.jet fun χ => f (χ.comp (q r₀)))
    (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g)) :
    ∃ (s : ℕ) (τ : Fin s → 𝒯₂.G) (ε ρ : ℝ) (c : ℕ → (Fin s → ℕ) → C),
      0 < ε ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ r i, 𝒯.an.d (q r (τ i) / q r₀ (τ i)) = 1) ∧
      Tendsto (fun ak : ℕ × (Fin s → ℕ) => ‖c ak.1 ak.2‖ * ε ^ ak.1 * ρ ^ (∑ i, ak.2 i)) cofinite (𝓝 0) ∧
      (∀ r (x : C), ‖x‖ ≤ ε → ∀ i, ‖((γ'.pt x (q r (τ i) / q r₀ (τ i)) : C) - 1)‖ ≤ ρ) ∧
      (∀ r (x : C), ‖x‖ ≤ ε → HasSum (fun ak : ℕ × (Fin s → ℕ) =>
        c ak.1 ak.2 * x ^ ak.1 * ∏ i, ((γ'.pt x (q r (τ i) / q r₀ (τ i)) : C) - 1) ^ ak.2 i)
        (f ((γ'.pt x).comp (q r) * A))) ∧
      (∀ r i, ContinuousAt (fun x : C => ((γ'.pt x (q r (τ i) / q r₀ (τ i)) : C))) 0) ∧
      (∀ r, ∃ b : ℕ → C, ∀ᶠ x in 𝓝 (0 : C), HasSum (fun n => x ^ n • b n) (f ((γ'.pt x).comp (q r) * A))) ∧
      (∀ U : Set (CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T'), IsOpen U → U.Nonempty →
        ∃ Bs : Fin s → Set 𝒯.G, (∀ i, IsOpen (Bs i) ∧ (Bs i ∩ {g | 𝒯.an.d g = 1}).Nonempty) ∧
          ∀ y : Fin s → 𝒯.G, (∀ i, y i ∈ Bs i ∧ 𝒯.an.d (y i) = 1) → ∃ r ∈ U, ∀ i, q r (τ i) / q r₀ (τ i) = y i) := by
  have : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  obtain ⟨s, τ, ev, hd1, hev, hh, hbox⟩ := spreadA_coords dp P r₀
  obtain ⟨e₀, α, z, -, -, -, hcont⟩ := c
  have hκ : γ'.κ = γ.κ := congrArg Dir.κ dir
  let D : 𝒯.G → C.C := fun g => algebraMap ℂ_[p] C.C (ArtinSoluble.P.padicLogarithm (γ'.κ g).1)
  obtain ⟨hDc, hDm⟩ := spreadA_dir_hom (C := C) γ'.toDir
  let d : 𝒯₂.G → C.C := fun g => D (q r₀ g)
  have hdc : Continuous d := hDc.comp (q r₀).continuous
  have hdm : ∀ g g', d (g * g') = d g + d g' := fun g g' => by simp only [d, map_mul]; exact hDm _ _
  have hsmallD : ∀ᶠ x : C.C in 𝓝 0, ∀ g, ‖x * D g‖ < (p : ℝ)⁻¹ := An.Runge.ev_small hDc (Pow.inv_p_pos p)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (hsmallD.and γ.pt_mem)
  obtain ⟨ρ₀, -, ρ₀1, hρ₀⟩ := ArtinSoluble.L.Chars.exists_ball γ'.χ
  obtain ⟨ρ, hρlo, hρ1⟩ := exists_between (max_lt ρ₀1 (Pow.inv_p_lt p) : max ρ₀ (p : ℝ)⁻¹ < 1)
  have hρ0 : 0 < ρ := ((Pow.inv_p_pos p).trans_le (le_max_right _ _)).trans hρlo
  obtain ⟨a', ha', ha0⟩ : ∃ a' : C.C, (∀ g, ‖a' * D g‖ < (p : ℝ)⁻¹) ∧ a' ≠ 0 ∧ ‖a'‖ < δ := by
    obtain ⟨k₀, hk₀⟩ := ((An.Runge.tendsto_p p C.C).eventually (hsmallD.and (Metric.ball_mem_nhds 0 δ0))).exists
    exact ⟨_, hk₀.1, pow_ne_zero _ (An.Runge.p_ne p C.C), by simpa using hk₀.2⟩
  obtain ⟨ha0, haδ⟩ := ha0
  have hε : 0 < ‖a'‖ * ρ := mul_pos (norm_pos_iff.2 ha0) hρ0
  have hlt : ∀ x : C.C, ‖x‖ ≤ ‖a'‖ * ρ → (∀ g, ‖x * D g‖ < (p : ℝ)⁻¹) ∧ γ.pt x ∈ 𝒯.hyp t C m := fun x hx =>
    hδ (by rw [dist_zero_right]; exact (hx.trans (mul_le_of_le_one_right (norm_nonneg _) hρ1.le)).trans_lt haδ)
  have hexp : ∀ x : C.C, ‖x‖ ≤ ‖a'‖ * ρ → (An.expChar (x • D)).comp (q r₀) = An.expChar (x • d) := fun x hx =>
    Chars.ext_val fun g => (An.Runge.exp_spec hDc hDm (hlt x hx).1 (q r₀ g)).2.2.trans
      (An.Runge.exp_spec hdc hdm (fun g => (hlt x hx).1 _) g).2.2.symm
  let χ₁ : Chars 𝒯₂.G C.C := γ'.χ.comp (q r₀) * A
  have hpt : ∀ x : C.C, ‖x‖ ≤ ‖a'‖ * ρ → (γ'.pt x).comp (q r₀) * A = χ₁ * An.expChar (x • d) := fun x hx => by
    rw [← hexp x hx]
    refine Chars.ext_val fun g => ?_
    simp only [χ₁, Path.pt, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul]
    exact mul_right_comm _ _ _
  have hsite := spreadA_site_eq dir eq loc P A hA r₀
  have hmem : ∀ x : C.C, ‖x‖ ≤ ‖a'‖ * ρ → ∀ ψ : Chars (Multiplicative (Fin s → ℤ_[p])) C.C,
      χ₁ * An.expChar (x • d) * ψ.comp ev ∈ An.hyp C.C 𝒯₂.S.π (cmType u.K t) m := fun x hx ψ σ hσ => by
    refine Eq.trans ?_ ((hlt x hx).2 σ hσ)
    refine congrArg (fun δ : (↥u.K)ˣ → C.Cˣ => wt δ σ) (funext fun y => ?_)
    rw [← hpt x hx]
    simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, hev, map_one, mul_one]
    exact hsite x y
  have hH : An.HolOn (An.hyp C.C 𝒯₂.S.π (cmType u.K t) m) f := hcont.hol m hb
  obtain ⟨cc, hcc, hsum⟩ := spreadA_family hH χ₁ hdc hdm ev hρ0 hρ1 ha0
    (fun g => (norm_mul a' (d g)).symm.trans_lt (ha' _)) hmem
  have hball : ∀ (x : C.C), ‖x‖ ≤ ‖a'‖ * ρ → ∀ g, ‖(γ'.pt x g : C.C) - 1‖ ≤ ρ := fun x hx g => by
    have h1 := An.Runge.exp_spec hDc hDm (hlt x hx).1 g
    simp only [Path.pt, ContinuousMonoidHom.mul_apply, Units.val_mul]
    refine le_trans ?_ hρlo.le
    rw [show ∀ u v : C.C, u * v - 1 = u * (v - 1) + (u - 1) from fun u v => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hρ₀ g trivial).trans (le_max_left _ _)))
    rw [norm_mul, Chars.norm_eq_one, one_mul]
    exact h1.1.trans_le (((hlt x hx).1 g).le.trans (le_max_right _ _))
  have hfac : ∀ r x, ‖x‖ ≤ ‖a'‖ * ρ → ∃ ψ : Chars (Multiplicative (Fin s → ℤ_[p])) C.C,
      (∀ i, (ψ (.ofAdd (Pi.single i 1)) : C.C) = γ'.pt x (q r (τ i) / q r₀ (τ i))) ∧
      (γ'.pt x).comp (q r) * A = χ₁ * An.expChar (x • d) * ψ.comp ev := fun r x hx => by
    obtain ⟨h, hi, hg⟩ := hh r
    refine ⟨(γ'.pt x).comp h, fun i => ?_, ?_⟩
    · simp [hi]
    · rw [← hpt x hx]
      refine Chars.ext_val fun g => ?_
      simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul, hg, map_mul]
      exact mul_right_comm _ _ _
  refine ⟨s, τ, ‖a'‖ * ρ, ρ, cc, hε, hρ0, hρ1, hd1, hcc, fun r x hx i => hball x hx _, ?_, ?_, ?_, hbox⟩
  · intro r x hx
    obtain ⟨ψ, hψ, hr⟩ := hfac r x hx
    rw [hr]
    have := hsum x ψ hx (fun i => by rw [hψ]; exact hball x hx _)
    simpa only [hψ] using this
  · intro r i
    have := spreadA_pt_continuousAt γ' hDc hDm (q r (τ i) / q r₀ (τ i))
    exact this
  · intro r
    have hdr : Continuous fun g => D (q r g) := hDc.comp (q r).continuous
    obtain ⟨b', hb'⟩ := An.HolOn.series (p := p) (χ₁ := γ'.χ.comp (q r) * A) hH hdr
      (fun g g' => by simp only [map_mul]; exact hDm _ _) (by
        filter_upwards [Metric.closedBall_mem_nhds (0 : C.C) hε] with x hx
        have hx' : ‖x‖ ≤ ‖a'‖ * ρ := by simpa using hx
        obtain ⟨ψ, -, hr⟩ := hfac r x hx'
        have := hmem x hx' ψ
        rw [← hr, spreadA_pt_comp γ' hDc hDm (hlt x hx').1 (q r) A] at this
        exact this)
    refine ⟨b', ?_⟩
    filter_upwards [hb', Metric.closedBall_mem_nhds (0 : C.C) hε] with x hx hx2
    rw [spreadA_pt_comp γ' hDc hDm (hlt x (by simpa using hx2)).1 (q r) A]
    exact hx

theorem spreadA_inf_order (np : ∃ σ τ, m σ ≠ m τ) {e : ℤ} (γ' : Path 𝒯 t C (m · - e)) (Bs : Set 𝒯.G) (hB : IsOpen Bs)
    (hne : (Bs ∩ {g | 𝒯.an.d g = 1}).Nonempty) :
    ((fun g => ((γ'.χ g : C) - 1)) '' (Bs ∩ {g | 𝒯.an.d g = 1})).Infinite := by
  exact ArtinAllFields.EF.Companions₂.TameTwists.inf_order np γ' Bs hB hne

end ArtinAllFieldsProofs.RetractionTameTwist
