import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.JetTransfer
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.HolomorphicCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.LeadingTerm.TwoDirections
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.ScalarChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.DimensionOverField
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

def twistedJetCoeff {𝒯₂ : An.Torus u.K} {T' : F.Lev} {e : ℤ} (γ' : Path 𝒯 t C (m · - e)) (q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G))
    (f : Chars 𝒯₂.G C → C) (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (A : Chars 𝒯₂.G C) (i : ℕ) (W : Chars 𝒯₂.G C) : C :=
  PowerSeries.coeff i (γ'.jet fun χ => f (χ.comp (q r₀) * A * W))

theorem lead_dir {𝒯₂ : An.Torus u.K} {e : ℤ} (γ' : Path 𝒯 t C (m · - e)) (φ : 𝒯₂.G →ₜ* 𝒯.G) :
    ∃ d : 𝒯₂.G → C, Continuous d ∧ (∀ a b, d (a * b) = d a + d b) ∧
      ∀ᶠ x : C in 𝓝 0, (γ'.pt x).comp φ = γ'.χ.comp φ * An.expChar (x • d) := by
  let _ : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  let d₀ : 𝒯.G → C := fun g => algebraMap ℂ_[p] C (P.padicLogarithm (γ'.κ g).1)
  have hc : Continuous d₀ := (algebraMap_isometry ℂ_[p] C.C).continuous.comp (Chars.continuous_padicLog_char p γ'.κ)
  have hd : ∀ a b, d₀ (a * b) = d₀ a + d₀ b := fun a b => by simp only [d₀]; rw [Chars.padicLog_char_apply_mul p γ'.κ a b]; exact (algebraMap ℂ_[p] C.C).map_add _ _
  refine ⟨fun g => d₀ (φ g), hc.comp (map_continuous φ), fun a b => by simp only [map_mul, hd], ?_⟩
  filter_upwards [An.Runge.ev_small (p := p) hc (Pow.inv_p_pos p)] with x hx
  refine DFunLike.ext _ _ fun g => Units.ext ?_
  have e₁ := (An.Runge.exp_spec (p := p) hc hd hx (φ g)).2.2
  have e₂ := (An.Runge.exp_spec (p := p) (hc.comp (map_continuous φ)) (fun a b => by simp only [Function.comp_apply, map_mul, hd]) (fun g => hx (φ g)) g).2.2
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul]
  rw [show γ'.pt x (φ g) = γ'.χ (φ g) * An.expChar (x • d₀) (φ g) from rfl, Units.val_mul, e₁,
    show (fun g => d₀ (φ g)) = d₀ ∘ φ from rfl, e₂]
  rfl

theorem lead_A_type {a : F.G →* Rˣ} {e : ℤ}
    {T' : F.Lev} {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) (pt : IsPt p ι)
    (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g)) :
    OfType (A.comp 𝒯₂.S.π) (fun _ => e) := by
  intro z hz
  obtain ⟨s, hs⟩ := Blk.recip_surjective z
  have hdeg : Blk.deg s.1 = 0 := by
    have h := Blk.norm_recip s
    rw [hs, hz, one_pow] at h
    have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
    exact neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (by positivity) hp.ne').1 h.symm)
  have hN : Algebra.norm ℚ_[p] (z : u.K) = ((fixingCyclotomicCharacter (weilToGalois s) : ℤ_[p]) : ℚ_[p]) := by
    have h := Blk.algNorm_recip s
    rw [hs, hdeg, zpow_zero, mul_one] at h
    rw [h]; rfl
  have hzp : ∀ a : ℤ_[p], restrictToBase ι (padicIntHom p R a) = algebraMap (PadicAlgCl p) C.C (algebraMap ℚ_[p] (PadicAlgCl p) (a : ℚ_[p])) := fun a => by
    rw [← padicIntHom_unique ((algebraMap (Z2 p) R).comp (Vec.toUnramifiedQuadraticIntegers (p := p)))]
    show ι (algebraMap R (𝕆 R) (algebraMap (Z2 p) R (Vec.toUnramifiedQuadraticIntegers a))) = _
    refine Eq.trans ?_ ((pt.z2 (Vec.toUnramifiedQuadraticIntegers a)).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C.C _).symm)
    rfl
  have hA' : ((A (𝒯₂.S.π z) : C.Cˣ) : C.C) = algebraMap (PadicAlgCl p) C.C (algebraMap ℚ_[p] (PadicAlgCl p) (Algebra.norm ℚ_[p] (z : u.K))) ^ e := by
    rw [hA, ← hs, P.local_ s, hzp, hs, hN, ← map_zpow₀, ← map_zpow₀]
    congr 2
    exact (congrArg Units.val (map_zpow (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) _ e)).trans (Units.val_zpow_eq_zpow_val _ e)
  refine hA'.trans ?_
  rw [← map_zpow₀]
  congr 1
  rw [← Blk.BlockBundleRank.prod_emb, Blk.mono, Finset.prod_zpow]
  simp

theorem lead_dom {b : ℤ} (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) {ω : Rˣ} {a : F.G →* Rˣ} {e : ℤ}
    {γ' : Path 𝒯 t C (m · - e)}
    {T' : F.Lev} {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) (pt : IsPt p ι) {Φ : MC.𝔸 R 𝒯₂.G} {f : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g)) :
    ∃ D : Set (Chars 𝒯₂.G C), HolOn D f ∧ ∀ᶠ x : C in 𝓝 0, ∀ W : Chars 𝒯₂.G C,
      (∀ g, (∀ r, q r g = q r₀ g) → W g = 1) → (γ'.pt x).comp (q r₀) * A * W ∈ D := by
  let _ : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  obtain ⟨_, _, _, _, _, _, hcont⟩ := c
  refine ⟨An.hyp C 𝒯₂.S.π (cmType u.K t) m, hcont.hol m hb, ?_⟩
  filter_upwards [γ'.pt_mem] with x hx W hW
  have h1 : (γ'.pt x).comp (q r₀) ∈ An.hyp C 𝒯₂.S.π (cmType u.K t) (m · - e) := fun σ hσ => by
    have e1 : ((γ'.pt x).comp (q r₀)).comp 𝒯₂.S.π = (γ'.pt x).comp 𝒯.S.π := by
      refine DFunLike.ext _ _ fun z => ?_
      show γ'.pt x (q r₀ (𝒯₂.S.π z)) = γ'.pt x (𝒯.S.π z)
      rw [P.site r₀ z]
      exact congrArg (fun f => γ'.pt x (f z)) 𝒯.π₀
    rw [e1]; exact hx σ hσ
  have h2 : A ∈ An.hyp C 𝒯₂.S.π (cmType u.K t) fun _ => e := fun σ _ => LocalAtP.CriticalPoints₂.wt_of_type (lead_A_type P pt A hA) σ
  have h3 : W ∈ An.hyp C 𝒯₂.S.π (cmType u.K t) 0 := fun σ _ => by
    refine LocalAtP.CriticalPoints₂.wt_of_type (m := 0) (fun z hz => ?_) σ
    have : W (𝒯₂.S.π z) = 1 := hW _ fun r => (P.site r z).trans (P.site r₀ z).symm
    simp [this, Blk.mono]
  have h4 := An.Runge.hyp_shift (An.Runge.hyp_mul h1 h2) h3
  simpa [Pi.add_def] using h4

theorem lead_coeff_approx (pt : IsPt p ι) {b : ℤ} (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) {ω : Rˣ} {a : F.G →* Rˣ} {e : ℤ}
    {γ' : Path 𝒯 t C (m · - e)}
    {T' : F.Lev} {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) {Φ : MC.𝔸 R 𝒯₂.G} {f : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g))
    {s : ℕ} (Λ : 𝒯₂.G →ₜ* Multiplicative (Fin s → ℤ_[p])) (hΛ : ∀ g, (∀ r, q r g = q r₀ g) → Λ g = 1) (i : ℕ) {ρ : ℝ} (hρ : ρ < 1) :
    Chars.Approx (Chars.ball C .univ ρ) fun V : Chars (Multiplicative (Fin s → ℤ_[p])) C => twistedJetCoeff γ' q f r₀ A i (V.comp Λ) := by
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  obtain ⟨D, hD, hmem⟩ := lead_dom hb P pt c r₀ A hA
  obtain ⟨d, hc, hd, hpt⟩ := lead_dir γ' (q r₀)
  let χ₁ : Chars 𝒯₂.G C := γ'.χ.comp (q r₀) * A
  have key : ∀ (x : C) (V : Chars (Multiplicative (Fin s → ℤ_[p])) C), (γ'.pt x).comp (q r₀) = γ'.χ.comp (q r₀) * An.expChar (x • d) →
      (γ'.pt x).comp (q r₀) * A * V.comp Λ = χ₁ * (An.expChar (x • d) * V.comp Λ).comp (.id 𝒯₂.G) := fun x V h => by
    rw [h]
    refine DFunLike.ext _ _ fun g => ?_
    simp only [χ₁, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.id_toFun]
    ac_rfl
  have hW : ∀ (V : Chars (Multiplicative (Fin s → ℤ_[p])) C) g, (∀ r, q r g = q r₀ g) → (V.comp Λ) g = 1 := fun V g hg => by
    show V (Λ g) = 1
    rw [hΛ g hg, map_one]
  refine lead_series_approx (p := p) (hD.affine χ₁ (.id 𝒯₂.G)) hc hd Λ (r := max ρ (1 / 2)) (lt_max_of_lt_right one_half_pos) (max_lt hρ one_half_lt_one)
    (fun V hV g _ => (hV (Λ g) (Set.mem_univ _)).trans (le_max_left _ _)) ?_ (fun V n => twistedJetCoeff γ' q f r₀ A n (V.comp Λ)) (fun V _ => ?_) i
  · filter_upwards [hmem, hpt] with x hx h V _
    show χ₁ * (An.expChar (x • d) * V.comp Λ).comp (.id 𝒯₂.G) ∈ D
    exact key x V h ▸ hx _ (hW V)
  · have hspec : ∃ a : PowerSeries C, ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a.coeff n) (f ((γ'.pt x).comp (q r₀) * A * V.comp Λ)) := by
      have hdom : ∀ᶠ x : C in 𝓝 0, χ₁ * An.expChar (x • d) ∈ {χ : Chars 𝒯₂.G C | V.comp Λ * χ.comp (.id 𝒯₂.G) ∈ D} := by
        filter_upwards [hmem, hpt] with x hx h
        show V.comp Λ * (χ₁ * An.expChar (x • d)).comp (.id 𝒯₂.G) ∈ D
        convert hx _ (hW V) using 1
        rw [h]
        refine DFunLike.ext _ _ fun g => ?_
        simp only [χ₁, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.id_toFun]
        ac_rfl
      obtain ⟨a, ha⟩ := An.HolOn.series p (hD.affine (V.comp Λ) (.id 𝒯₂.G)) hc hd hdom
      refine ⟨PowerSeries.mk a, ?_⟩
      filter_upwards [ha, hpt] with x hx h
      simp only [PowerSeries.coeff_mk]
      have e : (γ'.pt x).comp (q r₀) * A * V.comp Λ = V.comp Λ * (χ₁ * An.expChar (x • d)).comp (.id 𝒯₂.G) := by
        rw [h]
        refine DFunLike.ext _ _ fun g => ?_
        simp only [χ₁, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.id_toFun]
        ac_rfl
      rw [e]; exact hx
    have hj := Classical.epsilon_spec (p := fun a : PowerSeries C => ∀ᶠ x : C in 𝓝 0,
      HasSum (fun n => x ^ n • a.coeff n) (f ((γ'.pt x).comp (q r₀) * A * V.comp Λ))) hspec
    filter_upwards [hj, hpt] with x hx h
    rw [← key x V h]
    exact hx

theorem lead_expChar_add {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {d δ : G → C}
    (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) (hcδ : Continuous δ) (hdδ : ∀ a b, δ (a * b) = δ a + δ b) {x : C}
    (h₁ : ∀ g, ‖x * d g‖ < (p : ℝ)⁻¹) (h₂ : ∀ g, ‖x * δ g‖ < (p : ℝ)⁻¹) :
    An.expChar (x • fun g => d g + δ g) = An.expChar (x • d) * An.expChar (x • δ) := by
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  have h₃ : ∀ g, ‖x * (d g + δ g)‖ < (p : ℝ)⁻¹ := fun g => by
    rw [mul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h₁ g) (h₂ g))
  have hs := An.Runge.exp_spec (p := p) (d := fun g => d g + δ g) (hc.add hcδ) (fun u v => by simp only [Pi.add_apply, hd, hdδ]; ring) (x := x) h₃
  refine DFunLike.ext _ _ fun g => Units.ext ?_
  have k₁ := An.Runge.exp_spec (p := p) hc hd h₁ g
  have k₂ := An.Runge.exp_spec (p := p) hcδ hdδ h₂ g
  have pl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
  have n₁ : ‖(An.expChar (x • d) g : C.C) - 1‖ < (p : ℝ)⁻¹ := k₁.1 ▸ h₁ g
  have n₂ : ‖(An.expChar (x • δ) g : C.C) - 1‖ < (p : ℝ)⁻¹ := k₂.1 ▸ h₂ g
  have n₃ : ‖(An.expChar (x • fun g => d g + δ g) g : C.C) - 1‖ < (p : ℝ)⁻¹ := (hs g).1 ▸ h₃ g
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul]
  refine HasLog.eq_of_padicLog_eq (p := p) n₃ ?_ ?_
  · rw [show ((An.expChar (x • d) g : C.C) * (An.expChar (x • δ) g : C.C) - 1) = ((An.expChar (x • d) g : C.C) - 1) * ((An.expChar (x • δ) g : C.C) - 1) + (((An.expChar (x • d) g : C.C) - 1) + ((An.expChar (x • δ) g : C.C) - 1)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (n₂.trans pl).le).trans_lt n₁))
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt n₁ n₂)))
  · rw [(hs g).2.1, (HasLog.of_lt p (n₁.trans pl)).padicLog_mul (.of_lt p (n₂.trans pl)), k₁.2.1, k₂.2.1, mul_add]

theorem lead_diag (pt : IsPt p ι) {b : ℤ} (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) {ω : Rˣ} {k : ℕ} {a : F.G →* Rˣ} {e : ℤ}
    {γ' : Path 𝒯 t C (m · - e)}
    {T' : F.Lev} {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G} {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)}
    {a₂ : 𝒯₂.G →* Rˣ} (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) {Φ : MC.𝔸 R 𝒯₂.G} {f : Chars 𝒯₂.G C → C}
    (c : 𝒯₂.Continues M t b (An.ref R w) ω Φ ⟨C, ι, pt⟩ f)
    (r₀ r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') (A : Chars 𝒯₂.G C) (hA : ∀ g, (A g : C) = restrictToBase ι (a₂ g))
    (hz : PowerSeries.X ^ (k + 1) ∣ γ'.jet fun χ => f (χ.comp (q r) * A))
    {n : ℕ} (hn : n ≤ k) (low : ∀ i < n, ∀ W : Chars 𝒯₂.G C, (∀ g, (∀ r, q r g = q r₀ g) → W g = 1) → twistedJetCoeff γ' q f r₀ A i W = 0)
    (W : Chars 𝒯₂.G C) (hW : ∀ g, (W g : C) = γ'.χ (q r g / q r₀ g)) :
    twistedJetCoeff γ' q f r₀ A n W = 0 := by
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  obtain ⟨D, hD, hmem⟩ := lead_dom (γ' := γ') hb P pt c r₀ A hA
  obtain ⟨d, hc, hd, hpt⟩ := lead_dir γ' (q r₀)
  let φ : 𝒯₂.G →ₜ* 𝒯.G := q r / q r₀
  obtain ⟨δ, hcδ, hdδ, hptδ⟩ := lead_dir γ' φ
  have hWφ : W = γ'.χ.comp φ := DFunLike.ext _ _ fun g => Units.ext (by rw [hW g]; rfl)
  let χ₁ : Chars 𝒯₂.G C := γ'.χ.comp (q r₀) * A * W
  have tame : ∀ x : C, (γ'.pt x).comp φ = γ'.χ.comp φ * An.expChar (x • δ) → ∀ g, (∀ r, q r g = q r₀ g) → (W * An.expChar (x • δ)) g = 1 := fun x hx g hg => by
    rw [hWφ, ← hx]
    show γ'.pt x (q r g / q r₀ g) = 1
    rw [hg r, div_self', map_one]
  have key : ∀ z x : C, (γ'.pt z).comp (q r₀) = γ'.χ.comp (q r₀) * An.expChar (z • d) →
      (γ'.pt z).comp (q r₀) * A * (W * An.expChar (x • δ)) = χ₁ * ((An.expChar (z • d) * An.expChar (x • δ) : Chars 𝒯₂.G C).comp (.id 𝒯₂.G)) := fun z x hz => by
    rw [hz]
    refine DFunLike.ext _ _ fun g => ?_
    simp only [χ₁, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.id_toFun]
    ac_rfl
  have keyd : ∀ z : C, (γ'.pt z).comp (q r₀) = γ'.χ.comp (q r₀) * An.expChar (z • d) → (γ'.pt z).comp φ = γ'.χ.comp φ * An.expChar (z • δ) →
      (γ'.pt z).comp (q r) * A = χ₁ * ((An.expChar (z • d) * An.expChar (z • δ) : Chars 𝒯₂.G C).comp (.id 𝒯₂.G)) := fun z h1 h2 => by
    rw [← key z z h1, hWφ, ← h2]
    refine DFunLike.ext _ _ fun g => ?_
    show γ'.pt z (q r g) * A g = γ'.pt z (q r₀ g) * A g * γ'.pt z (q r g / q r₀ g)
    rw [mul_right_comm, ← map_mul, mul_div_cancel]
  have cid : ∀ χ : Chars 𝒯₂.G C, ContinuousMonoidHom.comp χ (.id 𝒯₂.G) = χ := fun χ => DFunLike.ext _ _ fun _ => rfl
  obtain ⟨N, hN, hmemN⟩ : ∃ N ∈ 𝓝 (0 : C), ∀ z ∈ N, ((γ'.pt z).comp (q r₀) = γ'.χ.comp (q r₀) * An.expChar (z • d) ∧
      (γ'.pt z).comp φ = γ'.χ.comp φ * An.expChar (z • δ)) ∧ ∀ V : Chars 𝒯₂.G C, (∀ g, (∀ r, q r g = q r₀ g) → V g = 1) → (γ'.pt z).comp (q r₀) * A * V ∈ D :=
    ⟨_, (hpt.and hptδ).and hmem, fun z hz => hz⟩
  have inD : ∀ z ∈ N, ∀ x ∈ N, χ₁ * ((An.expChar (z • d) * An.expChar (x • δ) : Chars 𝒯₂.G C).comp (.id 𝒯₂.G)) ∈ D := fun z hz x hx =>
    key z x (hmemN z hz).1.1 ▸ (hmemN z hz).2 _ (tame x (hmemN x hx).1.2)
  have ha : ∀ᶠ x : C in 𝓝 0, ∀ᶠ z : C in 𝓝 0, HasSum (fun i => z ^ i • twistedJetCoeff γ' q f r₀ A i (W * An.expChar (x • δ)))
      (f (χ₁ * ((An.expChar (z • d) * An.expChar (x • δ) : Chars 𝒯₂.G C).comp (.id 𝒯₂.G)))) := by
    filter_upwards [hN] with x hx
    let V : Chars 𝒯₂.G C := W * An.expChar (x • δ)
    let χ₀ : Chars 𝒯₂.G C := γ'.χ.comp (q r₀) * A
    have e0 : ∀ z, (γ'.pt z).comp (q r₀) = γ'.χ.comp (q r₀) * An.expChar (z • d) →
        (γ'.pt z).comp (q r₀) * A * V = V * (χ₀ * An.expChar (z • d)).comp (.id 𝒯₂.G) := fun z h => by
      rw [h]
      refine DFunLike.ext _ _ fun g => ?_
      simp only [χ₀, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.id_toFun]
      ac_rfl
    have hdom : ∀ᶠ z : C in 𝓝 0, χ₀ * An.expChar (z • d) ∈ {χ : Chars 𝒯₂.G C | V * χ.comp (.id 𝒯₂.G) ∈ D} := by
      filter_upwards [hN] with z hz
      show V * (χ₀ * An.expChar (z • d)).comp (.id 𝒯₂.G) ∈ D
      rw [← e0 z (hmemN z hz).1.1]
      exact (hmemN z hz).2 _ (tame x (hmemN x hx).1.2)
    obtain ⟨a, ha⟩ := An.HolOn.series p (hD.affine V (.id 𝒯₂.G)) hc hd hdom
    have hj := Classical.epsilon_spec (p := fun a : PowerSeries C => ∀ᶠ z : C in 𝓝 0,
      HasSum (fun i => z ^ i • a.coeff i) (f ((γ'.pt z).comp (q r₀) * A * V))) ⟨PowerSeries.mk a, by
        filter_upwards [ha, hN] with z hz hzN
        simp only [PowerSeries.coeff_mk]
        rw [e0 z (hmemN z hzN).1.1]; exact hz⟩
    filter_upwards [hj, hN] with z hz hzN
    rw [← key z x (hmemN z hzN).1.1]
    exact hz
  have hdiag : ∀ᶠ x : C in 𝓝 0, HasSum (fun i => x ^ i • PowerSeries.coeff i (γ'.jet fun χ => f (χ.comp (q r) * A)))
      (f (χ₁ * ((An.expChar (x • d) * An.expChar (x • δ) : Chars 𝒯₂.G C).comp (.id 𝒯₂.G)))) := by
    have hdom : ∀ᶠ x : C in 𝓝 0, χ₁ * An.expChar (x • fun g => d g + δ g) ∈ D := by
      filter_upwards [hN, An.Runge.ev_small (p := p) hc (Pow.inv_p_pos p), An.Runge.ev_small (p := p) hcδ (Pow.inv_p_pos p)] with x hx h1 h2
      rw [lead_expChar_add hc hd hcδ hdδ h1 h2]
      simpa only [cid] using inD x hx x hx
    obtain ⟨a, ha⟩ := An.HolOn.series p hD (d := fun g => d g + δ g) (hc.add hcδ) (fun u v => by simp only [Pi.add_apply, hd, hdδ]; ring) hdom
    have hj := Classical.epsilon_spec (p := fun a : PowerSeries C => ∀ᶠ z : C in 𝓝 0,
      HasSum (fun i => z ^ i • a.coeff i) (f ((γ'.pt z).comp (q r) * A))) ⟨PowerSeries.mk a, by
        filter_upwards [ha, hN, An.Runge.ev_small (p := p) hc (Pow.inv_p_pos p), An.Runge.ev_small (p := p) hcδ (Pow.inv_p_pos p)] with z hz hzN h1 h2
        simp only [PowerSeries.coeff_mk]
        rw [lead_expChar_add hc hd hcδ hdδ h1 h2] at hz
        rw [keyd z (hmemN z hzN).1.1 (hmemN z hzN).1.2, cid]; exact hz⟩
    filter_upwards [hj, hN] with z hz hzN
    rw [← keyd z (hmemN z hzN).1.1 (hmemN z hzN).1.2]
    exact hz
  have h := lead_two_dir (p := p) (hD.affine χ₁ (.id 𝒯₂.G)) hc hd hcδ hdδ ⟨N, hN, inD⟩
    (fun x i => twistedJetCoeff γ' q f r₀ A i (W * An.expChar (x • δ))) ha _ hdiag (n := n)
    (by filter_upwards [hptδ] with x hx i hi; exact low i hi _ (tame x hx)) (PowerSeries.X_pow_dvd_iff.1 hz n (Nat.lt_succ_of_le hn))
  have e1 : An.expChar ((0 : C) • δ) = 1 := DFunLike.ext _ _ fun g => Units.ext (by
    rw [(An.Runge.exp_spec (p := p) hcδ hdδ (x := (0 : C)) (by simp [Pow.inv_p_pos p]) g).2.2, zero_mul, NormedSpace.exp_zero]; rfl)
  simp only [e1, mul_one] at h
  exact h

end ArtinAllFieldsProofs.RetractionTameTwist
