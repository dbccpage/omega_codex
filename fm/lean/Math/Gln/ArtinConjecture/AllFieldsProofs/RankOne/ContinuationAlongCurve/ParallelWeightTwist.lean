import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem algHom_add (a b : Emb p K → ℤ) : Loc.algHom (a + b) = Loc.algHom a * Loc.algHom b := by
  refine ContinuousMonoidHom.ext fun u => Units.ext ?_
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, Loc.algHom_apply, Loc.algHom_apply, Loc.algHom_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => zpow_add₀ ?_ _ _
  simp

theorem isFar_tw {𝔈 : Curve p} {j : ℕ} {x : Vec.Pt K} (k : ℤ) (hx : Vec.IsFar 𝔈 j x)
    (pro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖((Loc.algHom (fun _ => k) * x.χ : Kˣ →ₜ* ℂ_[p]ˣ) u : ℂ_[p]) - 1‖ < 1) :
    Vec.IsFar 𝔈 j ⟨x.n, x.η, Loc.algHom (fun _ => k) * x.χ⟩ := by
  have hm := (Loc.isAlg_algHom (K := K) fun _ => k).1.mul hx.isAlg
  have e : Loc.sm (Loc.algHom (fun _ => k) * x.χ) = Loc.sm x.χ := by
    rw [Loc.sm, Loc.sm, hm.2, (Loc.isAlg_algHom (K := K) fun _ => k).2, algHom_add, mul_div_mul_left_eq_div]
  refine ⟨hx.even, hm.1, fun u hu => ?_, pro⟩
  show (Loc.sm (Loc.algHom (fun _ => k) * x.χ) u : ℂ_[p]) = _
  rw [e]
  exact hx.sm_eq u hu

theorem tendsto_tw (𝔈 : Curve p) (k : ℤ) :
    Tendsto (fun x : Vec.Pt K => (⟨x.n, x.η, Loc.algHom (fun _ => k) * x.χ⟩ : Vec.Pt K))
      (Vec.far 𝔈 K ⊓ 𝓟 {x | ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖((Loc.algHom (fun _ => k) * x.χ : Kˣ →ₜ* ℂ_[p]ˣ) u : ℂ_[p]) - 1‖ < 1}) (Vec.far 𝔈 K) := by
  refine tendsto_iff_eventually.2 ?_
  intro P hP
  rw [Vec.eventually_far] at hP
  refine eventually_inf_principal.2 (Vec.eventually_far.2 fun j => ?_)
  obtain ⟨n₀, h⟩ := hP j
  exact ⟨n₀, fun x hn hx pro => h _ hn (isFar_tw k hx pro)⟩

omit [FiniteDimensional ℚ_[p] K] in
theorem isLocal_univ {G : Type} [CommGroup G] [TopologicalSpace G] {E : Edge p G} {S : Vec.Site K E} (hS : S.IsUniv) :
    Blk.IsLocal E S.π := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  refine ⟨1, fun u hu => ⟨S.mem u (Pow.norm_of_sub_one hu), ?_⟩⟩
  rw [hS.ℓ_π u (Pow.norm_of_sub_one hu), one_smul]
  rfl

end ArtinAllFieldsProofs.RankOneLaplace
