import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.SymmetryLimits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymAux
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

variable (F E P) in
def prodVal (ι : Λ →+* A) (S : Vec.Site K E) (h : ℕ) (φ : GL (Fin N) K → Iwasawa Λ G) (χ : Chars G C) (β α : Pole p (F.Idx N)) : A :=
  E.val ι (mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
    mu F P.s S Λ (algebraMap _ _ ∘ φ) α) χ

variable (N F P) in
def pairFn (h : ℕ) (φ : GL (Fin N) K → Iwasawa Λ G) (x : GL (Fin N) K × GL (Fin N) K) : Iwasawa Λ G :=
  φ x.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) x.2

theorem near_eq (h : ℕ) (x : GL (Fin N) K) :
    algebraMap Λ (Iwasawa Λ G) ((nearCen N F h).indicator (P.hiIn Λ) x) = (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) x := by
  by_cases m : x ∈ nearCen N F h <;> simp [m, hiIn_iwasawa]

theorem prodVal_eq {h : ℕ} {φ : GL (Fin N) K → Iwasawa Λ G} (hφ : P.IsCoef φ) (χ : Chars G C) (β α : Pole p (F.Idx N)) :
    prodVal F E P ι S h φ χ β α = E.val ι (mu₂ F S P.s (algebraMap _ _ ∘ pairFn N F P h φ) α β) χ := by
  unfold prodVal
  rw [← mu₂_prod (coef_isCont hφ) (near_isCont h)]
  simp only [pairFn, Function.comp_def, map_mul]

theorem isCoef_alg {θ : GL (Fin N) K → Λ} (hθ : P.IsCoef θ) : P.IsCoef fun x => algebraMap Λ (Iwasawa Λ G) (θ x) :=
  isCoef_map (R := Λ) (R' := Iwasawa Λ G) (Algebra.linearMap Λ (Iwasawa Λ G)) hθ

theorem transport {G₀ : Type} [CommGroup G₀] [TopologicalSpace G₀] [IsFiniteZpModule p G₀] {E₀ : Edge p G₀} {S₀ : Vec.Site K E₀} {π : G₀ →ₜ* G}
    (hπ : E₀.IsHom E π) (e : ∀ u : (K)ˣ, ‖(u : K)‖ = 1 → π (S₀.π u) = S.π u) {h a r : ℕ} (H : P.Holds F h a)
    (hr : ∀ Ω : GL (Fin N) K × GL (Fin N) K → Iwasawa Λ G₀, IsHolder F h a Ω → ∀ α β,
      (mu₂ F S₀ P.s (algebraMap _ (E₀.𝔸 Λ) ∘ Ω) α β).Over r r) {χ : Chars G C} [IsLocalHom (RingHom.id Λ)]
    (vm : ∀ (m : ℕ) (x : E₀.𝔸 Λ), Bdry.Over r m x → E.val ι (Edge.map hπ (RingHom.id Λ) x) χ = E₀.val ι x (χ.comp π))
    {θ : GL (Fin N) K → Λ} (hθ : P.IsCoef θ) (β α : Pole p (F.Idx N)) :
    prodVal F E P ι S h (fun x => algebraMap Λ _ (θ x)) χ β α = prodVal F E₀ P ι S₀ h (fun x => algebraMap Λ _ (θ x)) (χ.comp π) β α := by
  have c₀ : P.IsCoef fun x => algebraMap Λ (Iwasawa Λ G₀) (θ x) := isCoef_alg hθ
  rw [prodVal_eq (isCoef_alg hθ), prodVal_eq c₀]
  have k := vm r _ (hr _ (c₀.holder H) α β)
  rw [Overconvergence.map_mu₂ (Overconvergence.hol_map (c₀.holder H) _) hπ e (RingHom.id Λ) (fun _ => rfl)] at k
  refine (congrArg (fun f => E.val ι (mu₂ F S P.s f α β) χ) (funext fun x => ?_)).trans k
  simp only [Function.comp, pairFn, ← near_eq, ← map_mul, Edge.map_algebraMap]
  simp [Iwasawa.algebraMap_apply]

theorem sym_scalar (hι : IsPointWithWeightVariable K ι) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn C 𝔈 S P.s P.big, ∀ ψ : GL (Fin N) K → Λ, P.IsCoef ψ → ∀ α β γ,
      prodVal F E P ι S h (fun x => algebraMap Λ _ (ψ x)) y.2 β α * tn F P.s (fun x => ι (P.hiIn Λ x)) y.1 γ =
        prodVal F E P ι S h (fun x => algebraMap Λ _ (P.hiIn Λ x)) y.2 β γ * tn F P.s (fun x => ι (ψ x)) y.1 α := by
  obtain ⟨G₀, _, _, _, E₀, S₀, hS⟩ := Vec.exists_isUniv K
  obtain ⟨π, hπ, e⟩ := hS.exists_hom S
  obtain ⟨r, hr⟩ := holder_over N F P.s Λ S₀ h a
  have pull : Tendsto (fun y : Vec.Pt K × Chars G C => (y.1, y.2.comp π)) (farOn C 𝔈 S P.s P.big) (farOn C 𝔈 S₀ P.s P.big) := by
    refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩, tendsto_principal.2 ?_⟩
    · exact (tendsto_id.prodMap (hπ.tendsto C)).mono_left (inf_le_left.trans inf_le_left)
    · refine Eventually.filter_mono (inf_le_left.trans inf_le_right) (eventually_principal.2 fun y l u hu => ?_)
      exact (congrArg (fun g => (y.2 g : C)) (e u hu)).trans (l u hu)
    · exact Eventually.filter_mono inf_le_right (eventually_principal.2 fun y l => l)
  have : IsLocalHom (RingHom.id Λ) := ⟨fun _ k => k⟩
  filter_upwards [pull.eventually (sym_coef_univ hι hS H), MeasureScalarRules.of_near (Edge.val_map_uniform E₀ hι.point hπ (RingHom.id Λ) r)] with y sym vm ψ hψ α β γ
  have := sym (fun x => algebraMap Λ _ (ψ x)) (isCoef_alg hψ) α β γ
  rw [transport hπ e H hr vm hψ, transport hπ e H hr vm Par.isCoef_hi]
  simp only [prodVal, Function.comp_def, ← hiIn_iwasawa] at this ⊢
  rw [show (fun x => ev ι (algebraMap Λ (Iwasawa Λ G₀) (ψ x)) (y.2.comp π)) = fun x => ι (ψ x) from funext fun x => ev_algebraMap ι _ _,
    show (fun x => ev ι (algebraMap Λ (Iwasawa Λ G₀) (P.hiIn Λ x)) (y.2.comp π)) = fun x => ι (P.hiIn Λ x) from funext fun x => ev_algebraMap ι _ _] at this
  exact this

theorem sym_of_scalar (hι : IsPointWithWeightVariable K ι) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn C 𝔈 S P.s P.big, ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α β γ,
      prodVal F E P ι S h φ y.2 β α * tn F P.s (fun x => ev ι (P.hiIn (Iwasawa Λ G) x) y.2) y.1 γ =
        prodVal F E P ι S h (P.hiIn _) y.2 β γ * tn F P.s (fun x => ev ι (φ x) y.2) y.1 α := by
  obtain ⟨r, hr⟩ := holder_over N F P.s Λ S h a
  have alg : ∀ᶠ x in Vec.far 𝔈 K, IsAlg x.χ :=
    eventually_iSup.2 fun j => Eventually.filter_mono inf_le_right (eventually_principal.2 fun x k => k.isAlg)
  have alg' : ∀ᶠ y in farOn C 𝔈 S P.s P.big, IsAlg y.1.χ ∧ ∀ σ ∈ cmType K P.s, P.big ≤ integerWeights y.1.χ σ :=
    ((alg.prod_inl _).filter_mono (inf_le_left.trans inf_le_left)).and (Eventually.filter_mono inf_le_right (eventually_principal.2 fun y k => k.2))
  filter_upwards [sym_scalar hι H, MeasureScalarRules.of_near (E.eventually_conv hι.point r), alg'] with y sym conv k φ hφ α β γ
  have hhi : (fun x => ev ι (P.hiIn (Iwasawa Λ G) x) y.2) = fun x => ι (P.hiIn Λ x) :=
    funext fun x => (congrArg (fun z => ev ι z y.2) (hiIn_iwasawa (K := K) (Λ := Λ) (G := G) (P := P) x).symm).trans (ev_algebraMap ι _ _)
  rw [prodVal_eq hφ, hhi]
  refine tendsto_nhds_unique ((((val_cut hι.point conv hr (hφ.holder H) α β).mul_const _).congr fun U => ?_))
    ((twistedCoefficient_cut hι k.1 k.2 y.2 hφ α).const_mul (prodVal F E P ι S h (P.hiIn _) y.2 β γ))
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  have hq : P.IsCoef fun x => coeffAt U q (φ x) := isCoef_map (coeffAt U q) hφ
  have := sym _ hq α β γ
  rw [prodVal_eq (isCoef_alg hq)] at this
  simp only [hiIn_iwasawa] at this
  refine Eq.trans (congrArg (· * _) (congrArg (fun f => E.val ι (mu₂ F S P.s f α β) y.2) (funext fun x => ?_))) this
  simp only [Function.comp, pairFn, ← near_eq, ← map_mul]
  rw [mul_comm (φ x.1), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymAux
