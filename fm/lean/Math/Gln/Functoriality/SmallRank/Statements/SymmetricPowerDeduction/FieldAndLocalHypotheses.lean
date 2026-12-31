import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.AutomorphicData
open NumberField IsDedekindDomain Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData

structure FieldFacts : Prop where
  sum_deg : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v, ∑ w ∈ above h v, deg h w = rk F K
  unram : ∀ {F K : TotallyRealSubfield} (h : F ≤ K), ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, placeRamificationIdx h w = 1
  quad : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) (D B : Finset (TotallyRealFieldFinitePlace F)), ∃ (F' K' : TotallyRealSubfield) (hF : F ≤ F')
    (hK : K ≤ K') (_ : F' ≤ K'), K'.K = K.K ⊔ F'.K ∧ rk F F' = 2 ∧ rk K K' = 2 ∧
    (∀ v', finitePlaceBelow hF v' ∈ D → deg hF (.inl v') = 1) ∧
    (∀ w', finitePlaceBelow h (finitePlaceBelow hK w') ∈ D → deg hK (.inl w') = 1) ∧
    ∃ v₁ ∉ B, (∀ v', finitePlaceBelow hF v' = v₁ → placeRamificationIdx hF v' = 2) ∧
      ∀ w', finitePlaceBelow h (finitePlaceBelow hK w') = v₁ → placeRamificationIdx hK w' = 2

def Brauer : Prop := ∀ (Γ : Type) [Group Γ] [Finite Γ], ∃ (I : Type) (_ : Fintype I) (n : I → ℤ)
  (H : I → Subgroup Γ) (χ : ∀ i, H i →* ℂˣ), (∀ i, Group.IsSolvable (H i)) ∧
  ∀ g, ∑ i, (n i : ℂ) * indChar (H i) (χ i) g = 1

structure LocalFacts (W : AutomorphicData) : Prop where
  laws : ∀ K v, (W.loc K v).Laws
  q_eq : ∀ K (v : TotallyRealFieldFinitePlace K), (W.loc K (.inl v)).q = qv v
  unr_one : ∀ K (v : TotallyRealFieldFinitePlace K), (W.loc K (.inl v)).unr (W.loc K _).one ∧ (W.loc K (.inl v)).ev (W.loc K _).one = 1
  re_one : ∀ K (v : TotallyRealFieldInfinitePlace K), W.re v (W.loc K _).one = .inl (false, 0)
  re_dim : ∀ K (v : TotallyRealFieldInfinitePlace K) a, (W.loc K _).dim a = (W.re v a).dim ∧ (W.loc K _).len a = 1
  re_dual : ∀ K (v : TotallyRealFieldInfinitePlace K) a, W.re v ((W.loc K _).dual a) = (W.re v a).dual
  real_tensor : ∀ K (v : TotallyRealFieldInfinitePlace K) a b, ((W.loc K _).ten a b).map (W.re v) = (W.re v a).realWeilTensorDecomposition (W.re v b)
  re_L : ∀ K (v : TotallyRealFieldInfinitePlace K) a, (W.loc K _).Linv a = (W.re v a).RealWeilLFactorInv
  re_res : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h (.inr w) = .inr v →
    (∀ a, (W.res h (.inr v) (.inr w) a).map (W.re w) = {W.re v a}) ∧
    ∀ a, (W.ind h (.inr v) (.inr w) a).map (W.re v) = {W.re w a}
  res_dim : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ a,
    ((W.res h v w a).map (W.loc K w).dim).sum = (W.loc F v).dim a
  ind_dim : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ a,
    ((W.ind h v w a).map (W.loc F v).dim).sum = deg h w * (W.loc K w).dim a
  restrictTensor : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ φ ψ : (W.loc F v).Par,
    restrictParameter h v w (tenP φ ψ) = tenP (restrictParameter h v w φ) (restrictParameter h v w ψ)
  res_dual : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ φ : (W.loc F v).Par,
    restrictParameter h v w (dualP φ) = dualP (restrictParameter h v w φ)
  ind_dual : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ φ : (W.loc K w).Par,
    induceParameter h v w (dualP φ) = dualP (induceParameter h v w φ)
  proj : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ (φ : (W.loc F v).Par)
    (ψ : (W.loc K w).Par), tenP φ (induceParameter h v w ψ) = induceParameter h v w (tenP (restrictParameter h v w φ) ψ)
  mackey : ∀ {F K F' K' : TotallyRealSubfield} (h : F ≤ K) (hF : F ≤ F') (hK : K ≤ K') (h' : F' ≤ K'),
    K'.K = K.K ⊔ F'.K → rk K K' = rk F F' → ∀ φ : W.Fam K,
    RestrictFamily hF (InduceFamily h φ) = InduceFamily h' (RestrictFamily hK φ)
  split : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → deg h w = 1 →
    ∃ e : (W.loc F v).Irr ≃ (W.loc K w).Irr, ∀ a, W.res h v w a = {e a} ∧
      (W.loc K w).cu (e a) = e ((W.loc F v).cu a) ∧ (W.loc K w).len (e a) = (W.loc F v).len a ∧
      ((W.loc K w).unr (e a) ↔ (W.loc F v).unr a)
  res_unr : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, finitePlaceBelow h w = v → ∀ a, (W.loc F (.inl v)).unr a →
    ∃ c, W.res h (.inl v) (.inl w) a = {c} ∧ (W.loc K (.inl w)).unr c ∧
      (W.loc K (.inl w)).ev c = (W.loc F (.inl v)).ev a ^ placeResidueDeg h w
  ind_unr : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, finitePlaceBelow h w = v → placeRamificationIdx h w = 1 →
    qv w = qv v ^ placeResidueDeg h w ∧ 1 ≤ placeResidueDeg h w ∧ ∀ a, (W.loc K (.inl w)).unr a →
    (∀ c ∈ W.ind h (.inl v) (.inl w) a, (W.loc F (.inl v)).unr c) ∧ ∀ k : ℕ,
      DirichletSeriesPositivity.trPow ((W.ind h (.inl v) (.inl w) a).map (W.loc F (.inl v)).ev) k
        = if placeResidueDeg h w ∣ k then placeResidueDeg h w * (W.loc K (.inl w)).ev a ^ (k / placeResidueDeg h w) else 0
  ind_L : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ (φ : (W.loc K w).Par) s,
    ParameterLFactorInv (induceParameter h v w φ) s = ParameterLFactorInv φ s ∧ parameterEpsilon (induceParameter h v w φ) s = W.lam h w ^ parameterDim φ * parameterEpsilon φ s
  lam_prod : ∀ {F K : TotallyRealSubfield} (h : F ≤ K), ∀ᶠ S : Finset (Pl K) in atTop, ∏ w ∈ S, W.lam h w = 1

structure AutFacts (W : AutomorphicData) : Prop where
  rank_pos : ∀ {K} (ρ : W.Cusp K), 0 < W.rank ρ
  par_dim : ∀ {K} (ρ : W.Cusp K) v, parameterDim (W.par ρ v) = W.rank ρ
  par_unr : ∀ {K} (ρ : W.Cusp K), ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (W.par ρ (.inl v))
  par_one : ∀ K v, W.par (W.one K) v = {((W.loc K v).one, 0)}
  par_dual : ∀ {K} (ρ : W.Cusp K), W.par (W.dual ρ) = dualFamily₂ (W.par ρ)
  par_tw : ∀ {K} (ρ χ : W.Cusp K), W.rank χ = 1 → W.par (W.tw ρ χ) = tensorFamily₂ (W.par ρ) (W.par χ)
  cc_unit : ∀ {K} (ρ : W.Cusp K) (v : TotallyRealFieldFinitePlace K), Unr (W.par ρ (.inl v)) →
    ‖(sat (W.par ρ (.inl v))).prod‖ = 1
  cc : ∀ {K} (ρ : W.Cusp K), HasTrivialCentralCharacter ρ → ∀ v, detSign (reP (W.par ρ) v) = 0
  exp : ∀ {K} (ρ : W.Cusp K) v, Small (W.par ρ v) ∧
    (W.par ρ v).map (fun a => (a.1, -a.2)) = W.par ρ v
  smo : ∀ {K} (S S' : W.IsobaricSumRealShifts K), (∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, isobaricParameter S (.inl v) = isobaricParameter S' (.inl v)) → S = S'
  rs : ∀ {K} (ρ ρ' : W.Cusp K), ∀ᶠ S : Finset (Pl K) in atTop, ∃ L : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → HasPartialEulerProduct (tr (tensorFamily₂ (W.par ρ) (dualFamily₂ (W.par ρ')))) S s (L s)) ∧
    DifferentiableOn ℂ L {s | 1 < s.re} ∧
    (∀ w : ℂ, 1 ≤ w.re → ∃ c > 0, ∀ᶠ s in 𝓝[≠] w, c ≤ ‖L s‖) ∧
    (ρ = ρ' → ∃ c ≠ 0, Tendsto (fun s => (s - 1) * L s) (𝓝[≠] 1) (𝓝 c)) ∧
    (ρ ≠ ρ' → ∃ c ≠ 0, Tendsto L (𝓝[≠] 1) (𝓝 c))
  rankinSelberg_functionalEq : ∀ {K} (ρ ρ' : W.Cusp K), HasMeromorphicFunctionalEq (tensorFamily₂ (W.par ρ) (W.par ρ')) ∧
    (W.rank ρ ≠ W.rank ρ' → Nice (tensorFamily₂ (W.par ρ) (W.par ρ')))
  gj : ∀ {K} (ρ : W.Cusp K), ∀ᶠ S : Finset (Pl K) in atTop, ∃ L : ℂ → ℂ,
    MeromorphicOn L Set.univ ∧ (∀ s : ℂ, 1 < s.re → HasPartialEulerProduct (tr (W.par ρ)) S s (L s)) ∧
    (∀ x : ℝ, meromorphicOrderAt L x < 0 → ρ = W.one K ∧ x = 1) ∧
    (ρ = W.one K → meromorphicOrderAt L 1 < 0)
  takeda_symmSq_holomorphic : ∀ {K} (ρ : W.Cusp K), ∀ᶠ S : Finset (Pl K) in atTop, ∃ (L : ℂ → ℂ) (x₀ : ℝ),
    DifferentiableOn ℂ L {s | 1 < s.re} ∧ ∀ s : ℂ, x₀ < s.re →
      HasPartialEulerProduct (fun v k => (tr (W.par ρ) v k ^ 2 + tr (W.par ρ) v (2 * k)) / 2) S s (L s)
  ber : ∀ {K} (S : W.IsobaricSumRealShifts K), Unitary S → ∀ v : TotallyRealFieldFinitePlace K, Unlinked (isobaricParameter S (.inl v))
  ac : ∀ {F F' : TotallyRealSubfield} (h : F ≤ F'), rk F F' = 2 → ∃ η : W.Cusp F, W.rank η = 1 ∧
    (∀ w, placeRamificationIdx h w = 2 → ¬ Unr (W.par η (.inl (finitePlaceBelow h w)))) ∧
    ∀ ρ : W.Cusp F, W.tw ρ η ≠ ρ → ∃ ρ' : W.Cusp F',
      (∀ᶠ w : TotallyRealFieldFinitePlace F' in cofinite, W.par ρ' (.inl w) = RestrictFamily h (W.par ρ) (.inl w)) ∧
      ∀ w, deg h w = 1 → W.par ρ' w = RestrictFamily h (W.par ρ) w
  norm : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) (μ : W.Cusp F), W.rank μ = 1 →
    ∃ μ' : W.Cusp K, W.par μ' = RestrictFamily h (W.par μ)
  hecke : ∀ K : TotallyRealSubfield, ∃ Λ : AddSubgroup (TotallyRealFieldInfinitePlace K → ℝ),
    (∀ t : TotallyRealFieldInfinitePlace K → ℝ, ∑ v, t v = 0 → t ∈ Submodule.span ℝ (Λ : Set (TotallyRealFieldInfinitePlace K → ℝ))) ∧
    ∀ t ∈ Λ, ∀ j : TotallyRealFieldInfinitePlace K → Bool, ∃ μ : W.Cusp K, W.rank μ = 1 ∧
      ∀ v, reP (W.par μ) v = {(.inl (j v, t v), 0)}
  chi1 : ∀ (K : TotallyRealSubfield) (j : TotallyRealFieldInfinitePlace K → Bool), ∃ χ : W.Cusp K, W.rank χ = 1 ∧
    (∀ v, reP (W.par χ) v = {(.inl (j v, 0), 0)}) ∧
    ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, tr (W.par χ) v 2 = 1
  chi2 : ∀ (K : TotallyRealSubfield) (l : ℕ), l.Prime → l ≠ 2 → ∃ χ : W.Cusp K, W.rank χ = 1 ∧
    (∀ v, reP (W.par χ) v = {(.inl (false, 0), 0)}) ∧
    (∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, tr (W.par χ) v l = 1) ∧
    ∃ᶠ v : TotallyRealFieldFinitePlace K in cofinite, tr (W.par χ) v 1 ≠ 1

end SymmetricPowerDeduction
