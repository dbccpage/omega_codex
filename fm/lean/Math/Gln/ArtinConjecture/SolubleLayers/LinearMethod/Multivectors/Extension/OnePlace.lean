import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.CriticalValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnePlace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.FarTwists
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Loc FarAux
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {W : Basic} {R G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R]
  {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {𝒱 : Weight W.N} {Fr : Blk.Frame K} {Λ : Line K W.N}
  {η : Fin W.N → Kˣ →* Rˣ} {ω : GL (Fin W.N) K → R} {ν ψ : Chars Kˣ ℂ_[p]}

theorem exists_site {E : Edge p G} {φ : Kˣ →ₜ* G} (h : Blk.IsLocal E φ) : ∃ (S : Vec.Site K E) (e : ℤ_[p]ˣ), S.π = φ ∧
    ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = ((e : ℤ_[p]) : ℚ_[p]) * Vec.logNorm (u : K) := by
  have := LocalCharacterWeights.ultra p K
  obtain ⟨e, h⟩ := h
  have key (u : Kˣ) (hu : ‖(u : K)‖ = 1) : φ u ∈ E.D ∧ (E.ℓ (φ u)).toAdd = e • Vec.logNorm (u : K) := by
    obtain ⟨m, hm, v, k⟩ := Vec.CoefficientExtension₂.teich p hu
    rw [show φ u = φ v from div_eq_one.1 (Vec.CoefficientExtension₂.eq_one p hm (by rw [← map_div, ← map_pow, k, map_one]))]
    refine (h v v.2).imp_right fun h => h.trans (congrArg _ ((algebraMap ℚ_[p] (PadicAlgCl p)).injective ?_))
    have hv : ‖(v.1 : K)‖ = 1 := Pow.norm_of_sub_one v.2
    rw [Vec.logNorm, LocalCharacterWeights.padicLog_algebraNorm_eq_sum hu, LocalCharacterWeights.padicLog_algebraNorm_eq_sum hv]
    refine Finset.sum_congr rfl fun σ _ => mul_left_cancel₀ (Nat.cast_ne_zero (n := m).2 (by rintro rfl; simp [(Fact.out : p.Prime).ne_one] at hm)) ?_
    rw [div_pow, div_eq_one] at k
    rw [(LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ hu).2, (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ hv).2, ← (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ hu).1.padicLog_pow, ← (LocalCharacterWeights.hasLog_emb_and_emb_padicLog σ hv).1.padicLog_pow]
    simp only [← map_pow, ← Units.val_pow_eq_pow_val, k]
  exact ⟨⟨φ, fun u h => (key u h).1, fun u h => by rw [← toAdd_eq_zero, (key u h).2, smul_eq_zero_iff_eq]⟩,
    e.map (Int.castRingHom ℤ_[p]).toMonoidHom, rfl, fun u h => (key u h).2.trans (by simp [Units.smul_def])⟩

theorem high_mul {k} (hν : IsOfFinOrder ν) (h : High k ψ) : High k (ν * ψ) := fun σ => by
  rw [wt_mul, wt_of_finOrder _ hν, zero_add]; exact h σ

variable (F) in
theorem posOn (h𝒱 : 𝒱.IsBasic W) (h : High W.top ψ) (t) : F.PosOn t 𝒱 ψ := by
  choose w lt e using h
  obtain ⟨a, b⟩ := isAlg_of_wt (χ := ψ) (k := fun σ => w σ) fun σ => by rw [e]; simp
  exact ⟨a, fun i => by have := lt (F.emb (t, i)); simp only [b, h𝒱.low]; omega⟩

theorem coe_norm_pow (A : Type) [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] (n : ℕ) (u : Kˣ) :
    (((∏ σ : Emb p K, Blk.emb A σ) ^ n) u : A) = algebraMap _ A ((∏ σ : Emb p K, σ u) ^ n) := by
  show MonoidHom.mk' (M := Kˣ →ₜ* Aˣ) (· u) (fun _ _ => rfl) _ = (_ : A)
  simp only [map_pow, map_prod, Units.val_pow_eq_pow_val, Units.coe_prod]; rfl

variable (Fr Λ η ω) in
structure IsSpot (P : Spot W.N R K (EndValuedBanachSpace F 𝒱)) (m : ℕ) (lam : Bool → Rˣ) : Prop where
  pos : 0 < m
  ok : P.Ok
  β : ∀ i u, (P.β i u : R) = η i u * algebraMap _ R ((∏ σ : Emb p K, σ u) ^ W.top)
  wt : ∀ ν, IsOfFinOrder ν → P.HasWt W.top ν
  T : ∀ {ψ α}, α ∈ P.T ψ ↔ Λ.Has ψ α
  forms : ∀ {ψ ℓ}, ℓ ∈ P.forms ψ ↔ Λ.IsForm ψ ω ℓ
  crit : ∀ t {ψ}, High W.top ψ → Wild m ψ → P.IsGood ψ → P.Crit Fr t ψ (lam t * weightFactorial₂ W t ψ) (Λ.t F 𝒱 t ψ)

theorem exists_spot (h𝒱 : 𝒱.IsBasic W) (hl : Lands F 𝒱 Fr) (sph : Λ.IsSph η ω) (gen : Generic η) :
    ∃ (P : Spot W.N R K (EndValuedBanachSpace F 𝒱)) (m : _) (lam : _), IsSpot Fr Λ η ω P m lam := by
  obtain ⟨η, rfl⟩ : ∃ η' : Fin W.N → Kˣ →ₜ* Rˣ, (fun i => (η' i).toMonoidHom) = η := ⟨fun i => ⟨η i, (sph.smooth i).continuous⟩, rfl⟩
  obtain ⟨m, m0, lam, z, h⟩ := hl R Λ η ω sph gen
  refine ⟨⟨fun i => η i * (∏ σ : Emb p K, Blk.emb R σ) ^ W.top, fun ψ => {α | Λ.Has ψ α}, fun ψ => {ℓ | Λ.IsForm ψ ω ℓ}, z⟩, m, lam, m0,
    ⟨fun ψ g ℓ m => ((h ψ g).1 ℓ m).1, fun ψ g U a m => ?_⟩, fun i u => congrArg ((η i u : R) * ·) (coe_norm_pow R _ u), fun ν hν i σ ψ => ?_, .rfl, .rfl,
    fun t ψ high wild g => ⟨has_t Λ (posOn F h𝒱 high t), fun ℓ m => ((h ψ g).1 ℓ m).2 t high wild⟩⟩
  · obtain ⟨g, hg, ne, k⟩ := (h ψ g).2 U a m
    refine ⟨g, ⟨hg, fun s hs => ?_⟩, ne⟩
    obtain ⟨n, r, t, ht, k⟩ := k s hs
    exact ⟨n, r, t, ht, fun ψ m => ⟨(k ψ m).1, fun ℓ l => (Algebra.smul_def _ _).symm.trans ((k ψ m).2 ℓ l)⟩⟩
  classical
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] R
  have e (τ : Emb p K) : wt (Blk.emb R τ) σ = _ := wt_char τ σ
  dsimp only
  rw [Blk.twist, wt_mul, wt_mul, wt_pow, wt_prod, wt_of_smooth (δ := η i) (((sph.smooth i).eventually_eq 1).mono fun _ h => h.trans (map_one _)),
    wt_map (ν * ψ) (algebraMap ℂ_[p] R) (continuous_algebraMap _ _) (fun _ => (IsScalarTower.algebraMap_apply ..).symm) (by exact fun _ => rfl),
    wt_mul, wt_of_finOrder _ hν]
  simp [e]

theorem IsSpot.hasVec {P : Spot W.N R K (EndValuedBanachSpace F 𝒱)} {m lam} (h : IsSpot Fr Λ η ω P m lam) (h𝒱 : 𝒱.IsBasic W) (vec : Vec.Vectors F 𝒱)
    (sph : Λ.IsSph η ω) (hν : IsOfFinOrder ν) (pro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(ν u : ℂ_[p]) - 1‖ < 1) (φ : Kˣ →ₜ* G) (t) :
    P.HasVec Fr t W.top ν φ := by
  obtain ⟨res, -⟩ := AnalyticCoordinates.exists_res ℂ_[p] R
  obtain ⟨ϰ, neb⟩ : ∃ ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ, ∀ z k, (ϰ z : ℂ_[p]) * nebentypusIndicator Λ.J Λ.ϰ (Vec.cen W.N F z * k) = nebentypusIndicator Λ.J Λ.ϰ k :=
    ⟨_, nebentypusIndicator_central_mul F sph ((Units.map (res : R →* ℂ_[p])).comp (∏ i, η i)) fun u hu => by
      rw [MonoidHom.comp_apply, Units.coe_map, MonoidHom.finsetProd_apply, Units.coe_prod, ← nebentypus_centre_eq_prod sph u hu]; simp⟩
  refine ⟨fun n ψ => algebraMap ℂ_[p] R (vec.u t ϰ n ψ)⁻¹ * ((∏ i, η i (primeUnit₅ K))⁻¹ ^ (n / 2) : Rˣ) * (lam t * weightFactorial₂ W t ψ),
    fun n => (primeUnit₅ K ^ W.N)⁻¹ ^ (n / 2), fun n ψ ψ' e => ?_, fun E hE => ?_⟩
  · simp only [vec.isScalars.congr t ϰ n ψ ψ' e, weightFactorial₂, integerWeights, wt_congr ((LocalCharacterWeights.eventually_norm p K).mono e)]
  obtain ⟨S, e, rfl, hS⟩ := exists_site hE
  obtain ⟨a, ha, far⟩ := exists_far vec S t (isCc_nebentypusIndicator Λ) (support_nebentypusIndicator_subset Λ) neb e hS pro fun z => by simpa [z] using nebentypusIndicator_of_mem Λ 1
  refine ⟨a, ha, (far.and (far_all (eventually_wild hE ν h.pos))).mono ?_⟩
  rintro n δ - ⟨far, wild⟩ ζ χ eχ high ψ eψ g
  replace high : High W.top ψ := eψ ▸ high_mul hν high
  obtain ⟨has, val⟩ := h.crit t high (by rw [eψ, eχ]; exact wild ζ) g
  obtain ⟨ne, d⟩ := far ζ χ eχ ψ eψ (posOn F h𝒱 high t)
  rw [h.T] at has
  rw [← (inv_smul_eq_iff₀ ne).2 d]
  refine ⟨((ne.isUnit.inv.map _).mul (Units.isUnit _)).mul ((lam t).isUnit.mul ?_), h.T.2 fun s k => ?_, fun ℓ l => ?_⟩
  · rw [← map_natCast (algebraMap ℂ_[p] R)]
    exact (Nat.cast_ne_zero.2 (by unfold weightFactorial₂ Basic.fac; positivity)).isUnit.map _
  · rw [smul_comm, ← has_dil has _ s k]
    cases s <;> funext u v <;> simp only [move, tr, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm (vec.u t ϰ n ψ)⁻¹]
  have one : (algebraMap ℂ_[p] R (ψ (primeUnit₅ K ^ W.N)⁻¹) * ((∏ i, η i (primeUnit₅ K))⁻¹ : Rˣ) * ((ψ (primeUnit₅ K) : ℂ_[p]) ^ W.N • ∏ i, (η i (primeUnit₅ K) : R))) ^ (n / 2) = 1 := by
    rw [Algebra.smul_def, mul_mul_mul_comm, ← map_mul, ← Units.coe_prod, Units.inv_mul]; simp
  rw [mul_assoc, mul_assoc, ← val ℓ l, form_dil h𝒱 sph (h.forms.1 l) ℓ.map_smul has (n / 2), ℓ.map_smul, Algebra.smul_def, smul_eq_mul,
    map_pow ψ, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]
  refine (one_mul _).symm.trans ?_
  rw [← one, mul_pow, mul_pow]; ring

end ArtinSoluble.L.Multivectors.MultivectorExtension
