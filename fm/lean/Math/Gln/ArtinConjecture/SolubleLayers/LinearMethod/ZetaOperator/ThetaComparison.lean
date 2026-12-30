import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Global
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Centre
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X)

def Frame.repTw (X : Frame Q K 𝒦) (𝒱 : Weight N) (w : AllEmbeddings 𝒦 → ℤ) (a : FiniteAdelicGeneralLinear₂ K N) : Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p] :=
  (∏ σ : AllEmbeddings 𝒦, embIn ℂ_[p] σ.2 (X.π σ.1 a.val.det) ^ w σ) • X.rep 𝒱 a

variable (𝒦) in
def type (s : Bool) : Finset (AllEmbeddings 𝒦) := {σ | side σ.2 = s}

theorem Zeta.ker_eq_theta (s : Bool) : ∃ ε : ℤˣ, ∀ (𝒱 : Weight N) (w : AllEmbeddings 𝒦 → ℤ), (∀ σ i, 1 ≤ 𝒱.wt i + w σ ↔ side σ.2 = s) →
    ∀ χ : ∀ v, (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ, (∀ v x, (χ v x : ℂ_[p]) = ∏ σ, embIn ℂ_[p] σ x.val ^ w ⟨v, σ⟩) →
    ∀ Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ, (∀ v, IsCc (Φ v)) → ∀ (𝔠 : Cut p) S (φ : AdelicMatrix K N → ℂ), IsReg 𝔠 S φ →
    let Ψ (x : AdelicMatrix K N) := φ x * ∏ v, ext0 (Φ v) (x.map (X.π v))
    let per := Q.per (𝔭.Ω s) (low K N + ∑ σ ∈ type 𝒦 s, ∑ i, (𝒱.wt i + w σ)).toNat (-(low K N + ∑ σ ∈ type 𝒦 (!s), ∑ i, (𝒱.wt i + w σ))).toNat
    ∀ U : Subgroup (FiniteAdelicGeneralLinear₂ K N), (∀ u ∈ U, ∀ x, Ψ (x * u.val) = Ψ x ∧ Ψ (u.val * x) = Ψ x) →
    ∀ ℓ : ℂ_[p] →+ ℂ, (∀ c x, ℓ (Q.ι c * x) = c * ℓ x) →
    ∃ β, IsAbsoluteCochain (complexTwistedRep X.emb 𝒱 w) U (top K N - 1) β ∧ β [] = 0 ∧ ∀ τ, τ.length = top K N → ∀ a a',
      (X.repTw 𝒱 w a' * Z.ker 𝔠 S 1 (Q.ι ∘ φ) (Op.tprod fun v => (F v).t s 𝒱 (χ v) (Q.ι ∘ Φ v)) τ a
          (a' * GeneralLinearGroup.scalar _ (up K (𝔭.b s))) * X.repTw 𝒱 w a⁻¹).map ℓ =
        ((ε : ℤ) * ℓ per) • theta X.emb (type 𝒦 s) 𝒱 w Ψ τ a a' + cob β τ a a' := by
  have ne := ThetaComparison.nonempty Z
  have : Nonempty (ThetaComparison.tp 𝒦 s) := ⟨(ThetaComparison.oo F N s ne.some).1⟩
  refine ⟨ThetaComparison.sgn (ThetaComparison.oo F N s), fun 𝒱 w hw χ hχ Φ hΦ 𝔠 S φ h => ?_⟩
  obtain rfl : χ = fun v => algHom (w ⟨v, ·⟩) := funext fun v => DFunLike.ext _ _ fun x => Units.ext ((hχ v x).trans (algHom_apply _ x).symm)
  intro Ψ per U hU ℓ hℓ
  obtain ⟨d, d', hd, hd', ex⟩ := ThetaComparison.exists_degrees Z hw
  obtain ⟨β, hβ, H⟩ := ThetaComparison.exists_abs ((Z.isKernel 𝔠).dil s) Z.ρ (v := Z.vx) (fun _ _ => by simp only [Zeta.vx, smul_eq_mul, map_mul, mul_smul])
    d d' (𝔭.isEis s) (ThetaComparison.oo F N s) (ThetaComparison.isUnit_Em Z s).unit (ThetaComparison.isMetric X.emb _) (ThetaComparison.Em_rho Z s)
  refine ⟨_, ThetaComparison.isKx_symbol (fun σ m i => (hw σ i).2 ((ThetaComparison.mem_embeddingsOfSide s).1 m)) hβ hU hℓ _,
    funext₂ fun _ _ => ite_eq_right_iff.2 fun _ => Matrix.ext fun _ _ => by simp [hβ.nil], fun τ l a a' => ?_⟩
  have h' := h.translate a⁻¹ a'
  obtain ⟨n, ψ, c, g, e⟩ := (h'.good Z).exists_sum (by
    simp only [nsmul_eq_mul]
    exact mulLeft_bijective₀ _ (Nat.cast_ne_zero.2 fun e => 𝔠.coprime ((dvd_zero p).trans (e ▸ 𝔠.dvd))))
  rw [Frame.repTw, Frame.repTw, ThetaComparison.tw_eq, ThetaComparison.tw_eq, ThetaComparison.ker_move Z h hw hΦ, ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]
  ext x y
  obtain ⟨D, hD⟩ := ex _ (fun v => LocalModelProperties.isCc_translate (hΦ v) (a⁻¹.map (X.π v)) (a'.map (X.π v))) x y
  obtain ⟨W, h1, h2⟩ := hD.vec
  have k (g : FiniteAdelicGeneralLinear₂ K N) : φ (a⁻¹.val * g.val * a'.val) * ∏ v, Φ v (a⁻¹.map (X.π v) * g.map (X.π v) * a'.map (X.π v)) = Ψ (a⁻¹ * g * a').val :=
    congrArg _ (Fintype.prod_congr _ _ fun v => by rw [← map_mul, ← map_mul]; exact (LocalModelProperties.extendByZeroFromUnits_val _ _).symm)
  have sy := hD.symbol_eq (fun x => φ (a⁻¹.val * x * a'.val)) e
  simp only [k] at sy
  rw [Matrix.map_apply, ThetaComparison.ker_centre Z s h' g e (null_tprod fun _ => Model.null_t) h2, h1, H τ (l.trans X.card_idx.symm) g c D _ sy,
    map_add, mul_comm, hℓ, mul_right_comm, ArtinSoluble.Z.K.map_cob, ← hd, ← hd']
  refine congrArg₂ (· + ·) rfl ((ArtinSoluble.Z.K.cob_congr fun t _ m => ?_).trans (ArtinSoluble.Z.K.map_cob (entryAddMonoidHom ℂ x y) _ τ).symm)
  rw [if_pos (by omega)]
  rfl

end ArtinSoluble.L.Op
