import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Stage
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.GaloisCriticalValue
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Filter Topology NumberField
namespace ArtinSoluble.L.Fam.Stage
open Op Loc
open ArtinGalois.Z (FiniteAdeles₈ Under auxiliaryObject₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Source B} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {ν : Ch L}
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] (st : Stage B ν S) {χ : Chars (Cl L.toSubgroup S) ℂ_[p]} {s : Bool}

section
variable (hχ : ∀ x ∈ st.N, χ x = 1)
include hχ

end

variable {st} {X : Frame 𝔰.Q st.K fun v : B.PrimesAboveP L => v.K} (hX : X.Along st.g)
include hX

theorem value_eq {A : Aux p st.K} (hA : above p A.S = st.T ∪ Z.primeOf st.G (st.q false)) (u : Under st.K (st.q true) A.q')
    {f : Z.Form} (hf : IsBasic B W f) (hG : f.G = st.G) (hq : f.Unr (st.q true)) {z : (FiniteAdeles₈ st.K)ˣ →ₜ* ℂ_[p]ˣ} (hz : IsCentral B.ι f z)
    {ϖ} (hϖ : RamanujanSelberg.Unif A.q' ϖ) {ψ k} (h : HasWt B st.G ψ k) (hk : Crit B W s k) (unr : Z.IsChar st.G st.T ψ) :
    𝔰.𝔭.value s A (twist B f ψ) =
      -((z * idelic st.K ψ ^ W.N) (up st.K (𝔰.𝔭.b s) / idele A.q' ϖ) : ℂ_[p]) / ((st.q true).char : ℂ_[p]) ^ (W.N + 1).choose 2 *
        ((∏ t, (f.H B.ι (st.q t)).eval (((st.q t).char : ℂ_[p]) ^ t.toNat * ψ (st.φ t))) * NormalizedLValue B (𝔰.per s) (twist B f ψ) st.T) := by
  have h' : HasWt B f.G ψ k := hG ▸ h
  have n : Ideal.absNorm A.q'.asIdeal = (st.q true).char := by
    rw [show A.q'.asIdeal = _ from u]
    exact (Main.LayerFamilies.absNorm_place (k := st.K)).trans (by rw [st.resDeg_q, pow_one])
  rw [Op.value_eq hX hf hG h' hk (by rw [hA, hG]; exact isChar_mono unr Set.subset_union_left) u hq hz hϖ, n,
    (idelic_spec h.isChar).1.frob _ _ u (unr.unr _ (st.q_notMem _)) _ _ (st.isFrob _) hϖ, hA, ← hG,
    normalizedLValue_insert hf h' hk (hG ▸ st.lev) (st.q_notMem _),
    twist_H hf.le_E h' (st.q_char _) (hG ▸ unr.unr _ (st.q_notMem _)) (hG ▸ st.isFrob false), Fintype.prod_bool]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero,
    mul_one, one_mul, mul_assoc]

end ArtinSoluble.L.Fam.Stage
