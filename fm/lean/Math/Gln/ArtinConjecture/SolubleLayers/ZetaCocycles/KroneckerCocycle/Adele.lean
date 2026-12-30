import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PartialFourierTransform
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.Lattice
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]

theorem denseRange_algebraMap : DenseRange (algebraMap k (Af k)) := Ad.denseRange_algebraMap

theorem psi_const : IsLocallyConstant (psi k) := Ad.psi_spec.1

theorem psi_algebraMap (x : k) :
    psi k (algebraMap k _ x) = Complex.exp (-(2 * π * Complex.I * (Algebra.trace ℚ k x : ℚ))) := Ad.psi_spec.2 x

theorem perp (S : AddSubgroup (n → Af k)) (hc : IsCompact (S : Set (n → Af k))) (ho : IsOpen (S : Set (n → Af k))) :
    IsCompact {u | ∀ t ∈ S, psi k (u ⬝ᵥ t) = 1} ∧ IsOpen {u | ∀ t ∈ S, psi k (u ⬝ᵥ t) = 1} ∧
      ∀ x, (∀ u, (∀ t ∈ S, psi k (u ⬝ᵥ t) = 1) → psi k (u ⬝ᵥ x) = 1) → x ∈ S := Ad.perp S hc ho

theorem existsUnique_induces (ι : ℂ →+* ℂ_[p]) (σ : k →+* ℂ) : ∃! w, Induces ι σ w := Ad.existsUnique_induces ι σ

theorem exists_induces (ι : ℂ →+* ℂ_[p]) (w : Pl k) : (∃ σ, Induces ι σ w) ↔ (p : 𝓞 k) ∈ w.asIdeal := Ad.exists_induces ι w

theorem padicEmb_spec {ι : ℂ →+* ℂ_[p]} {σ : k →+* ℂ} {w : Pl k} (h : Induces ι σ w) :
    ∃ e : w.adicCompletion k →+* ℂ_[p], Continuous e ∧ (∀ x : k, e (algebraMap k _ x) = ι (σ x)) ∧
      (∀ x y, ‖e x‖ ≤ ‖e y‖ ↔ Valued.v x ≤ Valued.v y) ∧ ∀ x : Af k, padicEmb ι σ x = e (x w) := Ad.padicEmb_spec h

theorem isCompact_box (x : n → Af k) (m : k) : IsCompact (box univ x m) := Ad.isCompact_box x m

theorem isClopen_box (S : Set (Pl k)) (x : n → Af k) {m : k} (hm : m ≠ 0) : IsClopen (box S x m) := Ad.isClopen_box S x hm

theorem hasBasis_box (x : n → Af k) : (𝓝 x).HasBasis (fun m : ℕ => m ≠ 0) fun m => box univ x (m : k) := Ad.hasBasis_box x

theorem exists_subset_box {S : Set (n → Af k)} (h : IsCompact S) : ∃ m : ℕ, m ≠ 0 ∧ S ⊆ box univ 0 (m : k)⁻¹ := Ad.exists_subset_box h

theorem isSchwartz_schwartz (P : Set (Pl k)) (x : n → Af k) {m : ℕ} (hm : m ≠ 0) :
    IsCompact (coset P x m) ∧ IsOpen (coset P x m) ∧ IsSchwartz (coset P x m) (schwartz P x m) := Ad.isSchwartz_schwartz P x hm

theorem fourierSupp_schwartz {P : Set (Pl k)} {w : Pl k} (hw : w ∈ P) {x : n → Af k} {m : ℕ} (hm : m ≠ 0)
    {Y : Set (n → w.adicCompletion k)} (h : ∀ y ∈ box univ x (m : k), (fun i => y i w) ∈ Y) :
    FourierSupp w Y (schwartz P x m) := Ad.fourierSupp_schwartz hw hm h

theorem exists_fourier (P : Set (Pl k)) : ∃ T : ((n → Af k) → ℂ) →ₗ[ℂ] (n → Af k) → ℂ,
    ∀ x (m : ℕ), m ≠ 0 → T ((box univ x (m : k)).indicator 1) = schwartz P x m := Ad.exists_fourier P

namespace CMTypeData

theorem emb_injective : Function.Injective (emb X.Φ (n := n)) := Ad.emb_injective X

theorem isLevel_std : X.IsLevel (stdLat X.Φ n) := Ad.isLevel_std X

theorem exists_pol {L : Submodule ℤ (n × X.Φ → ℂ)} (hl : IsLat L) (hL : tors L = X.M n) : ∃ H, IsPol L H := Ad.exists_pol X hl hL

theorem exists_level (S : Submodule (𝓞 k) (n → Af k)) (hc : IsCompact (S : Set (n → Af k)))
    (ho : IsOpen (S : Set (n → Af k))) : ∃ L, X.IsLevel L ∧ (∀ x, emb X.Φ x ∈ L ↔ X.co x ∈ S) ∧
      ∀ x, X.IsConn L x ↔ ∃ z ∈ S, X.co x - z ∈ zeroAt X.connᶜ := Ad.exists_level X S hc ho

theorem lat_mem_nhds {L : Submodule ℤ (n × X.Φ → ℂ)} (hL : tors L = X.M n) :
    {x | emb X.Φ x ∈ L} ∈ (𝓝 0).comap (X.co (n := n)) := Ad.lat_mem_nhds X hL

theorem continuous_test (x : n → Af k) {m : ℕ} (hm : m ≠ 0) (e : n → (k →+* ℂ) → ℕ) :
    Continuous (X.test x m e) ∧ HasCompactSupport (X.test x m e) := Ad.continuous_test X x hm e

end CMTypeData
end ArtinSoluble.Z.K
