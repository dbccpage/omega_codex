import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.AutomorphismRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.InertiaVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

variable {p : ℕ} [Fact p.Prime]
  {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC]
  {CC' : Type} [NontriviallyNormedField CC'] [IsUltrametricDist CC'] [CompleteSpace CC']
  [CharZero CC'] [IsAlgClosed CC']

theorem et_eps_map (φ : CC →+* CC') {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) :
    isCompatibleRootsOfUnity p (fun n => φ (ε n)) :=
  ⟨show φ (ε 0) = 1 by rw [hε.1, map_one],
    fun h => hε.2.1 (φ.injective (by rw [show φ (ε 1) = 1 from h, map_one])),
    fun n => show φ (ε (n + 1)) ^ p = φ (ε n) by rw [← map_pow, hε.2.2 n]⟩

theorem et_approx_pi (S : gaussFieldSetting p CC) (S' : gaussFieldSetting p CC') (φ : CC →+* CC')
    (hF : ∀ a ∈ S.FF, φ a ∈ S'.FF) (π : isometricAutFixing S'.FF → isometricAutFixing S.FF)
    (hπ : ∀ σ a, φ ((π σ).1 a) = σ.1 (φ a)) {ε : ℕ → CC} {P : isometricAutFixing S.FF → ℤ_[p]}
    {f : ℕ → CC} (hA : Approx S ε P f) :
    Approx S' (fun n => φ (ε n)) (fun σ => P (π σ)) (fun k => φ (f k)) := by
  obtain ⟨rf, κf, hf⟩ := hA
  refine ⟨fun k n => φ (rf k n), fun k σ => κf k (π σ), fun k => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf k
  refine ⟨hF _ h1, (map_ne_zero φ).2 h2,
    ⟨show φ (rf k 0) = φ (f k) by rw [h3.1],
      fun n => show φ (rf k (n + 1)) ^ p = φ (rf k n) by rw [← map_pow, h3.2 n]⟩,
    fun σ n => ?_, fun σ => h5 (π σ)⟩
  show σ.1 (φ (rf k n)) = φ (ε n) ^ (PadicInt.toZModPow n (κf k (π σ))).val * φ (rf k n)
  rw [← hπ, h4 (π σ) n, map_mul, map_pow]

theorem et_nat (hE : ExtensionStatement) (hK : KummerStatement) (hEta : EtaFormProperties) : NaturalityStatement := by
  intro p _ CC _ _ _ _ _ CC' _ _ _ _ _ S S' φ hφn hC hF
  refine ⟨et_pi_ex S S' φ hφn hF, fun π hπ ε D D' P hε hD hD' hP =>
    ⟨et_hom_pi S S' φ hF π hπ hP, fun l => ?_⟩⟩
  obtain ⟨r, κ, hKd⟩ := exists_isKummerData S hε
  obtain ⟨r', κ', hKd'⟩ := exists_isKummerData S' (et_eps_map φ hε)
  obtain ⟨f, hf⟩ := hK p CC S ε P hε hP
  have ht' := ((hEta p CC' S' _ r' κ' D' hKd' hD').1 _ (et_hom_pi S S' φ hF π hπ hP)).2.1 _
    (et_approx_pi S S' φ hF π hπ hf) l
  have ht := fun j => ((hEta p CC S ε r κ D hKd hD).1 P hP).2.1 f hf j
  refine tendsto_nhds_unique ht' ?_
  have hcont : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφn).continuous
  have heq : ∀ k, D' l (φ (f k)) / φ (f k) =
      ∑ j, φ (D j (f k) / f k) * (D' l (φ (S.y j)) / φ (S.y j)) := by
    intro k
    obtain ⟨rf, κf, hf'⟩ := hf
    rw [et_chain S S' φ hφn hC hF hD hD' l _ (hf' k).1, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_div₀, div_mul_eq_mul_div]
  simp only [heq]
  exact tendsto_finset_sum _ fun j _ => ((hcont.tendsto _).comp (ht j)).mul_const _

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
