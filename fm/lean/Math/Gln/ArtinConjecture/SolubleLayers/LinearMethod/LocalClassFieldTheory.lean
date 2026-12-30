import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {K M : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M]
  {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G]

variable (K) in
theorem isArtin : IsArtin K (artin K) := (ClassFieldTheory₃.model K).isArtin

variable (K) in
theorem denseRange_artin : DenseRange (artin K) := 
  (QuotientGroup.mk_surjective.denseRange.dense_image continuous_quot_mk (ClassFieldTheory₃.dense K)).mono (Set.image_subset_iff.2 fun _ h => h)

theorem onUnits_injective : Function.Injective (onUnits (K := K) (G := G)) := fun φ ψ h =>
  DFunLike.coe_injective ((map_continuous φ).ext_on (ClassFieldTheory₃.dense K) (map_continuous ψ) fun s ⟨u, e⟩ => by
    rw [← ClassFieldTheory₃.onUnits_eq φ e, ← ClassFieldTheory₃.onUnits_eq ψ e, h])

theorem hasDeg_artinMap {u : Kˣ} {n : ℕ} (h : ‖(u : K)‖ ^ Module.finrank ℚ_[p] K = ‖(p : ℚ_[p])‖ ^ n) : HasDeg (art K u).1 n := 
  (ClassFieldTheory₃.hasDeg_iff (mk_art_eq_artin K u).symm n).2 h

theorem exists_artin_eq {s : K.fixingSubgroup} {n : ℕ} (h : HasDeg s.1 n) :
    ∃ u : Kˣ, ‖(u : K)‖ ^ Module.finrank ℚ_[p] K = ‖(p : ℚ_[p])‖ ^ n ∧ artin K u = QuotientGroup.mk s := 
  (ClassFieldTheory₃.exists_artin_eq h).imp fun _ e => ⟨(ClassFieldTheory₃.hasDeg_iff e n).1 h, e⟩

theorem onUnits_eq (φ : K.fixingSubgroup →ₜ* G) {u : Kˣ} {s : K.fixingSubgroup} (h : artin K u = QuotientGroup.mk s) :
    onUnits φ u = φ s := ClassFieldTheory₃.onUnits_eq φ h

theorem onUnits_surjective [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    Function.Surjective (onUnits (K := K) (G := G)) := fun f =>
  (ClassFieldTheory₃.exists_hom f).imp fun _ h => DFunLike.ext _ _ fun u => h u _ (mk_art_eq_artin K u).symm

theorem onUnits_res (h : K ≤ M) (φ : K.fixingSubgroup →ₜ* G) (ψ : M.fixingSubgroup →ₜ* G)
    (e : ∀ s t, s.1 = t.1 → ψ t = φ s) (u : Mˣ) : onUnits ψ u = onUnits φ (normUnits h u) := 
  (e ⟨_, IntermediateField.fixingSubgroup_le h (art M u).2⟩ _ rfl).trans (onUnits_eq φ (ClassFieldTheory₃.artin_norm h (mk_art_eq_artin M u).symm rfl)).symm

theorem onUnits_conj (g : PadicAbsoluteGaloisGroup₂ p) (h : K.map g.toAlgHom = M) (φ : K.fixingSubgroup →ₜ* G) (ψ : M.fixingSubgroup →ₜ* G)
    (e : ∀ s t, t.1 = g * s.1 * g⁻¹ → ψ t = φ s) (u : Kˣ) (v : Mˣ) (huv : ((v : M) : PadicAlgCl p) = g (u : K)) :
    onUnits ψ v = onUnits φ u := 
  let ⟨t, h1, h2⟩ := ClassFieldTheory₃.artin_conj g h (mk_art_eq_artin K u).symm huv; (onUnits_eq ψ h2).trans (e _ t h1)

theorem cyclotomicCharacter_artinMap (u : Kˣ) : ((cyclotomicCharacter (PadicAlgCl p) p (art K u).1.toRingEquiv : ℤ_[p]) : ℚ_[p]) =
    Algebra.norm ℚ_[p] (u : K) * (p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (u : K)).valuation) := ClassFieldTheory₃.cyclotomic (mk_art_eq_artin K u).symm

end ArtinSoluble.L
