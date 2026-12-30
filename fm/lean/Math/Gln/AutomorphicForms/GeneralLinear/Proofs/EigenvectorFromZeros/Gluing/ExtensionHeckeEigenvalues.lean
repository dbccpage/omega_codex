import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.ExtensionGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem map_up {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {m n : ℕ} (h : m ≤ n) (g : GL (Fin m) R) :
    GeneralLinearGroup.map f (up h g) = up h (GeneralLinearGroup.map f g) := by
  apply Units.ext
  show ((1 + inc R n m * (g.val - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R)).map f =
    1 + inc R' n m * (g.val.map f - 1) * (inc R' n m)ᵀ
  have e : (inc R n m).map f = inc R' n m := by
    ext a b; simp only [inc, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
  rw [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, e,
    Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_one _ (map_zero f) (map_one f)]

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem localComponent_blockEmbed₃ (u : Pl k) (h : G k m) : gv u (uh h) = up m.le_succ (gv u h) := map_up _ _ _

theorem orbit_fin (hcos : St_cos) (w : Pl k) (i : ℕ) (ϖ : (w.adicCompletion k)ˣ) (hϖ : Unif w ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO w n) ((blockScalarDiagonal i ϖ : GL (Fin n) (w.adicCompletion k)) : _ ⧸ KO w n)).Finite := by
  obtain ⟨U, -, hbij⟩ := hcos k w n i ϖ hϖ hi
  rw [← hbij.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I : Finset (Fin n) =>
    (Set.finite_singleton I).prod (U I).finite_toSet) fun p hp => Set.mem_iUnion.2 ⟨p.1, ⟨rfl, hp.2⟩⟩)

theorem cm (A : AdelicGLComponentProperties k n) {u : Pl k} (y : GL (Fin n) (u.adicCompletion k)) {z : G k n} (hz : gv u z = 1) :
    finitePlaceEmbedding u y * z = z * finitePlaceEmbedding u y := by
  apply A.ext
  · simp only [map_mul, (A.jF u y).1, one_mul, mul_one]
  · intro w
    by_cases hw : w = u
    · subst hw; simp only [map_mul, hz, one_mul, mul_one]
    · simp only [map_mul, (A.jF u y).2.2 w hw, one_mul, mul_one]

theorem localComponent_uh_jFin_eq_one_of_ne (Am : AdelicGLComponentProperties k m) {u v : Pl k} (h : u ≠ v) (x : GL (Fin m) (v.adicCompletion k)) :
    gv u (uh (finitePlaceEmbedding v x)) = 1 := by
  rw [localComponent_blockEmbed₃, (Am.jF v x).2.2 u h, map_one]

section
variable (A : AdelicGLComponentProperties k (m + 1)) (Am : AdelicGLComponentProperties k m) (X : Dat k m) {u : Pl k} (hu : u ≠ X.v) {ι : Type} (s : Finset ι)
  (f : ι → GL (Fin (m + 1)) (u.adicCompletion k)) (c : ℂ) (hs : ∀ g, ∑ h ∈ s, X.Φ (g * finitePlaceEmbedding u (f h)) = c * X.Φ g)
include A Am hu hs

theorem hpj {F : G k (m + 1) → ℂ} (hR : ∃ μ : GL (Fin m) (X.v.adicCompletion k) →₀ ℂ, ∀ g, F g = μ.sum fun x c => c * X.Φ (g * uh (finitePlaceEmbedding X.v x)))
    (o t : G k (m + 1)) (ht : gv u t = 1) : ∑ h ∈ s, F (o * finitePlaceEmbedding u (f h) * t) = c * F (o * t) := by
  obtain ⟨μ, hμ⟩ := hR
  simp only [hμ, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hz : gv u (t * uh (finitePlaceEmbedding X.v x)) = 1 := by rw [map_mul, ht, localComponent_uh_jFin_eq_one_of_ne Am hu, mul_one]
  have : ∀ h, o * finitePlaceEmbedding u (f h) * t * uh (finitePlaceEmbedding X.v x) = o * t * uh (finitePlaceEmbedding X.v x) * finitePlaceEmbedding u (f h) := fun h => by
    rw [mul_assoc, mul_assoc, cm A _ hz, ← mul_assoc, ← mul_assoc]
  simp only [this]
  rw [← Finset.mul_sum, hs]; ring

theorem hk (hsm : ∀ g ∈ SmallerGroupLocus X.S, Summable fun j : ℕ => X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (g * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ))))
    (hR : ∀ j, ∃ μ : GL (Fin m) (X.v.adicCompletion k) →₀ ℂ, ∀ g, hp (ep' X.v X.ϖ) m j X.Φ g = μ.sum fun x c => c * X.Φ (g * uh (finitePlaceEmbedding X.v x)))
    (o : G k (m + 1)) (ho : ∀ h ∈ s, o * finitePlaceEmbedding u (f h) ∈ SmallerGroupLocus X.S) : ∑ h ∈ s, X.B (o * finitePlaceEmbedding u (f h)) = c * X.B o := by
  simp only [Dat.B]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun h hh => hsm _ (ho h hh)]
  have : ∀ j : ℕ, ∑ h ∈ s, X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (o * finitePlaceEmbedding u (f h) * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ))) =
      c * (X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (o * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)))) := fun j => by
    rw [← Finset.mul_sum, hpj A Am X hu s f c hs (hR j) o _ (localComponent_uh_jFin_eq_one_of_ne Am hu _)]; ring
  simp only [this]
  rw [tsum_mul_left]; ring
end

end GeneralLinearForms.Proofs₂.GluingExtension
