import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PeriodMatrixCoefficient
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.RightTranslates
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.LocalComponentVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitCentralCharacter
theorem finiteUnitIdele_val {k : DworkFamily.St.Fld} [NumberField k] (w : RamanujanSelberg.Pl k) (x : (w.adicCompletion k)ˣ) :
    @HAdd.hAdd (RamanujanSelberg.Ad k) (RamanujanSelberg.Ad k) (RamanujanSelberg.Ad k) _ 1 ((0 : InfiniteAdeleRing k),
      (RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w ((x : w.adicCompletion k) - 1) :
        FiniteAdeleRing (𝓞 k) k)) =
    (((1 : InfiniteAdeleRing k), (RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w
      (x : w.adicCompletion k) : FiniteAdeleRing (𝓞 k) k)) : RamanujanSelberg.Ad k) := by
  refine Prod.ext ?_ ?_
  · show (1 : InfiniteAdeleRing k) + 0 = 1
    exact add_zero _
  · apply RestrictedProduct.ext
    intro v
    show (1 : v.adicCompletion k) + RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w
      ((x : w.adicCompletion k) - 1) v = RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w
      (x : w.adicCompletion k) v
    by_cases hv : v = w
    · subst hv
      simp
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hv, RestrictedProduct.single_eq_of_ne _ _ hv]

theorem jFin_scalar₂ {k : DworkFamily.St.Fld} [NumberField k] (w : RamanujanSelberg.Pl k) (n : ℕ) (x : (w.adicCompletion k)ˣ) :
    RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal n x : GL (Fin n) (w.adicCompletion k)) = (RamanujanSelberg.blockScalarDiagonal n (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele w x) : RamanujanSelberg.G k n) := by
  apply Units.ext
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq]
    simp only [i.2, if_true]
    exact finiteUnitIdele_val w x
  · simp [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem scalarGL_mul_inv {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) : (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A) * RamanujanSelberg.blockScalarDiagonal n z⁻¹ = 1 := by
  apply Units.ext
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.one_apply, Matrix.diagonal_apply]

theorem scalarGL_comm₂ {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) (g : GL (Fin n) A) :
    (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A) * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  have hd : (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A).val = Matrix.diagonal fun _ => (z : A) := by
    show Matrix.diagonal _ = _
    congr 1
    funext a
    rw [if_pos a.2]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hd]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

section rep
variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem irr_sub {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) (S : Submodule ℂ V)
    (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  have := hρ
  rcases eq_bot_or_eq_top (⟨S, fun g v hv => hS g v hv⟩ : Subrepresentation ρ) with h | h
  · left; exact congrArg Subrepresentation.toSubmodule h
  · right; exact congrArg Subrepresentation.toSubmodule h

theorem eigen_all {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) {d : G} (hd : ∀ g, d * g = g * d)
    {c : ℂ} {a : V} (ha0 : a ≠ 0) (ha : ρ d a = c • a) : ∀ b, ρ d b = c • b := by
  let S : Submodule ℂ V := LinearMap.ker (ρ d - c • LinearMap.id)
  have hmem : ∀ b, b ∈ S ↔ ρ d b = c • b := by
    intro b
    simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S := by
    intro g v hv
    rw [hmem] at hv ⊢
    rw [← Module.End.mul_apply, ← map_mul, hd, map_mul, Module.End.mul_apply, hv, map_smul]
  rcases irr_sub hρ S hS with h | h
  · exfalso
    apply ha0
    have : a ∈ S := (hmem a).2 ha
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this
  · intro b
    have : b ∈ S := h ▸ Submodule.mem_top
    exact (hmem b).1 this

theorem dual_cen {ρ : Representation ℂ G V} {τ : Representation ℂ G W} (hτ : τ.IsIrreducible)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB0 : B ≠ 0) (hB : ∀ g a b, B (ρ g a) (τ g b) = B a b)
    {d : G} {c : ℂ} (hc : c ≠ 0) (hρd : ∀ a, ρ d a = c • a) : ∀ b, τ d b = c⁻¹ • b := by
  let S : Submodule ℂ W := ⨅ a : V, LinearMap.ker (B a)
  have hmem : ∀ b, b ∈ S ↔ ∀ a, B a b = 0 := by
    intro b
    simp [S, Submodule.mem_iInf]
  have hS : ∀ g, ∀ v ∈ S, τ g v ∈ S := by
    intro g v hv
    rw [hmem] at hv ⊢
    intro a
    have := hB g (ρ g⁻¹ a) v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
    rw [this, hv]
  rcases irr_sub hτ S hS with h | h
  · intro b
    have : τ d b - c⁻¹ • b ∈ S := by
      rw [hmem]
      intro a
      have e := hB d a b
      rw [hρd, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
      rw [map_sub, map_smul, smul_eq_mul, ← e, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_self]
    rw [h, Submodule.mem_bot, sub_eq_zero] at this
    exact this
  · exfalso
    apply hB0
    ext a b
    have : b ∈ S := h ▸ Submodule.mem_top
    exact (hmem b).1 this a
end rep

section phi
open ArtinGaloisProofs.SupercuspidalFixedPlace SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem phi_cc {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    {Q : QS G} {m : ℕ} {σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {W₁ W₂ : Q.x.G (m + 1) → ℂ} (z : Q.x.Kˣ) (c : ℂ)
    (hz : ∀ a, σ₂.π (RamanujanSelberg.blockScalarDiagonal (m + 1) z) a = c • a) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
    (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) :
    Q.SplitTestFunctionOfWhittaker W₁ W₂ ((z : Q.x.K) • s) = c * Q.SplitTestFunctionOfWhittaker W₁ W₂ s := by
  obtain ⟨κ, -, hκ⟩ := per_eq Q m
  by_cases h : IsUnit s.det
  · obtain ⟨g, rfl⟩ := exists_unit h
    have e : (z : Q.x.K) • g.val = (g * RamanujanSelberg.blockScalarDiagonal (m + 1) z).val := by
      ext i j
      simp [RamanujanSelberg.blockScalarDiagonal, mul_comm, Fin.is_le]
    obtain ⟨Λ, a, -, rfl⟩ := h2
    rw [e, phi_val, phi_val, hκ, hκ]
    simp only [← mul_assoc, map_mul σ₂.π _ (RamanujanSelberg.blockScalarDiagonal (m + 1) z), Module.End.mul_apply, hz a, map_smul, smul_eq_mul]
    rw [mul_comm c κ, mul_assoc κ, ← intN_mul c]
    refine congrArg (κ * ·) (congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_))
    ring
  · rw [phi_zero _ _ h, phi_zero, mul_zero]
    rw [det_smul, IsUnit.mul_iff]
    exact fun e => h e.2
end phi

end ArtinGaloisProofs.SplitCentralCharacter
