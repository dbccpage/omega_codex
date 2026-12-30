import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Global
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.Main
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdicGroups.Main
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
open Kron (IsTest IsDist Site kuhn)
variable (p : ℕ) [Fact p.Prime] {g : ℕ} {Q : Type} [AddCommGroup Q] [TopologicalSpace Q]

variable {p}

variable {H : Type} [Group H] [DistribMulAction H Q] [TopologicalSpace H]

variable {e : Q →+ Fin g → ℚ_[p]}

section
variable {R W Δ I Y Y₀ : Type} [CommRing R] [AddCommGroup W] [Module R W] [Group Δ] [IsMulCommutative Δ] [TopologicalSpace Y₀]

theorem IsAdic.exists_period (h : IsAdic p e) [Algebra ℤ_[p] R] (nil : IsNilpotent (p : R)) {τ : Δ → Q} (de : IsDense p τ) (act : Δ →* Equiv.Perm I)
    {c} (hc : (transSite R (act ·) τ).IsCocycle g c) (L₀ : AddSubgroup Q) (t₀ : IsTest .univ (L₀ : Set Q)) (std : e '' L₀ = {x | ‖x‖ ≤ 1}) :
    ∃ r : R, ∀ (L : AddSubgroup Q) (t : Fin g → Δ), IsTest .univ (L : Set Q) → (∀ j, τ (t j) ∈ L) → ∃ z : ℤ_[p],
      z * L.relIndex L₀ = (Matrix.of fun j => e (τ (t j))).det * L₀.relIndex L ∧ ∀ i x, torus (act ·) i t (c · ((x + ·) '' L)) = z • r := by
  have := h.group; have := h.t2
  let : CommGroup Δ := ⟨mul_comm'⟩
  let := MulAction.compHom I act
  exact Tori.exists_period h nil de hc t₀ std

variable {Φ : Sys R Δ I (Y × Q → W)} {𝒮 : Submodule R (Y → W)} {Z : Set Y} {b : Y → Y₀} {τ : Δ → Y₀ → Q}

theorem IsAffSys.exactAt (k : IsAffSys p Φ 𝒮 Z b τ) (h : IsAdic p e) {n : ℤ} (ne : n ≠ g) : ExactAt Φ.Ch n := by
  have := h.group; have := h.t2
  let : CommGroup Δ := ⟨mul_comm'⟩
  let : MulAction Δ I := { smul := Φ.act, one_smul := k.valid.act_one, mul_smul := k.valid.act_mul }
  exact Tori.exactAt k rfl h ne

theorem IsAffSys.isTrace (k : IsAffSys p Φ 𝒮 Z b τ) (h : IsAdic p e) (c : Y₀ → List I → Set Q → R)
    (co : ∀ y, (transSite R Φ.act (τ · y)).IsCocycle g (c y)) (sm : ∀ s U, IsTest .univ U → IsLocallyConstant (c · s U))
    (unit : ∀ y, ∃ (i : I) (t : Fin g → Δ) (U : _), IsTest .univ U ∧ (∀ j, (τ (t j) y + ·) '' U = U) ∧ IsUnit (torus Φ.act i t (c y · U))) :
    Φ.IsTrace g (fun s f => (vanish R W Z).mkQ fun y => integ (c (b y) s) fun x => f (y, x)) (𝒮.map (vanish R W Z).mkQ) := by
  have := h.group; have := h.t2
  let : CommGroup Δ := ⟨mul_comm'⟩
  let : MulAction Δ I := { smul := Φ.act, one_smul := k.valid.act_one, mul_smul := k.valid.act_mul }
  exact Tori.isTrace k rfl h c co sm unit

end

theorem IsAdic.exists_trace (h : IsAdic p e) [IsTopologicalGroup H] [ContinuousSMul H Q] (χ : H →* ℤ_[p])
    (ori : ∀ γ : H, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom Q γ) (χ γ)) :
    ∃ tr, IsAffTrace g χ tr ∧ ∀ s U (x : Q), IsTest .univ U → e x = 0 → tr s ((x + ·) '' U) = tr s U := by
  have := h.group; have := h.t2; have := h.compact
  obtain ⟨C⟩ := AffTr.nonempty_chart h.quot h.tame
  obtain ⟨tr, co, ct, un, inv⟩ := AffTr.main C χ ori fun m c hc => by
    let _ := (PadicInt.toZModPow (p := p) m).toAlgebra
    obtain ⟨r, P⟩ := h.exists_period (R := ZMod (p ^ m)) (Δ := Multiplicative Q) (τ := Multiplicative.toAdd) ⟨m, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
      ⟨h.homeo.bijective, fun _ _ => rfl, Multiplicative.toAdd.surjective.denseRange⟩ (MulAction.toPermHom _ Q) (c := c) hc C.L C.test C.std
    refine ⟨r, fun L t a b => (P L (fun j => .ofAdd (t j)) a b).imp fun z k => ⟨k.1, fun x => .trans ?_ (k.2 0 x)⟩⟩
    exact congrArg (kuhn _) (funext fun T => by rw [Finset.prod_map_toList]; exact (add_zero _).symm)
  exact ⟨tr, ⟨co, fun U _ => ct U, C.t, C.L, C.test, fun _ => vadd_coe_set (C.mem _), un⟩, inv⟩

variable {K J : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq J]

theorem exists_adic (T : J → Set (Pl K)) (Q : Submodule (Af K) (J → Af K)) (hQ : ∀ x, x ∈ Q ↔ ∀ j, idem (T j) * x j = x j)
    (hg : g = ∑ j, ∑ᶠ v ∈ T j, locDeg p v) (tc : IsTotallyComplex K := by totally_complex) :
    ∃ e : Q →+ Fin g → ℚ_[p], IsAdic p e ∧ (∀ x, e x = 0 ↔ idem (wild p K) • x = 0) ∧
      ∀ (A : GL J (Af K)) (h : Q →+ Q), (∀ x, A.val *ᵥ x - x ∈ Q) → (∀ x, (h x).1 = A.val *ᵥ x.1) → ActsOnOrientationBy e h (eps p .univ ℤ_[p] A.det⁻¹) :=
  Adic.main T Q hQ hg

end ArtinAllFields.Cx
