import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LegSpace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Interpolation.HolomorphicSections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} (Λ : Legs F) {N a : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

structure IsRadial (ε : Fin N → Chars Kˣ ℂ_[p]) (m : ℤ) (rels : Set (Kˣ →₀ V →L[ℂ_[p]] V)) (T : (Fin N × Fin a → Kˣ) → Kˣ →₀ V →L[ℂ_[p]] V)
    (v : Chars Kˣ ℂ_[p] → (Fin N × Fin a → Emb p K) → (Fin N × Fin a → Kˣ) → V) : Prop where
  smooth : ∀ k, IsLocallyConstant (ε k)
  bounded : IsBounded Λ (fun j => ε j.1) v
  rel : ∀ χ, IsAlg χ → (∀ τ, 1 ≤ m + integerWeights χ τ) → ∀ σ u, ∀ P ∈ rels, Chars.poly P χ (v (χ * algHom fun _ => m) σ u) = 0
  hecke : ∀ χ, IsAlg χ → (∀ τ, 1 ≤ m + integerWeights χ τ) → ∀ σ u u',
    v (χ * algHom fun _ => m) σ (u * u') = Chars.poly (T u) χ (v (χ * algHom fun _ => m) σ u')
  swap : ∀ χ, IsAlg χ → ∀ σ u k i i', i ≠ i' → v χ (σ ∘ Equiv.swap (k, i) (k, i')) (u ∘ Equiv.swap (k, i) (k, i')) = -v χ σ u

set_option maxHeartbeats 400000 in
theorem exists_frame_interpolates (hp : p ≠ 2) : ∃ Fr : Blk.Frame K, IsFrame Λ Fr ∧
    ∀ (N a : ℕ) [NeZero N] [NeZero a] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] [CompleteSpace V] ε m rels T v,
    IsRadial Λ (N := N) (a := a) (V := V) ε m rels T v →
    ∀ (A : Type) [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
      [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) ℂ_[p] A] [FiniteDimensional ℂ_[p] A] [IsLocalRing A] (β : Fin N → Kˣ →ₜ* Aˣ),
      (∀ k (u : Kˣ), ‖(u : K)‖ = 1 → (β k u : A) = algebraMap ℂ_[p] A (ε k u * algHom (fun _ => m) u)) →
      let S (χ : Chars Kˣ ℂ_[p]) : Set V := {α | ∀ P ∈ rels, Chars.poly P χ α = 0}
      let forms (χ : Chars Kˣ ℂ_[p]) : Set (V →ₗ[ℂ_[p]] A) :=
        {Z | ∀ α ∈ S χ, ∀ u, Z (Chars.poly (T u) χ α) = (∏ j, (Blk.twist (β j.1) (.id _) χ (u j) : A)) * Z α}
      ∃ n > 0, ∃ z : Transfer a V β, Interpolates S forms z ∧
        ∀ χ, Good n m χ → ∀ Z ∈ forms χ, ∀ σ, Z (v (χ * algHom fun _ => m) σ 1) = z χ Z fun j => Fr.exp _ (σ j) := by
  have := unramifiedQuadratic_le_iff_hasQuad.1 F.le
  obtain ⟨Fr, fr, core⟩ := IteratedIntegrals.exists_hasVectors Λ hp
  refine ⟨Fr, fr, fun N a _ _ V _ _ _ _ ε m rels T v h A _ _ _ _ _ _ _ _ _ β hβ => ?_⟩
  obtain ⟨n₀, pos₀, has⟩ := core (Fin N × Fin a) V (fun j => ε j.1) m v (fun j => h.smooth j.1) h.bounded
  choose o o0 ho using fun k => AffinoidInterpolation.exists_plain (h.smooth k)
  obtain ⟨n, pos, d₀, d⟩ : ∃ n > 0, n₀ ∣ n ∧ (∑ _ : Fin N, 2 ^ (N * a)).factorial * ∏ k, o k ∣ n :=
    ⟨_, mul_pos pos₀ (mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun k _ => o0 k)), dvd_mul_right _ _, dvd_mul_left _ _⟩
  have far {χ : Chars Kˣ ℂ_[p]} (g : Good n m χ) (e : Fin N → ℕ) (ne : e ≠ 0) (le : ∀ k, e k ≤ 2 ^ (N * a)) :
      ∏ k, (ε k * algHom (fun _ => m) * χ) ^ e k ∉ AffinoidInterpolation.plain (K := K) := fun q => by
    have up {θ : Chars Kˣ ℂ_[p]} {i j : ℕ} (d : i ∣ j) (q : θ ^ i ∈ AffinoidInterpolation.plain) : θ ^ j ∈ AffinoidInterpolation.plain := by obtain ⟨l, rfl⟩ := d; rw [pow_mul]; exact pow_mem q l
    replace q := pow_mem q (∏ k, o k)
    simp only [mul_pow _ χ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at q
    rw [mul_pow, ← Finset.prod_pow, Subgroup.mul_mem_cancel_left _ (prod_mem fun k _ => ?_), ← pow_mul] at q
    · exact AffinoidInterpolation.not_plain g (up ((mul_dvd_mul_right (Nat.dvd_factorial (Fintype.sum_pos (pos_of_ne_zero ne)) (Finset.sum_le_sum fun k _ => le k)) _).trans d) q)
    rw [pow_right_comm, mul_pow]; exact pow_mem (mul_mem (up (Finset.dvd_prod_of_mem o ‹_›) (ho k)) (pow_mem (AffinoidInterpolation.alg_plain _) _)) _
  have weak {χ : Chars Kˣ ℂ_[p]} (g : Good n m χ) : Good n₀ m χ :=
    ⟨g.1, g.2, g.3.imp fun u => .imp_right (mt fun q => orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one q).trans d₀))⟩
  have has' : IteratedIntegrals.HasVectors Λ Fr (fun j : Fin N × Fin a => ε j.1) m n v := by
    intro U aff
    obtain ⟨L, one, H⟩ := has U aff
    refine ⟨L, one, ?_⟩
    intro 𝒜 _ _ _ _ _ _ _ b c h₁ h₂ R η u x hx l o w
    obtain ⟨g, t, x, y, z⟩ := H 𝒜 b c h₁ h₂ R η u x hx l o w
    exact ⟨g, t, x, y, fun χ m g => z χ m (weak g)⟩
  let D : AffinoidInterpolation.Dat Λ N a V := ⟨hp, Fr, ε, m, n, rels, T, v, pos, h.smooth,
    fun g k => by simpa [Pi.single_apply] using far g (Pi.single k 1) (by simp) fun l => by rw [Pi.single_apply]; split_ifs <;> simp [Nat.one_le_two_pow],
    has',
    fun g => h.rel _ g.1 g.2, fun g => h.hecke _ g.1 g.2⟩
  have on : ∀ k, AffinoidInterpolation.AgreesWithScalarOnUnits (D.θ k) (β k) := hβ
  choose! z hz using AffinoidInterpolation.exists_transfer on
  refine ⟨n, pos, z, ⟨fun χ cl Z hZ x k i i' ne e => ?_, fun χ cl U aff mem => ?_⟩, fun χ g Z hZ σ => ?_⟩
  · obtain ⟨E, mem, -⟩ := AffinoidInterpolation.exists_at on (.singleton χ) 0
    have q := hz χ Z cl hZ E (mem rfl)
    have := q.perm _ hZ cl subset_rfl le_rfl q (Pi.mulSingle k (.swap i i')) (-1) (fun ψ g σ u => by
      rw [show Equiv.prodCongrRight (Pi.mulSingle k (.swap i i') : _ → Equiv.Perm (Fin a)) = .swap (k, i) (k, i') from Equiv.ext fun ⟨l, j⟩ => by
        by_cases c : l = k <;> simp [c, Equiv.swap_apply_def, apply_ite (Prod.mk k)], neg_one_smul]
      exact h.swap _ (g.1.mul (isAlg_algHom _).1).1 σ u k i i' ne) x
    replace this : z χ Z x = _ := .trans (congrArg _ (funext fun ⟨l, j⟩ => ?_)) this
    · exact (smul_eq_zero_iff_right (two_ne_zero' ℂ_[p])).1 (by linear_combination (norm := module) this)
    rcases eq_or_ne l k with rfl | c
    · exact (Equiv.apply_swap_eq_self (β := Blk.H (Blk.twist (β l) (.id _) χ)) (v := fun j => x (l, j)) e j).symm.trans
        (congrArg (β := Blk.H (Blk.twist (β l) (.id _) χ)) (fun j => x (l, j)) (by simp))
    · exact congrArg (β := Blk.H (Blk.twist (β l) (.id _) χ)) (fun j => x (l, j)) (by simp [c])
  · obtain ⟨E, sub, -⟩ := AffinoidInterpolation.exists_at on aff 0
    exact AffinoidInterpolation.At.interp cl aff sub mem fun ψ Z c f => hz ψ Z c f E
  obtain ⟨E, mem, -⟩ := AffinoidInterpolation.exists_at on (.singleton χ) 0
  have cl : Clear a β χ := ⟨fun k => (((on k).twist χ).off (D.far g k)).1, fun e ne le => (AffinoidInterpolation.AgreesWithScalarOnUnits.off (fun u one => by
    simp only [AffinoidInterpolation.prod_val, map_prod, map_pow, (on _).twist χ u one]; rfl) (far g e ne le)).1.2⟩
  exact (hz χ Z cl hZ E (mem rfl)).good _ hZ cl g on σ
end ArtinSoluble.L.BerkovichSpaces
