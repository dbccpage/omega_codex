import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalRelationsReciprocity
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.ThetaNonvanishing
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.Twists
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k ι : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {S : F.Lev} {ρ : MatRep F.G ι k}
open Matrix
variable (hρ : ρ.IsRep A S.set) (pl : Plain ρ)
include hρ pl

theorem Plain.dense : IsTest S {g | (ρ g - 1).det ≠ 0} ∧ {g | F.ε g = 1} ⊆ closure {g | (ρ g - 1).det ≠ 0 ∧ F.ε g = 1} :=
  ⟨GaloisPointDerivations.isTest_reg pl hρ, GaloisPointDerivations.dense_reg pl⟩

theorem Plain.eventually_moves (hF : F.F1) (hS : S.L1) {σ r : Type} [Fintype σ] [DecidableEq σ] [Fintype r]
    {M : MatRep F.G (ι × σ) k} (hM : M.IsRep A S.set) (hΓ : ∀ g, F.ε g = 1 → M g = blockDiagonal fun _ => ρ g)
    {b} (hb : b ∈ M.cocycles A S.set)
    (bi : ∀ (a : σ → k) (m : ι → k), (∀ g, F.ε g = 1 → ∀ i, ∑ s, a s * b g (i, s) = (ρ g *ᵥ m - m) i) → a = 0)
    {c : r → F.G → ι × σ → k} (hc : ∀ i, c i ∈ M.dual.cocycles A S.set)
    (ci : ∀ a : r → k, ∑ i, a i • c i ∈ LinearMap.range (cobd M.dual.lin) → a = 0)
    (h0 : ∀ i, ∀ v ∈ S.primes, pairAt A b (c i) v = 0) :
    ∀ᶠ T in big F, S ≤ T → ∃ ξ : (r → k) →ₗ[k] F.G → k, Function.Injective ξ ∧ ∀ a, ξ a ∈ T.homs k ∧
      (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ a g = 0) ∧ (∀ g ∈ inertiaOff F.G (F.prime ⁻¹' regPrimes S ρ T), ξ a g = 0) ∧
      ∀ b', IsLift A M b (ξ a) (regPrimes S ρ T) b' → ∀ i, ∑ v ∈ S.primes, pairAt A b' (c i) v = a i := by
  classical
  choose e he using fun i => exists_corner hM hb (hc i) hF hS (h0 i)
  choose u hu using fun i => sum_pair_lift hM hb (hc i) (he i)
  have : FiniteDimensional k ((1 : MatRep F.G Unit k).cocycles A S.set) :=
    Selmer.finite_cocycles (K := F.K) (E.complex.mono F.le) S.isLevel (.one hρ.p_mem)
  obtain ⟨L, hL⟩ : ∃ L : F.G → (r → k) × (1 : MatRep F.G Unit k).cocycles A S.set →ₗ[k] k,
      ∀ g y, L g y = ∑ i, y.1 i * theta M b (c i) (e i) g + y.2.1 g () :=
    ⟨fun g => (Fintype.linearCombination k fun i => theta M b (c i) (e i) g).coprod
      ⟨⟨fun y => y.1 g (), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hc' (a : r → k) : ∑ i, a i • c i ∈ M.dual.cocycles A S.set := Submodule.sum_smul_mem _ _ fun i _ => hc i
  have K (y) : ∃ e', (∀ g, L g y = theta M b (∑ i, y.1 i • c i) e' g) ∧ IsCorner A S b (∑ i, y.1 i • c i) e' := by
    obtain ⟨a, η, hη⟩ := y
    refine ⟨fun g => ∑ i, a i * e i g + η g (), fun g => ?_, fun g h => ?_,
      (IsCont.sum _ fun i _ => (IsCont.const _).mul (he i).cont).add (hη.cont.apply _), fun g hg => by simp [(he _).unr g hg, hη.unr g hg]⟩
    · simp [hL, theta, sum_dotProduct, mul_sub]; ring
    · simp [(he _).mul, hη.mul, sum_dotProduct, mul_add, Finset.sum_add_distrib]; ring
  choose e' q he' using K
  filter_upwards [GaloisPointDerivations.eventually_mem (S := S) L (fun g => (ρ g - 1).det ≠ 0) fun y g ε r h =>
    ⟨_, GaloisPointDerivations.isTest_theta hM hb (hc' _) (he' y) (GaloisPointDerivations.isTest_reg pl hρ) ⟨r, hΓ g ε ▸ GaloisPointDerivations.block_reg r, q y g ▸ h⟩ ε,
      fun g h => ⟨h.1, q y g ▸ h.2.2⟩⟩] with T H le
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F.Prime, ∀ w, w ∈ Q ↔ w ∈ T.primes ∧ Fresh w S ∧ (ρ (frob w) - 1).det ≠ 0 :=
    ⟨T.primes.filter fun w => Fresh w S ∧ (ρ (frob w) - 1).det ≠ 0, fun _ => Finset.mem_filter⟩
  have eQ : regPrimes S ρ T = (S.primes ∪ Q : Finset F.Prime) := by ext; simp [regPrimes, hQ]
  obtain ⟨ξ, hξ⟩ := GaloisPointDerivations.exists_linear (k := k) (fun (a : r → k) (ξ : F.G → k) => (∀ g h, ξ (g * h) = ξ g + ξ h) ∧ IsCont A ξ ∧
      (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ g = 0) ∧ (∀ g ∈ inertiaOff F.G (F.prime ⁻¹' regPrimes S ρ T), ξ g = 0) ∧
      ∀ i, u i • ∑ w ∈ Q, ξ (tau w) * theta M b (c i) (e i) (frob w) = a i)
    (fun a => by
      obtain ⟨x, hx⟩ := GaloisPointDerivations.exists_comb Q (fun w => L (frob w)) ((Fintype.linearCombination k fun i => (u i)⁻¹ • a i) ∘ₗ .fst _ _ _) fun y hy => by
        simp [ci _ (GaloisPointDerivations.mem_cobd pl hρ hΓ hb (hc' _) (he' y)
          (fun g ε r => q y g ▸ H y (fun w a b c => hy w ((hQ w).2 ⟨a, b, c⟩)) g ε r) hM bi)]
      obtain ⟨ξ, h1, h2, h3, h4, h5⟩ := GaloisPointDerivations.exists_twist hρ.p_mem Q (fun w h => ((hQ w).1 h).2.1) x fun y hy => by
        simpa [hL] using hx (0, ⟨y, hy⟩)
      refine ⟨ξ, h1, h2, h3, eQ ▸ h4, fun i => eq_inv_smul_iff.1 ?_⟩
      simpa +contextual [hL, h5, Pi.single_apply] using hx (Pi.single i 1, 0))
    fun t a x a' y ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ => ⟨fun g h => by simp [a1, b1]; ring, (a2.const_smul t).add b2,
      fun v hv g hg => by simp [a3 v hv g hg, b3 v hv g hg], fun g hg => by simp [a4 g hg, b4 g hg],
      fun i => by simp [← a5, ← b5, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_smul_comm]⟩
  choose h1 h2 h3 h4 h5 using hξ
  refine ⟨ξ, fun a a' h => funext fun i => by rw [← h5 a, h, h5], fun a => ⟨GaloisPointDerivations.mem_homs (h1 a) (h2 a) fun g hg => ?_, h3 a, h4 a, fun b' hb' i => ?_⟩⟩
  · exact h4 a g (inertiaOff_anti (fun w h => T.prime_mem_primes.1 (h.elim (primes_subset.2 le ·) (·.1))) hg)
  refine (hu i Q _ b' (fun w h => ?_) (h1 a) (h2 a) (h3 a) (eQ ▸ hb')).trans (h5 a i)
  obtain ⟨-, f, r⟩ := (hQ w).1 h
  exact ⟨f, hΓ (frob w) (f.deep.2 ⟨frob_mem w, (frob w).2⟩) ▸ GaloisPointDerivations.block_reg r⟩

end ArtinAllFields.Gal
