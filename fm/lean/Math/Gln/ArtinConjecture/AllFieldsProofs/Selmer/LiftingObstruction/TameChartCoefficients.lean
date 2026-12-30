import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem exists_tame_one {K : LimitField p} {w : Place p} (hw : w ∉ pPlaces p) (_hI : w.I ≤ (K : Subgroup (𝔾 p))) :
    ∃ τ ∈ w.I, w.tame τ = 1 :=
  Cheb.tame_surjOn hw 1

theorem tau_mem_I {E₁ : ImagQuad p} {F : Fld E₁} (v : TamePrime F) : ((tau v.1 : F.G) : 𝔾 p) ∈ v.1.place.I := by
  classical
  have hwild : v.1.place ∉ pPlaces p := v.2
  have hex : ∃ g : F.G, Place.IsTau F.G v.1.place ↑g ∧ (v.1.place.I ≤ F.G → v.1.place.tame ↑g = 1) := by
    by_cases hI : v.1.place.I ≤ F.G
    · obtain ⟨τ, hτI, hτ1⟩ := exists_tame_one (K := F.K) hwild hI
      refine ⟨⟨τ, hI hτI⟩, ⟨Subgroup.mem_inf.2 ⟨hτI, hI hτI⟩, fun σ _ => ?_⟩, fun _ => hτ1⟩
      show v.1.place.tame τ ∣ _
      rw [hτ1]; exact one_dvd _
    · obtain ⟨τ, hτ⟩ := Place.exists_isTau F.K hwild
      exact ⟨⟨τ, (Subgroup.mem_inf.1 hτ.1).2⟩, hτ, fun h => absurd h hI⟩
  have := Classical.epsilon_spec hex
  exact (Subgroup.mem_inf.1 this.1.1).1

theorem eta_new {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) :
    ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).η v = 0 := by
  intro v hv hv0
  have hw : v.1.place ∉ S₀.1.set := fun h => hv0 ((Fld.Lev.mem_primes _).2 h)
  have hk : ((tau v.1 : D.K.G) : 𝔾 p) ∈ D.k := by
    have h1 : ((tau v.1 : D.K.G) : 𝔾 p) ∈ D.K.K := (tau v.1).2
    exact ⟨D.K_le_F h1, D.K.le h1⟩
  have hy1 : y ((tau v.1 : D.K.G) : 𝔾 p) = 1 := by
    obtain ⟨e, he, h⟩ := hy.toIsPar.unr _ hw _ (tau_mem_I v) hk
    have : e = 0 := by
      rw [Submodule.bot_smul] at he
      exact (Submodule.mem_bot _).1 he
    rw [h, this, add_zero, one_mul]
  funext i
  simp only [Sol.map_η, Pi.zero_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 (hf.chart v hy1 i))

end ArtinAllFieldsProofs.SquareZeroLiftDefects
