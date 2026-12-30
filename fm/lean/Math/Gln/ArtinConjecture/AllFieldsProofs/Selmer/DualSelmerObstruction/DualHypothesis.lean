import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.DualCocycleLocal
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.UnramifiedAtTamePrime
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.FrobeniusAtTamePrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section


namespace ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.TraceZeroAdjointModule.DualCocycleLocal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem hk {D : Setting p} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S)
    (hN : ¬ p ∣ n + 1) {R : Type} [CommRing R] [IsLocalRing R] [Finite R] (hp : (p : R) = 0)
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (u : R) (hu : DualSelmerCondition S (Base.of P) S₀.1 u) :
    ∀ y ∈ Z1S (dualTraceZeroAdjointRep p hP.rep) S.set, (∀ i : LevelPrime S, ∀ X ∈ SelmerLocalCondition₂ P hP.rep i, pair (pl i) (evB p n R) X y = 0) →
      (fun g => smulHomD p u (y g)) ∈ B1 (dualTraceZeroAdjointRep p hP.rep) ⊤ := by
  intro y hy ho
  have hU := unit_of hp hN
  have h1 := x_one hP.rep
  have hinv : ∀ g : D.K.G, P.x g⁻¹ * P.x g = 1 := fun g => by rw [← hP.rep.mul, inv_mul_cancel, h1]
  have hinv' : ∀ g : D.K.G, P.x g * P.x g⁻¹ = 1 := fun g => by rw [← hP.rep.mul, mul_inv_cancel, h1]
  obtain ⟨⟨⟨V, hV⟩, hcoc⟩, hoff⟩ := hy
  obtain ⟨Z, hZ⟩ := hu (zOf hU y)
    (fun g h M => by
      show y (g * h) (pr hU M) = y g (pr hU M) + y h (pr hU (P.x g⁻¹ * M * P.x g))
      rw [hcoc g h trivial trivial]
      show y g (pr hU M) + y h (adHom P.x hP.rep.mul h1 g⁻¹ (pr hU M)) = _
      congr 2
      apply Subtype.ext
      rw [adHom_val, inv_inv, coe_pr_conj hU _ _ _ (hinv' g) (hinv g)])
    (fun M => ⟨{u : D.K.G | (u : 𝔾 p) ∈ V}, V.isOpen.preimage continuous_subtype_val, V.one_mem,
      fun g h hh => by show y (g * h) _ = y g _; rw [hV g h trivial trivial hh]⟩)
    (fun g r => by show y g (pr hU (r • 1)) = 0; rw [pr_smul_one, map_zero])
    (fun g ⟨w, hw, hg⟩ => by
      ext M
      show y g (pr hU M) = 0
      by_cases hwS : w ∈ S.set
      · rw [unram_new S₀ hS hSA hN hp P hP hη y ⟨⟨⟨V, hV⟩, hcoc⟩, hoff⟩ ho w hwS hw g hg]; rfl
      · rw [hoff w hwS g hg]; rfl)
    (fun v hv hv0 r => frob_new S₀ hS hSA hN hp P hP hη y ⟨⟨⟨V, hV⟩, hcoc⟩, hoff⟩ ho v hv hv0 r)
  refine ⟨-(Z.comp (AddSubgroup.subtype _)), fun a _ => ?_⟩
  ext N
  have := hZ a N.1
  show y a (smulHom u N) = -Z (adHom P.x hP.rep.mul h1 a⁻¹ N).1 - -Z N.1
  have this' : zOf hU y a (u • N.1) = Z N.1 - Z (P.x a⁻¹ * N.1 * P.x a) := this
  rw [adHom_val, inv_inv, sub_neg_eq_add, neg_add_eq_sub, ← this']
  show y a (smulHom u N) = y a (pr hU (u • N.1))
  congr 1
  exact (pr_coe_traceZero hU (smulHom u N)).symm

end ArtinAllFieldsProofs.TraceZeroAdjointModule
