import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.GluingDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem near_of_sol (E : PField p) [FiniteDimensional ℚ_[p] E] (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (b : B.Pt) (hb : ∀ a, b.f (e a) = ((PowerSeries.constantCoeff a : IntegerSubring₂ E) : PadicAlgCl p))
    (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p)) (hκ : ∀ a, κ a = 0 ↔ ¬ IsUnit a) (f : B →+* PowerSeries (AlgebraicClosure (ZMod p)))
    (hfl : IsLocalHom f) (hf : ∀ a, f (e a) = PowerSeries.map κ a) (D : Setting p) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (y : Arc p n)
    (P₀ : Sol D.K n B) (hc : P₀.c = (Sol.of (fun g => rB B r g) : Sol D.K n B).c)
    (hX : ∀ g, MatrixCongruent (Ideal.span {e PowerSeries.X}) (P₀.x g) (rB B r g)) (hj : ∀ v, MatrixCongruent (Ideal.span {e PowerSeries.X}) (P₀.j v) 1)
    (hη : ∀ v i, P₀.η v i ∈ Ideal.span {e PowerSeries.X}) (hfy : ∀ g, (P₀.x g).map f = (y g).map (PowerSeries.map (algebraMap _ _)))
    (hfη : ∀ v : TamePrime D.K, y (tau v.1) = 1 → ∀ i, f (P₀.η v i) = 0) {T S : D.K.Lev} (hTS : T ≤ S) (P : Sol D.K n B)
    (hP : IsSol T P) (hPP : SolCong (aIdeal B e) P P₀) : Near S y (.of fun g => (r g).map Subtype.val) := by
  have hset : T.set ⊆ S.set := hTS
  have hPS : IsSol S P :=
    { hP with
      unr := fun g ⟨w, hw, hg⟩ => hP.unr g ⟨w, fun h => hw (hset h), hg⟩
      η_zero := fun v hv => hP.η_zero v fun h => hv (by
        simp only [Fld.Lev.primes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
        exact hset h) }
  have heC : ∀ a : IntegerSubring₂ E, e (PowerSeries.C a) = algebraMap (IntegerSubring₂ E) B a := fun a => by
    rw [← e.commutes a]; rfl
  have hbX : b.f (e PowerSeries.X) = 0 := by rw [hb]; simp
  have hbI : ∀ a ∈ Ideal.span {e PowerSeries.X}, b.f a = 0 := fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hbX, mul_zero]
  have hab : aIdeal B e ≤ Ideal.span {e PowerSeries.X} := Ideal.span_le.2 fun x ⟨a, _, ha⟩ =>
    ha ▸ Ideal.mem_span_singleton'.2 ⟨_, rfl⟩
  have hfa : ∀ a ∈ aIdeal B e, f a = 0 := fun a ha => by
    have hle : aIdeal B e ≤ RingHom.ker f := Ideal.span_le.2 fun x ⟨c, hc, hx⟩ => by
      rw [SetLike.mem_coe, RingHom.mem_ker, hx, map_mul, ← heC, hf, PowerSeries.map_C, (hκ c).2 hc, map_zero, zero_mul]
    exact hle ha
  have hfeq : ∀ a a', a - a' ∈ aIdeal B e → f a = f a' := fun a a' h => by
    simpa [sub_eq_zero] using hfa _ h
  have hbeq : ∀ a a', a - a' ∈ Ideal.span {e PowerSeries.X} → b.f a = b.f a' := fun a a' h => by
    simpa [sub_eq_zero] using hbI _ h
  have hcP : ∀ v g, P.c v g = rB B r g.1 := fun v g => by rw [hPP.c, hc]; rfl
  have hbr : ∀ g i k, b.f (rB B r g i k) = (r g i k : PadicAlgCl p) := fun g i k => b.lin _
  refine ⟨E, B, P, b, hPS, ?_, fun v g i k => ⟨r g.1 i k, by rw [hcP]; rfl⟩, f, hfl, fun g => ?_, fun v hv i => ?_⟩
  · refine Sol.ext ?_ ?_ ?_ ?_
    · funext g; ext i k
      exact ((hbeq _ _ (hab (hPP.x g i k))).trans (hbeq _ _ (hX g i k))).trans (hbr _ i k)
    · funext v i
      exact (hbeq _ _ (hab (hPP.η v i))).trans (hbI _ (hη v i))
    · funext v; ext i k
      refine ((hbeq _ _ (hab (hPP.j v i k))).trans (hbeq _ _ (hj v i k))).trans ?_
      simp [Matrix.one_apply, apply_ite]
    · funext v g; ext i k
      show b.f (P.c v g i k) = _
      rw [hcP]
      exact hbr _ i k
  · rw [← hfy g]
    ext i k : 1
    exact hfeq _ _ (hPP.x g i k)
  · exact (hfeq _ _ (hPP.η v i)).trans (hfη v hv i)

end ArtinAllFieldsProofs.NewtonLifting
