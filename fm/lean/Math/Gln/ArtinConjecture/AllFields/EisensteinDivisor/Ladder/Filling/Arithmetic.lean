import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.ArithmeticDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Selmer
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Link
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R k : Type} [CommRing O] [IsCoef p O] [CommRing A] [CA.IsCNL A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [Field k] [Algebra A k] {n : ℕ} {S : F.Lev} {x : Pt O (S.Tor (n + 1)) R}
  {i l : Fin (n + 1)}

theorem torsion_mem (hS : S.IsDeep) {a : S.H} (ha : IsOfFinOrder a) (M : Submonoid S.H)
    (h : ∀ v : F.Prime, Wild v → ∀ g ∈ Tors v, S.loc v.place g ∈ M) : a ∈ M := by
  rw [← S.prod_incl_proj a]
  refine M.prod_mem fun v _ => ?_
  have t : IsOfFinOrder (S.proj v a) := (S.proj v).toMonoidHom.isOfFinOrder ha
  obtain w | d := hS _ (S.mem_primes.1 v.2)
  · obtain ⟨g, e⟩ := toCl_surjective _ _ (S.proj v a)
    rw [← e, ← cl_coe] at t ⊢
    rw [← S.loc_place]
    exact h v w ⟨g, g.2.2⟩ ⟨g.2.1, t⟩
  · rw [ScalarSelmerTopology.eq_one_of_deep d t, map_one]; exact M.one_mem

theorem isCont_of_over [IsArtinianRing R] (hp : (p : R) ∈ maximalIdeal R) (hA : x.ContOver A) {f : F.G → R}
    (h : letI := x.toAlgebra; IsCont (S.𝔸 O (n + 1)) f) : IsCont A f :=
  let ⟨x₀, _, e⟩ := hA; ScalarSelmerTopology.isCont_of_sub _ hp x x₀ e f h

theorem isCont_gchr_of_artinian [IsArtinianRing R] (hp : (p : R) ∈ maximalIdeal R) (hA : x.ContOver A) (i) : IsCont A (globalCharacterAt x i) :=
  ScalarSelmerTopology.isCont_gchr_of_contOver hp hA i

theorem exists_sep (h : IsChainPt x.centre) {v} (hv : v ∈ S.primes) (ne : i ≠ l) : ∃ g ∈ Dec v, IsUnit (globalCharacterAt x i g - globalCharacterAt x l g) :=
  ScalarSelmerTopology.sep h (S.mem_primes.1 hv) ne

theorem IsSel.far {x : Pt O (S.Tor (n + 1)) k} {b} (hb : IsSel A x i l b) (h : IsChainPt x.centre) (hA : x.ContOver A)
    (ne : i ≠ l) (far : ¬ Adj i l) : ∃ c, ∀ g, b g = c * (globalCharacterAt x i g - globalCharacterAt x l g) := by
  obtain ⟨b₀, H⟩ := ScalarSelmerTopology.line h hA ne
  obtain ⟨a, c, z, e⟩ := H b hb
  exact ⟨c, fun g => by rw [e, z far, zero_mul, zero_add]⟩

theorem exists_line {x : Pt O (S.Tor (n + 1)) k} (h : IsChainPt x.centre) (hA : x.ContOver A) (adj : Adj i l) :
    ∃ b₀ : F.G → k, ∀ b, IsSel A x i l b → ∃ a c, ∀ g, b g = a * b₀ g + c * (globalCharacterAt x i g - globalCharacterAt x l g) :=
  (ScalarSelmerTopology.line h hA (show i ≠ l by unfold Adj at adj; omega)).imp fun _ H b hb => let ⟨a, c, _, e⟩ := H b hb; ⟨a, c, e⟩

theorem link [IsArtinianRing R] (h : IsChainPt x.centre) (hA : x.ContOver A) (hp : (p : R) = 0) (adj : i.1 + 1 = l.1)
    {b c e : F.G → R} (hb : IsSel A x i l b) (hc : IsSel A x l i c)
    (ub : ∃ g, S.toCl g = 1 ∧ IsUnit (b g)) (uc : ∃ g, S.toCl g = 1 ∧ IsUnit (c g))
    (mul : ∀ g h, e (g * h) = e g + e h + c g * globalCharacterAt x l g⁻¹ * (b h * globalCharacterAt x l h⁻¹)) (cont : IsCont A e)
    (unr : ∀ g ∈ inertiaOff F.G S.set, e g = 0) {θ : S.H → R} (add : ∀ a a', θ (a * a') = θ a + θ a')
    (loc : ∀ v ∈ S.primes, ∃ s, ∀ g ∈ Dec v, (bif sd v then c g else b g) = s * (globalCharacterAt x i g - globalCharacterAt x l g) ∧
      θ (S.loc v.place g) = e g - s * (bif sd v then b g else c g) * globalCharacterAt x l g⁻¹) :
    (x.pull (S.glob i / S.glob l)).zp S.zeta = 0 ∧
      ∀ a ∈ S.U, θ a = 0 → (x.pull (S.glob i / S.glob l)).zp (S.zetaDifferential (S.kummerClass a)) = 0 :=
  (LinkContinuity.link h hA hp adj (isCont_gchr_of_artinian (hp ▸ zero_mem _) hA l) (fun _ hv => exists_sep h hv (Fin.ne_of_val_ne (by omega))) hb hc ub uc mul cont unr
    add loc).imp_right fun ⟨w, k⟩ a ha z => w.mul_right_eq_zero.1 ((k a ha).symm.trans z)

end ArtinAllFields.EisensteinLadder.FlagFilling
