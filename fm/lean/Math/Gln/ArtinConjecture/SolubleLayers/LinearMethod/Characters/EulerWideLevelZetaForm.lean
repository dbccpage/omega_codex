import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.EulerFactors.Levels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.EulerFactors.NormRelations
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

theorem Places.Legs.HasVectors.hasForms {L : P.Legs t} {E : PField p} [FiniteDimensional ℚ_[p] E] (h : L.HasVectors z u E) (hK : Ground B K)
    (le : ∀ v, P.F v ≤ E) (hW : Big E W) : P.HasForms W z t u := by
  intro a b
  obtain ⟨N, N0, H⟩ := h.hasForm hK le hW a b
  refine ⟨Fintype.card P.EmbeddingIndex + 4 * N, by omega, fun ω T hω hT un d hd => ?_⟩
  have lv := hT.level
  have := System.zpFinite lv
  have ex (𝔓 : Ideal (Iwasawa W (Cl K.toSubgroup T))) (pr : 𝔓.IsPrime) {g : K.toSubgroup} (eg : eps p g = 1) (n : 1 - Iwasawa.of W (toCl _ T g ^ 2) ∉ 𝔓) :
      ∃ e ∉ 𝔓, P.HasForm W T z t u ω (e * P.den W T a b ^ N) := by
    obtain ⟨U, ⟨hU, le, fr⟩, ret⟩ := CharacterEulerFactors.exists_retracts P hK lv (((Ideal.Quotient.mk 𝔓).toMonoidHom.comp (Iwasawa.of W)).comp (powMonoidHom 2)).ker eg
      fun m => n (Ideal.Quotient.eq.1 (Eq.symm m))
    obtain ⟨e, he, low, -⟩ := CharacterEulerFactors.exists_euler P z t W u hK hω un lv hU le
    exact ⟨e, fun m => let ⟨w, k, φ, f, m⟩ := he 𝔓 pr m; fr w k φ f (Ideal.Quotient.eq.2 m).symm,
      by simpa [Places.den] using low _ (H ω U hω hU ret (un.mono le))⟩
  obtain ⟨c, ec⟩ : ∏ i : P.EmbeddingIndex, (Iwasawa.of W (toCl _ T (P.loc _ (a i.1))) - 1) ∣ P.den W T a b ^ Fintype.card P.EmbeddingIndex := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => .trans (by exact dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i.1))
  rw [pow_add, pow_mul', ec]
  generalize P.den W T a b ^ N = D at ex
  obtain ⟨g, g', eg, eg', ind⟩ := CharacterEulerFactors.exists_indep P hK hT
  obtain ⟨𝔓, pr, reg, dir⟩ := CharacterEulerFactors.exists_prime W lv
  obtain ⟨r, hr, h₀⟩ := ex 𝔓 pr eg (let ⟨l, _, n, _⟩ := ind; dir l _ n)
  replace hr := reg r hr
  obtain ⟨F, hF, vF⟩ := h₀ d hd
  obtain ⟨G, hG, eG⟩ := CharacterEulerFactors.exists_div lv (hF.mul (D ^ 3)) hr (fun x hx => dvd_of_primes hr fun 𝔓 pr no => by
    obtain ⟨e, n, h⟩ := (not_and_or.1 fun m => no _ m.1 _ m.2 (ind.regPair W)).elim (ex 𝔓 pr eg) (ex 𝔓 pr eg')
    obtain ⟨G, hG, vG⟩ := h d hd
    refine ⟨e * e, pr.mul_notMem n n, e * D ^ 3 * G (P.tup x), (mul_cancel_left_mem_nonZeroDivisors hr).1 ?_⟩
    linear_combination CharacterEulerFactors.values_unique hK hω un hT hd hF hG vF vG hx) a
  generalize ∏ i : P.EmbeddingIndex, (Iwasawa.of W (toCl _ T (P.loc _ (a i.1))) - 1) = A at eG
  refine ⟨_, hG.mul c, CharacterEulerFactors.values_cancel hK hω un hT hd (hG.mul c) hr ?_ fun χ k hχ n => ?_⟩
  · rw [show r * (A * c * D ^ 4) = A * c * D ^ 3 * (r * D) by ring]
    exact CharacterEulerFactors.values_congr hK hω un lv ((hG.mul c).mul r) hF vF fun x hx => by linear_combination c * eG x hx
  obtain ⟨v, -⟩ := P.reps.surj _ (B.place_mem 1)
  obtain ⟨f, hf⟩ := P.exists_far hK v
  obtain ⟨e, m, h⟩ := ex _ (RingHom.ker_isPrime _) hf.eps (CharacterEulerFactors.far_ne lv hf hχ)
  exact ⟨_, h, by rw [map_mul]; exact mul_ne_zero m fun z => n (by simp [z])⟩

end ArtinSoluble.L.CharacterCase
