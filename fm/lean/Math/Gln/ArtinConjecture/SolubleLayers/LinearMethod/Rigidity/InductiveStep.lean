import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.InvariantMatrices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.LogarithmicDerivatives

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can Finset

set_option linter.unusedSectionVars false
variable {K Q H H' σ : Type} [Field K] [IsAlgClosed K] [CharZero K] [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H]
  [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype σ] {φ : H' →* H} {g : Matrix Q Q K} {G : Matrix (Q × H) (Q × H) K}
  {M : Matrix (Q × H') (Q × H') K} {b : σ → Finset (Q × H) → K}

def off (G : Matrix (Q × H) (Q × H) K) : Matrix (Q × H) (Q × H) K := of fun a b => if a.1 = b.1 then 0 else G a b

theorem off_transpose : off Gᵀ = (off G)ᵀ := by ext a b; simp [off, @eq_comm _ a.1]

theorem sep_off : Can.Sep (off G) ↔ Can.Sep G := forall₃_congr fun _ _ n => by simp [off, n]

theorem sep_gauge {d : Q → K} (hd : ∀ i, d i ≠ 0) : Can.Sep (ArtinSoluble.G.gauge (d ∘ Prod.fst) G) ↔ Can.Sep G := by simp [Can.Sep, ArtinSoluble.G.gauge, hd]

namespace Step
variable (h : Step φ (pminor g) (pminor G) (pminor M) b) (inv : ∀ k q q' x y, G (q, k * x) (q', k * y) = G (q, x) (q', y))
include h inv

theorem sep (cov : Cover (off G) (off M) φ) (hs : Sums g G) (hG : Can.Sep G) : Can.Sep M := by
  rw [← sep_off] at hG ⊢
  obtain ⟨V, h1, -, h2, h3, h4⟩ | k := h.linked
  · have := Gauge.infinite_residue V K
    obtain ⟨d, N, hd, e⟩ := exists_integral_gauge (R := V) (G := g) fun J => ⟨⟨_, h1 J⟩, rfl⟩
    have s : Sums (of fun a b => if a = b then 0 else g a b) (off G) := 
      ⟨fun z q => by by_cases n : z.1 = q <;> simp [off, hs.row, n], fun z q => by by_cases n : q = z.1 <;> simp [off, hs.col, n]⟩
    have c : Cover (ArtinSoluble.G.gauge (d ∘ Prod.fst) (off G)) (ArtinSoluble.G.gauge (d ∘ Prod.fst) (off M)) φ := cov.act false (d ∘ Prod.fst)
    rw [← sep_gauge hd] at hG ⊢
    refine c.sep_of_bounded hG (s.gauge d) (by simp [ArtinSoluble.G.gauge, off, inv]) (fun x y n => (h4 x y n).trans ?_) h3 ?_
    · rw [← pminor_gauge hd, bracket_principalMinor _ n, Valuation.map_neg, _root_.map_mul]
      exact (mul_le_of_le_one_right' (by rw [← e]; exact V.valuation_le_one _)).trans (by simp [ArtinSoluble.G.gauge, n])
    obtain ⟨w, w0, hw⟩ := bounded_of_mem (V := V) (M := ArtinSoluble.G.gauge (d ∘ Prod.fst) M) (by rwa [pminor_gauge (d := d ∘ Prod.fst) fun _ => hd _])
    refine ⟨w, w0, fun x y => ?_⟩
    by_cases n : x.1 = y.1
    exacts [by simp [ArtinSoluble.G.gauge, off, n], by simpa [ArtinSoluble.G.gauge, off, n] using hw x y]
  refine cov.sep hG fun q q' x n e => k (q', φ x) (q, φ x) n.symm ?_
  have bro {H : Type} [Fintype H] [DecidableEq H] (G : Matrix (Q × H) (Q × H) K) (x y) :
      br (pminor G) (q', x) (q, y) = -(off G (q', x) (q, y) * off G (q, y) (q', x)) := by
    rw [bracket_principalMinor _ (by simp [n.symm])]; simp [off, n, n.symm]
  have cst (δ ε : φ.ker) : off M (q, δ * x) (q', ε * x) = off M (q, x) (q', x) := by
    rw [← e (δ⁻¹ * ε), ← cov.inv δ q q' x]; simp [mul_assoc]
  have := (artin_jet det_isEmpty h.one h.artin (q', φ x) (q, φ x)).2 (by simp [n.symm])
  simp only [sum_fibre, bro, cst, sum_neg_distrib, ← Finset.sum_mul, cov.push, _root_.map_mul, fun δ : φ.ker => φ.mem_ker.1 δ.2, one_mul] at this
  simp only [← cov.push q q', e, sum_const, nsmul_eq_mul] at this
  linear_combination -this

theorem sep_and_sep_transpose (cov : Cover (off G) (off M) φ) (hG : Good g G) : Can.Sep M ∧ Can.Sep Mᵀ :=
  ⟨h.sep inv cov hG.toSums hG.sep, sep (g := gᵀ) (G := Gᵀ) (φ := φ) (b := b) (by simpa only [ArtinSoluble.G.pminor_transpose] using h) (fun _ _ _ _ _ => inv ..)
    (by simpa only [off_transpose] using cov.transpose) hG.toSums.transpose hG.sepT⟩

theorem exists_good [Uncountable K] (hM : IsInv φ M) (hG : Good g G) : ∃ G', pminor G' = pminor M ∧ Good g G' ∧ Cover G G' φ := by
  let a (o : Option σ) := o.elim (pminor G) b
  have one : ∀ i, a i ∅ = 1 := Option.forall.2 ⟨det_isEmpty, h.one⟩
  have artin (t) : ev (pminor M) (t ∘ Prod.map id φ) = ∏ i, ev (a i) t := by simp [a, h.artin]
  obtain ⟨G', e, cov⟩ := hM.exists_cover h.surj h.prime hG.rigid one artin (i := none) rfl
  rw [← e] at h artin
  have huge {g' : Matrix Q Q K} (e : pminor g' = pminor g) : ∃ (V : ValuationSubring K) (d : Q → K), (∀ i, d i ≠ 0) ∧ Huge V.valuation (ArtinSoluble.G.gauge d g') ∧
      ∀ s, (∀ x, φ (s x) = x) → ∀ θ : φ.ker →* K, θ ≠ 1 → Bounded V.valuation (blk G' s θ) := by
    obtain ⟨b', k⟩ := h.moves
    rw [← e] at k
    obtain ⟨V, d, hd, h1, h2⟩ := huge_of_moves hG.four k
    exact ⟨V, d, hd, h1, fun s hs θ hθ => bounded_of_mem (cov.blk_mem hs one artin (s₀ := none) rfl
      (Option.forall.2 ⟨absurd rfl, fun s _ J => h2 (s, J)⟩) hθ)⟩
  obtain ⟨s1, s2⟩ := h.sep_and_sep_transpose inv ⟨h.surj, h.prime, fun δ => by simp [off, cov.inv], 
    fun q q' => by by_cases n : q = q' <;> simp [off, cov.push, n]⟩ hG
  refine ⟨G', e, ⟨cov.sums hG.toSums, hG.base, h.large, ?_, s1, s2, fun g' e => ?_⟩, cov⟩
  · obtain ⟨V, d, hd, h1, h2⟩ := huge rfl
    have c : Cover (ArtinSoluble.G.gauge (d ∘ Prod.fst) G) (ArtinSoluble.G.gauge (d ∘ Prod.fst) G') φ := cov.act false (d ∘ Prod.fst)
    refine spread_of_gauge (c.spread (fun s hs θ hθ => ?_) h1 (hG.toSums.gauge d) (spread_of_gauge (d := d⁻¹) ?_))
    · obtain ⟨w, w0, hw⟩ := h2 s hs θ hθ
      refine ⟨fun a => w a * V.valuation (d a.1)⁻¹, by simp [w0, hd], fun x y => le_trans (le_of_eq ?_) (mul_le_mul' (hw x y) le_rfl)⟩
      simp only [mul_assoc, ← _root_.map_mul, blk, of_apply, Finset.mul_sum, Finset.sum_mul]
      congr 3; ext δ; simp [ArtinSoluble.G.gauge]; field_simp [hd]
    · exact (congrArg Spread (Gauge.gauge_inv (d := d ∘ Prod.fst) (fun _ => hd _) rfl)).mp hG.spread
  · obtain ⟨V, d, hd, h1, h2⟩ := huge e
    exact (hG.tight g' e).cover cov hd h1 h2

end Step
end ArtinSoluble.L.GaugeRigidity
