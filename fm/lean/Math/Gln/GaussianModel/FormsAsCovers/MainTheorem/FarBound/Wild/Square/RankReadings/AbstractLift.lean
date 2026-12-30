import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.UltrafilterSheets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetSides
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.WeightedRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.IrregularityRank

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Summit.Robustness.Join
open Grand.Variety (late ev od emb)
open Diagonal.Seeds (twice)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n r k N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {D : Data X c} {H : (convex P).Convex}

set_option maxHeartbeats 1600000 in
abbrev _root_.FormsAsCovers.Summit.Robustness.Join.IsSpread.case {U Y} {L : I → Compare.Level D.slow D.footed.pull U} {l cell 𝓐 g Λ 𝓛} {ζ : ℚ} {z : Budget r} {s : Whole.Level → I} {𝕋 A B}
    (left : Tames L z (s := s) 𝕋 A) (right : Tames L z (s := s) 𝕋 B) {φ : ∀ q, _ →+* Module.End (𝕋 q).base.Cᵐᵒᵖ ((A q).V × (B q).V)} {W}
    (h : letI := D.hosts.consts
      IsSpread (c := c.toSetup) D.hosts.Z (D.π ∘ c.Θ.Q D.χ) D.hosts.fn levels.1 (·.1.1) (fun q => (D.hosts.nearlyExactPairing q.1.1).pairing) Y (fun q => (L (s q)).Z) 𝓛 g 𝓐 z.𝓠 z.e₀ Λ z.B (z.δ / 9) φ W)
    (acts : ∀ q x, (A q).both (B q) x = φ q (x, twice (D.label (D.lift g⁻¹)) x)) (pos : 0 < ζ) (near : Λ * (ζ : ℝ) ≤ z.e₀) (rows : ∀ x ∈ z.𝓠, x ∈ 𝓛 ∧ x + ζ ∈ 𝓛)
    (large : ∀ u, D.footed.Comes u → ∀ x > (0 : ℝ), ∀ᶠ q : Whole.Level in levels, u ≤ x • (L (s q)).Z.1)
    (deep : ∀ i, Tendsto (s ⟨i, ·⟩) late l) (mem : g.1 ∈ Subtype.val '' (cell : Set (Blur.Diagonal.Label n)))
    (regular : ∀ᶠ q in levels, (B q).IsRegular (𝕋 q) (L (s q)).ample r z.ξ z.s z.η) (υ : ∀ q, Deg (L (s q)).H) (eq : ∀ q, (υ q).1 = D.tilt z.κ q.1.1 g)
    (ties : ∀ t ∈ z.𝓠, t ∈ 𝓛 → ∀ᶠ q in levels, letI a := (t : ℝ) • (L (s q)).p + (t : ℝ) • υ q
      Compare.IsNearIsoToQuotients (((A q).top (B q)).row a) ((W t (t, t) q).map (φ q (origins D g (-t)))) ((A q).ker (B q) · |>.row a) z.η) : Case L l z Y ζ cell 𝓐 :=
  letI := D.hosts.consts
  have fixed {q E x} (m : x ∈ D.exact E) := (acts q x).trans (congrArg (φ q ⟨x, ·⟩) (D.label_exact _ x m))
  have base (t) (a b : ℚ × ℚ) (i j o q E x) (m : x ∈ D.shared E) (le) :=
    h.base t a (Finset.mem_product.2 i) b (Finset.mem_product.2 j) o q x (Summit.Model.Over.IsCleared.sections_le_of_le le m.1) (Data.x_shared m _)
  { s, deep, g, mem, 𝕋, A, B, left, right, regular, υ, eq, φ
    W b t ρ o := W t (cond o ((ρ, b) + (ζ, ζ)) (ρ, b))
    keeps b m := ⟨acts, fun t _ _ _ _ q k => (h.full t _ q k).trans_eq (congrArg (Submodule.comap · _) (fixed ((D.isBase (ι := Empty) (E := nofun) (h := nofun) nofun).const k)).symm),
      fun t i => h.near t i (t, b) (Finset.mem_product.2 ⟨(rows t i).1, (rows b m).1⟩) ζ pos.le (Finset.mem_product.2 ⟨(rows t i).2, (rows b m).2⟩) near,
      fun t _ x i y j o u c v has => (large u c _ (Rat.cast_pos.2 pos)).mono fun q le => base t (x, b) ((y, b) + (ζ, ζ)) ⟨(rows x i).1, (rows b m).1⟩ ⟨(rows y j).2, (rows b m).2⟩
        ⟨le_add_of_le_of_nonneg o pos.le, le_add_of_nonneg_right pos.le⟩ q _ v has ((add_le_add le_rfl le).trans_eq (by simp only [Prod.mk_add_mk, Rat.cast_add]; module)),
      fun r i t j _ _ _ o e m a ⟨y, k, l⟩ s a₁ s' a₂ v b₁ v' b₂ near unit comm e₁ e₂ => h.ratios _ r i t j ⟨e, a, s, s', v, v', m, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, near, unit, comm, e₁, e₂⟩ y k l⟩
    base t k a i b j o q x m := fixed m ▸ base t (t, a) (t, b) ⟨(rows t k).1, (rows a i).1⟩ ⟨(rows t k).1, (rows b j).1⟩ ⟨le_rfl, o⟩ q _ x (Data.shared_of_exact m)
      (by rw [sub_self, zero_smul, zero_add])
    ties t m := ties t m (rows t m).1 }

omit [NeZero d] in
theorem reweighted_of [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far T m} {E : Middle.Scene c.toSetup X N far} {U : Middle.Input E T m} {Good : Bool → Prop} {v : Bool → ℝ}
    {cell : Set c.𝔾} {u a : ℚ} {ε C : ℝ} {t : Whole.Tolerance n Ω} {𝓙 : Finset ℕ} {σ : Bool → (∀ q, (E.L q).Mod) → ℝ} {ρ : ℕ → (∀ q, (E.L q).Mod) → ℝ}
    (rank : ∀ i, Ranks.IsRank E.T.𝒰 N (σ i)) (flaws : ∀ k ∈ 𝓙, Ranks.IsRank E.T.𝒰 N (ρ k)) (pos : 0 < ε) (sub : Finset.Icc 1 k ⊆ 𝓙)
    (has : ∀ j, Good j → ∀ S : U.Sheet, S.IsBuilt → ∀ ν, ∀ g ∈ cell, ∀ M, S.Alike M ν j g a t.w t.τ t.δ t.K t.η t.𝓐 → ∀ e ∈ Icc 0 u, letI M' := Whole.read S ⟨e - a, M.gen, M.rel⟩
      (∀ i, |ν * σ i M' - cond i (v j) (-v j)| ≤ ε) ∧ ∀ k ∈ 𝓙, |ν * ρ k M' - 0| ≤ ε)
    (cancel : ∀ S : U.Sheet, S.IsBuilt → ∀ M : Formal _ S.k, E.terms.Good M.gen → (∀ x ∈ M.gen, x.src = none) → ∀ η > 0, (∀ k ∈ 𝓙, ρ k (Whole.read S M) < η) →
      |σ true (Whole.read S M) + σ false (Whole.read S M)| ≤ C * η) : WeighsForRank U (σ true) ρ k Good v cell u a ε (1 + 2 * C) t := by
  intro j good S B e le r r0 h
  obtain ⟨ν, -, bound⟩ := h.le
  have re := mul_pos r0 (pos.trans_le le)
  have sign := bound σ (cond · (v j) (-v j)) rank (by simpa using pos.le) fun g m M k e i => (has j good S h.built ν g m M k e i).1
  have regular (n o) := bound (fun _ => ρ n) (fun _ => 0) (fun _ => flaws n o) (by simpa using pos.le) (fun g m M k e i _ => (has j good S h.built ν g m M k e i).2 n o) true
  refine ⟨?_, fun n o => (regular n (sub o)).trans_eq (by rw [zero_add])⟩
  have sum : |σ true (S.reading.mod E.terms B) + σ false (S.reading.mod E.terms B)| ≤ _ :=
    cancel S h.built (E.terms.lift B) (E.terms.good_row ⟨h.fits.finite.subset Set.subset_union_left, fun _ m => h.fits.row (.inl m)⟩) (Set.forall_mem_image.2 h.src)
      (2 * (r * e)) (by positivity) fun n o => (regular n o).trans_lt (by linarith only [re])
  have x := sign true; have y := sign false
  simp only [cond, abs_le] at x y sum ⊢
  constructor <;> linarith only [x, y, sum.1, sum.2]

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
