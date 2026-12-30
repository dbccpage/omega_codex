import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.EdgeTwist
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Frames

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier Filter
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
def Kv (p : ℕ) [Fact p.Prime] {F E : Type} [Group F] [Group E] [TopologicalSpace E] (κ : E →* MulAut F) (Γ : Subgroup E) : Prop := ∀ D ≤ Γ, IsClosed (D : Set E) → (∀ᶠ e in nhds 1, e ∈ Γ → e ∈ D) → ∀ φ : E → ℤ_[p], ContinuousOn φ D →
  (∀ d ∈ D, ∀ d' ∈ D, φ (d * d') = φ d + φ d') → (∀ d ∈ D, κ d ∈ (conj : F →* _).range → φ d = 0) → (∀ᶠ e in nhds 1, ∀ d ∈ D, e * d * e⁻¹ ∈ D ∧ φ (e * d * e⁻¹) = φ d) → ∀ d ∈ D, φ d = 0
theorem twistVanishing_of (ce : GraphCentralizerStatement) {𝒜 : Fr} (k0 : K0 𝒜) (kv : ForallFramesInClass 𝒜 fun p _ _ _ _ _ _ _ _ _ κ Γ => Kv p κ Γ) : TV' 𝒜 := by
  intro p _ F _ _ _ _ _ _ k n g G x p2 pr hG hR E _ _ _ _ _ j κ Γ ar ev inf
  obtain ⟨cj, ij, hκ, nG, cΓ, -⟩ := k0 p F E j κ Γ p2 ar
  replace kv := kv p F E j κ Γ p2 ar
  have cκ : Continuous fun z : E × F => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  obtain ⟨t0, t⟩ := edgeTwist_mul_conj ce p F k n g G x p2 pr hG hR
  have ck : ∀ e, Continuous (κ e) := fun e => cκ.comp (.prodMk_right e)
  let X := ⨅ v, (innerOnSubgroup (G.D v)).comap κ
  have mX : ∀ e, e ∈ X ↔ ∀ v, κ e ∈ innerOnSubgroup (G.D v) := fun e => Subgroup.mem_iInf
  have cX : IsClosed (↑(Γ ⊓ X) : Set E) := cΓ.inter (show IsClosed (X : Set E) by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun v => isClosed_comap_of_continuous_action cκ _)
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 cΓ.isCompact
  have := (X.subgroupOf Γ).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ (g := 1) (((continuous_subtype_val.tendsto 1).eventually ev).mono fun e h => (mX _).2 (h.2 e.2)))
  refine (X.subgroupOf Γ).index_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd (((Subgroup.relIndex_comap ..).trans inf).symm.dvd.trans (Subgroup.index_dvd_of_le fun d m => t0 _ (ck _) ((mX _).1 m) fun e => ?_)))
  obtain ⟨ε, cε, a, b⟩ := t e
  choose! φ hφ using fun d m => a (κ d) ((mX d).1 m)
  have z : φ d = 1 := kv _ inf_le_left cX (ev.mono fun y w m => ⟨m, (mX _).2 (w.2 m)⟩) (fun d => (φ d).toAdd) (continuousOn_iff_continuous_restrict.2 (continuous_iff_isClosed.2 fun C c => by
      have u : ∀ y, Continuous fun z : (↑(Γ ⊓ X) : Set E) × ℤ_[p] × F => κ z.1 y := fun y => cκ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
      have u' : Continuous fun z : (↑(Γ ⊓ X) : Set E) × ℤ_[p] × F => ε (ofAdd z.2.1) := cε.comp continuous_snd.fst
      convert isClosedMap_fst_of_compactSpace _ ((c.preimage continuous_snd.fst).inter ((isClosed_biInter fun d (_ : d ∈ (G.D (G.vt e) : Set F)) => isClosed_eq (u d) (g := fun z => z.2.2 * d * z.2.2⁻¹) (by fun_prop)).inter
        (isClosed_biInter fun d (_ : d ∈ (G.D (G.vo e) : Set F)) => isClosed_eq (u (G.t e * d * (G.t e)⁻¹)) (g := fun z => z.2.2 * ε (ofAdd z.2.1) * G.t e * d * (z.2.2 * ε (ofAdd z.2.1) * G.t e)⁻¹) (by fun_prop)))) using 1
      exact Set.ext fun y => ⟨fun o => (hφ y y.2.2).elim fun a w => ⟨(y, _, a), ⟨o, Set.mem_iInter₂.2 w.1, Set.mem_iInter₂.2 w.2⟩, rfl⟩, by
        rintro ⟨y, ⟨o, i, l⟩, rfl⟩; exact Set.mem_of_eq_of_mem (s := C) (y := y.2.1) (x := (φ y.1).toAdd) ((b _ _ (hφ _ y.1.2.2)).1 (ofAdd y.2.1) ⟨_, Set.mem_iInter₂.1 i, Set.mem_iInter₂.1 l⟩) o⟩))
    (fun d m d' m' => ((b _ _ (hφ _ (X.mul_mem m.2 m'.2))).1 _ (map_mul κ d d' ▸ (b _ _ (hφ d m.2)).2.1 _ _ (hφ d' m'.2))).trans (mul_comm ..)) (fun d m ⟨q, w⟩ => (b _ _ (hφ d m.2)).1 1 (w ▸ ⟨q, fun _ _ => rfl, by simp [mul_assoc]⟩)) (ev.mono fun y w d m => by
      have : y * d * y⁻¹ ∈ X := (mX _).2 fun v => by
        obtain ⟨f, f1, -⟩ := keeps_flags_vertex_conjugators hG.1 w.1
        obtain ⟨r, r1⟩ := (mX _).1 m.2 v
        refine ⟨(κ (y * d * y⁻¹) (f v))⁻¹ * κ y r * f v, fun c i => ?_⟩
        have := congrArg (fun x => (κ (y * d * y⁻¹) (f v))⁻¹ * κ y x * κ (y * d * y⁻¹) (f v)) (r1 ((κ y)⁻¹ (f v * c * (f v)⁻¹)) ((f1 v _).2 (by simpa [mul_assoc] using i)))
        simpa [mul_assoc] using this
      exact ⟨⟨nG.1 d m.1 y, this⟩, (b _ _ (hφ _ this)).1 _ (by rw [map_mul, map_mul, map_inv]; exact (b _ _ (hφ d m.2)).2.2 _ (ck y) w.1)⟩) d ⟨d.2, m⟩
  simpa [z] using hφ d m
end ProPGrothendieck.SO.W
