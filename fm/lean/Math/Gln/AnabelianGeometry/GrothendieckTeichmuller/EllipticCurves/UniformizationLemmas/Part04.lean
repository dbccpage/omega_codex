import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.UniformizationLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem isT_move {I : Type} {A : Set I} {a a' : M I} {g p : G (M I)} (h : IsClusterTwist A a' g)
    (hp : p ∈ P a a') : IsClusterTwist A a (p⁻¹ * g * p) := by
  obtain ⟨b, γ, hγ, t, ht, rfl⟩ := h
  exact ⟨b, γ, hγ, p⁻¹ * t, P.mul (P.inv hp) ht, by group⟩

private theorem small {Q : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q ε) :
    ∃ ε, (0 < ε ∧ ε ≤ 1 / 2) ∧ Q ε :=
  ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 / 2 from
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)).and h).exists

private theorem isClosed_graphTransportClause (e : El) {K J Y : Type} [Finite K] [Finite J] [TopologicalSpace Y]
    (a : RationalFamilyMaps K J) (z : RationalTupleSpace a.ρ) (T : G (MM (Option K))) (δ : G (M (Option K))) (δ' : G (M J))
    (f : C(Y, M (Option K))) (l : C(Y, M J)) :
    IsClosed {r : G Y | GraphTransportClause e a z T δ (profinitePathMap f r) δ' (profinitePathMap l r)} := by
  have hG : IsCompact (e.FibreMapGraph _ (a.ψ z)) := by
    have : ((ProfiniteFundamentalGroup (fb0 z.1.2 none) : Subgroup _) : Set _) = P (fb0 z.1.2 none) (fb0 z.1.2 none) :=
      Set.ext fun _ => mem_Pi
    unfold El.FibreMapGraph El.w
    rw [this]
    exact (P.compact _ _).image (((profinitePathMap _).continuous.comp (profinitePathMap _).continuous).prodMk
      ((profinitePathMap _).continuous.comp (profinitePathMap _).continuous))
  have hC : IsClosed {q : G (MM (Option K)) × G (MM J) | q.1 * T = T * q.1} :=
    isClosed_eq (continuous_fst.mul continuous_const) (continuous_const.mul continuous_fst)
  have hF : Continuous fun q : G (MM (Option K)) × G (MM J) =>
      (δ * profinitePathMap (fg .inr) q.1 * δ⁻¹, δ' * profinitePathMap (fg .inr) q.2 * δ'⁻¹) :=
    ((continuous_const.mul ((profinitePathMap _).continuous.comp continuous_fst)).mul continuous_const).prodMk
      ((continuous_const.mul ((profinitePathMap _).continuous.comp continuous_snd)).mul continuous_const)
  have h := (((hG.inter_right hC).image hF).isClosed).preimage
    ((profinitePathMap f).continuous.prodMk (profinitePathMap l).continuous)
  convert h using 1
  ext r
  constructor
  · rintro ⟨q, h1, h2, h3, h4⟩
    exact ⟨q, ⟨h1, h2⟩, Prod.ext h3 h4⟩
  · rintro ⟨q, ⟨h1, h2⟩, h3⟩
    exact ⟨q, h1, h2, congrArg Prod.fst h3, congrArg Prod.snd h3⟩

theorem ks2_of : kS2 := by
  intro sa sh sb sd sc se e K J _ _ _ a z φ δ δ' l x hφ hz h1 h2 hδ hδ' hl hx
  have hw : IsDiagonalPoint (1 / 2) z.1.1 := ⟨h1, h2⟩
  obtain ⟨t, T, ht, hT, htT⟩ := sh e _ hw
  have key : ∀ p t', t' = p * t * p⁻¹ →
      e.w (profinitePathMap φ t) = (e.w (profinitePathMap φ p))⁻¹ * e.w (profinitePathMap φ t') * e.w (profinitePathMap φ p) := by
    rintro p _ rfl
    simp only [El.w, map_mul, map_inv]
    group
  refine ⟨t, (sa _ (by norm_num) le_rfl _ _ hw ht).1, ⟨T, hT, htT⟩, ?_, fun r hr => ?_⟩
  · obtain ⟨ε, ⟨h0, hε⟩, hb⟩ := small (sb e _ a.ρ φ hφ)
    obtain ⟨-, w', t', p, hw', ht', -, hp, -, hc⟩ := sa ε h0 hε _ _ hw ht
    rw [key p t' hc, hz]
    exact isT_move (hb w' t' hw' ht') (P.map _ (P.map φ hp))
  · refine P.ind (isClosed_graphTransportClause e a z _ δ δ' (inc _) l) (fun b => ?_) (mem_Pi.1 hr)
    obtain ⟨σ, hσ, hη, hcj⟩ := se e K J a φ hφ
    have hzs : σ z.1.1 = z := Subtype.ext (by rw [hσ, ← hz])
    obtain ⟨ε, ⟨h0, hε⟩, hc⟩ := small (sc e K J a φ l x b hφ hl hx)
    obtain ⟨-, w', t', p, hw', ht', hrd, hp, -, hcn⟩ := sa ε h0 hε _ _ hw ht
    obtain ⟨d, hd, rfl⟩ := sd e _ a.ρ φ ε p δ hφ h0 hε hrd hδ
    obtain ⟨d', hd', rfl⟩ := sd e _ a.η _ ε p δ' hη h0 hε hrd hδ'
    obtain ⟨q, hq, q1, q2, q3⟩ := hc (σ w') t' d d' (by rw [hσ]) (by rw [hσ]; exact hw') ht' hd hd'
    have := hcj _ _ p hp q hq
    rw [hzs] at this
    refine ⟨_, this, ?_, ?_, ?_⟩
    · rw [key p t' hcn]
      have := q1.conj (e.w (profinitePathMap φ p))⁻¹
      rw [inv_inv] at this
      exact this
    · rw [← q2]
      simp only [El.pr, Prod.fst_mul, Prod.fst_inv, map_mul, map_inv]
      group
    · rw [← q3]
      simp only [El.pr, Prod.snd_mul, Prod.snd_inv, map_mul, map_inv]
      group

end PadicSections.GrothendieckTeichmullerTheory.R
