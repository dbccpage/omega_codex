import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.DistinctCosetClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.ScaledHyperplanePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.ParentClass


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_pt_atEveryPrime (h : InAtEveryPrime p) (hne : fs_NE (p := p)) (T : PreAtEveryPrime A) (hE : T.E = ⊤) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    {g0 : Fin (M'.d + 1) → T.KK} (hg0 : ∀ l, g0 l ∈ T.M M'.V) {g : Fin (M.d + 1) → T.KK}
    (hold : ∀ j, g0 (s.ι j) = g j) (hgne : g ≠ 0) {io : T.KK →+* z.G.CC} (hio : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io)
    {g' : ℕ → Fin (M'.d + 1) → T.KK}
    (hgsc : ∀ N l, g' N l = algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g0 l)
    {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)} (hd : ∀ N, DatAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) B U)
    (hl : z.Level) {μ0 C : ℝ} (h0 : 0 < μ0)
    (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.scale N).Fine μ C)
    {x : z.G.CC} (hlone : ∀ κ, z.Cl κ → z.HasBlockPointAt κ (fun j => io (g j)) → Eqv z.β x κ)
    {v : X.F} (hfix : ∀ j, LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE v (g j) = g j) :
    ∃ (io' : ℕ → (T.KK →+* z'.G.CC)) (x' : ℕ → z'.G.CC) (q' : ℕ → (z'.G.De → X.F)),
      (∀ a ∈ T.M M'.V, Tendsto (fun N => io' N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE v a))))) ∧
      ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) (io' N) ∧
        IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U (io' N) (x' N) (q' N) ∧
        ∀ x'', (s.pt N).Cl x'' → (s.pt N).HasBlockPointAt x'' (fun l => io' N (g' N l)) → (s.scale N).Par x'' x := by
  obtain ⟨io', hov, hz, hlim⟩ := fs_family_atEveryPrime h.emb h.w.gal hne T.toPre0AtEveryPrime hE s hg0 hold hgne hio.1 hio.2 hfix
  have hZr : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) (io' N) :=
    hz.mono fun N hN => ⟨hov N, by
      have e := funext (hgsc N)
      rw [e]
      exact hN⟩
  have hC3 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ (xx : z'.G.CC) (qq : z'.G.De → X.F),
      IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U (io' N) xx qq := hZr.mono fun N hN => by
    obtain ⟨xx, qq, hc⟩ := hyperplanePointGivesClass_holds₄_atEveryPrime p h.w X A T M' (s.pt N) (g' N) B U (io' N) (hd N).2.1 (hd N).2.2.1
      (hd N).2.2.2.1 (hd N).2.2.2.2.1 (hd N).2.2.2.2.2 hN.1 hN.2
    exact ⟨xx, qq, hc⟩
  obtain ⟨x', hx'⟩ := Filter.Eventually.choice (β := z'.G.CC) hC3
  obtain ⟨q', hq'⟩ := Filter.Eventually.choice (β := z'.G.De → X.F) hx'
  have hy0 : (fun j => io (g j)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hgne
    intro h1
    exact hj (by simpa using congrFun h1 j)
  have hy : ∀ j, Tendsto (fun N => io' N (g' N (s.ι j))) (hyperfilter ℕ) (𝓝 (s.φ (io (g j)))) := fun j => by
    have e : ∀ N, g' N (s.ι j) = g j := fun N => by
      rw [hgsc, ← hold j]
      unfold scaledLatticeFactor
      rw [if_pos ⟨j, rfl⟩, map_one, one_mul]
    simp only [e]
    have := hlim (g j) (by rw [← hold j]; exact hg0 _)
    rwa [hfix] at this
  have hpar := fs_par_atEveryPrime h.w.cl s hl h0 (hyperfilter ℕ) hF hy0 hlone (fun N l => io' N (g' N l)) hy
  refine ⟨io', x', q', hlim, ?_⟩
  filter_upwards [hZr, hq', hpar] with N a1 a2 a3
  exact ⟨a1, a2, a3⟩

theorem classes_near_distinct_cosets_ne_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (hE : T.E = ⊤) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    {g' : ℕ → Fin (M'.d + 1) → T.KK} {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)}
    (hdis : ∀ N (io io' : T.KK →+* z'.G.CC) (x x' : z'.G.CC) (q q' : z'.G.De → X.F),
      IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) io → IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) io' → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U io x q →
      IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U io' x' q' → Eqv (s.pt N).β x x' → ∀ a ∈ T.M M'.V, io' a = io a)
    {io : T.KK →+* z.G.CC} {v v' : X.F} {i i' : ℕ → (T.KK →+* z'.G.CC)} {x x' : ℕ → z'.G.CC}
    {q q' : ℕ → (z'.G.De → X.F)}
    (h1 : ∀ a ∈ T.M M'.V, Tendsto (fun N => i N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE v a)))))
    (h2 : ∀ a ∈ T.M M'.V, Tendsto (fun N => i' N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE v' a)))))
    (hc : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) (i N) ∧
      IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) (i' N) ∧ IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U (i N) (x N) (q N) ∧
      IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U (i' N) (x' N) (q' N)) (hvv : v⁻¹ * v' ∉ M'.V) :
    ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ¬ Eqv (s.pt N).β (x N) (x' N) := by
  by_contra hA
  have hA' : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), Eqv (s.pt N).β (x N) (x' N) := by
    by_contra h'
    exact hA (Ultrafilter.eventually_not.mpr h')
  have he : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ T.M M'.V, i' N a = i N (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE 1 a) :=
    (hA'.and hc).mono fun N hN a ha => by
      rw [map_one]
      exact hdis N _ _ _ _ _ _ hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2 hN.1 a ha
  have := fs_lim_atEveryPrime h.w.gal T.toPre0AtEveryPrime hE s M.V.one_mem h2 h1 he
  rw [mul_one] at this
  exact hvv this

end

end AbsoluteGrothendieck.W83.FirstPointClasses
