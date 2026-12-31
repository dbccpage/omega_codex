import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.ScaledHyperplanePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.ActionOnRoots
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.CoordinateIndependence


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_family_atEveryPrime (he : L0.EmbeddingStatement p) (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hne : fs_NE (p := p)) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤)
    {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {g0 : Fin (M'.d + 1) → T.KK} (hg0 : ∀ l, g0 l ∈ T.M M'.V)
    {g : Fin (M.d + 1) → T.KK} (hold : ∀ j, g0 (s.ι j) = g j) (hgne : g ≠ 0) {io : T.KK →+* z.G.CC}
    (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T z.G io) (hz : ∑ j, z.G.θ j * io (g j) = 0) {v : X.F} (hfix : ∀ j, LN.lnAAtEveryPrime T hE v (g j) = g j) :
    ∃ io' : ℕ → (T.KK →+* z'.G.CC), (∀ N, IsEmbeddingOverAlgClosure₃AtEveryPrime T z'.G (io' N)) ∧
      (∀ᶠ N in (hyperfilter ℕ : Filter ℕ),
        ∑ l, z'.G.θ l * io' N (algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g0 l) = 0) ∧
      ∀ a ∈ T.M M'.V, Tendsto (fun N => io' N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T hE v a)))) := by
  classical
  let _ := gaussFieldAlgebraOverPadicAlgCl z'.G
  have hV : IsOpen (M'.V : Set X.F) := M'.ex.1
  obtain ⟨hfd, hgal, -⟩ := hg X A T M'.V hV
  let ρ : T.M M'.V →+* z'.G.CC :=
    s.φ.comp (io.comp ((LN.lnAAtEveryPrime T hE v).toRingHom.comp (algebraMap (T.M M'.V) T.KK)))
  have hc : ∀ c, ρ (algebraMap (Qb p) (T.M M'.V) c) = algebraMap (Qb p) z'.G.CC c := fun c => by
    show s.φ (io (LN.lnAAtEveryPrime T hE v (algebraMap (Qb p) T.KK c))) = z'.G.io (algebraMap (Qb p) ℂ_[p] c)
    rw [LN.lineAction_algebraMap_atEveryPrime, hio c, s.mapCompEmbedding]
  let φ0 : T.M M'.V →ₐ[Qb p] z'.G.CC := { ρ with commutes' := hc }
  have hJ : ∀ j, j ∈ Finset.univ.map s.ι ↔ j ∈ Set.range s.ι := fun j => by simp
  let g0' : Fin (M'.d + 1) → T.M M'.V := fun l => ⟨g0 l, hg0 l⟩
  have hφ0 : ∀ l, φ0 (g0' l) = s.φ (io (LN.lnAAtEveryPrime T hE v (g0 l))) := fun l => rfl
  obtain ⟨φ, h1, h2⟩ := hne (T.M M'.V) z'.G.CC (M'.d + 1) g0' z'.G.θ (Finset.univ.map s.ι) φ0
    (fun N => (p : Qb p) ^ N) (scaledLatticeFactor p (Set.range s.ι)) (hyperfilter ℕ) (algebraicIndependent_theta_over_algClosure z'.G)
    (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hgne
      exact ⟨s.ι i, by simp, fun e => hi (by rw [← hold]; exact congrArg Subtype.val e)⟩)
    (by
      rw [Finset.sum_map]
      calc ∑ i, z'.G.θ (s.ι i) * φ0 (g0' (s.ι i)) = s.φ (∑ i, z.G.θ i * io (g i)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, s.φ_θ, hφ0, hold, hfix]
        _ = 0 := by rw [hz, map_zero])
    (fun h0 j hj => by
      have hjc : (Finset.univ.map s.ι)ᶜ = Finset.univ.filter (fun l => l ∉ Set.range s.ι) := by
        ext l
        simp
      have h3 := coeff_eq_zero_of_not_mem_range_atEveryPrime he s (fun l => io (LN.lnAAtEveryPrime T hE v (g0 l))) (by rw [← hjc]; exact h0) j
        (by rw [hjc] at hj; simpa using hj)
      exact Subtype.ext ((map_eq_zero (LN.lnAAtEveryPrime T hE v)).mp ((map_eq_zero io).mp h3)))
    (fun N => ⟨pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), fun j =>
      ⟨fun hj => if_pos ((hJ j).mp hj), fun hj => if_neg fun h => hj ((hJ j).mpr h)⟩⟩)
    (by
      simp only [map_pow, map_natCast, norm_pow, z'.G.norm_p]
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_).mono_left Nat.hyperfilter_le_atTop
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hext : ∀ N, ∃ j : T.KK →+* z'.G.CC, ∀ a : T.M M'.V, j a = φ N a := by
    intro N
    let _ : Algebra (T.M M'.V) z'.G.CC := (φ N).toRingHom.toAlgebra
    let j : T.KK →ₐ[T.M M'.V] z'.G.CC := IsAlgClosed.lift
    exact ⟨j, fun a => j.commutes a⟩
  choose j hj using hext
  refine ⟨j, fun N c => (hj N (algebraMap (Qb p) (T.M M'.V) c)).trans ((φ N).commutes c), h1.mono fun N hN => ?_,
    fun a ha => (h2 ⟨a, ha⟩).congr' (Eventually.of_forall fun N => (hj N ⟨a, ha⟩).symm)⟩
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hN
  congr 1
  refine Eq.trans ?_ (hj N (scaledLatticeFactor p (Set.range s.ι) N l • g0' l))
  congr 1
  exact (Algebra.smul_def _ _).symm

end

end AbsoluteGrothendieck.W83.FirstPointClasses
