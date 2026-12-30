import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

theorem exists_eq_sum_of_mem_forms_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hf : M.IsFull) (hz : z.Alg A)
    {g' : Fin (M.d + 1) → T.KK} (hg' : OmZAtEveryPrime T.toPre0AtEveryPrime z g') {g : T.KK} (hg : g ∈ T.Frm M.V) :
    ∃ a : Fin (M.d + 1) → Qb p, g = ∑ j, algebraMap (Qb p) T.KK (a j) * g' j := by
  obtain ⟨w, hw, h1⟩ := hg
  obtain ⟨a, ha⟩ := (hsp X A M z hz).2 w hw (Or.inl hf)
  exact ⟨a, characterDifferential_unique_atEveryPrime h.gal h.om T M.ex.1 hw h1 (characterDifferential_congr_atEveryPrime _
    (characterDifferential_sum_atEveryPrime h.gal h.om T M.ex.1 (hsp X A M z hz).1 hg' a Finset.univ).2 fun v hv => (ha v hv).symm)⟩

theorem pullback_form_mul_theta_eq_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : z.Alg A)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F}
    (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L)
    (j : Fin (M.d + 1)) (k : Fin n) :
    G.frm (z.c j) (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io (g j) * D k (io T.x) := by
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  have h1 := ((((h.om X A T M.V M.ex.1).1 _ ((hsp X A M z hz).1 j)).2 _ (hg j)).1 _ (z.c j) M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

theorem embeddings_agree_of_form_eq_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (hfl : FiniteSetInFiniteExtension p) (T : PreAtEveryPrime A) (hf : M.IsFull) {n : ℕ} (G : GaussField₂ p n)
    {io io' : T.KK →+* G.CC} {q q' : G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) (hq' : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io' q')
    (he : G.hy (fun δ => M.ab (q δ)) = G.hy fun δ => M.ab (q' δ)) : ∀ a ∈ T.CoverFunctionField M.V, io a = io' a := by
  classical
  obtain ⟨z, hz⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.1 A hf
  choose g hg using fun l => exists_characterDifferential_atEveryPrime h.gal h.om T M.ex.1 ((hsp X A M z hz).1 l)
  obtain ⟨L, x0, F, hL, D, h1, hD, -, h2⟩ := hfl n G {io T.x, io' T.x} fun s hs => by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hq.2.2.1
    · rw [Finset.mem_singleton.mp hs]; exact hq'.2.2.1
  have hx := h1 (io T.x) (by simp)
  have hx' := h1 (io' T.x) (by simp)
  obtain ⟨k, hk⟩ := h2 _ hx hq.2.1
  have h3 : ∀ j, io (g j) * D k (io T.x) = io' (g j) * D k (io' T.x) := fun j => by
    rw [← pullback_form_mul_theta_eq_atEveryPrime h hsp T z hz hg G hq hL hD hx, ← pullback_form_mul_theta_eq_atEveryPrime h hsp T z hz hg G hq' hL hD hx', he]
  have h4 : ∀ a ∈ T.Frm M.V, io a * D k (io T.x) = io' a * D k (io' T.x) := fun a ha => by
    obtain ⟨b, rfl⟩ := exists_eq_sum_of_mem_forms_atEveryPrime h hsp T z hf hz hg ha
    simp only [map_sum, map_mul, Finset.sum_mul, hq.1 _, hq'.1 _, mul_assoc, h3]
  have h5 : T.CoverFunctionField M.V ≤ (RingHom.eqLocusField io io').toIntermediateField fun s => (hq.1 s).trans (hq'.1 s).symm := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change io (a / b) = io' (a / b)
    by_cases hb0 : b = 0
    · simp [hb0]
    have h6 : io b * D k (io T.x) ≠ 0 := mul_ne_zero ((map_ne_zero io).mpr hb0) hk
    have h7 : D k (io' T.x) ≠ 0 := right_ne_zero_of_mul (h4 b hb ▸ h6)
    rw [map_div₀, map_div₀, ← mul_div_mul_right _ _ hk, h4 a ha, h4 b hb, mul_div_mul_right _ _ h7]
  exact fun a ha => h5 ha

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem genusZeroFullTowerDegreeBound_of_sections_atEveryPrime (h : InAtEveryPrime p) (h3 : HyperplanePointGivesBlockAtEveryPrime p) (hge : GeneratorsOpenStabiliserAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (hrk : RankFormulaAtEveryPrime p)
    (hfl : FiniteSetInFiniteExtension p) (h91 : CofinalFunctionFieldAtEveryPrime p)
    (hn : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], HyperplaneSectionPullback (Qb p) M ∧ OrbitCountBound (Qb p) M) :
    GenusZeroFullTowerDegreeAtEveryPrime p := by
  classical
  intro X A T _ hg0 hT m g hli hfr _
  have hn3 : 3 ≤ X.n := by
    have := X.hyp.2.1.2.1
    omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) g = 0 := by simp [FunctionFieldAdelesRiemannRoch.sysDeg, iInf, Set.range_eq_empty, Int.csInf_empty]
    omega
  obtain ⟨V, hV, -, -, hKY⟩ := h91 X A T hT ⊤ isOpen_univ
  obtain ⟨M, rfl, hf⟩ := (h.ex.2.2.2 X).1 V hV
  obtain ⟨z, hz⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.1 A hf
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V hV).1
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V hV).2.1
  have hw := (hsp X A M z hz).1
  choose g' hg' using fun l => exists_characterDifferential_atEveryPrime h.gal h.om T hV (hw l)
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g' l, characterDifferential_mem_atEveryPrime h.gal h.om T hV (hw l) (hg' l)⟩
  obtain ⟨m', f, hfi, hfs⟩ : ∃ (m : ℕ) (f : Fin m → T.M M.V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g0)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g0)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g0))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hle : T.M ⊤ ≤ T.M M.V := fun a ha d hd => ha d ⟨hd.1, trivial⟩
  have hsum : ∀ i, ∃ a : Fin (M.d + 1) → Qb p, (g i : T.KK) = ∑ j, algebraMap (Qb p) T.KK (a j) * g' j := fun i => by
    obtain ⟨w, h1, h2⟩ := hfr i
    obtain ⟨h4, h5⟩ := characterDifferential_restrict_atEveryPrime h.gal h.om T isOpen_univ h1 h2 hV le_top
    exact exists_eq_sum_of_mem_forms_atEveryPrime h hsp T z hf hz hg' ⟨w, h4, h5⟩
  have hmem : ∀ i, IntermediateField.inclusion hle (g i) ∈ Submodule.span (Qb p) (Set.range f) := fun i => by
    obtain ⟨a, ha⟩ := hsum i
    have : IntermediateField.inclusion hle (g i) = ∑ j, a j • g0 j := Subtype.ext (by
      rw [IntermediateField.coe_inclusion, ha, IntermediateField.coe_sum]
      exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm)
    rw [hfs, this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hne : g' ≠ 0 := fun h0 => by
    obtain ⟨a, ha⟩ := hsum ⟨0, hm⟩
    exact hli.ne_zero ⟨0, hm⟩ (Subtype.ext (by simpa [h0] using ha))
  have hm' : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with rfl | h1
    · refine (hne (funext fun l => ?_)).elim
      have h1 : g0 l ∈ Submodule.span (Qb p) (Set.range f) := hfs ▸ Submodule.subset_span ⟨l, rfl⟩
      have h2 : g0 l = 0 := by simpa using h1
      exact congrArg Subtype.val h2
    · exact h1
  have hmono := (hn (T.M ⊤)).1 (T.M M.V) (IntermediateField.inclusion hle) m m' g f hm hli hfi hmem
  obtain ⟨hfin, hcard, -⟩ := (hn (T.M M.V)).2 z.G.CC _ m' g0 z.G.θ f (algebraicIndependent_theta_over_algClosure z.G) hfi hm' hfs
  have hrank := (h.gal X A T.toPre0AtEveryPrime ⊤ isOpen_univ).2.2.2.1 M.V hV le_top
  have hD : T.D = ⊤ := by rw [Pre0AtEveryPrime.D, hT.1, Subgroup.comap_top]
  rw [hD, top_inf_eq, top_inf_eq, Subgroup.relIndex_top_right] at hrank
  obtain ⟨B, U1, -, hB⟩ := hge X A T.toPre0AtEveryPrime M.V ∅ hV (by simp)
  obtain ⟨U2, hU2, -⟩ := (h.cl X M z).2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ U2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter hU2.1
  obtain ⟨XX, hXX⟩ := (h.cl X M z).2.2.2.1
  have hS := (h.cl X M z).2.2.2.2.1 XX hXX
  have hcls : ∀ φ : T.M M.V →ₐ[Qb p] z.G.CC, ∃ (x : z.G.CC) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F),
      φ ∈ HyperplanePointSet (Qb p) g0 z.G.θ → x ∈ XX ∧ (∀ a : T.M M.V, io a = φ a) ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
        z.eta x = - z.G.hy fun δ => M.ab (q δ) := fun φ => by
    letI : Algebra (T.M M.V) z.G.CC := (φ : T.M M.V →+* z.G.CC).toAlgebra
    let j : T.KK →ₐ[T.M M.V] z.G.CC := IsAlgClosed.lift
    have hj : ∀ a : T.M M.V, (j : T.KK →+* z.G.CC) a = φ a := fun a => j.commutes a
    by_cases hφ : φ ∈ HyperplanePointSet (Qb p) g0 z.G.θ
    · obtain ⟨x, q, a1, a2, a3, -⟩ := h3 X A T M z g' B _ j hz hg' hne (gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left)
        (grp_of_le_of_isOpen_atEveryPrime z hU2 hUo inf_le_right) (fun s => (hj (algebraMap (Qb p) (T.M M.V) s)).trans (φ.commutes s))
        (Eq.trans (Finset.sum_congr rfl fun l _ => congrArg (z.G.θ l * ·) (hj (g0 l))) hφ)
      obtain ⟨x0, b1, b2⟩ := hXX.2.2 x a1
      exact ⟨x0, j, q, fun _ => ⟨b1, hj, a2, (((h.cl X M z).2.2.2.2.2.2.1 x0).2.2.2.1 x b2).2.symm.trans a3⟩⟩
    · exact ⟨0, j, fun _ => 1, fun h0 => (hφ h0).elim⟩
  choose xx io q hx using hcls
  have hle2 : (HyperplanePointSet (Qb p) g0 z.G.θ).ncard ≤ (XX : Set z.G.CC).ncard := by
    refine Set.ncard_le_ncard_of_injOn xx (fun φ hφ => (hx φ hφ).1) (fun φ hφ ψ hψ he => ?_) XX.finite_toSet
    obtain ⟨-, a1, a2, a3⟩ := hx φ hφ
    obtain ⟨-, b1, b2, b3⟩ := hx ψ hψ
    refine AlgHom.ext fun a => ?_
    rw [← a1, ← b1]
    exact embeddings_agree_of_form_eq_atEveryPrime h hsp hfl T hf z.G a2 b2 (neg_injective (a3.symm.trans (he ▸ b3))) a ((hKY a).mp a.2)
  rw [Set.ncard_coe_finset] at hle2
  have hle3 : XX.card ≤ ∑ x ∈ XX, z.m x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => hXX.1 x hx
  have hR := hrk X M
  rw [hg0] at hR
  have hpos : 0 < Module.finrank (RatFunc (Qb p)) (T.M ⊤) := Module.finrank_pos
  have hpos2 : 0 < Module.finrank (RatFunc (Qb p)) (T.M M.V) := Module.finrank_pos
  have hi : 0 < M.V.index := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hrank; omega
  rw [hrank, ← hcard, Nat.cast_mul, mul_comm (M.V.index : ℤ), mul_assoc] at hmono
  have h5 := le_of_mul_le_mul_left hmono (by exact_mod_cast hpos)
  have h6 : ((HyperplanePointSet (Qb p) g0 z.G.θ).ncard : ℤ) + 2 * M.V.index ≤ M.V.index * X.n := by
    have : (HyperplanePointSet (Qb p) g0 z.G.θ).ncard + 2 * M.V.index ≤ M.V.index * X.n := by
      simp only [mul_zero, zero_add] at hR
      omega
    exact_mod_cast this
  refine le_of_mul_le_mul_left (a := (M.V.index : ℤ)) ?_ (by exact_mod_cast hi)
  rw [mul_add]
  linarith

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
