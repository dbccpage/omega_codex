import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.InnerKernel.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.InnerKernel.NormalLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.InnerKernel.Eigenvalues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Module Matrix Multiplicative ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
theorem eventually_eq_one_of_tangentCone_eq_bot {p : ℕ} [Fact p.Prime] {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* M}
    (c : Continuous ρ) (D : Subgroup G) [CompactSpace D] (z : tangentConeSubmodule p (ρ.comp D.subtype) = ⊥) : ∀ᶠ e : D in 𝓝 1, ρ e = 1 :=
  (eventually_sub_one_mem_of_tangentCone_le (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) ⊥ fun A h => by rw [(Submodule.mem_bot ℚ_[p]).1 (z.le h)]; exact zero_mem _).mono fun e h =>
    sub_eq_zero.1 (NonUnitalAlgebra.mem_bot.1 h)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} {U : Subgroup Y.Q} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} {φ : Fin n → Y.Q → ℚ_[p]}
  (ki : Function.Injective Z.κ) (cu : IsOpenCharacteristicSubgroup U) (an : HomologyTrivialStabilizer p (D.map Z.κ) U ≤ U.map MulAut.conj) (ho : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l ↔ ∃ x, lgF φ x = l)
  (ac : ∀ e (x : _ → ℂ_[p]), lgF φ (bc (ρ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e ∧ (HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) = lg (Z.κ e) (lgF φ x)))
include ki cu an ho ac
theorem mem_inner_range_of_eq_one {e} (m : e ∈ D) (h : ρ e = 1) : e ∈ Z.j.range := by
  have mem : Z.κ e ∈ HomologyTrivialStabilizer p (D.map Z.κ) U := Subgroup.mem_inf.2 ⟨⟨e, m, rfl⟩, Subgroup.subset_closure ⟨H.apply_mem_iff_of_cr cu ((k_con Z).comp (.prodMk_right e)), fun l o => by
    obtain ⟨x, rfl⟩ := (ho l).1 o
    exact (ac e x).1.symm.trans (congrArg (lgF φ) (by
      rw [show ρ e⁻¹ = 1 from ρ.ker.inv_mem h]
      exact (congrArg (· *ᵥ x) (Matrix.map_one _ (map_zero _) (map_one _))).trans (one_mulVec x)))⟩⟩
  obtain ⟨u, -, t⟩ := an mem
  exact ⟨u, ki ((k_j Z u).trans t)⟩
theorem false_of_central_eigenvector (fx : NormalSubgroupNodeGivesNode) (zp : PadicPowersOfAutomorphisms) (ae : A.CyclicClassFiniteOrbit) (d : IsClosed (D : Set Z.E)) (into : ∀ (E : Type) [TopologicalSpace E] (k : E → Z.E), (∀ x, Continuous fun e => Z.κ (k e) x) → Continuous k)
    (rp : F.IsVirtuallyOuterModule ρ) {σ : Z.E} {q : ℤ_[p]ˣ} (mo : IsInfiniteNodeFree (D.map Z.κ)) (sm : ∀ e ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (hs : HasMultiplier₂ (Z.κ σ) q) (iq : ¬ IsOfFinOrder q) (ns : ∀ e ∈ D, σ * e * σ⁻¹ ∈ D)
    {A} (aG : A ∈ gmU ρ D) (a0 : A ≠ 0) (wc : ∀ B ∈ gmU ρ D, A * B = B * A) {m : ℕ} {c : ℤ} (c0 : c ≠ 0) (hA : ρ (σ ^ m) * A * ρ (σ ^ m)⁻¹ = (((q ^ c : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • A) : False := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 d.isCompact
  have jD : Z.j.range ≤ D := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨e, o, t⟩ := mo.1.1 ⟨y, rfl⟩
    rwa [← ki (t.trans (k_j Z y).symm)]
  obtain ⟨x, xD, tor, lim, nr⟩ : ∃ x ∈ D, (∀ N : ℕ, N ≠ 0 → ρ x ^ N ≠ 1) ∧ (∀ c' : ℕ → ℕ, Tendsto (fun i => (c' i : ℚ_[p])) atTop (𝓝 (((q ^ c : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) →
      Tendsto (fun i => ρ x ^ c' i) atTop (𝓝 (ρ (σ ^ m * x * (σ ^ m)⁻¹)))) ∧ ∀ᶠ e : D in 𝓝 1, ρ e * ρ x = ρ x * ρ e :=
    exists_small_element_central_eigenvector (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) rp.1 D aG a0 wc hA
  obtain ⟨τ, t1, tc⟩ := zp p Y _ mo.1 ⟨Z.κ x, x, xD, rfl⟩ (sm x xD)
  choose t tD ht using fun z => Subgroup.mem_map.1 (τ z).2
  have ct : Continuous t := into _ t fun y => by simp only [ht]; exact tc.comp (.prodMk_left y)
  obtain ⟨cc, rfl⟩ : ∃ T : Multiplicative ℤ_[p] →* Z.E, ⇑T = t := ⟨.mk' t fun a b => ki (by rw [map_mul, ht, ht, ht, map_mul]; rfl), rfl⟩
  have c1 : cc (ofAdd 1) = x := ki ((ht _).trans (congrArg Subtype.val t1))
  have pw : ∀ i : ℕ, ρ (cc (ofAdd (i : ℤ_[p]))) = ρ x ^ i := fun i => by rw [← nsmul_one i, ofAdd_nsmul, map_pow, map_pow, c1]
  have nsm : ∀ i : ℕ, ∀ e ∈ D, σ ^ i * e * (σ ^ i)⁻¹ ∈ D := fun i => by
    induction i with
    | zero => intro e o; simpa using o
    | succ i h => intro e o; have := ns _ (h e o); rwa [show σ * (σ ^ i * e * (σ ^ i)⁻¹) * σ⁻¹ = σ ^ (i + 1) * e * (σ ^ (i + 1))⁻¹ by rw [pow_succ']; group] at this
  obtain ⟨a, ha, ta⟩ := mem_closure_iff_seq_limit.1 (PadicInt.denseRange_natCast (p := p) ((q ^ c : ℤ_[p]ˣ) : ℤ_[p]))
  choose c' hc' using ha
  have e1 : ρ (cc (ofAdd ((q ^ c : ℤ_[p]ˣ) : ℤ_[p]))) = ρ (σ ^ m * x * (σ ^ m)⁻¹) := tendsto_nhds_unique ((((rp.1.comp ct).comp continuous_ofAdd).tendsto _).comp ta)
    ((lim c' (((continuous_subtype_val.tendsto _).comp ta).congr fun i => by
      show ((a i : ℤ_[p]) : ℚ_[p]) = _
      rw [← hc' i, PadicInt.coe_natCast])).congr fun i => by rw [← pw, hc' i]; rfl)
  have kn := fun {e} => mem_inner_range_of_eq_one ki cu an ho ac (e := e)
  obtain ⟨y, hy⟩ := kn (mul_mem (nsm m x xD) (inv_mem (tD (ofAdd ((q ^ c : ℤ_[p]ˣ) : ℤ_[p]))))) (by rw [map_mul, ← e1, ← map_mul, mul_inv_cancel, map_one])
  have inf : ∀ N : ℕ, N ≠ 0 → Z.κ (cc (ofAdd 1)) ^ N ∉ In Y := by
    rintro N n0 ⟨g, hg⟩
    obtain ⟨V, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 rp.2.2)
    have := V.isNormal'
    have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    refine tor (N * V.toSubgroup.index) (mul_ne_zero n0 Subgroup.index_ne_zero_of_finite) ?_
    rw [pow_mul, ← map_pow, ← c1, ← ki ((k_j Z g).trans (hg.trans (map_pow Z.κ _ N).symm)), ← map_pow, ← map_pow]
    exact (interior_subset (w (V.toSubgroup.pow_index_mem g)) :)
  obtain ⟨x₀, x1, n₀, n0, h⟩ := ae p Y (Z.κ.comp cc) (Z.κ σ ^ m) (q ^ c) (q ^ m) ⟨(k_con Z).comp (ct.prodMap continuous_id), SO.C.hasMultiplier_pow hs m, fun o => iq (by
      obtain ⟨i, i0, e⟩ := isOfFinOrder_iff_zpow_eq_one.1 o
      exact isOfFinOrder_iff_zpow_eq_one.2 ⟨c * i, mul_ne_zero c0 i0, by rw [_root_.zpow_mul, e]⟩), ⟨y, (k_j Z y).symm.trans (by rw [hy, ← c1]; simp)⟩, inf⟩
  obtain ⟨g, hg⟩ := h _ (.inr rfl)
  refine no_normal_line fx Z ki d jD mo cc ct tD inf x1 n0 hg (nr.mono fun e he z => ?_)
  have cz : ∀ z : ℤ_[p], ρ e * ρ (cc (ofAdd z)) = ρ (cc (ofAdd z)) * ρ e := fun z => PadicInt.denseRange_natCast.induction_on z
    (isClosed_eq (continuous_const.mul ((rp.1.comp ct).comp continuous_ofAdd)) (((rp.1.comp ct).comp continuous_ofAdd).mul continuous_const)) fun i => by
      rw [pw]; exact (Commute.pow_right he i)
  refine kn (mul_mem (mul_mem (mul_mem e.2 (tD z)) (inv_mem e.2)) (inv_mem (tD z))) ?_
  rw [map_mul, map_mul, map_mul, show ρ e * ρ (cc z) = ρ (cc z) * ρ e from cz z.toAdd, mul_assoc (ρ (cc z)), ← map_mul ρ e.1, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
omit cu an ho ac in
theorem auxiliary_main_reduction (bw : UnipotentSubgroupWeights) (fx : NormalSubgroupNodeGivesNode) (zp : PadicPowersOfAutomorphisms) (ae : A.CyclicClassFiniteOrbit) (cu : IsOpenCharacteristicSubgroup U) (an : HomologyTrivialStabilizer p (D.map Z.κ) U ≤ U.map MulAut.conj) (d : IsClosed (D : Set Z.E))
    (into : ∀ (E : Type) [TopologicalSpace E] (k : E → Z.E), (∀ x, Continuous fun e => Z.κ (k e) x) → Continuous k) (σ : Z.E) {q : ℤ_[p]ˣ} (mo : IsInfiniteNodeFree (D.map Z.κ)) (ju : LongLogWordsVanish (Y := Y) (D.map Z.κ))
    (sm : ∀ e ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (hs : HasMultiplier₂ (Z.κ σ) q) (iq : ¬ IsOfFinOrder q) (nD : ∀ e ∈ D, σ * e * σ⁻¹ ∈ D) (ns : Z.κ σ ∈ Subgroup.normalizer ((D.map Z.κ : Subgroup _) : Set (MulAut Y.Q)))
    (fl : PowerKeptOnFlags (D.map Z.κ) (Z.κ σ)) : False := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 d.isCompact
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) cu
  obtain ⟨r, b⟩ := exists_longWordSpan_eq_bot (G := D.map Z.κ) li ho ac sm (fun e m => ⟨e, m, rfl⟩) (ju U cu)
  have g0 : gmU ρ D ≠ ⊥ := fun z => relIndex_ne_zero_of_eventually_mem D Z.j.range ((eventually_eq_one_of_tangentCone_eq_bot (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) rp.1 D z).mono fun e h => mem_inner_range_of_eq_one ki cu an ho ac e.2 h)
    (Subgroup.relIndex_eq_zero_of_le_left (K := (In Y).comap Z.κ) (by rintro _ ⟨y, rfl⟩; exact ⟨y, (k_j Z y).symm⟩) (by rw [Subgroup.relIndex_comap]; exact mo.2.1))
  obtain ⟨W, w0, wg, ws, wc⟩ : ∃ W : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]), W ≠ ⊥ ∧ W ≤ gmU ρ D ∧ (∀ A ∈ W, ρ σ * A * ρ σ⁻¹ ∈ W) ∧ ∀ A ∈ W, ∀ B ∈ gmU ρ D, A * B = B * A :=
    exists_stable_central_submodule_key (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) rp.1 D nD b g0
  obtain ⟨m, c, -, c0, A, aW, a0, hA⟩ := node_free_subgroup_eigenvalue bw d σ mo ju sm hs iq ns fl cu rp li ho ac b W w0 wg ws
  exact false_of_central_eigenvector ki cu an ho ac fx zp ae d into rp mo sm hs iq nD (wg aW) a0 (wc A aW) c0 hA
omit ki cu an ho ac in
theorem inner_layer_finite_order_of (au : S.CompactAutomorphismMultiplier) (bw : UnipotentSubgroupWeights) (fx : NormalSubgroupNodeGivesNode) (zp : PadicPowersOfAutomorphisms) (ae : A.CyclicClassFiniteOrbit) : InnerLayerFiniteOrderMultiplier := by
  intro p _ Y G s q _ mo ju hG _ hs ns fl _ ⟨U, cu, an⟩
  by_contra iq
  obtain ⟨-, C, _, _, _, L, J, -, -, li, lift, LJ, cJ, -, -, into, iJ, -⟩ := au p Y
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  obtain ⟨σ, rfl⟩ := lift s hs.1
  obtain ⟨D, rfl⟩ : ∃ D : Subgroup C, G = D.map L := ⟨G.comap L, (Subgroup.map_comap_eq_self fun k m => lift k (hG k m).1.1).symm⟩
  have d : IsClosed (D : Set C) := by
    obtain ⟨-, E, _, _, _, _, κ, kc, eq⟩ := mo.1
    choose t ht using fun e => lift (κ e) (kc.comp (.prodMk_right e))
    have ct : Continuous t := into _ t fun y => by simp only [ht]; exact kc.comp (.prodMk_left y)
    convert (isCompact_range ct).isClosed using 1
    refine Set.ext fun e => ⟨fun m => ?_, ?_⟩
    · obtain ⟨e', h⟩ := eq.le ⟨e, m, rfl⟩
      exact ⟨e', li ((ht e').trans h)⟩
    · rintro ⟨e', rfl⟩
      obtain ⟨x, m, h⟩ := eq.ge ⟨e', rfl⟩
      rwa [← li (h.trans (ht e').symm)]
  exact auxiliary_main_reduction (Z := { E := C, j := J, κ := L, pr := 1, con := ⟨cJ, iJ, continuous_const⟩, inn := fun e q => ⟨JL e q, rfl⟩ }) li bw fx zp ae cu an d into σ mo ju (fun e m => (hG _ ⟨e, m, rfl⟩).1) hs iq
    (fun e m => by
      obtain ⟨x, o, h⟩ := (ns (L e)).1 ⟨e, m, rfl⟩
      rwa [← show x = σ * e * σ⁻¹ from li (by rw [h]; simp)]) ns fl
end ProPGrothendieck.SO.A.U
