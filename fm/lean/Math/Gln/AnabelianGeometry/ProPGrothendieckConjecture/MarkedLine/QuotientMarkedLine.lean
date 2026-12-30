import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TowerAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.RestrictionToConstants

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
variable {p : ℕ} {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {n m : ℕ} {x : Fin n → Q}
  {k κ : Type} [Field k] [Field κ] [Algebra k κ] {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a) {q : Q →* G} {ι : Fin m → Fin n}
theorem comap_valuation_sub_lt_one_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω} (V : ValuationSubring Ω) (z : M) (c : K) :
    (V.comap (algebraMap M Ω)).valuation (z - algebraMap K M c) < 1 ↔ V.valuation (z - algebraMap K Ω c) < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, Subtype.ext_iff]; rfl
theorem ker_comp_le_maxProPUnramifiedKernel [CharZero k] [T2Space Q] (K : ∀ N : Subgroup Q, N.Normal → IsClosed (N : Set Q) → (∀ i ∉ Set.range ι, x i ∈ N) → q.ker ≤ N) :
    (q.comp T.h).ker ≤ MaxProPUnramifiedKernel T.M {W | ∃ i, W.valuation (T.z - algebraMap k T.M ((a ∘ ι) i)) < 1} p := by
  refine le_sInf ?_
  rintro U ⟨u0, u1, u2, u3⟩ s o
  have := compactSpace_Ge T.M
  have hk : T.h.ker ≤ U := T.hk.trans_le (sInf_le ⟨u0, u1, u2, fun V v o => u3 V v fun ⟨i, h⟩ => o ⟨_, h⟩⟩)
  rw [← Subgroup.comap_map_eq_self hk]
  refine K _ (u0.map _ T.hs) ((U.isClosed_of_isOpen u1).isCompact.image T.hc).isClosed (fun i n => ?_) o
  obtain ⟨V, s, a, b, c, d, -⟩ := T.can i
  exact ⟨s, u3 V a (fun ⟨j, h⟩ => n ⟨j, T.inj (HasValueAtPlace₄.uniq a ((comap_valuation_sub_lt_one_iff V _ _).1 h) b)⟩) s c, d⟩
theorem maxProPUnramifiedKernel_le_ker_comp [Fact p.Prime] [CharZero k] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (ru : CompatibleRootsOfUnityExist₃) (ti : KummerCharactersInertiaOnLine) (pp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (qc : Continuous q) (P : ∀ i ∉ Set.range ι, ∀ t w, IsPadicPower₅ p (x i) t w → q w = 1) :
    MaxProPUnramifiedKernel T.M {W | ∃ i, W.valuation (T.z - algebraMap k T.M ((a ∘ ι) i)) < 1} p ≤ (q.comp T.h).ker := fun s o => by
  have : CharZero T.Ω := charZero_of_injective_algebraMap (algebraMap k _).injective
  have ep := T.ep.map T.θ.toRingHom
  obtain ⟨t1, -, t2⟩ := ti p k _ T.M T.z _ T.gen T.tr ep
  by_contra z
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q (T.h s))) (Ne.symm z)
  refine hU (Subgroup.mem_sInf.1 o ((U.toSubgroup.comap q).comap T.h) ⟨inferInstance, U.isOpen.preimage (qc.comp T.hc), (pp (U.toOpenSubgroup.comap q qc)).imp fun e h =>
    (Subgroup.index_comap_of_surjective _ T.hs).trans h, fun V v w s i => ?_⟩) rfl
  suffices q (T.h s) = 1 from show q (T.h s) ∈ U.toSubgroup from this ▸ one_mem _
  by_cases h : ∃ j, V.valuation (T.z - algebraMap k _ (a j)) < 1
  · obtain ⟨j, h⟩ := h
    obtain ⟨W, t, w1, w2, w3, w4, w5⟩ := T.can j
    obtain ⟨c1, -, c2⟩ := (t2 _ (isAlgebraic_algebraMap (a j))).2 W w1 w2
    obtain ⟨g, hg⟩ := c1 V v h
    obtain ⟨l, -, hl, -⟩ := t1 (T.z - algebraMap k _ (a j)) (fun e => T.tr (by rw [show T.z = algebraMap k _ (a j) from Subtype.ext (sub_eq_zero.1 e)]; exact isAlgebraic_algebraMap _))
      fun s => s.1.commutes (T.z - algebraMap k _ (a j))
    have := c2 Q pp _ T.hc t (g⁻¹ * s * g) _ w3 (fun y m => (ac_lt g.1.toRingEquiv hg _).1 (by simpa using i _ ((hg y).2 m)))
      (fun m r e => by rw [((ru p _).2 _ ep).1]; exact w5 m r e) ((hl _ _).2 rfl)
    rw [w4] at this
    simpa [mul_assoc, inv_mul_eq_one] using P j (by rintro ⟨j, rfl⟩; exact w ⟨j, (comap_valuation_sub_lt_one_iff V _ _).2 h⟩) _ _ this
  · rw [show T.h s = 1 from T.hk.ge (Subgroup.mem_sInf.2 fun U ⟨_, _, _, u⟩ => u V v (fun ⟨j, o⟩ => h ⟨j, (comap_valuation_sub_lt_one_iff V _ _).1 o⟩) s i), map_one]
theorem exists_quotient_marked_line [TopologicalSpace G] (qc : Continuous q) (qs : Function.Surjective q) (hι : Function.Injective ι) (hk : (q.comp T.h).ker = MaxProPUnramifiedKernel T.M {W | ∃ i, W.valuation (T.z - algebraMap k T.M ((a ∘ ι) i)) < 1} p) :
    ∃ S : MarkedPuncturedLine p (fun i => q (x (ι i))) ζ (a ∘ ι), ∀ σ d, S.IsGaloisActionOnMarkedLine σ d → ∃ c, T.IsGaloisActionOnMarkedLine σ c ∧ d ∘ q = q ∘ c := by
  have A : ∀ (s : T.Ω ≃ₐ[T.M] T.Ω) (d : G → G), (∀ u v : Ge T.M, v.1 = s * u.1 * s⁻¹ → q (T.h v) = d (q (T.h u))) →
      ∃ c : Q → Q, (∀ u v : Ge T.M, v.1 = s * u.1 * s⁻¹ → T.h v = c (T.h u)) ∧ d ∘ q = q ∘ c := fun s d s2 => by
    obtain ⟨c, hc⟩ := exists_monoidHom_conj_on_geometric_quotient T.M T.h T.hs (by rw [T.hk]; exact normal_map_Nu _ _ _) s
    refine ⟨c, hc, funext (T.hs.forall.2 fun u => ?_)⟩
    let v : Ge T.M := ⟨_, (Ge_normal₃ T.M).conj_mem _ u.2 s⟩
    exact (s2 u v rfl).symm.trans (congrArg q (hc u v rfl))
  exact ⟨⟨T.Ω, T.M, T.z, T.θ, q.comp T.h, T.ep, T.inj.comp hι, T.gen, T.tr, qc.comp T.hc, qs.comp T.hs, hk, fun i => (T.can (ι i)).imp fun V h => h.imp fun s h =>
    ⟨h.1, h.2.1, h.2.2.1, congrArg q h.2.2.2.1, h.2.2.2.2⟩⟩, fun σ d h => h.elim fun s h => (A s d h.2).imp fun c o => ⟨⟨s, h.1, o.1⟩, o.2⟩⟩
end ProPGrothendieck.MarkedLine
