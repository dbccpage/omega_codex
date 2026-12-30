import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionLimitTower Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [hp : Fact p.Prime] {Q Ω : Type} [Group Q] [TopologicalSpace Q] [Field Ω] [Algebra (PadicAlgCl p) Ω] {M : IntermediateField (PadicAlgCl p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Q}
theorem m1_ne (b : IsHyperbolicCurveProGroup p {p} {{1}} M C h) : ¬ A.G1 M := fun g => by
  obtain ⟨x, y, n⟩ := b.2.2.2.2.1
  refine n (Subgroup.mem_sInf.2 fun N hN => Subgroup.mem_sInf.1 ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.1).ge (g.2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))) N
    ⟨hN.1, hN.2.1, hN.2.2.1, fun V v _ s i => Subgroup.mem_sInf.1 (b.2.2.2.1.le ?_) N hN⟩)
  exact (Set.mem_singleton_iff.1 (b.2.2.2.2.2.ge ⟨V, v, rfl⟩)).le ⟨s, i, rfl⟩
theorem m1_g [Pf Q] [IsAlgClosed Ω] {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (b : IsHyperbolicCurveProGroup p {p} (CuspGroups₄ S) M C h) (f : A.G1 M) : g = 1 := by
  have := b.1.2.2.2.1
  have := compactSpace_Ge M
  obtain _ | _ | g := g
  · refine (f.1 ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.1).symm.trans (top_unique fun u _ => Subgroup.mem_sInf.2 fun N hN => ?_))).elim
    have := hN.1
    have : DiscreteTopology (Ge M ⧸ N) := QuotientGroup.discreteTopology hN.2.1
    obtain ⟨t, ht, o⟩ := as_lift h (QuotientGroup.mk' N) b.2.1 b.2.2.1 QuotientGroup.continuous_mk fun δ e =>
      (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (b.2.2.2.1.le e) N ⟨hN.1, hN.2.1, hN.2.2.1, fun V v _ => hN.2.2.2 V v id⟩)
    have c1 : ∀ i, t (S.c i (ofAdd 1)) = 1 := fun i => by
      obtain ⟨V, v, e⟩ := b.2.2.2.2.2.le (.inr ⟨i, 1, rfl⟩)
      obtain ⟨u, i, e⟩ := e.le ⟨ofAdd 1, rfl⟩
      simpa using (congrArg t e).symm.trans ((o u).trans ((QuotientGroup.eq_one_iff _).2 (hN.2.2.2 V v id u i)))
    exact (QuotientGroup.eq_one_iff _).1 ((o u).symm.trans (CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S t.ker ((isClosed_discrete {1}).preimage ht) (·.elim0) (·.elim0) c1 _))
  · rfl
  obtain ⟨x, y, n⟩ := b.2.2.2.2.1
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.1] at n
  refine (n (Subgroup.mem_sInf.2 fun N ⟨_, _, ⟨e, he⟩, _⟩ => ?_)).elim
  have : Finite (Ge M ⧸ N) := Nat.finite_of_card_ne_zero (he.trans_ne (pow_ne_zero _ hp.1.ne_zero))
  obtain ⟨t, ⟨t0, t1, -, t2⟩, -⟩ := S.univ (Ge M ⧸ N) (.of_card he) (fun i => if i = 0 then x else y) (fun _ => 1) (fun _ => 1) (by simp [CuspidalExtension.rel])
  obtain ⟨r, er⟩ := b.2.2.1 (S.a 0)
  obtain ⟨s, es⟩ := b.2.2.1 (S.a 1)
  have : t (h (r * s * r⁻¹ * s⁻¹)) = 1 := by
    refine Subgroup.mem_sInf.1 (f.2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top r) (Subgroup.mem_top s))) (t.comp h).ker ⟨inferInstance, (t0 {1}).preimage b.2.1, exists_eq_pow_of_dvd_prime_pow (e := e) hp.1 ?_, fun V v _ u i => ?_⟩
    · rw [Subgroup.index_ker]
      exact (Subgroup.card_subgroup_dvd_card _).trans he.dvd
    obtain e | ⟨k, q, e⟩ := b.2.2.2.2.2.ge ⟨V, v, rfl⟩
    · exact (congrArg t (e.le ⟨u, i, rfl⟩)).trans t.map_one
    obtain ⟨a, e⟩ := e.le ⟨u, i, rfl⟩
    exact show h u ∈ t.ker from e ▸ t.normal_ker.conj_mem _ (padicLine_mem_closed_of_generator_mem _ _ (t0.isClosed_fiber 1) (t2 k) a) q
  simp only [map_mul, map_inv, er, es, t1, if_true, one_ne_zero, if_false] at this
  exact (QuotientGroup.eq_one_iff _).1 this
omit hp in
theorem m1_of (gx : OpenCurveMarkedExtension) (gm : CurveTowers.T.GenusOneMotivicLemma) : M1 := fun q hq h2 H => gm q hq h2 fun p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π a b c d e f lo n pq g w => by
  have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension j π a b c e
  have : Pf Q := {}
  have : Pf E := {}
  obtain ⟨k, l, X, o, ej, eπ, rfl⟩ := gx p K κ Q E ⟨j, a⟩ ⟨π, c⟩ 𝓘 hp b d e w fun o => m1_ne (o ▸ mc) g
  refine H p k l K κ Q E X hp o pq (m1_g X.S mc g) ?_
  rw [ej, eπ]
  exact w
end ProPGrothendieck.MotivicMarkedExtensions
