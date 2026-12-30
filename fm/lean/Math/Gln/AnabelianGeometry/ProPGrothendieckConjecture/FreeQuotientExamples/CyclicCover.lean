import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem not_mem_adjoin_prime_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {y : Ω} {q : ℕ} (h : q.Prime) (n : Transcendental K (y ^ q)) : y ∉ K⟮y ^ q⟯ := fun m => by
  obtain ⟨z, e⟩ := (RatFunc.algEquivOfTranscendental _ n).surjective ⟨y, m⟩
  have : z ^ q = RatFunc.X := (RatFunc.algEquivOfTranscendental _ n).injective (Subtype.ext (by rw [map_pow, e, RatFunc.algEquivOfTranscendental_X]; rfl))
  classical
  have := congrArg (fun x => WithZero.log (RatFunc.inftyValuation K x)) this
  simp only [map_pow, RatFunc.inftyValuation.X, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at this
  exact h.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨_, this.symm⟩)
theorem exists_cyclic_cover_free_quotient (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (K : Type) [Field K] [CharZero K] (s : IsSubPadic p K) : ∃ (Ω Q : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L M : IntermediateField K Ω)
    (C : Set _) (D : Set _) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (y : Fin r → Q) (h : Ge L →* Q) (i : Ge M →* Q), M < L ∧ Cv L C ∧ Cv M D ∧
      (∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin r → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ y = ξ) ∧ IsStableUnramifiedProPQuotient L C p h ∧ IsStableUnramifiedProPQuotient M D p i ∧ i.ker = MaxProPUnramifiedKernel M D p ∧
      ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s := by
  obtain ⟨Ω, _, _, t, _, b⟩ := mvX K 1
  obtain ⟨q, l, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have d : Algebra.trdeg K Ω = 1 := by simpa using b.cardinalMk_eq_trdeg.symm
  have n := b.1.transcendental 0
  generalize t 0 = y at n
  have m := n.pow hq.pos
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K _) n).2
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K _) m).2
  obtain ⟨D, Q, _, _, _, _, x, i, cv, f, qt, k⟩ := punctured_line_free_quotient p r m (emb p _ K s).1
  have le : K⟮y ^ q⟯ ≤ K⟮y⟯ := adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self K y) q)
  obtain ⟨ρ, r1, -, r0, r3, r4⟩ := klR (C := D) (fun _ => .rfl) (inclusion le : _ →+* K⟮y⟯) fun _ => rfl
  obtain ⟨c1, c2, c3, c4, -⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental y n
  obtain ⟨H, o, w⟩ := klO (L := K⟮y ^ q⟯) c1
  obtain ⟨_, -, pp⟩ := compact_totallyDisconnected_proP_of_qt _ qt
  have := compactSpace_Ge K⟮y ^ q⟯
  refine ⟨Ω, Q, _, _, ‹_›, _, _, _, D, _, _, ‹_›, ‹_›, x, i.comp ρ, i, le.lt_of_not_ge fun u => not_mem_adjoin_prime_pow hq m (u (mem_adjoin_simple_self K y)), ⟨c1, c2, c3, c4, klF le c1 cv.2.2.2.2⟩, cv, f,
    ⟨qt.1.comp r1, qt.2.1.forall.2 fun g => ?_, fun g u => qt.2.2.1 (by rw [klP] at u ⊢; exact klA ρ r1 r3.ge u), normal_map_comap_geometric le ρ r0 _ qt.2.2.2⟩, qt, k,
    fun s t e => congrArg i (Subtype.ext (AlgEquiv.ext fun z => (e z).trans (r0 s z).symm))⟩
  have u : IsOpen ((i.comp ρ).range : Set Q) := Subgroup.isOpen_mono (H₁ := (H.subgroupOf _).map i) (by rintro _ ⟨g, a, rfl⟩; exact (r4 g (w _ a)).imp fun _ => congrArg i)
    ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (qt.1.isClosedMap.isQuotientMap qt.1 qt.2.1)).isOpenMap _ (o.preimage continuous_subtype_val))
  have := Subgroup.quotient_finite_of_isOpen _ u
  have := (i.comp ρ).range.finiteIndex_of_finite_quotient
  obtain ⟨e, v⟩ := pp _ (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ u))) inferInstance
  have y0 : y ≠ 0 := fun z => n (z ▸ isAlgebraic_zero)
  have z : (g.1 y / y) ^ q = 1 := by rw [div_pow, ← map_pow, show g.1 (y ^ q) = y ^ q from g.1.commutes (AdjoinSimple.gen K _), div_self (pow_ne_zero q y0)]
  have j : ∀ n : ℕ, (g ^ n).1 y = (g.1 y / y) ^ n * y := fun n => n.rec (by simp) fun n a => by
    rw [pow_succ', Subgroup.coe_mul, AlgEquiv.mul_apply, a, map_mul, map_pow, (mem_Ge_iff_fixes_algebraic _ _).1 g.2 _ (.of_pow hq.pos (z ▸ isAlgebraic_one)), pow_succ, mul_assoc, div_mul_cancel₀ _ y0]
  have a : i g ^ q ∈ (i.comp ρ).range := (r4 (g ^ q) (adjoin_simple_le_iff.2 ((j q).trans (by rw [z, one_mul]; rfl)) : _ ≤ (RingHom.eqLocusField (g ^ q).1.toRingEquiv.toRingHom
    (.id Ω)).toIntermediateField ((g ^ q).1.restrictScalars K).commutes)).imp fun _ e => (congrArg i e).trans (map_pow ..)
  obtain ⟨c, d, e⟩ := Nat.isCoprime_iff_coprime.2 (((Nat.coprime_primes hq hp.1).2 (Nat.ne_of_gt l)).pow_right e)
  have := mul_mem (zpow_mem a c) (zpow_mem (Subgroup.normalCore_le _ (v ▸ Subgroup.pow_index_mem _ (i g))) d)
  rwa [← zpow_natCast (i g), ← zpow_natCast (i g), ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ c, mul_comm _ d, e, zpow_one] at this
end ProPGrothendieck
