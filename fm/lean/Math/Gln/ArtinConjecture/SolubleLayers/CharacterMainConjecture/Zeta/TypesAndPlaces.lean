import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Field
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP

namespace ArtinSoluble.C
open Z Zeta NumberField
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {G : Subgroup GQ} (F : IntermediateField ℚ Qb) [NumberField F]

private theorem norm_lt_one_iff {K X : Type} [Field K] [NumberField K] [NormedField X] (j : K →+* X) (v : Pl K)
    (h : ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ ‖j (algebraMap _ K a)‖ < 1) (x : K) : ‖j x‖ < 1 ↔ v.valuation K x < 1 := by
  have le : ∀ a : 𝓞 K, ‖j (algebraMap _ K a)‖ ≤ 1 := fun a => not_lt.1 fun lt => by
    obtain ⟨b, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖j (algebraMap _ K b)‖) lt
    exact ((div_lt_iff₀ (by simpa)).1 hk).not_gt (by simpa using (h _).1 (v.asIdeal.mul_mem_left (a ^ k) m))
  obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  have d1 := (le d).antisymm (not_lt.1 ((h d).not.1 d.2))
  have d2 := (v.valuation_eq_one_iff_notMem (K := K)).2 d.2
  rcases e with e | e <;> have e1 := congrArg (‖j ·‖) e <;> have e2 := congrArg (v.valuation K) e <;>
    simp only [map_mul, norm_mul, d1, d2, mul_one] at e1 e2
  · rw [e1, e2, ← h]; exact (v.valuation_lt_one_iff_mem n).symm
  · exact iff_of_false (e1.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (le n))).not_gt
      (e2.ge.trans (mul_le_of_le_one_right' (v.valuation_le_one n))).not_gt

theorem Zeta.exists_field (h : IsOpen (G : Set GQ)) : ∃ (F : IntermediateField ℚ Qb) (_ : NumberField F), grp F = G := by
  obtain ⟨N, _, e⟩ := GQ.exists_field h
  exact ⟨N, {}, e⟩

theorem Zeta.place_surjective_of_field : Function.Surjective (pl F) := fun v => by
  obtain ⟨Q, h, e⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AlgebraicIntegers₃) v.asIdeal
  exact ⟨⟨Q, h⟩, IsDedekindDomain.HeightOneSpectrum.ext e.over.symm⟩

theorem Zeta.place_eq_iff_exists_smul {v w : QPlace} : pl F v = pl F w ↔ ∃ g ∈ grp F, g • v = w := by
  constructor
  · intro e
    let _ : TopologicalSpace AlgebraicIntegers₃ := ⊥
    have : DiscreteTopology AlgebraicIntegers₃ := ⟨rfl⟩
    have : CompactSpace (grp F) := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed F).isCompact
    have : ContinuousSMul GQ AlgebraicIntegers₃ := ⟨continuous_prod_of_discrete_right.2 fun x => (GQ.isLocallyConstant_smul x).continuous⟩
    have : SMulCommClass (grp F) (𝓞 F) AlgebraicIntegers₃ := ⟨fun g a x => by
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul']; exact congrArg (· * _) (RingOfIntegers.ext (g.2 a.1))⟩
    have : Algebra.IsInvariant (𝓞 F) AlgebraicIntegers₃ (grp F) := ⟨fun x h =>
      ⟨⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup F).le fun g => congrArg Subtype.val (h g)⟩,
        (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Qb).injective).1 x.2⟩, rfl⟩⟩
    obtain ⟨g, h⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F) (G := grp F) v.ideal w.ideal congr(($e).asIdeal)
    exact ⟨g, g.2, QPlace.ext h.symm⟩
  · rintro ⟨g, hg, rfl⟩
    ext x
    have : g • algebraMap _ AlgebraicIntegers₃ x = algebraMap _ AlgebraicIntegers₃ x := RingOfIntegers.ext (hg x.1)
    exact (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := v.ideal) (x := algebraMap _ AlgebraicIntegers₃ x)).symm.trans (by rw [this]; rfl)

theorem Zeta.norm_emb_lt_one (g : GQ) (x : F) : ‖B.ι (emb F g x)‖ < 1 ↔ (pl F (B.inducedPlace g)).valuation F x < 1 := by
  obtain ⟨_, e, h⟩ := (B.placesOf_eq {g}).ge ⟨g, rfl, rfl⟩
  exact norm_lt_one_iff (B.ι.comp (emb F g)) _ (fun a => e ▸ h (algebraMap _ _ a)) x

theorem Zeta.finite_place_image {S : Set QPlace} (h : (QPlace.char '' S).Finite) : (pl F '' S).Finite := by
  refine (h.biUnion fun l m => Ideal.finite_factors (I := Ideal.span {(l : 𝓞 F)}) ?_).subset ?_
  · obtain ⟨v, -, rfl⟩ := m
    simpa using v.char_prime.ne_zero
  · rintro _ ⟨v, m, rfl⟩
    exact Set.mem_biUnion ⟨v, m, rfl⟩ (Ideal.dvd_span_singleton.2 (by simpa [pl] using v.char_mem))

theorem Zeta.norm_emb_le_iff (g : GQ) (x y : F) : ‖B.ι (emb F g x)‖ ≤ ‖B.ι (emb F g y)‖ ↔
    (pl F (B.inducedPlace g)).valuation F x ≤ (pl F (B.inducedPlace g)).valuation F y := by
  rcases eq_or_ne x 0 with rfl | n
  · simp
  have := (norm_emb_lt_one (B := B) F g (y / x)).not
  simp only [map_div₀, norm_div, not_lt] at this
  rwa [one_le_div₀ (by simpa), one_le_div₀ (by simpa [zero_lt_iff])] at this

theorem Zeta.conj_conj (g : GQ) : Qb.conj * (Qb.conj * g) = g := AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])

theorem Zeta.conj_mem_E (B : Base p) (g : GQ) : Qb.conj * g ∈ B.E ↔ g ∉ B.E := by
  simpa [B.imaginary] using Subgroup.mul_mem_iff_of_index_two B.index (a := Qb.conj) (b := g)

omit [NumberField F] in
theorem Zeta.emb_eq_iff {g h : GQ} : emb F g = emb F h ↔ g⁻¹ * h ∈ grp F :=
  RingHom.ext_iff.trans (forall_congr' fun _ => Qb.toC.injective.eq_iff.trans (eq_comm.trans g.symm_apply_eq.symm))

theorem Zeta.emb_onto : Function.Surjective (emb F) := by
  have i : Function.Injective fun g : GQ ⧸ grp F => emb F g.out := fun a b e => by
    simpa using QuotientGroup.eq.2 ((emb_eq_iff F).1 e)
  refine .of_comp (g := Quotient.out) (i.bijective_of_nat_card_le ?_).2
  rw [Nat.card_eq_fintype_card, Embeddings.card]
  exact (IntermediateField.finrank_eq_fixingSubgroup_index Qb F).le

namespace Typ
theorem good_katz (B : Base p) (star : Bool) : (katz B star).Good := by
  refine ⟨le_rfl, fun g => ?_, fun v h => v.I_le_D.trans (B.split v h), fun g h m => iff_congr (mul_mem_cancel_right (H := B.E) m) .rfl,
    fun g => ?_, fun _ _ _ => rfl, fun _ => B.Ω_ne⟩
  · show _ ∈ B.E.toSubgroup
    simp only [Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff]; tauto
  · cases star <;> simp [katz, Base.type, conj_mem_E]

theorem mixed_katz (B : Base p) (star : Bool) : (katz B star).mixed = ∅ := by
  rw [mixed, conn, B.placesOf_eq, B.placesOf_eq, Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨⟨g, hg, rfl⟩, h, n, e⟩
  obtain ⟨s, rfl⟩ := (B.inducedPlace_eq_iff _ _).1 e
  exact n (((good_katz B star).mul_mem _ _ (B.split _ (B.char_inducedPlace g) ((B.mem_D_inducedPlace g).2 ⟨s, rfl⟩))).2 hg)

theorem good_flip (F : Flip B) {τ : GQ} (h : F.Induces τ) : (flip F τ).Good := by
  have hτ : τ ∈ B.E := by
    obtain ⟨g, hg, e⟩ := h
    have e' := F.v_mem
    simp only [B.placesOf_eq, Set.image_singleton, Set.mem_singleton_iff] at e e'
    rw [e', ← inv_inv g, ← B.inducedPlace_mul] at e
    obtain ⟨s, rfl⟩ := (B.inducedPlace_eq_iff _ _).1 e.symm
    exact mul_mem (mul_mem F.τ₀_mem (F.le_E (inv_mem hg))) (B.split _ (B.char_inducedPlace _) ((B.mem_D_inducedPlace _).2 ⟨s, rfl⟩))
  refine ⟨F.le_E, F.cm, F.unr, fun g h (m : h ∈ F.k) => ?_, fun g => ?_,
    fun g _ m => congrArg (F.Ω τ) (QuotientGroup.mk_mul_of_mem g m), fun _ => F.Ω_ne _ _⟩
  · simp [flip, Flip.type, Flip.embeddingsOver₂, Base.type, ← mul_assoc, mul_mem_cancel_right m, mul_mem_cancel_right (F.le_E m)]
  · have a : ∀ g, τ⁻¹ * g ∈ F.k → g ∈ B.E := fun g m => (mul_mem_cancel_left (inv_mem hτ)).1 (F.le_E m)
    have b : Qb.conj⁻¹ = Qb.conj := inv_eq_of_mul_eq_one_right (conj_conj 1)
    have c := a (Qb.conj * g)
    specialize a g
    simp only [flip, Flip.type, Flip.embeddingsOver₂, Base.type, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq, conj_mem_E, mul_inv_rev, mul_assoc,
      b, conj_conj] at c ⊢
    tauto

theorem Good.bar (h : t.Good) : t.bar.Good := ⟨h.le_E, h.cm, h.unr, fun g a m => (h.mul_mem g a m).not, fun g => (h.conj_mem g).not,
  fun g => h.Ω_mul (Qb.conj * g), fun _ => h.Ω_ne _⟩

theorem Good.isTotallyComplex (h : t.Good) (le : grp F ≤ t.k) : IsTotallyComplex F := ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => by
  obtain ⟨g, e⟩ := emb_onto F w.embedding
  rw [← e] at r
  have : _ ∈ B.E.toSubgroup := h.le_E (le ((emb_eq_iff F (g := Qb.conj * g) (h := g)).1
    (RingHom.ext fun x => (Qb.toComplex_conj _).trans (RingHom.congr_fun r x))))
  simp only [Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff] at this
  exact B.imaginary (show _ ∈ B.E.toSubgroup by tauto)⟩

theorem Good.bijective_mk (h : t.Good) (le : G ≤ t.k) {d : ℕ} {σ : Fin d → GQ} (e : t.IsEnum G σ) :
    Function.Bijective fun i => (QuotientGroup.mk (Sum.elim σ (Qb.conj * σ ·) i) : GQ ⧸ G) := by
  have a : ∀ i j, (σ i)⁻¹ * σ j ∈ G → i = j := fun i j m => (e.bij _ (e.mem j)).unique m (by simp)
  have b : ∀ i j, (σ i)⁻¹ * (Qb.conj * σ j) ∉ G := fun i j m => by simpa [h.conj_mem, e.mem] using h.mul_mem (σ i) _ (le m)
  refine ⟨?_, QuotientGroup.mk_surjective.forall.2 fun g => ?_⟩
  · rintro (i | i) (j | j) m
    exacts [congrArg _ (a i j (QuotientGroup.eq.1 m)), (b i j (QuotientGroup.eq.1 m)).elim, (b j i (QuotientGroup.eq.1 m.symm)).elim,
      congrArg _ (a i j (by simpa [QuotientGroup.eq, mul_assoc] using m))]
  by_cases m : g ∈ t.Φ
  · exact (e.bij g m).exists.elim fun i m => ⟨.inl i, QuotientGroup.eq.2 m⟩
  obtain ⟨i, m, -⟩ := e.bij _ ((h.conj_mem g).2 m)
  exact ⟨.inr i, QuotientGroup.eq.2 (by rw [← conj_conj g]; simpa [mul_assoc] using m)⟩

theorem Good.exists_enum (h : t.Good) (le : G ≤ t.k) (hG : IsOpen (G : Set GQ)) :
    ∃ (n : ℕ) (σ : Fin (n + 1) → GQ), G.index = 2 * (n + 1) ∧ t.IsEnum G σ := by
  have := G.quotient_finite_of_isOpen hG
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin {g : GQ ⧸ G // g.out ∈ t.Φ}
  have en : t.IsEnum G fun i => (e.symm i).1.out := ⟨fun i => (e.symm i).2, fun g m => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul G g
    simpa only [← QuotientGroup.eq, QuotientGroup.out_eq', Subtype.ext_iff] using
      e.symm.bijective.existsUnique ⟨g, ha ▸ (h.mul_mem g a (le a.2)).2 m⟩⟩
  have c : d + d = G.index := by simpa [Subgroup.index] using Nat.card_eq_of_bijective _ (h.bijective_mk le en)
  rcases d with _ | n
  · exact (Subgroup.index_ne_zero_of_finite c.symm).elim
  · exact ⟨n, _, by omega, en⟩

theorem Good.bijective (h : t.Good) (le : grp F ≤ t.k) {d : ℕ} {σ : Fin d → GQ} (e : t.IsEnum (grp F) σ) :
    Function.Bijective (Sum.elim (emb F ∘ σ) fun i => NumberField.ComplexEmbedding.conjugate (emb F (σ i))) := by
  have b := h.bijective_mk le e
  convert_to Function.Bijective fun i => emb F (Sum.elim σ (Qb.conj * σ ·) i)
  · ext (i | i) x
    exacts [rfl, (Qb.toComplex_conj _).symm]
  exact ⟨fun i j m => b.1 (QuotientGroup.eq.2 ((emb_eq_iff F).1 m)),
    (emb_onto F).forall.2 fun g => (b.2 g).imp fun i m => (emb_eq_iff F).2 (QuotientGroup.eq.1 m)⟩

end Typ
end ArtinSoluble.C
