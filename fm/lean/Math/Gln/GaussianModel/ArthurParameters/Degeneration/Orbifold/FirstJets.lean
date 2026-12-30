import Gln.GaussianModel.Ramanujan.Variety.Dimension.SerreLemma
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.LiftingCriterion

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Dim TensorProduct Module Submodule KaehlerDifferential
variable {k A M N ι : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {p J : Ideal A} [p.IsPrime]
  {m : M} {v : ι → M} {S : Submodule A M}

theorem of_fibre (h : (1 : p.ResidueField) ⊗ₜ[A] S.mkQ m = 0) : ∃ b ∉ p, b • m ∈ S ⊔ p • ⊤ := by
  have := congrArg (AlgebraTensorModule.cancelBaseChange A (A ⧸ p) (A ⧸ p) p.ResidueField _).symm h
  rw [map_zero, AlgebraTensorModule.cancelBaseChange_symm_tmul] at this
  obtain ⟨⟨b, n⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors _) (TensorProduct.mk (A ⧸ p) p.ResidueField _ 1)).1 this
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨b, Ideal.Quotient.eq_zero_iff_mem.not.1 (nonZeroDivisors.ne_zero n), ?_⟩
  replace e := congrArg (quotTensorEquivQuotSMul _ p) e
  rw [Submonoid.mk_smul, smul_tmul', smul_eq_mul, mul_one, quotTensorEquivQuotSMul_mk_tmul, map_zero, Quotient.mk_eq_zero] at e
  rwa [← comap_map_mkQ, map_smul'', Submodule.map_top, range_mkQ]

theorem to_fibre {T : Submodule p.ResidueField (p.ResidueField ⊗[A] M)} (l : S ≤ (T.restrictScalars A).comap (TensorProduct.mk A _ M 1))
    (h : ∃ b ∉ p, b • m ∈ S ⊔ p • ⊤) : 1 ⊗ₜ m ∈ T := by
  obtain ⟨b, n, h⟩ := h
  rw [← T.smul_mem_iff (p.algebraMap_residueField_eq_zero.not.2 n), algebraMap_smul, ← tmul_smul]
  refine sup_le l (smul_le.2 fun a h m _ => show 1 ⊗ₜ (a • m) ∈ T from ?_) h
  rw [tmul_smul, ← algebraMap_smul p.ResidueField, p.algebraMap_residueField_eq_zero.2 h, zero_smul]; exact zero_mem _

theorem mem_fibre : 1 ⊗ₜ m ∈ span p.ResidueField (.range fun i => (1 : p.ResidueField) ⊗ₜ[A] v i) ↔ ∃ b ∉ p, b • m ∈ span A (.range v) ⊔ p • ⊤ := by
  refine ⟨fun h => of_fibre ?_, to_fibre (span_le.2 (Set.range_subset_iff.2 fun i =>
    subset_span (R := p.ResidueField) (Set.mem_range_self (f := fun i => (1 : p.ResidueField) ⊗ₜ[A] v i) i)))⟩
  refine (span_le (p := ((span A (.range v)).mkQ.baseChange p.ResidueField).ker)).2 (Set.range_subset_iff.2 fun i => ?_) h
  exact (congrArg _ ((Quotient.mk_eq_zero _).2 (subset_span (R := A) (Set.mem_range_self (f := v) i)))).trans (tmul_zero ..)

variable [Fintype ι]

local instance instFiniteSubtypeMemSubmoduleSpanRange : Module.Finite A (span A (.range v)) := .span_of_finite _ (Set.finite_range v)

variable (p v) in
theorem rankAt_le_nearby : ∃ a ∉ p, ∀ (q : Ideal A) [q.IsPrime], p ≤ q → a ∉ q → rankAt q v ≤ rankAt p v := by
  obtain ⟨σ, e, inj, sp, h⟩ := exists_linearIndependent' p.ResidueField fun i => (1 : p.ResidueField) ⊗ₜ[A] v i
  have := Fintype.ofInjective e inj
  choose b hb m using fun i => (mem_fibre (v := v ∘ e)).1 (sp.ge (subset_span ⟨i, rfl⟩))
  refine ⟨∏ i, b i, p.primeCompl.prod_mem fun i _ => hb i, fun q _ l n => ?_⟩
  rw [rankAt, rankAt, ← sp, finrank_span_eq_card h]
  refine (finrank_mono (span_le.2 (Set.range_subset_iff.2 fun i => ?_))).trans (finrank_range_le_card fun i => (1 : q.ResidueField) ⊗ₜ[A] (v ∘ e) i)
  exact mem_fibre.2 ⟨_, mt (q.prod_mem (Finset.mem_univ i)) n, SetLike.le_def.1 (sup_le_sup_left (smul_mono_left l) _) (m i)⟩

variable (p v) in
omit [Fintype ι] in
theorem rankAt_map (f : M →ₗ[A] N) : rankAt p (f ∘ v) =
    finrank p.ResidueField ((span p.ResidueField (.range fun i => (1 : p.ResidueField) ⊗ₜ[A] v i)).map (f.baseChange p.ResidueField)) := by
  rw [map_span, ← Set.range_comp]; rfl

theorem rankAt_map_le (f : M →ₗ[A] N) : rankAt p (f ∘ v) ≤ rankAt p v := (rankAt_map ..).trans_le (finrank_map_le ..)

theorem rankAt_map_lt (f : M →ₗ[A] N) (h : ∃ b ∉ p, b • m ∈ span A (.range v)) (n : (1 : p.ResidueField) ⊗ₜ[A] m ≠ 0) (z : f m = 0) :
    rankAt p (f ∘ v) < rankAt p v := by
  have key {K U V : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) {S : Submodule K U} [Module.Finite K S] {u}
      (m : u ∈ S) (n : u ≠ 0) (z : f u = 0) : finrank K (S.map f) < finrank K S := by
    rw [← LinearMap.range_domRestrict, ← (f.domRestrict S).finrank_range_add_finrank_ker]
    exact Nat.lt_add_of_pos_right (finrank_pos_iff_exists_ne_zero.2 ⟨⟨⟨u, m⟩, z⟩, fun e => n congr(($e).1.1)⟩)
  exact (rankAt_map p v f).trans_lt (key _ (mem_fibre.2 (h.imp fun _ => .imp_right mem_sup_left)) n (by simp [z]))

variable (k) in
@[simps] def jet : A →ₗ[k] A × Ω[A⁄k] := ⟨⟨fun a => (a, D k A a), by simp⟩, by simp⟩

variable (k J) in
abbrev jets : Submodule A (A × Ω[A⁄k]) := span A (jet k '' J)

theorem jet_mul (b a : A) : jet k (b * a) = b • jet k a + a • (0, D k A b) := by simp

theorem cotangent_injective [PerfectField k] {K : Type} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [Algebra.EssFiniteType k K]
    (s : Function.Surjective (algebraMap A K)) : Function.Injective (kerCotangentToTensor k A K) := by
  obtain ⟨l, e⟩ := (retractionKerCotangentToTensorEquivSection (R := k) s).symm ⟨_, Algebra.FormallySmooth.comp_liftOfSurjective (.id k K)
    (IsScalarTower.toAlgHom k A K).kerSquareLift (.of_comp (g := Ideal.Quotient.mk _) s)
    ⟨2, (congrArg (· ^ 2) (AlgHom.ker_kerSquareLift _)).trans (Ideal.cotangentIdeal_square _)⟩⟩
  exact Function.LeftInverse.injective (g := l) (LinearMap.congr_fun e)

theorem jet_eq_zero [PerfectField k] [Algebra.FiniteType k A] (l : J ≤ p) {f : A} :
    (1 : p.ResidueField) ⊗ₜ[A] (jets k J).mkQ (jet k f) = 0 ↔ ∃ b ∉ p, b * f ∈ J ⊔ p ^ 2 := by
  refine ⟨fun h => ?_, fun ⟨b, n, h⟩ => ?_⟩
  · obtain ⟨b, n, h⟩ := of_fibre h
    let R := Localization.AtPrime p
    have : Algebra.EssFiniteType k p.ResidueField := .comp k A _
    let φ : Ω[A⁄k] →ₗ[A] p.ResidueField ⊗[R] Ω[R⁄k] := (TensorProduct.mk R _ _ 1).restrictScalars A ∘ₗ KaehlerDifferential.map k k A R
    have z {a} (m : a ∈ p) (x) : a • φ x = 0 := by rw [← algebraMap_smul p.ResidueField, p.algebraMap_residueField_eq_zero.2 m, zero_smul]
    let δ : J →ₗ[A] _ := ⟨⟨fun a => φ (D k A a), by simp⟩, fun c a => by simp [z (l a.2)]⟩
    have le : jets k J ⊔ p • ⊤ ≤ Submodule.prod p (δ.range.comap φ) := sup_le (span_le.2 (Set.image_subset_iff.2 fun a m => ⟨l m, ⟨a, m⟩, rfl⟩))
      (smul_le.2 fun a m _ _ => mem_prod.2 ⟨p.mul_mem_right _ m, 0, by simp [z m]⟩)
    obtain ⟨m, a, e⟩ := le h
    have hf : f ∈ p := (Ideal.IsPrime.mem_or_mem ‹_› m).resolve_left n
    have mem : algebraMap A R (b * f - a) ∈ RingHom.ker (algebraMap R p.ResidueField) := p.algebraMap_residueField_eq_zero.2 (sub_mem m (l a.2))
    have := (Ideal.toCotangent_eq_zero _ ⟨_, mem⟩).1 <|
      cotangent_injective (k := k) (A := R) (K := p.ResidueField) IsLocalRing.residue_surjective <| by
        rw [map_zero, kerCotangentToTensor_toCotangent, ← map_D k k A R]
        exact (show φ (D k A (b * f - a)) = 0 by simpa [δ, z hf, sub_eq_zero] using e.symm)
    have ker : RingHom.ker (algebraMap R p.ResidueField) = p.map (algebraMap A R) := IsLocalRing.ker_residue.trans Localization.AtPrime.map_eq_maximalIdeal.symm
    simp only [ker] at this
    rw [← Ideal.map_pow] at this
    obtain ⟨c, n', h⟩ := mem_local.1 this
    exact ⟨c * b, Ideal.IsPrime.mul_notMem ‹_› n' n, mem_sup.2 ⟨_, J.mul_mem_left c a.2, _, h, by ring⟩⟩
  have hf : f ∈ p := (Ideal.IsPrime.mem_or_mem ‹_› (sup_le l (Ideal.pow_le_self two_ne_zero) h)).resolve_left n
  refine to_fibre (S := ⊥) (T := ⊥) bot_le ⟨b, n, mem_sup_right ?_⟩
  rw [← map_smul, ← range_mkQ, ← Submodule.map_top, ← map_smul'', ← mem_comap, comap_map_mkQ, eq_sub_of_add_eq (jet_mul b f).symm]
  obtain ⟨a, ha, c, hc, e⟩ := mem_sup.1 h
  rw [← e, map_add]
  refine sub_mem (add_mem_sup (subset_span ⟨a, ha, rfl⟩) ?_) (mem_sup_right (smul_mem_smul hf trivial))
  rw [sq] at hc
  refine Submodule.mul_induction_on hc (fun a ha c hc => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [jet_mul]; exact add_mem (smul_mem_smul ha trivial) (smul_mem_smul hc trivial)

theorem le_of_jets [IsNoetherianRing A] {q : Ideal A} [h : q.IsPrime] (l : q ≤ p)
    (H : p.map (algebraMap A (Localization.AtPrime p)) ≤ (q ⊔ p ^ 2).map (algebraMap A _)) : p ≤ q := fun a m => by
  rw [Ideal.map_sup, Ideal.map_pow, sq] at H
  obtain ⟨b, n, m⟩ := mem_local.1 (le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (Localization.AtPrime.map_eq_maximalIdeal.trans_le (IsLocalRing.maximalIdeal_le_jacobson _)) H (Ideal.mem_map_of_mem _ m))
  exact (h.mem_or_mem m).resolve_left (mt (l ·) n)

end ArthurParameters.Cut.Orbifold₂
