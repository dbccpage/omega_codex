import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.Ideles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTestsDefs
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.Cl
set_option linter.unusedSectionVars false
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Loc
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {v w : RamanujanSelberg.Pl K}

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem exists_torsionFree (F : Type) [NormedField F] [IsUltrametricDist F] [CharZero F] (N : ℕ) :
    ∃ J : Subgroup (GL (Fin N) F), IsOpen (J : Set (GL (Fin N) F)) ∧ ∀ g ∈ J, IsOfFinOrder g → g = 1 := by
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ q : ℕ, q.Prime → r ≤ ‖(q : F)‖ := by
    by_contra! n
    obtain ⟨p, hp, a⟩ := n 1 one_pos
    obtain ⟨q, hq, b⟩ := n ‖(p : F)‖ (by simp [hp.ne_zero])
    obtain ⟨u, v, e⟩ := ((Nat.coprime_primes hp hq).2 (by rintro rfl; simp at b)).isCoprime
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_zsmul_le _ u).trans_lt a)
      ((IsUltrametricDist.norm_zsmul_le _ v).trans_lt (b.trans a)))).ne (by simpa using congrArg (fun n : ℤ => ‖(n : F)‖) e)
  have r1 := (hr 2 Nat.prime_two).trans (IsUltrametricDist.norm_natCast_le_one F _)
  have : IsUltrametricDist (Matrix (Fin N) (Fin N) F) := inferInstanceAs (IsUltrametricDist (Fin N → Fin N → F))
  have add (A B : Matrix (Fin N) (Fin N) F) := IsUltrametricDist.norm_add_le_max A B
  have mul (A B : Matrix (Fin N) (Fin N) F) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := (norm_le_iff (by positivity)).2 fun i j => by
    rw [mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (f := fun c => A i c * B c j) (by positivity) fun _ _ =>
      norm_mul_le_of_le (norm_entry_le_entrywise_sup_norm A) (norm_entry_le_entrywise_sup_norm B)
  have one (A) {B : Matrix (Fin N) (Fin N) F} (h : ‖B - 1‖ < r) : ‖A * B‖ ≤ ‖A‖ := by
    simpa [mul_sub] using (add _ A).trans (max_le ((mul A _).trans (mul_le_of_le_one_right (norm_nonneg _) (h.le.trans r1))) le_rfl)
  let O : Submonoid (Matrix (Fin N) (Fin N) F) := ⟨⟨{A | ‖A - 1‖ < r}, fun {A B} a b => by
    simpa [sub_mul] using (add _ _).trans_lt (max_lt ((one (A - 1) b).trans_lt a) b)⟩, by simpa⟩
  refine ⟨O.units, Submonoid.isOpen_units (isOpen_lt (continuous_sub_right 1).norm continuous_const), fun g m h => Units.ext ?_⟩
  obtain ⟨n, n0, e⟩ := ((Units.coeHom _).isOfFinOrder h).exists_pow_eq_one
  suffices ∀ n, 0 < n → ∀ A ∈ O, A ^ n = 1 → A = 1 from this n n0 _ m.1 e
  refine induction_on_primes (by simp) (by simp) fun q n hq ih n0 B b e => ih (Nat.pos_of_mul_pos_left n0) B b ?_
  have a : ‖B ^ n - 1‖ < r := pow_mem b n
  rw [pow_mul'] at e
  generalize B ^ n = A at a e
  have this (n : ℕ) : ‖A ^ n - 1 - n • (A - 1)‖ ≤ ‖A - 1‖ * ‖A - 1‖ := by
    induction n with
    | zero => simp [mul_self_nonneg]
    | succ n ih =>
      refine le_of_eq_of_le (congrArg norm ?_) ((add _ _).trans (max_le ((one _ a).trans ih) ((IsUltrametricDist.norm_nsmul_le _ n).trans (mul _ _))))
      simp only [pow_succ, nsmul_eq_mul, Nat.cast_succ]; noncomm_ring
  have := this q
  rw [e, sub_self, zero_sub, norm_neg, ← Nat.cast_smul_eq_nsmul F, norm_smul] at this
  exact by_contra fun n => a.not_ge ((hr q hq).trans (le_of_mul_le_mul_right this (norm_sub_pos_iff.2 n)))

def jH (w : RamanujanSelberg.Pl K) : GL (Fin N) (w.adicCompletion K) →* FiniteAdelicGeneralLinear₂ K N := .mk' (finitePlaceInclusion₂ w) AdelicRules.localEmbedding_mul₅

theorem continuous_cpt (w : RamanujanSelberg.Pl K) : Continuous (cpt (N := N) w) := Continuous.units_map _ (continuous_id.matrix_map (AdelicRules.continuous_ev w))

theorem localEmbedding_mem_KO_iff {g} : (∀ v, cpt v (finitePlaceInclusion₂ w g) ∈ RamanujanSelberg.KO v N) ↔ g ∈ RamanujanSelberg.KO w N := ⟨fun h => by simpa using h w, fun h v => by
  obtain rfl | n := eq_or_ne v w
  exacts [by simpa, by simp [AdelicRules.cpt_jF_of_ne n]]⟩

theorem isOpen_maximalCompact₆ : IsOpen (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion K))) := by
  simpa [localEmbedding_mem_KO_iff] using (Slant.maximal (N := N)).2.preimage (AdelicRules.continuous_localEmbedding₅ w)

theorem isCompact_maximalCompact₁₂ : IsCompact (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion K))) :=
  (Slant.maximal.1.image (continuous_cpt w)).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_maximalCompact₆) fun g h => ⟨_, localEmbedding_mem_KO_iff.2 h, AdelicRules.component_localEmbedding₃ g⟩

theorem finite_orbit (y : GL (Fin N) (w.adicCompletion K)) : (MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N)).Finite :=
  have := QuotientGroup.discreteTopology (isOpen_maximalCompact₆ (w := w) (N := N))
  (isCompact_maximalCompact₁₂.image ((QuotientGroup.continuous_mk (N := RamanujanSelberg.KO w N)).comp (continuous_mul_const y))).finite_of_discrete.subset
    fun _ ⟨k, e⟩ => ⟨k, k.2, e⟩

theorem eventually_jF_mem {W : Set (FiniteAdelicGeneralLinear₂ K N)} (h : W ∈ 𝓝 1) : ∀ᶠ w in cofinite, ∀ g ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w g ∈ W := by
  have this (w : RamanujanSelberg.Pl K) : T1Space (GL (Fin N) (w.adicCompletion K)) := T2Space.t1Space
  obtain ⟨T, h⟩ := exists_finset Slant.maximal.1 h continuous_cpt fun _ => AdelicRules.cpt_ext
  exact T.eventually_cofinite_notMem.mono fun w n g m => h _ (localEmbedding_mem_KO_iff.2 m) fun v m => by rw [map_one, AdelicRules.cpt_jF_of_ne (ne_of_mem_of_not_mem m n)]

theorem mul_localEmbedding (a : FiniteAdelicGeneralLinear₂ K N) (g) : a * finitePlaceInclusion₂ w g = finitePlaceInclusion₂ w (cpt w a * g * (cpt w a)⁻¹) * a := AdelicRules.cpt_ext fun v => by
  obtain rfl | n := eq_or_ne v w
  exacts [by simp, by simp [AdelicRules.cpt_jF_of_ne n]]

theorem commute_localEmbedding₃ {a : FiniteAdelicGeneralLinear₂ K N} (h : cpt w a = 1) (g) : Commute a (finitePlaceInclusion₂ w g) := (mul_localEmbedding a g).trans (by simp [h])

theorem commute_scalar {R : Type} [CommRing R] (y : Rˣ) (a : GL (Fin N) R) : Commute (GeneralLinearGroup.scalar _ y) a :=
  Units.ext (scalar_commute y.val (.all _) _).eq

theorem isNeat_of_le_of_isOpen {U V : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (h : IsNeat U) (le : V ≤ U) (o : IsOpen (V : Set (FiniteAdelicGeneralLinear₂ K N))) : IsNeat V :=
  ⟨o, h.compact.of_isClosed_subset (V.isClosed_of_isOpen o) le, fun γ a m => h.free γ a (le m)⟩

theorem exists_neat_product_subgroup {W : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (o : IsOpen (W : Set (FiniteAdelicGeneralLinear₂ K N))) (v : RamanujanSelberg.Pl K) : ∃ U ≤ W, IsNeat U ∧
    ∃ J : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K)), (∀ u, u ∈ U ↔ ∀ w, cpt w u ∈ J w) ∧ (∀ w, J w ≤ RamanujanSelberg.KO w N) ∧
      ∀ w ≠ v, (∀ g ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w g ∈ W) → J w = RamanujanSelberg.KO w N := by
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨I, oI, free⟩ := exists_torsionFree (v.adicCompletion K) N
  let J (w : RamanujanSelberg.Pl K) := RamanujanSelberg.KO w N ⊓ (W ⊓ I.comap (cpt v)).comap (jH w)
  have m (u) : u ∈ ⨅ w, (J w).comap (cpt w) ↔ ∀ w, cpt w u ∈ J w := Subgroup.mem_iInf
  have full (w) (n : w ≠ v) (h : ∀ g ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w g ∈ W) : J w = RamanujanSelberg.KO w N :=
    inf_eq_left.2 fun g k => ⟨h g k, show cpt v (finitePlaceInclusion₂ w g) ∈ I by simp [AdelicRules.cpt_jF_of_ne n.symm]⟩
  refine ⟨_, fun u h => mem_of_parts (K := K) (W.isClosed_of_isOpen o) fun w => AdelicRules.localEmbedding_cpt_eq_part u ▸ ((m u).1 h w).2.1, ?_, J, m, fun _ => inf_le_left, full⟩
  exact isNeat_of_isLevel (R := ℤ) (ϰ := 1)
    (eventually_cofinite.1 ((eventually_jF_mem (o.mem_nhds W.one_mem)).mp ((eventually_cofinite_ne v).mono full)))
    ⟨J, ⊤, fun w => ⟨isOpen_maximalCompact₆.inter ((o.inter (oI.preimage (continuous_cpt v))).preimage (AdelicRules.continuous_localEmbedding₅ w)), inf_le_left, isOpen_univ⟩,
      fun _ => not_not.1, ⟨v, fun g h => free g (AdelicRules.component_localEmbedding₃ g ▸ h.2.2)⟩, m, fun _ _ => rfl⟩

theorem exists_mean {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {C V : Subgroup G} (c : IsCompact (C : Set G))
    (o : IsOpen (V : Set G)) : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → C), ∀ {A : Type} [AddCommGroup A] (F : C → A),
      (∀ a b, b.1 ∈ V → F (a * b) = F a) → ∀ a, ∑ i, F (a * g i) = ∑ i, F (g i) := by
  have := finite_quot c o
  have := Fintype.ofFinite (C ⧸ V.subgroupOf C)
  refine ⟨_, this, inferInstance, Quotient.out, fun F h a => Fintype.sum_equiv (MulAction.toPerm a) _ _ fun i => ?_⟩
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf C) (a • i.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  exact ((congrArg F e).trans (h _ _ b.2)).symm

variable {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H)

def stab (x : H) : Subgroup (FiniteAdelicGeneralLinear₂ K N) where
  carrier := {a | ρ a x = x}
  one_mem' := by simp
  mul_mem' := by simp +contextual
  inv_mem' {a} h := (congrArg _ (Eq.symm h)).trans (ρ.inv_self_apply a x)

theorem apply_comm {a b : FiniteAdelicGeneralLinear₂ K N} (h : Commute a b) (x) : ρ a (ρ b x) = ρ b (ρ a x) := LinearMap.congr_fun (h.map ρ).eq x

variable {ρ} (irr : ρ.IsIrreducible)
include irr

theorem mem_of_irr (S : Submodule ℂ H) (h : ∀ a, ∀ x ∈ S, ρ a x ∈ S) {x} (m : x ∈ S) (x0 : x ≠ 0) (y) : y ∈ S := by
  obtain e | e := irr.eq_bot_or_eq_top ⟨S, h⟩
  exacts [(x0 (e.le m)).elim, e.ge trivial]

theorem exists_ne : ∃ x : H, x ≠ 0 := by
  by_contra! n
  exact bot_ne_top (α := Subrepresentation ρ) (top_unique fun x _ => n x)

variable (sm : ∀ x, IsOpen (stab ρ x : Set (FiniteAdelicGeneralLinear₂ K N)))
include sm

theorem exists_sph : ∃ x ≠ 0, ∀ w, (∃ y ≠ 0, ∀ g ∈ RamanujanSelberg.KO w N, ρ (finitePlaceInclusion₂ w g) y = y) → ∀ g ∈ RamanujanSelberg.KO w N, ρ (finitePlaceInclusion₂ w g) x = x := by
  suffices ∀ T : Set (RamanujanSelberg.Pl K), T.Finite → ∀ x ≠ 0,
      (∀ w ∉ T, (∃ y ≠ 0, ∀ g ∈ RamanujanSelberg.KO w N, ρ (finitePlaceInclusion₂ w g) y = y) → ∀ g ∈ RamanujanSelberg.KO w N, ρ (finitePlaceInclusion₂ w g) x = x) → _ from (exists_ne irr).elim fun x x0 =>
    this _ (eventually_cofinite.1 (eventually_jF_mem ((sm x).mem_nhds (one_mem _)))) x x0 fun _ h _ => not_not.1 h
  intro T fin
  induction T, fin using Set.Finite.induction_on with
  | empty => exact fun x x0 h => ⟨x, x0, fun w => h w id⟩
  | @insert w T _ _ ih =>
  intro x x0 h
  obtain n | ⟨y, y0, hy⟩ := em' (∃ y ≠ 0, ∀ g ∈ RamanujanSelberg.KO w N, ρ (finitePlaceInclusion₂ w g) y = y)
  · exact ih x x0 fun v a b => h v (by rintro (rfl | k); exacts [n b, a k]) b
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_of_irr irr (.span ℂ (.range (ρ · x)))
    (fun a => (Submodule.span_le (p := .comap (ρ a) (.span ℂ (.range (ρ · x))))).2 (Set.range_subset_iff.2 fun b => Submodule.subset_span ⟨a * b, by simp⟩))
    (Submodule.subset_span ⟨1, by simp⟩) x0 y)
  obtain ⟨I, _, _, g, hg⟩ := exists_mean (V := (⨅ a : c.support, stab ρ (ρ (finitePlaceInclusion₂ w (cpt w a.1)) x)).comap (jH w)) isCompact_maximalCompact₁₂
    (by rw [Subgroup.coe_comap, Subgroup.coe_iInf]; exact (isOpen_iInter_of_finite fun _ => sm _).preimage (AdelicRules.continuous_localEmbedding₅ w))
  have : (∑ i, ρ (finitePlaceInclusion₂ w (g i).1)) y ≠ 0 := by simp [hy, ← Nat.cast_smul_eq_nsmul ℂ, y0]
  rw [← hc, Finsupp.sum, map_sum] at this
  obtain ⟨a, ha, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  refine ih (∑ i, ρ (finitePlaceInclusion₂ w (g i).1) (ρ (finitePlaceInclusion₂ w (cpt w a)) x)) (fun e => ne ?_) fun v m b k hk => ?_
  · have := congrArg (ρ (a * (finitePlaceInclusion₂ w (cpt w a))⁻¹)) e
    simp only [map_sum, apply_comm ρ (commute_localEmbedding₃ (a := a * (finitePlaceInclusion₂ w (cpt w a))⁻¹) (w := w) (by simp) (g _).1)] at this
    rw [map_smul]
    exact smul_eq_zero_of_right _ (by simpa using this)
  obtain rfl | n := eq_or_ne w v
  · simpa [AdelicRules.localEmbedding_mul₅] using hg (fun k => ρ (finitePlaceInclusion₂ w k.1) (ρ (finitePlaceInclusion₂ w (cpt w a)) x))
      (fun k b m => by rw [Subgroup.coe_mul, AdelicRules.localEmbedding_mul₅, map_mul]; exact congrArg (ρ _) (Subgroup.mem_iInf.1 m ⟨a, ha⟩)) ⟨k, hk⟩
  · simp only [map_sum, apply_comm ρ (commute_localEmbedding₃ (AdelicRules.cpt_jF_of_ne n k) _), h v (by simp [m, n.symm]) b k hk]

theorem exists_omega (v : RamanujanSelberg.Pl K) (adm : ∀ U, IsNeat U → FiniteDimensional ℂ (Representation.invariants (ρ.comp U.subtype))) :
    ∃ ω : (FiniteAdeles₈ K)ˣ →* ℂ, (∀ᶠ y in 𝓝 1, ω y = 1) ∧ ∀ y x, ρ (GeneralLinearGroup.scalar _ y) x = ω y • x := by
  obtain ⟨x, x0⟩ := exists_ne irr
  obtain ⟨U, le, hU, -⟩ := exists_neat_product_subgroup (sm x) v
  let S := Representation.invariants (ρ.comp U.subtype)
  have : FiniteDimensional ℂ S := adm U hU
  have : Nontrivial S := ⟨⟨x, fun u => le u.2⟩, 0, ne_of_apply_ne Subtype.val x0⟩
  have ex (y) : ∃ c : ℂ, ∀ x, ρ (GeneralLinearGroup.scalar _ y) x = c • x := by
    have C (a) := apply_comm ρ (commute_scalar y a)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((ρ (GeneralLinearGroup.scalar _ y)).restrict (p := S) (q := S)
      fun x h u => (C u x).symm.trans (congrArg _ (h u)))
    obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
    exact ⟨c, fun x => Module.End.mem_eigenspace_iff.1 (mem_of_irr irr _ (by simp +contextual [C])
      (Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hz.apply_eq_smul)) (by simpa using hz.2) x)⟩
  choose ω e using ex
  have inj {a b : ℂ} (h : a • x = b • x) : a = b := smul_left_injective ℂ x0 h
  have c : Continuous (GeneralLinearGroup.scalar (R := FiniteAdeles₈ K) (Fin N)) :=
    Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal
  exact ⟨⟨⟨ω, inj (by simp [← e])⟩, fun a b => inj (by simp [mul_smul, ← e])⟩,
    (((sm x).preimage c).eventually_mem (x := 1) (by simp)).mono fun y h => inj (((e y x).symm.trans h).trans (one_smul _ _).symm), e⟩

end ArtinSoluble.L.Op.Cl
