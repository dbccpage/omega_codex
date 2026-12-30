import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
open scoped NumberField Classical
open CharactersWithLocalConditions NumberField IsDedekindDomain Finset Filter Topology WeilDeligneTheory.F
noncomputable section
namespace WeilDeligneTheory.R
variable {k : Type} [Field k] [NumberField k]
lemma idele_ext_component₂ {a b : IdeleGroup₄ k} (h1 : a.1 = b.1) (h2 : ∀ v, evI v a = evI v b) : a = b :=
  Prod.ext h1 (Units.ext (FiniteAdeleRing.ext _ fun v => congrArg Units.val (h2 v)))
lemma eq_of_isLocalIdeleAtFinitePlace {v : HeightOneSpectrum (𝓞 k)} {b a a'} (h : IsLocalIdeleAtFinitePlace v b a) (h' : IsLocalIdeleAtFinitePlace v b a') : a = a' :=
  idele_ext_component₂ (h.1.trans h'.1.symm) fun w => by
    by_cases e : w = v
    · subst e; rw [h.self, h'.self]
    · rw [h.ne e, h'.ne e]
def atF (v : HeightOneSpectrum (𝓞 k)) : (FinitePlaceCompletion v)ˣ →* IdeleGroup₄ k :=
  MonoidHom.mk' (fun b => (exists_isLocalIdeleAtFinitePlace v b).choose) fun b c => by
    have hb := (exists_isLocalIdeleAtFinitePlace v b).choose_spec
    have hc := (exists_isLocalIdeleAtFinitePlace v c).choose_spec
    refine eq_of_isLocalIdeleAtFinitePlace (exists_isLocalIdeleAtFinitePlace v (b * c)).choose_spec ⟨by rw [Prod.fst_mul, hb.1, hc.1, one_mul], ?_, fun w h => ?_⟩
    · rw [← coe_ideleComponent₃, map_mul, hb.self, hc.self]
    · rw [← coe_ideleComponent₃, map_mul, hb.ne h, hc.ne h, one_mul, Units.val_one]
lemma localIdele_spec (v : HeightOneSpectrum (𝓞 k)) (b) : IsLocalIdeleAtFinitePlace v b (atF v b) := (exists_isLocalIdeleAtFinitePlace v b).choose_spec
lemma localIdele_fst₃ (v : HeightOneSpectrum (𝓞 k)) (b) : (atF v b).1 = 1 := (localIdele_spec v b).1
def part (T : Finset (HeightOneSpectrum (𝓞 k))) : IdeleGroup₄ k →* IdeleGroup₄ k := ∏ v ∈ T, (atF v).comp (evI v)
lemma part_eq (T : Finset (HeightOneSpectrum (𝓞 k))) (a) : part T a = ∏ v ∈ T, atF v (evI v a) := by
  simp [part]
lemma part_fst (T : Finset (HeightOneSpectrum (𝓞 k))) (a) : (part T a).1 = 1 := by
  rw [part_eq, Prod.fst_prod]; exact prod_eq_one fun v _ => localIdele_fst₃ _ _
lemma ideleComponent_part₂ (T : Finset (HeightOneSpectrum (𝓞 k))) (a w) :
    evI w (part T a) = if w ∈ T then evI w a else 1 := by
  rw [part_eq, map_prod]
  split_ifs with h
  · rw [prod_eq_single_of_mem w h fun v _ e => (localIdele_spec _ _).ne e.symm, (localIdele_spec _ _).self]
  · exact prod_eq_one fun v hv => (localIdele_spec _ _).ne fun e => h (e ▸ hv)
lemma tend_int {I : Type} {F : Filter I} {y : I → FiniteAdeleRing (𝓞 k) k} {x : FiniteAdeleRing (𝓞 k) k}
    (h1 : ∀ i v, Valued.v (y i v) ≤ 1) (h2 : ∀ v, Valued.v (x v) ≤ 1) (h3 : ∀ v, ∀ᶠ i in F, y i v = x v) :
    Tendsto y F (𝓝 x) := by
  have c := (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k)
    (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := cofinite)).continuous
  let Y : I → ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun i v => ⟨y i v, h1 i v⟩
  have : Tendsto Y F (𝓝 fun v => ⟨x v, h2 v⟩) :=
    tendsto_pi_nhds.2 fun v => tendsto_const_nhds.congr' ((h3 v).mono fun i e => Subtype.ext e.symm)
  exact (c.tendsto _).comp this
lemma tend_part {b : IdeleGroup₄ k} (h1 : b.1 = 1) (h2 : ∀ v, evI v b ∈ CompletionUnits v) :
    Tendsto (fun T => part T b) atTop (𝓝 b) := by
  have key : ∀ b : IdeleGroup₄ k, (∀ v, evI v b ∈ CompletionUnits v) → Tendsto (fun T => (part T b).2.val) atTop (𝓝 b.2.val) :=
    fun b h => tend_int (fun T v => by
        rw [← coe_ideleComponent₃, ideleComponent_part₂]; split_ifs
        · exact (mem_completionUnits_iff_valued.1 (h v)).le
        · simp)
      (fun v => (mem_completionUnits_iff_valued.1 (h v)).le) fun v => (eventually_ge_atTop {v}).mono fun T hT => by
        rw [← coe_ideleComponent₃, ideleComponent_part₂, if_pos (hT (mem_singleton_self v)), coe_ideleComponent₃]
  refine (Prod.tendsto_iff _ _).2 ⟨by simp only [part_fst, h1]; exact tendsto_const_nhds, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (key b h2) ((MulOpposite.continuous_op.tendsto _).comp ?_)
  simpa using key b⁻¹ fun v => by rw [map_inv]; exact inv_mem (h2 v)
lemma exists_finset_ideleComponent_mem_units₂ (a : IdeleGroup₄ k) : ∃ S : Finset (HeightOneSpectrum (𝓞 k)), ∀ v ∉ S, evI v a ∈ CompletionUnits v := by
  have := (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2
  exact ⟨this.toFinset, fun v hv => mem_completionUnits_iff_valued.2 (by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h))⟩
lemma ideleComponent_mul_part_inv₂ (T : Finset (HeightOneSpectrum (𝓞 k))) (a w) :
    evI w (a * (part T a)⁻¹) = if w ∈ T then 1 else evI w a := by
  rw [map_mul, map_inv, ideleComponent_part₂]; split_ifs <;> simp
lemma mem_of_loc {Z : Subgroup (IdeleGroup₄ k)} (hZ : IsClosed (Z : Set (IdeleGroup₄ k))) {a : IdeleGroup₄ k} (h1 : (a.1, 1) ∈ Z)
    (h2 : ∀ v, atF v (evI v a) ∈ Z) : a ∈ Z := by
  obtain ⟨S, hS⟩ := exists_finset_ideleComponent_mem_units₂ a
  have hp : ∀ T, part T a ∈ Z := fun T => by rw [part_eq]; exact prod_mem fun v _ => h2 v
  let b := a * (part S a)⁻¹ * (a.1, 1)⁻¹
  have e : ∀ v, evI v b = if v ∈ S then 1 else evI v a := fun v => by
    rw [map_mul, map_inv, ideleComponent_infinite_eq_one₂, ideleComponent_mul_part_inv₂]; simp
  have : b ∈ Z := hZ.mem_of_tendsto (tend_part (b := b) (by simp [b, part_fst]) fun v => by
      rw [e]; split_ifs with h
      exacts [one_mem _, hS v h]) (Eventually.of_forall fun T => by
    rw [part_eq]
    refine prod_mem fun v _ => ?_
    rw [e]; split_ifs
    exacts [by simp, h2 v])
  have := mul_mem (mul_mem this h1) (hp S)
  rwa [inv_mul_cancel_right, inv_mul_cancel_right] at this
lemma prod_formula {A : Type} [CommGroup A] [TopologicalSpace A] [T1Space A] {μ : IdeleGroup₄ k →* A}
    (h : Continuous μ) (S : Finset (HeightOneSpectrum (𝓞 k))) {a : IdeleGroup₄ k} (h1 : μ (a.1, 1) = 1)
    (h2 : ∀ v ∉ S, μ (atF v (evI v a)) = 1) : μ a = ∏ v ∈ S, μ (atF v (evI v a)) := by
  have : a * (part S a)⁻¹ ∈ μ.ker := mem_of_loc (isClosed_singleton.preimage h)
    (by simpa [part_fst] using h1) fun v => by
      rw [ideleComponent_mul_part_inv₂]; split_ifs with hv
      exacts [by simp, h2 v hv]
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  rw [this, part_eq, map_prod]
lemma exists_pow_units_mem_of_isOpen {v : HeightOneSpectrum (𝓞 k)} {U : Subgroup (FinitePlaceCompletion v)ˣ} (h : IsOpen (U : Set (FinitePlaceCompletion v)ˣ)) :
    ∃ m, 0 < m ∧ ∀ a ∈ CompletionUnits v, a ^ m ∈ U := by
  have : CompactSpace (CompletionUnits v) := isCompact_iff_compactSpace.1 (isCompact_completionUnits v)
  have : Finite (CompletionUnits v ⧸ U.subgroupOf (CompletionUnits v)) :=
    Subgroup.quotient_finite_of_isOpen _ (h.preimage continuous_subtype_val)
  exact ⟨_, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun a ha =>
    (U.subgroupOf (CompletionUnits v)).pow_index_mem ⟨a, ha⟩⟩
lemma hecke_sq (h : GlobRec) (k : Fld) [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A]
    [T2Space A] {χ : Gal k →* A} (hχ : Continuous χ) (x) : hecke k χ (x, 1) ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := hecke_inf h k hχ
  obtain ⟨x, z⟩ := x
  let i : ({w : InfinitePlace k // w.IsReal} → ℝˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  have e : (((x, z), 1) : IdeleGroup₄ k) = i x * ((1, z), 1) := by simp [i]
  rw [e, map_mul, h2, mul_one, ← map_pow, ← map_pow, ← univ_prod_mulSingle (x ^ 2), map_prod, map_prod]
  exact prod_eq_one fun v _ => (h1 v _).1 (by simpa using sq_pos_of_ne_zero (x v).ne_zero)
end WeilDeligneTheory.R
