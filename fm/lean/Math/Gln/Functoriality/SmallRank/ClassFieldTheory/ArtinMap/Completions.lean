import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open scoped NumberField Pointwise Classical WithZeroTopology Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
abbrev FinitePlaceCompletion (v : HeightOneSpectrum (𝓞 K)) : Type := v.adicCompletion K
lemma val_alg (v : HeightOneSpectrum (𝓞 K)) (a : K) :
    Valued.v (algebraMap K (FinitePlaceCompletion v) a) = v.valuation K a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
lemma cont_val (v : HeightOneSpectrum (𝓞 K)) : Continuous (Valued.v : FinitePlaceCompletion v → ℤᵐ⁰) :=
  Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective K)
def PlaceLiesOverAlong₂ (c : K →+* L) (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  w.asIdeal.comap (RingOfIntegers.mapRingHom c) = v.asIdeal
def Ex (c : K →+* L) {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} (f : FinitePlaceCompletion v →+* FinitePlaceCompletion w) :
    Prop := Continuous f ∧ ∀ a, f (algebraMap K _ a) = algebraMap L _ (c a)
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
lemma PlaceLiesOverAlong₂.val (h : PlaceLiesOverAlong₂ c v w) : ∃ e : ℕ, e ≠ 0 ∧ ∀ a, w.valuation L (c a) = v.valuation K a ^ e := by
  let _ := c.toAlgebra
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot,
    fun a => (HeightOneSpectrum.valuation_liesOver L v w a).symm⟩
lemma dense_ext {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : FinitePlaceCompletion v → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a : K, f (algebraMap K _ a) = g (algebraMap K _ a)) (x) : f x = g x :=
  (HeightOneSpectrum.denseRange_algebraMap K v).induction_on x (isClosed_eq hf hg) h
lemma Ex.uniq {f g : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c f) (hg : Ex c g) : f = g :=
  RingHom.ext (dense_ext hf.1 hg.1 fun a => by rw [hf.2, hg.2])
lemma PlaceLiesOverAlong₂.ex (h : PlaceLiesOverAlong₂ c v w) : ∃ f : FinitePlaceCompletion v →+* FinitePlaceCompletion w, Ex c f := by
  obtain ⟨e, he, h⟩ := h.val
  let f : WithVal (v.valuation K) →+* FinitePlaceCompletion w :=
    ((algebraMap L _).comp c).comp (WithVal.equiv _).toRingHom
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f fun s hs => ?_
    rw [map_zero] at hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
    have hc0 : Continuous (Valued.v : WithVal (v.valuation K) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm)
        (v.valuation_surjective K))
    have hc : Continuous fun x : WithVal (v.valuation K) => Valued.v (x ^ e) :=
      hc0.comp (continuous_pow e)
    have := (hc.tendsto' 0 0 (by simp [he]))
      (WithZeroTopology.Iio_mem_nhds_zero (γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp))
    refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun x hx => hγ ?_)
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    refine ((val_alg w _).trans (h _)).trans_lt ?_
    rw [← map_pow]; exact hx
  exact ⟨(UniformSpace.Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom,
    UniformSpace.Completion.continuous_extension.comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v),
    fun e => UniformSpace.Completion.extensionHom_coe f hf ((WithVal.equiv _).symm e)⟩
lemma Ex.val {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c f) (h : PlaceLiesOverAlong₂ c v w) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ a, Valued.v (f a) = Valued.v a ^ e := by
  obtain ⟨e, he, h⟩ := h.val
  refine ⟨e, he, fun a => ?_⟩
  rw [← map_pow]
  exact dense_ext ((cont_val w).comp hf.1) ((cont_val v).comp (continuous_pow e))
    (fun a => by simp only [Function.comp, hf.2, map_pow, val_alg, h]) a
lemma Ex.comp {M : Type} [Field M] [NumberField M] {u : HeightOneSpectrum (𝓞 M)} {d : L →+* M}
    {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} {g : FinitePlaceCompletion w →+* FinitePlaceCompletion u} (hg : Ex d g) (hf : Ex c f) : Ex (d.comp c) (g.comp f) :=
  ⟨hg.1.comp hf.1, fun a => by simp [hf.2, hg.2]⟩
lemma ex_id : Ex (RingHom.id K) (RingHom.id (FinitePlaceCompletion v)) := ⟨continuous_id, fun _ => rfl⟩
lemma PlaceLiesOverAlong₂.equiv {σ : K ≃+* L} (h : PlaceLiesOverAlong₂ σ.toRingHom v w) : ∃ f : FinitePlaceCompletion v ≃+* FinitePlaceCompletion w, Ex σ.toRingHom f.toRingHom := by
  have h' : PlaceLiesOverAlong₂ σ.symm.toRingHom w v := by
    rw [PlaceLiesOverAlong₂, ← h, Ideal.comap_comap]
    convert Ideal.comap_id _
    ext a; simp
  obtain ⟨f, hf⟩ := h.ex
  obtain ⟨g, hg⟩ := h'.ex
  exact ⟨RingEquiv.ofRingHom f g (Ex.uniq (by simpa using hf.comp hg) ex_id)
    (Ex.uniq (by simpa using hg.comp hf) ex_id), hf⟩

instance proper (v : HeightOneSpectrum (𝓞 K)) : ProperSpace (FinitePlaceCompletion v) :=
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.2
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),
    Nat.finite_of_card_ne_zero (by
      change Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ≠ 0
      rw [card_res v, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)⟩
lemma nle {x : FinitePlaceCompletion v} : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
lemma compact_O (v : HeightOneSpectrum (𝓞 K)) : IsCompact {x : FinitePlaceCompletion v | Valued.v x ≤ 1} := by
  convert isCompact_closedBall (0 : FinitePlaceCompletion v) 1 using 1
  ext x; simp
lemma open_le (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : IsOpen {x : FinitePlaceCompletion v | Valued.v x ≤ exp n} :=
  (WithZeroTopology.isOpen_iff.2 (.inr ⟨exp n, exp_ne_zero, Set.Iio_subset_Iic_self⟩) :
    IsOpen (Set.Iic (exp n : ℤᵐ⁰))).preimage (cont_val v)
lemma closed_le (v : HeightOneSpectrum (𝓞 K)) (γ : ℤᵐ⁰) : IsClosed {x : FinitePlaceCompletion v | Valued.v x ≤ γ} :=
  isClosed_le (cont_val v) continuous_const
lemma small (v : HeightOneSpectrum (𝓞 K)) {s : Set (FinitePlaceCompletion v)} (hs : s ∈ 𝓝 0) :
    ∃ n : ℤ, ∀ x, Valued.v x ≤ exp n → x ∈ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  have h0 : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : ℤᵐ⁰) ≠ 0 := by simp
  refine ⟨log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : ℤᵐ⁰) - 1, fun x hx => hγ ?_⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine hx.trans_lt ?_
  conv_rhs => rw [← exp_log h0]
  rw [exp_lt_exp]; omega
def od (a : (FinitePlaceCompletion v)ˣ) : ℤ := -log (Valued.v (a : FinitePlaceCompletion v))
lemma v_ne (a : (FinitePlaceCompletion v)ˣ) : Valued.v (a : FinitePlaceCompletion v) ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
lemma completion_valued_eq_exp_neg_ord₂ (a : (FinitePlaceCompletion v)ˣ) : Valued.v (a : FinitePlaceCompletion v) = exp (-od a) := by rw [od, neg_neg, exp_log (v_ne a)]
lemma completion_ord_mul (a b : (FinitePlaceCompletion v)ˣ) : od (a * b) = od a + od b := by
  simp only [od, Units.val_mul, map_mul, log_mul (v_ne a) (v_ne b)]; ring
lemma completion_ord_zpow (a : (FinitePlaceCompletion v)ˣ) (n : ℤ) : od (a ^ n) = n * od a := by
  simp [od, log_zpow]
lemma completion_ord_eq_iff {a : (FinitePlaceCompletion v)ˣ} {n : ℤ} : od a = n ↔ Valued.v (a : FinitePlaceCompletion v) = exp (-n) := by
  rw [completion_valued_eq_exp_neg_ord₂, exp_inj, neg_inj]
lemma ex_pi (v : HeightOneSpectrum (𝓞 K)) : ∃ π : (FinitePlaceCompletion v)ˣ, od π = 1 := by
  obtain ⟨p, hp⟩ := exists_unif v
  exact ⟨Units.mk0 p (by rintro rfl; exact exp_ne_zero (hp.symm.trans (map_zero _))), completion_ord_eq_iff.2 hp⟩
def CompletionUnits (v : HeightOneSpectrum (𝓞 K)) : Subgroup (FinitePlaceCompletion v)ˣ where
  carrier := {a | od a = 0}
  one_mem' := by simp [od]
  mul_mem' {a b} ha hb := by simp_all [completion_ord_mul]
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq, ← zpow_neg_one, completion_ord_zpow, ha, mul_zero]
lemma mem_completionUnits_iff_ord {a : (FinitePlaceCompletion v)ˣ} : a ∈ CompletionUnits v ↔ od a = 0 := Iff.rfl
lemma mem_completionUnits_iff_valued {a : (FinitePlaceCompletion v)ˣ} : a ∈ CompletionUnits v ↔ Valued.v (a : FinitePlaceCompletion v) = 1 := by rw [mem_completionUnits_iff_ord, completion_ord_eq_iff]; rfl
lemma isOpen_completionUnits (v : HeightOneSpectrum (𝓞 K)) : IsOpen (CompletionUnits v : Set (FinitePlaceCompletion v)ˣ) := by
  have : (CompletionUnits v : Set (FinitePlaceCompletion v)ˣ) = (fun a : (FinitePlaceCompletion v)ˣ => Valued.v (a : FinitePlaceCompletion v)) ⁻¹' {1} := Set.ext fun _ => mem_completionUnits_iff_valued
  rw [this]
  exact (WithZeroTopology.isOpen_iff.2 (.inl (by simp))).preimage ((cont_val v).comp Units.continuous_val)
lemma isCompact_completionUnits (v : HeightOneSpectrum (𝓞 K)) : IsCompact (CompletionUnits v : Set (FinitePlaceCompletion v)ˣ) := by
  rw [Units.isEmbedding_val₀.isCompact_iff]
  refine (compact_O v).of_isClosed_subset ?_ (by rintro _ ⟨a, ha, rfl⟩; exact (mem_completionUnits_iff_valued.1 ha).le)
  convert isClosed_eq (cont_val v) (continuous_const (y := 1)) using 1
  ext x
  exact ⟨by rintro ⟨a, ha, rfl⟩; exact mem_completionUnits_iff_valued.1 ha,
    fun h => ⟨Units.mk0 x (by rintro rfl; simp at h), mem_completionUnits_iff_valued.2 h, rfl⟩⟩
lemma split {π : (FinitePlaceCompletion v)ˣ} (h : od π = 1) (a : (FinitePlaceCompletion v)ˣ) : a * π ^ (-od a) ∈ CompletionUnits v := by
  rw [mem_completionUnits_iff_ord, completion_ord_mul, completion_ord_zpow, h]; ring
lemma finiteIndex_of_isOpen_of_uniformizer_mem₂ {U : Subgroup (FinitePlaceCompletion v)ˣ} (hU : IsOpen (U : Set (FinitePlaceCompletion v)ˣ)) {π : (FinitePlaceCompletion v)ˣ} (h : od π = 1)
    (hp : π ∈ U) : U.FiniteIndex := by
  have := QuotientGroup.discreteTopology hU
  have h1 := ((isCompact_completionUnits v).image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete
  have : Finite ((FinitePlaceCompletion v)ˣ ⧸ U) := Set.finite_univ_iff.1 (h1.subset fun y _ => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨_, split h a, QuotientGroup.mk_mul_of_mem _ (zpow_mem hp _)⟩)
  exact Subgroup.finiteIndex_of_finite_quotient
lemma exists_isOpen_finiteIndex_inf_units_le {V : Subgroup (FinitePlaceCompletion v)ˣ} (hV : IsOpen (V : Set (FinitePlaceCompletion v)ˣ)) :
    ∃ U : Subgroup (FinitePlaceCompletion v)ˣ, IsOpen (U : Set (FinitePlaceCompletion v)ˣ) ∧ U.FiniteIndex ∧ ∀ a ∈ U, a ∈ CompletionUnits v → a ∈ V := by
  obtain ⟨π, hπ⟩ := ex_pi v
  have ho := Subgroup.isOpen_mono (le_sup_left : V ⊓ CompletionUnits v ≤ V ⊓ CompletionUnits v ⊔ Subgroup.zpowers π)
    (hV.inter (isOpen_completionUnits v))
  refine ⟨_, ho, finiteIndex_of_isOpen_of_uniformizer_mem₂ ho hπ (Subgroup.mem_sup_right (Subgroup.mem_zpowers π)), fun a ha h0 => ?_⟩
  obtain ⟨b, hb, _, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
  rw [mem_completionUnits_iff_ord, completion_ord_mul, completion_ord_zpow, hπ, mem_completionUnits_iff_ord.1 hb.2, zero_add, mul_one] at h0
  simpa [h0] using hb.1
def PrincipalUnits₅ (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : Subgroup (FinitePlaceCompletion v)ˣ where
  carrier := {a | Valued.v (a : FinitePlaceCompletion v) = 1 ∧ Valued.v ((a : FinitePlaceCompletion v) - 1) ≤ exp n}
  one_mem' := by simp
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by
    rw [show ((a * b : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = a * (b - 1) + (a - 1) by push_cast; ring]
    exact Valuation.map_add_le _ (by rw [map_mul, ha.1, one_mul]; exact hb.2) ha.2⟩
  inv_mem' {a} ha := ⟨by simp [ha.1], by
    rw [show ((a⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = -(a⁻¹ * (a - 1)) by simp [mul_sub]]
    simpa [ha.1] using ha.2⟩
lemma isOpen_principalUnits₃ (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) : IsOpen (PrincipalUnits₅ v n : Set (FinitePlaceCompletion v)ˣ) := by
  have := (isOpen_completionUnits v).inter ((open_le v n).preimage (Units.continuous_val.sub (continuous_const (y := 1))))
  convert this using 1
  exact Set.ext fun a => and_congr_left' mem_completionUnits_iff_valued.symm
lemma exists_principalUnits_subset {s : Set (FinitePlaceCompletion v)ˣ} (hs : s ∈ 𝓝 1) : ∃ n, (PrincipalUnits₅ v n : Set (FinitePlaceCompletion v)ˣ) ⊆ s := by
  rw [Units.isEmbedding_val₀.nhds_eq_comap, mem_comap] at hs
  obtain ⟨t, ht, h⟩ := hs
  obtain ⟨n, hn⟩ := small v (((continuous_add_const (1 : FinitePlaceCompletion v)).tendsto' 0 1 (by simp)) ht)
  exact ⟨n, fun a ha => h (by simpa using hn _ ha.2)⟩
end abs
lemma no_small {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 / 2) : z = 1 := by
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ 2 ^ k - 1‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : z ^ 2 ^ (k + 1) - 1 = (z ^ 2 ^ k - 1) * (2 + (z ^ 2 ^ k - 1)) := by rw [pow_succ, pow_mul]; ring
      have h1 : 2 - ‖z ^ 2 ^ k - 1‖ ≤ ‖2 + (z ^ 2 ^ k - 1)‖ := by
        simpa using norm_sub_norm_le (2 : ℂ) (-(z ^ 2 ^ k - 1))
      rw [e, norm_mul, pow_succ]
      nlinarith [h (2 ^ k), norm_nonneg (z ^ 2 ^ k - 1)]
  by_contra hz
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ hp] at hk
  linarith [key k, h (2 ^ k)]
end WeilDeligneTheory.F
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
instance (x : Pt) : FiniteDimensional ℚ x.k := x.fd
instance (x : Pt) : x.P.IsMaximal := x.max
section ab
variable {H : Subgroup G}
lemma toAb_mul (a b : H) : toAb (a * b) = toAb a * toAb b := rfl
lemma toAb_inv (a : H) : toAb a⁻¹ = (toAb a)⁻¹ := rfl
lemma toAb_one : toAb (1 : H) = 1 := rfl
lemma toAb_zpow (a : H) (n : ℤ) : toAb (a ^ n) = toAb a ^ n := QuotientGroup.mk_zpow _ _ _
lemma toAb_surj (a : Ab H) : ∃ g, a = toAb g := (QuotientGroup.mk_surjective a).imp fun _ h => h.symm
lemma toAb_eq {a b : H} : toAb a = toAb b ↔ a⁻¹ * b ∈ (commutator H).topologicalClosure :=
  QuotientGroup.eq
lemma toAb_comm (a b : H) : toAb (a * b * a⁻¹ * b⁻¹) = 1 := by
  simp only [toAb_mul, toAb_inv]; rw [mul_comm (toAb a)]; group
lemma mem_of_toAb {V : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (hN : H ⊓ Gal N ≤ V)
    (hc : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ V) {a b : H} (h : toAb a = toAb b) :
    (a : G)⁻¹ * b ∈ V := by
  have ho : IsOpen (V.subgroupOf H : Set H) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf H)
    (fun g hg => hN ⟨g.2, hg⟩) ((isOpen_Gal N).preimage continuous_subtype_val)
  exact Subgroup.topologicalClosure_minimal (t := V.subgroupOf H) _
    (Subgroup.commutator_le.2 fun a _ b _ => hc a a.2 b b.2) (Subgroup.isClosed_of_isOpen _ ho) (toAb_eq.1 h)
lemma sep {g : H} (hg : toAb g ≠ 1) : ∃ (V : Subgroup G) (N : Fld), FiniteDimensional ℚ N ∧ V ≤ H ∧
    H ⊓ Gal N ≤ V ∧ (∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ V) ∧ (g : G) ∉ V := by
  let C := (commutator H).topologicalClosure
  have h1 : g ∉ C := fun h => hg ((QuotientGroup.eq_one_iff _).2 h)
  have h2 : (C : Set H)ᶜ ∈ 𝓝 g := (Subgroup.isClosed_topologicalClosure _).isOpen_compl.mem_nhds h1
  rw [nhds_subtype_eq_comap, mem_comap] at h2
  obtain ⟨t, ht, h2⟩ := h2
  obtain ⟨N, hN, h3⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1
    ((continuous_const_mul (g : G)).tendsto' 1 g (mul_one _) ht)
  refine ⟨(C ⊔ (Gal N).subgroupOf H).map H.subtype, N, hN, Subgroup.map_subtype_le _,
    fun a ha => ⟨⟨a, ha.1⟩, Subgroup.mem_sup_right ha.2, rfl⟩, fun a ha b hb =>
    ⟨_, Subgroup.mem_sup_left ((QuotientGroup.eq_one_iff _).1 (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩)), rfl⟩, ?_⟩
  rintro ⟨g', h, e⟩
  obtain rfl : g' = g := Subtype.ext e
  obtain ⟨c, hc, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 h
  exact h2 (a := c) (by simpa using h3 (inv_mem hn : (n : G)⁻¹ ∈ Gal N)) hc
lemma exists_fld' {V : Subgroup G} {k N : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ N]
    (hH : H ≤ Gal k) (hV : V ≤ H) (hN : H ⊓ Gal N ≤ V) :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ k ≤ L ∧ V ≤ Gal L ∧ ∀ D : Subgroup G, V ≤ D → D ⊓ Gal k ≤ H →
      D ⊓ Gal L ≤ V := by
  obtain ⟨M, hM, le, nm⟩ := exists_normal (k ⊔ N)
  have : (Gal M).Normal := ⟨fun x hx g => nm g x hx⟩
  have hk : Gal M ≤ Gal k := Gal_anti (le_sup_left.trans le)
  obtain ⟨L, hL, e⟩ := fld_of_sub (V ⊔ Gal M) hM le_sup_right
  refine ⟨L, hL, fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (sup_le (hV.trans hH) hk (e.le hg)) x hx,
    e ▸ le_sup_left, fun D h1 h2 g hg => ?_⟩
  obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le hg.2)
  exact mul_mem ha (hN ⟨h2 ⟨(mul_mem_cancel_left (h1 ha)).1 hg.1, hk hn⟩, Gal_anti (le_sup_right.trans le) hn⟩)
end ab

variable {x y : Pt}
lemma ab_D (h : x.IsLocalExtension y) : y.D = x.D ⊓ Gal y.k := by
  rw [Pt.D, Pt.D, AutomorphyLiftingStatement.loc, AutomorphyLiftingStatement.loc, h.2, inf_assoc, inf_eq_right.2 (Gal_anti h.1)]
lemma exists_pt (x : Pt) {V : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (hV : V ≤ x.D)
    (hN : x.D ⊓ Gal N ≤ V) : ∃ y, x.IsLocalExtension y ∧ y.D = V := by
  obtain ⟨L, hL, h1, h2, h3⟩ := exists_fld' loc_le hV hN
  exact ⟨ptP L hL x.P x.max, ⟨h1, rfl⟩, le_antisymm (h3 _ (hV.trans inf_le_left) le_rfl)
    (le_inf (hV.trans inf_le_left) h2)⟩
lemma exists_abelian_not_mem_of_toAb_ne_one₂ {g : x.D} (hg : toAb g ≠ 1) : ∃ y, x.Ab y ∧ (g : G) ∉ y.D := by
  obtain ⟨V, N, _, h1, h2, h3, h4⟩ := sep hg
  obtain ⟨y, hy, rfl⟩ := exists_pt x h1 h2
  exact ⟨y, ⟨hy, h3⟩, h4⟩
lemma ab_mem (h : x.Ab y) {a b : x.D} (e : toAb a = toAb b) : (a : G)⁻¹ * b ∈ y.D :=
  mem_of_toAb (ab_D h.1).ge h.2 e
lemma ab_self (x : Pt) : x.Ab x := ⟨⟨le_rfl, rfl⟩, fun _ ha _ hb =>
  mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)⟩
lemma ab_sup {y' : Pt} (h : x.Ab y) (h' : x.Ab y') : ∃ z, x.Ab z ∧ z.D ≤ y.D ∧ z.D ≤ y'.D := by
  have e : ∀ g, g ∈ (ptP (y.k ⊔ y'.k) inferInstance x.P x.max).D ↔ g ∈ y.D ∧ g ∈ y'.D := fun g => by
    change g ∈ Dec x.P ∧ g ∈ Gal (y.k ⊔ y'.k) ↔ (g ∈ Dec y.P ∧ _) ∧ g ∈ Dec y'.P ∧ _
    rw [mem_Gal_sup, ← h.1.2, ← h'.1.2]; tauto
  exact ⟨ptP (y.k ⊔ y'.k) inferInstance x.P x.max, ⟨⟨h.1.1.trans le_sup_left, rfl⟩, fun a ha b hb => (e _).2 ⟨h.2 a ha b hb, h'.2 a ha b hb⟩⟩,
    fun g hg => ((e g).1 hg).1, fun g hg => ((e g).1 hg).2⟩
lemma q_mem (x : Pt) : (x.q : Zb) ∈ x.P := by
  rw [← nat_mem_under x.k, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  have := fin_res x.k x.P
  let _ := Fintype.ofFinite (𝓞 x.k ⧸ x.P.under (𝓞 x.k))
  rw [Pt.q, GaloisComparison.qq, Nat.card_eq_fintype_card]; exact Nat.cast_card_eq_zero _
lemma exists_unr (x : Pt) {N : ℕ} (hN : N ≠ 0) : ∃ y, x.IsLocalExtension y ∧ LocalInertiaGroup x.k x.P ≤ y.D ∧
    ∀ w ∈ x.W, w ∈ y.D → (N : ℤ) ∣ deg x.k x.P w := by
  have hq : 1 < x.q := one_lt_residueCard₁₃ _ _
  have hr : 0 < x.q ^ N - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hN hq)
  have : NeZero (x.q ^ N - 1) := ⟨hr.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (x.q ^ N - 1)
  let ζ : Zb := ⟨z, hz.isIntegral hr⟩
  have h1 : ζ ^ (x.q ^ N - 1) = 1 := RingOfIntegers.ext hz.pow_eq_one
  have hP : ((x.q ^ N - 1 : ℕ) : Zb) ∉ x.P := fun h => x.max.ne_top (by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one] at h
    rw [Ideal.eq_top_iff_one]
    simpa using x.P.sub_mem (x.P.pow_mem_of_mem (q_mem x) N (Nat.pos_of_ne_zero hN)) h)
  have hI : ∀ g ∈ LocalInertiaGroup x.k x.P, g z = z := fun g hg =>
    congrArg (fun t : Zb => (t : Qb)) (inertia_smul_rootOfUnity₃ hP h1 hg.1)
  obtain ⟨φ, hφ⟩ := ex_frob x.k x.P
  have hF : ∀ j : ℕ, (φ ^ j) z = z ^ x.q ^ j := fun j => by
    refine congrArg (fun t : Zb => (t : Qb)) (kummer_eq (y' := φ ^ j • ζ) (y := ζ ^ x.q ^ j) hP
      (fun h => x.max.ne_top ?_) (by rw [← smul_pow', h1, smul_one, pow_right_comm, h1, one_pow])
      (Ideal.Quotient.eq.1 (frob_pow hφ j ζ)))
    rw [Ideal.eq_top_iff_one, ← one_pow (x.q ^ j), ← h1, pow_right_comm]
    exact x.P.pow_mem_of_mem h _ hr
  have := fd_adjoin z
  refine ⟨ptP (x.k ⊔ IntermediateField.adjoin ℚ {z}) inferInstance x.P x.max, ⟨le_sup_left, rfl⟩,
    fun g hg => ⟨Ine_le_Dec _ hg.1, mem_Gal_sup.2 ⟨hg.2, mem_Gal_adjoin.2 (hI g hg)⟩⟩, fun w hw h => ?_⟩
  let S := MulAction.stabilizer G z
  have a1 : φ ^ deg x.k x.P w ∈ S := by
    have := mul_mem (show w ∈ S from mem_Gal_adjoin.1 (mem_Gal_sup.1 h.2).2)
      (inv_mem (show _ ∈ S from hI _ (frob_dec hφ hw)))
    simpa using this
  have a2 : φ ^ (N : ℤ) ∈ S := by
    rw [zpow_natCast]; change (φ ^ N) z = z
    rw [hF, ← Nat.sub_add_cancel (Nat.one_le_pow N _ (by omega : 0 < x.q)), pow_succ, hz.pow_eq_one, one_mul]
  have hN' : (0 : ℤ) < N := by omega
  obtain ⟨r, hr'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (deg x.k x.P w) hN'.ne')
  have a3 : φ ^ r ∈ S := by
    rw [← zpow_natCast, ← hr', Int.emod_def, zpow_sub, zpow_mul]
    exact mul_mem a1 (inv_mem (zpow_mem a2 _))
  have a4 : z ^ (x.q ^ r - 1) = 1 := by
    refine mul_right_cancel₀ (hz.ne_zero hr.ne') ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow r _ (by omega)), ← hF, one_mul]; exact a3
  have a5 : r < N := by have := Int.emod_lt_of_pos (deg x.k x.P w) hN'; omega
  have a6 := Nat.eq_zero_of_dvd_of_lt (hz.dvd_of_pow_eq_one _ a4)
    (Nat.sub_lt_sub_right (Nat.one_le_pow r _ (by omega)) (Nat.pow_lt_pow_right hq a5))
  have a7 : r = 0 := by_contra fun h => by have := Nat.one_lt_pow h hq; omega
  exact Int.dvd_of_emod_eq_zero (by rw [hr', a7]; rfl)

def inc (h : x.k ≤ y.k) : x.k →+* y.k := (IntermediateField.inclusion h).toRingHom
lemma isExt_iff (h : x.k ≤ y.k) {f} : x.IsExt y f ↔ Ex (inc h) f :=
  and_congr_right' ⟨fun H a => H a _ rfl, fun H a b e => by
    rw [H, show inc h a = b from Subtype.ext e]⟩
lemma liesOver_of_smul_eq (c : x.k →+* y.k) (s : G) (hc : ∀ a, (c a : Qb) = s a) (hP : y.P = s • x.P) : PlaceLiesOverAlong₂ c x.v y.v := by
  ext a
  rw [Ideal.mem_comap, ← x.ov, ← y.ov, hP, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap,
    show algebraMap (𝓞 y.k) Zb (RingOfIntegers.mapRingHom c a) = s • algebraMap _ Zb a from
      RingOfIntegers.ext (hc a)]
  exact Ideal.smul_mem_pointwise_smul_iff
lemma liesOver_inclusion_of_le (h : x.IsLocalExtension y) : PlaceLiesOverAlong₂ (inc h.1) x.v y.v := liesOver_of_smul_eq _ 1 (fun _ => rfl) (by rw [one_smul, h.2])
theorem ext (x y : Pt) (h : x.IsLocalExtension y) : ∃! f, x.IsExt y f := by
  simp only [isExt_iff h.1]
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le h).ex
  exact ⟨f, hf, fun g hg => hg.uniq hf⟩
lemma localNorm_eq₂ (h : x.k ≤ y.k) {f : x.K →+* y.K} (hf : Ex (inc h) f) (b : y.K) :
    x.nm y b = (letI := f.toAlgebra; Algebra.norm x.K b) := by
  have h1 : ∃ f, x.IsExt y f := ⟨f, (isExt_iff h).2 hf⟩
  rw [Pt.nm, dif_pos h1, ((isExt_iff h).1 h1.choose_spec).uniq hf]
lemma tr_eq (h : x.k ≤ y.k) {f : x.K →+* y.K} (hf : Ex (inc h) f) (b : y.K) :
    x.tr y b = (letI := f.toAlgebra; Algebra.trace x.K y.K b) := by
  have h1 : ∃ f, x.IsExt y f := ⟨f, (isExt_iff h).2 hf⟩
  rw [Pt.tr, dif_pos h1, ((isExt_iff h).1 h1.choose_spec).uniq hf]
lemma exists_localNorm_hom (h : x.IsLocalExtension y) : ∃ n : y.Kˣ →* x.Kˣ, ∀ b, (n b : x.K) = x.nm y b := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le h).ex
  let _ := f.toAlgebra
  exact ⟨Units.map (Algebra.norm x.K), fun b => (localNorm_eq₂ h.1 hf b).symm⟩
abbrev mvP (x : Pt) (P' : Ideal Zb) (hP' : P'.IsMaximal) (ho' : P'.under (𝓞 x.k) = x.v.asIdeal) : Pt :=
  ⟨x.k, x.fd, x.v, P', hP', ho'⟩
lemma localNorm_conj {y' : Pt} (h : x.IsLocalExtension y) (s : G) (σ : y.k ≃+* y'.k) (hσ : ∀ a, (σ a : Qb) = s a)
    (hP : y'.P = s • y.P) {P' hP' ho'} (h' : (mvP x P' hP' ho').IsLocalExtension y')
    (hs : s ∈ Gal x.k) : ∃ F : y.K ≃+* y'.K, ∀ b, (mvP x P' hP' ho').nm y' (F b) = x.nm y b := by
  obtain ⟨F, hF⟩ := PlaceLiesOverAlong₂.equiv (liesOver_of_smul_eq σ.toRingHom s hσ hP)
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le h).ex
  have hc := hF.comp hf
  rw [show σ.toRingHom.comp (inc h.1) = inc h'.1 from RingHom.ext fun a => Subtype.ext
    ((hσ _).trans (mem_Gal.1 hs _ a.2))] at hc
  refine ⟨F, fun b => ?_⟩
  rw [localNorm_eq₂ h'.1 hc, localNorm_eq₂ h.1 hf]
  let _ := f.toAlgebra
  let _ := (F.toRingHom.comp f).toAlgebra
  exact Algebra.norm_eq_of_algEquiv (AlgEquiv.ofRingEquiv (f := F) fun _ => rfl) b
end WeilDeligneTheory.F
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
section abs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w}
lemma Ex.smul (hf : Ex c f) : letI := f.toAlgebra; ContinuousSMul (FinitePlaceCompletion v) (FinitePlaceCompletion w) :=
  letI := f.toAlgebra
  ⟨by simp only [Algebra.smul_def]; exact (hf.1.comp continuous_fst).mul continuous_snd⟩
lemma Ex.fin (hf : Ex c f) : letI := f.toAlgebra; Module.Finite (FinitePlaceCompletion v) (FinitePlaceCompletion w) := by
  let _ := f.toAlgebra
  let _ := c.toAlgebra
  have := hf.smul
  have : IsScalarTower K (FinitePlaceCompletion v) (FinitePlaceCompletion w) := .of_algebraMap_eq fun a => (hf.2 a).symm
  infer_instance
lemma Ex.tr_cont (hf : Ex c f) : letI := f.toAlgebra; Continuous (Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w)) := by
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  exact LinearMap.continuous_of_finiteDimensional _
lemma Ex.tr_surj (hf : Ex c f) : letI := f.toAlgebra; Function.Surjective (Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w)) := by
  let _ := f.toAlgebra
  have := hf.fin
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  exact Algebra.trace_surjective _ _
lemma int_le {a : FinitePlaceCompletion v} (h : IsIntegral ℤ a) : Valued.v a ≤ 1 :=
  (Valuation.Integers.mem_of_integral (HeightOneSpectrum.adicCompletionIntegers.integers K v)
    h.tower_top : a ∈ Valued.v.integer)
lemma int_dense {p : Set (FinitePlaceCompletion v)} (hp : IsClosed p) (h : ∀ a : 𝓞 K, algebraMap K (FinitePlaceCompletion v) a ∈ p) {x : FinitePlaceCompletion v}
    (hx : Valued.v x ≤ 1) : x ∈ p := by
  by_contra hn
  obtain ⟨n, hn⟩ := small v (((continuous_add_const x).tendsto' 0 x (by simp)) (hp.isOpen_compl.mem_nhds hn))
  obtain ⟨a, ha⟩ := (HeightOneSpectrum.denseRange_algebraMap K v).mem_nhds
    (((open_le v (min n 0)).preimage (continuous_sub_right x)).mem_nhds (x := x) (by simp))
  have ha' : Valued.v (algebraMap K (FinitePlaceCompletion v) a - x) ≤ exp (min n 0) := ha
  have h1 : v.valuation K a ≤ 1 := by
    rw [← val_alg, ← sub_add_cancel (algebraMap K (FinitePlaceCompletion v) a) x]
    exact Valuation.map_add_le _ (ha'.trans (exp_le_exp.2 (min_le_right _ _))) hx
  obtain ⟨b, hb⟩ := v.exists_valuation_sub_lt_of_integer h1 (Units.mk0 (exp n) exp_ne_zero)
  refine hn (algebraMap K (FinitePlaceCompletion v) b - x) ?_ (by simpa using h b)
  rw [← sub_add_sub_cancel _ (algebraMap K (FinitePlaceCompletion v) a)]
  refine Valuation.map_add_le _ ?_ (ha'.trans (exp_le_exp.2 (min_le_left _ _)))
  rw [← map_sub, val_alg]; exact hb.le
lemma Ex.tr_int (hf : Ex c f) {b : FinitePlaceCompletion w} (hb : Valued.v b ≤ 1) :
    letI := f.toAlgebra; Valued.v (Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w) b) ≤ 1 := by
  let _ := f.toAlgebra
  have := hf.fin
  have : IsScalarTower ℤ (FinitePlaceCompletion v) (FinitePlaceCompletion w) := AddCommGroup.intIsScalarTower
  refine int_dense ((closed_le v 1).preimage hf.tr_cont) (fun a => int_le ?_) hb
  exact Algebra.isIntegral_trace (a.isIntegral_coe.algebraMap)
end abs
variable {x y : Pt}
lemma tr_hom (h : x.IsLocalExtension y) : ∃ t : y.K →+ x.K, Continuous t ∧ Function.Surjective t ∧
    (∀ b, Valued.v b ≤ 1 → Valued.v (t b) ≤ 1) ∧ ∀ b, t b = x.tr y b := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le h).ex
  let _ := f.toAlgebra
  exact ⟨(Algebra.trace x.K y.K).toAddMonoidHom, hf.tr_cont, hf.tr_surj, fun _ => hf.tr_int,
    fun b => (tr_eq h.1 hf b).symm⟩
lemma fin_ext (h : x.k ≤ y.k) {f : x.K →+* y.K} (hf : x.IsExt y f) :
    letI := f.toAlgebra; Module.Finite x.K y.K := ((isExt_iff h).1 hf).fin
end WeilDeligneTheory.F
namespace WeilDeligneTheory
theorem trGood : T.TrGood := fun x y h ψ hψ => by
  obtain ⟨t, h1, h2, -, h3⟩ := F.tr_hom h
  refine ⟨ψ.compAddMonoidHom t, ⟨hψ.1.comp h1, fun e => hψ.2 ?_⟩, fun b => congrArg ψ (h3 b)⟩
  ext a
  obtain ⟨b, rfl⟩ := h2 a
  exact congrArg _ (DFunLike.congr_fun e b)
end WeilDeligneTheory
end
end
section
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
variable {x y : Pt} {φ : x.Kˣ →* Ab x.D}
lemma phi_spec (h : LocRec) (x : Pt) : IsPhiL x (localArtinMap₂ x) := Classical.epsilon_spec (h x).exists
lemma inv_mul_mem_localInertiaGroup_of_toAb_eq (h : IsPhiL x φ) {a b : x.D} (e : toAb a = toAb b) : (a : G)⁻¹ * b ∈ LocalInertiaGroup x.k x.P := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  have h1 := h.1 π F (completion_ord_eq_iff.1 hπ) hF
  have h2 := h.1 π (F * (a⁻¹ * b)) (completion_ord_eq_iff.1 hπ) (by rw [toAb_mul, toAb_mul, toAb_inv, e, hF]; simp)
  simpa using (isDeg_iff h1).1 (frob_iff.1 h2)
lemma phi_deg (h : IsPhiL x φ) {a : x.Kˣ} {g : x.D} (e : φ a = toAb g) : IsDeg x.k x.P g (od a) := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  obtain ⟨F', hF'⟩ := toAb_surj (φ (a * π ^ (1 - od a)))
  have h1 := h.1 π F (completion_ord_eq_iff.1 hπ) hF
  have h2 := h.1 _ F' (completion_ord_eq_iff.1 (by rw [completion_ord_mul, completion_ord_zpow, hπ]; ring)) hF'
  have h3 : toAb (F' * F ^ (od a - 1)) = toAb g := by
    rw [toAb_mul, toAb_zpow, ← hF, ← hF', ← e, ← map_zpow, ← map_mul, mul_assoc, ← zpow_add]; simp
  have h4 : IsDeg x.k x.P ((F : G) ^ (od a - 1)) (od a - 1) := (isDeg_iff h1).2 (by simp)
  have := ((frob_iff.1 h2).mul h4).mul (isDeg_zero.2 (inv_mul_mem_localInertiaGroup_of_toAb_eq h h3))
  simpa [mul_assoc] using this
lemma exists_isOpen_normGroup (hE : LocEx) (h : x.Ab y) : ∃ U : Subgroup x.Kˣ, (U : Set x.Kˣ) = x.LocalNormGroup y ∧
    IsOpen (U : Set x.Kˣ) := by
  obtain ⟨n, hn⟩ := exists_localNorm_hom h.1
  have : (n.range : Set x.Kˣ) = x.LocalNormGroup y := Set.ext fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, e ▸ hn b⟩, fun ⟨b, e⟩ => ⟨b, Units.ext ((hn b).trans e.symm)⟩⟩
  exact ⟨_, this, ((hE x _).1 ⟨y, h, this⟩).1⟩
lemma cut (hE : LocEx) (h : IsPhiL x φ) {V : Subgroup x.Kˣ} (hV : IsOpen (V : Set x.Kˣ)) :
    ∃ y, x.Ab y ∧ ∀ a (g : x.D), φ a = toAb g → (g : G) ∈ y.D → (g : G) ∈ LocalInertiaGroup x.k x.P → a ∈ V := by
  obtain ⟨U, h1, h2, h3⟩ := exists_isOpen_finiteIndex_inf_units_le hV
  obtain ⟨y, hy, e⟩ := (hE x U).2 ⟨h1, h2⟩
  refine ⟨y, hy, fun a g ea hg hI => h3 a ?_ ((phi_deg h ea).uniq (isDeg_zero.2 hI))⟩
  rw [← SetLike.mem_coe, e]; exact ((h.2 y hy).1 a g ea).1 hg
lemma phi_inj (hE : LocEx) (h : IsPhiL x φ) : Function.Injective φ :=
  (injective_iff_map_eq_one _).2 fun a ha => by_contra fun hn => by
    obtain ⟨n, hn'⟩ := exists_principalUnits_subset (isOpen_compl_singleton.mem_nhds (Ne.symm hn : (1 : x.Kˣ) ∈ ({a}ᶜ : Set _)))
    obtain ⟨y, -, hy⟩ := cut hE h (isOpen_principalUnits₃ x.v n)
    exact hn' (hy a 1 ha (one_mem _) (one_mem _)) rfl
lemma unit_mod (h : IsPhiL x φ) (hy : x.Ab y) {σ : x.D} (hσ : (σ : G) ∈ LocalInertiaGroup x.k x.P) :
    ∃ u ∈ CompletionUnits x.v, ∃ g : x.D, φ u = toAb g ∧ (g : G)⁻¹ * σ ∈ y.D := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  have := finiteIndex_gal_of_finiteDimensional y.k
  obtain ⟨N, hN, -, hFN⟩ := (Gal y.k).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero F
  obtain ⟨z, hz, h1, h2⟩ := exists_unr x hN.ne'
  obtain ⟨t, ht, l1, l2⟩ := ab_sup hy ⟨hz, fun a ha b hb => h1 (by
    simpa using inv_mul_mem_localInertiaGroup_of_toAb_eq h (toAb_one.trans (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩).symm))⟩
  obtain ⟨a, g, e, hg⟩ := (h.2 t ht).2 σ
  have d := (phi_deg h e).inv.mul (isDeg_zero.2 hσ)
  obtain ⟨m, hm⟩ := h2 _ (mem_weilGroup_iff_exists_isDeg.2 ⟨_, d⟩) (l2 hg)
  rw [d.deg_eq, add_zero] at hm
  refine ⟨_, split hπ a, F ^ (-od a) * g, by rw [map_mul, map_zpow, hF, e, toAb_mul, toAb_zpow, mul_comm], ?_⟩
  have hn : ((g⁻¹ * F ^ (-od a) * g : x.D) : G) ∈ y.D := by
    have a1 : ((F ^ (-od a) : x.D) : G) ∈ y.D := by
      rw [hm, zpow_mul, ab_D hy.1]
      exact ⟨Subtype.property _, zpow_mem (K := Gal y.k) (x := ((F ^ (N : ℤ) : x.D) : G)) (by simpa using hFN) m⟩
    simpa [mul_assoc] using mul_mem (hy.2 _ (inv_mem g.2) _ (F ^ (-od a)).2) a1
  simpa [mul_assoc] using mul_mem (inv_mem hn) (l1 hg)
lemma unit_surj (hE : LocEx) (h : IsPhiL x φ) {σ : x.D} (hσ : (σ : G) ∈ LocalInertiaGroup x.k x.P) :
    ∃ u, φ u = toAb σ := by
  by_contra! hn
  have : ∃ y, x.Ab y ∧ ∀ u ∈ (CompletionUnits x.v : Set x.Kˣ), ∀ g : x.D, φ u = toAb g → (g : G)⁻¹ * σ ∉ y.D := by
    refine (isCompact_completionUnits x.v).induction_on ⟨x, ab_self x, by simp⟩
      (fun s t l ⟨y, a, b⟩ => ⟨y, a, fun u hu => b u (l hu)⟩) (fun s t ⟨y, a, b⟩ ⟨y', a', b'⟩ => ?_)
      fun u _ => ?_
    · obtain ⟨z, c, l, l'⟩ := ab_sup a a'
      exact ⟨z, c, fun u hu g e m => hu.elim (fun hu => b u hu g e (l m)) fun hu => b' u hu g e (l' m)⟩
    obtain ⟨g, e⟩ := toAb_surj (φ u)
    obtain ⟨y, a, b⟩ := exists_abelian_not_mem_of_toAb_ne_one₂ (g := g⁻¹ * σ) fun e' => hn u (by
      rw [toAb_mul, toAb_inv, inv_mul_eq_one] at e'; rw [e, e'])
    obtain ⟨U, e1, o⟩ := exists_isOpen_normGroup hE a
    refine ⟨(u⁻¹ * ·) ⁻¹' U, mem_nhdsWithin_of_mem_nhds ((o.preimage (continuous_const_mul _)).mem_nhds
      (by simp)), y, a, fun u' hu' g' e' m => b ?_⟩
    have := ((h.2 y a).1 (u⁻¹ * u') (g⁻¹ * g') (by rw [map_mul, map_inv, e, e']; rfl)).2 (e1 ▸ hu')
    simpa [mul_assoc] using mul_mem this m
  obtain ⟨y, a, b⟩ := this
  obtain ⟨u, hu, g, e, m⟩ := unit_mod h a hσ
  exact b u hu g e m
lemma W_surj (hE : LocEx) (h : IsPhiL x φ) {g : x.D} (hg : (g : G) ∈ x.W) : ∃ a, φ a = toAb g := by
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨F, hF⟩ := toAb_surj (φ π)
  obtain ⟨u, hu⟩ := unit_surj hE h (σ := (F ^ deg x.k x.P g)⁻¹ * g) (frob_dec (h.1 π F (completion_ord_eq_iff.1 hπ) hF) hg)
  exact ⟨π ^ deg x.k x.P g * u, by rw [map_mul, map_zpow, hu, hF, toAb_mul, toAb_inv, toAb_zpow]; simp⟩
def weilGroupInclusion (x : Pt) : x.W →* x.D := Subgroup.inclusion weilGroup_le_loc
lemma rec_spec (h : CFT) (x : Pt) (w : x.W) (g : x.D) (e : (g : G) = w) :
    localArtinMap₂ x (weilReciprocityMap x w) = (toAb g)⁻¹ := by
  have hp := phi_spec h.lr x
  choose r hr using fun w : x.W => W_surj h.le hp (g := (weilGroupInclusion x w)⁻¹) (inv_mem w.2)
  refine Classical.epsilon_spec (p := fun r : x.W →* x.Kˣ =>
    ∀ (w : x.W) (g : x.D), (g : G) = w → localArtinMap₂ x (r w) = (toAb g)⁻¹) ⟨MonoidHom.mk' r fun a b =>
      phi_inj h.le hp ?_, fun w g e => ?_⟩ w g e
  · rw [map_mul, hr, hr, hr, map_mul, mul_inv_rev, toAb_mul, mul_comm]
  · exact (hr w).trans (by rw [show g = weilGroupInclusion x w from Subtype.ext e]; rfl)
lemma localArtinMap_weilReciprocityMap (h : CFT) (x : Pt) (w : x.W) : localArtinMap₂ x (weilReciprocityMap x w) = toAb (weilGroupInclusion x w)⁻¹ := rec_spec h x w _ rfl
lemma rec_surj (h : CFT) (x : Pt) : Function.Surjective (weilReciprocityMap x) := fun a => by
  obtain ⟨g, e⟩ := toAb_surj (localArtinMap₂ x a)
  exact ⟨⟨_, inv_mem (mem_weilGroup_iff_exists_isDeg.2 ⟨_, phi_deg (phi_spec h.lr x) e⟩)⟩, phi_inj h.le (phi_spec h.lr x)
    ((rec_spec h x _ g⁻¹ rfl).trans (by rw [toAb_inv, inv_inv, e]))⟩
lemma ord_weilReciprocityMap (h : CFT) (x : Pt) (w : x.W) : od (weilReciprocityMap x w) = -deg x.k x.P w :=
  (phi_deg (phi_spec h.lr x) (localArtinMap_weilReciprocityMap h x w)).uniq (isDeg_deg w.2).inv
lemma rec_val (h : CFT) (x : Pt) (w : x.W) : Valued.v (weilReciprocityMap x w : x.K) = exp (deg x.k x.P w) := by
  rw [completion_valued_eq_exp_neg_ord₂, ord_weilReciprocityMap h, neg_neg]
lemma rec_norm (h : CFT) (x y : Pt) (hl : x.IsLocalExtension y) (w : x.W) (w' : y.W) (e : (w : G) = w') :
    (weilReciprocityMap x w : x.K) = x.nm y (weilReciprocityMap y w') := by
  obtain ⟨n, hn⟩ := exists_localNorm_hom hl
  rw [← hn]; congr 1
  refine phi_inj h.le (phi_spec h.lr x) ((localArtinMap_weilReciprocityMap h x w).trans
    (h.ln x y hl _ _ _ _ ?_ (hn _) (localArtinMap_weilReciprocityMap h y w')).symm)
  exact congrArg Inv.inv e
end WeilDeligneTheory.F
end
end
