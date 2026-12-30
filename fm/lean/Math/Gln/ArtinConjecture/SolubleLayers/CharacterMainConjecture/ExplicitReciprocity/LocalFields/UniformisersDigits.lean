import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Defs
noncomputable section
open Filter Topology IsLocalRing
namespace ArtinSoluble.C.Rec.LF

section ultra
variable {F : Type} [NormedField F]

theorem exists_zpow {π : F} (ne : π ≠ 0) (lt : ‖π‖ < 1) (max : ∀ a : F, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) {a : F} (h : a ≠ 0) :
    ∃ j : ℤ, ‖a‖ = ‖π‖ ^ j := by
  have h0 := norm_pos_iff.2 ne
  obtain ⟨j, h1, h2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 h) ((one_lt_inv₀ h0).2 lt)
  rw [inv_zpow'] at h1 h2
  refine ⟨-j, le_antisymm ?_ h1⟩
  have := max (a / π ^ (-(j + 1))) (by rwa [norm_div, norm_zpow, div_lt_one (by positivity)])
  rw [norm_div, norm_zpow, div_le_iff₀ (by positivity), ← zpow_one_add₀ h0.ne'] at this
  convert this using 2; ring

theorem exists_pow {π : F} (ne : π ≠ 0) (lt : ‖π‖ < 1) (max : ∀ a : F, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) {a : F} (h : a ≠ 0)
    (h1 : ‖a‖ ≤ 1) : ∃ j : ℕ, ‖a‖ = ‖π‖ ^ j := by
  obtain ⟨j, hj⟩ := exists_zpow ne lt max h
  lift j to ℕ using (zpow_le_one_iff_right_of_lt_one₀ (norm_pos_iff.2 ne) lt).1 (hj ▸ h1)
  exact ⟨j, by simpa using hj⟩

variable [IsUltrametricDist F]

variable (F) in
def O : ValuationSubring F := (NormedField.valuation (K := F)).valuationSubring

theorem mem_O {x : F} : x ∈ O F ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem residue_eq_zero (x : O F) : residue (O F) x = 0 ↔ ‖(x : F)‖ < 1 :=
  (residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff F _)

theorem residue_eq (x y : O F) : residue (O F) x = residue (O F) y ↔ ‖(x - y : F)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero]; rfl

theorem norm_pow_sub_le {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (⟨x, hx⟩ : O F) ⟨y, hy⟩ n
  rw [show x ^ n - y ^ n = (x - y) * c from congrArg Subtype.val hc, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) c.2

theorem norm_pow_sub_lt {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (ne : x ≠ y) {n : ℕ}
    (hn : ‖(n : F)‖ < 1) : ‖x ^ n - y ^ n‖ < ‖x - y‖ := by
  obtain ⟨x, rfl⟩ : ∃ x' : O F, x' = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ x' : O F, x' = y := ⟨⟨y, hy⟩, rfl⟩
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_lt_of_lt_one_left (norm_sub_pos_iff.2 ne) ?_
  have h0 := (residue_eq_zero (n : O F)).2 (by simpa using hn)
  rw [map_natCast] at h0
  have := (residue_eq_zero (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i))).1 (by
    simp only [map_sum, map_mul, map_pow, (residue_eq x y).2 h, geom_sum₂_self, h0, zero_mul])
  simpa using this

theorem norm_sub_le_max (a b c : F) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  simpa using IsUltrametricDist.norm_add_le_max (a - b) (b - c)

theorem norm_le_of_near {a t : F} (h : ‖a‖ ≤ 1) (ht : ‖a - t‖ < 1) : ‖t‖ ≤ 1 := by
  simpa using (norm_sub_le_max t a 0).trans (max_le (norm_sub_rev a t ▸ ht.le) (by simpa using h))

theorem digit_unique {n : ℕ} (hn : ‖(n : F)‖ < 1) {a s t : F} (h : ‖a‖ ≤ 1) (hs : s ^ n = s ∧ ‖a - s‖ < 1)
    (ht : t ^ n = t ∧ ‖a - t‖ < 1) : s = t := by
  by_contra ne
  have := norm_pow_sub_lt (norm_le_of_near h hs.2) (norm_le_of_near h ht.2)
    ((norm_sub_le_max s a t).trans_lt (max_lt (norm_sub_rev a s ▸ hs.2) ht.2)) ne hn
  simp [hs.1, ht.1] at this

def B (c : F) : AddSubgroup F where
  carrier := {a | ‖a‖ ≤ ‖c‖}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

@[simp] theorem mem_B {a c : F} : a ∈ B c ↔ ‖a‖ ≤ ‖c‖ := Iff.rfl

theorem map_B {d : F} (hd : d ≠ 0) (c : F) : (B c).map (AddMonoidHom.mulLeft d) = B (d * c) := by
  ext a
  obtain ⟨a, rfl⟩ := mul_left_surjective₀ hd a
  simp [hd]

theorem relIndex_pow {c : F} (h0 : c ≠ 0) (h : ‖c‖ ≤ 1) (n : ℕ) :
    (B (c ^ n)).relIndex (B 1) = (B c).relIndex (B 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := AddSubgroup.relIndex_map_map_of_injective (f := AddMonoidHom.mulLeft c) (B (c ^ n)) (B 1)
      (mul_right_injective₀ h0)
    rw [map_B h0, map_B h0, mul_one] at this
    rw [pow_succ', pow_succ, ← ih, ← this, AddSubgroup.relIndex_mul_relIndex]
    · intro a (ha : ‖a‖ ≤ _)
      exact ha.trans (by simpa using mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (n := n) (norm_nonneg c) h))
    · exact fun a (ha : ‖a‖ ≤ _) => ha.trans (by simpa using h)

theorem relIndex_unif {π : F} (lt : ‖π‖ < 1) (max : ∀ a : F, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) :
    (B π).relIndex (B 1) = Nat.card (ResidueField (O F)) := by
  have h1 : B (1 : F) = (O F).subtype.toAddMonoidHom.range := by ext; simp [mem_O]
  have h2 : (B π).comap (O F).subtype.toAddMonoidHom = (residue (O F)).toAddMonoidHom.ker := by
    ext a
    exact ⟨fun h => (residue_eq_zero a).2 (lt_of_le_of_lt h lt), fun h => max _ ((residue_eq_zero a).1 h)⟩
  rw [h1, ← AddSubgroup.index_comap, h2]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ residue_surjective).toEquiv

theorem exists_digit [ProperSpace F] [Finite (ResidueField (O F))] {a : F} (h : ‖a‖ ≤ 1) :
    ∃! t : F, t ^ Nat.card (ResidueField (O F)) = t ∧ ‖a - t‖ < 1 := by
  have := Fintype.ofFinite (ResidueField (O F))
  rw [Nat.card_eq_fintype_card]
  set q := Fintype.card (ResidueField (O F))
  have hq : ‖(q : F)‖ < 1 := by
    simpa using (residue_eq_zero (q : O F)).1 (by rw [map_natCast]; exact FiniteField.cast_card_eq_zero _)
  have hc : IsCompact (Metric.ball a 1) :=
    Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball _ _) Metric.isBounded_ball
  obtain ⟨t, ht, hm⟩ := hc.exists_isMinOn (f := fun t => ‖t ^ q - t‖) ⟨a, by simp⟩ (by fun_prop)
  rw [mem_ball_iff_norm'] at ht
  have t1 := norm_le_of_near h ht
  have h1 : ‖t ^ q - t‖ < 1 := (residue_eq (⟨t, t1⟩ ^ q : O F) ⟨t, t1⟩).1 (by rw [map_pow, FiniteField.pow_card])
  suffices e : t ^ q = t from ⟨t, ⟨e, ht⟩, fun s hs => digit_unique hq h hs ⟨e, ht⟩⟩
  by_contra ne
  refine (norm_pow_sub_lt (by simpa using pow_le_one₀ (n := q) (norm_nonneg t) t1) t1 h1 ne hq).not_ge (hm ?_)
  exact mem_ball_iff_norm'.2 ((norm_sub_le_max a t _).trans_lt (max_lt ht (by rwa [norm_sub_rev])))

end ultra

theorem exists_frob (p : ℕ) [Fact p.Prime] {k l : Type} [Field k] [Finite k] [CharP k p] [Field l] (σ τ : k →+* l) :
    ∃ d : ℕ, ∀ a, τ a = σ a ^ p ^ d := by
  have := (σ.charP_iff_charP p).1 inferInstance
  let := ZMod.algebra k p
  let := ZMod.algebra l p
  let := σ.toAlgebra
  have : IsScalarTower (ZMod p) k l := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let τ' : k →ₐ[ZMod p] l := ⟨τ, fun r => RingHom.congr_fun (Subsingleton.elim (τ.comp (algebraMap _ k)) _) r⟩
  obtain ⟨d, hd⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k).2 (τ'.restrictNormal k)
  refine ⟨d, fun a => ?_⟩
  have : σ (τ'.restrictNormal k a) = τ a := τ'.restrictNormal_commutes k a
  rw [← this, ← hd, ← map_pow]
  simp [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom]

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
include p

theorem ultra : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]

theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

theorem norm_p_lt : ‖(p : K)‖ < 1 := by
  rw [norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem p_ne : (p : K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p]; simpa using hp.out.ne_zero

variable [FiniteDimensional ℚ_[p] K]

theorem proper : ProperSpace K := FiniteDimensional.proper ℚ_[p] K

theorem card_emb : Fintype.card (Emb p K) = Module.finrank ℚ_[p] K := AlgHom.card _ _ _

theorem nonempty_emb : Nonempty (Emb p K) := ⟨IsAlgClosed.lift⟩

variable {p K} in
theorem norm_emb (τ : Emb p K) (a : K) : ‖τ a‖ = ‖a‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] a]
  refine spectralNorm_unique_field_norm_ext (f := (NormedField.toAbsoluteValue ℂ_[p]).comp τ.toRingHom.injective)
    (fun x => ?_) a
  change ‖τ (algebraMap _ _ x)‖ = _
  rw [τ.commutes, norm_algebraMap']

theorem exists_basis : ∃ b : Module.Basis (Emb p K) ℚ_[p] K, ∀ a : K, ‖a‖ ≤ 1 ↔ ∀ τ, ‖b.repr a τ‖ ≤ 1 := by
  have := ultra p K
  let : Module ℤ_[p] K := .compHom K (algebraMap ℤ_[p] ℚ_[p])
  have hs (c : ℤ_[p]) (a : K) : c • a = (c : ℚ_[p]) • a := rfl
  have : IsScalarTower ℤ_[p] ℚ_[p] K := ⟨fun c d a => mul_smul (c : ℚ_[p]) d a⟩
  let L : Submodule ℤ_[p] K := ⟨(B 1).toAddSubmonoid, fun c a (h : ‖a‖ ≤ _) => show ‖_‖ ≤ _ by
    rw [hs, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans h⟩
  have hL (a : K) : a ∈ L ↔ ‖a‖ ≤ 1 := by rw [← norm_one (α := K)]; rfl
  have hb {ι : Type} (b : Module.Basis ι ℚ_[p] K) (a : K) :
      a ∈ Submodule.span ℤ_[p] (Set.range b) ↔ ∀ i, ‖b.repr a i‖ ≤ 1 := by
    rw [b.mem_span_iff_repr_mem ℤ_[p]]
    exact forall_congr' fun i => ⟨fun ⟨c, h⟩ => h ▸ c.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have : L.IsLattice ℚ_[p] := by
    constructor
    · let b := Module.finBasis ℚ_[p] K
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖b.equivFunL.toContinuousLinearMap‖
      have c0 : 0 < ‖c‖ := (norm_nonneg _).trans_lt hc
      refine (Submodule.fg_span (Set.finite_range (b.unitsSMul fun _ => .mk0 c (norm_pos_iff.1 c0)))).of_le fun a ha => ?_
      refine (hb _ a).2 fun i => ?_
      have : ‖b.repr a i‖ ≤ ‖c‖ := (norm_le_pi_norm (b.equivFunL a) i).trans
        ((b.equivFunL.toContinuousLinearMap.unit_le_opNorm a ((hL a).1 ha)).trans hc.le)
      simpa [Units.smul_def, inv_mul_le_iff₀ c0] using this
    · refine eq_top_iff.2 fun a _ => ?_
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖a‖
      have c0 : 0 < ‖c‖ := (norm_nonneg _).trans_lt hc
      rw [← smul_inv_smul₀ (norm_pos_iff.1 c0) a]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ((hL _).2 ?_))
      simpa [norm_smul, inv_mul_le_iff₀ c0] using hc.le
  let b₀ := Module.Free.chooseBasis ℤ_[p] L
  let b := b₀.extendOfIsLattice ℚ_[p]
  refine ⟨b.reindex (Fintype.equivOfCardEq (by rw [card_emb, Module.finrank_eq_card_basis b])), fun a => ?_⟩
  have : ⇑b = L.subtype ∘ b₀ := by ext; simp [b]
  rw [← hb, ← hL, b.range_reindex, this, Set.range_comp, ← Submodule.map_span, b₀.span_eq, Submodule.map_subtype_top]

theorem relIndex_p [IsUltrametricDist K] : (B (p : K)).relIndex (B 1) = p ^ Module.finrank ℚ_[p] K := by
  obtain ⟨b, hb⟩ := exists_basis p K
  let φ : (Emb p K → ℤ_[p]) →+ K := b.equivFun.symm.toAddMonoidHom.comp (PadicInt.Coe.ringHom.toAddMonoidHom.compLeft _)
  have hφ (x τ) : b.repr (φ x) τ = x τ := congrFun (b.equivFun.apply_symm_apply _) τ
  have h1 : B (1 : K) = φ.range := by
    ext a
    rw [mem_B, norm_one, hb]
    exact ⟨fun h => ⟨fun τ => ⟨_, h τ⟩, b.ext_elem fun τ => hφ _ _⟩, fun ⟨x, h⟩ τ => by rw [← h, hφ]; exact (x τ).2⟩
  have h2 : (B (p : K)).comap φ = (PadicInt.toZMod.toAddMonoidHom.compLeft _).ker := by
    ext x
    have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := by simpa using hp.out.pos
    have := hb ((p : ℚ_[p])⁻¹ • φ x)
    simp only [map_smul, Finsupp.smul_apply, norm_smul, hφ, norm_inv, Padic.norm_p, inv_mul_le_iff₀ p0, mul_one] at this
    rw [AddSubgroup.mem_comap, mem_B, norm_p, this, AddMonoidHom.mem_ker, funext_iff]
    refine forall_congr' fun τ => ?_
    change _ ↔ x τ ∈ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simpa using PadicInt.norm_le_pow_iff_mem_span_pow (x τ) 1
  rw [h1, ← AddSubgroup.index_comap, h2]
  refine (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (ZMod.ringHom_surjective PadicInt.toZMod).comp_left).toEquiv).trans ?_
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, card_emb]

variable {K} in
omit [FiniteDimensional ℚ_[p] K] in
theorem unif_ne {π : K} (max : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) : π ≠ 0 := by
  rintro rfl
  exact p_ne p K (by simpa using max _ (norm_p_lt p K))

variable {K} in
theorem exists_f [IsUltrametricDist K] {π : K} (lt : ‖π‖ < 1) (max : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) :
    ∃ f, Nat.card (ResidueField (O K)) = p ^ f ∧ ‖π‖ ^ Module.finrank ℚ_[p] K * p ^ f = 1 := by
  obtain ⟨e, he⟩ := exists_pow (unif_ne p max) lt max (p_ne p K) (norm_p_lt p K).le
  have e0 : e ≠ 0 := by rintro rfl; exact (norm_p_lt p K).ne he
  have h := relIndex_p p K
  rw [show B (p : K) = B (π ^ e) by ext; simp [he], relIndex_pow (unif_ne p max) lt.le, relIndex_unif lt max] at h
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp.out).1 (h ▸ dvd_pow_self _ e0)
  refine ⟨f, hf, (pow_eq_one_iff_of_nonneg (by positivity) e0).1 ?_⟩
  have h' : ((p : ℝ) ^ f) ^ e = p ^ Module.finrank ℚ_[p] K := by exact_mod_cast hf ▸ h
  rw [mul_pow, pow_right_comm, ← he, h', ← mul_pow, norm_p, inv_mul_cancel₀ (by exact_mod_cast hp.out.ne_zero), one_pow]

variable {p K}

theorem exists_unif {π : K} (lt : ‖π‖ < 1) (max : ∀ a : K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖) : ∃ U : Unif p K, U.π = π := by
  have := ultra p K
  obtain ⟨f, hf, h⟩ := exists_f p lt max
  have : Finite (ResidueField (O K)) := Nat.finite_of_card_ne_zero (hf ▸ pow_ne_zero _ hp.out.ne_zero)
  have : CharP (ResidueField (O K)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue (O K)), residue_eq_zero]; simpa using norm_p_lt p K)
  let o (τ : Emb p K) : O K →+* O ℂ_[p] := τ.toRingHom.restrict _ _ fun a h => mem_O.2 ((norm_emb τ a).trans_le h)
  have hl (τ) : IsLocalHom (o τ) := ⟨fun a => by
    simp only [← residue_ne_zero_iff_isUnit, Ne, residue_eq_zero]
    rw [← norm_emb τ a]; exact id⟩
  obtain ⟨σ₀⟩ := nonempty_emb p K
  choose d hd using fun τ => exists_frob p (ResidueField.map (o σ₀)) (ResidueField.map (o τ))
  refine ⟨⟨π, unif_ne p max, lt, max, f, h, d, fun σ τ a ha => ?_⟩, rfl⟩
  refine (residue_eq (o σ ⟨a, ha⟩ ^ p ^ d τ) (o τ ⟨a, ha⟩ ^ p ^ d σ)).1 ?_
  rw [map_pow, map_pow, ← ResidueField.map_residue, ← ResidueField.map_residue, hd σ, hd τ, pow_right_comm]

variable (p K) in
theorem nonempty_unif : Nonempty (Unif p K) := by
  have := ultra p K
  have := proper p K
  have hc : IsCompact (Metric.ball (0 : K) 1) :=
    Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball _ _) Metric.isBounded_ball
  obtain ⟨π, h, hm⟩ := hc.exists_isMaxOn (f := norm) ⟨0, by simp⟩ (by fun_prop)
  exact (exists_unif (p := p) (mem_ball_zero_iff.1 h) fun a ha => hm (mem_ball_zero_iff.2 ha)).nonempty

variable (U : Unif p K)

theorem f_pos : 0 < U.f := Nat.pos_of_ne_zero fun h =>
  (pow_lt_one₀ (norm_nonneg _) U.lt (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne').ne (by simpa [h] using U.norm_pow)

theorem card_residue [IsUltrametricDist K] : Nat.card (ResidueField (O K)) = p ^ U.f := by
  obtain ⟨f, hf, h⟩ := exists_f p U.lt U.max
  rw [hf]
  exact_mod_cast mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (h.trans U.norm_pow.symm)

theorem existsUnique_digit {a : K} (h : ‖a‖ ≤ 1) : ∃! t : K, t ^ p ^ U.f = t ∧ ‖a - t‖ < 1 := by
  have := ultra p K
  have := proper p K
  have : Finite (ResidueField (O K)) := Nat.finite_of_card_ne_zero (card_residue U ▸ pow_ne_zero _ hp.out.ne_zero)
  exact card_residue U ▸ exists_digit h

omit hp p in
theorem norm_le_of_pow_eq {F : Type} [NormedField F] {t : F} {n : ℕ} (hn : 1 < n) (h : t ^ n = t) : ‖t‖ ≤ 1 :=
  not_lt.1 fun h1 => (lt_self_pow₀ h1 hn).ne' (by rw [← norm_pow, h])

theorem norm_digit {t : K} (h : t ^ p ^ U.f = t) : ‖t‖ ≤ 1 :=
  norm_le_of_pow_eq (Nat.one_lt_pow (f_pos U).ne' hp.out.one_lt) h

theorem card_digits : Nat.card {t : K // t ^ p ^ U.f = t} = p ^ U.f := by
  have := ultra p K
  refine (Nat.card_eq_of_bijective (fun t => residue (O K) ⟨t.1, norm_digit U t.2⟩) ⟨fun s t h => ?_, fun a => ?_⟩).trans
    (card_residue U)
  · exact Subtype.ext ((existsUnique_digit U (norm_digit U s.2)).unique ⟨s.2, by simp⟩ ⟨t.2, (residue_eq _ _).1 h⟩)
  · obtain ⟨a, rfl⟩ := residue_surjective a
    obtain ⟨t, ht, -⟩ := existsUnique_digit U (a := a) a.2
    exact ⟨⟨t, ht.1⟩, ((residue_eq _ _).2 ht.2).symm⟩

end ArtinSoluble.C.Rec.LF
