import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.GaussPoints

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise IntermediateField Filter Topology

variable {q : ℕ} [Fact q.Prime] {G Ω : Type} [Group G] [Field Ω] [Algebra (PadicAlgCl q) Ω]
  [MulSemiringAction G Ω] {t s f : Ω} {V V' V'' R R' W W' : ValuationSubring Ω} {a c : PadicAlgCl q}
  {g : G}

namespace HasValue
variable (h : HasValue q t a W)
include h

theorem mem : t ∈ W := by
  simpa using add_mem (W.mem_of_valuation_le_one _ h.lt_one.le) (h.isPlace.2 a)

theorem add (c : PadicAlgCl q) : HasValue q (t + algebraMap _ Ω c) (a + c) W :=
  ⟨h.isPlace, by simpa using h.lt_one⟩

theorem mul (c : PadicAlgCl q) : HasValue q (t * algebraMap _ Ω c) (a * c) W :=
  ⟨h.isPlace, by
    rw [map_mul, ← sub_mul, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (h.isPlace.2 c))).trans_lt h.lt_one⟩

theorem inv (ha : a ≠ 0) : HasValue q t⁻¹ a⁻¹ W := by
  have one := valuation_const h.isPlace.2 ha
  have ht := (W.valuation.map_eq_of_sub_lt (one ▸ h.lt_one)).trans one
  refine ⟨h.isPlace, ?_⟩
  rw [map_inv₀, inv_sub_inv (W.valuation.ne_zero_iff.1 (by simp [ht])) (by simpa), map_div₀,
    Valuation.map_sub_swap]
  simpa [ht, one] using h.lt_one

end HasValue

theorem Extends.eq_of_le_place (ht : Transcendental (PadicAlgCl q) t)
    (hΩ : Algebra.IsAlgebraic (adjoin (PadicAlgCl q) {t}) Ω) (hW : HasValue q t 0 W)
    (h : Extends q V) (h' : Extends q V') (le : V ≤ W) (le' : V' ≤ W) : V = V' := by
  ext f
  by_cases hf : f ∈ W
  swap
  · exact iff_of_false (mt (le ·) hf) (mt (le' ·) hf)
  obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl q, W.valuation (f - algebraMap _ Ω a) < 1 := by
    by_contra! H
    have hf' : Transcendental (PadicAlgCl q) f := transcendental_iff_ne.2 fun c e => by simpa [e] using H c
    have : IsAlgebraic (adjoin (PadicAlgCl q) {f}) t := isAlgebraic_adjoin_iff.2
      (IsAlgebraic.adjoin_singleton ht hf' (isAlgebraic_adjoin_iff.1 (hΩ.1 f)))
    obtain ⟨c, hc⟩ := exists_valuation_eq_const (W := W) (fun a => ⟨1, by
      simpa using ((W.valuation_le_one_iff _).2 (sub_mem hf (hW.isPlace.2 a))).antisymm (H a)⟩) this
    rcases eq_or_ne c 0 with rfl | e
    · exact transcendental_iff_ne.1 ht 0 (by simpa using hc)
    · simpa [hc, valuation_const hW.isPlace.2 e] using hW.lt_one
  have key {V} (h : Extends q V) (le : V ≤ W) : f ∈ V ↔ ‖a‖ ≤ 1 := by
    rw [← h a, ← sub_add_cancel f (algebraMap _ Ω a)]
    exact add_mem_cancel_left (V.mem_of_valuation_le_one _ (valuation_lt_one_of_le le ha).le)
  rw [key h le, key h' le']

variable (q Ω) in
def IsSemilinear (g : G) : Prop :=
  ∃ σ : LocalGalois q, ∀ c, g • algebraMap _ Ω c = algebraMap _ Ω (σ c)

theorem norm_galois (σ : LocalGalois q) (c : PadicAlgCl q) : ‖σ c‖ = ‖c‖ :=
  (spectralNorm_eq_of_equiv σ c).symm

namespace IsSemilinear
variable (hg : IsSemilinear q Ω g)
include hg

theorem inv : IsSemilinear q Ω g⁻¹ :=
  hg.elim fun σ h => ⟨σ.symm, fun c => by simp [inv_smul_eq_iff, h]⟩

theorem exists_eq (c : PadicAlgCl q) :
    ∃ d : PadicAlgCl q, ‖d‖ = ‖c‖ ∧ algebraMap _ Ω c = g • algebraMap _ Ω d :=
  hg.elim fun σ h => ⟨σ.symm c, norm_galois _ _, by simp [h]⟩

theorem constants (h : Extends q V) : Extends q (g • V) := fun c => by
  obtain ⟨d, hd, e⟩ := hg.exists_eq c
  rw [e, ValuationSubring.smul_mem_pointwise_smul_iff, h, hd]

theorem isGauss (ht : g • t = t) (h : IsGauss q t R) : IsGauss q t (g • R) :=
  ⟨hg.constants h.constants, fun c hc => by
    obtain ⟨d, hd, e⟩ := hg.exists_eq c
    rw [e, ← ht, ← smul_sub, smul_valuation_eq_one, h.unit d (hd ▸ hc)]⟩

theorem isEnd (ht : g • t = t) (h : IsEnd q t V) : IsEnd q t (g • V) :=
  ⟨hg.constants h.constants, by rw [← ht, smul_valuation_lt_one]; exact h.lt_one, fun c hc => by
    obtain ⟨d, hd, e⟩ := hg.exists_eq c
    rw [e, ← ht, smul_valuation_lt]
    exact h.lt d (hd ▸ hc)⟩

theorem isPlace (h : IsPlace (PadicAlgCl q) W) : IsPlace (PadicAlgCl q) (g • W) :=
  ⟨fun e => h.1 (eq_top_iff.2 fun z _ =>
    (ValuationSubring.smul_mem_pointwise_smul_iff (g := g)).1 (e ▸ trivial)), fun c => by
    obtain ⟨d, -, e⟩ := hg.exists_eq c
    exact e ▸ ValuationSubring.smul_mem_pointwise_smul_iff.2 (h.2 d)⟩

theorem hasValue (ht : g • t = t) (h : HasValue q t 0 W) : HasValue q t 0 (g • W) :=
  ⟨hg.isPlace h.isPlace, by simpa [ht] using (smul_valuation_lt_one g).2 h.lt_one⟩

theorem sameCentre (ht : g • t = t) (h : SameCentre q t V V') : SameCentre q t (g • V) (g • V') := by
  intro f hf
  obtain ⟨f, rfl⟩ := MulAction.surjective g f
  simp only [smul_valuation_lt_one]
  exact h f fun U hU lt => ValuationSubring.smul_mem_pointwise_smul_iff.1
    (hf _ (hg.constants hU) (by rwa [← ht, smul_valuation_lt_one]))

end IsSemilinear

variable [TopologicalSpace G] {P : Subgroup G}

namespace IsTameCover
variable (h : IsTameCover q P t)
include h

theorem smul_const (hg : g ∈ P) (c : PadicAlgCl q) : g • algebraMap _ Ω c = algebraMap _ Ω c :=
  (h.fixed _).2 (IntermediateField.algebraMap_mem _ c) g hg

theorem smul_self (hg : g ∈ P) : g • t = t := (h.fixed t).2 (mem_adjoin_simple_self _ t) g hg

theorem isSemilinear (hg : g ∈ P) : IsSemilinear q Ω g := ⟨1, h.smul_const hg⟩

theorem ne_zero : t ≠ 0 := by simpa using transcendental_iff_ne.1 h.transcendental 0

theorem smooth_subgroup (D : Subgroup G) (z : Ω) : IsOpen {g : D | g • z = z} :=
  (h.smooth z).preimage continuous_subtype_val

theorem congr (e : ∀ F : IntermediateField (PadicAlgCl q) Ω, s ∈ F ↔ t ∈ F) : IsTameCover q P s :=
  { h with
    transcendental := fun hs => h.transcendental
      (mem_algebraicClosure_iff.1 ((e _).1 (mem_algebraicClosure_iff.2 hs)))
    fixed := fun z => by
      rw [h.fixed, eq_of_forall_ge_iff (a := adjoin (PadicAlgCl q) {s}) (b := adjoin _ {t}) (by simpa using e)] }

theorem sub (a : PadicAlgCl q) : IsTameCover q P (t - algebraMap _ Ω a) :=
  h.congr fun F => sub_eq_add_neg t _ ▸ add_mem_cancel_right (neg_mem (F.algebraMap_mem a))

theorem div (hc : c ≠ 0) : IsTameCover q P (t / algebraMap _ Ω c) :=
  h.congr fun F => ⟨fun k => by simpa [hc] using mul_mem k (F.algebraMap_mem c),
    fun k => div_mem k (F.algebraMap_mem c)⟩

theorem inv : IsTameCover q P t⁻¹ := h.congr fun _ => inv_mem_iff

theorem smul_isGauss (hg : g ∈ P) (hR : IsGauss q t R) : IsGauss q t (g • R) :=
  (h.isSemilinear hg).isGauss (h.smul_self hg) hR

theorem smul_isEnd (hg : g ∈ P) (hV : IsEnd q t V) : IsEnd q t (g • V) :=
  (h.isSemilinear hg).isEnd (h.smul_self hg) hV

variable [IsTopologicalGroup G] [CompactSpace G]

theorem isAlgebraic : Algebra.IsAlgebraic (adjoin (PadicAlgCl q) {t}) Ω :=
  have : CompactSpace P := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  isAlgebraic_of_fixed (h.smooth_subgroup P) fun z hz => ⟨⟨z, (h.fixed z).1 fun g hg => hz ⟨g, hg⟩⟩, rfl⟩

theorem exists_smul (e : ∀ f ∈ adjoin (PadicAlgCl q) {t}, f ∈ V ↔ f ∈ V') : ∃ g ∈ P, g • V = V' := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  obtain ⟨g, hg⟩ := exists_smul_eq (h.smooth_subgroup P)
    fun z hz => e z ((h.fixed z).1 fun g hg => hz ⟨g, hg⟩)
  exact ⟨g, g.2, hg⟩

theorem conj_isGauss (hR : IsGauss q t R) (hR' : IsGauss q t R') : ∃ g ∈ P, g • R = R' :=
  h.exists_smul fun _ => hR.mem_iff hR'

theorem conj_isEnd (hV : IsEnd q t V) (hV' : IsEnd q t V') : ∃ g ∈ P, g • V = V' :=
  h.exists_smul fun _ => hV.mem_iff hV'

theorem conj_hasValue (hW : HasValue q t a W) (hW' : HasValue q t a W') : ∃ g ∈ P, g • W = W' :=
  (h.sub a).exists_smul fun _ => mem_iff_of_isPlace (h.sub a).ne_zero ⟨hW.1, hW.2⟩ ⟨hW'.1, hW'.2⟩

theorem exists_smul_le (hV : IsEnd q t V) (hR : IsGauss q t R) : ∃ g ∈ P, g • V ≤ R := by
  obtain ⟨V', le, hV'⟩ := hR.exists_isEnd
  obtain ⟨g, hg, rfl⟩ := h.conj_isEnd hV hV'
  exact ⟨g, hg, le⟩

variable [TotallyDisconnectedSpace G]

theorem isPrimeTo {D : Subgroup G} (le : D ≤ P) : IsPrimeTo q D := by
  intro U hU dvd
  obtain ⟨A, hA, e⟩ := hU.isOpen
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hA
    (e.ge (U.subgroupOf D).one_mem)
  refine h.primeTo (O.toSubgroup ⊓ P) ⟨inf_le_right, ?_⟩ (dvd.trans ?_)
  · rw [Subgroup.inf_subgroupOf_right]
    exact O.isOpen.preimage continuous_subtype_val
  refine dvd_trans (b := O.toSubgroup.relIndex D) (Subgroup.index_dvd_of_le fun d hd => e.le (hO hd)) ?_
  rw [Subgroup.inf_relIndex_right, ← QuotientGroup.ker_mk' O.toSubgroup, Subgroup.relIndex_ker,
    Subgroup.relIndex_ker]
  exact Subgroup.card_dvd_of_le (Subgroup.map_mono le)

theorem not_dvd_orbit {D : Subgroup G} (le : D ≤ P) (z : Ω) : ¬ q ∣ (MulAction.orbit D z).ncard := by
  have := h.isPrimeTo le (MulAction.stabilizer G z ⊓ D) ⟨inf_le_right, by
    rw [Subgroup.inf_subgroupOf_right]
    exact h.smooth_subgroup D z⟩
  rw [Subgroup.inf_relIndex_right] at this
  rwa [← MulAction.index_stabilizer]

theorem eq_one_of_residue (hR : IsGauss q t R) (hg : g ∈ P)
    (triv : ∀ z ∈ R, R.valuation (g • z - z) < 1) : g = 1 := by
  refine h.faithful g fun z => hR.smul_eq_self h.isAlgebraic (h.smul_const hg) triv
    (h.not_dvd_orbit (Subgroup.zpowers_le.2 hg) z) ?_
  rw [← MulAction.index_stabilizer]
  exact (MulAction.stabilizer (Subgroup.zpowers g) z).pow_index_mem ⟨g, Subgroup.mem_zpowers g⟩

end IsTameCover

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
