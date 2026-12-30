import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscInertia
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.GaussPoints

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
open Pointwise Polynomial IntermediateField MulAction

variable {q : ℕ} [Fact q.Prime] {Γ M E : Type} [Field M] [Field E]

section
variable (φ : M →+* E) {V : ValuationSubring E} {x y : M}

theorem comap_isEquiv : (V.comap φ).valuation.IsEquiv (V.valuation.comap φ) :=
  Valuation.isEquiv_iff_val_le_one.2 (by simp)

theorem comap_lt : (V.comap φ).valuation x < (V.comap φ).valuation y ↔
    V.valuation (φ x) < V.valuation (φ y) := (comap_isEquiv φ).lt_iff_lt

theorem comap_lt_one : (V.comap φ).valuation x < 1 ↔ V.valuation (φ x) < 1 :=
  (comap_isEquiv φ).lt_one_iff_lt_one

theorem comap_eq_one : (V.comap φ).valuation x = 1 ↔ V.valuation (φ x) = 1 :=
  (comap_isEquiv φ).eq_one_iff_eq_one

theorem exists_comap_eq (V : ValuationSubring M) : ∃ V' : ValuationSubring E, V'.comap φ = V := by
  obtain ⟨V', h⟩ := exists_valuationSubring (φ.comp V.subtype) (IsLocalRing.maximalIdeal V) (by simp)
  refine ⟨V', le_antisymm (ValuationSubring.nonunits_le_nonunits.1 fun x hx => ?_) fun x hx => (h ⟨x, hx⟩).1⟩
  exact (comap_lt_one φ).2 ((h ⟨x, V.nonunits_subset hx⟩).2.2 ((V.valuation_lt_one_iff _).2 hx))

end

variable [Algebra (PadicAlgCl q) M] [Algebra (PadicAlgCl q) E] {t z f : M} {a : PadicAlgCl q}

section
variable (φ : M →ₐ[PadicAlgCl q] E) {V V' : ValuationSubring E}

theorem extends_comap : Extends q (V.comap (φ : M →+* E)) ↔ Extends q V := by simp [Extends]

theorem isEnd_comap : IsEnd q t (V.comap (φ : M →+* E)) ↔ IsEnd q (φ t) V :=
  ⟨fun h => ⟨(extends_comap φ).1 h.1, (comap_lt_one _).1 h.2, by simpa [comap_lt] using h.3⟩,
    fun h => ⟨(extends_comap φ).2 h.1, (comap_lt_one _).2 h.2, by simpa [comap_lt] using h.3⟩⟩

theorem isGauss_comap (h : IsGauss q (φ t) V) : IsGauss q t (V.comap (φ : M →+* E)) :=
  ⟨(extends_comap φ).2 h.1, by simpa [comap_eq_one] using h.2⟩

theorem hasValue_comap (ht : t - algebraMap _ M a ≠ 0) :
    HasValue q t a (V.comap (φ : M →+* E)) ↔ HasValue q (φ t) a V := by
  refine ⟨fun h => ⟨⟨?_, by simpa using h.1.2⟩, by simpa [comap_lt_one] using h.2⟩, fun h => ?_⟩
  · rintro rfl
    exact h.1.1 rfl
  have lt : (V.comap (φ : M →+* E)).valuation (t - algebraMap _ M a) < 1 := by
    simpa [comap_lt_one] using h.2
  exact ⟨⟨fun e => ((ValuationSubring.mem_nonunits_iff_or _).1 lt).resolve_left ht (by rw [e]; trivial),
    by simpa using h.1.2⟩, lt⟩

theorem isBounded_map : IsBounded q (φ t) (φ f) ↔ IsBounded q t f := by
  refine ⟨fun h V hV ht => ?_, fun h V hV ht => h _ ((extends_comap φ).2 hV) ((comap_lt_one _).2 ht)⟩
  obtain ⟨V, rfl⟩ := exists_comap_eq (φ : M →+* E) V
  exact h V ((extends_comap φ).1 hV) ((comap_lt_one _).1 ht)

theorem sameCentre_comap (h : SameCentre q (φ t) V V') :
    SameCentre q t (V.comap (φ : M →+* E)) (V'.comap (φ : M →+* E)) := fun f hf => by
  simpa [comap_lt_one] using h _ ((isBounded_map φ).2 hf)

end

variable {V V' W R : ValuationSubring M}

theorem sameCentre_symm (h : SameCentre q t V V') : SameCentre q t V' V := fun f hf => (h f hf).symm

theorem sameCentre_trans (h : SameCentre q t V V') (h' : SameCentre q t V' W) : SameCentre q t V W :=
  fun f hf => (h f hf).trans (h' f hf)

variable (q) in
def bounded (t : M) : Subring M where
  carrier := {f | IsBounded q t f}
  zero_mem' V _ _ := V.zero_mem
  one_mem' V _ _ := V.one_mem
  add_mem' a b V h k := add_mem (a V h k) (b V h k)
  mul_mem' a b V h k := mul_mem (a V h k) (b V h k)
  neg_mem' a V h k := neg_mem (a V h k)

theorem mem_of_isGauss (hf : IsBounded q t f) (hR : IsGauss q t R) : f ∈ R :=
  let ⟨V, le, hV⟩ := hR.exists_isEnd
  le (hf V hV.1 hV.2)

theorem lt_one_of_hasValue (hW : HasValue q t a W) (ha : ‖a‖ < 1) (le : V ≤ W) (hV : Extends q V) :
    V.valuation t < 1 := (lt_one_congr (valuation_lt_one_of_le le hW.2)).2 (hV.lt_one.2 ha)

theorem sub_lt_of_hasValue (hW : HasValue q t a W) (le : V ≤ W) {c : PadicAlgCl q} (hc : c ≠ 0) :
    V.valuation (t - algebraMap _ M a) < V.valuation (algebraMap _ M c) :=
  valuation_lt_of_le le (hW.2.trans_eq (valuation_const hW.1.2 hc).symm)

theorem mem_of_hasValue (hf : IsBounded q t f) (ha : ‖a‖ < 1) (hW : HasValue q t a W) : f ∈ W :=
  let ⟨V, le, hV⟩ := exists_extends_le hW.1
  le (hf V hV (lt_one_of_hasValue hW ha le hV))

theorem aeval_mem (hW : HasValue q t a W) (P : (PadicAlgCl q)[X]) : aeval t P ∈ W := by
  have : t ∈ W := mem_of_sub_lt_one (hW.1.2 a) (W.valuation.map_sub_swap .. ▸ hW.2)
  induction P using linear_factor_induction with
  | const c => simpa using hW.1.2 c
  | step b P h => simpa using mul_mem (sub_mem this (hW.1.2 b)) h

theorem isParameter_end (h : IsEnd q t V) : IsParameter (PadicAlgCl q) V t :=
  ⟨h.2, fun c hc => h.3 c (h.1.lt_one.1 hc)⟩

theorem exists_end (ht : Transcendental (PadicAlgCl q) t) : ∃ V, IsEnd q t V :=
  let ⟨_, hR⟩ := exists_isGauss ht
  hR.exists_isEnd.imp fun _ h => h.2

variable [Group Γ] [MulSemiringAction Γ M]

section
variable [SMulCommClass Γ (PadicAlgCl q) M] {g : Γ}

variable (q) in
theorem smul_eq_comap (g : Γ) (V : ValuationSubring M) :
    g • V = V.comap (MulSemiringAction.toAlgHom (PadicAlgCl q) M g⁻¹ : M →+* M) :=
  SetLike.ext fun _ => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem

theorem extends_smul (g : Γ) (h : Extends q V) : Extends q (g • V) :=
  smul_eq_comap q g V ▸ (extends_comap _).2 h

theorem isEnd_smul (hg : g • t = t) (h : IsEnd q t V) : IsEnd q t (g • V) :=
  smul_eq_comap q g V ▸ (isEnd_comap _).2 (by simpa [inv_smul_eq_iff.2 hg.symm] using h)

theorem isGauss_smul (hg : g • t = t) (h : IsGauss q t V) : IsGauss q t (g • V) :=
  smul_eq_comap q g V ▸ isGauss_comap _ (by simpa [inv_smul_eq_iff.2 hg.symm] using h)

theorem hasValue_smul (hg : g • t = t) (ht : t - algebraMap _ M a ≠ 0) (h : HasValue q t a V) :
    HasValue q t a (g • V) :=
  smul_eq_comap q g V ▸ (hasValue_comap _ ht).2 (by simpa [inv_smul_eq_iff.2 hg.symm] using h)

theorem isBounded_smul (hg : g • t = t) (h : IsBounded q t f) : IsBounded q t (g • f) := by
  simpa [hg] using (isBounded_map (MulSemiringAction.toAlgHom (PadicAlgCl q) M g)).2 h

theorem sameCentre_smul (hg : g • t = t) (h : SameCentre q t V V') : SameCentre q t (g • V) (g • V') := by
  rw [smul_eq_comap q, smul_eq_comap q]
  exact sameCentre_comap _ (by simpa [inv_smul_eq_iff.2 hg.symm] using h)

theorem exists_sameCentre [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] (hs : ∀ x : M, IsOpen {g : Γ | g • x = x}) (hz : ∀ g : Γ, g • z = z)
    (hV : Extends q V ∧ V.valuation z < 1) (hV' : Extends q V' ∧ V'.valuation z < 1)
    (h : ∀ f, IsBounded q z f → (∀ g : Γ, g • f = f) → (V.valuation f < 1 ↔ V'.valuation f < 1)) :
    ∃ g : Γ, SameCentre q z V (g • V') := by
  let B := bounded q z
  have : IsInvariantSubring Γ B := ⟨fun g _ => isBounded_smul (hz g)⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Γ B := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert hs x using 1
    exact Set.ext fun _ => Subtype.ext_iff
  have : Algebra.IsInvariant (FixedPoints.subring B Γ) B Γ := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have prime (V : ValuationSubring M) (hV : Extends q V ∧ V.valuation z < 1) :
      ∃ P : Ideal B, P.IsPrime ∧ ∀ x, x ∈ P ↔ V.valuation x.1 < 1 :=
    ⟨(IsLocalRing.maximalIdeal V).comap (B.subtype.codRestrict V fun x => x.2 V hV.1 hV.2),
      inferInstance, fun _ => V.valuation_lt_one_iff _⟩
  obtain ⟨P, _, hP⟩ := prime V hV
  obtain ⟨P', _, hP'⟩ := prime V' hV'
  obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := FixedPoints.subring B Γ) (G := Γ) P' P <| Ideal.ext fun x =>
      (hP' _).trans ((hP _).trans (h _ x.1.2 fun g => congrArg Subtype.val (x.2 g))).symm
  refine ⟨g, fun f hf => ?_⟩
  rw [← hP ⟨f, hf⟩, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP', smul_eq_comap q, comap_lt_one]
  rfl

end

namespace IsCover
variable [TopologicalSpace Γ] (h : IsCover (PadicAlgCl q) Γ t)
include h

theorem smulCommClass : SMulCommClass Γ (PadicAlgCl q) M :=
  ⟨fun g c x => by simp [Algebra.smul_def, h.smul_constant]⟩

theorem isParameter (hW : HasValue q t a W) : IsParameter (PadicAlgCl q) W (t - algebraMap _ M a) := by
  refine ⟨hW.2, fun c hc => ?_⟩
  obtain rfl : c = 0 := by_contra fun k => hc.ne (valuation_const hW.1.2 k)
  simpa [zero_lt_iff] using h.sub_ne_zero a

theorem exists_hasValue (a : PadicAlgCl q) : ∃ W, HasValue q t a W :=
  (exists_isPlace (h.sub a).transcendental).imp fun _ k => ⟨k.1, k.2⟩

def centreGroup (V : ValuationSubring M) : Subgroup Γ :=
  haveI := h.smulCommClass
  { carrier := {g | SameCentre q t V (g • V)}
    one_mem' := fun _ _ => by rw [one_smul]
    mul_mem' := fun {g k} hg hk => by
      simpa [mul_smul] using sameCentre_trans hg (sameCentre_smul (h.smul_self g) hk)
    inv_mem' := fun {g} hg => by simpa using sameCentre_symm (sameCentre_smul (h.smul_self g⁻¹) hg) }

theorem stabilizer_le_centreGroup : stabilizer Γ V ≤ h.centreGroup V := fun g hg _ _ => by
  rw [mem_stabilizer_iff.1 hg]

theorem exists_monomial_le (hV : IsEnd q t V) (hV' : Extends q V') (lt : V'.valuation t < 1)
    (ne : ∀ c : PadicAlgCl q, V'.valuation (algebraMap _ M c) ≠ V'.valuation t) (hf : f ∈ (PadicAlgCl q)⟮t⟯)
    (regular : ∀ a W, ‖a‖ < 1 → V'.valuation t < V'.valuation (algebraMap _ M a) → HasValue q t a W → f ∈ W) :
    ∃ (c : PadicAlgCl q) (k : ℤ), V.valuation f = V.valuation (algebraMap _ M c * t ^ k) ∧
      V'.valuation (algebraMap _ M c * t ^ k) ≤ V'.valuation f := by
  let p (f : M) := ∃ (c : PadicAlgCl q) (k : ℤ), V.valuation f = V.valuation (algebraMap _ M c * t ^ k) ∧
    V'.valuation (algebraMap _ M c * t ^ k) ≤ V'.valuation f
  have const (c : PadicAlgCl q) : p (algebraMap _ M c) := ⟨c, 0, by simp, by simp⟩
  have mul {x y} : p x → p y → p (x * y) := fun ⟨c, k, e, l⟩ ⟨c', k', e', l'⟩ => ⟨c * c', k + k', by
    rw [map_mul (algebraMap _ M), zpow_add₀ h.ne_zero, mul_mul_mul_comm]
    simp only [Valuation.map_mul _ x, Valuation.map_mul _ (_ * _)]
    exact ⟨by rw [e, e'], mul_le_mul' l l'⟩⟩
  have linear (a : PadicAlgCl q) : p (t - algebraMap _ M a) ∧
      (¬ (‖a‖ < 1 ∧ V'.valuation t < V'.valuation (algebraMap _ M a)) → p (t - algebraMap _ M a)⁻¹) := by
    rcases lt_or_ge ‖a‖ 1 with ha | ha
    · have e := V.valuation.map_sub_eq_of_lt_left (hV.lt a ha)
      have e' := valuation_sub_eq_max (ne a)
      exact ⟨⟨1, 1, by simp [e, e']⟩, fun k => ⟨1, -1, by
        simp [e, e', max_eq_left (not_lt.1 (not_and.1 k ha))]⟩⟩
    · have e := V.valuation.map_sub_eq_of_lt_right (hV.2.trans_le (hV.1.one_le.2 ha))
      have e' := V'.valuation.map_sub_eq_of_lt_right (lt.trans_le (hV'.one_le.2 ha))
      exact ⟨⟨a, 0, by simp [e, e']⟩, fun _ => ⟨a⁻¹, 0, by simp [e, e']⟩⟩
  have poly : ∀ P : (PadicAlgCl q)[X], p (aeval t P) := linear_factor_induction (by simpa using const)
    fun a P hP => by simpa using mul (linear a).1 hP
  obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ f).1 hf
  change p f
  clear hf
  clear_value p
  induction Q using linear_factor_induction generalizing P f with
  | const c => simpa [e, div_eq_mul_inv] using mul (poly P) (const c⁻¹)
  | step a Q ih =>
    have h0 := h.sub_ne_zero a
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e
    by_cases hQ : aeval t Q = 0
    · simpa [e, hQ] using const 0
    by_cases ha : ‖a‖ < 1 ∧ V'.valuation t < V'.valuation (algebraMap _ M a)
    · obtain ⟨W, hW⟩ := h.exists_hasValue a
      obtain ⟨P', hP⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := P)
      replace hP := congrArg (aeval t) hP
      simp only [map_mul, map_sub, aeval_X, aeval_C, sub_eq_iff_eq_add] at hP
      have : P.eval a = 0 := by_contra fun k => (valuation_const hW.1.2 k).not_lt <| by
        rw [show algebraMap _ M (P.eval a) = (t - algebraMap _ M a) * (aeval t Q * f - aeval t P') by
          rw [e, hP]; field_simp; ring, map_mul]
        exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (sub_mem
          (mul_mem (aeval_mem hW Q) (regular a W ha.1 ha.2 hW)) (aeval_mem hW P')))).trans_lt hW.2
      exact ih regular P' (by rw [e, hP, this, map_zero, add_zero, mul_div_mul_left _ _ h0])
    · simpa [h0] using mul ((linear a).2 ha) <| ih (f := (t - algebraMap _ M a) * f)
        (fun b W k l hW => mul_mem (sub_mem (by simpa using aeval_mem hW X) (hW.1.2 a))
          (regular b W k l hW)) P (by rw [e]; field_simp)

theorem lt_one_iff (hV : IsEnd q t V) (hV' : Extends q V') (lt : V'.valuation t < 1)
    (ne : ∀ c : PadicAlgCl q, V'.valuation (algebraMap _ M c) ≠ V'.valuation t) (hf : ∀ g : Γ, g • f = f)
    (mem : f ∈ V) (mem' : f ∈ V')
    (regular : ∀ a W, ‖a‖ < 1 → V'.valuation t < V'.valuation (algebraMap _ M a) → HasValue q t a W → f ∈ W) :
    V.valuation f < 1 ↔ V'.valuation f < 1 := by
  rw [h.fixed] at hf
  obtain ⟨b, hb⟩ := exists_constant_of_mem_adjoin ne hf mem'
  suffices V.valuation (f - algebraMap _ M b) < 1 by
    rw [lt_one_congr this, lt_one_congr hb, hV.1.lt_one, hV'.lt_one]
  refine ((V.valuation_le_one_iff _).2 (sub_mem mem ((hV.1 b).2 ((hV' b).1
    (mem_of_sub_lt_one mem' hb))))).lt_of_ne fun one => ?_
  obtain ⟨c, k, e, le⟩ := h.exists_monomial_le hV hV' lt ne (sub_mem hf (IntermediateField.algebraMap_mem _ b))
    fun a W k l hW => sub_mem (regular a W k l hW) (hW.1.2 b)
  rw [e, map_mul, map_zpow₀] at one
  obtain rfl := eq_zero_of_monomial (isParameter_end hV).ne one
  rw [zpow_zero, mul_one] at one le
  exact (hV'.lt_one.1 (le.trans_lt hb)).ne (hV.1.eq_one.1 one)

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

theorem exists_smul_end (hV : IsEnd q t V) (hV' : IsEnd q t V') : ∃ g : Γ, g • V = V' :=
  exists_smul_eq h.smooth fun f hf => hV.mem_iff hV' ((h.fixed f).1 hf)

theorem exists_smul_gauss (hV : IsGauss q t V) (hV' : IsGauss q t V') : ∃ g : Γ, g • V = V' :=
  exists_smul_eq h.smooth fun f hf => hV.mem_iff hV' ((h.fixed f).1 hf)

theorem exists_smul_place (hV : HasValue q t a V) (hV' : HasValue q t a V') : ∃ g : Γ, g • V = V' :=
  exists_smul_eq h.smooth fun f hf =>
    mem_iff_of_isPlace (h.sub_ne_zero a) ⟨hV.1, hV.2⟩ ⟨hV'.1, hV'.2⟩ (((h.sub a).fixed f).1 hf)

theorem exists_gauss_ge (hV : IsEnd q t V) : ∃ R, IsGauss q t R ∧ V ≤ R := by
  have := h.smulCommClass
  obtain ⟨R, hR⟩ := exists_isGauss h.transcendental
  obtain ⟨V', le, hV'⟩ := hR.exists_isEnd
  obtain ⟨g, rfl⟩ := h.exists_smul_end hV' hV
  exact ⟨g • R, isGauss_smul (h.smul_self g) hR, by simpa using le⟩

end IsCover
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
