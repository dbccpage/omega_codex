import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Hilbert90
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Unramified
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerDivisors
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerLimitTate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.CurveMembers
open Filter Topology Matrix ProPGrothendieck.FW Forms.Rigidity AnabelianReciprocityLaw.Reduction.Kummer
open scoped IntermediateField

variable {p : ℕ} {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]

theorem valuation_eq_iff_of_mem_iff {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ}
    {V : ValuationSubring E} (h : ∀ x, algebraMap F E x ∈ V ↔ v x ≤ 1) (f g : F) :
    V.valuation (algebraMap F E f) = V.valuation (algebraMap F E g) ↔ v f = v g :=
  (Valuation.isEquiv_of_val_le_one (v := V.valuation.comap (algebraMap F E)) fun x =>
    (V.valuation_le_one_iff _).trans (h x)).eq_iff

variable (p k E) in
def HasUnramifiedRoots : Prop :=
  ∀ f : E, (∀ w : Place k E, ∃ u, w.ring.valuation f = w.ring.valuation u ^ p) → ∃ u, f = u ^ p

theorem HasUnramifiedRoots.pow [NeZero p] (h : HasUnramifiedRoots p k E) (n : ℕ) :
    HasUnramifiedRoots (p ^ n) k E := by
  induction n with
  | zero => exact fun f _ => ⟨f, by simp⟩
  | succ n ih =>
    intro f hf
    simp only [pow_succ, pow_mul] at hf ⊢
    obtain ⟨y, rfl⟩ := h f fun w => (hf w).elim fun u hu => ⟨u ^ p ^ n, by simpa using hu⟩
    exact (ih y fun w => (hf w).imp fun u hu =>
      (pow_left_inj₀ zero_le zero_le (NeZero.ne p)).1 (by simpa using hu)).imp fun _ h => by rw [h]

def HasCharacter (x : To k F) (χ : Gal(E/F) → Additive kˣ) : Prop :=
  ∃ y, Represents (algebraMap F E) y x ∧ ∀ s, s y = algebraMap k E (χ s).toMul * y

variable {x x' : To k F} {χ χ' : Gal(E/F) → Additive kˣ}

theorem HasCharacter.add (h : HasCharacter x χ) (h' : HasCharacter x' χ') :
    HasCharacter (x + x') (χ + χ') := by
  obtain ⟨⟨y, hy, hs⟩, z, hz, ht⟩ := h, h'
  exact ⟨_, hy.mul hz, fun s => by simp [hs, ht, mul_mul_mul_comm]⟩

theorem HasCharacter.neg (h : HasCharacter x χ) : HasCharacter (-x) (-χ) := by
  obtain ⟨y, hy, hs⟩ := h
  exact ⟨_, hy.inv, fun s => by simp [hs, mul_comm]⟩

variable [IsScalarTower k F E]

theorem apply_constant (s : Gal(E/F)) (c : k) : s (algebraMap k E c) = algebraMap k E c :=
  (s.restrictScalars k).commutes c

theorem HasCharacter.map_mul (h : HasCharacter x χ) (s t : Gal(E/F)) : χ (s * t) = χ s + χ t := by
  obtain ⟨y, hy, hs⟩ := h
  refine Additive.toMul.injective <| Units.ext <| (algebraMap k E).injective <|
    mul_right_cancel₀ hy.ne_zero ?_
  rw [← hs, AlgEquiv.mul_apply, hs, _root_.map_mul, apply_constant, hs]
  simp [mul_assoc, mul_left_comm]

variable [IsGalois F E]

omit [IsScalarTower k F E] in
theorem HasCharacter.eventually_eq (h : HasCharacter x χ) (s : Gal(E/F)) : ∀ᶠ t in 𝓝 s, χ t = χ s := by
  obtain ⟨y, hy, hs⟩ := h
  filter_upwards [((stabilizer_isOpen_of_isIntegral (K := F) y).preimage
    (continuous_const_mul s⁻¹)).mem_nhds (x := s) (by simp)] with t ht
  simpa [hs, hy.ne_zero, Units.val_inj] using (s.symm_apply_eq.1 ht : t y = s y)

variable [IsAlgClosed k] [IsFunctionField k F]

omit [IsAlgClosed k] in
variable (k F) in
theorem fn : Fn k F :=
  ((isFunctionField_iff k F).1 ‹_›).imp_left IntermediateField.fg_top_iff.2

theorem exists_valuation_eq (hE : IsUnramifiedCover k F E) (w : Place k E) (y : E) :
    ∃ g : F, w.ring.valuation y = w.ring.valuation (algebraMap F E g) := by
  obtain rfl | hy := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) y)
  have := IsFunctionField.of_finite k F F⟮y⟯
  have : IsScalarTower k F⟮y⟯ E := .to₁₃₄ k F _ E
  let v := w.under F⟮y⟯
  let z := IntermediateField.AdjoinSimple.gen F y
  obtain ⟨t, ht⟩ := (v.comap (IsScalarTower.toAlgHom k F _)).exists_ord_eq_one
  have h₁ : v.ord (algebraMap F _ t) = 1 := by
    simp [v.ord_algebraMap_eq_mul, ht, hE.ramificationIndex_eq_one]
  refine ⟨t ^ v.ord z, (valuation_eq_iff_of_mem_iff (v := v.valuation) (V := w.ring)
    (fun _ => v.valuation_le_one_iff.symm) z (algebraMap F _ (t ^ v.ord z))).2 ?_⟩
  rw [v.valuation_eq_exp fun h => hy (congrArg Subtype.val h), map_zpow₀,
    v.valuation_eq_exp (zpow_ne_zero _ (v.ne_zero_of_ord_ne_zero (ne_zero_of_eq_one h₁))),
    v.ord_zpow, h₁, mul_one]

variable [CharZero k]

omit [IsScalarTower k F E] in
theorem HasCharacter.eq_zero_iff (h : HasCharacter x χ) : x = 0 ↔ χ = 0 := by
  obtain ⟨y, hy, hs⟩ := h
  refine (hy.eq_zero_iff (fn k F)).trans ((InfiniteGalois.mem_range_algebraMap_iff_fixed y).trans ?_)
  simp [hs, hy.ne_zero, funext_iff]

omit [IsScalarTower k F E] in
theorem HasCharacter.eq_iff (h : HasCharacter x χ) (h' : HasCharacter x' χ') : x = x' ↔ χ = χ' := by
  simpa only [add_neg_eq_zero] using (h.add h'.neg).eq_zero_iff

omit [IsGalois F E] in
theorem HasCharacter.conj (h : HasCharacter x χ) (h' : HasCharacter x' χ') {ε : E ≃+* E} {t : F ≃+* F}
    {σ : k ≃+* k} (hε : ∀ z, algebraMap F E (t z) = ε (algebraMap F E z))
    (ht : ∀ c, t (algebraMap k F c) = algebraMap k F (σ c)) (hx : Ph t.symm.toRingHom x x')
    {s s' : Gal(E/F)} (hs : ∀ y, s' (ε y) = ε (s y)) : (χ' s').toMul = σ (χ s).toMul := by
  obtain ⟨⟨y, hy, hχ⟩, z, hz, hχ'⟩ := h, h'
  have hy' : Represents _ (ε y) x' := hy.map ε.toRingHom t hε (fun c => ⟨_, (ht c).symm⟩) hx
  obtain ⟨f, hf⟩ := ((hy'.mul hz.inv).eq_zero_iff (fn k F)).1 (add_neg_cancel x')
  rw [eq_mul_inv_iff_mul_eq₀ hz.ne_zero] at hf
  refine (algebraMap k E).injective (mul_right_cancel₀ hy'.ne_zero ?_)
  rw [IsScalarTower.algebraMap_apply k F E (σ _), ← ht, hε, ← IsScalarTower.algebraMap_apply,
    ← _root_.map_mul, ← hχ, ← hs, ← hf, _root_.map_mul, hχ', s'.commutes, mul_left_comm]

theorem HasUnramifiedRoots.exists_character {n : ℕ} (h : HasUnramifiedRoots n k E) (hn : n ≠ 0)
    (hx : n • x = 0) : ∃ χ : Gal(E/F) → Additive kˣ, HasCharacter x χ := by
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨f, hf⟩ := (HasDivisor.class_eq_zero_iff (D := n • D)).1 <| by
    rw [QuotientAddGroup.mk_nsmul, hD]
    exact congrArg Subtype.val hx
  obtain ⟨y, hy⟩ := h (algebraMap F E f) fun w => by
    let V : Pl k F := ⟨_, (w.under F).algebraMap_mem, (w.under F).ne_top⟩
    obtain ⟨t, ht⟩ := HasDivisor.exists_uniformizer (fn k F) V
    use algebraMap F E (t ^ D V)
    rw [← map_pow, ← map_pow,
      valuation_eq_iff_of_mem_iff (V := w.ring) fun z => (V.1.valuation_le_one_iff z).symm, hf.2 V t ht]
    simp [_root_.zpow_mul']
  have hr : Represents (algebraMap F E) y x := ⟨n, f, D, hn, hy.symm, hf, hD.symm⟩
  have (s : Gal(E/F)) : ∃ c : kˣ, s y = algebraMap k E c * y := by
    have h₁ : (s y / y) ^ n = 1 := by simp [div_pow, ← map_pow, ← hy, hf.1]
    obtain ⟨c, hc⟩ := not_iff_not.1 (transcendental_iff_notMem_range (k := k) (x := s y / y)) |>.1
      (.of_pow hn.bot_lt (h₁ ▸ isAlgebraic_one))
    exact ⟨.mk0 c (by rintro rfl; simp [← hc, hn] at h₁), by simp [hc, hr.ne_zero]⟩
  choose c hc using this
  exact ⟨fun s => .ofMul (c s), y, hr, hc⟩

theorem exists_class (hE : IsUnramifiedCover k F E) (hmul : ∀ s t, χ (s * t) = χ s + χ t)
    (hχ : ∀ᶠ s in 𝓝 1, χ s = 0) : ∃ x : To k F, HasCharacter x χ := by
  let φ : Gal(E/F) →* kˣ := .mk' (fun s => (χ s).toMul) hmul
  have := φ.ker.quotient_finite_of_isOpen (φ.ker.isOpen_of_mem_nhds hχ)
  have hn := φ.ker.index_ne_zero_of_finite
  obtain ⟨y, h₀, hy⟩ := exists_coboundary (fun s => algebraMap k E (φ s).1⁻¹)
    (fun s t => by simp [apply_constant]) (hχ.mono fun s hs => by simp [show φ s = 1 from hs])
  replace hy (s) : s y = algebraMap k E (φ s) * y := by
    simpa [mul_inv_eq_iff_eq_mul₀, mul_comm y] using hy s
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (y ^ φ.ker.index)).2 fun s => by
    rw [map_pow, hy, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
      MonoidHom.mem_ker.1 (φ.ker.pow_index_mem s)]
    simp
  refine ((exists_represents_iff (fn k F) hn ((map_ne_zero _).1 (hf.trans_ne (pow_ne_zero _ h₀)))
    hf.symm).2 fun V => ?_).imp fun x hx => ⟨y, hx, hy⟩
  obtain ⟨w, hw⟩ := Place.exists_over (IsScalarTower.toAlgHom k F E) ⟨V.1, V.2.2, V.2.1⟩
  refine (exists_valuation_eq hE w y).imp fun g hg => ?_
  rw [← map_pow, ← valuation_eq_iff_of_mem_iff fun z => (hw z).trans (V.1.valuation_le_one_iff z).symm]
  simp [hf, hg]

variable [Fact p.Prime] {N : ℕ}

structure IsHomology {G : Type} [Group G] [TopologicalSpace G] (h : G → Fin N → ℚ_[p]) : Prop where
  continuous : Continuous h
  map_mul : ∀ s t, h (s * t) = h s + h t
  eq_zero : ∀ v, (∀ s, v ⬝ᵥ h s = 0) → v = 0
  exists_eq : ∀ f : G → ℚ_[p], Continuous f → (∀ s t, f (s * t) = f s + f t) → ∃ v, ∀ s, v ⬝ᵥ h s = f s

variable {b : (Fin N → ℚ_[p]) →+ To k F} {ψ : ℚ_[p] →+ Additive kˣ}

theorem exists_pairing (hr : HasUnramifiedRoots p k E) (hb : IsTate p b) (hψ : IsTate p ψ) :
    ∃ h : Gal(E/F) → Fin N → ℚ_[p], ∀ v, HasCharacter (b v) fun s => ψ (v ⬝ᵥ h s) := by
  have (v : Fin N → ℚ_[p]) : ∃ χ : Gal(E/F) → Additive kˣ, HasCharacter (b v) χ := by
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (φ := b.comp ((smulAddHom ℚ_[p] _).flip v))
      (hb.eventually_smul v) 1
    exact (hr.pow n).exists_character (NeZero.ne _) (by simpa using hn)
  choose c hc using this
  let π (s) : (Fin N → ℚ_[p]) →+ Additive kˣ := .mk' (c · s) fun v w =>
    congrFun (((hc _).eq_iff ((hc v).add (hc w))).1 (map_add b v w)) s
  have (s : Gal(E/F)) (i : Fin N) : ∃ z, ∀ a, ψ (a * z) = π s (a • Pi.single i 1) :=
    hψ.exists_eq ((π s).comp ((smulAddHom ℚ_[p] _).flip (Pi.single i 1)))
      ((hb.eventually_smul (Pi.single i 1)).mono fun a ha => congrFun ((hc _).eq_zero_iff.1 ha) s)
  choose h hh using this
  refine ⟨h, fun v => ?_⟩
  convert hc v with s
  simp only [dotProduct, map_sum, hh]
  rw [← map_sum, ← pi_eq_sum_univ']
  rfl

theorem isHomology_of_pairing (hE : IsUnramifiedCover k F E) (hb : IsTate p b) (hψ : IsTate p ψ)
    {h : Gal(E/F) → Fin N → ℚ_[p]} (hh : ∀ v, HasCharacter (b v) fun s => ψ (v ⬝ᵥ h s)) : IsHomology h where
  continuous := continuous_pi fun i => Metric.continuous_iff'.2 fun s ε hε => by
    obtain ⟨a, ha⟩ := hψ.exists_dist_lt hε
    exact ((hh (Pi.single i a)).eventually_eq s).mono fun t ht => ha _ _ (by simpa using ht)
  map_mul s t := funext fun i => hψ.ext fun a => by simpa [mul_add] using (hh (Pi.single i a)).map_mul s t
  eq_zero v hv := hb.ext fun a => ((hh _).eq_iff (hh _)).2 (by simp [hv])
  exists_eq f hf hmul := by
    have h₁ : f 1 = 0 := by simpa using hmul 1 1
    have (a : ℚ_[p]) : ∃ x : To k F, HasCharacter x fun s => ψ (a * f s) :=
      exists_class hE (by simp [hmul, mul_add])
        (((hf.const_mul a).tendsto' 1 0 (by simp [h₁])).eventually hψ.eventually)
    choose x hx using this
    have small : ∀ᶠ a in 𝓝 0, ∀ y ∈ Set.range f, ψ (a * y) = 0 :=
      (isCompact_range hf).eventually_forall_of_forall_eventually fun y _ =>
        (continuous_mul.tendsto' (0, y) 0 (zero_mul y)).eventually hψ.eventually
    obtain ⟨v, hv⟩ := hb.exists_eq
      (.mk' x fun a a' => ((hx _).eq_iff ((hx a).add (hx a'))).2 (by simp [add_mul, Pi.add_def]))
      (small.mono fun a ha => (hx a).eq_zero_iff.2 (funext fun s => ha _ ⟨s, rfl⟩))
    exact ⟨v, fun s => hψ.ext fun a => by simpa using congrFun (((hh _).eq_iff (hx a)).1 (hv a)) s⟩

theorem exists_isHomology (hE : IsUnramifiedCover k F E) (hr : HasUnramifiedRoots p k E) (hb : IsTate p b) :
    ∃ h : Gal(E/F) → Fin N → ℚ_[p], IsHomology h ∧
      ∀ (ε : E ≃+* E) (t : F ≃+* F) (σ : k ≃+* k) (M : Matrix (Fin N) (Fin N) ℚ_[p]),
        (∀ z, algebraMap F E (t z) = ε (algebraMap F E z)) →
        (∀ c, t (algebraMap k F c) = algebraMap k F (σ c)) →
        (∀ v, Ph t.symm.toRingHom (b v) (b (M *ᵥ v))) → ∀ s s' : Gal(E/F), (∀ y, s' (ε y) = ε (s y)) →
          Mᵀ *ᵥ h s' = ((cyclotomicCharacter k p σ : ℤ_[p]) : ℚ_[p]) • h s := by
  obtain ⟨ψ, hψ⟩ := exists_isTate p k
  obtain ⟨h, hh⟩ := exists_pairing hr hb hψ
  refine ⟨h, isHomology_of_pairing hE hb hψ hh, fun ε t σ M hε ht hM s s' hs =>
    funext fun i => hψ.ext fun a => Additive.toMul.injective (Units.ext ?_)⟩
  have := (hh (Pi.single i a)).conj (hh _) hε ht (hM _) hs
  rwa [hψ.map_eq, ← vecMul_transpose, ← dotProduct_mulVec, single_dotProduct, single_dotProduct,
    mul_left_comm] at this

end MainClauses.AnabelianReciprocity.ProP.Motives.CurveMembers
