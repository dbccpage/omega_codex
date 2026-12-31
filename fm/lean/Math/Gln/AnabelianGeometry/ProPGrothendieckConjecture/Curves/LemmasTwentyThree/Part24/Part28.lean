import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part27

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {U U' V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' m m' μ : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
structure xD (X : CharPTower p) (U V : OpenNormalSubgroup X.F) {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) (ω : X.E) (M : ℕ) (F : Fin r → X.E) : Prop where
  k : xK X
  gv : HasTwoPoleForms X S
  le : U.toSubgroup ≤ V.toSubgroup
  ne : ∃ γ, γ ∉ V
  o1 : ω ∈ levelSubfield X ⊤
  o2 : ∀ W, IsPlaceTrivialOnConstants X.k W → IsRegularFormAt X W ω
  f1 : ∀ j, HasDivisor₂ X ⊤ ![S j.succ, S 0] ![M, -M] (F j) ∧ ∀ i ≠ j, hasValueAt₂ (S i.succ) (F j) (1 : X.k)
  gl : ∀ (o : Bool) σ W W', (if o then AreGluedPlaces X U.toSubgroup S σ W W' else AreGluedPlaces X U.toSubgroup ![S 0] σ W W') → ∃ β, IsLevelMapOver X V.toSubgroup σ β ∧ carriesPlaceOnLevel V.toSubgroup β W W' ∧ β ω * X.d (β X.x) = ω ∧ (∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, β m * X.d (β X.x) = m) ∧
    (∀ a ∈ levelSubfield X V.toSubgroup, X.d (β a) = β (X.d a) * X.d (β X.x)) ∧ (∀ a ∈ levelSubfield X ⊤, β a ∈ levelSubfield X ⊤) ∧ ∀ j, o ∨ carriesPlaceOnLevel ⊤ β (S j.succ) (S j.succ) → β (F j) = F j
theorem mem_logForms_of_single_place_of_le {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} (l : m ∈ LogFormsWithPolesInOrbits X V ![S 0] U') (le : U ≤ V) : m ∈ LogFormsWithPolesInOrbits X U ![S 0] ⊤ ∧ m ∈ LogFormsWithPolesInOrbits X U S ⊤ := ⟨mem_Lf_top_of_le l le fun i => ⟨i, 1, (one_smul _ _).symm⟩, mem_Lf_top_of_le l le (Fin.forall_fin_one.2 ⟨0, 1, (one_smul _ _).symm⟩)⟩
theorem pow_mul_mem_Ga {o : I} {x : ℕ} (l : m ∈ LogFormsWithPolesInOrbits X V S ⊤) (l' : m' ∈ LogFormsWithPolesInOrbits X V ![S o] ⊤) : m ^ (p ^ x - 1) * m' ∈ PowersOfMeans X V S o x := ⟨m, l, m', l', x, le_rfl, by simp⟩
theorem exists_logForm_pair_not_isRegularFormAt (h : xK X) (gv : HasTwoPoleForms X S) (T : OpenNormalSubgroup X.F) {i j} {γ δ : X.F} (n : i = j → δ * γ⁻¹ ∉ T) : ∃ m ∈ LogFormsWithPolesInOrbits X T.toSubgroup ![γ • S i, δ • S j] T.toSubgroup, ¬ IsRegularFormAt X (γ • S i) m := by
  have k : ∀ ε ∈ T.toSubgroup, ε • γ • S i ≠ δ • S j := fun ε m e => by
    replace e : (δ⁻¹ * ε * γ) • S i = S j := by rw [mul_smul, mul_smul, e, inv_smul_smul]
    obtain rfl := (gv.1 i).2 j _ trivial e
    have := h.ok.2.2.2.2.2.2.2.1 _ _ (gv.1 i).1 e
    rw [mul_assoc, inv_mul_eq_one] at this
    exact n rfl (by rw [this, mul_inv_cancel_right]; exact m)
  exact gv.2 T.toOpenSubgroup i j γ δ (Fin.forall_fin_two.2 ⟨⟨place_smul_group_element _ (gv.1 i).1, Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun ε m e => (k ε m e).elim⟩⟩, place_smul_group_element _ (gv.1 j).1,
    Fin.forall_fin_two.2 ⟨fun ε m e => (k ε⁻¹ (inv_mem m) (inv_smul_eq_iff.2 (Eq.symm e))).elim, fun _ _ _ => rfl⟩⟩)
theorem ne_zero_of_not_isRegularFormAt (n : ¬ IsRegularFormAt X W μ) : μ ≠ 0 := fun z => n fun _ _ => by simp [z]
namespace xD
variable {U V : OpenNormalSubgroup X.F} {r M x : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {ω m₀ : X.E} {F : Fin r → X.E} (D : xD X U V S ω M F)
include D
theorem p0 (w : IsPlaceTrivialOnConstants X.k W) (o : ¬ PlaceCondition X ⊤ ![S 0] W) : (∃ μ ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, ¬ IsRegularFormAt X W μ) ∧ ∀ j, (F j)⁻¹ ∈ W := by
  obtain ⟨γ, -, rfl⟩ := Fin.exists_fin_one.1 ((placeCondition_or_exists_smul_eq ⊤ ![S 0] w).resolve_left o)
  obtain ⟨ε, e⟩ := D.ne
  refine ⟨(exists_logForm_pair_not_isRegularFormAt D.k D.gv V (δ := ε * γ) (i := 0) (j := 0) fun _ => by simpa using e).imp fun _ u => ⟨mem_Lf_top_of_le u.1 le_rfl (Fin.forall_fin_two.2 ⟨⟨0, _, rfl⟩, 0, _, rfl⟩), u.2⟩, fun j => (mem_smul_iff_of_mem_levelSubfield (inv_mem (D.f1 j).1.1) trivial).2 ?_⟩
  obtain ⟨s, u⟩ := D.k.pa _ (D.gv.1 0).1
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
  exact (congrArg _ ((D.f1 j).1.2.1 1 s u)).trans_le (show ((S 0).valuation s ^ (-M : ℤ))⁻¹ ≤ 1 by rw [zpow_neg, inv_inv, zpow_natCast]; exact pow_le_one' u.2.2.1.le M)
theorem p1 (T : OpenNormalSubgroup X.F) (o : PlaceCondition X ⊤ ![S 0] W) (n : ¬ PlaceCondition X ⊤ S W) : ∃ (i : Fin r) (γ : X.F), γ • S i.succ = W ∧ ∃ μ ∈ LogFormsWithPolesInOrbits X T.toSubgroup ![W, (1 : X.F) • S 0] T.toSubgroup, μ ∈ LogFormsWithPolesInOrbits X T.toSubgroup S ⊤ ∧ ¬ IsRegularFormAt X W μ := by
  obtain ⟨i, γ, -, rfl⟩ := (placeCondition_or_exists_smul_eq ⊤ S o.1).resolve_left n
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
  · exact (o.2 0 γ trivial rfl).elim
  exact ⟨i, γ, rfl, (exists_logForm_pair_not_isRegularFormAt D.k D.gv T (δ := 1) fun e => (i.succ_ne_zero e).elim).imp fun _ u => ⟨u.1, mem_Lf_top_of_le u.1 le_rfl (Fin.forall_fin_two.2 ⟨⟨_, _, rfl⟩, _, _, rfl⟩), u.2⟩⟩
theorem off (x0 : x ≠ 0) (o : PlaceCondition X ⊤ ![S 0] W) (u : X.IsParameterAtPlace W s) (w' : IsPlaceTrivialOnConstants X.k W') (l₀ : m₀ ∈ X.M ⊤) (n₀ : W.valuation (m₀ / X.d s) = 1) (l : μ ∈ LogFormsWithPolesInOrbits X V.toSubgroup S ⊤) (c : PlaceCondition X ⊤ S W ∧ μ = m₀ ∨ ¬ IsRegularFormAt X W μ)
    (H : ∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, z / (μ ^ (p ^ x - 1) * m₀) ∈ valueAgreementSubring o.1 w' σ) : AreGluedPlaces X U.toSubgroup ![S 0] σ W W' ∧ ω / m₀ ∈ valueAgreementSubring o.1 w' σ ∧ (m₀ / μ) ^ M / ∏ j, F j ∈ valueAgreementSubring o.1 w' σ ∧
      ∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, wr X m m' / m₀ ^ 3 ∈ valueAgreementSubring o.1 w' σ := by
  have h := D.k
  have := Fact.mk h.pp
  have m0 : m₀ ≠ 0 := fun z => by simp [z] at n₀
  have μ0 : μ ≠ 0 := c.elim (·.2 ▸ m0) ne_zero_of_not_isRegularFormAt
  have q0 : p ^ x - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ h.pp.one_lt x0)
  have lU := mem_Lf_top_of_le l D.le fun i => ⟨i, 1, (one_smul _ _).symm⟩
  have A : ∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup ![S 0] ⊤, m / m₀ ∈ valueAgreementSubring o.1 w' σ := fun m k => by simpa only [mul_div_mul_left _ _ (pow_ne_zero _ μ0)] using H _ (pow_mul_mem_Ga lU k)
  have B : ∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup S ⊤, (m / μ) ^ (p ^ x - 1) ∈ valueAgreementSubring o.1 w' σ := fun m k => by simpa only [mul_div_mul_right _ _ m0, div_pow] using H _ (pow_mul_mem_Ga k (mem_logForms_of_mem_forms_top l₀))
  have o' : PlaceCondition X ⊤ ![S 0] W' := by_contra fun n => (D.p0 w' n).1.elim fun m k => k.2 (h.rm (l₀.2 W') m0 (mem_and_mem_of_mem_valueAgreement (A m (mem_logForms_of_single_place_of_le k.1 D.le).1)).2)
  obtain ⟨s', u'⟩ := h.pa W' w'
  have gu : ∀ {J : Type} (S' : J → _), PlaceCondition X ⊤ S' W → PlaceCondition X ⊤ S' W' → (∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup S' ⊤, m / m₀ ∈ valueAgreementSubring o.1 w' σ) → AreGluedPlaces X U.toSubgroup S' σ W W' := fun S' a a' k => by
    obtain ⟨c, e⟩ := h.ev W o.1 _ (l₀.2 W s u)
    obtain ⟨c', e'⟩ := h.ev W' w' _ (l₀.2 W' s' u')
    have c0 : σ c ≠ 0 := (map_ne_zero σ).2 (mt (valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place o.1) e).2 n₀.not_lt)
    obtain ⟨m₁, l₁, n₁⟩ := h.nz u'
    refine ⟨a, a', s, s', c' / σ c, div_ne_zero (mt (valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place w') e').2 fun z => n₁.not_lt (by simpa only [mul_comm (m₀ / _), div_mul_div_cancel₀ m0] using valuation_mul_lt_one_of_lt_one_of_mem₂ z (mem_and_mem_of_mem_valueAgreement (A _ (mem_logForms_of_mem_forms_top l₁))).2)) c0, u, u', fun m q t f => ?_⟩
    obtain ⟨d, g, g'⟩ := k m q
    have i := hasValueAt_mul (algebraMap_mem_of_place o.1) g e
    have i' := hasValueAt_mul (algebraMap_mem_of_place w') g' e'
    rw [div_mul_div_cancel₀ m0] at i i'
    rw [hasValueAt_unique₂ (algebraMap_mem_of_place o.1) f i, map_mul, mul_comm (σ d), ← mul_assoc, div_mul_cancel₀ _ c0, mul_comm]; exact i'
  have G0 := gu ![S 0] o o' A
  obtain ⟨β, b1, b2, b3, b4, b5, GT, b6⟩ := D.gl false σ W W' G0
  have f0 : m₀ ∈ levelSubfield X V.toSubgroup := h.fl (mem_logForms_of_mem_forms_top (S := S) (U := ⊤) l₀)
  have e0 := b4 m₀ (mem_logForms_of_mem_forms_top l₀)
  have b0 := right_ne_zero_of_mul (e0.trans_ne m0)
  have fx : ∀ a ∈ levelSubfield X V.toSubgroup, β a * X.d (β X.x) = a → a / X.d s ∈ W → β (a / m₀) = a / m₀ ∧ a / m₀ ∈ valueAgreementSubring o.1 w' σ := fun a f e k =>
    have : β (a / m₀) = a / m₀ := by rw [levelMap_div b1 f f0, ← mul_div_mul_right _ _ b0, e, e0]
    ⟨this, h.br b1 b2 _ _ (div_mem f f0) this (div_mem_of_valuation_div_eq_one k n₀)⟩
  have dv : ∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, m / m₀ ∈ valueAgreementSubring o.1 w' σ ∧ X.d (m / m₀) / m₀ ∈ valueAgreementSubring o.1 w' σ := fun m k =>
    have a := fx m (h.fl k) (b4 m k) (k.2 W o s u)
    ⟨a.2, (fx _ (h.fd (div_mem (h.fl k) f0)) (by rw [← b5 _ (div_mem (h.fl k) f0), a.1]) (h.rg u _ (mem_and_mem_of_mem_valueAgreement a.2).1)).2⟩
  refine ⟨G0, (fx ω (mem_levelSubfield_of_mem_top D.o1) b3 (D.o2 W o.1 s u)).2, ?_, fun m k m' k' => by rw [wr_div_cube m0, sub_div, mul_div_assoc, mul_div_assoc]; exact sub_mem (mul_mem (dv m k).1 (dv m' k').2) (mul_mem (dv m' k').1 (dv m k).2)⟩
  have fF : ∀ j, F j ∈ levelSubfield X ⊤ := fun j => (D.f1 j).1.1
  rcases c with ⟨c, rfl⟩ | c
  · have c' : PlaceCondition X ⊤ S W' := by_contra fun n => let ⟨_, _, _, m, _, k, z⟩ := D.p1 U o' n; z (h.rm (l₀.2 W') m0 (mem_valuationSubring_of_pow_mem q0 (mem_and_mem_of_mem_valueAgreement (B m k)).2))
    obtain ⟨β, b1, b2, -, -, -, -, b6⟩ := D.gl true σ W W' (gu S c c' fun m k => values_at_places_of_charP (p := p) (n := x - 1) h.ev fun j _ => by
      have := H _ ⟨_, add_natCast_mul_mem_logForms k lU j, μ, mem_logForms_of_mem_forms_top l₀, 1, Nat.one_le_iff_ne_zero.2 x0, rfl⟩
      rwa [prime_pow_form_ratio_identity h.pp.ne_zero (Nat.one_le_iff_ne_zero.2 x0) m0 m0, div_self m0, one_pow, mul_one, mul_one, pow_one, add_div, mul_div_cancel_right₀ _ m0] at this)
    rw [div_self m0, one_pow, one_div, ← Finset.prod_inv_distrib]
    exact prod_mem fun j _ => h.br b1 b2 _ _ (inv_mem (mem_levelSubfield_of_mem_top (fF j))) (by rw [levelMap_inv b1 (mem_levelSubfield_of_mem_top (fF j)), b6 j (.inl rfl)]) (mem_and_inv_mem_of_valuation_eq_one ((D.f1 j).1.2.2 W (Of_of_Of_top_of_translates c (Fin.forall_fin_two.2 ⟨⟨_, 1, (one_smul _ _).symm⟩, _, 1, (one_smul _ _).symm⟩)))).2
  obtain ⟨i, γ, rfl, ν, k1, k2, k3⟩ := D.p1 U o fun z => c (l.2 _ z)
  obtain ⟨ε, eU, rfl⟩ : ∃ ε ∈ U.toSubgroup, ε • γ • S i.succ = W' := by
    obtain ⟨m₁, l₁, n₁⟩ := h.nz u'
    have a := (valuation_lt_one_iff_of_mem_valueAgreement (B _ (mem_logForms_of_mem_forms_top l₁))).1 (by rw [map_pow]; exact pow_lt_one' (h.pv o.1 c (l₁.2 _)) q0)
    have b := mem_valuationSubring_of_pow_mem q0 (mem_and_mem_of_mem_valueAgreement (inv_pow (ν / μ) _ ▸ inv_mem_valueAgreement (B _ k2) (.inl (by rw [← inv_pow, inv_div]; exact pow_mem (h.pd o.1 k1 k3 l) _)))).2
    rw [map_pow, pow_lt_one_iff q0] at a
    refine (Fin.exists_fin_two.1 ((placeCondition_or_exists_smul_eq U.toSubgroup ![γ • S i.succ, (1 : X.F) • S 0] w').resolve_left fun z => n₁.not_lt ?_)).resolve_right fun ⟨ε, _, e⟩ => o'.2 0 ε trivial (by simpa using e)
    rw [← div_mul_div_cancel₀ μ0]; exact valuation_mul_lt_one_of_lt_one_of_mem₂ a (h.rm (k1.2 _ z) (ne_zero_of_not_isRegularFormAt k3) (inv_div ν μ ▸ b) s' u')
  have eV := D.le eU
  replace b2 : carriesPlaceOnLevel V.toSubgroup β (γ • S i.succ) (γ • S i.succ) := fun a f => (mem_smul_iff_of_mem_levelSubfield (b1.1.mapsTo f) eV).symm.trans (b2 a f)
  refine mem_valueAgreementSubring_smul_place (div_mem (pow_mem (div_mem f0 (h.fl l)) _) (prod_mem fun j _ => mem_levelSubfield_of_mem_top (fF j))) eV ?_
  have s0 := h.s0 u
  have d0 := h.d0 u
  have fs := mem_levelSubfield_of_mem_top (V := V.toSubgroup) u.2.1
  have fa := div_mem (pow_mem (div_mem f0 (div_mem (h.fd fs) fs)) M) (mem_levelSubfield_of_mem_top (fF i))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), show (m₀ / μ) ^ M / (F i * ∏ j ∈ Finset.univ.erase i, F j) = (μ / (X.d s / s))⁻¹ ^ M * ((m₀ / (X.d s / s)) ^ M / F i) * ∏ j ∈ Finset.univ.erase i, (F j)⁻¹ by
    rw [Finset.prod_inv_distrib, ← mul_div_assoc, ← mul_pow, inv_div, mul_comm (_ / μ), div_mul_div_cancel₀ (div_ne_zero d0 s0), ← div_div, div_eq_mul_inv]]
  refine mul_mem (mul_mem (pow_mem (inv_mem_valueAgreement ((h.lg u l).elim fun n e => ⟨_, e, by rwa [map_intCast]⟩) (.inl (mem_and_inv_mem_of_valuation_eq_one (h.po u l c)).2)) _) ?_) (prod_mem fun j q => ?_)
  · have v : (γ • S i.succ).valuation (F i) = (γ • S i.succ).valuation s ^ M := by
      have t : X.IsParameterAtPlace (S i.succ) s := by simpa using extendsImageOnConstants_smul γ⁻¹ u
      have k : (S i.succ).valuation (F i / s ^ M) = 1 := by rw [map_div₀, show (S i.succ).valuation (F i) = (S i.succ).valuation s ^ (M : ℤ) from (D.f1 i).1.2.1 0 s t, zpow_natCast, map_pow, div_self (by simp [s0])]
      have := mem_and_inv_mem_of_valuation_eq_one k
      have g : F i / s ^ M ∈ levelSubfield X ⊤ := div_mem (fF i) (pow_mem u.2.1 M)
      have := valuation_eq_one_of_mem_of_inv_mem₇ (fun z => by simp [z] at k) ((mem_smul_iff_of_mem_levelSubfield (γ := γ) g trivial).2 this.1) ((mem_smul_iff_of_mem_levelSubfield (inv_mem g) trivial).2 this.2)
      rwa [map_div₀, map_pow, div_eq_one_iff_eq (by simp [s0])] at this
    obtain ⟨t, e⟩ := h.ev _ o.1 ((m₀ / (X.d s / s)) ^ M / F i) (div_mem_of_valuation_le₂ (by rw [v, map_pow, div_div_eq_mul_div, mul_div_right_comm, map_mul, n₀, one_mul]))
    have e' := hasValueAt_beta b1 fa b2 e
    have η := mem_and_inv_mem_of_valuation_eq_one (h.or b1 o.1 b2 fs s0)
    have βs := mt (levelMap_eq_zero_iff b1 fs).1 s0
    have βd := mt (levelMap_eq_zero_iff b1 (h.fd fs)).1 d0
    have g : hasValueAt₂ (γ • S i.succ) (X.d (β s) / β s / (X.d s / s)) (1 : X.k) := lt_of_eq_of_lt (congrArg _ (by rw [X.d.leibniz_div, map_one]; simp only [smul_eq_mul]; field_simp)) (valuation_mul_lt_one_of_lt_one_of_mem₂ u.2.2.1 (mul_mem (h.rg u _ η.1) η.2))
    have := hasValueAt_mul (algebraMap_mem_of_place o.1) (hasValueAt_pow (algebraMap_mem_of_place o.1) g M) e'
    rw [levelMap_div b1 (pow_mem (div_mem f0 (div_mem (h.fd fs) fs)) M) (mem_levelSubfield_of_mem_top (fF i)), b6 i (.inr fun a f => (mem_smul_iff_of_mem_levelSubfield (γ := γ) (GT a f) trivial).symm.trans ((b2 a (mem_levelSubfield_of_mem_top f)).trans (mem_smul_iff_of_mem_levelSubfield f trivial))), beta_pow₂ b1 (div_mem f0 (div_mem (h.fd fs) fs)), levelMap_div b1 f0 (div_mem (h.fd fs) fs), levelMap_div b1 (h.fd fs) fs,
      ← mul_div_assoc, ← mul_pow, one_pow, one_mul, b5 s fs, show β (X.d s) * X.d (β X.x) / β s / (X.d s / s) * (β m₀ / (β (X.d s) / β s)) = β m₀ * X.d (β X.x) / (X.d s / s) by field_simp, e0] at this
    exact ⟨t, e, this⟩
  have := hasValueAt_inv (algebraMap_mem_of_place o.1) ((smul_valuation_lt_one_iff_of_mem_levelSubfield (γ := γ) (sub_mem (fF j) (algebraMap_mem_levelSubfield _)) trivial).2 ((D.f1 j).2 i (Finset.ne_of_mem_erase q).symm)) one_ne_zero
  exact ⟨_, this, by simpa using this⟩
end xD
end ProPGrothendieck.CurveTowers.W.X
