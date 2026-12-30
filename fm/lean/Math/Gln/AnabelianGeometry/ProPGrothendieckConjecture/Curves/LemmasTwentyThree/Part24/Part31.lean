import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {U U' V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' m m' μ : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
def xG (U V : OpenNormalSubgroup X.F) {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) : Prop := ∀ (j : Fin r) σ W W' β, AreGluedPlaces X U.toSubgroup (S ∘ Fin.succ) σ W W' → IsLevelMapOver X V.toSubgroup σ β → (∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, β m * X.d (β X.x) = m) → carriesPlaceOnLevel ⊤ β (S j.succ) (S j.succ)
theorem mem_forms_and_logForms_of_le (l : m ∈ X.M V) (le : U ≤ V) : m ∈ X.M U ∧ m ∈ LogFormsWithPolesInOrbits X U S U' := ⟨⟨l.1.imp fun _ u => ⟨fun γ q => u.1 γ (le q), u.2⟩, l.2⟩, l.1.imp fun _ u => ⟨fun γ q => u.1 γ (le q), u.2⟩, fun W _ => l.2 W⟩
theorem Gu_mono (le : U ≤ V) (g : AreGluedPlaces X U S σ W W') : AreGluedPlaces X V S σ W W' := let ⟨a, b, s, s', c, c0, u, u', k⟩ := g; ⟨a, b, s, s', c, c0, u, u', fun m q => k m (mem_Lf_top_of_le q le fun i => ⟨i, 1, (one_smul _ _).symm⟩)⟩
theorem add_natCast_mul_not_mem_M (l : m ∈ LogFormsWithPolesInOrbits X V S U) (n : m ∉ X.M V) (l' : m' ∈ X.M ⊤) (j : ℕ) : m + j * m' ∉ X.M V := fun q => n ⟨l.1, fun W s u => by simpa [add_div, mul_div_assoc] using sub_mem (q.2 W s u) (mul_mem (natCast_mem W j) (l'.2 W s u))⟩
theorem mem_lhR_of_pow_mem (h : xK X) {w : IsPlaceTrivialOnConstants X.k W} {w' : IsPlaceTrivialOnConstants X.k W'} (n : ℕ) (u : a ^ p ^ n ∈ valueAgreementSubring w w' σ) : a ∈ valueAgreementSubring w w' σ := by
  have := Fact.mk h.pp
  obtain ⟨c, e⟩ := h.ev W w a (mem_valuationSubring_of_pow_mem (NeZero.ne _) (mem_and_mem_of_mem_valueAgreement u).1)
  obtain ⟨d, e'⟩ := h.ev W' w' a (mem_valuationSubring_of_pow_mem (NeZero.ne _) (mem_and_mem_of_mem_valueAgreement u).2)
  exact ⟨c, e, (iterateFrobenius X.k p n).injective ((hasValueAt_unique₂ (algebraMap_mem_of_place w') (hasValueAt_pow (algebraMap_mem_of_place w') e' _) (hasValueAt_map_of_mem_valueAgreement u (hasValueAt_pow (algebraMap_mem_of_place w) e _))).trans (map_pow σ _ _)) ▸ e'⟩
theorem smallNormalSubgroup_g (h : xK X) (p2 : p ≠ 2) (x5 : X5) (x6 : X6) (x9 : X9) {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} (gv : HasTwoPoleForms X S) (V : OpenNormalSubgroup X.F) (nt : V.toOpenSubgroup ≠ ⊤) : ∃ T : OpenSubgroup X.F, ∀ U : OpenNormalSubgroup X.F, U.toSubgroup ≤ T → xG U V S := by
  rcases r with _ | r
  · exact ⟨⊤, fun _ _ j => j.elim0⟩
  have g1 : HasTwoPoleForms X (S ∘ Fin.succ) := ⟨fun i => ⟨(gv.1 _).1, fun j γ m e => Fin.succ_injective _ ((gv.1 _).2 _ γ m e)⟩, fun U i j => gv.2 U _ _⟩
  obtain ⟨T, a, b⟩ := x5 p X V.toOpenSubgroup h.pp h.ok r _ p2 g1
  refine ⟨T, fun U le j σ W W' β g B k z m => ?_⟩
  obtain ⟨β', B', k', q, -⟩ := x6 p X V.toOpenSubgroup h.pp h.ok r _ p2 g1 nt inferInstance σ (b σ W W' (Gu_mono le g))
  have d : ∀ {β J} {S' : J → _}, IsLevelMapOver X V.toSubgroup σ β → (∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup S' ⊤, β m * X.d (β X.x) = m) → ∀ m ∈ X.M V.toSubgroup, ∀ m' ∈ X.M V.toSubgroup, m / m' ∈ levelSubfield X V.toSubgroup ∧ β (m / m') = m / m' := fun {β J S'} B k m q m' q' => by
    have f := h.fl (mem_forms_and_logForms_of_le (S := S') (U' := ⊤) q le_rfl).2
    have f' := h.fl (mem_forms_and_logForms_of_le (S := S') (U' := ⊤) q' le_rfl).2
    refine ⟨div_mem f f', (eq_or_ne m' 0).elim (fun z => by rw [z, div_zero]; exact (levelMap_eq_zero_iff B (zero_mem _)).2 rfl) fun z => ?_⟩
    rw [levelMap_div B f f', ← mul_div_mul_right _ _ (right_ne_zero_of_mul ((k m' (mem_forms_and_logForms_of_le q' le_rfl).2).trans_ne z)), k m (mem_forms_and_logForms_of_le q le_rfl).2, k m' (mem_forms_and_logForms_of_le q' le_rfl).2]
  rw [(adjoin_induction X.k (p := fun a _ => a ∈ levelSubfield X V.toSubgroup ∧ β a = β' a) (by rintro _ ⟨m, q, m', q', rfl⟩; exact ⟨(d B k m q m' q').1, (d B k m q m' q').2.trans (d B' k' m q m' q').2.symm⟩) (fun c => ⟨algebraMap_mem_levelSubfield c, (B.2.1 c).trans (B'.2.1 c).symm⟩)
    (fun a b _ _ u v => ⟨add_mem u.1 v.1, by rw [(B.2.2 a b u.1 v.1).1, (B'.2.2 a b u.1 v.1).1, u.2, v.2]⟩) (fun a _ u => ⟨inv_mem u.1, by rw [levelMap_inv B u.1, levelMap_inv B' u.1, u.2]⟩)
    (fun a b _ _ u v => ⟨mul_mem u.1 v.1, by rw [(B.2.2 a b u.1 v.1).2, (B'.2.2 a b u.1 v.1).2, u.2, v.2]⟩) ((x9 p X V.toOpenSubgroup h.pp h.ok p2 nt inferInstance).2 z (mem_levelSubfield_of_mem_top m))).2]
  simpa using ((q z (mem_levelSubfield_of_mem_top m)).2 1).2 j
namespace xD
variable {U V : OpenNormalSubgroup X.F} {r M x : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {ω m₀ : X.E} {F : Fin r → X.E} (D : xD X U V S ω M F)
include D
theorem mo {T : OpenNormalSubgroup X.F} (le : T.toSubgroup ≤ U.toSubgroup) : xD X T V S ω M F := ⟨D.k, D.gv, le.trans D.le, D.ne, D.o1, D.o2, D.f1, fun o σ W W' g => D.gl o σ W W' (by cases o <;> exact Gu_mono le g)⟩
theorem p2 (T : OpenNormalSubgroup X.F) (w : IsPlaceTrivialOnConstants X.k W) (n : ¬ PlaceCondition X ⊤ (S ∘ Fin.succ) W) {ε} (e : ε ∉ T) : ∃ μ ∈ LogFormsWithPolesInOrbits X T.toSubgroup ![W, ε • W] T.toSubgroup, μ ∈ LogFormsWithPolesInOrbits X T.toSubgroup (S ∘ Fin.succ) ⊤ ∧ ¬ IsRegularFormAt X W μ := by
  obtain ⟨i, γ, -, rfl⟩ := (placeCondition_or_exists_smul_eq ⊤ _ w).resolve_left n
  rw [← mul_smul]
  exact (exists_logForm_pair_not_isRegularFormAt D.k D.gv T (δ := ε * γ) fun _ => by rwa [mul_inv_cancel_right]).imp fun _ u => ⟨u.1, mem_Lf_top_of_le u.1 le_rfl (Fin.forall_fin_two.2 ⟨⟨i, _, rfl⟩, i, _, rfl⟩), u.2⟩
theorem of2 (o : PlaceCondition X ⊤ ![S 0] W) (u : X.IsParameterAtPlace W s) (w' : IsPlaceTrivialOnConstants X.k W') (l₀ : m₀ ∈ X.M ⊤) (n₀ : W.valuation (m₀ / X.d s) = 1) (l : μ ∈ LogFormsWithPolesInOrbits X V.toSubgroup S ⊤) (A : ∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup ![S 0] ⊤, m / m₀ ∈ valueAgreementSubring o.1 w' σ)
    (c : PlaceCondition X ⊤ S W ∧ μ = m₀ ∧ PlaceCondition X ⊤ (S ∘ Fin.succ) W' ∧ (∀ m ∈ LogFormsWithPolesInOrbits X U.toSubgroup (S ∘ Fin.succ) ⊤, m / m₀ ∈ valueAgreementSubring o.1 w' σ) ∨ ¬ IsRegularFormAt X W μ ∧ ∃ ε ∈ U.toSubgroup, ε • W = W') (g2 : xG U V S) : AreGluedPlaces X U.toSubgroup ![S 0] σ W W' ∧ ω / m₀ ∈ valueAgreementSubring o.1 w' σ ∧ (m₀ / μ) ^ M / ∏ j, F j ∈ valueAgreementSubring o.1 w' σ ∧
      ∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, wr X m m' / m₀ ^ 3 ∈ valueAgreementSubring o.1 w' σ := by
  have h := D.k
  have := Fact.mk h.pp
  have m0 : m₀ ≠ 0 := fun z => by simp [z] at n₀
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
  rcases c with ⟨c, rfl, c', k⟩ | ⟨c, ε, eU, rfl⟩
  · rw [div_self m0, one_pow, one_div, ← Finset.prod_inv_distrib]
    exact prod_mem fun j _ => h.br b1 b2 _ _ (inv_mem (mem_levelSubfield_of_mem_top (fF j))) (by rw [levelMap_inv b1 (mem_levelSubfield_of_mem_top (fF j)), b6 j (.inr (g2 j σ W W' β (gu _ (Of_of_Of_top_of_translates c fun i => ⟨_, 1, (one_smul _ _).symm⟩) c' k) b1 b4))]) (mem_and_inv_mem_of_valuation_eq_one ((D.f1 j).1.2.2 W (Of_of_Of_top_of_translates c (Fin.forall_fin_two.2 ⟨⟨_, 1, (one_smul _ _).symm⟩, _, 1, (one_smul _ _).symm⟩)))).2
  obtain ⟨i, γ, rfl, -⟩ := D.p1 U o fun z => c (l.2 _ z)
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
