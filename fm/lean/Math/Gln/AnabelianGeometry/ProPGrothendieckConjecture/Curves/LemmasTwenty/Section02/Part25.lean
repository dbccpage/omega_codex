import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.FinitelyGeneratedFields ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements k0_alg)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q)
theorem galois_section02_lemma3 (N : Subgroup Y.Q) : IsGalois (fx (Qb p) T.af N) T.KK := by
  have key : ∀ E F : IntermediateField (Qb p) T.KK, E ≤ F → IsGalois E T.KK → IsGalois F T.KK := fun E F hle hG => by
    let _ : Algebra E F := (inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower E F T.KK := IsScalarTower.of_algebraMap_eq fun x => (coe_inclusion hle x).symm
    exact IsGalois.tower_top_of_isGalois E _ _
  exact key _ _ (tower_fixedField_top_le T N) (tower_isGalois_fixedField_top T)
theorem section02_lemma2 (N : Subgroup Y.Q) (c : IsClosed (N : Set Y.Q)) (R R' : ValuationSubring T.KK) (h : ∀ z ∈ fx (Qb p) T.af N, z ∈ R ↔ z ∈ R') : ∃ d ∈ N, ∀ z, T.af d z ∈ R' ↔ z ∈ R := by
  have := galois_section02_lemma3 T N
  obtain ⟨γ, hγ⟩ := exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := fx (Qb p) T.af N) R R' (SetLike.ext fun z : fx (Qb p) T.af N => h z z.2)
  obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N c γ.toRingEquiv fun z hz => γ.commutes ⟨z, (tower_mem_fixedField_iff T _ z).2 hz⟩
  exact ⟨d, hd, fun z => by rw [e]; exact hγ z⟩
theorem section02_lemma1 : ∃ t : T.KK, Algebra.IsAlgebraic (Qb p)⟮t⟯ T.KK := by
  by_cases h : ∃ x ∈ fx (Qb p) T.af ⊤, Transcendental (Qb p) x
  · exact let ⟨x, a, b⟩ := h; ⟨x, k0_alg T a b⟩
  have := galois_section02_lemma3 T ⊤
  have : Algebra.IsAlgebraic (Qb p) (fx (Qb p) T.af ⊤) := ⟨fun x => IntermediateField.isAlgebraic_iff.2 (not_not.1 fun o => h ⟨x, x.2, o⟩)⟩
  have := Algebra.IsAlgebraic.trans (Qb p) (fx (Qb p) T.af ⊤) T.KK
  exact ⟨0, .tower_top (K := Qb p) _⟩
theorem section02_lemma5 (d d' : Y.Q) (z : T.KK) : T.af (d * d') z = T.af d (T.af d' z) := by rw [map_mul]; rfl
variable {T} {v : AbsoluteValue T.KK ℝ} (hv : IsNonarchimedean v) {U K I : Subgroup Y.Q}
include hv
theorem hu_one (c : IsClosed (U : Set Y.Q)) (σ : RingAut T.KK) (h : ∀ a ∈ fx (Qb p) T.af U, v (σ a) = v a) : ∃ d ∈ U, ∀ a, v (σ a) = v (T.af d a) := by
  obtain ⟨R, r, -⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  obtain ⟨d, d1, d2⟩ := section02_lemma2 T U c (R.comap (σ : T.KK →+* T.KK)) R fun z o => by rw [r, ← h z o, ← r]; rfl
  refine ⟨d, d1, fun a => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  have := galois_section02_lemma3 T U
  obtain ⟨n, n0, b, e⟩ := L.exists_valuation_pow_eq_of_isAlgebraic (L := fx (Qb p) T.af U) (R.comap (σ : T.KK →+* T.KK)).valuation a0 (Algebra.IsAlgebraic.isAlgebraic _)
  have e : (R.comap (σ : T.KK →+* T.KK)).valuation (a ^ n) = (R.comap (σ : T.KK →+* T.KK)).valuation b := (map_pow ..).trans e
  have key : ∀ τ : RingAut T.KK, (∀ z, τ z ∈ R ↔ z ∈ R.comap (σ : T.KK →+* T.KK)) → ∀ x y, y ≠ 0 → (R.comap (σ : T.KK →+* T.KK)).valuation x = (R.comap (σ : T.KK →+* T.KK)).valuation y → v (τ x) ≤ v (τ y) := fun τ o x y y0 e => by
    have := (r _).1 ((o (x / y)).2 ((ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_div₀, e, div_self (by simpa using y0)])))
    rwa [map_div₀, map_div₀, div_le_one (v.pos (by simpa using y0))] at this
  have a1 := pow_ne_zero n a0
  have b0 : b.1 ≠ 0 := fun o => a1 (by rwa [o, map_zero, map_eq_zero] at e)
  have e1 := le_antisymm (key σ (fun _ => Iff.rfl) _ _ b0 e) (key σ (fun _ => Iff.rfl) _ _ a1 e.symm)
  have e2 := le_antisymm (key _ d2 _ _ b0 e) (key _ d2 _ _ a1 e.symm)
  rw [(tower_mem_fixedField_iff T _ _).1 b.2 d d1, ← h b b.2, ← e1] at e2
  simp only [map_pow] at e2
  exact ((pow_left_inj₀ (v.nonneg _) (v.nonneg _) n0).1 e2).symm
theorem section02_lemma6 (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (kU : K ≤ U) (cK : IsClosed (K : Set Y.Q)) (nK : (K.subgroupOf U).Normal) (hI : I = DistinguishedElements T v ∩ U) (cI : IsClosed (I : Set Y.Q)) (vI : ∀ d ∈ I, ∀ a, v (T.af d a) = v a)
    {V : ValuationSubring T.KK} {s} (h : IsPlaceTrivialOnConstants (Qb p) V) (l : V.valuation s < 1) (s0 : s ≠ 0) (A : Subring T.KK) (H : ∀ a ∈ A, ∃ f, (a, f) ∈ huG h l ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n f‖) (v a))
    (fr : ∀ a ∈ fx (Qb p) T.af (I ⊔ K), ∃ b ∈ A, b ≠ 0 ∧ a * b ∈ A) (σ : RingAut T.KK) (g : padicAbsGaloisGroup p) (cm : ∀ q, Commute σ (T.af q)) (sg : ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c))
    {e} (eU : e ∈ U) (mv : ∀ a f, (a, f) ∈ huG h l → (T.af e (σ a), PowerSeries.map (g : Qb p →+* Qb p) f) ∈ huG h l) {a} (m : a ∈ fx (Qb p) T.af (I ⊔ K)) :
    T.af e (σ a) ∈ fx (Qb p) T.af (I ⊔ K) ∧ (v a ≤ 1 → v (T.af e (σ a)) ≤ 1) := by
  obtain ⟨R0, r, r'⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  have mI : ∀ d, d ∈ I ↔ d ∈ DistinguishedElements T v ∧ d ∈ U := Set.ext_iff.1 hI
  have eJ := Subgroup.coe_mul_of_left_le_normalizer_right I K fun d o => (Subgroup.normal_subgroupOf_iff_le_normalizer kU).1 nK ((mI d).1 o).2
  have uq : ∀ R, huD h l R → ∀ a ∈ fx (Qb p) T.af K, a ∈ R ↔ v a ≤ 1 := fun R d a o => by
    obtain ⟨j, j1, j2⟩ := section02_lemma2 T (I ⊔ K) (eJ ▸ (cI.isCompact.mul cK.isCompact).isClosed) R R0 fun z o => let ⟨_, b1, b2, b3⟩ := fr z o; (mem_iff_abv_le_one_of_mul_mem h l d v A H b1 b2 b3).trans (r z).symm
    obtain ⟨i, i1, κ, κ1, rfl⟩ := eJ.le j1
    rw [← j2, r, section02_lemma5, (tower_mem_fixedField_iff T _ _).1 o κ κ1, vI i i1]
  obtain ⟨R, d⟩ := exists_huD h l s0 (R0.comap (algebraMap (Qb p) T.KK)) fun c => by rw [← hc, ← r]; rfl
  have d' : huD h l (R.comap (T.af e * σ : RingAut T.KK)) := by
    refine ⟨fun c => ?_, fun a f o u => ?_⟩
    · show T.af e (σ _) ∈ R ↔ _
      rw [sg, T.lin.1, d.1, isom_bar]
    · have nn : ∀ n, ‖PowerSeries.coeff n (PowerSeries.map (g : Qb p →+* Qb p) f)‖ = ‖PowerSeries.coeff n f‖ := fun n => by rw [PowerSeries.coeff_map]; exact isom_bar g _
      have := d.2 _ _ (mv a f o) fun n => (nn n).trans_le (u n)
      refine ⟨this.1, fun n o => ?_⟩
      show T.af e (σ _) ∈ R
      rw [map_inv₀, map_inv₀]
      exact this.2 n ((nn n).trans o)
  have c1 : ∀ q z, σ (T.af q z) = T.af q (σ z) := fun q z => DFunLike.congr_fun (cm q).eq z
  have c2 : ∀ w q z, T.af q (T.af w (σ z)) = T.af w (σ (T.af (w⁻¹ * q * w) z)) := fun w q z => by
    rw [c1, ← section02_lemma5, ← section02_lemma5, ← mul_assoc, mul_inv_cancel_left]
  have fK : ∀ a ∈ fx (Qb p) T.af K, T.af e (σ a) ∈ fx (Qb p) T.af K := fun a o => (tower_mem_fixedField_iff T _ _).2 fun q u => by
    rw [c2, (tower_mem_fixedField_iff T _ _).1 o (e⁻¹ * q * e) (nK.conj_mem' ⟨q, kU u⟩ u ⟨e, eU⟩)]
  have vK : ∀ a ∈ fx (Qb p) T.af K, v a ≤ 1 ↔ v (T.af e (σ a)) ≤ 1 := fun a o => (uq _ d' a o).symm.trans (uq _ d _ (fK a o))
  have mK : a ∈ fx (Qb p) T.af K := (tower_mem_fixedField_iff T _ _).2 fun q u => (tower_mem_fixedField_iff T _ _).1 m q (Subgroup.mem_sup_right u)
  refine ⟨(tower_mem_fixedField_iff T _ _).2 fun j j1 => ?_, (vK a mK).1⟩
  obtain ⟨i, i1, κ', κ1', rfl⟩ := eJ.le j1
  obtain ⟨κ, κ1, κ2⟩ := section02_lemma2 T K cK R0 (R0.comap (T.af e * σ : RingAut T.KK)) fun z o => (r z).trans ((vK z o).trans (r _).symm)
  have κ3 : ∀ z, T.af (e * κ) (σ z) ∈ R0 ↔ z ∈ R0 := fun z => by rw [section02_lemma5, ← c1]; exact κ2 z
  have wU := U.mul_mem eU (kU κ1)
  have : (e * κ)⁻¹ * i * (e * κ) ∈ I := (mI _).2 ⟨fun z o => by
    have := ((mI i).1 i1).1 _ ((r _).1 ((κ3 z).2 ((r z).2 o)))
    rw [c2, ← map_sub, ← map_sub, ← r', valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, ← map_inv₀, κ3, map_eq_zero, map_eq_zero, ← valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, r'] at this
    exact this, U.mul_mem (U.mul_mem (U.inv_mem wU) ((mI i).1 i1).2) wU⟩
  have e' : T.af e (σ a) = T.af (e * κ) (σ a) := by rw [section02_lemma5, ← c1 κ, (tower_mem_fixedField_iff T _ _).1 mK κ κ1]
  show T.af (i * κ') _ = _
  rw [section02_lemma5, (tower_mem_fixedField_iff T _ _).1 (fK a mK) κ' κ1', e', c2, (tower_mem_fixedField_iff T _ _).1 m _ (Subgroup.mem_sup_left this)]
omit hv in
theorem section02_lemma4 (lu : ProPGrothendieck.CurveTowers.T.K.SmoothLayersFormModPower) : UniqueUpToLayer := by
  intro p _ Y T v D ζ U s hv hc hz sm K I W kU cK nK hI dk _ σ g cm sg sv
  refine ⟨hu_one hv U.isClosed σ sv, fun W' dk' le ss sW => ?_⟩
  obtain ⟨⟨I', i1, i2, i3⟩, -⟩ := lu p Y T v D ζ U s hv hc hz sm
  obtain ⟨t, _⟩ := section02_lemma1 T
  obtain ⟨V, h, l, s0, aV, -, ex, bk⟩ := mem_disc_of_series_coeff_le_one t dk'
  obtain ⟨-, -, -, -, -, dv, -⟩ := mem_disc_of_series_coeff_le_one t dk
  have key : ∀ (σ : RingAut T.KK) (g : padicAbsGaloisGroup p), (∀ q, Commute σ (T.af q)) → (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) → σ s = s → ∀ e ∈ U.toSubgroup, (∀ a ∈ V, T.af e (σ a) ∈ V) → ∀ a ∈ W'.A, T.af e (σ a) ∈ W'.A :=
    fun σ g cm sg ss e eU eV a m => by
    have mv : ∀ a f, (a, f) ∈ huG h l → (T.af e (σ a), PowerSeries.map (g : Qb p →+* Qb p) f) ∈ huG h l := fun a f o => map_mem_huG h l (T.af e * σ : RingAut T.KK) g
      (fun c => (congrArg (T.af e) (sg c)).trans (T.lin.1 _ _)) ((congrArg (T.af e) ss).trans ((tower_mem_fixedField_iff T _ _).1 dk.2.1.1 e eU)) eV o
    obtain ⟨m1, m2, -⟩ := (dk'.2.2.1 a).1 m
    obtain ⟨a1, a2⟩ := section02_lemma6 hv hc kU cK nK hI (by rw [hI, ← i1]; exact i2.inter U.isClosed) (fun d o => i3 d (i1.ge (hI.le o).1)) h l s0 W'.A (fun a o => (ex a o).imp fun _ o => ⟨o.1, o.2.1⟩)
      (fun a o => (dk'.2.2.2.2.1 a o).1) σ g cm sg eU mv m1
    obtain ⟨f, f1, f2, f3⟩ := ex a m
    refine bk _ a1 (a2 m2) _ (mv a f f1) (fun n => ?_) fun c c1 => ?_
    · rw [PowerSeries.coeff_map]; exact (isom_bar g _).trans_le ((f2.2 ⟨n, rfl⟩).trans m2)
    · refine ((f3 (g.symm c) ((isom_bar _ _).trans_lt c1)).map (g : Qb p →+* Qb p) (continuous_padicAbsGaloisGroup g)).congr fun n => ?_
      simp
  have sm : ∀ V₁ V₂ : ValuationSubring T.KK, IsPlaceTrivialOnConstants (Qb p) V₁ → IsPlaceTrivialOnConstants (Qb p) V₂ → V₁.valuation s < 1 → V₂.valuation s < 1 → (∀ a ∈ W.A, a ∈ V₁) → (∀ a ∈ W.A, a ∈ V₂) → ∀ a ∈ fx (Qb p) T.af U.toSubgroup, a ∈ V₁ → a ∈ V₂ :=
    fun V₁ V₂ h1 h2 l1 l2 a1 a2 a m o => by
    have z : ∀ V : ValuationSubring T.KK, IsPlaceTrivialOnConstants (Qb p) V → V.valuation s < 1 → (∀ a ∈ W.A, a ∈ V) → ∀ b ∈ W.A, V.valuation b < 1 → b / s ∈ W.A := fun V h l aV b m o => by
      obtain ⟨c, c1⟩ := dv b m
      obtain rfl : c = 0 := eq_zero_of_valuation_lt_one_of_Pl h o (by simpa [mul_div_cancel₀, s0] using valuation_mul_lt_one_of_mem₂ l (aV _ c1))
      simpa using c1
    obtain ⟨b, b1, b2, b3⟩ := (dk.2.2.2.2.1 a m).1
    refine mem_place_of_mul_mem_of_div_mem t h2 l2 s0 W.A a2 (fun b b1 b3 b4 => ⟨z _ h2 l2 a2 b b1 b4, z _ h1 l1 a1 _ b3 ?_⟩) b1 b2 b3
    convert valuation_mul_lt_one_of_mem₂ l1 (mul_mem o (a1 _ (z _ h2 l2 a2 b b1 b4))) using 2
    field
  have h' : IsPlaceTrivialOnConstants (Qb p) (V.comap (σ : T.KK →+* T.KK)) := place_of_ne_top_of_isAlgClosed (fun o => h.1 (top_unique fun x _ => by simpa using o.ge (ValuationSubring.mem_top (σ.symm x)))) fun c => show σ _ ∈ V from sg c ▸ place_algebraMap_mem h _
  have l' : (V.comap (σ : T.KK →+* T.KK)).valuation s < 1 := (valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).imp id fun o u => o (by simpa [ss] using u))
  have a' : ∀ a ∈ W.A, a ∈ V.comap (σ : T.KK →+* T.KK) := fun a o => aV _ (le (sW.le ⟨a, o, rfl⟩))
  obtain ⟨e, eU, eV⟩ := section02_lemma2 T U.toSubgroup U.isClosed V (V.comap (σ : T.KK →+* T.KK)) fun z o => ⟨sm _ _ h h' l l' (fun a o => aV a (le o)) a' z o, sm _ _ h' h l' l a' (fun a o => aV a (le o)) z o⟩
  have c1 : ∀ q z, σ (T.af q z) = T.af q (σ z) := fun q z => DFunLike.congr_fun (cm q).eq z
  have iv : ∀ z, T.af e (T.af e⁻¹ z) = z := fun z => by rw [← section02_lemma5, mul_inv_cancel, map_one]; rfl
  have iv' : ∀ z, T.af e⁻¹ (T.af e z) = z := fun z => by rw [← section02_lemma5, inv_mul_cancel, map_one]; rfl
  have k1 := key σ g cm sg ss e eU fun a o => c1 e a ▸ (eV a).2 o
  have k2 := key σ.symm g.symm (fun q => (cm q).inv_left) (fun c => σ.symm_apply_eq.2 (by rw [sg, g.apply_symm_apply])) (σ.symm_apply_eq.2 ss.symm) e⁻¹ (inv_mem eU)
    fun a o => (eV _).1 (show σ _ ∈ V by rwa [iv, σ.apply_symm_apply])
  refine ⟨e⁻¹, inv_mem eU, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, o, rfl⟩
    exact ⟨_, k1 a o, iv' _⟩
  · rintro _ ⟨a, o, rfl⟩
    exact ⟨_, k2 a o, by rw [c1, σ.apply_symm_apply]⟩
end ProPGrothendieck.CurveTowers.T.B
