import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

universe u

namespace PadicSections
namespace O
open PadicSections.B

private lemma iter_add {M : Type*} [AddCommMonoid M] (C : M →+ M) :
    ∀ (i : ℕ) (x y : M), (⇑C)^[i] (x + y) = (⇑C)^[i] x + (⇑C)^[i] y
  | 0, x, y => rfl
  | i + 1, x, y => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, iter_add C i]

private lemma iter_semi {k F : Type u} [Field k] [Field F] [Algebra k F] {q : ℕ}
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier q C) :
    ∀ (i : ℕ) (f : F) (x : KaehlerDifferential k F),
      (⇑C)^[i] (f ^ (q ^ i) • x) = f • (⇑C)^[i] x
  | 0, f, x => by simp
  | i + 1, f, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, pow_mul,
      hC.semi, iter_semi C hC i]

private lemma push_push_inv {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (D : HDiv k F) : HDiv.push σ (HDiv.push σ.inv D) = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have : (HPlace.push σ ∘ HPlace.push σ.inv) = id := funext fun V => HPlace.push_inv σ V
  rw [this, Finsupp.mapDomain_id]

private lemma cartier_iterate_divisor_bound {k F : Type u} [Field k] [Field F] [Algebra k F] {q : ℕ}
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (hH : ∀ (D : HDiv k F), ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D), C ω ∈ BoundedPoleForms k F D) :
    ∀ (i : ℕ) (X : HDiv k F), ∀ ω ∈ BoundedPoleForms k F (((q ^ i : ℕ) : ℤ) • X), (⇑C)^[i] ω ∈ BoundedPoleForms k F X
  | 0, X, ω, hω => by simpa using hω
  | i + 1, X, ω, hω => by
    rw [Function.iterate_succ_apply]
    refine cartier_iterate_divisor_bound C hH i X _ (hH _ ω ?_)
    rwa [← mul_smul, ← Nat.cast_mul, ← pow_succ']

private lemma formIn_mul {k F : Type u} [Field k] [Field F] [Algebra k F] (b : F) (B E : HDiv k F)
    (hB : IsDivOf k F b B) (ω : KaehlerDifferential k F) (hω : FormIn E ω) :
    FormIn (E - B) (b • ω) := by
  intro V t ht
  obtain ⟨h, rfl, hv⟩ := hω V t ht
  refine ⟨b * h, by rw [mul_smul], ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  calc V.1.valuation (b * h) = V.1.valuation t ^ (B V) * V.1.valuation h := by
        rw [map_mul, hB V t ht]
    _ ≤ V.1.valuation t ^ (B V) * V.1.valuation t ^ (-(E V)) := by gcongr
    _ = V.1.valuation t ^ (-((E - B) V)) := by
        rw [← zpow_add₀ h0]; congr 1; simp only [Finsupp.sub_apply]; ring

private lemma formIn_push {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P) (E : HDiv k F)
    (ω : KaehlerDifferential k F) (hω : FormIn E ω) : FormIn (HDiv.push σ E) (P ω) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push σ V = W := ⟨_, HPlace.push_inv σ W⟩
  have ht' := IsUnif.of_push σ V ht
  obtain ⟨h, rfl, hv⟩ := hω V _ ht'
  refine ⟨σ.σ h, ?_, ?_⟩
  · rw [hP.smul, hP.d, RingEquiv.apply_symm_apply]
  · rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff]
    simpa only [RingEquiv.symm_apply_apply, map_zpow₀] using hv

private lemma pi_inv_id {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P P' : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P)
    (hP' : IsAutActionOnForms σ.inv P') (ω : KaehlerDifferential k F) : P (P' ω) = ω := by
  have hmem : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    show P (P' (dd (k := k) g)) = dd (k := k) g
    rw [hP'.d, hP.d]
    simp [ConstantPreservingAut₃.inv]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul f x _ hx =>
    rw [hP'.smul, hP.smul, hx]
    simp [ConstantPreservingAut₃.inv]

private lemma divOf_inv {k F : Type u} [Field k] [Field F] [Algebra k F] (a : F) (X : HDiv k F)
    (h : IsDivOf k F a X) : IsDivOf k F a⁻¹ (-X) := by
  intro V t ht
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

private lemma formIn_mulL {k F : Type u} [Field k] [Field F] [Algebra k F] (b : F) (B E : HDiv k F)
    (hB : InL B b) (ω : KaehlerDifferential k F) (hω : FormIn E ω) :
    FormIn (E + B) (b • ω) := by
  intro V t ht
  obtain ⟨h, rfl, hv⟩ := hω V t ht
  refine ⟨b * h, by rw [mul_smul], ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  calc V.1.valuation (b * h) = V.1.valuation b * V.1.valuation h := map_mul _ _ _
    _ ≤ V.1.valuation t ^ (-(B V)) * V.1.valuation t ^ (-(E V)) := mul_le_mul' (hB V t ht) hv
    _ = V.1.valuation t ^ (-((E + B) V)) := by
        rw [← zpow_add₀ h0]; congr 1; simp only [Finsupp.add_apply]; ring

private lemma formIn_mono {k F : Type u} [Field k] [Field F] [Algebra k F] (E E' : HDiv k F)
    (hE : E ≤ E') (ω : KaehlerDifferential k F) (hω : FormIn E ω) : FormIn E' ω := by
  intro V t ht
  obtain ⟨h, rfl, hv⟩ := hω V t ht
  refine ⟨h, rfl, hv.trans ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  have hle : E V ≤ E' V := hE V
  obtain ⟨d, hd⟩ : ∃ d : ℕ, -(E V) = -(E' V) + (d : ℤ) := ⟨(E' V - E V).toNat, by omega⟩
  rw [hd, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' ht.1.le d)

private def LocIn {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F) (e : ℤ)
    (η : KaehlerDifferential k F) : Prop :=
  ∀ t : F, IsUnif V t → ∃ h : F, η = h • dd (k := k) t ∧ V.1.valuation h ≤ V.1.valuation t ^ (-e)

private lemma loc_add {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F)
    (η₁ η₂ : KaehlerDifferential k F) (h₁ : LocIn V 0 η₁) (h₂ : LocIn V 0 η₂) :
    LocIn V 0 (η₁ + η₂) := by
  intro t ht
  obtain ⟨a, rfl, ha⟩ := h₁ t ht
  obtain ⟨b, rfl, hb⟩ := h₂ t ht
  exact ⟨a + b, (add_smul _ _ _).symm, (Valuation.map_add _ _ _).trans (max_le ha hb)⟩

private lemma loc_sub {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F)
    (η₁ η₂ : KaehlerDifferential k F) (h₁ : LocIn V 0 η₁) (h₂ : LocIn V 0 η₂) :
    LocIn V 0 (η₁ - η₂) := by
  intro t ht
  obtain ⟨a, rfl, ha⟩ := h₁ t ht
  obtain ⟨b, rfl, hb⟩ := h₂ t ht
  exact ⟨a - b, (sub_smul _ _ _).symm, (Valuation.map_sub _ _ _).trans (max_le ha hb)⟩

private lemma loc_smul {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F)
    (b : F) (hb : V.1.valuation b ≤ 1) (η : KaehlerDifferential k F) (h : LocIn V 0 η) :
    LocIn V 0 (b • η) := by
  intro t ht
  obtain ⟨a, rfl, ha⟩ := h t ht
  refine ⟨b * a, by rw [mul_smul], ?_⟩
  rw [map_mul]
  calc V.1.valuation b * V.1.valuation a ≤ 1 * V.1.valuation t ^ (-(0 : ℤ)) := mul_le_mul' hb ha
    _ = _ := one_mul _

private lemma loc_of {k F : Type u} [Field k] [Field F] [Algebra k F] (hDI : PadicSections.Z.DerivIntegralOfIntegralOn k F)
    (V : HPlace k F) (s : F) (hs : V.1.valuation s ≤ 1) (g : F) (hg : V.1.valuation g ≤ 1) :
    LocIn V 0 (g • dd (k := k) s) := by
  intro t ht
  obtain ⟨h', hd, hv⟩ := hDI V t ht s hs
  refine ⟨g * h', by rw [hd, smul_smul], ?_⟩
  rw [neg_zero, zpow_zero, map_mul]
  exact mul_le_one' hg hv

private lemma loc_push {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P) (V : HPlace k F)
    (e : ℤ) (η : KaehlerDifferential k F) (hη : LocIn V e η) : LocIn (HPlace.push σ V) e (P η) := by
  intro t ht
  have ht' := IsUnif.of_push σ V ht
  obtain ⟨h, rfl, hv⟩ := hη _ ht'
  refine ⟨σ.σ h, ?_, ?_⟩
  · rw [hP.smul, hP.d, RingEquiv.apply_symm_apply]
  · rw [← map_zpow₀, HPlace.push_le_iff]
    simpa only [RingEquiv.symm_apply_apply, map_zpow₀] using hv

private lemma cartier_iterate_local {k F : Type u} [Field k] [Field F] [Algebra k F] {q : ℕ}
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier q C)
    (hCO : PadicSections.Z.CartierDividesOrderOn q k F) (V : HPlace k F) :
    ∀ (i : ℕ) (η : KaehlerDifferential k F), LocIn V 0 η → LocIn V 0 ((⇑C)^[i] η)
  | 0, η, h => h
  | i + 1, η, h => by
    rw [Function.iterate_succ_apply]
    refine cartier_iterate_local C hC hCO V i _ ?_
    intro t ht
    obtain ⟨a, rfl, ha⟩ := h t ht
    obtain ⟨a', e, hv'⟩ := hCO C hC V t ht a 0 0 (by simp) (by simpa using ha)
    exact ⟨a', e, by simpa using hv'⟩

theorem twistedCartierResidue_holds (q : ℕ) : TwistedCartierResidue.{u} q := by
  intro k F _ _ _ _ _ hq _ hFF g _ _ _ m hCart C P hC hP S hS D a ha hdiv hDS x hxS ω hω
  obtain ⟨hCH, hSp, hCO, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCDl, -, hDIn, -⟩ := hCart
  classical
  have hSpan := hSp k F hq hFF
  have hH := hCH k F hq hFF C hC
  have hCO' := hCO k F hq hFF
  have hDI := hDIn k F hq hFF
  have hCD := hCDl k F hq hFF C hC
  have hx : HPlace.push m.pi x = x := (hS x).1 hxS
  have hx' : HPlace.push m.pi.inv x = x := by
    conv_lhs => rw [← hx]
    exact HPlace.inv_push _ _
  have hDx : D x = 0 := hDS x hxS
  have hG : TwistedCartierOperator C P m.s a ω - PlaceValue₂ x a • ω ∈ BoundedPoleForms k F (D + Finsupp.single x 1) := by
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hω)
    have f2 := formIn_mul a _ _ hdiv _ ((hSpan _ _).1 hω)
    have f3 := formIn_push m.pi P hP _ _ f2
    have hE : D + Finsupp.single x 1 - (D - m.Q • HDiv.push m.pi.inv D) =
        Finsupp.single x 1 + m.Q • HDiv.push m.pi.inv D := by abel
    rw [hE, map_add, map_nsmul, push_push_inv] at f3
    have hs1 : HDiv.push m.pi (Finsupp.single x (1 : ℤ)) = Finsupp.single x 1 := by
      simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hx]
    rw [hs1] at f3
    have hle : Finsupp.single x (1 : ℤ) + m.Q • D ≤
        (((q ^ m.s : ℕ) : ℤ)) • (D + Finsupp.single x 1) := by
      intro V
      have h1 : 0 ≤ (Finsupp.single x (1:ℤ)) V := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      have h2 : (1 : ℤ) ≤ ((q ^ m.s : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ hq.pos
      have h3 : ((q ^ m.s : ℕ) : ℤ) = (m.Q : ℤ) := rfl
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
      rw [h3] at h2 ⊢
      nlinarith [mul_le_mul_of_nonneg_right h2 h1]
    exact cartier_iterate_divisor_bound C hH m.s _ _ ((hSpan _ _).2 (formIn_mono _ _ hle _ f3))
  have hav : ∀ t : F, IsUnif x t → x.1.valuation a = 1 := by
    intro t ht
    rw [hdiv x t ht]
    have h0 : (D - m.Q • HDiv.push m.pi.inv D) x = 0 := by
      have h1 := HDiv.push_apply m.pi.inv D x
      rw [hx'] at h1
      simp [h1, hDx]
    rw [h0, zpow_zero]
  have hLoc : ∀ t : F, IsUnif x t → ∃ h : F,
      TwistedCartierOperator C P m.s a ω - PlaceValue₂ x a • ω = h • dd (k := k) t ∧ x.1.valuation h ≤ 1 := by
    intro t ht
    have hv0 := Voc_unif_ne_zero x ht
    have ht0 : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    have hav1 := hav t ht
    obtain ⟨α0, hα0⟩ := PadicSections.V.CPDeg1_value hFF x ((x.1.valuation_le_one_iff _).1 hav1.le)
    have hα : x.1.valuation (a - algebraMap k F (PlaceValue₂ x a)) < 1 :=
      Classical.epsilon_spec (p := fun c : k => x.1.valuation (a - algebraMap k F c) < 1) ⟨α0, hα0⟩
    obtain ⟨h, hωh, hv⟩ := (hSpan _ _).1 hω x t ht
    have hv1 : x.1.valuation (h * t) ≤ 1 := by
      have : (D + Finsupp.single x 1 : HDiv k F) x = 1 := by simp [hDx]
      rw [this] at hv
      rw [map_mul]
      calc x.1.valuation h * x.1.valuation t ≤ x.1.valuation t ^ (-1:ℤ) * x.1.valuation t := by
            gcongr
        _ = 1 := by rw [zpow_neg_one, inv_mul_cancel₀ hv0]
    obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hFF x ((x.1.valuation_le_one_iff _).1 hv1)
    have hT : IsUnif x (m.pi.σ t) := by
      have h1 : IsUnif (HPlace.push m.pi.inv x) t := by rw [hx']; exact ht
      have h2 := IsUnif.of_push m.pi.inv x h1
      simpa [ConstantPreservingAut₃.inv] using h2
    have hTv0 := Voc_unif_ne_zero x hT
    have hT0 : m.pi.σ t ≠ 0 := fun h => hTv0 (by rw [h, map_zero])
    set α := PlaceValue₂ x a with hαdef
    set r := (h * t - algebraMap k F c) * t⁻¹ with hr
    have hrv : x.1.valuation r ≤ 1 := by
      rw [hr, map_mul, map_inv₀]
      have := ht.2 _ hc
      calc _ ≤ x.1.valuation t * (x.1.valuation t)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hv0
    have hωd : ω = (algebraMap k F c * t⁻¹) • dd (k := k) t + r • dd (k := k) t := by
      rw [hωh, ← add_smul]; congr 1; rw [hr]; field_simp; ring
    set μ := m.pi.σ a - algebraMap k F (α ^ (q ^ m.s)) with hμ
    have hμv : x.1.valuation μ < 1 := by
      have h1 := (HPlace.push_lt_iff m.pi x (m.pi.σ (a - algebraMap k F α)) 1).2 (by simpa using hα)
      rw [hx] at h1
      simpa [hμ, map_sub, m.const] using h1
    have hσa : m.pi.σ a = algebraMap k F (α ^ (q ^ m.s)) + μ := by rw [hμ]; ring
    have hcv : ∀ e : k, x.1.valuation (algebraMap k F e) ≤ 1 := fun e =>
      (x.1.valuation_le_one_iff _).2 (x.2.1 e)
    have P1 : LocIn x 0 ((⇑C)^[m.s] ((μ * algebraMap k F (c ^ (q ^ m.s)) * (m.pi.σ t)⁻¹) •
        dd (k := k) (m.pi.σ t))) := by
      refine cartier_iterate_local C hC hCO' x _ _ (loc_of hDI x _ hT.1.le _ ?_)
      rw [map_mul, map_mul, map_inv₀]
      have := hT.2 _ hμv
      calc _ ≤ x.1.valuation (m.pi.σ t) * 1 * (x.1.valuation (m.pi.σ t))⁻¹ := by
            gcongr; exact hcv _
        _ = 1 := by rw [mul_one, mul_inv_cancel₀ hTv0]
    have P2 : LocIn x 0 ((⇑C)^[m.s] (P (a • (r • dd (k := k) t)))) := by
      refine cartier_iterate_local C hC hCO' x _ _ ?_
      have := loc_push m.pi P hP x 0 _ (loc_smul x a hav1.le _ (loc_of hDI x t ht.1.le r hrv))
      rwa [hx] at this
    have P3 : LocIn x 0 ((algebraMap k F α * r) • dd (k := k) t) := by
      refine loc_of hDI x t ht.1.le _ ?_
      rw [map_mul]; exact mul_le_one' (hcv α) hrv
    have P4 : LocIn x 0 (algebraMap k F (α * c) • ((m.pi.σ t)⁻¹ • dd (k := k) (m.pi.σ t) -
        t⁻¹ • dd (k := k) t)) := by
      refine loc_smul x _ (hcv _) _ ?_
      set uu := m.pi.σ t * t⁻¹ with huu
      have hTt : x.1.valuation (m.pi.σ t) = x.1.valuation t :=
        le_antisymm (ht.2 _ hT.1) (hT.2 _ ht.1)
      have huv : x.1.valuation uu = 1 := by
        rw [huu, map_mul, map_inv₀, hTt, mul_inv_cancel₀ hv0]
      have hu0 : uu ≠ 0 := fun h => by rw [h, map_zero] at huv; exact zero_ne_one huv
      obtain ⟨h'', hd, hv''⟩ := hDI x t ht uu huv.le
      have hTe : m.pi.σ t = uu * t := by rw [huu, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
      have hEq : (m.pi.σ t)⁻¹ • dd (k := k) (m.pi.σ t) - t⁻¹ • dd (k := k) t =
          (uu⁻¹ * h'') • dd (k := k) t := by
        rw [hTe, dd, Derivation.leibniz, ← dd, ← dd, hd, smul_smul, ← add_smul, smul_smul,
          ← sub_smul]
        congr 1
        field_simp
        ring
      rw [hEq]
      refine loc_of hDI x t ht.1.le _ ?_
      rw [map_mul, map_inv₀, huv, inv_one, one_mul]; exact hv''
    have hdl : C ((m.pi.σ t)⁻¹ • dd (k := k) (m.pi.σ t)) = (m.pi.σ t)⁻¹ • dd (k := k) (m.pi.σ t) := by
      have := hCD (m.pi.σ t) hT0
      simpa only [dlog] using this
    have hPX1 : P (a • ((algebraMap k F c * t⁻¹) • dd (k := k) t)) =
        (algebraMap k F (α * c)) ^ (q ^ m.s) • ((m.pi.σ t)⁻¹ • dd (k := k) (m.pi.σ t)) +
        (μ * algebraMap k F (c ^ (q ^ m.s)) * (m.pi.σ t)⁻¹) • dd (k := k) (m.pi.σ t) := by
      rw [smul_smul, hP.smul, hP.d, map_mul, map_mul, map_inv₀, m.const, hσa, ← mul_smul,
        ← add_smul]
      congr 1
      simp only [map_mul, map_pow]
      ring
    have eqPs : TwistedCartierOperator C P m.s a ω = algebraMap k F (α * c) • ((m.pi.σ t)⁻¹ • dd (k := k) (m.pi.σ t))
        + (⇑C)^[m.s] ((μ * algebraMap k F (c ^ (q ^ m.s)) * (m.pi.σ t)⁻¹) • dd (k := k) (m.pi.σ t))
        + (⇑C)^[m.s] (P (a • (r • dd (k := k) t))) := by
      unfold TwistedCartierOperator
      rw [hωd, smul_add, map_add, iter_add, hPX1, iter_add, iter_semi C hC,
        Function.iterate_fixed hdl]
    have eqAl : α • ω = algebraMap k F (α * c) • (t⁻¹ • dd (k := k) t) +
        (algebraMap k F α * r) • dd (k := k) t := by
      rw [← algebraMap_smul F α ω, hωd]
      simp only [smul_add, smul_smul, map_mul, mul_assoc]
    have hsum := loc_sub x _ _ (loc_add x _ _ (loc_add x _ _ P4 P1) P2) P3
    obtain ⟨h5, e5, hv5⟩ := hsum t ht
    refine ⟨h5, ?_, by simpa using hv5⟩
    rw [eqPs, eqAl, ← e5, smul_sub]
    abel
  rw [hSpan]
  intro V t ht
  by_cases hV : V = x
  · subst hV
    obtain ⟨h, e, hv⟩ := hLoc t ht
    exact ⟨h, e, by rw [hDx, neg_zero, zpow_zero]; exact hv⟩
  · obtain ⟨h, e, hv⟩ := (hSpan _ _).1 hG V t ht
    refine ⟨h, e, ?_⟩
    have : (D + Finsupp.single x 1 : HDiv k F) V = D V := by
      have hxV : x ≠ V := fun h => hV h.symm
      simp [Finsupp.single_apply, hxV]
    rwa [this] at hv

end O
end PadicSections
