import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaIntegration
import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.AdmissibleUnitary
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.IwasawaDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaExponents
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
section sp
variable (lam : Fin n → ℤ)
def P1 (a b : Fin n ⊕ Fin n) : Prop := wtL lam b ≤ wtL lam a
def P2 : Sym2 (Fin n ⊕ Fin n) → Prop := Sym2.lift ⟨fun a c => P1 lam a c.swap, fun a c => by
    simp only [P1, doubledWeight_swap, eq_iff_iff]; omega⟩
theorem p2 (a b) : P2 lam s(a, b.swap) ↔ P1 lam a b := by simp [P2]
open Classical in
instance : Fintype {e // P2 lam e} := inferInstance
variable {lam}
open Classical in
def PS (X : {e // P2 lam e} → Fv F v) (e : Sym2 (Fin n ⊕ Fin n)) : Fv F v :=
  if h : P2 lam e then X ⟨e, h⟩ else 0
theorem extendByZero_of_pos (X : {e // P2 lam e} → Fv F v) {e} (h : P2 lam e) : PS X e = X ⟨e, h⟩ := dif_pos h
theorem extendByZero_of_neg (X : {e // P2 lam e} → Fv F v) {e} (h : ¬ P2 lam e) : PS X e = 0 := dif_neg h
def pj : ({e // P2 lam e} → Fv F v) →+ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv F v) where
  toFun X := of fun a b => sg _ b * PS X s(a, b.swap)
  map_zero' := Matrix.ext fun a b => by simp [PS]
  map_add' X Y := Matrix.ext fun a b => by
    by_cases h : P2 lam s(a, b.swap) <;> simp [PS, h, mul_add]
theorem pv (X : {e // P2 lam e} → Fv F v) (a b) : pj X a b = sg _ b * PS X s(a, b.swap) := rfl
theorem pp (X : {e // P2 lam e} → Fv F v) : pj X ∈ Pat _ (P1 lam) := fun a b h => by
  rw [pv, extendByZero_of_neg _ (mt (p2 _ a b).1 h), mul_zero]
theorem pn (X : {e // P2 lam e} → Fv F v) (a b) : ‖pj X a b‖ = ‖PS X s(a, b.swap)‖ := by
  rw [pv]; cases b <;> simp [sg]
theorem pnb (r : ℝ) (X : {e // P2 lam e} → Fv F v) (hr : 0 ≤ r) : nb r (pj X) ↔ ∀ i, ‖X i‖ ≤ r := by
  refine ⟨fun h ⟨e, he⟩ => ?_, fun h a b => ?_⟩
  · induction e using Sym2.ind with
    | h a c => have := h a c.swap; rwa [pn, Sum.swap_swap, extendByZero_of_pos _ he] at this
  · rw [pn]
    by_cases e : P2 lam s(a, b.swap)
    · rw [extendByZero_of_pos _ e]; exact h _
    · rw [extendByZero_of_neg _ e]; simpa using hr
theorem mem_parabolicSp_iff (g : Sp n (Fv F v)) : g ∈ parabolicSp v lam ↔ g.val - 1 ∈ Pat _ (P1 lam) := by
  rw [mem_parabolicSp]
  show _ ↔ ∀ a b, ¬ P1 lam a b → g.val a b - (1 : Matrix _ _ (Fv F v)) a b = 0
  simp only [P1, not_le]
  refine forall₃_congr fun a b h => ?_
  rw [Matrix.one_apply_ne (fun e => by simp [e] at h), sub_zero]
theorem parabolicChart_mem_symplecticLie (X : {e // P2 lam e} → Fv F v) : pj X * J (Fin n) _ + J (Fin n) _ * (pj X)ᵀ = 0 :=
  lie_iff.2 fun a b => by
    simp only [pv, symplecticSign_swap, Sum.swap_swap, neg_mul, mul_neg, ← mul_assoc, symplecticSign_mul_self₃]
    rw [Sym2.eq_swap]
theorem exists_pattern_param_eq {Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv F v)} (hY : Y ∈ Pat _ (P1 lam))
    (h : Y * J (Fin n) _ + J (Fin n) _ * Yᵀ = 0) : ∃ X : {e // P2 lam e} → Fv F v, pj X = Y := by
  refine ⟨fun p => Sym2.lift ⟨fun a c => -(sg _ c * Y a c.swap), fun a c => by
      simp only [lie_iff.1 h a c]⟩ p.1, Matrix.ext fun a b => ?_⟩
  rw [pv]
  by_cases e : P2 lam s(a, b.swap)
  · rw [extendByZero_of_pos _ e]; simp [symplecticSign_swap, ← mul_assoc, symplecticSign_mul_self₃]
  · rw [extendByZero_of_neg _ e, mul_zero, hY a b (mt (p2 _ a b).2 e)]
theorem torus_conj_pattern_param (μ : Fin n → ℤ) (X : {e // P2 lam e} → Fv F v) : (mS (tμ n v μ)).val * pj X =
    pj (fun i : {e // P2 lam e} => (unif v ^ dd μ i.1).val * X i) * (mS (tμ n v μ)).val := by
  refine Matrix.ext fun a b => ?_
  rw [torusElement_val_eq_diagonal_unif_zpow, diagonal_mul, mul_diagonal, pv, pv]
  by_cases e : P2 lam s(a, b.swap)
  · have : (unif v ^ wtL μ a).val = (unif v ^ dd μ s(a, b.swap)).val * (unif v ^ wtL μ b).val := by
      rw [← Units.val_mul, ← _root_.zpow_add]; simp [dd, doubledWeight_swap]
    rw [extendByZero_of_pos _ e, extendByZero_of_pos _ e, this]; ring
  · rw [extendByZero_of_neg _ e, extendByZero_of_neg _ e]; simp
end sp
theorem exists_modulus_parabolicSp (lam μ : Fin n → ℤ) : ∃ c, IsMod (parabolicSp v lam) (mS (tμ n v μ)) c ∧
    IsMod (localUnipotentRadicalSp v lam) (mS (tμ n v μ)) c := by
  have cl := parabolicSp_closed (v := v) lam
  have := locallyCompactSpace_closed_subgroup cl
  obtain ⟨c, h1, h2⟩ := isMod_chart (parabolicSp v lam) spV Subtype.val_injective continuous_subtype_val
    (fun m hm => cl.isClosedEmbedding_subtypeVal.isCompact_preimage (Kvc_compact (v := v) m))
    (fun g h => (mem_integralSp_iff (g := g⁻¹)).1 ((Kv n v).inv_mem ((mem_integralSp_iff (g := g)).2 h.integralMatrix_of_congruent))) (R := P1 lam)
    (fun a b c h h' => le_trans h' h) mem_parabolicSp_iff
    pj pp pnb (fun X W h h' => ⟨⟨_, cayley_transform_mem_Sp (parabolicChart_mem_symplecticLie X) h h'⟩, rfl⟩)
    (fun g Y hY e => exists_pattern_param_eq hY (mul_J_add_J_mul_transpose_eq_zero_of_cayley g e))
    (mS (tμ n v μ)) (fun a => unif v ^ wtL μ a) (torusElement_val_eq_diagonal_unif_zpow μ) (fun p => dd μ p.1) (torus_conj_pattern_param μ)
  obtain ⟨c', h3, h4⟩ := exists_modulus_unipotent_inf_parabolic (v := v) lam 0 0 μ
  have e : localUnipotentRadicalSp v lam ⊓ parabolicSp v 0 ⊓ leviSp v 0 = localUnipotentRadicalSp v lam := by
    ext g; simp [mem_parabolicSp, mem_leviSp]
  rw [e] at h3
  refine ⟨c, h1, (show c' = c from ?_) ▸ h3⟩
  refine NNReal.coe_injective ((pow_left_inj₀ c'.coe_nonneg c.coe_nonneg two_ne_zero).1 ?_)
  rw [h4, h2, prod_ite_q fun a b => wtL lam b < wtL lam a ∧ wtL (0 : Fin n → ℤ) b ≤ wtL 0 a ∧
    wtL (0 : Fin n → ℤ) a = wtL 0 b, ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  classical
  have := sum_sym2 fun e => if P2 lam e then -dd μ e else 0
  rw [← Finset.sum_filter, Finset.sum_subtype (p := P2 lam) _ (by simp), Finset.sum_neg_distrib] at this
  rw [mul_comm, Nat.cast_ofNat, ← this]
  have z := G2.sym_zero (fun a b : Fin n ⊕ Fin n => if wtL lam a = wtL lam b then
    -(wtL μ a - wtL μ b) * (if b = a.swap then 2 else 1) else 0) fun a b => by
      have : (a = b.swap) ↔ (b = a.swap) := ⟨fun h => by simp [h], fun h => by simp [h]⟩
      by_cases h : wtL lam a = wtL lam b
      · simp only [h, if_true, this]; ring
      · simp [h, Ne.symm h]
  refine ((add_zero _).symm.trans (congrArg _ z.symm)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Equiv.sumComm (Fin n) (Fin n)).sum_comp (fun c => (if P2 lam s(a, c) then -dd μ s(a, c) else 0) *
    if c = a then 2 else 1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : b.swap = a ↔ b = a.swap := ⟨fun h => by simp [← h], fun h => by simp [h]⟩
  simp only [Equiv.sumComm_apply, p2, this, dd, Sym2.lift_mk, doubledWeight_swap, P1, G2.doubledWeight_zero, le_refl, and_true]
  rcases lt_trichotomy (wtL lam b) (wtL lam a) with h | h | h
  · simp [h, h.le, h.ne', sub_eq_add_neg]
  · simp [h, sub_eq_add_neg]
  · simp [h.not_gt, h.ne, h.not_ge]
theorem isMod_mul {V : Subgroup (Sp n (Fv F v))} (hV : IsClosed (V : Set (Sp n (Fv F v)))) {p p' c c'}
    (h : IsMod V p c) (h' : IsMod V p' c') : IsMod V (p * p') (c * c') := by
  have := locallyCompactSpace_closed_subgroup hV
  refine ⟨haar, inferInstance, fun s hs => ?_⟩
  have := isMod_any h haar (s := (fun y => p'⁻¹ * y * p') ⁻¹' s) 
    (((continuous_const.mul continuous_id).mul continuous_const).measurable hs)
  rw [ENNReal.coe_mul, mul_assoc, ← isMod_any h' haar hs]
  refine Eq.trans ?_ this
  congr 1; ext x; simp [mul_assoc]
theorem isMod_cpt {V : Subgroup (Sp n (Fv F v))} (hV : IsClosed (V : Set (Sp n (Fv F v)))) {p τ}
    (hn : ∀ x, x ∈ V ↔ p * x * p⁻¹ ∈ V) (h : τ * p * τ⁻¹ ∈ Kv n v) : IsMod V p 1 := by
  have := locallyCompactSpace_closed_subgroup hV
  obtain ⟨c, -, hc⟩ := G4.exists_mod hV hn
  have h1 : IsMod V 1 1 := ⟨haar, inferInstance, fun s _ => by simp⟩
  exact GenericIrreducibility.mod_eq hV isOpen_Kv isCompact_integralSp (τ := τ) (by simpa using h) hc h1 ▸ hc
theorem iwasawa_decomposition_parabolicSp (lam : Fin n → ℤ) (g : Sp n (Fv F v)) : ∃ u ∈ parabolicSp v lam, ∃ τ μ, ∃ k ∈ Kv n v,
    τ * u * τ⁻¹ ∈ Kv n v ∧ g = u * mS (tμ n v μ) * k := by
  let l : Fin n → ℤ := fun i => (2 * n + 1) * lam i + (i + 1)
  have key : ∀ a, ∃ r : ℤ, wtL l a = (2 * n + 1) * wtL lam a + r ∧ -(n : ℤ) ≤ r ∧ r ≤ n ∧
      r = Sum.elim (fun i : Fin n => (i + 1 : ℤ)) (fun i => -(i + 1)) a := by
    rintro (a | a) <;> have := a.2
    · exact ⟨_, rfl, by omega, by omega, rfl⟩
    · exact ⟨-(a + 1), by simp [wtL, l]; ring, by omega, by omega, rfl⟩
  have mono : ∀ a b, wtL lam a < wtL lam b → wtL l a < wtL l b := fun a b h => by
    obtain ⟨r, e, _, _, -⟩ := key a
    obtain ⟨r', e', _, _, -⟩ := key b
    rw [e, e']; nlinarith
  have inj : Function.Injective (wtL l) := fun a b h => by
    have : wtL lam a = wtL lam b := le_antisymm (not_lt.1 fun k => (mono _ _ k).ne' h) (not_lt.1 fun k => (mono _ _ k).ne h)
    obtain ⟨r, e, -, -, f⟩ := key a
    obtain ⟨r', e', -, -, f'⟩ := key b
    have : r = r' := by rw [e, e', this] at h; omega
    rw [f, f'] at this
    rcases a with a | a <;> rcases b with b | b
    · have : (a + 1 : ℤ) = b + 1 := this
      exact congrArg _ (Fin.ext (by omega))
    · have : (a + 1 : ℤ) = -(b + 1) := this
      omega
    · have : -(a + 1 : ℤ) = b + 1 := this
      omega
    · have : -(a + 1 : ℤ) = -(b + 1) := this
      exact congrArg _ (Fin.ext (by omega))
  obtain ⟨u, hu, μ, k, hk, e⟩ := G4.iwasawa_decomposition_of_injective_wtL inj g
  obtain ⟨j, hj⟩ := G4.cpt_conj (isCompact_singleton (x := u)) (by simpa using hu)
  refine ⟨u, mem_parabolicSp.2 fun a b h => ?_, _, μ, k, hk, hj u rfl, e⟩
  rw [mem_uSp.1 hu a b (mono a b h).le, Matrix.one_apply_ne (fun e => by simp [e] at h)]
theorem t_par (lam μ : Fin n → ℤ) : mS (tμ n v μ) ∈ parabolicSp v lam := mem_parabolicSp.2 fun a b h => by
  rw [torusElement_val_eq_diagonal_unif_zpow, diagonal_apply_ne _ (fun e => by simp [e] at h)]
theorem mod_par {lam : Fin n → ℤ} {p} (hp : p ∈ parabolicSp v lam) :
    ∃ c, IsMod (parabolicSp v lam) p c ∧ IsMod (localUnipotentRadicalSp v lam) p c := by
  obtain ⟨u, hu, τ, μ, k, hk, h, rfl⟩ := iwasawa_decomposition_parabolicSp lam p
  have kp : k ∈ parabolicSp v lam := ((parabolicSp v lam).mul_mem_cancel_left (mul_mem hu (t_par lam μ))).1 hp
  have nP : ∀ q ∈ parabolicSp v lam, ∀ x, x ∈ parabolicSp v lam ↔ q * x * q⁻¹ ∈ parabolicSp v lam := fun q hq x =>
    by rw [Subgroup.mul_mem_cancel_right _ (inv_mem hq), Subgroup.mul_mem_cancel_left _ hq]
  have nU : ∀ q ∈ parabolicSp v lam, ∀ x, x ∈ localUnipotentRadicalSp v lam ↔ q * x * q⁻¹ ∈ localUnipotentRadicalSp v lam := fun q hq x =>
    ⟨G4.u_conj hq, fun h => by simpa [mul_assoc] using G4.u_conj (inv_mem hq) h⟩
  obtain ⟨c, a, b⟩ := exists_modulus_parabolicSp (v := v) lam μ
  exact ⟨_, isMod_mul (parabolicSp_closed _) (isMod_mul (parabolicSp_closed _) (isMod_cpt (parabolicSp_closed _) (nP _ hu) h) a)
      (isMod_cpt (τ := 1) (parabolicSp_closed _) (nP _ kp) (by simpa using hk)),
    isMod_mul (uSp_closed _) (isMod_mul (uSp_closed _) (isMod_cpt (uSp_closed _) (nU _ hu) h) b)
      (isMod_cpt (τ := 1) (uSp_closed _) (nU _ kp) (by simpa using hk))⟩
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1
theorem integral_compact_mul_right_of_modulus {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P K : Subgroup H}
    (cl : IsClosed (P : Set H)) (Kc : IsCompact (K : Set H)) (Ko : IsOpen (K : Set H)) (μ : Measure H)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (h1K : μ K = 1)
    (u : {g | ∃ a ∈ P, ∃ b ∈ K, g = a * b} = univ) {φ : H → ℂ} (hφ : Continuous φ)
    (he1 : ∀ q ∈ P, q ∈ K → ∀ g, φ (q * g) = φ g)
    (he2 : ∀ p ∈ P, ∃ d, IsMod P p d ∧ ∀ g, φ (p * g) = ((d : ℝ) : ℂ) * φ g) (g : H) :
    ∫ k : K, φ (k.1 * g) ∂normalizedHaar K univ = ∫ k : K, φ k.1 ∂normalizedHaar K univ := by
  have := locallyCompactSpace_closed_subgroup cl
  have : CompactSpace K := isCompact_iff_compactSpace.1 Kc
  let α : Measure P := haar
  let κ := normalizedHaar K univ
  obtain ⟨c, c0, c1, hc⟩ := inProdHaar _ P K μ α κ cl Kc.isClosed (Kc.inter_left cl)
    (u ▸ isOpen_univ) inferInstance inferInstance inferInstance inferInstance
  let π : P × K → H := fun z => z.1.1 * (z.2.1)⁻¹
  have πc : Continuous π := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd).inv
  have em : μ = c • (α.prod κ).map π := Measure.ext fun s hs => by
    have := hc (s.indicator 1) (measurable_one.indicator hs)
    rw [u, setLIntegral_univ, lintegral_indicator_one hs] at this
    rw [this, Measure.smul_apply, map_apply πc.measurable hs, ← lintegral_indicator_one (πc.measurable hs),
      lintegral_prod _ (measurable_one.indicator (πc.measurable hs)).aemeasurable]
    rfl
  have key : ∀ g, ∫ k : K, φ (k.1 * g) ∂κ =
      c.toReal • ∫ k : K, α.real {p | p.1 ∈ K} • φ (k.1)⁻¹ ∂κ := fun g => by
    let S : Set (H) := (· * g⁻¹) ⁻¹' K
    have Sc : IsCompact S := (Homeomorph.mulRight g⁻¹).isClosedEmbedding.isCompact_preimage Kc
    have i1 : Integrable (S.indicator φ) μ :=
      (hφ.continuousOn.integrableOn_compact Sc).integrable_indicator Sc.measurableSet
    have e1 : ∫ k : K, φ (k.1 * g) ∂κ = ∫ y, S.indicator φ y ∂μ := by
      rw [← setIntegral_K μ Ko Kc h1K (fun y => φ (y * g)),
        ← integral_indicator Kc.measurableSet, ← integral_mul_right_eq_self (S.indicator φ) g]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases h : y ∈ (K : Set _)
      · exact (indicator_of_mem h _).trans (indicator_of_mem (show y * g ∈ S by simpa [S] using h) φ).symm
      · exact (indicator_of_notMem h _).trans (indicator_of_notMem (show y * g ∉ S by simpa [S] using h) φ).symm
    rw [em, integrable_smul_measure c0 c1] at i1
    rw [e1, em, integral_smul_measure, integral_map πc.measurable.aemeasurable i1.1,
      integral_prod_symm (fun z => S.indicator φ (π z)) (i1.comp_measurable πc.measurable)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    obtain ⟨p0, h0, k0, h1, e⟩ : (k.1)⁻¹ * g⁻¹ ∈ {g | ∃ a ∈ P, ∃ b ∈ K, g = a * b} := u ▸ mem_univ _
    obtain ⟨d, d1, d2⟩ := he2 _ h0
    have mT : ∀ p : P, π (p, k) ∈ S ↔ p.1 * p0 ∈ K := fun p => by
      change p.1 * (k.1)⁻¹ * g⁻¹ ∈ K ↔ _
      rw [mul_assoc, e, ← mul_assoc, K.mul_mem_cancel_right h1]
    have ms : MeasurableSet {p : P | p.1 * p0 ∈ K} :=
      (Ko.preimage (f := fun p : P => p.1 * p0)
        (continuous_subtype_val.mul continuous_const)).measurableSet
    have e2 : ∀ p : P, S.indicator φ (π (p, k)) =
        {p : P | p.1 * p0 ∈ K}.indicator (fun _ => φ (p0⁻¹ * (k.1)⁻¹)) p := fun p => by
      by_cases h : p.1 * p0 ∈ K
      · rw [indicator_of_mem ((mT p).2 h), indicator_of_mem (s := {p : P | p.1 * p0 ∈ K}) h]
        have := he1 _ (mul_mem p.2 h0) h (p0⁻¹ * (k.1)⁻¹)
        simpa [π, mul_assoc] using this
      · rw [indicator_of_notMem (mt (mT p).1 h), indicator_of_notMem (s := {p : P | p.1 * p0 ∈ K}) h]
    have e3 : α {p : P | p.1 * p0 ∈ K} = d * α {p | p.1 ∈ K} := by
      exact (measure_preimage_mul α (⟨p0, h0⟩ : P)⁻¹ {p : P | p.1 * p0 ∈ K}).symm.trans
        (isMod_any d1 α Ko.measurableSet)
    have e4 := d2 (p0⁻¹ * (k.1)⁻¹)
    simp only [e2]
    rw [mul_inv_cancel_left] at e4
    rw [integral_indicator ms, setIntegral_const, e4, Measure.real, Measure.real, e3, ENNReal.toReal_mul,
      Complex.real_smul, Complex.real_smul]
    simp; ring
  simpa using (key g).trans (key 1).symm
theorem invariantIntegralParabolic_holds {F : Type} [Field F] [NumberField F] (v : Pl F) (n : ℕ) : InvariantIntegralParabolic v n := by
  intro lam φ hφ he g
  refine integral_compact_mul_right_of_modulus (P := parabolicSp v lam) (parabolicSp_closed lam) isCompact_integralSp isOpen_Kv (normalizedHaar _ (Kv n v)) haarSymplectic_maximalCompact_eq_one
    (eq_univ_of_forall fun g => ?_) hφ.continuous (fun q hq h g => ?_) (fun p hp => ?_) g
  · obtain ⟨u, a, _, μ, k, b, _, e⟩ := iwasawa_decomposition_parabolicSp lam g
    exact ⟨_, mul_mem a (t_par lam μ), k, b, e⟩
  · simpa using he _ hq 1 (isMod_cpt (τ := 1) (uSp_closed _) (fun x => ⟨G4.u_conj hq, fun h => by
      simpa [mul_assoc] using G4.u_conj (inv_mem hq) h⟩) (by simpa using h)) g
  · obtain ⟨d, d1, d2⟩ := mod_par hp
    exact ⟨d, d1, he _ hp d d2⟩
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1
section gl
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem k_inv {k : Matrix ι ι (Fv F v)} (h : IsIntegralMatrix₃ v k) (h' : ‖k.det‖ = 1) : IsIntegralMatrix₃ v k⁻¹ ∧ k * k⁻¹ = 1 := by
  have d : k.det ≠ 0 := fun e => by simp [e] at h'
  refine ⟨fun i j => ?_, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 d)⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv, h', inv_one, one_mul]
  exact h.adjugate i j
theorem u_inv {w : ι → ℤ} {u : Matrix ι ι (Fv F v)} (h : Rad w u) : Rad w u⁻¹ ∧ u⁻¹ * u = 1 :=
  have e := nonsing_inv_mul u (by rw [h.det]; exact isUnit_one)
  ⟨h.inv e, e⟩
theorem hasIwasawaExponent_le {w : ι → ℤ} {g : Matrix ι ι (Fv F v)} {μ ν} (h : HasIwasawaExponent w g μ) (h' : HasIwasawaExponent w g ν) (a) : μ a ≤ ν a := by
  obtain ⟨u, k, a1, a2, a3, rfl⟩ := h
  obtain ⟨u', k', b1, b2, b3, e⟩ := h'
  have e2 : UniformizerDiagonal v μ * (k * k'⁻¹) = u⁻¹ * u' * UniformizerDiagonal v ν := by
    calc _ = u⁻¹ * (u * UniformizerDiagonal v μ * k) * k'⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (u_inv a1).2, Matrix.one_mul]
      _ = _ := by rw [e]; simp only [Matrix.mul_assoc, (k_inv b2 b3).2, Matrix.mul_one]
  have := congrArg norm (congrFun (congrFun e2 a) a)
  rw [UniformizerDiagonal, UniformizerDiagonal, diagonal_mul, mul_diagonal, ((u_inv a1).1.mul b1) a a le_rfl, one_apply_eq, one_mul, norm_mul,
    norm_unif_zpow, norm_unif_zpow] at this
  have h3 : qv v ^ (-ν a) ≤ qv v ^ (-μ a) := by
    rw [← this]; exact mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le (a2.mul (k_inv b2 b3).1 a a)
  have := (zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 h3
  omega
theorem det_le {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ (Fv F v)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A.det‖ ≤ B ^ Fintype.card κ := by
  rw [det_apply]
  refine norm_sum_le_of_le_local _ _ (pow_nonneg hB _) fun σ _ => ?_
  have : ‖∏ i, A (σ i) i‖ ≤ B ^ Fintype.card κ := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _).trans (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using this
theorem norm_inv_entry_le_of_iwasawaExponent {w : ι → ℤ} (hw : Function.Injective w) {g n : Matrix ι ι (Fv F v)} (hg : Rad (-w) g)
    (hn : g * n = 1) {μ} {M : ℕ} (h : HasIwasawaExponent w g μ) (hM : ∀ a, |μ a| ≤ M) (i j) :
    ‖n i j‖ ≤ qv v ^ (M * Fintype.card ι) := by
  obtain ⟨u, k, a1, a2, -, e⟩ := h
  have rn : Rad (-w) n := hg.inv (mul_eq_one_comm.1 hn)
  have q1 := (one_lt_residueCard₇ v).le
  by_cases hij : w i < w j
  swap
  · rw [rn i j (by simp only [Pi.neg_apply]; omega)]
    exact (IsIntegralMatrix₃.one i j).trans (one_le_pow₀ q1)
  set A := UniformizerDiagonal v μ * k with hA
  have eA : A = u⁻¹ * g := by rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (u_inv a1).2, Matrix.one_mul]
  have bA : ∀ a b, ‖A a b‖ ≤ qv v ^ M := fun a b => by
    rw [hA, UniformizerDiagonal, diagonal_mul, norm_mul, norm_unif_zpow, ← zpow_natCast]
    exact (mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ v) _).le (a2 a b)).trans
      (zpow_le_zpow_right₀ q1 (by have := abs_le.1 (hM a); omega))
  let S := {a // w a < w j}
  let A' : Matrix S S (Fv F v) := A.submatrix Subtype.val Subtype.val
  have sub : ∀ (f : ι → Fv F v), (∀ c, ¬ w c < w j → f c = 0) → ∑ c, f c = ∑ c : S, f c.1 := fun f hf => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun a => w a < w j) (by simp), Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => by by_cases h : w c < w j <;> simp [h, hf]
  have d1 : A'.det = 1 := by
    have : A' = u⁻¹.submatrix Subtype.val Subtype.val * g.submatrix Subtype.val Subtype.val := by
      ext a b
      rw [mul_apply, show A' a b = A a.1 b.1 from rfl, eA, mul_apply, sub _ fun c hc => by
        have := a.2
        rw [(u_inv a1).1 a.1 c (by omega), one_apply_ne (fun e : a.1 = c => hc (e ▸ a.2)), zero_mul]]
      rfl
    rw [this, det_mul, Rad.det (wt := fun a : S => w a.1) fun a b h => by
      rw [submatrix_apply, (u_inv a1).1 _ _ h]; exact if_congr Subtype.ext_iff.symm rfl rfl,
      Rad.det (wt := fun a : S => -w a.1) fun a b h => by
      rw [submatrix_apply, hg _ _ h]; exact if_congr Subtype.ext_iff.symm rfl rfl, one_mul]
  have d2 : A' *ᵥ (fun c : S => n c.1 j) = fun a : S => -A a.1 j := by
    funext a
    have h0 : (A * n) a.1 j = 0 := by
      rw [eA, Matrix.mul_assoc, hn, Matrix.mul_one, (u_inv a1).1 _ _ a.2.le,
        one_apply_ne (fun e => by have := a.2; rw [e] at this; omega)]
    rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), rn j j le_rfl, one_apply_eq, mul_one,
      ← Finset.filter_ne', Finset.sum_filter, sub _ fun c hc => by
        by_cases e : c = j
        · simp [e]
        · rw [rn c j (by simp only [Pi.neg_apply]; omega), one_apply_ne e]; simp] at h0
    rw [eq_neg_iff_add_eq_zero, add_comm, ← h0]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by
      rw [if_pos (fun e => by have := c.2; rw [e] at this; omega)]; rfl
  have d3 : n i j = (A'.updateCol ⟨i, hij⟩ fun a : S => -A a.1 j).det := by
    rw [← cramer_apply, ← d2, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, d1]; simp
  rw [d3, pow_mul]
  refine (det_le (pow_nonneg (residueCard_pos₃ v).le M) fun a b => ?_).trans
    (pow_le_pow_right₀ (one_le_pow₀ q1) (Fintype.card_subtype_le _))
  rw [updateCol_apply]
  split_ifs
  · simpa using bA _ _
  · exact bA _ _
end gl
variable {F : Type} [Field F] [NumberField F]
theorem gindikinKarpelevichConvergence_holds (v : Pl F) (n : ℕ) : GindikinKarpelevichConvergence v n := by
  intro l₁ l₂ h1 h2
  let V : Subgroup (Sp n (Fv F v)) := localUnipotentRadicalSp v l₂ ⊓ localUnipotentRadicalSp v (-l₁)
  have cl : IsClosed (V : Set (Sp n (Fv F v))) := (uSp_closed _).inter (uSp_closed _)
  have := locallyCompactSpace_closed_subgroup cl
  have nV : ∀ μ, ∀ x ∈ V, G4.tt v μ * x * (G4.tt v μ)⁻¹ ∈ V := fun μ x hx =>
    ⟨G4.u_conj (t_par _ _) hx.1, G4.u_conj (t_par _ _) hx.2⟩
  obtain ⟨c, -, hc⟩ := G4.exists_mod cl (t := G4.tt v (-l₂)) fun x => ⟨nV _ x, fun h => by
    simpa [G4.tt_neg, mul_assoc] using nV l₂ _ h⟩
  have pw : ∀ j : ℕ, IsMod V (G4.tt v (-((j : ℤ) • l₂))) (c ^ j) := fun j => by
    induction j with
    | zero => exact ⟨haar, inferInstance, fun s _ => by simp [G4.tt]⟩
    | succ j ih =>
      rw [pow_succ, show -(((j + 1 : ℕ) : ℤ) • l₂) = -((j : ℤ) • l₂) + -l₂ by push_cast; module, G4.tt_add]
      exact isMod_mul cl ih hc
  let N := Fintype.card (Fin n ⊕ Fin n)
  let R : ℝ := 2 * ((c : ℝ) ^ N + 1)
  have R1 : 1 ≤ R := by have : 0 ≤ (c : ℝ) ^ N := by positivity
                        simp only [R]; linarith
  have q1 := one_lt_residueCard₇ v
  have L0 : 0 ≤ Real.logb (qv v) R := Real.logb_nonneg q1 R1
  refine ⟨2 * Real.logb (qv v) R, fun y φ hy hφ ν hν => ?_⟩
  let A : ℕ → Set V := fun M => {x | (G4.tt v (-(((M * N : ℕ) : ℤ) • l₂)))⁻¹ * x.1 *
    G4.tt v (-(((M * N : ℕ) : ℤ) • l₂)) ∈ Kv n v}
  have Am : ∀ M, MeasurableSet (A M) := fun M => (isOpen_Kv.preimage
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)).measurableSet
  have key : ∀ x : V, ∃ M, x ∈ A M ∧ φ x.1 ≤ R⁻¹ ^ M := fun x => by
    obtain ⟨μ, M, a1, a2, a3⟩ := exists_iwasawaExponent_gallery_bound h2 (mem_uSp.1 x.2.1) _ (wtL l₁) h1 rfl
    obtain ⟨u, hu, μ0, k, hk, e⟩ := G4.iwasawa_decomposition_of_injective_wtL h1 x.1
    have b1 : HasIwasawaExponent (wtL l₁) x.1.val (wtL μ0) := ⟨u.val, k.val, mem_uSp.1 hu, mem_integralSp_iff.1 hk,
      by rw [SymplecticGroup.det_eq_one k.2, norm_one], by
        rw [e, Submonoid.coe_mul, Submonoid.coe_mul, torusElement_val_eq_diagonal_unif_zpow]; rfl⟩
    obtain rfl : μ = wtL μ0 := funext fun a => le_antisymm (hasIwasawaExponent_le a1 b1 a) (hasIwasawaExponent_le b1 a1 a)
    refine ⟨M, ?_, ?_⟩
    · have r : Rad (-wtL l₁) x.1.val := fun a b h => mem_uSp.1 x.2.2 a b (by simpa [G4.doubledWeight_neg] using h)
      have bd := norm_inv_entry_le_of_iwasawaExponent h1 r (n := (x.1⁻¹).val) (by rw [← Submonoid.coe_mul]; simp) a1 a2
      change _ ∈ Kv n v
      rw [← inv_mem_iff, G4.tt_neg, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
      refine mem_integralSp_iff.2 fun a b => ?_
      rw [G4.tt_conj, norm_mul, norm_unif_zpow, G4.doubledWeight_smul, G4.doubledWeight_smul]
      rcases le_or_gt (wtL l₂ a) (wtL l₂ b) with e | e
      · rw [mem_uSp.1 (inv_mem x.2.1) a b e]
        by_cases d : a = b
        · subst d; rw [one_apply_eq, norm_one]; simp
        · simp [one_apply_ne d]
      · refine (mul_le_mul_of_nonneg_left (bd a b) (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
        rw [← zpow_natCast, ← zpow_add₀ (residueCard_ne_zero₄ v)]
        refine zpow_le_one_of_nonpos₀ q1.le ?_
        have : (0 : ℤ) ≤ (M * N : ℕ) := Nat.cast_nonneg _
        simp only [N] at *
        nlinarith
    · have s := a3 (wtL y) _ (by linarith) hy
      rw [Fintype.sum_sum_type] at s
      simp only [wtL, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, neg_mul_neg] at s
      rw [e, hφ u hu μ0 k hk, ← Real.rpow_logb (residueCard_pos₃ v) q1.ne' (one_pos.trans_le R1), ← Real.rpow_neg (residueCard_pos₃ v).le,
        ← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ v).le]
      exact Real.rpow_le_rpow_of_exponent_le q1.le (by linarith)
  have mA : ∀ M, ν (A M) = (c ^ (M * N) : ℝ≥0) * ν {x | x.1 ∈ Kv n v} := fun M =>
    isMod_any (pw _) ν isOpen_Kv.measurableSet
  have f0 : ν {x | x.1 ∈ Kv n v} ≠ ⊤ := (cl.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp).measure_lt_top.ne
  have R0 : 0 ≤ R⁻¹ := by positivity
  calc _ ≤ ∫⁻ x, ∑' M, (A M).indicator (fun _ => ENNReal.ofReal (R⁻¹ ^ M)) x ∂ν := lintegral_mono fun x => by
        obtain ⟨M, a, b⟩ := key x
        refine le_trans ?_ (ENNReal.le_tsum M)
        rw [indicator_of_mem a]; exact ENNReal.ofReal_le_ofReal b
    _ = ∑' M, ENNReal.ofReal (R⁻¹ ^ M) * ν (A M) := by
        rw [lintegral_tsum fun M => (measurable_const.indicator (Am M)).aemeasurable]
        exact tsum_congr fun M => lintegral_indicator_const (Am M) _
    _ ≤ ∑' M : ℕ, 2⁻¹ ^ M * ν {x | x.1 ∈ Kv n v} := ENNReal.tsum_le_tsum fun M => by
        rw [mA, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (pow_nonneg R0 _), NNReal.coe_pow, mul_comm M, pow_mul,
          ← mul_pow, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' ?_ M
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ (one_pos.trans_le R1)]; simp only [R]; linarith
    _ < ⊤ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
        exact ENNReal.mul_lt_top (by simp) f0.lt_top
end WhittakerFunctionals
end
end
