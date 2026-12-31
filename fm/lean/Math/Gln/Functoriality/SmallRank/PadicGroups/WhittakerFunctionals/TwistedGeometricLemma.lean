import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.Main
import Mathlib.Topology.Algebra.Group.OpenMapping
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P V : Subgroup G} {E : Representation ℂ P Y}
  {ν : Measure G} {κ : G → ℂ}
structure Ch (V : Subgroup G) (κ : G → ℂ) : Prop where
  lc : IsLocallyConstant κ
  mul' : ∀ a ∈ V, ∀ b, κ (a * b) = κ a * κ b
  one : κ 1 = 1
theorem Ch.mul (h : Ch V κ) : ∀ a ∈ V, ∀ b ∈ V, κ (a * b) = κ a * κ b := fun a ha b _ => h.mul' a ha b
theorem exists_smoothCharacter_extension (κ0 : G → ℂ) (hm : ∀ a ∈ V, ∀ b ∈ V, κ0 (a * b) = κ0 a * κ0 b) (J : Subgroup G)
    (hJ : IsOpen (J : Set G)) (h1 : ∀ a ∈ V, a ∈ J → κ0 a = 1) : ∃ κ, Ch V κ ∧ ∀ a ∈ V, κ a = κ0 a := by
  classical
  let κ : G → ℂ := fun g => if h : ∃ a ∈ V, a⁻¹ * g ∈ J then κ0 h.choose else 0
  have k1 : ∀ a ∈ V, ∀ g, a⁻¹ * g ∈ J → κ g = κ0 a := fun a ha g hg => by
    have h : ∃ a ∈ V, a⁻¹ * g ∈ J := ⟨a, ha, hg⟩
    obtain ⟨hb, hb'⟩ := h.choose_spec
    have := h1 (a⁻¹ * h.choose) (V.mul_mem (V.inv_mem ha) hb) (by
      simpa [mul_assoc] using J.mul_mem hg (J.inv_mem hb'))
    simp only [κ, dif_pos h]
    rw [← mul_one (κ0 a), ← this, ← hm a ha _ (V.mul_mem (V.inv_mem ha) hb), mul_inv_cancel_left]
  have k0 : ∀ g, (¬ ∃ a ∈ V, a⁻¹ * g ∈ J) → κ g = 0 := fun g h => dif_neg h
  have k2 : ∀ a ∈ V, κ a = κ0 a := fun a ha => k1 a ha a (by simp)
  refine ⟨κ, ⟨FSmooth.isLocallyConstant (smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => funext fun g => ?_⟩),
    fun a ha g => ?_, (k2 1 V.one_mem).trans (h1 1 V.one_mem J.one_mem)⟩, k2⟩
  · by_cases h : ∃ a ∈ V, a⁻¹ * g ∈ J
    · obtain ⟨a, ha, h⟩ := h
      rw [k1 a ha g h]; exact k1 a ha _ (by rw [← mul_assoc]; exact J.mul_mem h hj)
    · rw [k0 g h]
      exact k0 _ fun ⟨a, ha, h'⟩ => h ⟨a, ha, by simpa [mul_assoc] using J.mul_mem h' (J.inv_mem hj)⟩
  · by_cases h : ∃ a ∈ V, a⁻¹ * g ∈ J
    · obtain ⟨b, hb, h⟩ := h
      rw [k1 b hb g h, k2 a ha, ← hm a ha b hb]
      exact k1 _ (V.mul_mem ha hb) _ (by simpa [mul_assoc] using h)
    · rw [k0 g h, mul_zero]
      exact k0 _ fun ⟨b, hb, h'⟩ => h ⟨a⁻¹ * b, V.mul_mem (V.inv_mem ha) hb, by simpa [mul_assoc] using h'⟩
theorem Ch.ne (h : Ch V κ) {a} (ha : a ∈ V) : κ a ≠ 0 := fun e => by
  have := h.mul a ha _ (V.inv_mem ha)
  rw [mul_inv_cancel, h.one, e] at this; simp at this
def TwistedCoinvariantsKernel (V : Subgroup G) (κ : G → ℂ) (E : Representation ℂ P Y) : Submodule ℂ (G → Y) :=
  Submodule.span ℂ {x | ∃ u ∈ V, ∃ h ∈ compactInductionSubmodule E univ, x = κ u • rt u h - h}
def TwistedAverage (ν : Measure G) (κ : G → ℂ) (J : Subgroup G) (ℓ : Y →ₗ[ℂ] ℂ) (f : G → Y) (g : G) : ℂ :=
  ∫ x in (J : Set G), κ x * ℓ (f (g * x)) ∂ν
theorem exists_finite_sum_twisted_average {F : G → Y} (hF : FSmooth F) (hκ : IsLocallyConstant κ) (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] (J : Subgroup G) (hJ : IsCompact (J : Set G)) :
    ∃ (s : Finset (ℂ × (G → Y))) (r : ℂ × (G → Y) → G) (c : ℂ × (G → Y) → ℂ),
      (∀ m ∈ s, r m ∈ J) ∧ ∑ m ∈ s, c m = (ν.real J : ℝ) ∧ ∀ (ℓ : Y →ₗ[ℂ] ℂ) g,
        TwistedAverage ν κ J ℓ F g = ℓ ((∑ m ∈ s, c m • κ (r m) • rt (r m) F) g) := by
  obtain ⟨s, r, c, h1, h2⟩ := quad _ (hκ.prodMk (isLocallyConstant_rt_of_fSmooth hF)) ν J hJ
  refine ⟨s, r, c, h1, by simpa using (h2 fun _ => 1).symm, fun ℓ g => ?_⟩
  simpa [TwistedAverage] using h2 fun m => m.1 * ℓ (m.2 g)
theorem char_mul_II_mul_right (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) {J : Subgroup G} (hJ : IsCompactOpenIn V J) {j} (hj : j ∈ J) (ℓ : Y →ₗ[ℂ] ℂ)
    (f : G → Y) (g) : κ j * TwistedAverage ν κ J ℓ f (g * j) = TwistedAverage ν κ J ℓ f g := by
  have e1 := hν.int_left (hJ.1 hj) J fun x => κ x * ℓ (f (g * x))
  have e2 : (j * ·) ⁻¹' (J : Set G) = J := Set.ext fun x => J.mul_mem_cancel_left hj
  rw [e2] at e1
  rw [TwistedAverage, TwistedAverage, ← e1, ← integral_const_mul]
  exact setIntegral_congr_fun hJ.meas fun x hx => by
    simp only [hκ.mul _ (hJ.1 hj) _ (hJ.1 hx), mul_assoc]
theorem char_mul_II_translate (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) {J : Subgroup G} (hJ : IsCompactOpenIn V J) {j} (hj : j ∈ J) (ℓ : Y →ₗ[ℂ] ℂ)
    (f : G → Y) (g) : κ j * TwistedAverage ν κ J ℓ (rt j f) g = TwistedAverage ν κ J ℓ f g := by
  have e1 := hν.int_right hJ.1 hj fun x => κ x * ℓ (f (g * x))
  rw [TwistedAverage, TwistedAverage, ← e1, ← integral_const_mul]
  exact setIntegral_congr_fun hJ.meas fun x hx => by
    simp only [hκ.mul _ (hJ.1 hx) _ (hJ.1 hj), rt, mul_assoc]; ring
theorem integrableOn_twistedAverage_integrand (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) {J : Subgroup G} (hJ : IsCompactOpenIn V J) (ℓ : Y →ₗ[ℂ] ℂ) {f : G → Y}
    (hf : IsLocallyConstant f) (g) : IntegrableOn (fun x => κ x * ℓ (f (g * x))) J ν := by
  have := hν.fin
  exact (hκ.lc.continuous.mul (lc_cont (hf.comp_continuous (continuous_const_mul g)) ℓ)).continuousOn.integrableOn_compact
    hJ.2.1
theorem twistedAverage_add (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) {J : Subgroup G} (hJ : IsCompactOpenIn V J) (ℓ : Y →ₗ[ℂ] ℂ) {f f' : G → Y}
    (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f') (g) :
    TwistedAverage ν κ J ℓ (f + f') g = TwistedAverage ν κ J ℓ f g + TwistedAverage ν κ J ℓ f' g := by
  rw [TwistedAverage, TwistedAverage, TwistedAverage, ← integral_add (integrableOn_twistedAverage_integrand hν hκ hJ ℓ hf g) (integrableOn_twistedAverage_integrand hν hκ hJ ℓ hf' g)]
  simp [mul_add]
theorem twistedAverage_smul (J : Subgroup G) (ℓ : Y →ₗ[ℂ] ℂ) (c : ℂ) (f : G → Y) (g) :
    TwistedAverage ν κ J ℓ (c • f) g = c * TwistedAverage ν κ J ℓ f g := by
  rw [TwistedAverage, TwistedAverage, ← integral_const_mul]; simp [mul_left_comm]
def EventuallyCompactOpen (V : Subgroup G) (p : Subgroup G → Prop) : Prop := ∃ J0, IsCompactOpenIn V J0 ∧ ∀ J, IsCompactOpenIn V J → J0 ≤ J → p J
theorem EventuallyCompactOpen.and (hB : Big V) {p q} (a : EventuallyCompactOpen V p) (b : EventuallyCompactOpen V q) : EventuallyCompactOpen V fun J => p J ∧ q J := by
  obtain ⟨J1, a1, a2⟩ := a
  obtain ⟨J2, b1, b2⟩ := b
  obtain ⟨J, x, y, z⟩ := hB.two a1 b1
  exact ⟨J, x, fun K hK l => ⟨a2 K hK (y.trans l), b2 K hK (z.trans l)⟩⟩
theorem EventuallyCompactOpen.mono {p q : Subgroup G → Prop} (a : EventuallyCompactOpen V p) (h : ∀ J, IsCompactOpenIn V J → p J → q J) : EventuallyCompactOpen V q :=
  let ⟨J, a, b⟩ := a; ⟨J, a, fun K hK l => h K hK (b K hK l)⟩
theorem EventuallyCompactOpen.ex {p} (a : EventuallyCompactOpen V p) : ∃ J, IsCompactOpenIn V J ∧ p J := let ⟨J, a, b⟩ := a; ⟨J, a, b J a le_rfl⟩
theorem ev_sub (hB : Big V) {C : Set G} (h : IsCompact C) (h' : C ⊆ V) : EventuallyCompactOpen V fun J => C ⊆ J :=
  let ⟨J, a, b⟩ := hB C h h'; ⟨J, a, fun _ _ l => b.trans l⟩
theorem ev_mem (hB : Big V) {x} (h : x ∈ V) : EventuallyCompactOpen V fun J => x ∈ J :=
  (ev_sub hB isCompact_singleton (singleton_subset_iff.2 h)).mono fun _ _ a => a rfl
theorem mem_compactInduction_univ {O} {f : G → Y} (h : f ∈ compactInductionSubmodule E O) : f ∈ compactInductionSubmodule E univ :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ => trivial⟩
theorem mem_compactInduction_univ_of_mem_WK {f} (h : f ∈ TwistedCoinvariantsKernel V κ E) : f ∈ compactInductionSubmodule E univ :=
  (Submodule.span_le (p := compactInductionSubmodule E univ)).2 (by
    rintro _ ⟨u, -, h, hh, rfl⟩
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (rt_mem_compactInductionSubmodule hh fun _ _ => trivial)) hh) h
theorem eventually_II_eq_zero_of_mem_WK (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) {f} (h : f ∈ TwistedCoinvariantsKernel V κ E) :
    EventuallyCompactOpen V fun J => ∀ ℓ g, TwistedAverage ν κ J ℓ f g = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, h, hh, rfl⟩ := hx
    refine (ev_mem hB hu).mono fun J hJ hj ℓ g => ?_
    rw [sub_eq_add_neg, ← neg_one_smul ℂ h, twistedAverage_add hν hκ hJ ℓ ((hh.1.rt u).smul _).isLocallyConstant
      (hh.1.smul _).isLocallyConstant, twistedAverage_smul, twistedAverage_smul, char_mul_II_translate hν hκ hJ hj]; ring
  | zero => exact (ev_mem hB V.one_mem).mono fun J _ _ ℓ g => by simp [TwistedAverage]
  | add x y hx hy a b =>
    refine (a.and hB b).mono fun J hJ h ℓ g => ?_
    rw [twistedAverage_add hν hκ hJ ℓ (mem_compactInduction_univ_of_mem_WK hx).1.isLocallyConstant (mem_compactInduction_univ_of_mem_WK hy).1.isLocallyConstant, h.1, h.2, add_zero]
  | smul c x hx a => exact a.mono fun J hJ h ℓ g => by rw [twistedAverage_smul, h, mul_zero]
structure Cell (P V : Subgroup G) (O : Set G) (w : G) : Prop where
  op : IsOpen O
  st : ∀ p ∈ P, ∀ q ∈ V, ∀ g ∈ O, p * g * q ∈ O
  nm : w ∉ O
  op' : IsOpen (O ∪ (P : Set G) * {w} * (V : Set G))
variable {O : Set G} {w : G}
theorem Cell.hd (c : Cell P V O w) : ∀ p ∈ P, ∀ q ∈ V, p * w * q ∉ O := fun p hp q hq h =>
  c.nm (by simpa [mul_assoc] using c.st _ (P.inv_mem hp) _ (V.inv_mem hq) _ h)
theorem Cell.hr (c : Cell P V O w) : ∀ q ∈ V, ∀ g, g * q ∈ O ∪ (P : Set G) * {w} * (V : Set G) →
    g ∈ O ∪ (P : Set G) * {w} * (V : Set G) := by
  rintro q hq g (h | h)
  · exact Or.inl (by simpa using c.st 1 P.one_mem _ (V.inv_mem hq) _ h)
  · obtain ⟨x, hx, y, hy, e⟩ := mem_Z.1 h
    exact Or.inr (mem_Z.2 ⟨x, hx, y * q⁻¹, V.mul_mem hy (V.inv_mem hq), by rw [← mul_assoc, ← e]; simp⟩)
theorem Cell.supp (c : Cell P V O w) (hB : Big V) (hP : IsClosed (P : Set G)) (hV : IsClosed (V : Set G))
    {f} (hf : f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (V : Set G))) :
    EventuallyCompactOpen V fun J => Supp V (V ⊓ Pw P w) J fun x => f (w * x) := by
  obtain ⟨D, a, b, d⟩ := compactInduction_CS_leftTranslate hP hV c.op c.hd c.op' hf
  refine (ev_sub hB a b).mono fun J _ hJ x hx h0 => ?_
  obtain ⟨p, hp, y, hy, e⟩ := d x hx h0
  refine ⟨p, ⟨?_, hp⟩, y, hJ hy, e⟩
  rw [show p = x * y⁻¹ by rw [e]; simp]; exact V.mul_mem hx (V.inv_mem (b hy))
theorem Cell.step (c : Cell P V O w) (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) (hP : IsClosed (P : Set G))
    (hV : IsClosed (V : Set G)) {f} (hf : f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (V : Set G)))
    (h0 : EventuallyCompactOpen V fun J => ∀ ℓ, TwistedAverage ν κ J ℓ f w = 0) : f ∈ compactInductionSubmodule E O ⊔ TwistedCoinvariantsKernel V κ E := by
  have := hν.fin
  obtain ⟨J, hJ, hs, H⟩ := ((c.supp hB hP hV hf).and hB h0).ex
  obtain ⟨s, r, a, h1, h2, h3⟩ := exists_finite_sum_twisted_average hf.1 hκ.lc ν J hJ.2.1
  have p0 : ((ν.real J : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hν.real_pos hJ).ne'
  have hA : ∑ m ∈ s, a m • κ (r m) • rt (r m) f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (V : Set G)) :=
    Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (rt_mem_compactInductionSubmodule hf (c.hr _ (hJ.1 (h1 m hm)))))
  have hA0 : ∑ m ∈ s, a m • κ (r m) • rt (r m) f ∈ compactInductionSubmodule E O := by
    refine ⟨hA.1, hA.2.1, hA.2.2.1, fun g hg => (hA.2.2.2 g hg).resolve_right fun h => hg ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_Z.1 h
    have z : (∑ m ∈ s, a m • κ (r m) • rt (r m) f) (w * q) = 0 :=
      (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by
        rw [← h3]
        by_cases h0 : ∀ x ∈ J, f (w * (q * x)) = 0
        · rw [TwistedAverage, setIntegral_congr_fun hJ.meas (g := fun _ => 0) fun x hx => by
            simp [mul_assoc, h0 x hx]]; simp
        push Not at h0
        obtain ⟨x0, hx0, h0⟩ := h0
        obtain ⟨p, hp, d, hd, e⟩ := hs _ (V.mul_mem hq (hJ.1 hx0)) h0
        have e' : q = p * (d * x0⁻¹) := by rw [← mul_assoc, ← e]; simp
        have hj := J.mul_mem hd (J.inv_mem hx0)
        have := char_mul_II_mul_right hν hκ hJ hj (ℓ ∘ₗ rho E w p) f w
        rw [H, mul_eq_zero, or_iff_right (hκ.ne (hJ.1 hj))] at this
        rw [← this, e']
        simp only [TwistedAverage, mul_assoc w, mul_assoc p, compactInduction_apply_mul_eq_rho hf w p hp.2, LinearMap.comp_apply]
    rw [mul_assoc, hA.2.1 ⟨p, hp⟩, z, map_zero]
  have e : f = ((ν.real J : ℝ) : ℂ)⁻¹ • (∑ m ∈ s, a m • κ (r m) • rt (r m) f -
      ∑ m ∈ s, a m • (κ (r m) • rt (r m) f - f)) := by
    rw [← Finset.sum_sub_distrib]
    simp only [smul_sub, sub_sub_cancel]
    rw [← Finset.sum_smul, h2, smul_smul, inv_mul_cancel₀ p0, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hA0)
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hJ.1 (h1 m hm), f, mem_compactInduction_univ hf, rfl⟩))))
def Bad (V : Subgroup G) (κ : G → ℂ) (E : Representation ℂ P Y) (w : G) : Prop :=
  ∃ r ∈ V, ∃ h : w * r * w⁻¹ ∈ P, E ⟨_, h⟩ = 1 ∧ κ r ≠ 1
theorem Cell.bad (c : Cell P V O w) (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) (hP : IsClosed (P : Set G))
    (hV : IsClosed (V : Set G)) (b : Bad V κ E w) :
    compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (V : Set G)) ≤ compactInductionSubmodule E O ⊔ TwistedCoinvariantsKernel V κ E := fun f hf => by
  obtain ⟨r, hr, h, e, k⟩ := b
  refine c.step hB hν hκ hP hV hf ((ev_mem hB hr).mono fun J hJ hj ℓ => ?_)
  have := char_mul_II_mul_right hν hκ hJ hj ℓ f w
  have e2 : TwistedAverage ν κ J ℓ f (w * r) = TwistedAverage ν κ J ℓ f w := by
    have e' : rho E w r = 1 := (rho_eq (E := E) (w := w) (r := r) h).trans e
    simp only [TwistedAverage, mul_assoc w, compactInduction_apply_mul_eq_rho hf w r h, e', Module.End.one_apply]
  rw [e2] at this
  have : (κ r - 1) * TwistedAverage ν κ J ℓ f w = 0 := by rw [sub_mul, this]; ring
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 k)
end WhittakerFunctionals
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P V : Subgroup G} {E : Representation ℂ P Y}
  {ν ν₁ : Measure G} {κ : G → ℂ} {N : ℕ} {w : Fin N → G}
def OO (P V : Subgroup G) (w : Fin N → G) (j : ℕ) : Set G :=
  ⋃ i : Fin N, ⋃ _ : (i : ℕ) < j, (P : Set G) * {w i} * (V : Set G)
structure Cells (P V : Subgroup G) (w : Fin N → G) : Prop where
  ne : ∀ i j, i ≠ j → w i ∉ (P : Set G) * {w j} * (V : Set G)
  cov : ∀ g, ∃ j, g ∈ (P : Set G) * {w j} * (V : Set G)
  op : ∀ j, IsOpen (OO P V w j)
theorem OO_succ_eq_union_doubleCoset (j : Fin N) : OO P V w (j + 1) = OO P V w j ∪ (P : Set G) * {w j} * (V : Set G) := by
  ext x; simp only [OO, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases c : i = j
    · exact .inr (c ▸ h)
    · exact .inl ⟨i, by have := Fin.val_ne_of_ne c; omega, h⟩
  · rintro (⟨i, hi, h⟩ | h)
    exacts [⟨i, by omega, h⟩, ⟨j, by omega, h⟩]
theorem Cells.cell (c : Cells P V w) (j : Fin N) : Cell P V (OO P V w j) (w j) := by
  refine ⟨c.op j, fun p hp q hq g hg => ?_, fun h => ?_, OO_succ_eq_union_doubleCoset (P := P) (V := V) (w := w) j ▸ c.op _⟩
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hg
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 h
    exact mem_iUnion₂.2 ⟨i, hi, mem_Z.2 ⟨_, P.mul_mem hp ha, _, V.mul_mem hb hq, by group⟩⟩
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
    exact c.ne j i (by rintro rfl; omega) h
theorem Cells.top (c : Cells P V w) : OO P V w N = univ := eq_univ_of_forall fun x =>
  let ⟨j, hj⟩ := c.cov x; mem_iUnion₂.2 ⟨j, j.2, hj⟩
structure Setup (P V : Subgroup G) (ν ν₁ : Measure G) (κ : G → ℂ) (w : Fin N → G) (j0 : Fin N) : Prop where
  big : Big V
  hν : IsSubgroupHaarMeasure V ν
  hν₁ : IsSubgroupHaarMeasure (V ⊓ Pw P (w j0)) ν₁
  ch : Ch V κ
  cP : IsClosed (P : Set G)
  cV : IsClosed (V : Set G)
  cells : Cells P V w
variable {j0 : Fin N}
theorem Setup.cW (S : Setup P V ν ν₁ κ w j0) : IsClosed ((V ⊓ Pw P (w j0) : Subgroup G) : Set G) :=
  S.cV.inter (S.cP.preimage (f := fun x => w j0 * x * (w j0)⁻¹) (by fun_prop))
theorem Setup.down (S : Setup P V ν ν₁ κ w j0) (hb : ∀ j ≠ j0, Bad V κ E (w j)) (a b : ℕ) (h : a ≤ b) (hN : b ≤ N)
    (h0 : (j0 : ℕ) < a ∨ b ≤ j0) : compactInductionSubmodule E (OO P V w b) ≤ compactInductionSubmodule E (OO P V w a) ⊔ TwistedCoinvariantsKernel V κ E := by
  induction b, h using Nat.le_induction with
  | base => exact le_sup_left
  | succ b hab ih =>
    have := (S.cells.cell ⟨b, hN⟩).bad S.big S.hν S.ch S.cP S.cV (hb _ fun e => by subst e; simp at h0; omega)
    rw [← OO_succ_eq_union_doubleCoset] at this
    exact this.trans (sup_le (ih (by omega) (by omega)) le_sup_right)
theorem Setup.split (S : Setup P V ν ν₁ κ w j0) (hb : ∀ j ≠ j0, Bad V κ E (w j)) {f} (hf : f ∈ compactInductionSubmodule E univ) :
    ∃ a ∈ compactInductionSubmodule E (OO P V w j0 ∪ (P : Set G) * {w j0} * (V : Set G)), ∃ b ∈ TwistedCoinvariantsKernel V κ E, a + b = f := by
  rw [← OO_succ_eq_union_doubleCoset, ← Submodule.mem_sup]
  exact S.down hb _ N j0.2 le_rfl (.inl (Nat.lt_succ_self _)) (S.cells.top ▸ hf)
def TW (V : Subgroup G) (κ : G → ℂ) (E : Representation ℂ P Y) (w : G) (ℓ : Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ r ∈ V, ∀ h : w * r * w⁻¹ ∈ P, ∀ y, κ r * ℓ (E ⟨_, h⟩ y) = ℓ y
def AA (P V : Subgroup G) (ν ν₁ : Measure G) (κ : G → ℂ) (w : G) (ℓ : Y →ₗ[ℂ] ℂ) (J : Subgroup G) (f : G → Y) : ℂ :=
  TwistedAverage ν κ J ℓ f w / (ν₁.real (J ⊓ (V ⊓ Pw P w) : Subgroup G) : ℝ)
theorem Setup.stab (S : Setup P V ν ν₁ κ w j0) (hb : ∀ j ≠ j0, Bad V κ E (w j)) {f} (hf : f ∈ compactInductionSubmodule E univ) :
    ∃ J0, IsCompactOpenIn V J0 ∧ EventuallyCompactOpen V fun J => ∀ ℓ, TW V κ E (w j0) ℓ →
      AA P V ν ν₁ κ (w j0) ℓ J f = AA P V ν ν₁ κ (w j0) ℓ J0 f := by
  obtain ⟨a, ha, b, hb, rfl⟩ := S.split hb hf
  obtain ⟨J0, h0, H⟩ := ((S.cells.cell j0).supp S.big S.cP S.cV ha).and S.big (eventually_II_eq_zero_of_mem_WK S.big S.hν S.ch hb)
  refine ⟨J0, h0, J0, h0, fun J hJ l ℓ hℓ => ?_⟩
  have la := ha.1.isLocallyConstant
  have lb := (mem_compactInduction_univ_of_mem_WK hb).1.isLocallyConstant
  rw [AA, AA, twistedAverage_add S.hν S.ch hJ ℓ la lb, twistedAverage_add S.hν S.ch h0 ℓ la lb, (H J hJ l).2, (H J0 h0 le_rfl).2,
    add_zero, add_zero]
  exact quotientIntegral_eq_of_le (h := fun x => κ x * ℓ (a (w j0 * x))) S.hν S.hν₁ S.cW inf_le_left h0 hJ l
    (S.ch.lc.continuous.mul (lc_cont (la.comp_continuous (continuous_const_mul _)) ℓ))
    ((H J0 h0 le_rfl).1.of fun x e => by simp [e]) fun r hr x => by
      simp only [compactInduction_apply_mul_eq_rho ha _ r hr.2, rho_eq hr.2, S.ch.mul' r hr.1]
      rw [← hℓ r hr.1 hr.2 (a (w j0 * x))]; ring
theorem Setup.uniq (S : Setup P V ν ν₁ κ w j0) (hb : ∀ j ≠ j0, Bad V κ E (w j)) (hE : Smooth E)
    {lam : Y →ₗ[ℂ] ℂ} (hu : ∀ ℓ, TW V κ E (w j0) ℓ → ∃ c : ℂ, ℓ = c • lam) {f} (hf : f ∈ compactInductionSubmodule E univ)
    (h0 : EventuallyCompactOpen V fun J => TwistedAverage ν κ J lam f (w j0) = 0) : f ∈ TwistedCoinvariantsKernel V κ E := by
  obtain ⟨a, ha, b, hb', rfl⟩ := S.split hb hf
  refine Submodule.add_mem _ ?_ hb'
  have la := ha.1.isLocallyConstant
  have lb := (mem_compactInduction_univ_of_mem_WK hb').1.isLocallyConstant
  obtain ⟨J, hJ, ⟨s, z⟩, z'⟩ := ((((S.cells.cell j0).supp S.big S.cP S.cV ha).and S.big
    (eventually_II_eq_zero_of_mem_WK S.big S.hν S.ch hb')).and S.big h0).ex
  rw [twistedAverage_add S.hν S.ch hJ _ la lb, z, add_zero] at z'
  have ac : Act (V ⊓ Pw P (w j0)) fun r => κ r • rho E (w j0) r := ⟨fun x hx y hy u => by
      simp [S.ch.mul x hx.1 y hy.1, (rho_act hE (w j0)).mul x hx.2 y hy.2, smul_smul, mul_comm], fun y => by
    filter_upwards [(rho_act hE (w j0)).sm y, S.ch.lc.eventually_eq 1] with r a b hr
    simp [a hr.2, b, S.ch.one]⟩
  have v := van_of_inv (φ := fun x => κ x • a (w j0 * x)) S.big S.hν S.hν₁ S.cW inf_le_left le_rfl ac
    ((S.ch.lc.prodMk (la.comp_continuous (continuous_const_mul _))).comp fun m => m.1 • m.2)
    (fun r hr x => by simp [compactInduction_apply_mul_eq_rho ha _ r hr.2, S.ch.mul' r hr.1, smul_smul, mul_comm]) hJ
    (s.of fun x e => by simp [e]) fun ℓ hℓ => by
      obtain ⟨c, rfl⟩ := hu ℓ fun r hr h y => by simpa [rho_eq (E := E) (r := r) h] using hℓ r ⟨hr, h⟩ y
      have := congrArg (c * ·) z'
      simpa [TwistedAverage, ← integral_const_mul, mul_left_comm c] using this
  have h1 := (S.cells.cell j0).step S.big S.hν S.ch S.cP S.cV ha
    (EventuallyCompactOpen.mono v fun J _ h ℓ => by simpa [TwistedAverage] using h ℓ)
  have h2 := S.down hb 0 j0 (Nat.zero_le _) j0.2.le (.inr le_rfl)
  have h3 : compactInductionSubmodule E (OO P V w 0) ≤ TwistedCoinvariantsKernel V κ E := fun f hf => by
    rw [show f = 0 from funext fun g => by_contra fun c => by simpa [OO] using hf.2.2.2 g c]
    exact zero_mem _
  exact sup_le (h2.trans (sup_le h3 le_rfl)) le_rfl h1
theorem orbit_open (hP : IsClosed (P : Set G)) (hV : IsClosed (V : Set G)) (w : G)
    (hZ : IsLocallyClosed ((P : Set G) * {w} * (V : Set G))) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 w, g ∈ (P : Set G) * {w} * (V : Set G) →
      ∃ p ∈ P, ∃ x ∈ V, p ∈ U ∧ x⁻¹ ∈ U ∧ g = p * w * x := by
  let Z := (P : Set G) * {w} * (V : Set G)
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have := hP.locallyCompactSpace
  have := hV.locallyCompactSpace
  have : LocallyCompactSpace P := hP.locallyCompactSpace
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let _ : MulAction (P × V) Z :=
    { smul := fun a z => ⟨a.1 * z * a.2⁻¹, by
        obtain ⟨x, hx, y, hy, e⟩ := mem_Z.1 z.2
        exact mem_Z.2 ⟨_, P.mul_mem a.1.2 hx, _, V.mul_mem hy (V.inv_mem a.2.2), by rw [e]; simp [mul_assoc]⟩⟩
      one_smul := fun z => Subtype.ext (show (1 : G) * z * 1⁻¹ = z by simp)
      mul_smul := fun a b z => Subtype.ext
        (show (a.1 * b.1 : G) * z * (a.2 * b.2 : G)⁻¹ = a.1 * (b.1 * z * (b.2 : G)⁻¹) * (a.2 : G)⁻¹ by group) }
  have hs : ∀ (a : P × V) (z : Z), (a • z).1 = a.1 * z * (a.2 : G)⁻¹ := fun _ _ => rfl
  have : ContinuousSMul (P × V) Z := ⟨continuous_induced_rng.2 (show Continuous fun a : (P × V) × Z =>
    (a.1.1 : G) * a.2 * (a.1.2 : G)⁻¹ by fun_prop)⟩
  have : MulAction.IsPretransitive (P × V) Z := ⟨fun z z' => by
    obtain ⟨x, hx, y, hy, e⟩ := mem_Z.1 z.2
    obtain ⟨x', hx', y', hy', e'⟩ := mem_Z.1 z'.2
    exact ⟨(⟨x' * x⁻¹, P.mul_mem hx' (P.inv_mem hx)⟩, ⟨y'⁻¹ * y, V.mul_mem (V.inv_mem hy') hy⟩),
      Subtype.ext (by rw [hs, e, e']; simp [mul_assoc])⟩⟩
  have h := smul_singleton_mem_nhds_of_sigmaCompact (U := {a : P × V | a.1.1 ∈ U ∧ a.2.1 ∈ U})
    (inter_mem ((continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds hU)
      ((continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds hU))
    (⟨w, mem_Z.2 ⟨1, P.one_mem, 1, V.one_mem, by simp⟩⟩ : Z)
  rw [nhds_subtype_eq_comap, mem_comap] at h
  obtain ⟨T, hT, h⟩ := h
  filter_upwards [hT] with g hg hz
  obtain ⟨a, ha, _, rfl, e⟩ := h (show (⟨g, hz⟩ : Z) ∈ _ from hg)
  exact ⟨a.1, a.1.2, a.2⁻¹, V.inv_mem a.2.2, ha.1, by simpa using ha.2, (congrArg Subtype.val e).symm⟩
end WhittakerFunctionals
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P V : Subgroup G} {E : Representation ℂ P Y}
  {ν ν₁ : Measure G} {κ : G → ℂ} {N : ℕ} {w : Fin N → G} {j0 : Fin N}
theorem exists_sec (w : G) (y : Y) (J : Subgroup G) (hJ : IsOpen (J : Set G)) (hJ' : IsCompact (J : Set G))
    (h : ∀ p : P, w⁻¹ * p * w ∈ J → E p y = y) : ∃ f ∈ compactInductionSubmodule E univ,
      (∀ p : P, ∀ j ∈ J, f (p * w * j) = E p y) ∧ ∀ g, (¬ ∃ p : P, w⁻¹ * (p : G)⁻¹ * g ∈ J) → f g = 0 := by
  classical
  let f : G → Y := fun g => if h : ∃ p : P, w⁻¹ * (p : G)⁻¹ * g ∈ J then E h.choose y else 0
  have k1 : ∀ (p : P) g, w⁻¹ * (p : G)⁻¹ * g ∈ J → f g = E p y := fun p g hg => by
    have h' : ∃ p : P, w⁻¹ * (p : G)⁻¹ * g ∈ J := ⟨p, hg⟩
    have := h (p⁻¹ * h'.choose) (by simpa [mul_assoc] using J.mul_mem hg (J.inv_mem h'.choose_spec))
    simp only [f, dif_pos h']
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have k0 : ∀ g, (¬ ∃ p : P, w⁻¹ * (p : G)⁻¹ * g ∈ J) → f g = 0 := fun g h => dif_neg h
  refine ⟨f, ⟨smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => funext fun g => ?_⟩, fun p g => ?_,
    ⟨{w} * (J : Set G), isCompact_singleton.mul hJ', fun g hg => ?_⟩, fun _ _ => trivial⟩,
    fun p j hj => k1 p _ (by simpa [mul_assoc] using hj), k0⟩
  · by_cases h : ∃ p : P, w⁻¹ * (p : G)⁻¹ * g ∈ J
    · obtain ⟨a, h⟩ := h
      rw [k1 a g h]; exact k1 a _ (by rw [← mul_assoc]; exact J.mul_mem h hj)
    · rw [k0 g h]
      exact k0 _ fun ⟨a, h'⟩ => h ⟨a, by simpa [mul_assoc] using J.mul_mem h' (J.inv_mem hj)⟩
  · by_cases h : ∃ p : P, w⁻¹ * (p : G)⁻¹ * g ∈ J
    · obtain ⟨b, h⟩ := h
      rw [k1 b g h, ← Module.End.mul_apply, ← map_mul]
      exact k1 _ _ (by simpa [mul_assoc] using h)
    · rw [k0 g h, map_zero]
      exact k0 _ fun ⟨b, h'⟩ => h ⟨p⁻¹ * b, by simpa [mul_assoc] using h'⟩
  · obtain ⟨p, hp⟩ := not_not.1 fun c => hg (k0 g c)
    exact ⟨p, p.2, _, mul_mem_mul rfl hp, by simp [mul_assoc]⟩
theorem Setup.nonvan (S : Setup P V ν ν₁ κ w j0) (hE : Smooth E)
    (sm : ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s)
    {lam : Y →ₗ[ℂ] ℂ} (hl : TW V κ E (w j0) lam) {y} (hy : lam y ≠ 0) :
    ∃ f ∈ compactInductionSubmodule E univ, ∀ J, IsCompactOpenIn V J → TwistedAverage ν κ J lam f (w j0) ≠ 0 := by
  have c := S.cells.cell j0
  have := S.hν.fin
  generalize w j0 = w at c hl
  have hZ : (P : Set G) * {w} * (V : Set G) = (OO P V ‹Fin N → G› j0)ᶜ ∩ (OO P V ‹Fin N → G› j0 ∪ (P : Set G) * {w} * (V : Set G)) := by
    ext g
    refine ⟨fun h => ⟨?_, Or.inr h⟩, fun h => h.2.resolve_left h.1⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 h
    exact c.hd a ha b hb
  obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 (hE y)
  have hU1 : (1 : G) ∈ U := by
    have : (1 : P) ∈ Subtype.val ⁻¹' U := by rw [e]; simp
    exact this
  have hU2 : ∀ p : P, p.1 ∈ U → E p y = y := fun p hp => by
    have : p ∈ Subtype.val ⁻¹' U := hp
    rw [e] at this; exact this
  obtain ⟨J1, o1, -, s1⟩ := sm _ (inter_mem (hU.mem_nhds hU1) (S.ch.lc.eventually_eq 1))
  have hT := orbit_open S.cP S.cV w (hZ ▸ c.op.isClosed_compl.isLocallyClosed.inter c.op'.isLocallyClosed)
    (o1.mem_nhds J1.one_mem)
  have t1 : Tendsto (fun j => w * j) (𝓝 1) (𝓝 w) := (continuous_const_mul w).tendsto' _ _ (by simp)
  have t2 : Tendsto (fun j => w * j * w⁻¹) (𝓝 1) (𝓝 1) :=
    (show Continuous fun j => w * j * w⁻¹ by fun_prop).tendsto' _ _ (by simp)
  obtain ⟨J2, o2, c2, s2⟩ := sm _ ((t1.eventually hT).and (t2.eventually (o1.mem_nhds J1.one_mem)))
  obtain ⟨f, hf, f1, f0⟩ := exists_sec (E := E) w y J2 o2 c2 fun p hp =>
    hU2 p (s1 (by have : w * (w⁻¹ * p * w) * w⁻¹ ∈ J1 := (s2 hp).2; simpa [mul_assoc] using this)).1
  refine ⟨f, hf, fun J hJ => ?_⟩
  let A := {x | ∃ p : P, w⁻¹ * (p : G)⁻¹ * (w * x) ∈ J2}
  have oA : IsOpen A := by
    simp only [A, Set.ofPred_exists]
    exact isOpen_iUnion fun p => o2.preimage (by fun_prop)
  have key : ∀ x ∈ (J : Set G), κ x * lam (f (w * x)) = A.indicator (fun _ => lam y) x := fun x hx => by
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]
      obtain ⟨p, hp⟩ := h
      obtain ⟨p', hp', x', hx', a, b, e⟩ := (s2 hp).1 (mem_Z.2 ⟨_, P.inv_mem p.2, x, hJ.1 hx, by group⟩)
      have e1 : w * (x * x'⁻¹) * w⁻¹ = p * p' := by
        have : p' = w * (w⁻¹ * (p : G)⁻¹ * (w * x)) * x'⁻¹ * w⁻¹ := by rw [e]; group
        rw [this]; group
      have hr := V.mul_mem (hJ.1 hx) (V.inv_mem hx')
      have := hl _ hr (e1 ▸ P.mul_mem p.2 hp') y
      have e2 : (⟨_, e1 ▸ P.mul_mem p.2 hp'⟩ : P) = p * ⟨p', hp'⟩ := Subtype.ext e1
      rw [e2, map_mul, Module.End.mul_apply, hU2 ⟨p', hp'⟩ (s1 a).1, S.ch.mul' _ (hJ.1 hx),
        show κ x'⁻¹ = κ 1 from (s1 b).2, S.ch.one, mul_one] at this
      rw [← this, ← f1 p _ hp]; congr 3; group
    · rw [indicator_of_notMem h, f0 _ h]; simp
  rw [TwistedAverage, setIntegral_congr_fun hJ.meas key, setIntegral_indicator oA.measurableSet]
  simp only [integral_const, measureReal_restrict_apply_univ, Complex.real_smul]
  refine mul_ne_zero ?_ hy
  have co : IsCompactOpenIn V (J ⊓ J2) := by
    obtain ⟨a, b, U, hU, d⟩ := hJ
    exact ⟨inf_le_left.trans a, b.inter c2, U ∩ J2, inter_mem hU (o2.mem_nhds J2.one_mem),
      fun x hx hx' => ⟨d x hx.1 hx', hx.2⟩⟩
  refine Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨fun z => S.hν.pos _ co (measure_mono_null ?_ z),
    ((measure_mono inter_subset_left).trans_lt hJ.2.1.measure_lt_top).ne⟩)
  exact fun x hx => ⟨hx.1, 1, by simpa using hx.2⟩
theorem exists_Lam (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hκ : Ch V κ) (w : G) (lam : Y →ₗ[ℂ] ℂ) :
    ∃ Λ : (G → Y) →ₗ[ℂ] ℂ, ∀ f, IsLocallyConstant f → ∀ c,
      (EventuallyCompactOpen V fun J => AA P V ν ν₁ κ w lam J f = c) → Λ f = c := by
  let T : Submodule ℂ (G → Y) :=
    { carrier := {f | IsLocallyConstant f ∧ ∃ c, EventuallyCompactOpen V fun J => AA P V ν ν₁ κ w lam J f = c}
      zero_mem' := ⟨IsLocallyConstant.const 0, 0, (ev_mem hB V.one_mem).mono fun _ _ _ => by simp [AA, TwistedAverage]⟩
      add_mem' := by
        rintro f g ⟨a, c, h⟩ ⟨a', c', h'⟩
        exact ⟨a.add a', c + c', (h.and hB h').mono fun J hJ e => by
          rw [← e.1, ← e.2, AA, twistedAverage_add hν hκ hJ lam a a', add_div]; rfl⟩
      smul_mem' := by
        rintro x f ⟨a, c, h⟩
        exact ⟨a.comp (x • ·), x * c, h.mono fun J hJ e => by
          rw [← e, AA, twistedAverage_smul, mul_div_assoc]; rfl⟩ }
  have un : ∀ (f : T) c, (EventuallyCompactOpen V fun J => AA P V ν ν₁ κ w lam J f = c) → f.2.2.choose = c := fun f c h => by
    obtain ⟨J, -, a, b⟩ := (h.and hB f.2.2.choose_spec).ex
    rw [← a, b]
  let Λ0 : T →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.2.2.choose
      map_add' := fun f g => un _ _ ((f.2.2.choose_spec.and hB g.2.2.choose_spec).mono fun J hJ e => by
        rw [← e.1, ← e.2, AA, Submodule.coe_add, twistedAverage_add hν hκ hJ lam f.2.1 g.2.1, add_div]; rfl)
      map_smul' := fun x f => un _ _ (f.2.2.choose_spec.mono fun J hJ e => by
        rw [← e, AA, Submodule.coe_smul, twistedAverage_smul, mul_div_assoc]; rfl) }
  obtain ⟨Λ, h⟩ := LinearMap.exists_extend Λ0
  exact ⟨Λ, fun f a c e => (LinearMap.congr_fun h ⟨f, a, c, e⟩).trans (un ⟨f, a, c, e⟩ c e)⟩
theorem Setup.main (S : Setup P V ν ν₁ κ w j0) (hb : ∀ j ≠ j0, Bad V κ E (w j)) (hE : Smooth E)
    (sm : ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s)
    {lam : Y →ₗ[ℂ] ℂ} (hl : TW V κ E (w j0) lam) (h0 : lam ≠ 0)
    (hu : ∀ ℓ, TW V κ E (w j0) ℓ → ∃ c : ℂ, ℓ = c • lam) {Λ : (G → Y) →ₗ[ℂ] ℂ}
    (hΛ : ∀ f, IsLocallyConstant f → ∀ c, (EventuallyCompactOpen V fun J => AA P V ν ν₁ κ (w j0) lam J f = c) → Λ f = c) :
    (∀ u ∈ V, ∀ f ∈ compactInductionSubmodule E univ, κ u * Λ (rt u f) = Λ f) ∧ (∃ f ∈ compactInductionSubmodule E univ, Λ f ≠ 0) ∧
    ∀ Λ' : (G → Y) →ₗ[ℂ] ℂ, (∀ u ∈ V, ∀ f ∈ compactInductionSubmodule E univ, κ u * Λ' (rt u f) = Λ' f) →
      ∃ c : ℂ, ∀ f ∈ compactInductionSubmodule E univ, Λ' f = c * Λ f := by
  have ev : ∀ f ∈ compactInductionSubmodule E univ, EventuallyCompactOpen V fun J => AA P V ν ν₁ κ (w j0) lam J f = Λ f := fun f hf => by
    obtain ⟨J0, -, h⟩ := S.stab hb hf
    have := h.mono fun J _ h => h lam hl
    rwa [hΛ f hf.1.isLocallyConstant _ this]
  have nz : ∀ J, IsCompactOpenIn V J → ((ν₁.real (J ⊓ (V ⊓ Pw P (w j0)) : Subgroup G) : ℝ) : ℂ) ≠ 0 := fun J hJ => by
    exact_mod_cast (S.hν₁.real_pos (hJ.inf S.cW inf_le_left)).ne'
  obtain ⟨y, hy⟩ : ∃ y, lam y ≠ 0 := by
    by_contra c; push Not at c; exact h0 (LinearMap.ext c)
  obtain ⟨f0, hf0, n0⟩ := S.nonvan hE sm hl hy
  have n1 : Λ f0 ≠ 0 := by
    obtain ⟨J, hJ, e⟩ := (ev f0 hf0).ex
    rw [← e]; exact div_ne_zero (n0 J hJ) (nz J hJ)
  refine ⟨fun u hu f hf => ?_, ⟨f0, hf0, n1⟩, fun Λ' h' => ⟨Λ' f0 / Λ f0, fun f hf => ?_⟩⟩
  · obtain ⟨J, hJ, ⟨a, b⟩, c⟩ := (((ev f hf).and S.big (ev _ (rt_mem_compactInductionSubmodule (q := u) hf fun _ _ => trivial))).and S.big
      (ev_mem S.big hu)).ex
    rw [← a, ← b, AA, AA, ← char_mul_II_translate S.hν S.ch hJ c lam f, mul_div_assoc]
  · have m : f - (Λ f / Λ f0) • f0 ∈ compactInductionSubmodule E univ := Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hf0)
    have := S.uniq hb hE hu m ((ev _ m).mono fun J hJ e => by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ n1, sub_self, AA, div_eq_zero_iff] at e
      exact e.resolve_right (nz J hJ))
    have := (Submodule.span_le (p := LinearMap.ker Λ')).2 (by
      rintro _ ⟨u, hu, h, hh, rfl⟩
      simp [h' u hu h hh]) this
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this]; field_simp
end WhittakerFunctionals
end
end
