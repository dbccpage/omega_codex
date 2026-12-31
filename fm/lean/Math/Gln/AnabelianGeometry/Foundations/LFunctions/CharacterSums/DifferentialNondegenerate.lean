import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.PrimitiveAdditiveCharacter
noncomputable section
open Classical
namespace PadicSections.G.DifferentialNondegenerate
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem orderGe_mul₂ {v : B.HPlace ka K} {x y : K} {a b : ℤ} (hx : Og v x a) (hy : Og v y b) : Og v (x * y) (a + b) := by
  intro t ht
  rw [map_mul, zpow_add₀ (B.Voc_unif_ne_zero v ht)]
  exact mul_le_mul' (hx t ht) (hy t ht)

theorem mem_congruenceUnitIdeles_of_congr_one {f : B.HDiv ka K} {u : Ide ka K} (hu : IsUnitAtAllPlaces u) (h : ∀ v, f v ≠ 0 → Og v (ideleComponentFamily u v - 1) (f v)) : u ∈ UnitIdelesOneModDivisor f := by
  refine mem_UD_iff.2 ⟨hu, fun v => ?_⟩
  by_cases hv : f v = 0
  · intro t _
    rw [hv, zpow_zero]
    exact (v.1.valuation.map_sub _ _).trans (max_le (hu v).le (by simp))
  · exact h v hv

theorem anti {f f' : B.HDiv ka K} (h : f ≤ f') {u : Ide ka K} (hu : u ∈ UnitIdelesOneModDivisor f') : u ∈ UnitIdelesOneModDivisor f :=
  mem_UD_iff.2 ⟨(mem_UD_iff.1 hu).1, fun v => og_mono₂ ((mem_UD_iff.1 hu).2 v) (h v)⟩

theorem fam_mul (u w : Ide ka K) (v) : ideleComponentFamily (u * w) v = ideleComponentFamily u v * ideleComponentFamily w v := by simp [ideleComponentFamily]

theorem val_one (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {v : B.HPlace ka K} {a : K} (h : Og v a 1) :
    v.1.valuation (1 + a) = 1 := by
  obtain ⟨t, ht⟩ := hu v
  have := h t ht
  rw [zpow_one] at this
  exact v.1.valuation.map_one_add_of_lt (this.trans_lt ht.1)

theorem mkW (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {a : B.HPlace ka K → K} (h : ∀ v, Og v (a v) 1) :
    ∃ w : Ide ka K, (fun v => ideleComponentFamily w v - 1) = a := by
  have h0 : ∀ v, 1 + a v ≠ 0 := fun v e => by simpa [e] using val_one hu (h v)
  refine ⟨⟨fun v => Units.mk0 _ (h0 v), Set.finite_empty.subset fun v hv => hv (val_one hu (h v))⟩, ?_⟩
  funext v
  simp [ideleComponentFamily]

theorem split (M : Finset (B.HPlace ka K)) {u : Ide ka K} (hu : IsUnitAtAllPlaces u) : ∃ a b : Ide ka K, u = a * b ∧ IsUnitAtAllPlaces a ∧ IsUnitAtAllPlaces b ∧
    ∀ v, (v ∈ M → ideleComponentFamily a v = ideleComponentFamily u v ∧ ideleComponentFamily b v = 1) ∧ (v ∉ M → ideleComponentFamily a v = 1 ∧ ideleComponentFamily b v = ideleComponentFamily u v) := by
  have ha : ∀ v : B.HPlace ka K, v.1.valuation ((if v ∈ M then u.1 v else 1 : Kˣ) : K) = 1 := fun v => by
    split_ifs
    exacts [hu v, by simp]
  have hb : ∀ v : B.HPlace ka K, v.1.valuation ((if v ∈ M then 1 else u.1 v : Kˣ) : K) = 1 := fun v => by
    split_ifs
    exacts [by simp, hu v]
  refine ⟨⟨fun v => if v ∈ M then u.1 v else 1, Set.finite_empty.subset fun v hv => hv (ha v)⟩,
    ⟨fun v => if v ∈ M then 1 else u.1 v, Set.finite_empty.subset fun v hv => hv (hb v)⟩, ?_, ha, hb, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · ext v
    by_cases h : v ∈ M <;> simp [h]
  · simp [ideleComponentFamily, h]
  · simp [ideleComponentFamily, h]

variable {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}

theorem orderGe_inv_of_not_orderGe (hW : WeilDifferentialData ka K g K0 om) {w : B.HPlace ka K} {x : K} {k : ℤ} (hw : ¬ Og w x k) : x ≠ 0 ∧ Og w x⁻¹ (1 - k) := by
  have h0 : x ≠ 0 := fun h0 => hw (by rw [h0]; exact og_zero₂ w _)
  refine ⟨h0, fun t ht => ?_⟩
  have ht0 : w.1.valuation t ≠ 0 := B.Voc_unif_ne_zero w ht
  obtain ⟨D, hD⟩ := hW.2.2.2.1 x h0
  have hvc : w.1.valuation x = w.1.valuation t ^ (D w) := hD w t ht
  have hDw : D w ≤ k - 1 := by
    by_contra hlt
    apply hw
    rw [og_iff_valuation_le ht, hvc]
    exact zpow_le_zpow_of_le_one_of_ne_zero ht0 ht.1.le (by omega)
  rw [map_inv₀, hvc, ← zpow_neg]
  exact zpow_le_zpow_of_le_one_of_ne_zero ht0 ht.1.le (by omega)

theorem kill (hW : WeilDifferentialData ka K g K0 om) {a : B.HPlace ka K → K} (h : ∀ v, Og v (a v) (-K0 v)) : om a = 0 :=
  (hW.2.2.2.2.2.1 K0).2 le_rfl _ fun v t ht => h v t ht

theorem nondeg (hW : WeilDifferentialData ka K g K0 om) {ψ : AddChar ka (EllAdicAlgClosure l)} (hψ : ψ ≠ 1) (w : B.HPlace ka K) :
    ∃ a, Og w a (-K0 w - 1) ∧ ψ (om (Pi.single w a)) ≠ 1 := by
  have hnk : ¬ (K0 + Finsupp.single w 1 ≤ K0) := fun h => by have := h w; simp at this
  obtain ⟨a, haA, hoa⟩ : ∃ a ∈ PadicSections.K.RrA (K0 + Finsupp.single w 1), om a ≠ 0 := by
    by_contra h; push Not at h; exact hnk ((hW.2.2.2.2.2.1 _).1 h)
  set aw : B.HPlace ka K → K := Pi.single w (a w) with hawdef
  have h1 : om (a - aw) = 0 := by
    refine kill hW fun V s hs => ?_
    by_cases hV : V = w
    · subst hV; simp [aw]
    · have := haA V s hs
      simp only [Pi.sub_apply, aw, Pi.single_eq_of_ne hV, sub_zero]
      rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hV), add_zero] at this
  have hoaw : om aw ≠ 0 := by
    rw [map_sub, sub_eq_zero] at h1; rw [← h1]; exact hoa
  obtain ⟨z, hz⟩ : ∃ z, ψ z ≠ 1 := by
    by_contra h; push Not at h; exact hψ (DFunLike.ext _ _ fun z => by rw [h z, AddChar.one_apply])
  refine ⟨(z / om aw) • a w, ?_, ?_⟩
  · rw [Algebra.smul_def]
    refine og_mul_of_valuation_le_one (fun t ht => ?_) ((w.1.valuation_le_one_iff _).2 (w.2.1 _))
    have := haA w t ht
    rwa [Finsupp.add_apply, Finsupp.single_eq_same, neg_add] at this
  · rw [Pi.single_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hoaw]
    exact hz
end PadicSections.G.DifferentialNondegenerate
