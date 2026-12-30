import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.ComponentAverages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.HaarEquidistribution
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.LarsenAlternative

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (Rep HasMean Equidistributed)
open Subgroup (connectedComponentOfOne center)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr Scalar traceNormSq LawIn Spread)
open GeneralLinearForms.Link.ST.Larsen (torus)
open GeneralLinearForms.Link.SatoTateComponents (LieIrr Lacunary)

namespace groups
variable {d : ℕ}

theorem exists_equiv (x : Fin d → ℂ) : ∃ e : Fin d ≃ (Finset.univ.val.map x : Multiset ℂ), ∀ i, (e i : ℂ) = x i :=
  ⟨.trans ⟨fun i => ⟨i, 0, by simp⟩, (·.1), fun _ => rfl, fun ⟨i, m, h⟩ => by obtain rfl : m = 0 := by simpa using h
                                                                              rfl⟩ (Multiset.mapEquiv _ x), fun i => Multiset.mapEquiv_apply ..⟩

def Φ {X : Type} [Fintype X] (x : X → ℂ) : ℂ := ∏ i, ∏ j, ∏ k, ∏ l, if i ≠ j ∧ ¬(i = k ∧ j = l) then x i * x l - x k * x j else 1
theorem Φ_ne {X : Type} [Fintype X] (x : X → ℂ) : Φ x ≠ 0 ↔ ∀ i j k l, i ≠ j → x i * x l = x k * x j → i = k ∧ j = l := by
  simp only [Φ, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  refine forall₄_congr fun i j k l => ?_
  split_ifs with h
  · rw [sub_ne_zero]; tauto
  · simp only [ne_eq, one_ne_zero]; tauto
def Ψ (b : Multiset ℂ) : ℂ := Φ fun i : b => i
theorem Ψ_map (x : Fin d → ℂ) : Ψ (Finset.univ.val.map x) = Φ x := by
  obtain ⟨e, h⟩ := exists_equiv x
  simp only [Ψ, Φ, ← e.prod_comp, h, ne_eq, e.apply_eq_iff_eq]
  congr!
theorem continuous_Ψ : Continuous fun A : UnitaryMatrixGroup₂ d => Ψ A.1.charpoly.roots := ModelCorollaries.Statement.SatoTateLaw₂.continuous_roots <| by
  simp only [Ψ_map, Φ]
  iterate 4 refine continuous_finsetProd _ fun _ _ => ?_
  split_ifs <;> fun_prop

theorem det_torus {θ : Fin d → ℝ} (h : ∑ a, θ a = 0) (t : ℝ) : (torus θ t).1.det = 1 := by
  simp only [torus, det_diagonal, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, h]; simp

theorem sidon {i j k l : ℕ} (ne : i ≠ j) (e : 2 ^ i + 2 ^ l = 2 ^ k + 2 ^ j) : i = k ∧ j = l := by
  have h (a b : ℕ) : (a = b ∧ 2 ^ a = 2 ^ b) ∨ 2 * 2 ^ a ≤ 2 ^ b ∨ 2 * 2 ^ b ≤ 2 ^ a := by
    simp only [← pow_succ', Nat.pow_le_pow_iff_right one_lt_two, Nat.pow_right_inj one_lt_two]; omega
  have := h i j; have := h i k; have := h l j; have := h l k; have := h i l; have := h k j
  have := i.two_pow_pos; have := j.two_pow_pos; have := k.two_pow_pos; have := l.two_pow_pos
  omega

theorem exists_ratios (hd : 0 < d) : ∃ s : UnitaryMatrixGroup₂ d, s.1.det = 1 ∧ Ψ s.1.charpoly.roots ≠ 0 := by
  refine ⟨torus (fun a => 2 ^ a.1 - (∑ b : Fin d, 2 ^ b.1) / d) 1, det_torus (by simp [mul_div_cancel₀, hd.ne']) _, ?_⟩
  have r (x : Fin d → ℂ) : (diagonal x).charpoly.roots = Finset.univ.val.map x := by simpa only [star_one, mul_one, one_mul] using LanglandsGroupTheory.Forms.roots_conj (V := 1) (by simp) x
  rw [torus, r, Ψ_map, Φ_ne]
  intro i j k l ne e
  simp only [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨m, e⟩ := e
  have e : ((2 ^ i.1 + 2 ^ l.1 - (2 ^ k.1 + 2 ^ j.1) : ℤ) : ℝ) = (2 * m : ℤ) * Real.pi := by
    refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
    push_cast at e ⊢
    linear_combination e
  have z : 2 * m = 0 := by_contra fun z => (irrational_pi.intCast_mul z).ne_int _ e.symm
  rw [z, Int.cast_zero, zero_mul, Int.cast_eq_zero, sub_eq_zero] at e
  simpa only [Fin.ext_iff] using sidon (Fin.val_ne_of_ne ne) (by exact_mod_cast e)

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ] {ρ : Rep Γ d}

theorem of_full (f : Full ρ.1.range) (s : UnitaryMatrixGroup₂ d) (h : s.1.det = 1) : ∃ y ∈ connectedComponentOfOne Γ, ρ y = s := by
  obtain ⟨V, θ, z, rfl⟩ := ST.Larsen.exists_torus s h
  have ne : ((connectedComponentOfOne Γ).index : ℂ) ≠ 0 := by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨w, e⟩ := f (V * torus θ ((connectedComponentOfOne Γ).index : ℝ)⁻¹ * V⁻¹)
    (by rw [det_eq_prod_roots_charpoly, ST.roots_conj', ← det_eq_prod_roots_charpoly, det_torus z])
  refine ⟨_, Subgroup.pow_index_mem _ w, ?_⟩
  rw [map_pow, show ρ w = _ from e, conj_pow]
  congr 2
  apply Subtype.ext
  simp only [torus, SubmonoidClass.coe_pow, diagonal_pow]
  congr 1; funext a
  rw [Pi.pow_apply, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp

theorem trace_ne (hd : 0 < d) (f : Full ρ.1.range) (x : Γ) : ∃ y ∈ connectedComponent x, (ρ y).1.trace ≠ 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ρ x).1.det hd
  obtain ⟨s, e⟩ := ST.IsHaarEquidistributed.exists_special hd _ hz
  obtain ⟨y, m, k⟩ := of_full f ⟨s.1, s.2.1⟩ s.2.2
  have sc : Scalar (ρ (x * y⁻¹)).1 := ⟨z, by
    rw [map_mul, map_inv, k, ← s.2.1.2, ← Matrix.smul_mul, ← e]; rfl⟩
  refine ⟨x * y⁻¹, SatoTateComponents.mem_component.2 (by simpa using m), fun t => ?_⟩
  exact pow_ne_zero 2 (Nat.cast_ne_zero.2 hd.ne') (((ST.scalar_iff_traceNormSq_eq _).1 sc).symm.trans (by rw [traceNormSq, t, zero_mul]))

theorem finite_of_flat (f : Flat ρ) : Finite (ρ.1.range ⧸ center ρ.1.range) := by
  have : ((center ρ.1.range).comap ρ.1.rangeRestrict).FiniteIndex := Subgroup.finiteIndex_of_le (H := connectedComponentOfOne Γ) fun y m =>
    Subgroup.mem_center_iff.2 fun s => Subtype.ext <| Subtype.ext <| (f y m).elim fun c e => by
      show s.1.1 * (ρ y).1 = (ρ y).1 * s.1.1
      simp [e]
  have : (center ρ.1.range).FiniteIndex := ⟨Subgroup.index_comap_of_surjective _ ρ.1.rangeRestrict_surjective ▸ this.1⟩
  infer_instance

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ] in
theorem finite_range (i : Irr ρ) [Finite (ρ.1.range ⧸ center ρ.1.range)] : (Set.range fun x => ‖(ρ x).1.trace‖).Finite := by
  refine (Set.finite_range fun q : ρ.1.range ⧸ center ρ.1.range => ‖q.out.1.1.trace‖).subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (center ρ.1.range) ⟨ρ x, x, rfl⟩
  obtain ⟨z, k⟩ := ModelCorollaries.Statement.IsIrreducible.schur (ρ := ρ) i c.1.1.1 fun y => congr(($(Subgroup.mem_center_iff.1 c.2 ⟨ρ y, y, rfl⟩)).1.1).symm
  have n : ‖z‖ = 1 := ST.IsHaarEquidistributed.norm_root i.1 c.1.1 (by simp [k])
  exact ⟨_, (congr(‖($e).1.1.trace‖)).trans (show ‖((ρ x).1 * c.1.1.1).trace‖ = _ by simp [k, n])⟩

variable {K : Type} [Field K] [NumberField K] {g : Pl K → Γ} {a : Sys K} (eq : Equidistributed g) (h : ∀ᶠ v in cofinite, (ρ (g v)).1.charpoly.roots = a v)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ] in
theorem trace_conj (x y : Γ) : (ρ (x * y * x⁻¹)).1.trace = (ρ y).1.trace := by simp only [map_mul, map_inv, LFunctionPoles₂.trace_eq_sum, ST.roots_conj']

include eq h
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ] in
theorem mean_norm [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (F : ℝ → ℂ) (c : Continuous F) :
    HasMean (fun v => F ‖(a v).sum‖) (∫ x, F ‖(ρ x).1.trace‖ ∂μ) :=
  ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (eq.law μ _ (by fun_prop) fun x y => by rw [trace_conj]) (h.mono fun v e => by rw [LFunctionPoles₂.trace_eq_sum, e])

omit [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ] in
theorem irr (s : Simple a) : Irr ρ := by
  borelize Γ
  obtain ⟨μ, _, _⟩ := ST.exists_haar Γ
  have one := tendsto_nhds_unique (mean_norm eq h μ (fun t => t ^ 2) (by fun_prop)) s
  obtain ⟨m, _, k, -⟩ := SteinbergRankThree.Full.Input.exists_mean (ST.isChar_traceNormSq ρ)
  have e := ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ (ST.isChar_traceNormSq ρ).continuous k
  simp only [ST.traceNormSq_eq_norm_trace_sq, one] at e
  exact (SatoTateComponents.irr_iff_mean (Nat.pos_of_ne_zero (by rintro rfl; simp [Matrix.trace] at one))).2 (e ▸ k)

omit [TopologicalSpace.MetrizableSpace Γ] [GaussianFoundations.Lie.IsLie Γ] in
theorem flat (s : ¬Spread a) : Flat ρ := fun y m => by
  have s := Set.not_infinite.1 s
  have z := SatoTateComponents.eq_zero_of_equidistributed eq (F := fun x => (∏ c ∈ s.toFinset, (‖(ρ x).1.trace‖ - c) : ℝ)) (by fun_prop) (fun x y => by simp only [trace_conj])
    (h.mono fun v e => by rw [Finset.prod_eq_zero (s.mem_toFinset.2 ⟨v, rfl⟩) (by rw [LFunctionPoles₂.trace_eq_sum, e, sub_self]), Complex.ofReal_zero])
  have := isPreconnected_connectedComponent.constant_of_mapsTo s.isDiscrete (f := fun x => ‖(ρ x).1.trace‖) (by fun_prop)
    (fun x _ => by simpa [Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := ‖(ρ x).1.trace‖)] using Complex.ofReal_eq_zero.1 (z x)) m mem_connectedComponent
  rw [ST.scalar_iff_traceNormSq_eq, ST.traceNormSq_eq_norm_trace_sq, this]; simp

theorem tfae (i : Irr ρ) : (¬Spread a ↔ Flat ρ) ∧ (¬Spread a ↔ Finite (ρ.1.range ⧸ center ρ.1.range)) := by
  have k (_ : Finite (ρ.1.range ⧸ center ρ.1.range)) : ¬Spread a := Set.not_infinite.2 <| ((finite_range i).union (Set.Finite.image (fun v => ‖(a v).sum‖) h)).subset <| by
    rintro _ ⟨v, rfl⟩
    by_cases e : (ρ (g v)).1.charpoly.roots = a v
    exacts [.inl ⟨g v, by simp only [LFunctionPoles₂.trace_eq_sum, e]⟩, .inr ⟨v, e, rfl⟩]
  exact ⟨⟨flat eq h, k ∘ finite_of_flat⟩, finite_of_flat ∘ flat eq h, k⟩

theorem named (c : Compact) (gen : St_gen) (r : St_ratio) (t : St_three) (k : St_klein) (lac : SatoTateComponents.BurnsideZeros Γ) (l : SatoTateComponents.LacunaryIffNotLieIrreducible K) (s : Simple a) : SatoTateGroupProperties a ρ.1.range := by
  borelize Γ
  obtain ⟨μ, _, _⟩ := ST.exists_haar Γ
  have i := irr eq h s
  have l := l Γ g d ρ a eq i h
  obtain ⟨lie, pr, c⟩ := c Γ
  obtain ⟨W, -, keeps, exps, prim, -⟩ := lie d ρ i
  obtain ⟨fl, fin⟩ := tfae eq h i
  have one (n : ¬Lacunary a) (x) (q : Ratios (ρ x).1.charpoly.roots) := (gen d W _ exps).1 (r d W (prim (l.2 n)) (.inl ⟨_, keeps x, q⟩))
  have pr (p : d.Prime) (n : Lacunary a) (s : Spread a) := pr d ρ p i (l.1 · n) (fl.2 · s)
  refine ⟨⟨i.1, fun V st => i.2 V fun x => st ⟨ρ x, x, rfl⟩⟩, fin, ⟨fun f => ⟨l.1 ((lac d ρ i).2 (trace_ne i.1 f)), fun z => ?_⟩, fun ⟨n, f⟩ => ?_⟩,
    fun n ⟨_, ⟨x, e⟩, q⟩ => one n x (by rwa [← e] at q), pr, ?_, ?_⟩
  · obtain ⟨s, o, ne⟩ := exists_ratios i.1
    obtain ⟨x, rfl⟩ := f s o
    exact ne (SatoTateComponents.eq_zero_of_equidistributed eq (F := fun x => Ψ (ρ x).1.charpoly.roots) (continuous_Ψ.comp ρ.2) (fun x y => by simp only [map_mul, map_inv, ST.roots_conj'])
      ((h.and z).mono fun v e => by_contra fun n => e.2 ((Φ_ne _).1 (by rwa [e.1] at n))) x)
  · obtain ⟨v, q, e⟩ := (f.and_eventually h).exists
    exact one n _ (e ▸ q)
  · rintro rfl
    have tri {p q} (T : Tri μ ρ p q) : Triangle a p q := fun F c => T F c ▸ mean_norm eq h μ F c
    refine ⟨fun n => (gen _ W _ exps).1 (r _ W (prim (l.2 n)) (.inr (.inr rfl))), fun n s => tri (((c μ).2 ρ i).1 (pr Nat.prime_two n s)), fun s => ?_⟩
    obtain ⟨X, _, p, q, P, T⟩ := ((c μ).2 ρ i).2 (fl.1 s)
    exact ⟨p, q, k _ X p q P, tri T⟩
  · rintro rfl n
    exact (t W (prim (l.2 n))).imp (gen _ W _ exps).1 fun ⟨B, sym, o, sim⟩ =>
      ⟨B, sym, (gen _ W _ exps).2 B 1 (.inl rfl) (by rwa [one_smul]) o, by rintro _ ⟨x, rfl⟩; exact sim _ (keeps x)⟩

theorem form (c : Compact) (s : Simple a) {η : Γ → ℂ} (ch : Automorphic.IsChar 1 η) {ψ : Pl K → ℂ} (e : ∀ᶠ v in cofinite, η (g v) = ψ v)
    (dual : ∀ᶠ v in cofinite, (a v).sum = conj (a v).sum * ψ v) : ∃ (B : UnitaryMatrixGroup₂ d) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ B.1ᵀ = ε • B.1 ∧ (∀ x, (ρ x).1ᵀ * B.1 * (ρ x).1 = η x • B.1) ∧
      HasMean (fun v => FunctorialLifts₂.ps 2 (a v) / ψ v) ε ∧ (3 ≤ d → Spread a → HasMean (fun v => (‖(a v).sum‖ : ℂ) ^ 4) 3 → Holds ρ.1.range B ε) := by
  borelize Γ
  obtain ⟨μ, _, _⟩ := ST.exists_haar Γ
  have i := irr eq h s
  obtain ⟨cη, n, m⟩ := Automorphic.isChar_one_iff.1 ch
  have cl x y : η (x * y * x⁻¹) = η y := by rw [m, mul_comm, ← m, inv_mul_cancel_left]
  obtain ⟨B, ε, sg, sym, sim, I, H⟩ := ((c Γ).2.2 μ).1 d ρ η i ch fun x => sub_eq_zero.1 <|
    SatoTateComponents.eq_zero_of_equidistributed eq (F := fun x => (ρ x).1.trace - conj (ρ x).1.trace * η x) (by fun_prop) (fun x y => by simp only [trace_conj, cl])
      (by filter_upwards [h, e, dual] with v h e k; rw [LFunctionPoles₂.trace_eq_sum, h, e, ← k, sub_self]) x
  refine ⟨B, ε, sg, sym, sim, I ▸ ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (eq.law μ _ (.div (by fun_prop) cη fun x => norm_ne_zero_iff.1 (by simp [n])) fun x y => ?_) ?_,
    fun three sp four => H three ((tfae eq h i).1.2 · sp) ?_⟩
  · rw [conj_pow, trace_conj, cl]
  · filter_upwards [h, e] with v h e
    rw [e, ← h, map_pow, ← uni_pow]; rfl
  · simpa only [ST.traceNormSq_eq_norm_trace_sq, ← pow_mul] using tendsto_nhds_unique (mean_norm eq h μ (fun t => t ^ 4) (by fun_prop)) four
omit eq h

variable {J : Type} [Fintype J] {n : J → ℕ} {α : J → Sys K} (G : Subgroup (UnitaryGroupProduct₂ n)) (i : J)
def pr : Rep G (n i) := ⟨(Pi.evalMonoidHom _ i).comp G.subtype, (continuous_apply i).comp continuous_subtype_val⟩
omit [Fintype J] in
theorem range_proj₂ : (pr G i).1.range = G.map (Pi.evalMonoidHom _ i) := (MonoidHom.range_comp ..).trans (by rw [G.range_subtype])

variable {G i} in
theorem irreducible_proj_and_lieIrreducible_iff (l : SatoTateComponents.LacunaryIffNotLieIrreducible K) (law : LawIn n α G) (s : Simple (α i)) : Irr (pr G i) ∧ (LieIrr (pr G i) ↔ ¬Lacunary (α i)) :=
  have ⟨_, g, h, eq⟩ := law
  have k := irr (ρ := pr G i) eq (h.mono fun _ e => e i) s
  ⟨k, l G g _ _ _ eq k (h.mono fun _ e => e i)⟩
end groups

open groups in
theorem groups_of (c : Compact) (g : St_gen) (r : St_ratio) (t : St_three) (k : St_klein) (lac : SatoTateComponents.ForLie fun Γ _ _ _ => SatoTateComponents.BurnsideZeros Γ)
    (K : Type) [Field K] [NumberField K] (l : SatoTateComponents.LacunaryIffNotLieIrreducible K) : Groups K := by
  rintro J _ n α G i ⟨_, γ, h, eq⟩ s
  have hi : ∀ᶠ v in cofinite, (pr G i (γ v)).1.charpoly.roots = α i v := h.mono fun _ e => e i
  rw [← range_proj₂]
  refine ⟨named eq hi c g r t k (lac G) l s, fun m dual => ?_⟩
  have one (x : G) j : ‖(x.1 j).1.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary (x.1 j).2)
  obtain ⟨B, ε, sg, sym, sim, H⟩ := form eq hi c s (η := fun x => ∏ j, (x.1 j).1.det ^ m j) (Automorphic.isChar_one_iff.2
    ⟨continuous_finsetProd _ fun j _ => .zpow₀ (continuous_subtype_val.comp (pr G j).2).matrix_det _ fun x => .inl (norm_ne_zero_iff.1 ((one x j).trans_ne one_ne_zero)), fun x => by simp [one],
      fun x y => by simp [mul_zpow, Finset.prod_mul_distrib]⟩) (h.mono fun v e => by simp only [det_eq_prod_roots_charpoly, e]) dual
  exact ⟨B, ε, sg, sym, fun x hx => sim ⟨x, hx⟩, H⟩

end GeneralLinearForms.Link.SatoTateGroupIdentification
