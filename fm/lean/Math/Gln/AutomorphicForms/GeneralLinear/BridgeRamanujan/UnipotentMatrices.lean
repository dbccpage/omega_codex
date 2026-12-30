import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open NumberField Filter Topology RamanujanSelberg RamanujanBound.Statement Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.CuspFormComparisonForward

section
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
def nil (k : ℕ) (x : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R := of fun i j => if i < k ∧ k ≤ j then x i j else 0
theorem val_eq (k : ℕ) (x : Fin n → Fin n → R) : (unipotent k x).val = 1 + nil k x := rfl
theorem nil_mul (k : ℕ) (x y : Fin n → Fin n → R) : nil k x * nil k y = 0 := by
  ext i j
  refine mul_apply.trans (Finset.sum_eq_zero fun l _ => ?_)
  rcases lt_or_ge l.1 k with h | h <;> simp [nil, h, not_le.2, not_lt.2]
theorem uni_add (k : ℕ) (x y : Fin n → Fin n → R) : unipotent k (fun a b => x a b + y a b) = unipotent k x * unipotent k y := by
  refine Units.ext ?_
  have : nil k (fun a b => x a b + y a b) = nil k x + nil k y := by
    ext i j; simp only [nil, of_apply, Matrix.add_apply]; split_ifs <;> simp
  rw [Units.val_mul, val_eq, val_eq, val_eq, this, add_mul, mul_add, mul_add, nil_mul]
  simp only [one_mul, mul_one, add_zero]; abel
theorem uni_map (f : R →+* S) (k : ℕ) (x : Fin n → Fin n → R) : unipotent k (fun a b => f (x a b)) = GeneralLinearGroup.map f (unipotent k x) := by
  refine Units.ext ?_
  ext i j
  show (1 + nil k fun a b => f (x a b)) i j = f ((1 + nil k x) i j)
  simp only [nil, of_apply, Matrix.add_apply, one_apply, map_add]
  split_ifs <;> simp
theorem uni_cont [TopologicalSpace R] [IsTopologicalRing R] (k : ℕ) : Continuous (unipotent (n := n) (R := R) k) := by
  have cb : Continuous fun y : Fin n → Fin n → R => nil k y := continuous_matrix fun a b => by
    simp only [nil, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add cb, continuous_const.sub cb⟩
theorem uni_uni (k : ℕ) (x : Fin n → Fin n → R) : Uni k (unipotent k x).val := fun a b => by
  by_cases h : a.val < k ∧ k ≤ b.val
  · exact .inl h
  · refine .inr ?_
    show (1 + nil k x) a b = (1 : Matrix _ _ R) a b
    simp only [nil, of_apply, Matrix.add_apply, if_neg h, add_zero]
theorem uni_eq {k : ℕ} {u : Mat n R} (h : Uni k u) : (unipotent k u).val = u := by
  funext a b
  show (1 + nil k u) a b = _
  simp only [nil, of_apply, Matrix.add_apply]
  split_ifs with c
  · rw [one_apply_ne (by rintro rfl; omega), zero_add]
  · exact (add_zero _).trans ((h a b).resolve_left c).symm
theorem mul_mul_val (u y g : GL (Fin n) R) : mul (mul u.val y.val) g.val = (u * y * g).val :=
  (mul_eq _ _).trans (congrArg (· * g.val) (mul_eq u.val y.val))
end

variable {E : Type} [Field E] [NumberField E] {n : ℕ}
def cl (x : Fin n → Fin n → Ad E) : Fin n → Fin n → AdeleClass E := fun a b => QuotientAddGroup.mk (x a b)
theorem cl_out (x : Fin n → Fin n → AdeleClass E) : cl (fun a b => (x a b).out) = x := by
  funext a b; exact (x a b).out_eq
theorem cl_add (x y : Fin n → Fin n → Ad E) : cl (fun a b => x a b + y a b) = cl x + cl y := rfl
def ct (φ : G E n → ℂ) (k : ℕ) (g : G E n) (x : Fin n → Fin n → AdeleClass E) : ℂ := φ (unipotent k (fun i j => (x i j).out) * g)
def Left (φ : G E n → ℂ) : Prop := ∀ (γ : GL (Fin n) E) g, φ (GeneralLinearGroup.map (algebraMap E (Ad E)) γ * g) = φ g
theorem ct_cl_eq_apply_unipotent_mul {φ : G E n → ℂ} (h : Left φ) (k : ℕ) (g : G E n) (x : Fin n → Fin n → Ad E) : ct φ k g (cl x) = φ (unipotent k x * g) := by
  have (y : Ad E) : ∃ a : E, (QuotientAddGroup.mk y : AdeleClass E).out = algebraMap E _ a + y :=
    let ⟨⟨_, a, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 E) E) y; ⟨a, h.trans (add_comm ..)⟩
  choose c hc using this
  rw [← h (unipotent k fun a b => c (x a b)), ← mul_assoc, ← uni_map, ← uni_add]
  exact congrArg (fun u => φ (unipotent k u * g)) (funext fun a => funext fun b => hc _)
theorem ct_cl_add_cl {φ : G E n → ℂ} (h : Left φ) (k : ℕ) (g : G E n) (x y : Fin n → Fin n → Ad E) :
    ct φ k g (cl x + cl y) = φ (unipotent k x * unipotent k y * g) := by
  rw [← cl_add, ct_cl_eq_apply_unipotent_mul h, uni_add]
theorem continuous_ct {φ : G E n → ℂ} (h : Left φ) (hc : Continuous φ) (k : ℕ) (g : G E n) : Continuous (ct φ k g) := by
  have q := IsOpenQuotientMap.piMap fun _ : Fin n => IsOpenQuotientMap.piMap fun _ : Fin n =>
    QuotientAddGroup.isOpenQuotientMap_mk (N := AdeleRing.principalSubgroup (𝓞 E) E)
  exact q.continuous_comp_iff.1 ((hc.comp ((uni_cont k).mul continuous_const)).congr fun x => (ct_cl_eq_apply_unipotent_mul h k g x).symm)
theorem cpt (bx : AdelicAnalysis.St_box) (sa : AdelicAnalysis.St_sa) (E : Type) [Field E] [NumberField E] : CompactSpace (AdeleClass E) := by
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 E) E)
  have z (a : E) : π (algebraMap E _ a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
  obtain ⟨h1, -, ⟨R, hR⟩, -⟩ := sa E
  refine ⟨((bx E R).image (f := π) QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨a, ha, -⟩ := h1 x
  exact ⟨_, hR ha, by rw [map_add, z, zero_add]⟩

section
variable {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
theorem int_zero (μ : Measure Q) [μ.IsAddHaarMeasure] {F : Q → ℂ} (hF : Continuous F)
    (h : ∀ ε > 0, ∃ (r : ℕ) (c : Fin r → ℂ) (x : Fin r → Q), ∑ i, c i = 1 ∧ ∀ y, ‖∑ i, c i * F (x i + y)‖ ≤ ε) : ∫ y, F y ∂μ = 0 := by
  have key (ε : ℝ) (hε : 0 < ε) : ‖∫ y, F y ∂μ‖ ≤ ε * μ.real Set.univ := by
    obtain ⟨r, c, x, h1, h2⟩ := h ε hε
    have : ∫ y, ∑ i, c i * F (x i + y) ∂μ = ∫ y, F y ∂μ := by
      rw [integral_finset_sum]
      · simp only [integral_const_mul, integral_add_left_eq_self]
        rw [← Finset.sum_mul, h1, one_mul]
      · exact fun i _ => (continuous_const.mul (hF.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← this]
    exact norm_integral_le_of_norm_le_const (.of_forall h2)
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have p : 0 < μ.real Set.univ + 1 := by positivity
  refine (key (ε / (μ.real Set.univ + 1)) (by positivity)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ p]
  nlinarith
end

end GeneralLinearForms.RamanujanBridge.CuspFormComparisonForward
