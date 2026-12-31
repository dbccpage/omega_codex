import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.OneRoot.RootElements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRootIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool} {θ : ℤ} {ε : ℂ} {χ : Fin n → ℂ} {α : RadicalRoot d n}
  {F : SpinorGL (kv v) n → ℂ}

theorem F_nn (hrot : St_rot) (hwall : St_wall) (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F) (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser _ n d) (x : kv v) :
    F (nn (Pi.single α x) * g) = F g := by
  rw [((hrot (kv v) n d).nn α x).1]
  exact hC.inv g hg _ _ _ ((hwall n d).2.2.2.1 α).2.2.2.1

theorem F_tor (hmu : LocalHaarMeasureProperties) (hχ : ∀ i, χ i ≠ 0) {τ : ℤ} (hC : ChamberTransformationLaws d θ ε χ τ F) (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser _ n d) (c : (kv v)ˣ) :
    F (tor α c * g) = (ε ^ 2 / (χ α.1.1 * χ α.1.2)) ^ od c.val * F g := by
  unfold tor
  rw [hC.tor g hg]
  congr 1
  have h1 : ∏ i, χ i ^ od ((if i = α.1.1 then c⁻¹ else 1) * if i = α.1.2 then c⁻¹ else 1 : (kv v)ˣ).val =
      χ α.1.1 ^ (-od c.val) * χ α.1.2 ^ (-od c.val) := by
    rw [← prod_one χ α.1.1 (fun l => if l = α.1.1 then -od c.val else 0) _ (fun _ => rfl),
      ← prod_one χ α.1.2 (fun l => if l = α.1.2 then -od c.val else 0) _ (fun _ => rfl), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [order_mul_of_haar hmu, od_ite_one_eq_ite hmu, od_ite_one_eq_ite hmu, order_inv_of_haar hmu, zpow_add₀ (hχ l)]
  rw [h1, div_zpow, mul_zpow, _root_.zpow_neg, _root_.zpow_neg, _root_.zpow_mul, zpow_ofNat, div_eq_mul_inv, mul_inv]

theorem F_big (hN : UnipotentElementProperties (kv v) n d) (hrot : St_rot) (hwall : St_wall) (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F) (g : SpinorGL (kv v) n)
    (hg : g ∈ SpinorNormaliser _ n d) (y : (kv v)ˣ) (hK : Kv θ 0 (g⁻¹ * nn (Pi.single α (-sg α (y⁻¹).val)) * g)) :
    F (nb (Pi.single α y.val) * g) = F (mm α y * g) := by
  have hn := (hN.mem (Pi.single α (-sg α (y⁻¹).val))).1
  rw [oppositeUnipotent_single_eq_bruhat hN, mul_assoc, mul_assoc, F_nn hrot hwall hC _ (mul_mem (rootWeylElement_mem hN α y) (mul_mem hn hg))]
  have e : nn (Pi.single α (-sg α (y⁻¹).val)) * g = g * (g⁻¹ * nn (Pi.single α (-sg α (y⁻¹).val)) * g) := by group
  rw [e, ← mul_assoc, hC.rt _ (mul_mem (rootWeylElement_mem hN α y) hg) _ (mul_mem (mul_mem (inv_mem hg) hn) hg) 0 hK, zpow_zero, one_mul]

theorem apply_rootWeylElement_mul_scale (hN : UnipotentElementProperties (kv v) n d) (hmu : LocalHaarMeasureProperties) (hrot : St_rot) (hχ : ∀ i, χ i ≠ 0) {τ : ℤ} (hC : ChamberTransformationLaws d θ ε χ τ F) (g : SpinorGL (kv v) n)
    (hg : g ∈ SpinorNormaliser _ n d) (c y : (kv v)ˣ) :
    F (mm α (c * y) * g) = (ε ^ 2 / (χ α.1.1 * χ α.1.2)) ^ od c.val * F (mm α y * g) := by
  rw [(hrot (kv v) n d).mm α c y, mul_assoc, F_tor hmu hχ hC _ (mul_mem (rootWeylElement_mem hN α y) hg)]

theorem ps_down (hwall : St_wall) (a : Fin n × Bool) (b : Option (Fin n × Bool)) (h : IsPositiveRoot d (wall α) a b) : IsPositiveRoot d (wall α - 1) a b := by
  rcases (hwall n d).2.1 (wall α - 1) (wall α) a b (by omega) h with h | ⟨β, h1, h2, -⟩
  · exact h
  · obtain ⟨r, hr⟩ := ((hwall n d).2.2.2.1 α).2.2.1
    obtain ⟨s, hs⟩ := ((hwall n d).2.2.2.1 β).2.2.1
    omega

theorem mem_Gs_and_invariant_of_mem_closure (hrot : St_rot) (hwall : St_wall) (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F) (h : SpinorGL (kv v) n)
    (hh : h ∈ Submonoid.closure {g : SpinorGL (kv v) n | ∃ a' b' y', IsPositiveRoot d (wall α) a' b' ∧ g = ro a' b' y'}) :
    h ∈ SpinorNormaliser _ n d ∧ ∀ g ∈ SpinorNormaliser _ n d, F (h * g) = F g := by
  induction hh using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, y, hP, rfl⟩ := hx
    exact ⟨((hrot (kv v) n d).val a b y hP.1).2, fun g hg => hC.inv g hg a b y (ps_down hwall a b hP)⟩
  | one => exact ⟨one_mem _, fun g _ => by rw [one_mul]⟩
  | mul x y _ _ hx hy =>
    exact ⟨mul_mem hx.1 hy.1, fun g hg => by rw [mul_assoc, hx.2 _ (mul_mem hy.1 hg), hy.2 g hg]⟩

theorem F_wall (hN : UnipotentElementProperties (kv v) n d) (hrot : St_rot) (hwall : St_wall) (hcomm : St_comm) (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F) (g : SpinorGL (kv v) n)
    (hg : g ∈ SpinorNormaliser _ n d) (a : Fin n × Bool) (b : Option (Fin n × Bool)) (y x : kv v) (hP : IsPositiveRoot d (wall α) a b) :
    F (nb (Pi.single α x) * (ro a b y * g)) = F (nb (Pi.single α x) * g) := by
  have h := mem_Gs_and_invariant_of_mem_closure hrot hwall hC _ (hcomm (kv v) n d α x a b y hP)
  rw [← h.2 _ (mul_mem (hN.mem _).2 hg)]
  congr 1
  group

theorem exists_ro_eq_nb_single (hrot : St_rot) (hwall : St_wall) (a : Fin n × Bool) (b : Option (Fin n × Bool)) (y : kv v) (hP : IsPositiveRoot d (wall α + 1) a b)
    (hP' : ¬ IsPositiveRoot d (wall α) a b) : ∃ y', ro a b y = nb (Pi.single α y' : RadicalRoot d n → kv v) := by
  rcases (hwall n d).2.1 (wall α) (wall α + 1) a b (by omega) hP with h | ⟨β, h1, h2, h3, h4⟩
  · exact absurd h hP'
  · have hβ : β = α := (hwall n d).1 (by omega)
    subst hβ
    obtain ⟨a1, a2⟩ := a
    simp only at h3 h4
    subst h3
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨sg β y, by rw [((hrot (kv v) n d).nn β _).2, rootSign_rootSign]⟩
    · have hne : β.1.1 ≠ β.1.2 := hP.1
      refine ⟨sg β (-y), ?_⟩
      rw [((hrot (kv v) n d).nn β _).2, rootSign_rootSign, if_neg hne, (hrot (kv v) n d).swap _ _ _ hne]

end GeneralLinearForms.Proofs₂.OneRootIntegration
