import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc MumfordTateTateForms.LU
open MumfordTateTateForms (slotwiseTensorAction ee)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
namespace DegreeOnePointIndex
variable (X : Tow Φ K N) (z : Φ.T)
def evalAtNode : X.S →+* ℂ := (Pi.evalRingHom _ z).comp X.S.subtype
theorem dz0 (m i) : dz Φ N m i 0 = fun τ : Φ.T => Φ.Y N m i τ := funext fun τ => by simp [dz, MumfordTateTateForms.taylorCoeff_zero₄, Y]
theorem zeta_pow₂ [NeZero N] : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ N = 1 := Subtype.ext (funext fun _ => exp_one_div_pow_eq_one (NeZero.ne N))
theorem rel [NeZero N] {F : Type} [Field F] [CharZero F] (ψ : X.S →+* F) (s : X.G) (m m' : Fin (g + g) → ℤ) :
    (∃ c, ∀ i, ψ (s.1 ⟨_, X.fibreDerivative_mem m i 0⟩) = c * ψ ⟨_, X.fibreDerivative_mem m' i 0⟩) ↔ (fun i => (m' i : ZMod N)) = X.r s *ᵥ (fun i => (m i : ZMod N)) := by
  have hz : ψ ⟨_, X.rootOfUnity_mem₃⟩ ≠ 0 := ((IsUnit.of_pow_eq_one (zeta_pow₂ X) (NeZero.ne N)).map ψ).ne_zero
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => let ⟨e, he⟩ := X.law s m m' h; ⟨_, fun i => by rw [he, map_mul]⟩⟩
  have h : (fun i => ((((X.r s *ᵥ fun i => (m i : ZMod N)) i).val : ℤ) : ZMod N)) = X.r s *ᵥ fun i => (m i : ZMod N) := funext fun i => by simp
  obtain ⟨e, he⟩ := X.law s m _ h
  rw [← h]
  exact funext fun i => (((X.sep F ψ).2.2 _).2 m' (c / ψ ⟨_, X.rootOfUnity_mem₃⟩ ^ e) (fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hz), ← hc, he, map_mul, map_pow, mul_comm]) i).symm
theorem ex_dec (h : Std Φ K l) (hz : Φ.fld z ≤ K) (τ : ℂ ≃ₐ[K] ℂ) : ∃ s : X.G, ∀ f : X.S, τ (f.1 z) = (s.1 f).1 z :=
  let ⟨s, m, e⟩ := (X.sep ℂ (evalAtNode X z)).2.1 ((τ : ℂ →+* ℂ).comp (evalAtNode X z)) fun _ hf => τ.commutes ⟨_, regular_apply_mem_field h z hz hf⟩
  ⟨⟨s, m⟩, e⟩
theorem natCast_zmod_eq_of_root_of_unity_pow_eq [NeZero N] {a b : ℕ} (e : ee (1 / N) ^ a = ee (1 / N) ^ b) : (a : ZMod N) = b := by
  have p := isPrimitiveRoot_exp_one_div (NeZero.ne N)
  rw [ZMod.natCast_eq_natCast_iff', ← p.pow_inj (Nat.mod_lt a (NeZero.pos N)) (Nat.mod_lt b (NeZero.pos N))]
  rwa [← pow_eq_pow_mod _ p.pow_eq_one, ← pow_eq_pow_mod _ p.pow_eq_one]
theorem lim [Fact l.Prime] {F : Type} [Field F] (u v : Fn n → F) (A : ∀ ν, Mx g (ZMod (l ^ ν))) (hA : ∀ ν (m m' : Fin (g + g) → ℤ),
    (∃ c, ∀ i, u (Φ.Y (l ^ ν) m i) = c * v (Φ.Y (l ^ ν) m' i)) ↔ (fun i => (m' i : ZMod (l ^ ν))) = A ν *ᵥ (fun i => (m i : ZMod (l ^ ν)))) :
    ∃ γ : Mx g ℤ_[l], ∀ ν, γ.map (PadicInt.toZModPow ν) = A ν := by
  have l0 := (Fact.out : l.Prime).ne_zero
  have hN : ∀ ν, NeZero (l ^ ν) := fun ν => ⟨pow_ne_zero _ l0⟩
  choose γ hγ using fun i j => zmod_lim (fun ν => A ν i j) fun ν => by
    have h2 := (hA (ν + 1) (fun k => (l : ℤ) * if k = j then 1 else 0) fun k => (l : ℤ) * (A (ν + 1) k j).val).2 (funext fun k => by
      simp [Matrix.mulVec, dotProduct, mul_comm])
    simp only [torsionThetaValue_pow_succ_mul l0] at h2
    have h3 := congr_fun ((hA ν _ _).1 h2) i
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]
    simpa [Matrix.mulVec, dotProduct, Int.cast_ite] using h3
  exact ⟨.of γ, fun ν => Matrix.ext fun i j => hγ i j ν⟩
end DegreeOnePointIndex
open DegreeOnePointIndex
theorem decomposition_group_keeps_class : DecompositionGroupKeepsClass := fun K₀ n g l hl Φ K a b c d ν X z => by
  have h : Std Φ K l := ⟨a, b, c⟩
  have l0 := hl.out.ne_zero
  have hN : ∀ ν, NeZero (l ^ ν) := fun ν => ⟨pow_ne_zero _ l0⟩
  refine ⟨fun δ e cl s ⟨τ, hs⟩ => ?_, fun p _ io y γ gd nr v sd => ?_⟩
  · have R : ∀ ν (X : Tow Φ K (l ^ ν)) (s : X.G), (∀ f : X.S, τ (f.1 z) = (s.1 f).1 z) → (∀ m m', (∃ c, ∀ i, τ (Φ.Y (l ^ ν) m i z) = c * Φ.Y (l ^ ν) m' i z) ↔
        (fun i => (m' i : ZMod (l ^ ν))) = X.r s *ᵥ (fun i => (m i : ZMod (l ^ ν)))) ∧ τ (ee (1 / (l ^ ν : ℕ))) = ee (1 / (l ^ ν : ℕ)) ^ (X.χ s).val := fun ν X s hs =>
      ⟨fun m m' => by
        rw [← rel X (evalAtNode X z)]
        refine exists_congr fun c => forall_congr' fun i => ?_
        rw [show evalAtNode X z (s.1 _) = _ from (hs _).symm]
        simp only [evalAtNode, RingHom.comp_apply, Subring.subtype_apply, Pi.evalRingHom_apply, dz0], (hs ⟨_, X.rootOfUnity_mem₃⟩).trans (by rw [X.character_rootOfUnity]; rfl)⟩
    obtain ⟨T⟩ : Nonempty (∀ ν, Tow Φ K (l ^ ν)) := ⟨fun ν => (a.cover K b c ν).some⟩
    choose t ht using fun ν => ex_dec (T ν) z h cl.2.1 τ
    obtain ⟨γ, hγ⟩ := DegreeOnePointIndex.lim (Φ := Φ) (l := l) (fun F => τ (F z)) (fun F => F z) (fun ν => (T ν).r (t ν)) fun ν => (R ν _ _ (ht ν)).1
    obtain ⟨u, hu⟩ := zmod_lim (fun ν => (T ν).χ (t ν)) fun ν => by
      have e : ee (1 / (l ^ (ν + 1) : ℕ)) ^ l = ee (1 / (l ^ ν : ℕ)) := by
        have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 l0
        unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; rw [pow_succ]; field_simp
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, ← ZMod.natCast_zmod_val ((T ν).χ (t ν))]
      exact natCast_zmod_eq_of_root_of_unity_pow_eq (by rw [← (R ν _ _ (ht ν)).2, ← e, map_pow τ, (R (ν + 1) (T (ν + 1)) _ (ht (ν + 1))).2, pow_right_comm])
    have := cl.2.2.2 τ γ u (fun a m m' e => by
      rw [hγ] at e
      have := ((R a (T a) (t a) (ht a)).1 m m').2 e
      exact this) (Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun a => by
      have := congrFun₂ ((T a).r_E (t a)) i j
      rw [← hγ, ← hu] at this
      simpa [Matrix.mul_apply] using this)
    have e₁ : X.r s = γ.map (PadicInt.toZModPow ν) := (zmod_matrix_eq_of_mulVec_imp _ _ fun m m' e => ((R ν _ _ (ht ν)).1 m m').1 (((R ν X s hs).1 m m').2 e)).trans (hγ ν).symm
    have e₂ : X.χ s = PadicInt.toZModPow ν u := by
      rw [hu, ← ZMod.natCast_zmod_val (X.χ s), natCast_zmod_eq_of_root_of_unity_pow_eq ((R ν X s hs).2.symm.trans (R ν _ _ (ht ν)).2), ZMod.natCast_zmod_val]
    funext t'
    have := congrArg (PadicInt.toZModPow ν) (congrFun this t')
    rw [e₁, e₂]
    simpa [Raw.act, slotwiseTensorAction, one_apply, Finset.prod_ite_zero, ← funext_iff] using this
  · obtain ⟨ψ, hψ⟩ := val_hom h X io y.2 gd nr
    obtain ⟨s, m, e⟩ := (X.sep _ (io.comp (evalAtNode X z))).2.1 ψ fun f hf => (hψ f).1.trans (v _ hf)
    refine ⟨⟨s, m⟩, (zmod_matrix_eq_of_mulVec_imp _ _ fun m m' q => (rel X (io.comp (evalAtNode X z)) _ m m').1 ((sd ν m m' q).imp fun c q i => ?_)).symm, ?_, fun f => (hψ f).1.symm.trans (e f)⟩
    · rw [← e, (hψ _).1, val_Y a io y.2, q]; simp [evalAtNode, dz0]
    · have := (val_cst a io y.2 _ _).symm.trans ((hψ ⟨_, X.rootOfUnity_mem₃⟩).1.symm.trans (e _))
      rw [X.character_rootOfUnity ⟨s, m⟩] at this
      rw [← ZMod.natCast_zmod_val (X.χ _), ← natCast_zmod_eq_of_root_of_unity_pow_eq ((pow_one _).trans (io.injective this)), Nat.cast_one]

namespace DegreeOnePointIndex
variable (X : Tow Φ K N) (z : Φ.T)
theorem dual : ∃ (k : ℕ) (c : X.S →₀ X.S), ∀ σ : X.G, (c.sum fun y x => x * σ.1 y) = if σ = 1 then 2 ^ k else 0 := by
  obtain ⟨k, s, e⟩ := X.exists_dual
  refine ⟨k, ∑ x ∈ s, .single x.2 x.1, fun σ => ?_⟩
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  convert e σ using 2
  exact Finsupp.sum_single_index (zero_mul _)
theorem co_ser (σ : X.G) (f : X.S) (β) : coeff β (Φ.ser z (ext Φ (σ.1 f))) = (σ.1 (X.D β f)).1 z / fac β := by
  rw [Tow.D, X.comm, dy, fac, mul_div_cancel_left₀]; exact Nat.cast_ne_zero.2 (by positivity)
theorem inv_K (h : Std Φ K l) (hz : Φ.fld z ≤ K) (a : X.G → PS n K) (i : IsInvariantOnSheets X z a) (f : X.S) :
    ∃ F : PS n K, F.map (algebraMap K ℂ) = ∑ σ, (a σ).map (algebraMap K ℂ) * Φ.ser z (ext Φ (σ.1 f)) := by
  have := h.3
  have : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  choose F hF using fun β => MumfordTateTateForms.fixed_mem (F := K) (x := coeff β (∑ σ, (a σ).map (algebraMap K ℂ) * Φ.ser z (ext Φ (σ.1 f)))) fun τ => by
    obtain ⟨s, hs⟩ := ex_dec X z h hz τ
    change (τ : ℂ →+* ℂ) _ = _
    rw [← MvPowerSeries.coeff_map, map_sum (MvPowerSeries.map _), ← Equiv.sum_comp (Equiv.mulLeft (G := X.G) s) fun σ : X.G => (a σ).map (algebraMap K ℂ) * Φ.ser z (ext Φ (σ.1 f))]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => (map_mul ..).trans (congrArg₂ _ (MvPowerSeries.ext fun β => ?_) (MvPowerSeries.ext fun β => ?_)))
    · rw [Equiv.coe_mulLeft, i s ⟨τ, hs⟩]; exact τ.commutes _
    · rw [MvPowerSeries.coeff_map, co_ser, co_ser, map_div₀, map_natCast]; exact congrArg (· / _) (hs _)
  exact ⟨F, MvPowerSeries.ext hF⟩
end DegreeOnePointIndex
theorem invariant_sheet_idempotents_of_node (H : NodeJetsExist) : InvariantSheetIdempotents := fun K₀ n g l hl Φ K a b c d z hz => by
  have h : Std Φ K l := ⟨a, b, c⟩
  obtain ⟨D⟩ := H K₀ n g l Φ K a b c d z hz
  refine ⟨2 * D.N, by have := D.two; omega, fun N X χ i => ?_⟩
  have k : ∀ f : X.S, ∃ F : PS n K, F.map (algebraMap K ℂ) = ∑ σ with χ σ, Φ.ser z (ext Φ (σ.1 f)) := fun f =>
    (inv_K X z h hz (fun σ => if χ σ then 1 else 0) (fun s m σ => by simp only [i s m σ]) f).imp fun F e => by
      rw [e, Finset.sum_filter]; exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
  refine ⟨k, ?_⟩
  obtain ⟨w, c, hc⟩ := dual X
  choose s hs using fun f : X.S => sz_int h (X.int f f.2)
  let S := c.support.sup s + w
  have m : ∀ y ∈ c.support, cst Φ ((D.N : ℂ) ^ S * ∑ ρ with χ ρ, evalAtNode X z (ρ.1 y)) ∈ RegK Φ K := fun y hy => pol_le (cst_pol (mem_localizedIntegers_one_iff.2 ⟨mul_mem (pow_mem (natCast_mem _ _) _) (by
      obtain ⟨F, e⟩ := k y
      have := congrArg MvPowerSeries.constantCoeff e
      simp only [map_sum, ser_const a, MvPowerSeries.constantCoeff_map] at this
      exact (show _ = ∑ ρ with χ ρ, evalAtNode X z (ρ.1 y) from this) ▸ Subtype.prop _), by
    obtain ⟨t, e⟩ := Nat.exists_eq_add_of_le' ((Finset.le_sup (f := s) hy).trans (Nat.le_add_right _ w))
    rw [show S = _ from e, pow_add, mul_assoc, Finset.mul_sum]
    exact ((isIntegral_int_natCast_complex _).pow _).mul (.sum _ fun ρ _ => (D.sz _ X _ _ ((hs y N X y.2).smul h ρ)).1)⟩))
  suffices ∃ f : X.S, ∀ σ : X.G, (σ.1 f).1 z = if χ σ then (D.N : ℂ) ^ S * 2 ^ w else 0 from
    this.elim fun f e => ⟨S, (2 ^ c.support.sup s : ℕ) * f, fun σ => by
      rw [map_mul, map_natCast]
      refine (congrArg (((2 ^ c.support.sup s : ℕ) : ℂ) * ·) (e σ)).trans ?_
      split_ifs
      exacts [by simp only [S]; push_cast; ring, mul_zero _]⟩
  refine ⟨∑ y ∈ c.support.attach, ⟨_, X.le (m y y.2)⟩ * c y, fun σ => ?_⟩
  have e : ∀ ρ : X.G, ∑ y ∈ c.support, evalAtNode X z (ρ.1 y) * evalAtNode X z (σ.1 (c y)) = if ρ = σ then 2 ^ w else 0 := fun ρ => by
    have := congrArg (fun f => evalAtNode X z (σ.1 f)) (hc (σ⁻¹ * ρ))
    simp only [Finsupp.sum, map_sum, map_mul, inv_mul_eq_one, apply_ite σ.1, apply_ite (evalAtNode X z), map_pow, map_ofNat, map_zero, eq_comm (a := σ)] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_comm, show σ.1 ((σ⁻¹ * ρ).1 y) = ρ.1 y from σ.1.apply_symm_apply _]
  change evalAtNode X z _ = _
  rw [map_sum, map_sum]
  refine ((Finset.sum_congr rfl fun y _ => by rw [map_mul σ.1, (X.fixed ⟨_, X.le (m y y.2)⟩).2 (m y y.2) _ σ.2]; rfl).trans
    (Finset.sum_attach c.support fun y => ((D.N : ℂ) ^ S * ∑ ρ with χ ρ, evalAtNode X z (ρ.1 y)) * evalAtNode X z (σ.1 (c y)))).trans ?_
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [e]

end TranscendenceDegreeOne.E
