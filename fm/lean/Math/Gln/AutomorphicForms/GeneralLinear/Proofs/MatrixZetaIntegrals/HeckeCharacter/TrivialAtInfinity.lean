import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.IdeleFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DeepCharacters GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter

variable {k : Type} [Field k] [NumberField k]

abbrev iot : kˣ →* (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom

theorem nb (hc : AdelicGLComponentProperties k 1) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (r : ℕ) (hr : 0 < r) (hp : χ ^ r = 1) :
    ∃ ε M, 0 < ε ∧ IsModulus₂ Set.univ M ∧ ∀ y : G k 1, Near Set.univ ε M y → ph χ y = 1 := by
  have hcont : Continuous (ph χ) := hχ.cont.comp GeneralLinearGroup.continuous_det
  have hcl : IsClosed (((Polynomial.nthRootsFinset r (1 : ℂ)).erase 1 : Finset ℂ) : Set ℂ) := Finset.isClosed _
  have hU : ph χ ⁻¹' (((Polynomial.nthRootsFinset r (1 : ℂ)).erase 1 : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 (1 : G k 1) :=
    hcont.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hcl.isOpen_compl.mem_nhds (by simp))
  obtain ⟨ε, M, hε, hM, hN⟩ := hc.nhd' _ hU
  refine ⟨ε, M, hε, hM, fun y hy => ?_⟩
  have h1 := hN y hy
  by_contra hne
  apply h1
  rw [Finset.mem_coe, Finset.mem_erase, Polynomial.mem_nthRootsFinset hr]
  refine ⟨hne, ?_⟩
  have := DFunLike.congr_fun hp (GeneralLinearGroup.det y)
  have h3 : χ (GeneralLinearGroup.det y) ^ r = 1 := by simpa using this
  exact h3

theorem norm_one_of (v : Pl k) (x : v.adicCompletion k) (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have : x = 1 + (x - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne'), norm_one,
    max_eq_left h.le]

theorem sub_one_le (v : Pl k) (x : v.adicCompletion k) (h : ‖x‖ = 1) : ‖x - 1‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [h, norm_neg, norm_one, max_self]

theorem val_alg (v : Pl k) (t : k) : Valued.v (algebraMap k (v.adicCompletion k) t) = v.valuation k t :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v t

theorem inf_triv (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) (hs : St_sa) (m : ℕ) (hm : m ≠ 0) (χ : DirichletCharacter ℂ m)
    (he : χ.Even) (S : Finset (Pl k)) (hSm : ∀ v : Pl k, (m : 𝓞 k) ∈ v.asIdeal → v ∈ S) (χ' : (Ad k)ˣ →* ℂ)
    (hχ : IsChar χ') (hS : ∀ v ∉ S, IsUnramifiedWithValueAt χ' v (dc χ v)) (ε : ℝ) (M : (Ad k)ˣ) (hε : 0 < ε) (hM : IsModulus₂ Set.univ M)
    (hN : ∀ y : G k 1, Near Set.univ ε M y → ph χ' y = 1) (a : (Ad k)ˣ) (ha : ∀ v, pv v a.val = 1) : χ' a = 1 := by
  have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hfin : {v | ¬ ‖pv v M.val‖ = 1}.Finite := unit_ae hb M
  obtain ⟨ξ, h1, h2⟩ := approx hb hs (S ∪ hfin.toFinset) a (M * iot (Units.mk0 (m : k) hmk)) ε hε
  have hv : ∀ v, pv v (a * iot ξ).val = algebraMap k _ ξ.val := fun v => by
    rw [Units.val_mul, map_mul, ha, one_mul]; exact (hb.alg _).2.1 v
  have hMm : ∀ v, ‖pv v (M * iot (Units.mk0 (m : k) hmk)).val‖ = ‖pv v M.val‖ * ‖algebraMap k (v.adicCompletion k) (m : k)‖ :=
    fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact congrArg (fun z => ‖pv v M.val‖ * ‖z‖) ((hb.alg _).2.1 v)
  have hm1 : ∀ v : Pl k, ‖algebraMap k (v.adicCompletion k) (m : k)‖ ≤ 1 := fun v => by
    rw [map_natCast]; exact nat_le hb m v
  have h2a : ∀ v ∈ S ∪ hfin.toFinset, ‖algebraMap k (v.adicCompletion k) ξ.val - 1‖ < ‖pv v M.val‖ := fun v hvS => by
    have := h2 v hvS
    rw [hv, hMm] at this
    exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (hm1 v))
  have h2b : ∀ v ∈ S, ‖algebraMap k (v.adicCompletion k) ξ.val - 1‖ ≤ ‖algebraMap k (v.adicCompletion k) (m : k)‖ :=
    fun v hvS => by
      have := h2 v (Finset.mem_union_left _ hvS)
      rw [hv, hMm] at this
      exact this.le.trans (mul_le_of_le_one_left (norm_nonneg _) (hM.2.1 v))
  have hf := character_idele_eq_finprod hb hc χ' (dc χ) ε M hN S hS (a * iot ξ) h1 (fun v hv1 => ?_) fun v hvS => ?_
  · rw [map_mul, hχ.triv, mul_one] at hf
    rw [hf]
    have := keyE m hm χ he ξ.val ξ.ne_zero fun v hvm => by
      have := h2b v (hSm v hvm)
      rw [← map_one (algebraMap k (v.adicCompletion k)), ← map_sub, ((hb.nrm v _).2.2 _).1, val_alg, val_alg] at this
      exact this
    rw [← this]
    refine finprod_congr fun v => ?_
    rw [hv, val_alg]; rfl
  · by_cases hvS : v ∈ S ∪ hfin.toFinset
    · rw [hv]; exact (h2a v hvS).le
    · have : ‖pv v M.val‖ = 1 := by
        by_contra hn
        exact hvS (Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact hn))
      rw [this]; exact sub_one_le v _ hv1
  · rw [hv]
    exact norm_one_of v _ ((h2a v (Finset.mem_union_left _ hvS)).trans_le (hM.2.1 v))

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
