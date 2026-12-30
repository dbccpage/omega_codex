import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.PrimitiveElement
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.Defs
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.SymplecticTransition

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.A
open L
variable {K₀ : IntermediateField ℚ ℂ} {r n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} (io : ℂ →+* ℂ_[p])

theorem inf_range {k : Type} [Field k] (π : integralClosure ℤ ℂ →+* k) : (Set.range π).Infinite := fun h => by
  have := h.fintype
  choose σ hσ using fun s : Set.range π => s.2
  have m := monic_prod_X_sub_C σ Finset.univ
  have q : (1 : (integralClosure ℤ ℂ)[X]).degree < (∏ s, (X - C (σ s))).degree := by
    rw [degree_one, ← natDegree_pos_iff_degree_pos, natDegree_finset_prod_X_sub_C_eq_card]
    exact Finset.card_pos.2 ⟨⟨_, 0, rfl⟩, Finset.mem_univ _⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (∏ s, (X - C (σ s)) + 1) (by
    rw [degree_add_eq_left_of_degree_lt q]; exact (degree_one (R := integralClosure ℤ ℂ) ▸ q).ne')
  have i : IsIntegral ℤ x := isIntegral_trans (A := integralClosure ℤ ℂ) x ⟨_, m.add_of_left q, hx⟩
  have z : ∏ s, ((⟨x, i⟩ : integralClosure ℤ ℂ) - σ s) + 1 = 0 := Subtype.ext (by simpa [map_prod] using hx)
  have := congrArg π z
  rw [map_add, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨_, ⟨x, i⟩, rfl⟩) (by rw [map_sub, hσ, sub_self])] at this
  simp at this

theorem resid : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (π : W io →+* k), ∀ x, π x = 0 ↔ ‖io x‖ < 1 := by
  let P : Ideal (W io) :=
    { carrier := {x | ‖io x‖ < 1}
      add_mem' := fun a b => by
        simpa only [Set.mem_setOf, Subring.coe_add, map_add] using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
      zero_mem' := by simp
      smul_mem' := fun a b h => by
        simpa only [Set.mem_setOf, smul_eq_mul, Subring.coe_mul, map_mul, norm_mul] using
          mul_lt_one_of_nonneg_of_lt_one_right a.2 (norm_nonneg _) h }
  have m : ∀ x, x ∈ P ↔ ‖io x‖ < 1 := fun _ => .rfl
  have : P.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (by simp [m]), fun {a b} h => by
    by_contra! q
    simp only [m, not_lt, Subring.coe_mul, map_mul, norm_mul] at h q
    exact h.not_ge (one_le_mul_of_one_le_of_one_le q.1 q.2)⟩
  exact ⟨AlgebraicClosure P.ResidueField, inferInstance, inferInstance, (algebraMap P.ResidueField _).comp (algebraMap _ _), fun x => by
    rw [RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero, m]⟩

theorem ex_adm {w} (H : Pre Φ) (fin : FiniteDimensional ℚ K₀) (G : C.G0 Φ io w) {ζ : ℂ} (hζ : IsIntegral ℚ ζ) (r : ℕ) :
    ∃ (K₁ : IntermediateField ℚ ℂ) (d : MP (Fin (r * n)) (IntegersAwayFrom₂ K₁ Φ.b)) (c : _), Adm Φ d c ∧ ζ ∈ K₁ ∧
      ∀ x : Fin (r * n) → ℂ, (∀ a i, ‖io (Φ.y w i) - io (x (fp (a, i)))‖ < 1) → ‖io (MvPolynomial.aeval x d)‖ = 1 := by
  classical
  obtain ⟨k, _, _, π, hπ⟩ := resid io
  have ob : ∀ K, IntegersAwayFrom₂ K Φ.b ≤ W io := fun K => Subring.closure_le.2 (by
    rintro c (rfl | hc)
    · change ‖io _‖ ≤ 1
      rw [map_inv₀, norm_inv, map_natCast, C.nb G.2.1, inv_one]
    · exact C.n_int hc.2)
  let ev : ∀ {K m}, (Fin m → W io) → MP (Fin m) (IntegersAwayFrom₂ K Φ.b) →+* W io := fun x => MvPolynomial.eval₂Hom (Subring.inclusion (ob _)) x
  have hev : ∀ {K m} (x : Fin m → W io) (P : MP (Fin m) (IntegersAwayFrom₂ K Φ.b)), (ev x P : ℂ) = MvPolynomial.aeval (fun i => (x i : ℂ)) P :=
    fun x P => MvPolynomial.map_eval₂Hom _ x (W io).subtype P
  obtain ⟨A, u, v, m, q, rt⟩ := H.etale
  let x₀ : Fin n → W io := fun i => ⟨_, G.2.2.1 i⟩
  let φ₀ := π.comp (ev (K := K₀) x₀)
  have d0 : φ₀ Φ.d ≠ 0 := fun z => by
    have := (hπ _).1 z
    rw [hev] at this
    exact this.ne G.2.2.2
  have s : (A.map φ₀).Separable := ⟨C (φ₀ Φ.d)⁻¹ * u.map φ₀, C (φ₀ Φ.d)⁻¹ * v.map φ₀, by
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, q, map_C,
      ← C_mul, inv_mul_cancel₀ d0, C_1]⟩
  let ε := (Finset.equivFinOfCardEq (show (A.map φ₀).roots.toFinset.card = A.natDegree by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots s), IsAlgClosed.card_roots_eq_natDegree, m.natDegree_map])).symm
  obtain ⟨_, ⟨μ, rfl⟩, inj⟩ := sep_pow (r := r) (Subtype.val_injective.comp ε.injective)
    (inf_range (π.comp ((integralClosure ℤ ℂ).val.toRingHom.codRestrict (W io) fun x => C.n_int x.2)))
  let K₁ := K₀ ⊔ IntermediateField.adjoin ℚ {μ.1, ζ}
  have mem : ∀ x ∈ ({μ.1, ζ} : Set ℂ), x ∈ K₁ := fun x hx => (le_sup_right : _ ≤ K₁) (IntermediateField.subset_adjoin _ _ hx)
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {μ.1, ζ}) (by
    rintro x (rfl | rfl)
    exacts [IsIntegral.tower_top (R := ℤ) μ.2, hζ])
  let μ' : IntegersAwayFrom₂ K₁ Φ.b := ⟨μ, Subring.subset_closure (.inr ⟨mem _ (.inl rfl), μ.2⟩)⟩
  let j : Fin r → MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* MP (Fin (r * n)) (IntegersAwayFrom₂ K₁ Φ.b) := fun a => (MvPolynomial.rename fun i => fp (a, i)).toRingHom.comp
    (MvPolynomial.map (Subring.inclusion (K.localisedIntegers_mono le_sup_left H.b_ne dvd_rfl)))
  have hj : ∀ a (x : Fin _ → ℂ) P, MvPolynomial.aeval x (j a P) = MvPolynomial.aeval (sl fp a x) P := fun a x P =>
    (MvPolynomial.aeval_rename ..).trans (K.aeval_incl ..)
  let φ := π.comp (ev (K := K₁) (gl fp fun _ : Fin r => x₀))
  have hφ : ∀ a, φ.comp (j a) = φ₀ := fun a => RingHom.ext fun P => congrArg π (Subtype.ext (by
    rw [hev, hev, hj]
    exact congrArg (MvPolynomial.aeval · P) (funext fun i => congrArg Subtype.val (gl_ap fp (fun _ => x₀) a i))))
  obtain ⟨B, u', v', e, Q, b1, b2, b3, b4⟩ := prim φ (fun a => A.map (j a)) (fun a => ⟨m.map _, m.natDegree_map _⟩) (fun i => ε i)
    (fun a i => by rw [eval₂_map, hφ, ← eval_map]; exact (mem_roots'.1 (Multiset.mem_toFinset.1 (ε i).2)).2)
    (fun a => MvPolynomial.C (μ' ^ (a : ℕ))) (by
      have : φ (MvPolynomial.C μ') = π ⟨μ, C.n_int μ.2⟩ := congrArg π (MvPolynomial.eval₂Hom_C ..)
      simp only [map_pow, this]
      exact inj)
  have nm : ∀ x : Fin (r * n) → ℂ, (∀ a i, ‖io (Φ.y w i) - io (x (fp (a, i)))‖ < 1) →
      ‖io (MvPolynomial.aeval x (e * ∏ a, j a Φ.d))‖ = 1 := fun x hx => by
    have t : ∀ i, ‖io (x i) - io (Φ.y w (fp.symm i).2)‖ < 1 := fun i => by
      simpa only [norm_sub_rev, Prod.mk.eta, Equiv.apply_symm_apply] using hx (fp.symm i).1 (fp.symm i).2
    let x' : Fin _ → W io := fun i => ⟨x i, C.le_of_near (t i) (G.2.2.1 _)⟩
    have : π.comp (ev x') = φ := MvPolynomial.ringHom_ext (fun a => by simp [φ, ev]) fun i => by
      simp only [φ, ev, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      rw [← sub_eq_zero, ← map_sub, hπ, AddSubgroupClass.coe_sub, map_sub]
      exact t i
    rw [← hev x']
    refine le_antisymm (ev x' _).2 (not_lt.1 fun z => ?_)
    rw [← hπ, ← RingHom.comp_apply, this, map_mul, map_prod] at z
    exact mul_ne_zero b3 (Finset.prod_ne_zero_iff.2 fun a _ => (RingHom.congr_fun (hφ a) _).trans_ne d0) z
  have b5 := fun (τ : Fin (r * n) → ℂ) (t : ∀ a, sl fp a τ ∈ Φ.T) => b4 (MvPolynomial.aeval (yp Φ τ)).toRingHom (fun a => Φ.a (sl fp a τ)) fun a => by
    rw [eval₂_map, ← rt _ (t a)]
    congr 1
    exact RingHom.ext fun P => (hj a _ P).trans (congrArg (MvPolynomial.aeval · P) (sl_gl fp (fun a => Φ.y (sl fp a τ)) a))
  have cs : ∀ (x : Fin (r * n) → ℂ) (t : IntegersAwayFrom₂ K₁ Φ.b), (MvPolynomial.aeval x).toRingHom (MvPolynomial.C t) = t := fun x t => MvPolynomial.aeval_C x t
  simp only [cs] at b5
  refine ⟨K₁, e * ∏ a, j a Φ.d, fun a => μ' ^ (a : ℕ), ⟨le_sup_left, inferInstance, H.b_ne, ⟨gl fp fun _ => w, fun a => by simpa using G.1, fun z => ?_⟩,
    fun a => ⟨e * ∏ b ∈ Finset.univ.erase a, j b Φ.d, fun x => ?_⟩, fun a => ⟨C (∏ a, j a Φ.d) * Q a, fun τ t => ?_⟩,
    B, C (∏ a, j a Φ.d) * u', C (∏ a, j a Φ.d) * v', b1, by rw [C_mul, ← b2]; ring, fun τ t => (b5 τ t.1).1⟩, mem _ (.inr rfl), nm⟩
  · simpa [z] using nm (yp Φ (gl fp fun _ => w)) fun a i => by simp [yp]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← hj, ← map_mul, mul_left_comm]
  · rw [eval₂_mul, eval₂_C, map_mul, mul_right_comm, mul_comm]
    exact congrArg _ ((b5 τ t.1).2 a)

end MumfordTateTateForms.LG.LevelRing.A
