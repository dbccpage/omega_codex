import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation
import Gln.GaussianModel.Corollaries.SatoTate.CompactGroups

open Matrix Module
open Multiplicative (ofAdd)

noncomputable section
namespace GeneralLinearForms.WeilForms.Unb
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}

theorem unitary_on (r : Γ →ₜ* GL (Fin n) ℂ) (S : Subgroup Γ) (h : IsCompact (S : Set Γ)) : ∃ P : GL (Fin n) ℂ, ∀ g ∈ S, (P * r g * P⁻¹).val ∈ unitaryGroup (Fin n) ℂ := by
  have : CompactSpace (S.map r.toMonoidHom) := isCompact_iff_compactSpace.1 (h.image r.continuous)
  obtain ⟨ρ, P, e⟩ := ModelCorollaries.Statement.exists_unitary (G := S.map r.toMonoidHom) ⟨Subgroup.subtype _, continuous_subtype_val⟩
  exact ⟨P, fun g hg => by have := (ρ ⟨r g, g, hg, rfl⟩).2; rwa [e] at this⟩

theorem roots_conj (P A : GL (Fin n) ℂ) : (P * A * P⁻¹).val.charpoly = A.val.charpoly := by
  rw [Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem one_iff (U : unitaryGroup (Fin n) ℂ) : U = 1 ↔ ∀ a ∈ U.val.charpoly.roots, a = 1 := by
  refine ⟨fun e a => by simp +contextual [e, charpoly_one, sub_eq_zero], fun h => ArtinRepresentations₂.eq_one_of_trace _ ?_⟩
  rw [trace_eq_sum_roots_charpoly, Multiset.eq_replicate_card.2 h, uni_card]
  simp

theorem one_iff_on (r : Γ →ₜ* GL (Fin n) ℂ) (S : Subgroup Γ) (h : IsCompact (S : Set Γ)) {g} (hg : g ∈ S) : r g = 1 ↔ ∀ a ∈ (r g).val.charpoly.roots, a = 1 := by
  obtain ⟨P, e⟩ := unitary_on r S h
  rw [← roots_conj P, ← one_iff ⟨_, e g hg⟩, Subtype.ext_iff, ← conj_eq_one_iff (a := P), Units.ext_iff]
  rfl

variable (Γ) in
structure Line where
  π : Γ →ₜ* Multiplicative ℝ
  z : Multiplicative ℝ →ₜ* Γ
  sec : ∀ t, π (z t) = t
  comm : ∀ t g, z t * g = g * z t
  cpt : IsCompact (π.toMonoidHom.ker : Set Γ)
variable (L : Line Γ)

theorem base (r : Γ →ₜ* GL (Fin n) ℂ) (hn : n ≠ 0) (h : ∀ t, ∃ c : ℂ, (r (L.z t)).val = c • 1) :
    ∃ (x : ℝ) (u : Param Γ n), ∀ g, (r g).val.charpoly.roots = (u g).val.charpoly.roots.map (· * (Real.exp (-x * (L.π g).toAdd) : ℂ)) := by
  obtain ⟨P, e⟩ := unitary_on r _ L.cpt
  have d0 : ∀ g, ‖(r g).val.det‖ ≠ 0 := fun g => norm_ne_zero_iff.2 (r g).det_ne_zero
  let l : ℝ →+ ℝ := .mk' (fun t => Real.log ‖(r (L.z (ofAdd t))).val.det‖) fun s t => by simp [Real.log_mul (d0 _) (d0 _)]
  have cl : Continuous l := ((Units.continuous_val.comp (r.continuous.comp (L.z.continuous.comp continuous_ofAdd))).matrix_det.norm).log fun _ => d0 _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ∀ t, l t = n * (-x * t) := ⟨-(l 1 / n), fun t => by
    have := map_real_smul l cl t 1
    rw [smul_eq_mul, mul_one] at this
    rw [this, smul_eq_mul]; field_simp⟩
  have un : ∀ g, (Real.exp (x * (L.π g).toAdd) : ℂ) • (P * r g * P⁻¹).val ∈ unitaryGroup (Fin n) ℂ := fun g => by
    obtain ⟨c, hc⟩ := h (L.π g)
    have k : Real.log ‖(r (L.z (L.π g))).val.det‖ = _ := hx (L.π g).toAdd
    have c0 := d0 (L.z (L.π g))
    simp only [hc, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin, Real.log_pow, ne_eq, pow_eq_zero_iff hn] at k c0
    have nc : ‖(Real.exp (x * (L.π g).toAdd) : ℂ) * c‖ = 1 := by
      rw [norm_mul, ← Real.exp_log ((norm_nonneg c).lt_of_ne' c0), mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) k, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      simp
    have := e ((L.z (L.π g))⁻¹ * g) (by simp [L.sec])
    have e' : (P * r g * P⁻¹).val = c • (P * r ((L.z (L.π g))⁻¹ * g) * P⁻¹).val := by
      conv_lhs => rw [← mul_inv_cancel_left (L.z (L.π g)) g, map_mul]
      simp only [Units.val_mul, hc, smul_mul_assoc, mul_smul_comm, one_mul]
    rw [e', smul_smul, mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 this, Complex.star_def, Complex.mul_conj', nc]
    simp
  let u : Param Γ n := ⟨.mk' (fun g => ⟨_, un g⟩) fun g g' => Subtype.ext (by
      rw [Submonoid.coe_mul, smul_mul_smul_comm, ← Units.val_mul]; simp [mul_add, Complex.exp_add, mul_assoc]),
    Continuous.subtype_mk (Continuous.smul (f := fun g => (Real.exp (x * (L.π g).toAdd) : ℂ)) (by fun_prop) (Units.continuous_val.comp (f := fun g => P * r g * P⁻¹) (by fun_prop))) _⟩
  refine ⟨x, u, fun g => ?_⟩
  simp_rw [mul_comm _ (Real.exp _ : ℂ)]
  rw [← Link.ST.roots_smul, ← roots_conj P]
  change _ = (charpoly (_ • _ • _)).roots
  rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem charpoly_mul {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V) (f : End ℂ V) (h : W ≤ W.comap f) :
    f.charpoly = (f.restrict h).charpoly * (W.mapQ W f h).charpoly := Polynomial.funext fun t => by
  rw [Polynomial.eval_mul, LinearMap.eval_charpoly, LinearMap.eval_charpoly, LinearMap.eval_charpoly,
    LinearMap.det_eq_det_mul_det W (algebraMap ℂ (V →ₗ[ℂ] V) t - f) fun v hv => W.sub_mem (W.smul_mem t hv) (h hv)]
  congr 2
  ext v; simp

theorem split (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (hn : finrank ℂ V = n)
    (c : ∀ v (l : Dual ℂ V), (Continuous fun g => l (ρ g v)) ∧ Continuous fun g => l (ρ g⁻¹ v)) : ∃ s : Multiset (ℝ × (d : ℕ) × Param Γ d),
    ∀ g, (ρ g).charpoly.roots = s.bind fun x => (x.2.2 g).val.charpoly.roots.map (· * (Real.exp (-x.1 * (L.π g).toAdd) : ℂ)) := by
  induction n using Nat.strong_induction_on generalizing V with | _ n ih => ?_
  rcases eq_or_ne n 0 with rfl | h0
  · exact ⟨0, fun g => Multiset.card_eq_zero.1 (Nat.le_zero.1 ((Polynomial.card_roots' _).trans (by rw [LinearMap.charpoly_natDegree, hn])))⟩
  by_cases h : ∀ t, ∃ a : ℂ, ρ (L.z t) = a • 1
  · let b := finBasisOfFinrankEq ℂ V hn
    let r : Γ →ₜ* GL (Fin n) ℂ := ⟨((LinearMap.toMatrixAlgEquiv b : End ℂ V →* _).comp ρ).toHomUnits, Units.continuous_iff.2
      ⟨continuous_matrix fun i j => by simpa [LinearMap.toMatrixAlgEquiv_apply] using (c (b j) (b.coord i)).1,
        continuous_matrix fun i j => ((c (b j) (b.coord i)).2).congr fun g => (LinearMap.toMatrixAlgEquiv_apply b (ρ g⁻¹) i j).symm⟩⟩
    obtain ⟨x, u, e⟩ := base L r h0 fun t => (h t).imp fun a e => (congrArg (LinearMap.toMatrixAlgEquiv b) e).trans (by simp)
    exact ⟨{(x, ⟨n, u⟩)}, fun g => by rw [Multiset.singleton_bind, ← e, ← LinearMap.charpoly_toMatrix _ b]; rfl⟩
  obtain ⟨t, h⟩ := not_forall.1 h
  have := nontrivial_of_finrank_pos (R := ℂ) (M := V) (by omega)
  obtain ⟨a, ha⟩ := End.exists_eigenvalue (ρ (L.z t))
  set W := End.eigenspace (ρ (L.z t)) a with hW
  have st : ∀ g, W ≤ W.comap (ρ g) := fun g v hv => End.mem_eigenspace_iff.2 <| by
    rw [← End.mul_apply, ← map_mul, L.comm, map_mul, End.mul_apply, End.mem_eigenspace_iff.1 hv, map_smul]
  have lt := Submodule.finrank_lt (s := W) fun e => h ⟨a, LinearMap.ext fun v => End.mem_eigenspace_iff.1 (hW ▸ e ▸ trivial)⟩
  have sum := W.finrank_quotient_add_finrank
  have pos : finrank ℂ W ≠ 0 := fun e => ha (Submodule.finrank_eq_zero.1 e)
  obtain ⟨s, hs⟩ := ih _ (by omega) W (ρ.subrepresentation W st) rfl fun v l => by
    obtain ⟨l', rfl⟩ := l.exists_extend
    exact c v l'
  obtain ⟨s', hs'⟩ := ih _ (by omega) (V ⧸ W) (ρ.quotient W st) rfl fun v l => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    exact c v (l.comp W.mkQ)
  refine ⟨s + s', fun g => ?_⟩
  rw [Multiset.add_bind, ← hs, ← hs', charpoly_mul W _ (st g), Polynomial.roots_mul ((LinearMap.charpoly_monic _).mul (LinearMap.charpoly_monic _)).ne_zero]
  rfl

theorem pieces (r : Γ →ₜ* GL (Fin n) ℂ) : ∃ s : Multiset (ℝ × (d : ℕ) × Param Γ d),
    ∀ g, (r g).val.charpoly.roots = s.bind fun x => (x.2.2 g).val.charpoly.roots.map (· * (Real.exp (-x.1 * (L.π g).toAdd) : ℂ)) := by
  obtain ⟨s, h⟩ := split L (Fin n → ℂ) ((toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp ((Units.coeHom _).comp r.toMonoidHom)) rfl fun v l =>
    ⟨l.continuous_of_finiteDimensional.comp ((Units.continuous_val.comp r.continuous).matrix_mulVec continuous_const),
      (l.continuous_of_finiteDimensional.comp ((Units.continuous_val.comp r.continuous.inv).matrix_mulVec (continuous_const (y := v)))).congr fun g => by simp [← map_inv]⟩
  exact ⟨s, fun g => by rw [← h, ← charpoly_toLin']; rfl⟩

end GeneralLinearForms.WeilForms.Unb
