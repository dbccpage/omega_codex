import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.CauchySchwarz
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.Shintani
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.WhittakerCoefficient
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.Norm
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.RationalRows
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace
namespace ArtinSoluble.X.Fr.LargeSieve₂.SieveInequality
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
open A12.P3.SmoothApproximation

def row (g : RamanujanSelberg.G k (r + 1)) : Fin (r + 1) → RamanujanSelberg.Ad k := g.val (Fin.last r)
theorem row_mul (a g : RamanujanSelberg.G k (r + 1)) : row (a * g) = Matrix.vecMul (row a) g.val := rfl

theorem row_left {a : RamanujanSelberg.G k (r + 1)} (h : ∀ j ≠ Fin.last r, a.val (Fin.last r) j = 0) (one : a.val (Fin.last r) (Fin.last r) = 1) (g) :
    row (a * g) = row g := funext fun j => by
  rw [row, Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_single (Fin.last r) fun i n => by rw [h i n, zero_mul], one, one_mul, row]

theorem row_unip (u : AdelicUpperUnipotent k (r + 1)) (g) : row (u.1 * g) = row g :=
  have m : u.1 ∈ ArtinGaloisProofs.a12_unimod.Uset k _ := by rw [← ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]; exact u.2
  row_left (fun _ n => m.1 (Fin.lt_last_iff_ne_last.2 n)) (m.2 _) g

theorem p_le (Z : Fix k (r + 1)) {f : RamanujanSelberg.G k (r + 1) → ℂ} (c : Continuous f) (s : HasCompactSupport f) {N : ℝ}
    (cnt : ∀ g, ∃ S : Finset _, S.card ≤ N ∧ ∀ (u : AdelicUpperUnipotent k (r + 1)) (a : RationalGeneralLinear k (r + 1)), f (u.1⁻¹ * a.1 * g) ≠ 0 → row a.1 ∈ S) :
    eLpNorm (Z.P f) 2 (Z.μ.restrict Z.D) ≤ .ofReal √(N * ‖∫ g, (∫ u, f (u.1⁻¹ * g) * Z.χ u.1 ∂Z.μU) * star (f g) ∂Z.μ‖) := by
  obtain ⟨B, b, -, hB, l⟩ := PoincareLemmaSymmetricSpace.dom Z (h := fun g => (‖f g‖ : ℂ)) (Complex.continuous_ofReal.comp c.norm)
    (s.norm.comp_left Complex.ofReal_zero) continuous_one fun _ _ => rfl
  simp only [← whittakerCoeff_xi_eq_integral Z c s]
  refine sieve Z.fd (Z.μU.restrict Z.DU) continuous_subtype_val.measurable (PoincareLemmaSymmetricSpace.cont_χ Z).measurable (fun _ => PoincareLemmaSymmetricSpace.norm_χ Z _) row
    (fun a b g h => by rw [row_mul, row_mul, h]) (x₁ := Pi.single (Fin.last r) 1) (funext fun _ => Matrix.one_eq_pi_single) c.measurable
    (c.integrable_of_hasCompactSupport s) (ENNReal.ofReal_ne_top (r := B)) (fun u g => ?_) cnt (xi Z f) fun _ => rfl
  have := (l u g).trans (hB g)
  rw [Pi.one_apply, mul_one, PoincareLemmaSymmetricSpace.ker, ← Complex.ofReal_tsum, Complex.norm_real] at this
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (PoincareLemmaSymmetricSpace.summable s _ _).norm]
  exact ENNReal.ofReal_le_ofReal (le_of_abs_le this)

theorem p_sum (Z : Fix k r) {n} (a : Fin n → ℂ) (h : Fin n → RamanujanSelberg.G k r → ℂ) (c : ∀ i, Continuous (h i)) (s : ∀ i, HasCompactSupport (h i)) :
    ∃ f, (∀ x, f x = ∑ i, a i * h i x) ∧ Continuous f ∧ HasCompactSupport f ∧ ∑ i, a i • Z.P (h i) = Z.P f := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => exact ⟨0, fun _ => rfl, continuous_const, .zero, funext fun _ => by simp [Fix.P]⟩
  | insert i S hi ih =>
    obtain ⟨f, e, cf, sf, p⟩ := ih
    have c' : Continuous fun x => a i * h i x := continuous_const.mul (c i)
    have s' : HasCompactSupport fun x => a i * h i x := (s i).mul_left
    simp only [Finset.sum_insert hi, p, ← e]
    refine ⟨(fun x => a i * h i x) + f, fun _ => rfl, c'.add cf, s'.add sf, ?_⟩
    rw [p_add Z c' s' cf sf, add_left_inj]
    funext g; simp only [Pi.smul_apply, smul_eq_mul, Fix.P, tsum_mul_left, mul_assoc (a i), integral_const_mul]

end LargeSieve₂.SieveInequality
open LargeSieve₂ LargeSieve₂.SieveInequality

theorem NSieve_holds : ArtinGalois.BaseChangeLemmaOfInputs.NSieve := fun I sat k _ _ _ r Z hr Sg h unr ch sh un => by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 hr
  have hh : LargeSieve₂.IsTest Sg h := ⟨ch, sh, un⟩
  obtain ⟨C, C0, norm⟩ := LargeSieve₂.norm_le Z hh
  obtain ⟨C', C0', count⟩ := count_le ((sh.isCompact.mul sh.isCompact.inv).image (f := SieveInequality.row) (continuous_pi fun j => Units.continuous_val.matrix_elem _ j))
  refine ⟨√(C' * C), fun Y n a l T s c dj inj H => ?_⟩
  obtain _ | n := n
  · rw [Fin.sum_univ_zero, eLpNorm_zero]; exact bot_le
  choose off anti le tr using H
  have N0 : 0 ≤ C' * Y := mul_nonneg C0' ((Finset.prod_nonneg fun _ _ => zpow_nonneg (Nat.cast_nonneg _) _).trans (le 0))
  choose t tor one eq using fun i => shintani I sat Z unr hh dj (off i) (fun v => (anti i v).1) (s i) (c i) (tr i)
  obtain ⟨f, hf, cf, sf, p⟩ := p_sum Z (fun i => a i * ∏ v ∈ T, dl v (-1 / 2) (l i v)) (fun i x => h ((t i)⁻¹ * x))
    (fun i => ch.comp (continuous_const_mul _)) fun i => sh.comp_homeomorph (.mulLeft _)
  simp only [eq, smul_smul, p]
  have supp {x} (ne : f x ≠ 0) : ∃ i, ∃ y ∈ tsupport h, x = t i * y :=
    let ⟨i, _, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hf x).symm.trans_ne ne)
    ⟨i, _, subset_tsupport h (right_ne_zero_of_mul e), (mul_inv_cancel_left _ _).symm⟩
  refine (p_le Z cf sf (N := C' * Y) fun g => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · by_cases ex : ∃ (u : AdelicUpperUnipotent k (r + 1)) (a : RationalGeneralLinear k (r + 1)), f (u.1⁻¹ * a.1 * g) ≠ 0
    swap
    · exact ⟨∅, by simpa using N0, fun u a ne => (ex ⟨u, a, ne⟩).elim⟩
    obtain ⟨u, γ, ne⟩ := ex
    obtain ⟨i, y, hy, e⟩ := supp ne
    obtain ⟨S, card, mem⟩ := count T _ _ u (tor i) fun v b => ((anti i v).2 (Fin.last r) rfl).ge.trans ((anti i v).1 b.le_last)
    refine ⟨S.image fun x => Matrix.vecMul (algebraMap k (RamanujanSelberg.Ad k) ∘ x) γ.1.val,
      (Nat.cast_le.2 Finset.card_image_le).trans (card.trans (mul_le_mul_of_nonneg_left (le i) C0')), fun u' δ ne => ?_⟩
    obtain ⟨δ, rfl⟩ : ∃ x, x * γ = δ := mul_right_surjective γ δ
    obtain ⟨j, y', hy', e'⟩ := supp ne
    obtain ⟨x, hx⟩ : ∃ x, algebraMap k (RamanujanSelberg.Ad k) ∘ x = SieveInequality.row δ.1 := let ⟨q, e⟩ := δ.2; ⟨q.val (Fin.last r), congrArg SieveInequality.row e⟩
    refine Finset.mem_image.2 ⟨x, mem x ⟨_, Set.mul_mem_mul hy' (Set.inv_mem_inv.2 hy), ?_⟩, by rw [hx]; rfl⟩
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at e e'
    rw [Subgroup.coe_mul, mul_assoc, e, ← mul_assoc u.1, ← mul_assoc δ.1, ← eq_mul_inv_iff_mul_eq] at e'
    rw [hx, ← SieveInequality.row_mul, e', mul_assoc, row_unip, mul_assoc, row_left (fun _ n => (tor j).diag n.symm) (one j _ fun v => (anti j v).2 _ rfl)]
  · rw [← Real.sqrt_mul (mul_nonneg C0' C0), mul_mul_mul_comm C' C]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (norm T _ a l t f dj inj (fun i v => (anti i v).1) tor hf) N0)

end ArtinSoluble.X.Fr
