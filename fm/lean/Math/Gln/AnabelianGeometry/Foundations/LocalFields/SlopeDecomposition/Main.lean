import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Truncations
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.CompleteFractionField
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.IntegralLift
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition

theorem sOf_holds : SOf := by
  intro s4 s5 s6 O _ _ _ _ si π Φ b hπ hp hΦ
  obtain ⟨K, _, _, _, _, _, σ, hi, n1, hs, hσ⟩ := exists_complete_normed_fractionField hπ si hp (r := 2) one_lt_two
  have h0 : algebraMap O K π ≠ 0 := by simpa using hπ.ne_zero
  have h1 : ‖algebraMap O K π‖ < 1 := n1 ▸ inv_lt_one_of_one_lt₀ (one_lt_two (α := NNReal))
  have q0 := norm_pos_iff.2 h0
  obtain ⟨D, G, C, C1, H⟩ := truncation_approx_blockTriangular s4 s5 hs h0 h1 (exists_norm_eq_norm_uniformizer_zpow₂ hπ hi)
    (Φ := fun u w => (algebraMap O K π ^ (b + 1))⁻¹ * algebraMap O K (Φ u w)) fun ε he => by
      obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show 0 < ‖algebraMap O K π‖ ^ (b + 1) * ε by positivity) h1
      obtain ⟨h, hh⟩ := hΦ c
      refine ⟨h, fun u hu w => ⟨?_, ?_⟩⟩ <;> rw [norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity)]
      exacts [(norm_algebraMap_le_pow_of_pow_dvd hi (hh u hu w).1).trans hc.le, (norm_algebraMap_le_pow_of_pow_dvd hi (hh u hu w).2).trans hc.le]
  have e1 : 1 ≤ D.factorial := D.factorial_pos
  refine ⟨D.factorial, e1, ?_⟩
  intro O' _ _ _ _ _ si' π' hπ' he hp' hc
  obtain ⟨r, hr', hr⟩ : ∃ r : NNReal, r ^ D.factorial = 2 ∧ 1 < r :=
    ⟨_, NNReal.rpow_inv_natCast_pow _ D.factorial_ne_zero, NNReal.one_lt_rpow one_lt_two (by positivity)⟩
  obtain ⟨L, _, _, _, _, _, τ, hi', n1', hs', hτ⟩ := exists_complete_normed_fractionField hπ' si' hp' hr
  have k0 : algebraMap O' L π' ≠ 0 := by simpa using hπ'.ne_zero
  have k1 : ‖algebraMap O' L π'‖ < 1 := n1' ▸ inv_lt_one_of_one_lt₀ hr
  have kp : τ (algebraMap O' L π') = algebraMap O' L π' := by rw [hτ, hp']
  have inj : Function.Injective ((algebraMap O' L).comp (algebraMap O O')) :=
    (IsFractionRing.injective O' L).comp ((injective_iff_map_eq_zero (algebraMap O O')).2 fun x hx =>
      by_contra fun x0 => by
        obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 hπ
        rw [map_mul, map_pow, ← he] at hx
        exact mul_ne_zero (u.isUnit.map _).ne_zero (pow_ne_zero _ (pow_ne_zero _ hπ'.ne_zero)) hx)
  let f : K →+* L := IsFractionRing.lift inj
  have fa : ∀ x, f (algebraMap O K x) = algebraMap O' L (algebraMap O O' x) := IsFractionRing.lift_algebraMap inj
  have fp : algebraMap O' L π' ^ D.factorial = f (algebraMap O K π) := by rw [fa, ← he, map_pow]
  have fn : ∀ x, ‖f x‖ = ‖x‖ := norm_map_eq_of_norm_uniformizer_eq hπ hi f (fun x => fa x ▸ hi' _) (by
    rw [← fp, norm_pow, n1', n1, _root_.inv_pow, ← hr']; rfl)
  have fs : ∀ x, τ (f x) = f (σ x) := fun x => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    simp only [map_div₀, fa, hσ, hτ, hc]
  have fm : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) K), (X.map f).map τ = (X.map σ).map f := fun X => by
    ext; exact fs _
  obtain ⟨P, U, s, hU, hG⟩ := s6 L τ hs' _ _ D f.fieldRange (GeneralLinearGroup.map f G) k0 k1 kp
    (exists_norm_eq_norm_uniformizer_zpow₂ hπ' hi') fp
    (fun x => ⟨fun ⟨y, hy⟩ => ⟨σ.symm y, τ.injective (by rw [fs, σ.apply_symm_apply]; exact hy)⟩,
      fun ⟨y, hy⟩ => ⟨σ y, (fs y).symm.trans (congrArg τ hy)⟩⟩)
    (by
      rintro _ ⟨x, rfl⟩ hx
      simpa only [fn] using exists_norm_eq_norm_uniformizer_zpow₂ hπ hi x (by rintro rfl; exact hx (map_zero f)))
    (AddMonoidHomClass.isometry_of_norm f fn).isClosedEmbedding.isClosed_range fun i j => ⟨G.val i j, rfl⟩
  obtain ⟨c, ε, e0, H2⟩ := slopeBasis_const hs' k0 k1 kp (m := D.factorial * (b + 1)) (β := D.factorial * b)
    (by rw [mul_add]; omega) hU hG C1
  obtain ⟨h1, H⟩ := H ε e0
  obtain ⟨h2, hh⟩ := hΦ (2 * (c + c) + D.factorial * b + 2)
  obtain ⟨n, Q1, Q2, R1, R2, q1, q2, b1, b2, b3, b4, hE, hZ⟩ := H (h1 + h2) (by omega)
  have e := Matrix.indexEquivOfInv q1 q2
  generalize hF : (Matrix.of _ : Matrix (Fin (h1 + h2)) (Fin (h1 + h2)) K) = F at hE hZ
  have eF : algebraMap O' L π' ^ (D.factorial * (b + 1)) • F.map f =
      (Matrix.of fun u w : Fin (h1 + h2) => algebraMap O O' (Φ u w)).map (algebraMap O' L) := by
    ext u w
    rw [pow_mul, fp, ← hF, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_pow, ← map_mul,
      Matrix.of_apply, mul_inv_cancel_left₀ (pow_ne_zero _ h0), fa]
    rfl
  have q1' := congrArg (Matrix.map · f) q1
  have q2' := congrArg (Matrix.map · f) q2
  simp only [Matrix.map_mul, fromCols_map, fromRows_map, Matrix.map_one _ (map_zero f) (map_one f)] at q1' q2'
  obtain ⟨T, T', tt, hT, sh⟩ := H2 _ n _ _ _ _ (F.map f) (fun i j => by rw [eF]; exact hi' _) q1' q2'
    (fun i j => (fn _).trans_le (b1 i j)) (fun i j => (fn _).trans_le (b2 i j))
    (fun i j => (fn _).trans_le (b3 i j)) (fun i j => (fn _).trans_le (b4 i j))
    (fun i j => by
      rw [fm, show (GeneralLinearGroup.map f G).val = G.val.map f from rfl, ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.map_sub _ (map_sub f)]
      exact (fn _).trans_le (hE i j))
    fun i j => by rw [fm, ← Matrix.map_mul, ← Matrix.map_mul]; exact (fn _).trans_le (hZ i j)
  rw [eF] at sh
  obtain ⟨D', hD, P, P', sl, W, a1, a2, a3⟩ := exists_integral_lift_slopes (algebraMap O' L) (IsFractionRing.injective O' L)
    (exists_algebraMap_eq_of_norm_le_one hπ' hi' k1) si' hτ hπ'.not_isUnit hp' e _ T T' tt hT sh
  have dv : ∀ {k : ℕ} {x : O}, π ^ k ∣ x → π' ^ k ∣ algebraMap O O' x := fun {k x} h => by
    refine Dvd.dvd.trans ?_ (map_dvd (algebraMap O O') h)
    rw [map_pow, ← he]
    exact pow_dvd_pow_of_dvd (dvd_pow_self _ (by omega)) _
  exact ⟨h1 + h2, c + c, D', hD, P, P', sl, W, a1,
    fun u hu w => ⟨dv (hh u (by omega) w).1, dv (hh u (by omega) w).2⟩, a2, a3⟩

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
