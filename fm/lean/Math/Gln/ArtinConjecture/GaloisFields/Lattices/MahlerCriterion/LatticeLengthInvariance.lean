import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding
import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.HadamardMahler
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.FiniteDoubleCosets
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4trunc
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem norm_int_alg (w : RamanujanSelberg.Pl K) {x : K} (h : IsIntegral ℤ x) : ‖algebraMap K (w.adicCompletion K) x‖ ≤ 1 :=
  FinitePlace.norm_le_one K w (⟨x, h⟩ : 𝓞 K)

theorem mulVec_int {w : RamanujanSelberg.Pl K} {M : Matrix (Fin N) (Fin N) (w.adicCompletion K)} (hM : ∀ i j, ‖M i j‖ ≤ 1)
    {v : Fin N → w.adicCompletion K} (hv : ∀ j, ‖v j‖ ≤ 1) (i : Fin N) : ‖(M *ᵥ v) i‖ ≤ 1 := by
  refine (SymplecticTransfer.mem_int_iff _).1 (sum_mem fun j _ => mul_mem ((SymplecticTransfer.mem_int_iff _).2 (hM i j)) ((SymplecticTransfer.mem_int_iff _).2 (hv j)))

theorem norm_entry_le_one_of_mem_maximalCompact₂ {w : RamanujanSelberg.Pl K} {u : GL (Fin N) (w.adicCompletion K)} (h : u ∈ RamanujanSelberg.KO w N) (i j : Fin N) :
    ‖u.val i j‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := h
  exact (SymplecticTransfer.mem_int_iff _).1 (g.val i j).2

theorem inLat_mul {X : Setup K N} (hS : X.Std) {a u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) {v : Fin N → K}
    (h : Setup.InLat a v) : Setup.InLat (a * u) v := by
  intro w i
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact mulVec_int (norm_entry_le_one_of_mem_maximalCompact₂ (inv_mem (hS u hu w))) (h w) i

theorem inLattice_global_mul_mulVec {a : FiniteAdelicGeneralLinear₂ K N} (g : GL (Fin N) K) {v : Fin N → K} (h : Setup.InLat a v) :
    Setup.InLat (iK K N g * a) (g.val *ᵥ v) := by
  intro w i
  have e : (fun j => algebraMap K (w.adicCompletion K) ((g.val *ᵥ v) j)) =
      (cpt w (iK K N g)).val *ᵥ fun j => algebraMap K (w.adicCompletion K) (v j) := by
    funext j
    exact RingHom.map_mulVec (algebraMap K (w.adicCompletion K)) g.val v j
  rw [e, map_mul, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ _ (cpt w (iK K N g)).val,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  exact h w i

theorem inLat_smul {X : Setup K N} (hS : X.Std) {a : FiniteAdelicGeneralLinear₂ K N} (g : GL (Fin N) K) {v : Fin N → K}
    (h : Setup.InLat a v) : Setup.InLat (iK K N g • (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).out (g.val *ᵥ v) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * a)
  show Setup.InLat ((iK K N g * a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out _
  rw [hu]
  exact inLat_mul hS u.2 (inLattice_global_mul_mulVec g h)

theorem denom1 (x : FiniteAdeles₈ K) : ∃ n : ℕ, n ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl K, ‖(n : w.adicCompletion K) * x w‖ ≤ 1 := by
  have hfin : {w : RamanujanSelberg.Pl K | ¬ ‖x w‖ ≤ 1}.Finite :=
    (Filter.eventually_cofinite.1 (x.2.mono fun w hw => (SymplecticTransfer.mem_int_iff _).1 hw))
  have hq : ∀ w : RamanujanSelberg.Pl K, ∃ k : ℕ, ‖((Ideal.absNorm w.asIdeal ^ k : ℕ) : w.adicCompletion K) * x w‖ ≤ 1 := by
    intro w
    have h1 : ‖((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion K)‖ < 1 := by
      have := (FinitePlace.norm_lt_one_iff_mem K w ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K)).2
        (Ideal.absNorm_mem w.asIdeal)
      simpa using this
    by_cases hx : x w = 0
    · exact ⟨0, by simp [hx]⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hx)) h1
    refine ⟨k, ?_⟩
    rw [Nat.cast_pow, norm_mul, norm_pow]
    have h2 := mul_lt_mul_of_pos_right hk (norm_pos_iff.2 hx)
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)] at h2
    exact h2.le
  choose k hk using hq
  refine ⟨∏ w ∈ hfin.toFinset, Ideal.absNorm w.asIdeal ^ k w, Finset.prod_ne_zero_iff.2 fun w _ =>
    pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot), fun w => ?_⟩
  have hn : ∀ m : ℕ, ‖(m : w.adicCompletion K)‖ ≤ 1 := fun m => by
    simpa using norm_int_alg w (isIntegral_algebraMap (R := ℤ) (A := K) (x := (m : ℤ)))
  by_cases hw : w ∈ hfin.toFinset
  · rw [← Finset.mul_prod_erase _ _ hw, Nat.cast_mul, mul_comm ((Ideal.absNorm w.asIdeal ^ k w : ℕ) : w.adicCompletion K),
      mul_assoc, norm_mul]
    exact mul_le_one₀ (hn _) (norm_nonneg _) (hk w)
  · rw [norm_mul]
    exact mul_le_one₀ (hn _) (norm_nonneg _) (by simpa using hw)

theorem denom (a : FiniteAdelicGeneralLinear₂ K N) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x : Fin N → K, ArtinGalois.HadamardMahlerCover.Int x →
    Setup.InLat a fun i => (n : K) * x i := by
  choose n hn0 hn using fun p : Fin N × Fin N => denom1 (a⁻¹.val p.1 p.2)
  refine ⟨∏ p, n p, Finset.prod_ne_zero_iff.2 fun p _ => hn0 p, fun x hx w i => ?_⟩
  have e : (fun j => algebraMap K (w.adicCompletion K) (((∏ p, n p : ℕ) : K) * x j)) =
      ((∏ p, n p : ℕ) : w.adicCompletion K) • fun j => algebraMap K (w.adicCompletion K) (x j) := by
    funext j; simp
  rw [e, Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← map_inv]
  refine mulVec_int (fun i j => ?_) (fun j => norm_int_alg w (hx j)) i
  show ‖((∏ p, n p : ℕ) : w.adicCompletion K) * (a⁻¹.val i j) w‖ ≤ 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j)), Nat.cast_mul, mul_comm ((n (i, j) : ℕ) : w.adicCompletion K),
    mul_assoc, norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hn (i, j) w)
  simpa using norm_int_alg w (isIntegral_algebraMap (R := ℤ) (A := K)
    (x := ((∏ p ∈ Finset.univ.erase (i, j), n p : ℕ) : ℤ)))

theorem global_mem_finiteMaximalCompact_of_isIntegralGL (g : GL (Fin N) K) (h : ArtinGalois.HadamardMahlerCover.IsIntegralGL g.val) : iK K N g ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin N) := by
  refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => norm_int_alg v (h.1 a b), fun a b => ?_⟩
  have : (AutomorphicRepresentationsGL.Loc.cp v (iK K N g))⁻¹ = AutomorphicRepresentationsGL.Loc.cp v (iK K N g⁻¹) := by rw [map_inv, map_inv]
  rw [this]
  refine norm_int_alg v ?_
  show IsIntegral ℤ ((g⁻¹).val a b)
  rw [Matrix.coe_units_inv]
  exact h.2.2 a b

theorem comp_fin (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) :
    ∃ A : Finset (FiniteAdelicGeneralLinear₂ K N), ∀ a : FiniteAdelicGeneralLinear₂ K N, ∃ g ∈ A, ∃ γ : GL (Fin N) K, ∃ u ∈ U, a = iK K N γ * g * u := by
  obtain ⟨r, g, hg⟩ := ArtinGaloisProofs.FiniteDoubleCosetDecomposition.exists_finite_double_coset_representatives (K := K) (n := N) U hU
  refine ⟨Finset.univ.image g, fun a => ?_⟩
  obtain ⟨i, γ, u, hu, e⟩ := hg a
  exact ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ i), γ, u, hu, e⟩

theorem orbit_fin (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) (g : FiniteAdelicGeneralLinear₂ K N) :
    ∃ A : Finset (FiniteAdelicGeneralLinear₂ K N), ∀ γ : GL (Fin N) K, ArtinGalois.HadamardMahlerCover.IsIntegralGL γ.val →
      ∃ a ∈ A, iK K N γ • (g : FiniteAdelicGeneralLinear₂ K N ⧸ U) = (a : FiniteAdelicGeneralLinear₂ K N ⧸ U) := by
  obtain ⟨A, hA⟩ := (AutomorphicRepresentationsGL.Loc.Kf_compact (K := K) (ι := Fin N)).elim_finite_subcover
    (fun a : FiniteAdelicGeneralLinear₂ K N => (fun k : FiniteAdelicGeneralLinear₂ K N => a⁻¹ * (k * g)) ⁻¹' (U : Set (FiniteAdelicGeneralLinear₂ K N)))
    (fun a => hU.preimage (continuous_const.mul (continuous_id.mul continuous_const)))
    (fun k _ => Set.mem_iUnion.2 ⟨k * g, by simp⟩)
  refine ⟨A, fun γ hγ => ?_⟩
  obtain ⟨a, ha, hm⟩ := Set.mem_iUnion₂.1 (hA (global_mem_finiteMaximalCompact_of_isIntegralGL γ hγ))
  exact ⟨a, ha, (QuotientGroup.eq.2 hm).symm⟩

variable (X : Setup K N)

theorem vector_length_act_mulVec (g : GL (Fin N) K) (x : X.H) (v : Fin N → K) :
    X.columnLength (X.act g x) (g.val *ᵥ v) = X.columnLength x v := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : (fun i => σ.1 ((g.val *ᵥ v) i)) = g.val.map σ.1 *ᵥ fun i => σ.1 (v i) := by
    funext i; exact RingHom.map_mulVec σ.1 g.val v i
  have hG : IsUnit (g.val.map σ.1).det := (Matrix.isUnit_iff_isUnit_det _).1 (ArtinGaloisProofs.z6quo.map_unit g σ.1)
  have hG' : IsUnit (g.val.map σ.1)ᴴ.det := by rw [det_conjTranspose]; exact hG.star
  rw [e, ArtinGaloisProofs.z6quo.hermitianMatrix_act₄, Matrix.mul_inv_rev, Matrix.mul_inv_rev, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← dotProduct_mulVec, Matrix.mulVec_mulVec]
  congr 3
  rw [← Matrix.mul_assoc (g.val.map σ.1)ᴴ, Matrix.mul_nonsing_inv _ hG', Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]

theorem vector_length_natCast_mul (n : ℕ) (x : X.H) (v : Fin N → K) :
    X.columnLength x (fun i => (n : K) * v i) = (n : ℝ) ^ 2 * X.columnLength x v := by
  rw [Setup.columnLength, Setup.columnLength, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : (fun i => σ.1 ((n : K) * v i)) = (n : ℂ) • fun i => σ.1 (v i) := by funext i; simp
  rw [e, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_natCast,
    ← mul_assoc, ← Nat.cast_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Nat.cast_mul, sq]

end ArtinGaloisProofs.z4trunc
