import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part03
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K} {Om : Type} [Field Om] {k : ℕ}

def HasPolesAtMost (D : B.HDiv ka K) (u : Fam ka K k) : Prop := ∀ V t, B.IsUnif V t → (u V).val ∈ BoundedValuationMatrices k V (V.1.valuation t ^ (-D V))
def IsLocallyInCosets (R : Finset (GL (Fin k) K)) (u : Fam ka K k) : Prop := ∀ V, ∃ r ∈ R, r⁻¹ * u V ∈ Kx k V

theorem hasPolesAtMost_mul {D D' : B.HDiv ka K} {u u' : Fam ka K k} (h : HasPolesAtMost D u) (h' : HasPolesAtMost D' u') : HasPolesAtMost (D + D') (u * u') := fun V t ht => by
  have := mul_mem_boundedValuationMatrices (h V t ht) (h' V t ht)
  rwa [← zpow_add₀ (B.Voc_unif_ne_zero V ht), ← neg_add] at this

theorem exists_hasPolesAtMost (hF : B.IsFunField ka K) {I : Type} [Fintype I] (g : I → Fam ka K k) (h : ∀ i, IsAdelicFamily (g i)) : ∃ D, ∀ i, HasPolesAtMost D (g i) := by
  obtain ⟨D, hD⟩ := exists_divisor_bounding_adeles hF (fun (i : I × Fin k × Fin k) V => (g i.1 V).val i.2.1 i.2.2)
    ((Set.finite_iUnion h).subset fun V ⟨i, hi⟩ => Set.mem_iUnion.2 ⟨i.1, fun e => hi ((V.1.valuation_le_one_iff _).1 (mem_boundedValuationMatrices_one_of_mem_Kx e _ _))⟩)
  exact ⟨D, fun i V t ht a b => hD (i, a, b) V t ht⟩

theorem exists_hasPolesAtMost_of_isLocallyInCosets [Finite ka] (hF : B.IsFunField ka K) (R : Finset (GL (Fin k) K)) : ∃ D, ∀ u : Fam ka K k, IsLocallyInCosets R u → HasPolesAtMost D u := by
  obtain ⟨D, hD⟩ := exists_hasPolesAtMost hF (fun r : R => cst r.1) fun r => isAdelicFamily_const hF _
  refine ⟨D, fun u hu V t ht => ?_⟩
  obtain ⟨r, hr, h⟩ := hu V
  have := mul_mem_boundedValuationMatrices (hD ⟨r, hr⟩ V t ht) (mem_boundedValuationMatrices_one_of_mem_Kx h)
  rwa [mul_one, ← Units.val_mul, cst, mul_inv_cancel_left] at this

theorem exists_hasPolesAtMost_nm_tf (h0 : E0) (hX : X.IsValidConstantExtension) (R : Finset (G X k)) (n : ℕ) :
    ∃ D R', ∀ u : ExtendedMatrixFamily X k, IsLocallyInCosets R u → HasPolesAtMost D (nm (tf X) n u) ∧ IsLocallyInCosets R' ((tf X)^[n] u) := by
  have := hX.1
  induction n with
  | zero => exact ⟨0, R, fun u h => ⟨fun V t _ => by simpa [nm] using one_mem_boundedValuationMatrices V, h⟩⟩
  | succ n ih =>
    obtain ⟨D, R', h⟩ := ih
    obtain ⟨D', h'⟩ := exists_hasPolesAtMost_of_isLocallyInCosets hX.2.2.1 R'
    refine ⟨D + D', R'.image (tg X), fun u hu => ⟨?_, fun V => ?_⟩⟩
    · rw [twistedNorm_succ]; exact hasPolesAtMost_mul (h u hu).1 (h' _ (h u hu).2)
    · obtain ⟨r, hr, e⟩ := (h u hu).2 (pl X V)
      refine ⟨_, Finset.mem_image_of_mem _ hr, ?_⟩
      rw [Function.iterate_succ_apply', tf, ← map_inv, ← map_mul]
      exact (twist_mem_maximalCompact_iff h0 hX).2 e

theorem norm_twisted_conj (g : ExtendedMatrixFamily X k) (δ : G X k) (n : ℕ) : nm (tf X) n (g⁻¹ * cst δ * tf X g) = g⁻¹ * cst (nm (tg X) n δ) * (tf X)^[n] g ∧
    (tf X)^[n] (g⁻¹ * cst δ * tf X g) = ((tf X)^[n] g)⁻¹ * cst ((tg X)^[n] δ) * (tf X)^[n + 1] g := by
  induction n with
  | zero => exact ⟨funext fun V => by simp [nm, cst], rfl⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [twistedNorm_succ, twistedNorm_succ, ih.1, ih.2]; funext V; simp [cst, mul_assoc]
    · simp only [Function.iterate_succ_apply'] at ih ⊢
      rw [ih.2]; funext V
      generalize tf X ((tf X)^[n] g) = a, (tf X)^[n] g = b
      simp [tf, cst]

theorem valuation_charpoly_coeff_le {V : P ka K} {t} (ht : B.IsUnif V t) {m : ℤ} {M : Matrix (Fin k) (Fin k) K} (h : M ∈ BoundedValuationMatrices k V (V.1.valuation t ^ (-m))) (i : ℕ) :
    V.1.valuation (M.charpoly.coeff i) ≤ V.1.valuation t ^ (-(k • (m ⊔ 0))) := by
  have h0 := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  have h1 : V.1.valuation (t ^ (m ⊔ 0)) ≤ 1 := by rw [map_zpow₀]; exact zpow_le_one₀ h0 ht.1.le le_sup_right
  obtain ⟨Y, hY⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices (V := V) (y := t ^ (m ⊔ 0) • M) fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_zpow₀]
    refine (mul_le_mul' le_rfl (h a b)).trans ?_
    rw [← zpow_add₀ h0.ne']
    exact zpow_le_one₀ h0 ht.1.le (by omega)
  have e := congrArg (fun p => V.1.valuation (p.coeff i)) (charpoly_smul_comp₂ (t ^ (m ⊔ 0)) M)
  simp only [comp_C_mul_X_coeff, ← C_pow, coeff_C_mul, map_mul] at e
  rw [← hY, RingHom.mapMatrix_apply, charpoly_map, coeff_map, map_pow, map_pow] at e
  have h2 := e ▸ mul_le_one' ((V.1.valuation_le_one_iff _).2 (Y.charpoly.coeff i).2) (pow_le_one' h1 i)
  rw [map_zpow₀, ← zpow_natCast, ← _root_.zpow_mul] at h2
  rw [_root_.zpow_neg, nsmul_eq_mul, mul_comm, ← mul_one (_⁻¹), le_inv_mul_iff₀ (zpow_pos h0 _)]
  exact h2

theorem finite_riemannRoch_space [Finite ka] (hF : B.IsFunField ka K) (D : B.HDiv ka K) : {f | B.InL D f}.Finite := by
  have := (FunctionFieldLFunctionRoots.base_holds _ _ hF).2.1 D
  have : Finite (B.LSp D) := Module.finite_of_finite ka
  exact (Set.toFinite (B.LSp D : Set K)).subset Submodule.subset_span

theorem exists_isLocallyInCosets_support (h0 : E0) (hB : ClosureApproximationDescent) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N T} {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) :
    ∃ R, ∀ u, IsAdelicFamily u → Φ u ≠ 0 → IsLocallyInCosets R u := by
  choose! S hS using fun x hx => (H.2.2.1 x hx).2
  refine ⟨insert 1 (T.biUnion S), fun u hu h V => ?_⟩
  choose c hc using fun x => (hB ka K X ℚ k hX hk x (N x) (H.1 x)).2.1 u
  rw [H.2.2.2 u c hu hc] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, hx, -⟩ := ((h0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
  by_cases e : x ∈ T
  · obtain ⟨t, ht, h3⟩ := hS x e _ (Finset.prod_ne_zero_iff.1 h2 x e)
    refine ⟨t, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, e, ht⟩), ?_⟩
    simpa [mul_assoc] using mul_mem (mem_kb_iff_cong.1 h3 V hx).1 (hc x V hx).1
  · refine ⟨1, Finset.mem_insert_self _ _, ?_⟩
    simpa using mul_mem (mem_kb_iff_cong.1 (h1 x e) V hx).1 (hc x V hx).1

theorem supportedCharpolySet_of_premises : E0 → ClosureApproximationDescent → SupportedCharpolySet := fun h0 hB ka K _ _ _ X Om _ _ k hX hk N T Φ Φx H => by
  have := hX.1
  have hF := hX.2.2.1
  obtain ⟨R, hR⟩ := exists_isLocallyInCosets_support h0 hB hX hk H
  refine ⟨?_, fun g g' hg hg' => ?_⟩
  · obtain ⟨D, R', hD⟩ := exists_hasPolesAtMost_nm_tf h0 hX R X.n
    refine Set.Finite.of_finite_image (f := fun Q (i : Fin (k + 1)) => Q.coeff i)
      ((Set.Finite.pi' fun _ => finite_riemannRoch_space hF (k • (D ⊔ 0))).subset ?_) ?_
    · rintro _ ⟨_, ⟨δ, ⟨g, hg, h⟩, rfl⟩, rfl⟩ i V t ht
      have h1 := (hD _ (hR _ (isAdelicFamily_mul₂ (isAdelicFamily_mul₂ (isAdelicFamily_inv₂ hg) (isAdelicFamily_const hF δ)) (ad_tf h0 hX hg)) h)).1 V t ht
      rw [(norm_twisted_conj g δ _).1, (spectralTwistedFrobenius_of_premises h0 ka K X ℚ k hX hk g g).2.1] at h1
      have h2 := valuation_charpoly_coeff_le ht h1 i
      rw [show ((g⁻¹ * cst (nm (tg X) X.n δ) * g : ExtendedMatrixFamily X k) V).val.charpoly = (TwistedNorm₃ X δ).val.charpoly by rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj']; rfl] at h2
      exact h2
    · rintro _ ⟨δ, -, rfl⟩ _ ⟨δ', -, rfl⟩ e
      exact (ext_iff_natDegree_le (n := k) (by simp) (by simp)).2 fun i hi => congrFun e ⟨i, by omega⟩
  · obtain ⟨D, hD⟩ := exists_hasPolesAtMost_of_isLocallyInCosets hF R
    obtain ⟨E, hE⟩ := exists_hasPolesAtMost hF (fun _ : Unit => g) fun _ => hg
    obtain ⟨E', hE'⟩ := exists_hasPolesAtMost hF (fun _ : Unit => g'⁻¹) fun _ => isAdelicFamily_inv₂ hg'
    refine Set.Finite.of_finite_image (f := fun δ (i : Fin k × Fin k) => δ.val i.1 i.2)
      ((Set.Finite.pi' fun _ => finite_riemannRoch_space hF (E + D + E')).subset ?_) fun a _ b _ e => Units.ext (Matrix.ext fun i j => congrFun e (i, j))
    rintro _ ⟨δ, h, rfl⟩ i V t ht
    have h1 := hasPolesAtMost_mul (hasPolesAtMost_mul (hE ()) (hD _ (hR _ (isAdelicFamily_mul₂ (isAdelicFamily_mul₂ (isAdelicFamily_inv₂ hg) (isAdelicFamily_const hF δ)) hg') h))) (hE' ())
    rw [show g * (g⁻¹ * cst δ * g') * g'⁻¹ = cst δ by group] at h1
    exact h1 V t ht i.1 i.2
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
