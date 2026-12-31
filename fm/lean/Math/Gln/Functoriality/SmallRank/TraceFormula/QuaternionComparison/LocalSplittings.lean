import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.QuadraticEmbeddings
import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.LocalQuadraticNorms
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
section
open scoped NumberField Quaternion TensorProduct Matrix Classical
open NumberField IsDedekindDomain Matrix CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open HilbertGaloisRepresentation.A (CMQuaternionData)
open UnitarySimilitudeShimura (SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionMatrixModel
variable {d : CMQuaternionData}
def iq {F A : Type} [Field F] [CommRing A] [Algebra F A] (a b : F) (X Y : A) : ℍ[F,a,0,b] →ₗ[F] Matrix (Fin 2) (Fin 2) A where
  toFun x := mq (algebraMap F A a) X Y ![algebraMap F A x.re, algebraMap F A x.imI, algebraMap F A x.imJ, algebraMap F A x.imK]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mq] <;> ring
  map_smul' c x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mq, Algebra.smul_def] <;> ring
def pu (d : CMQuaternionData) (u : Pl d.K) : FiniteAdeles₄ d.F →+* Ew d.K u := (ev u : Ad d.K →+* Ew d.K u).comp (FiniteAdeleInclusion₃ d.F d.K)
theorem cF_eq_map_pu (u : Pl d.K) (M : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)) : cF d u M = M.map (pu d u) := by
  ext i j; rfl
theorem pu_algebraMap (u : Pl d.K) (c : d.F) : pu d u (algebraMap d.F _ c) = fu d u c := (ex_algebraMap_fu u).2 c
theorem pu_upd_of_ne (u : Pl d.K) {v : Pl d.F} (h : und (algebraMap d.F d.K) u ≠ v) (x : FiniteAdeles₄ d.F) (y) :
    pu d u (AutomorphicRepresentationsGL.upd v x y) = pu d u x := by
  change UnitaryTraceComparison.CMClassFieldTheory.fu u (AutomorphicRepresentationsGL.ev _ (AutomorphicRepresentationsGL.upd v x y)) = UnitaryTraceComparison.CMClassFieldTheory.fu u (AutomorphicRepresentationsGL.ev _ x)
  rw [AutomorphicRepresentationsGL.ev_update_ne h]
theorem cF_iq_eq_mq (u : Pl d.K) {a b : d.F} (X Y : FiniteAdeles₄ d.F) (x : ℍ[d.F,a,0,b]) : cF d u (iq a b X Y x) =
    mq (fu d u a) (pu d u X) (pu d u Y) ![fu d u x.re, fu d u x.imI, fu d u x.imJ, fu d u x.imK] := by
  rw [cF_eq_map_pu]
  change (mq _ _ _ _).map (pu d u) = _
  rw [map_mq, pu_algebraMap]
  congr 1
  funext n; fin_cases n <;> simp [pu_algebraMap]
theorem sq_sub_mul_sq_eq_of_ne_under {s : Pl d.K} {a b : d.F} {X Y : FiniteAdeles₄ d.F} (sc : s ≠ conjPlace d.K s)
    (hXY : ∀ u, u ≠ s → u ≠ conjPlace d.K s → (FiniteAdeleInclusion₃ d.F d.K X) u ^ 2 - fu d u a * (FiniteAdeleInclusion₃ d.F d.K Y) u ^ 2 = fu d u b)
    {v : Pl d.F} (hv : v ≠ und (algebraMap d.F d.K) s) :
    X v ^ 2 - algebraMap d.F _ a * Y v ^ 2 = algebraMap d.F (FinitePlaceCompletion v) b := by
  obtain ⟨u, hu⟩ := exists_place_above₅ (algebraMap d.F d.K) v
  obtain ⟨f, hf⟩ := hu.ex
  refine f.injective ?_
  have e := hXY u (fun e => hv (by subst e; exact (placeUnder_eq_of_liesOver₂ hu).symm)) (fun e => hv (by
    have := QuaternionJacquetLanglands.AdelicConjugation₂.liesOver_conjPlace hu; rw [e, cPl_cPl] at this; exact (placeUnder_eq_of_liesOver₂ this).symm))
  rw [Ph_apply_place hf hu, Ph_apply_place hf hu] at e
  simp only [map_sub, map_mul, map_pow, hf.2]
  simpa [HilbertGaloisRepresentation.fu] using e
theorem update_sq_sub_mul_sq_mul_update_inv_eq_one {v₀ : Pl d.F} {a b : d.F} (X Y : FiniteAdeles₄ d.F) (b0 : b ≠ 0)
    (h : ∀ v, v ≠ v₀ → X v ^ 2 - algebraMap d.F _ a * Y v ^ 2 = algebraMap d.F (FinitePlaceCompletion v) b) :
    ((AutomorphicRepresentationsGL.upd v₀ X 1) ^ 2 - algebraMap d.F _ a * (AutomorphicRepresentationsGL.upd v₀ Y 0) ^ 2) * AutomorphicRepresentationsGL.upd v₀ (algebraMap d.F _ b⁻¹) 1 = 1 :=
  AutomorphicRepresentationsGL.ext_ev fun p => by
    by_cases e : p = v₀
    · subst e
      simp [AutomorphicRepresentationsGL.ev_update_self]
    · have := h p e
      simp only [map_mul, map_sub, map_pow, AutomorphicRepresentationsGL.ev_update_ne e, map_one]
      change (X p ^ 2 - algebraMap d.F _ a * Y p ^ 2) * algebraMap d.F (FinitePlaceCompletion p) b⁻¹ = 1
      rw [this, ← map_mul, mul_inv_cancel₀ b0, map_one]
theorem fin (d : CMQuaternionData) (s) (φ₀) (a b : d.F) (hs : SplitE d.E₀ s) (h : IsRamificationPair d s φ₀ a b) (B : Type) [DivisionRing B]
    [Algebra d.K B] (e : B ≃ₐ[d.K] ℍ[d.K, algebraMap d.F d.K a, 0, algebraMap d.F d.K b]) (i : ℍ[d.F,a,0,b] →+* B)
    (hi : ∀ x, e (i x) = ⟨algebraMap _ _ x.re, algebraMap _ _ x.imI, algebraMap _ _ x.imJ, algebraMap _ _ x.imK⟩) :
    (∃ (ψ : ∀ u, u ≠ s → u ≠ conjPlace d.K s → Spl B 2 u) (ι : ℍ[d.F,a,0,b] →ₗ[d.F] Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F)),
      (∀ u h h' x, ψ u h h' (1 ⊗ₜ[d.K] i x) = cF d u (ι x) ∧ (cF d u (ι x)).trace = fu d u (2 * x.re) ∧
        (cF d u (ι x)).det = fu d u (QuaternionNorm.nq x)) ∧
      ∃ (b₀ : Module.Basis (Fin 4) d.F ℍ[d.F,a,0,b]) (b' : Module.Basis (Fin 4) d.K B)
        (b'' : Module.Basis (Fin 4) (FiniteAdeles₄ d.F) (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ d.F))), ∀ n, b' n = i (b₀ n) ∧ b'' n = ι (b₀ n)) ∧
    ∀ u, u = s ∨ u = conjPlace d.K s → ∀ x : LocalAlgebraAt B u, x ≠ 0 → IsUnit x := by
  have sc : s ≠ conjPlace d.K s := fun e => by
    obtain ⟨x, h1, -, h2⟩ := hs
    exact h2 (e ▸ h1)
  have a0 : a ≠ 0 := fun e => by have := h.neg φ₀; simp [e, HilbertGaloisRepresentation.reF] at this
  have b0 : b ≠ 0 := fun e => by have := h.pos; simp [e, HilbertGaloisRepresentation.reF] at this
  have ch : ∀ u : Pl d.K, CharZero (Ew d.K u) := fun u => algebraRat.charZero _
  have fn : ∀ (u : Pl d.K) (c : d.F), c ≠ 0 → fu d u c ≠ 0 := fun u c h0 => (map_ne_zero _).2 h0
  obtain ⟨X₀, Y₀, hXY⟩ := h.nm
  obtain ⟨v₀, hv⟩ : ∃ v, v = und (algebraMap d.F d.K) s := ⟨_, rfl⟩
  have P := LocalQuadraticNorms.places_over_split_place (liesOver_placeBelow₂ (algebraMap d.F d.K) s) sc
  have hu : ∀ u, u ≠ s → u ≠ conjPlace d.K s → und (algebraMap d.F d.K) u ≠ v₀ := fun u g1 g2 e => by
    rcases (P u (hv ▸ e ▸ liesOver_placeBelow₂ (algebraMap d.F d.K) u)).1 with h | h
    exacts [g1 h, g2 h]
  have sol : ∀ u, u ≠ s → u ≠ conjPlace d.K s → pu d u (AutomorphicRepresentationsGL.upd v₀ X₀ 1) ^ 2 -
      fu d u a * pu d u (AutomorphicRepresentationsGL.upd v₀ Y₀ 0) ^ 2 = fu d u b := fun u g1 g2 => by
    rw [pu_upd_of_ne u (hu u g1 g2), pu_upd_of_ne u (hu u g1 g2)]; exact hXY u g1 g2
  choose ψ hψ using fun u (g1 : u ≠ s) (g2 : u ≠ conjPlace d.K s) => spl_m (E := Ew d.K u) e _ _ (fn u a a0) (fn u b b0) (sol u g1 g2)
  obtain ⟨bb, hbb⟩ := bq (A := FiniteAdeles₄ d.F) (a := algebraMap d.F _ a) (h := algebraMap d.F _ 2⁻¹) (a' := algebraMap d.F _ a⁻¹)
    (by rw [← map_ofNat (algebraMap d.F (FiniteAdeles₄ d.F)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one])
    (by rw [← map_mul, mul_inv_cancel₀ a0, map_one])
    (update_sq_sub_mul_sq_mul_update_inv_eq_one (v₀ := v₀) X₀ Y₀ b0 fun v g => sq_sub_mul_sq_eq_of_ne_under sc hXY (hv ▸ g))
  refine ⟨⟨ψ, iq a b (AutomorphicRepresentationsGL.upd v₀ X₀ 1) (AutomorphicRepresentationsGL.upd v₀ Y₀ 0), fun u g1 g2 x => ⟨?_, ?_, ?_⟩, bH a 0 b, bE e, bb,
    fun n => ⟨?_, ?_⟩⟩, fun u hu x x0 => ?_⟩
  · rw [hψ, cF_iq_eq_mq, hi]; rfl
  · rw [cF_iq_eq_mq, trace_splitting_matrix]; simp [map_mul, map_ofNat]
  · rw [cF_iq_eq_mq, det_splitting_matrix, sol u g1 g2]; simp [QuaternionNorm.nq, map_mul]
  · exact e.injective (by rw [map_bE_eq_quaternion_basis, hi, quaternion_basis_apply, quaternion_basis_apply]; fin_cases n <;> ext <;> simp)
  · rw [hbb]; exact (congrArg (mq _ _ _) (coords_bH_eq_single (algebraMap d.F (FiniteAdeles₄ d.F)) a 0 b n)).symm
  · refine unit_m (E := Ew d.K u) e (fun y hy => h.anisotropicAtPair u hu y ?_) x x0
    rw [show fu d u (a * b) = _ from map_mul _ _ _]; exact hy
end HilbertGaloisRepresentation.QuaternionMatrixModel
end
end
section
open scoped NumberField Topology
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero Filter
open AutomorphicRepresentationsGL (RP reE)
open HilbertGaloisRepresentation.A (CMQuaternionData)
open UnitarySimilitudeShimura (SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.QuaternionMatrixModel
section loc
variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))
theorem closed_sq : IsClosed {x : FinitePlaceCompletion v | IsSquare x} := by
  have hO : IsOpen {x : FinitePlaceCompletion v | Valued.v x ≤ 1} := AutomorphicRepresentationsGL.int_open v
  have cl : IsClosed ((fun x : FinitePlaceCompletion v => x * x) '' {x | Valued.v x ≤ 1}) :=
    ((compact_O v).image (continuous_id.mul continuous_id)).isClosed
  have A : ∀ y ∈ closure {x : FinitePlaceCompletion v | IsSquare x}, Valued.v y ≤ 1 → IsSquare y := fun y hy h1 => by
    have sub : {x : FinitePlaceCompletion v | Valued.v x ≤ 1} ∩ {x | IsSquare x} ⊆ (fun x : FinitePlaceCompletion v => x * x) '' {x | Valued.v x ≤ 1} := by
      rintro x ⟨hx, r, rfl⟩
      refine ⟨r, ?_, rfl⟩
      have : Valued.v r ^ 2 ≤ 1 := by rw [sq]; simpa using hx
      exact (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 this
    obtain ⟨r, -, e⟩ := closure_minimal sub cl (hO.inter_closure ⟨h1, hy⟩)
    exact ⟨r, e.symm⟩
  refine isClosed_of_closure_subset fun y hy => ?_
  by_cases h1 : Valued.v y ≤ 1
  · exact A y hy h1
  have y0 : y ≠ 0 := by rintro rfl; simp at h1
  have m : y⁻¹ * y⁻¹ * y ∈ closure {x : FinitePlaceCompletion v | IsSquare x} :=
    map_mem_closure (continuous_const.mul continuous_id) hy fun x ⟨r, hr⟩ => ⟨y⁻¹ * r, by rw [hr]; ring⟩
  rw [mul_assoc, inv_mul_cancel₀ y0, mul_one] at m
  obtain ⟨r, hr⟩ := A _ m (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h1).le)
  have r0 : r ≠ 0 := by rintro rfl; exact inv_ne_zero y0 (by simpa using hr)
  exact ⟨r⁻¹, by rw [← mul_inv, ← hr, inv_inv]⟩
theorem exists_not_isSquare_completion : ∃ m : FinitePlaceCompletion v, ¬ IsSquare m := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  exact ⟨algebraMap k _ π, LocalQuadraticNorms.nsq ((val_alg _ _).trans hπ)⟩
theorem all_sq (S : ∀ t : FinitePlaceCompletion v, IsSquare (t ^ 2 + 1)) : IsSquare (-1 : FinitePlaceCompletion v) := by
  have N : ∀ m : ℕ, IsSquare (m : FinitePlaceCompletion v) := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih
      simpa [hr, sq] using S r
  obtain ⟨p, p0, hp⟩ : ∃ p : ℕ, p ≠ 0 ∧ Valued.v (p : FinitePlaceCompletion v) < 1 := by
    refine ⟨Ideal.absNorm v.asIdeal, fun e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e), ?_⟩
    have := (v.valuation_lt_one_iff_mem (K := k) ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k)).2 (Ideal.absNorm_mem _)
    rw [← val_alg] at this
    simpa using this
  have T : Tendsto (fun n : ℕ => (p : FinitePlaceCompletion v) ^ n - 1) atTop (𝓝 (0 - 1)) :=
    (Valued.tendsto_zero_pow_of_v_lt_one hp).sub_const 1
  rw [zero_sub] at T
  refine (closed_sq v).mem_of_tendsto T (Eventually.of_forall fun n => ?_)
  have := N (p ^ n - 1)
  rwa [Nat.cast_sub (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero p0)), Nat.cast_pow, Nat.cast_one] at this
theorem ex_t0 (c : FinitePlaceCompletion v) (c0 : c ≠ 0) : ∃ t : FinitePlaceCompletion v, ¬ IsSquare (t ^ 2 - c) := by
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  by_contra! H
  obtain ⟨r, hr⟩ := H 0
  have r0 : r ≠ 0 := by rintro rfl; exact c0 (by simpa using hr)
  obtain ⟨w, hw⟩ := all_sq v fun t => by
    obtain ⟨z, hz⟩ := H (r * t)
    exact ⟨z / r, by field_simp; linear_combination hz - hr⟩
  obtain ⟨m, hm⟩ := exists_not_isSquare_completion v
  have m1 : 1 - m ≠ 0 := fun e => hm ⟨1, by linear_combination -e⟩
  obtain ⟨z, hz⟩ := H (r * w * (1 + m) / (1 - m))
  refine hm ⟨z * (1 - m) / (2 * (r * w)), ?_⟩
  have w0 : w ≠ 0 := by rintro rfl; simp at hw
  have e0 : (r * w * (1 + m)) ^ 2 - c * (1 - m) ^ 2 = z * z * (1 - m) ^ 2 := by rw [← hz]; field_simp
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero r0 w0))
    (mul_ne_zero two_ne_zero (mul_ne_zero r0 w0)))]
  linear_combination e0 + (1 - m) ^ 2 * r ^ 2 * hw - (1 - m) ^ 2 * hr
end loc
section ap
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem appr (G : RP F → Set ℝ) (hG : ∀ w, IsOpen (G w)) (hn : ∀ w, (G w).Nonempty) (v₀ : HeightOneSpectrum (𝓞 F))
    {W : Set (FinitePlaceCompletion v₀)} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ a : F, (∀ w, reE w a ∈ G w) ∧ algebraMap F (FinitePlaceCompletion v₀) a ∈ W := by
  choose T hT using hn
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨v, hv⟩ := exists_ne v₀
  have U : (Set.univ.pi G) ×ˢ (AutomorphicRepresentationsGL.ev v₀ ⁻¹' W) ∈ 𝓝 (T, AutomorphicRepresentationsGL.upd v₀ (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ F) t₀) :=
    prod_mem_nhds ((isOpen_set_pi Set.finite_univ fun w _ => hG w).mem_nhds fun w _ => hT w)
      ((hW.preimage (AutomorphicRepresentationsGL.ev_cont v₀)).mem_nhds (by simpa [AutomorphicRepresentationsGL.ev_update_self] using ht₀))
  obtain ⟨a, y, h1, h2⟩ := (QuaternionJacquetLanglands.additiveStrongApproximation_holds₂ F _ _ U).2 v
  refine ⟨a, fun w => h1 w (Set.mem_univ w), ?_⟩
  have e : AutomorphicRepresentationsGL.ev v₀ (AutomorphicRepresentationsGL.upd v 0 y) = 0 := by rw [AutomorphicRepresentationsGL.ev_update_ne hv.symm, map_zero]
  have h3 : AutomorphicRepresentationsGL.ev v₀ (algebraMap F _ a + AutomorphicRepresentationsGL.upd v 0 y) ∈ W := h2
  rw [map_add, e, add_zero] at h3
  exact h3
end ap
variable (d : CMQuaternionData)
theorem ex_e (φ₀ : d.K →+* ℂ) (a : d.F) (δ : d.K) (hδ : star δ = -δ) (h0 : δ ≠ 0) (ha : ∀ φ, reF d φ a < 0) :
    ∃ e : d.F, (reF d φ₀ e) ^ 2 < (φ₀ (algebraMap d.F d.K a * δ ^ 2)).re ∧
      ∀ φ : d.K →+* ℂ, InfinitePlace.mk φ ≠ InfinitePlace.mk φ₀ →
        0 < reF d φ e ∧ (φ (algebraMap d.F d.K a * δ ^ 2)).re < (reF d φ e) ^ 2 := by
  classical
  obtain ⟨ρ, hρ⟩ := (LocalQuadraticNorms.st d).rho
  have re : ∀ (φ : d.K →+* ℂ) (x : d.F), reF d φ x = reE (ρ (.mk φ)) x := hρ
  set c := algebraMap d.F d.K a * δ ^ 2 with hc
  have pos : 0 < (φ₀ c).re := by
    have e1 : starRingEnd ℂ (φ₀ δ) = -φ₀ δ := by
      rw [← map_neg, ← hδ]; exact (IsCMField.complexEmbedding_complexConj d.K φ₀ δ).symm
    have e2 : starRingEnd ℂ (φ₀ (algebraMap d.F d.K a)) = φ₀ (algebraMap d.F d.K a) := by
      conv_rhs => rw [← LocalQuadraticNorms.star_F d a]
      exact (IsCMField.complexEmbedding_complexConj d.K φ₀ _).symm
    have r0 : (φ₀ δ).re = 0 := by
      have := congrArg Complex.re e1
      simp at this; linarith
    have i0 : (φ₀ (algebraMap d.F d.K a)).im = 0 := by
      have := congrArg Complex.im e2
      simp at this; linarith
    have y0 : (φ₀ δ).im ≠ 0 := fun e => (map_ne_zero φ₀).2 h0 (Complex.ext r0 e)
    have := ha φ₀
    rw [HilbertGaloisRepresentation.reF] at this
    rw [hc, map_mul, map_pow, sq]
    simp only [Complex.mul_re, Complex.mul_im, r0, i0]
    have := mul_pos_of_neg_of_neg this (neg_neg_of_pos (mul_self_pos.2 y0))
    nlinarith
  set S : ℝ := ∑ φ : d.K →+* ℂ, |(φ c).re|
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨e, he, -⟩ := appr (F := d.F) (fun w => if w = ρ (.mk φ₀) then {r | r ^ 2 < (φ₀ c).re} else Set.Ioi (S + 1 / 2))
    (fun w => by
      split_ifs
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_Ioi)
    (fun w => by
      split_ifs
      · exact ⟨0, by simpa using pos⟩
      · exact Set.nonempty_Ioi) (Classical.arbitrary _) isOpen_univ Set.univ_nonempty
  refine ⟨e, ?_, fun φ hφ => ?_⟩
  · have := he (ρ (.mk φ₀))
    rw [if_pos rfl] at this
    rwa [re]
  · have := he (ρ (.mk φ))
    rw [if_neg fun g => hφ (ρ.injective g)] at this
    rw [re]
    have h1 : S + 1 / 2 < reE (ρ (.mk φ)) e := this
    have h2 : (φ c).re ≤ S := (le_abs_self _).trans (Finset.single_le_sum (f := fun φ : d.K →+* ℂ => |(φ c).re|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ φ))
    exact ⟨by linarith, by nlinarith⟩
theorem ex_t (s : Pl d.K) (hs : SplitE d.E₀ s) (n : d.F) (hn : ∀ φ, 0 < reF d φ n) :
    ∃ t : d.F, (∀ φ, reF d φ (t ^ 2 - 4 * n) < 0) ∧ ¬ IsSquare (fu d s (t ^ 2 - 4 * n)) := by
  have sc : s ≠ conjPlace d.K s := fun e => by
    obtain ⟨x, h1, -, h2⟩ := hs
    exact h2 (e ▸ h1)
  obtain ⟨ρ, hρ⟩ := (LocalQuadraticNorms.st d).rho
  have re : ∀ (φ : d.K →+* ℂ) (x : d.F), reF d φ x = reE (ρ (.mk φ)) x := hρ
  obtain ⟨-, f, hf, fs⟩ := LocalQuadraticNorms.places_over_split_place (liesOver_placeBelow₂ (algebraMap d.F d.K) s) sc s (liesOver_placeBelow₂ _ s)
  have φ₀ : d.K →+* ℂ := (inferInstance : Nonempty (d.K →+* ℂ)).some
  have n0 : n ≠ 0 := fun e => by have := hn φ₀; simp [e, HilbertGaloisRepresentation.reF] at this
  have : CharZero (FinitePlaceCompletion (und (algebraMap d.F d.K) s)) := algebraRat.charZero _
  have c0 : algebraMap d.F (FinitePlaceCompletion (und (algebraMap d.F d.K) s)) (4 * n) ≠ 0 :=
    (map_ne_zero _).2 (mul_ne_zero (by norm_num) n0)
  obtain ⟨t₀, ht₀⟩ := ex_t0 _ _ c0
  have hp : ∀ w, 0 < 4 * reE w n := fun w => by
    obtain ⟨u, rfl⟩ := ρ.surjective w
    have := hn u.embedding
    rw [re, InfinitePlace.mk_embedding] at this
    linarith
  obtain ⟨t, h1, h2⟩ := appr (F := d.F) (fun w => {r | r ^ 2 < 4 * reE w n})
    (fun w => isOpen_lt (by fun_prop) continuous_const) (fun w => ⟨0, by simpa using hp w⟩) _
    (W := {x | ¬ IsSquare (x ^ 2 - algebraMap d.F _ (4 * n))})
    (((closed_sq _).isOpen_compl).preimage (by fun_prop)) ⟨t₀, ht₀⟩
  refine ⟨t, fun φ => ?_, fun ⟨r, hr⟩ => ?_⟩
  · have := h1 (ρ (.mk φ))
    rw [re]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linarith [this.out]
  · obtain ⟨r', rfl⟩ := fs r
    refine h2 ⟨r', f.injective ?_⟩
    have fe : ∀ z, f (algebraMap d.F _ z) = fu d s z := hf.2
    rw [map_mul f r' r', ← hr]
    simp only [map_sub, map_pow, fe]
end HilbertGaloisRepresentation.QuaternionMatrixModel
end
end
section
open scoped NumberField Quaternion TensorProduct Matrix ComplexOrder ComplexConjugate
open NumberField Matrix CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
open HilbertGaloisRepresentation.A (CMQuaternionData)
open HilbertGaloisRepresentation.QuadraticEmbeddings (Ani central_q)
open HilbertGaloisRepresentation.QuaternionNorm
set_option maxHeartbeats 1600000 in
theorem quaternionAlgebraExists_of_parameters_of_embedding : QuaternionParametersExist → CMFieldEmbedding → QuaternionAlgebraExists := by
  intro hAr hEm d s hs
  obtain ⟨φq⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  set φ₀ : d.K →+* ℂ := φq.comp (algebraMap d.K Qb) with hφ₀
  obtain ⟨a, b, h⟩ := hAr d s φ₀ hs
  obtain ⟨z, hz⟩ : ∃ z : d.K, star z ≠ z := by
    by_contra hc
    push Not at hc
    exact IsCMField.complexConj_ne_one d.K (AlgEquiv.ext hc)
  have hδ : star (z - star z) = -(z - star z) := by simp
  have δ0 : z - star z ≠ 0 := fun h0 => hz (sub_eq_zero.1 h0).symm
  obtain ⟨e, he1, he2⟩ := QuaternionMatrixModel.ex_e d φ₀ a (z - star z) hδ δ0 h.neg
  have sc : s ≠ conjPlace d.K s := fun E => by
    obtain ⟨x, h1, -, h2⟩ := hs
    exact h2 (E ▸ h1)
  have aniS : Ani (fu d s a) (fu d s b) := fun x hx => h.anisotropicAtPair s (Or.inl rfl) x (by rw [map_mul]; exact hx)
  have aniK : Ani (algebraMap d.F d.K a) (algebraMap d.F d.K b) := anisotropic_of_map_anisotropic (algebraMap d.K (Ew d.K s)) aniS
  have ani0 : Ani a b := anisotropic_of_map_anisotropic (algebraMap d.F d.K) aniK
  have G : Gd (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z) :=
    ⟨aniK, star_algebraMap_totallyReal a, star_algebraMap_totallyReal b, star_algebraMap_totallyReal e, hδ, fun h0 => δ0 (by simpa using congrArg QuaternionAlgebra.imI h0)⟩
  have AR := fun φ => arch_ex a b e (z - star z) G φ (h.neg φ) (sgn s φ₀ h he1 he2 φ)
  have ch : CharZero (Ew d.K s) := algebraRat.charZero _
  letI dr := quaternionDivisionRing G.anisotropic₂
  letI sr := twS G
  haveI sm := twM G
  letI dr0 := quaternionDivisionRing ani0
  obtain ⟨ψ₀, hψ₀⟩ := AR φ₀
  obtain ⟨⟨ψf, ιf, hloc, hbas⟩, hdiv⟩ := QuaternionMatrixModel.fin d s φ₀ a b hs h ℍ[d.K,algebraMap d.F d.K a,0,algebraMap d.F d.K b]
    AlgEquiv.refl (im (algebraMap d.F d.K)) fun x => rfl
  have hbq : nq (bq (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z)) =
      algebraMap d.F d.K e ^ 2 - algebraMap d.F d.K a * (z - star z) ^ 2 := by simp [nq, bq]
  refine ⟨
    { B := ℍ[d.K,algebraMap d.F d.K a,0,algebraMap d.F d.K b]
      C := ⟨d.C, ⟨bq _ _ _ _, bi _ _ _ _, bq_mul_bi G, bi_mul_bq_eq_one G⟩, tw_bq_eq_self G⟩
      hC := rfl
      I := ⟨φq, ψ₀, hψ₀⟩
      dat := ⟨central_q (anisotropic_left_ne_zero G.anisotropic₂), QuaternionAlgebra.finrank_eq_four _ _ _, ⟨s, by simp⟩, fun w hw => ?_,
        fun w hw => ⟨ψf w (fun E => hw (by simp [E])) (fun E => hw (by simp [E]))⟩,
        fun w hw => hdiv w (by simpa using hw), fun φ => ⟨(AR φ).choose, (AR φ).choose_spec⟩⟩
      B0 := ℍ[d.F,a,0,b]
      i := im (algebraMap d.F d.K)
      i_alg := im_alg _
      trd := quaternionReducedTrace
      reducedNorm₂ := quaternionReducedNormHom
      cay := cayley_quaternion_mul_trace_sub_eq_reducedNorm
      reducedTraceOne := quaternion_trace_one
      bar := fun x => ?_
      ψ := ψf
      ι := ιf
      ι_loc := hloc
      bas := hbas
      pos := fun φ ψ hA hne => ?_
      ind := ?_
      det := fun φ ψ hA x => ?_
      reducedNormPos := fun φ hne x hx => reducedNorm_pos_of_neg φ (h.neg φ) (h.oth φ hne) x hx
      oth := exists_infinitePlace_ne φ₀
      neg := ⟨⟨0, 0, 1, 0⟩, by simp [quaternionReducedNormHom, nq, reF]; exact h.pos⟩
      emb := fun t n h1 h2 => ?_
      nrm := fun n hn => ?_
      sn := fun x hx => ⟨fun y => commute_iff_mem_span_of_noncentral (anisotropic_left_ne_zero ani0) (anisotropic_right_ne_zero ani0) hx y, not_isSquare_discr_of_anisotropic (fu d s) aniS hx,
        fun x' h1 h2 => conj_u ani0 hx h1 h2⟩ }⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨Ne.symm sc, by simp⟩
    · exact ⟨by rw [cPl_cPl]; exact sc, by simp [cPl_cPl]⟩
  · show tw _ _ _ _ (im (algebraMap d.F d.K) x) * bq _ _ _ _ = bq _ _ _ _ * im (algebraMap d.F d.K) _
    rw [tw, mul_assoc, bi_mul_bq_eq_one G, mul_one, dg0_im _ star_algebraMap_totallyReal]
  · show (ψ (bq (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z))).PosDef
    have herm : (ψ (bq (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z)))ᴴ = ψ (bq (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z)) := (hA.2 (bq (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z))).symm.trans (congrArg ψ (tw_bq_eq_self G))
    have dt := det_tr G.anisotropic₂ φ ψ hA.1 (bq (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z))
    have h3 := he2 φ hne
    refine pd2 herm ?_ ?_
    · rw [dt.1, hbq, re_sq_sub_mul_sq]; linarith
    · rw [dt.2]; simp only [bq]; rw [map_mul, map_ofNat, Ch.phi_F]; simp; linarith
  · show (ψ₀ (bq (algebraMap d.F d.K a) (algebraMap d.F d.K b) (algebraMap d.F d.K e) (z - star z))).det.re < 0
    rw [(det_tr G.anisotropic₂ φ₀ ψ₀ hψ₀.1 _).1, hbq, re_sq_sub_mul_sq]; linarith
  · have dt := det_tr G.anisotropic₂ φ ψ hA.1 (im (algebraMap d.F d.K) x)
    refine ⟨by rw [dt.1, nq_im_eq_map_nq, Ch.phi_F]; rfl, ?_⟩
    rw [dt.2, ← Ch.phi_F]; simp [im_apply, quaternionReducedTrace, map_ofNat]
  · obtain ⟨x, y, w, hxyw⟩ := hEm d s φ₀ a b hs h (t ^ 2 - 4 * n) h1 h2
    exact ⟨_, emb_q hxyw⟩
  · obtain ⟨t, ht1, ht2⟩ := QuaternionMatrixModel.ex_t d s hs n hn
    obtain ⟨x, y, w, hxyw⟩ := hEm d s φ₀ a b hs h (t ^ 2 - 4 * n) ht1 ht2
    exact ⟨_, (emb_q hxyw).2⟩
end HilbertGaloisRepresentation
end
end
