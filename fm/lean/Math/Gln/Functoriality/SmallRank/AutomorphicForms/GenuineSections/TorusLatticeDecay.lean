import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.WhittakerDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.LatticeCoverIntegrals
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LatticeCoverIntegrals
open AdelicSymplecticBasics AdelicThetaCover
variable {n : ℕ}
section cum
variable {A : Type} [CommGroup A]
def cu : (Fin n → A) →* (Fin n → A) where
  toFun α j := ∏ i ∈ Finset.Ici j, α i
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [Finset.prod_mul_distrib]
theorem cumulativeProd_step (α : Fin n → A) {i j : Fin n} (h : (j : ℕ) = i + 1) : cu α i = α i * cu α j := by
  have : Finset.Ici i = insert i (Finset.Ici j) := by
    ext a; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  show ∏ k ∈ _, _ = _
  rw [this, Finset.prod_insert (by simp only [Finset.mem_Ici, Fin.le_def]; omega)]; rfl
theorem cumulativeProd_last (α : Fin n → A) {i : Fin n} (h : (i : ℕ) + 1 = n) : cu α i = α i := by
  have : Finset.Ici i = {i} := by
    ext a; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  show ∏ k ∈ _, _ = _
  rw [this, Finset.prod_singleton]
theorem cumulativeProd_surjective (t : Fin n → A) : ∃ α, cu α = t := by
  refine ⟨fun i => if h : i.1 + 1 < n then t i / t ⟨i + 1, h⟩ else t i, ?_⟩
  have : ∀ k (i : Fin n), i.1 + k + 1 = n → cu (fun i : Fin n => if h : i.1 + 1 < n then t i / t ⟨i + 1, h⟩
      else t i) i = t i := by
    intro k
    induction k with
    | zero => intro i h; rw [cumulativeProd_last _ h, dif_neg (by omega)]
    | succ k ih =>
      intro i h
      have h' : i.1 + 1 < n := by omega
      rw [cumulativeProd_step _ (j := ⟨i + 1, h'⟩) rfl, ih _ (by simp only; omega), dif_pos h', div_mul_cancel]
  exact funext fun i => this (n - 1 - i) i (by omega)
end cum
section loc
theorem iwasawa_unipotent_mul_torus_eq_siegel_form {A : Type} [CommRing A] {x k : Sp n A} (hx : x ∈ unipotentRadicalSp (wtB n) A) (t : Fin n → Aˣ) :
    ∃ u b, UniT u ∧ x * mS (dg t) * k = mS (u * dg t) * nS b * k := by
  obtain ⟨u, b, hu, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hx
  exact ⟨u, _, hu, by rw [mul_assoc (mS u), siegelUnipotent_mul_siegelLevi, siegelLevi_mul, ← mul_assoc (mS u)]⟩
theorem norm_realWeil_mul_pow_le {α : ℝ} (N : MpR n α) (Φ : SchwartzMap (Fin n → ℝ) ℂ) (A : ℕ) : ∃ C, ∀ y a b, ∀ k ∈ Kre n,
    N.pr y = mS a * nS b * k → ∀ x, ‖N.ω y Φ x‖ * ‖x ᵥ* a.val‖ ^ A ≤ C * |a.val.det| ^ (1 / 2 : ℝ) := by
  let s : N.G → ℝ := fun y => SchwartzMap.seminorm ℂ A 0 (N.ω y Φ)
  have sc : Continuous s := ((schwartz_withSeminorms ℂ (Fin n → ℝ) ℂ).continuous_seminorm (A, 0)).comp
    (N.ω_cont.comp (continuous_id.prodMk continuous_const))
  have se (y) : s (Function.surjInv N.surj (N.pr y)) = s y := by
    rcases realMetaplectic_eq_or_eq_center_mul N (Function.surjInv_eq N.surj (N.pr y)) with e | e <;> rw [e]
    simp only [s, map_mul, Module.End.mul_apply, N.weilRep_central_eq_neg, map_neg_eq_map]
  have : Continuous fun g => s (Function.surjInv N.surj g) :=
    (N.cov.isOpenMap.isQuotientMap N.cov.continuous N.surj).continuous_iff.2 (by
      convert sc using 1; exact funext se)
  obtain ⟨C, hC⟩ := Kre_compact.bddAbove_image this.continuousOn
  refine ⟨C, fun y a b k hk e x => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, y = N.mt a * (N.nt b * z) := ⟨(N.mt a * N.nt b)⁻¹ * y, by group⟩
  have hz : N.pr z = k := by
    simpa only [map_mul, N.proj_auxMap_eq, N.proj_unipotentLift, mul_assoc, mul_right_inj] using e
  have h1 : s z ≤ C := by rw [← se, hz]; exact hC ⟨k, hk, rfl⟩
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℂ (N.ω z Φ) A (x ᵥ* a.val)
  simp only [map_mul, Module.End.mul_apply, N.ω_m, N.ω_n, norm_mul, norm_inv, N.γψ_norm _ a.det_ne_zero,
    inv_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have k1 (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * r)‖ = 1 := by
    rw [← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * r)]; congr 2; push_cast; ring
  rw [k1, one_mul, abs_of_nonneg (by positivity), mul_assoc, mul_comm C, mul_comm ‖_‖]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
theorem exists_finite_weil_decay_bound {F : Type} [Field F] [NumberField F] {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
    (Φ : SchwartzBruhatSpace n v) (A : ℕ) : ∃ C, ∀ y a b, ∀ k ∈ Kv n v, N.pr y = mS a * nS b * k → ∀ x,
    ‖(N.ω y Φ).1 x‖ * ‖x ᵥ* a.val‖ ^ A ≤ C * ‖a.val.det‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨L, hL⟩ := omega_bd N Φ
  have := residueCard_pos₃ v
  refine ⟨qv v ^ L * (qv v ^ L) ^ A, fun y a b k hk e x => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, y = N.mt a * (N.nt b * z) := ⟨(N.mt a * N.nt b)⁻¹ * y, by group⟩
  have hz : N.pr z = k := by
    simpa only [map_mul, N.proj_auxMap_eq, N.proj_unipotentLift, mul_assoc, mul_right_inj] using e
  obtain ⟨h1, h2⟩ := hL z (hz ▸ hk) (x ᵥ* a.val)
  simp only [map_mul, Module.End.mul_apply, N.ω_m, N.ω_n, norm_mul, norm_inv, N.γψ_norm _ a.det_ne_zero,
    inv_one, one_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe]
  rw [abs_of_nonneg (by positivity), mul_assoc, mul_comm (_ * _ ^ A)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h0 : (N.ω z Φ).1 (x ᵥ* a.val) = 0
  · rw [h0]; simp only [norm_zero, zero_mul]; positivity
  · have := h2 h0
    gcongr
theorem last_le {A : Type} [NormedCommRing A] {u : GL (Fin n) A} (hu : UniT u) (t : Fin n → Aˣ) {i : Fin n}
    (h : (i : ℕ) + 1 = n) : ‖(t i).val‖ ≤ ‖eA n A ᵥ* (u * dg t).val‖ := by
  rw [Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul hu, diagonalGL_val]
  refine le_of_eq_of_le ?_ (norm_le_pi_norm _ i)
  rw [vecMul_diagonal, eA, if_pos h, one_mul]
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
abbrev SemilocalPlace (S0 : Finset (Pl F)) := InfinitePlace F ⊕ S0
def nr : SemilocalPlace S0 → RR F S0 → ℝ := Sum.elim (fun w x => |x.1 w|) fun v x => ‖x.2 v‖
def nU (p : SemilocalPlace S0) : (RR F S0)ˣ →* ℝ where
  toFun x := nr p x.val
  map_one' := by cases p <;> simp [nr]
  map_mul' _ _ := by cases p <;> simp [nr]
theorem nr_nonneg (p : SemilocalPlace S0) (x) : 0 ≤ nr p x := by cases p <;> simp [nr]
theorem unitNorm_pos (p : SemilocalPlace S0) (x) : 0 < nU p x :=
  (nr_nonneg p _).lt_of_ne' (left_ne_zero_of_mul_eq_one
    (show nU p x * nU p x⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]))
theorem norm_le_nr {x : RR F S0} {R : ℝ} (h0 : 0 ≤ R) (h : ∀ p, nr p x ≤ R) : ‖x‖ ≤ R :=
  max_le ((pi_norm_le_iff_of_nonneg h0).2 fun w => h (.inl w)) ((pi_norm_le_iff_of_nonneg h0).2 fun w => h (.inr w))
theorem semilocalAbs_nr (x : RR F S0) : semilocalAbs F S0 x = ∏ p, nr p x := by rw [Fintype.prod_sum_type]; rfl
def bs : SemilocalPlace S0 → ℝ := Sum.elim (fun _ => 2) fun v => qv v.1
theorem one_lt_placeBase (p : SemilocalPlace S0) : 1 < bs p := by
  cases p
  · exact one_lt_two
  · exact one_lt_residueCard₇ _
def mkU (a : InfinitePlace F → ℝˣ) (b : ∀ v : S0, (Fv F v.1)ˣ) : (RR F S0)ˣ :=
  ⟨(fun w => a w, fun v => b v), (fun w => ↑(a w)⁻¹, fun v => ↑(b v)⁻¹),
    Prod.ext (funext fun _ => Units.mul_inv _) (funext fun _ => Units.mul_inv _),
    Prod.ext (funext fun _ => Units.inv_mul _) (funext fun _ => Units.inv_mul _)⟩
open Classical in
def un : SemilocalPlace S0 → (RR F S0)ˣ := Sum.elim (fun w => mkU (Pi.mulSingle w (Units.mk0 2 two_ne_zero)) 1)
  fun v => mkU 1 (Pi.mulSingle v (unif v.1)⁻¹)
open Classical in
theorem unitNorm_placeUnit (p q : SemilocalPlace S0) : nU p (un q) = if p = q then bs p else 1 := by
  rcases p with w | v <;> rcases q with w' | v'
  · by_cases h : w = w'
    · subst h; simp [nU, nr, un, mkU, bs]
    · simp [nU, nr, un, mkU, h]
  · simp [nU, nr, un, mkU]
  · simp [nU, nr, un, mkU]
  · by_cases h : v = v'
    · subst h; simp [nU, nr, un, mkU, bs, norm_unif]
    · simp [nU, nr, un, mkU, h]
def lat (k : Fin n × SemilocalPlace S0 → ℤ) : Fin n → (RR F S0)ˣ := ∏ i, Pi.mulSingle i.1 (un i.2) ^ k i
theorem map_lat {H : Type} [DivisionCommMonoid H] (χ : (Fin n → (RR F S0)ˣ) →* H) (k) :
    χ (lat k) = ∏ i, χ (Pi.mulSingle i.1 (un i.2)) ^ k i := by simp [lat, map_prod, map_zpow]
theorem unitNorm_torusLattice (k : Fin n × SemilocalPlace S0 → ℤ) (i p) : nU p (lat k i) = bs p ^ k (i, p) := by
  classical
  refine (map_lat ((nU p).comp (Pi.evalMonoidHom _ i)) k).trans ?_
  rw [Finset.prod_eq_single (i, p) ?_ (by simp)]
  · simp [unitNorm_placeUnit]
  · rintro ⟨j, q⟩ - h
    by_cases e : i = j
    · subst e
      have : p ≠ q := fun e => h (by rw [e])
      simp [unitNorm_placeUnit, this]
    · simp [e]
theorem exists_lat (α : Fin n → (RR F S0)ˣ) : ∃ k α0, α = lat k * α0 ∧ ∀ i p, 1 ≤ nU p (α0 i) ∧ nU p (α0 i) ≤ bs p := by
  choose k hk using fun i : Fin n × SemilocalPlace S0 => exists_mem_Ico_zpow (unitNorm_pos i.2 (α i.1)) (one_lt_placeBase i.2)
  refine ⟨k, (lat k)⁻¹ * α, by simp, fun i p => ?_⟩
  have := one_lt_placeBase p
  have h0 : 0 < bs p ^ k (i, p) := by positivity
  rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, unitNorm_torusLattice, le_inv_mul_iff₀ h0, inv_mul_le_iff₀ h0, mul_one,
    ← zpow_add_one₀ (by positivity)]
  exact ⟨(hk (i, p)).1, (hk (i, p)).2.le⟩
def mR : GL (Fin n) (RR F S0) →* SAdicSymplecticGroup F S0 n := (MonoidHom.fst _ _).comp (adelicSiegelLeviHom.comp (MonoidHom.inl _ _))
theorem continuous_semilocalSiegelLevi : Continuous (mR : GL (Fin n) (RR F S0) → _) :=
  (continuous_pi fun w => continuous_siegelLevi₂.comp (glMap_cont (f := evR w) ((continuous_apply w).comp continuous_fst))).prodMk
    (continuous_pi fun w => continuous_siegelLevi₂.comp (glMap_cont (f := evS w) ((continuous_apply w).comp continuous_snd)))
def TorusAbsDet : (Fin n → (RR F S0)ˣ) →* ℝ where
  toFun t := abDet ((dg t, 1) : AdelicGL F S0 (Fin n))
  map_one' := by rw [diagonalGL_one₃]; exact abDet_one
  map_mul' _ _ := by rw [← abDet_mul, diagonalGL_mul₂]; simp
theorem DT_eq_prod_nU (t : Fin n → (RR F S0)ˣ) : TorusAbsDet t = ∏ p, ∏ i, nU p (t i) := by
  simp only [← map_prod]
  show semilocalAbs F S0 _ * finiteAdelicAbs F S0 _ = _
  rw [semilocalAbs_nr, det_diagonalGL₂, ← Units.coe_prod]
  simp only [Units.val_one, det_one, finiteAdelicAbs_one, mul_one]; rfl
theorem one_lt_torusAbsDet_mulSingle (i : Fin n) (p : SemilocalPlace S0) : 1 < TorusAbsDet (cu (Pi.mulSingle i (un p))) := by
  classical
  have h (q j) : nU q (cu (Pi.mulSingle i (un p) : Fin n → _) j) = if j ≤ i ∧ q = p then bs q else 1 := by
    show nU q (∏ a ∈ _, _) = _
    by_cases e : j ≤ i
    · rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp [e])]; simp [unitNorm_placeUnit, e]
    · rw [Finset.prod_eq_one fun a ha => Pi.mulSingle_eq_of_ne (by rintro rfl; exact e (by simpa using ha)) _]
      simp [e]
  have h1 (q j) : 1 ≤ nU q (cu (Pi.mulSingle i (un p) : Fin n → _) j) := by
    rw [h]; split_ifs; exacts [(one_lt_placeBase _).le, le_rfl]
  rw [DT_eq_prod_nU, ← Finset.prod_product']
  have := Finset.prod_lt_prod₀ (s := Finset.univ ×ˢ Finset.univ) (f := fun _ : SemilocalPlace S0 × Fin n => (1 : ℝ))
    (fun _ _ => one_pos) (fun x _ => h1 x.1 x.2) ⟨(p, i), by simp, by simpa [h] using one_lt_placeBase p⟩
  simpa only [Finset.prod_const_one] using this
theorem mem_semilocalUnipotent_iff {g : SAdicSymplecticGroup F S0 n} : g ∈ SemilocalUnipotent S0 n ↔ ((g, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n) := by
  let H : Subgroup (SAdicSymplecticGroup F S0 n) := (adelicUnipotentRadicalSp S0 (wtB n)).comap (MonoidHom.inl (SAdicSymplecticGroup F S0 n) (FiniteAdelicSymplecticGroup F S0 n))
  have : SemilocalUnipotent S0 n = H := H.closure_eq
  rw [this]; rfl
theorem mem_semilocalUnipotent_iff_forall_place {g : SAdicSymplecticGroup F S0 n} : g ∈ SemilocalUnipotent S0 n ↔
    (∀ w, g.1 w ∈ unipotentRadicalSp (wtB n) ℝ) ∧ ∀ v, g.2 v ∈ unipotentRadicalSp (wtB n) (Fv F v.1) := by
  rw [mem_semilocalUnipotent_iff, mem_adelicRadicalSp_iff_unipotentRadicalSp]; simp
theorem borel_iwasawa_decomposition (g : SAdicSymplecticGroup F S0 n) : ∃ u t, UniT u ∧ ∃ u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∃ κ ∈ AdelicMaximalCompactSp S0 n,
    g = (mA (u * dg t, 1) * u' * κ).1 := by
  choose x T k hk e using fun w => HeightCountXiIntegral.iwasawa_decomposition_sp_real (g.1 w)
  choose x' hx' μ k' hk' e' using fun v : S0 => iwasawa_decomposition_symplectic_local (g.2 v)
  choose u b hu e1 using fun w => iwasawa_unipotent_mul_torus_eq_siegel_form (k := k w) (x w).2 fun i => Units.mk0 (Real.exp (T w i)) (Real.exp_ne_zero _)
  choose u' b' hu' e2 using fun v : S0 => iwasawa_unipotent_mul_torus_eq_siegel_form (k := k' v) (hx' v) fun i => unif v.1 ^ μ v i
  obtain ⟨U, h1, h2⟩ := exists_semilocalGL_of_components u u'
  refine ⟨U, fun i => mkU (fun w => Units.mk0 (Real.exp (T w i)) (Real.exp_ne_zero _)) fun v => unif v.1 ^ μ v i,
    fun i j hij => Prod.ext (funext fun w => ?_) (funext fun v => ?_),
    ((fun w => nS (b w), fun v => nS (b' v)), 1), mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩,
      fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, one_mem _⟩, ((k, k'), 1), ⟨hk, hk', one_mem _⟩,
    Prod.ext (funext fun w => ?_) (funext fun v => ?_)⟩
  · have := hu w i j hij
    rw [← h1] at this
    refine this.trans ?_
    simp only [one_apply]; split_ifs <;> rfl
  · have := hu' v i j hij
    rw [← h2] at this
    refine this.trans ?_
    simp only [one_apply]; split_ifs <;> rfl
  · rw [e, ← mul_assoc]
    refine (e1 w).trans ?_
    show _ = mS (GeneralLinearGroup.map (evR w) _) * _ * _
    rw [map_mul, h1, map_diagonalGL₂]; rfl
  · rw [e']
    refine (e2 v).trans ?_
    show _ = mS (GeneralLinearGroup.map (evS v) _) * _ * _
    rw [map_mul, h2, map_diagonalGL₂]; rfl
end SymplecticTransfer.LatticeCoverIntegrals
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LatticeCoverIntegrals
open AdelicSymplecticBasics AdelicThetaCover
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {ψ : GlobalAddCharacter F S0}
  {C : SemilocalMetaplecticCovers ψ n} {l : LeviMeasureData F S0 n}
theorem isClosed_semilocalUnipotent : IsClosed (SemilocalUnipotent (F := F) S0 n : Set (SAdicSymplecticGroup F S0 n)) := by
  have : (SemilocalUnipotent (F := F) S0 n : Set (SAdicSymplecticGroup F S0 n)) = (fun g => (g, 1)) ⁻¹' (adelicUnipotentRadicalSp S0 (wtB n) : Set (GA F S0 n)) :=
    Set.ext fun _ => mem_semilocalUnipotent_iff
  rw [this]; exact (isClosed_adelicRadicalSp _).preimage (by fun_prop)
instance NR_LC : LocallyCompactSpace (SemilocalUnipotent (F := F) S0 n) := locallyCompactSpace_closed_subgroup isClosed_semilocalUnipotent
def UnipotentProductEquiv (S0 : Finset (Pl F)) (n : ℕ) :
    ((InfinitePlace F → unipotentRadicalSp (wtB n) ℝ) × ((v : S0) → unipotentRadicalSp (wtB n) (Fv F v.1))) ≃ₜ* SemilocalUnipotent S0 n where
  invFun g := (fun w => ⟨g.1.1 w, (mem_semilocalUnipotent_iff_forall_place.1 g.2).1 w⟩, fun v => ⟨g.1.2 v, (mem_semilocalUnipotent_iff_forall_place.1 g.2).2 v⟩)
  toFun x := ⟨(fun w => x.1 w, fun v => x.2 v), mem_semilocalUnipotent_iff_forall_place.2 ⟨fun w => (x.1 w).2, fun v => (x.2 v).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem semilocalUnipotent_haar_right_invariant {m : SymplecticMeasureData F S0 n} (h : InMeas m) : (haarAny (SemilocalUnipotent (F := F) S0 n)).IsMulRightInvariant := by
  let ν1 := fun _ : InfinitePlace F => haarAny (unipotentRadicalSp (n := n) (wtB n) ℝ)
  let ν2 := fun v : S0 => haarAny (unipotentRadicalSp (n := n) (wtB n) (Fv F v.1))
  have i1 : ∀ w, (ν1 w).IsMulRightInvariant := fun _ => h.2.2.2.2.2.1 _ _ inferInstance
  have : ∀ v, (ν2 v).IsMulRightInvariant := fun _ => h.2.2.2.2.2.2.1 _ _ _ inferInstance
  have : (Measure.pi ν1).IsHaarMeasure := inferInstance
  have : (Measure.pi ν2).IsHaarMeasure := inferInstance
  have : (Measure.pi ν1).IsMulRightInvariant := @Measure.pi.isMulRightInvariant _ _ _ _ ν1 _ _ _ i1
  have : (Measure.pi ν2).IsMulRightInvariant := inferInstance
  have := Measure.prod.instIsMulRightInvariant (μ := Measure.pi ν1) (ν := Measure.pi ν2)
  have := Measure.prod.instIsHaarMeasure (Measure.pi ν1) (Measure.pi ν2)
  have := (UnipotentProductEquiv S0 n).isHaarMeasure_map ((Measure.pi ν1).prod (Measure.pi ν2))
  have : (((Measure.pi ν1).prod (Measure.pi ν2)).map (UnipotentProductEquiv S0 n)).IsMulRightInvariant :=
    ⟨fun g => by
      obtain ⟨x, rfl⟩ := (UnipotentProductEquiv S0 n).surjective g
      have hm : Measurable (UnipotentProductEquiv (F := F) S0 n) := (UnipotentProductEquiv S0 n).continuous.measurable
      conv_rhs => rw [← map_mul_right_eq_self ((Measure.pi ν1).prod (Measure.pi ν2)) x]
      rw [Measure.map_map (measurable_mul_const _) hm, Measure.map_map hm (measurable_mul_const _)]
      congr 1⟩
  obtain ⟨c, -, e⟩ := haar_eq_smul (haarAny (SemilocalUnipotent (F := F) S0 n))
    (((Measure.pi ν1).prod (Measure.pi ν2)).map (UnipotentProductEquiv S0 n))
  rw [e]; infer_instance
theorem βR_spec {m : SymplecticMeasureData F S0 n} (h : InMeas m) (hb : InBruhat) : Continuous (βR (F := F) S0 n) ∧
    ∀ x, ∫⁻ a : SemilocalUnipotent (F := F) S0 n, βR S0 n (a.1 * x) ∂haarAny _ = 1 :=
  Classical.epsilon_spec (hb _ (SemilocalUnipotent S0 n) isClosed_semilocalUnipotent _ inferInstance (semilocalUnipotent_haar_right_invariant h))
theorem absDet_unitriangular_mul_diagonal {u : GL (Fin n) (RR F S0)} (hu : UniT u) (t) :
    abDet ((u * dg t, 1) : AdelicGL F S0 (Fin n)) = TorusAbsDet t := by
  show semilocalAbs F S0 _ * _ = semilocalAbs F S0 _ * _
  rw [Units.val_mul, det_mul, hu.det, one_mul]
theorem weil_decay_le_sqrt_torusAbsDet (ΦR : C.S) (p : SemilocalPlace S0) (A : ℕ) : ∃ B, ∀ u t, UniT u → ∀ u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ κ ∈ AdelicMaximalCompactSp S0 n, ∀ y,
    C.pr y = (mA (u * dg t, 1) * u' * κ).1 → ∀ i : Fin n, (i : ℕ) + 1 = n →
      ‖ωR C ΦR y (eA n F)‖ * nU p (t i) ^ A ≤ B * TorusAbsDet t ^ (1 / 2 : ℝ) := by
  classical
  choose B1 h1 using fun w => norm_realWeil_mul_pow_le (C.re w) (ΦR.1 w) (if Sum.inl w = p then A else 0)
  choose B2 h2 using fun v => exists_finite_weil_decay_bound (C.fin v) (ΦR.2 v) (if Sum.inr v = p then A else 0)
  refine ⟨(∏ w, B1 w) * ∏ v, B2 v, fun u t hu u' hu' κ hκ y e i hi => ?_⟩
  obtain ⟨b1, b2, -⟩ := exists_siegelUnipotent_components_of_mem_radical hu'
  have e0 : nU p (t i) ^ A = ∏ q, nU q (t i) ^ (if q = p then A else 0) := by
    rw [Finset.prod_eq_single p (fun q _ hq => by simp [hq]) (by simp), if_pos rfl]
  have e1 : TorusAbsDet t ^ (1 / 2 : ℝ) = ∏ q, nr q (u * dg t).val.det ^ (1 / 2 : ℝ) := by
    rw [Real.finsetProd_rpow _ _ fun q _ => nr_nonneg _ _, ← semilocalAbs_nr, ← absDet_unitriangular_mul_diagonal hu, abDet]
    simp only [Units.val_one, det_one, finiteAdelicAbs_one, mul_one]
  rw [e0, e1, Fintype.prod_sum_type, Fintype.prod_sum_type, ωR, norm_mul, norm_prod, norm_prod, mul_mul_mul_comm,
    mul_mul_mul_comm (∏ w, B1 w), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  have n0 (q) (k : ℕ) : 0 ≤ nU q (t i) ^ k := pow_nonneg (unitNorm_pos _ _).le _
  have a1 (w) : ‖(C.re w).ω (y.1 w) (ΦR.1 w) fun i => re w (eA n F i)‖ * nU (.inl w) (t i) ^
      (if Sum.inl w = p then A else 0) ≤ B1 w * nr (.inl w) (u * dg t).val.det ^ (1 / 2 : ℝ) := by
    obtain ⟨b, hb⟩ := b1 w
    have := h1 w (y.1 w) (GeneralLinearGroup.map (evR w) (u * dg t)) b _ (hκ.1 w)
      (by rw [← hb]; exact congrFun (congrArg Prod.fst e) w) (eA n ℝ)
    rw [lastBasisVector_map]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (unitNorm_pos _ _).le ?_ _) (norm_nonneg _))
      (this.trans_eq ?_)
    · rw [map_mul, map_diagonalGL₂]; exact last_le (hu.map (evR w)) (fun i => Units.map (evR w).toMonoidHom (t i)) hi
    · congr 2; exact congrArg abs (RingHom.map_det (evR w) _).symm
  have a2 (v) : ‖((C.fin v).ω (y.2 v) (ΦR.2 v)).1 fun i => toV v.1 (eA n F i)‖ * nU (.inr v) (t i) ^
      (if Sum.inr v = p then A else 0) ≤ B2 v * nr (.inr v) (u * dg t).val.det ^ (1 / 2 : ℝ) := by
    obtain ⟨b, hb⟩ := b2 v
    have := h2 v (y.2 v) (GeneralLinearGroup.map (evS v) (u * dg t)) b _ (hκ.2.1 v)
      (by rw [← hb]; exact congrFun (congrArg Prod.snd e) v) (eA n _)
    rw [lastBasisVector_map]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (unitNorm_pos _ _).le ?_ _) (norm_nonneg _))
      (this.trans_eq ?_)
    · rw [map_mul, map_diagonalGL₂]; exact last_le (hu.map (evS v)) (fun i => Units.map (evS v).toMonoidHom (t i)) hi
    · congr 2; exact congrArg norm (RingHom.map_det (evS v) _).symm
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (n0 _ _)) fun w _ => a1 w)
    (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (n0 _ _)) fun w _ => a2 w)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (n0 _ _))
    (Finset.prod_nonneg fun w _ => (mul_nonneg (norm_nonneg _) (n0 _ _)).trans (a1 w))
variable [NeZero n]
theorem W_bd (hb : InBddL l) {ρ} (hρ : l.Cusp ρ) {φ} (hφ : φ ∈ ρ) (hK : IsSmoothKFiniteGL (ex φ)) :
    (∀ u t, UniT u → ‖WL ψ l (ex φ) (u * dg t, 1)‖ = ‖WL ψ l (ex φ) (dg t, 1)‖) ∧ (∃ B, ∀ a, ‖WL ψ l (ex φ) a‖ ≤ B) ∧
    ∀ (p : SemilocalPlace S0) (A : ℕ) (i j : Fin n), (j : ℕ) = i + 1 → ∃ B, ∀ α,
      ‖WL ψ l (ex φ) (dg (cu α), 1)‖ * nU p (α i) ^ A ≤ B := by
  obtain ⟨h1, h2⟩ := hb (haarAny _) inferInstance ρ hρ φ hφ
  obtain ⟨η, hη, hc⟩ := h2 hK
  obtain ⟨B, hB⟩ := h1 hK.1 η hη
  rw [hc] at hB
  have hV := E2.ex_cont (hρ.1.1 hφ).1
  have hΓ : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, ex φ (γ * a) = ex φ a := fun γ hγ a => by
    rw [ex, E2.normOneProjection_mul, E2.normOneProjection_of_mem (rationalPointsGL_le_normOne hγ)]
    exact (hρ.1.1 hφ).2.1 _ hγ _
  refine ⟨fun u t hu => ?_, ⟨B, norm_whittaker_le₂ hB⟩, fun p A i j h => ?_⟩
  · have := whittaker_unipotent_mul₂ (ψ := ψ) (l := l) hΓ (u := (u, 1)) (mem_leviUnipotentRadical_iff_unitriangular.2 ⟨hu, UniT.one⟩) (dg t, 1)
    rw [Prod.mk_mul_mk, one_mul] at this
    rw [this, norm_mul, E2.ψL_norm, one_mul]
  have k (α : Fin n → (RR F S0)ˣ) : (cu α i).val * ((cu α j)⁻¹).val = (α i).val := by
    rw [← Units.val_mul, cumulativeProd_step α h, mul_inv_cancel_right]
  rcases p with w | v
  · obtain ⟨B, hB⟩ := decay_re (ψ := ψ) (l := l) h hV hΓ hB hη hc w A
    exact ⟨B, fun α => by have := hB (cu α); rw [k] at this; exact this⟩
  · obtain ⟨B, hB⟩ := decay_fin (ψ := ψ) (l := l) h hΓ hK.1 hB hη hc v A
    exact ⟨B, fun α => by have := hB (cu α); rw [k] at this; exact this⟩
theorem zero_lt_DT (t : Fin n → (RR F S0)ˣ) : 0 < TorusAbsDet t := abDet_pos _
def IsBoundedByCuspForms (C : SemilocalMetaplecticCovers ψ n) (l : LeviMeasureData F S0 n) (FR : C.G → ℂ) : Prop :=
  ∃ ρ', l.Cusp ρ' ∧ ∃ (k : ℕ) (φ : Fin k → NormOneAdelicGL F S0 n → ℂ) (B : ℝ), (∀ j, φ j ∈ ρ' ∧ IsSmoothKFiniteGL (ex (φ j))) ∧
    ∀ (a : GL (Fin n) (RR F S0)) u κ y, u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) → κ ∈ AdelicMaximalCompactSp S0 n → C.pr y = (mA (a, 1) * u * κ).1 →
      ‖FR y‖ ≤ B * abDet ((a, 1) : AdelicGL F S0 (Fin n)) ^ (((n : ℝ) + 1) / 2) * ∑ j, ‖WL ψ l (ex (φ j)) (a, 1)‖
theorem all_bd (hb : InBddL l) (ΦR : C.S) {FR} (h : IsBoundedByCuspForms C l FR) (A : ℕ) : ∃ B, ∀ u α, UniT u →
    ∀ u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ κ ∈ AdelicMaximalCompactSp S0 n, ∀ y, C.pr y = (mA (u * dg (cu α), 1) * u' * κ).1 →
      ‖ωR C ΦR y (eA n F) * FR y‖ * ∏ i : Fin n × SemilocalPlace S0, (1 + nU i.2 (α i.1)) ^ A ≤
        B * TorusAbsDet (cu α) ^ (((n : ℝ) + 2) / 2) := by
  obtain ⟨ρ, hρ, k, φ, B, hφ, h⟩ := h
  have W := fun j => W_bd (ψ := ψ) hb hρ (hφ j).1 (hφ j).2
  choose B0 hB0 using fun j => (W j).2.1
  let X := {x : GL (Fin n) (RR F S0) × (Fin n → (RR F S0)ˣ) × C.G // UniT x.1 ∧ ∃ u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n),
    ∃ κ ∈ AdelicMaximalCompactSp S0 n, C.pr x.2.2 = (mA (x.1 * dg (cu x.2.1), 1) * u' * κ).1}
  let o : X → ℝ := fun x => ‖ωR C ΦR x.1.2.2 (eA n F)‖ / TorusAbsDet (cu x.1.2.1) ^ (1 / 2 : ℝ)
  let s : X → ℝ := fun x => ∑ j, ‖WL ψ l (ex (φ j)) (dg (cu x.1.2.1), 1)‖
  have dp (t : Fin n → (RR F S0)ˣ) (r : ℝ) : 0 < TorusAbsDet t ^ r := Real.rpow_pos_of_pos (zero_lt_DT t) r
  have o0 (x) : 0 ≤ o x := div_nonneg (norm_nonneg _) (dp _ _).le
  have s0 (x) : 0 ≤ s x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have o1 (p : SemilocalPlace S0) (A : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 = n) : ∃ B, ∀ x, o x * nU p (x.1.2.1 i) ^ A ≤ B := by
    obtain ⟨B, hB⟩ := weil_decay_le_sqrt_torusAbsDet ΦR p A
    refine ⟨B, fun ⟨x, hu, u', hu', κ, hκ, e⟩ => ?_⟩
    have := hB _ _ hu u' hu' κ hκ _ e i hi
    rw [cumulativeProd_last _ hi] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (dp _ _)]; exact this
  have n0 := NeZero.pos n
  obtain ⟨O, hO⟩ := o1 (.inl (Classical.arbitrary _)) 0 ⟨n - 1, by omega⟩ (by simp only; omega)
  simp only [pow_zero, mul_one] at hO
  have s1 (x) : s x ≤ ∑ j, B0 j := Finset.sum_le_sum fun j _ => hB0 j _
  obtain ⟨D, hD⟩ := prod_bd (e := fun x => o x * s x) (x := fun (i : Fin n × SemilocalPlace S0) x => nU i.2 (x.1.2.1 i.1))
    (fun x => mul_nonneg (o0 x) (s0 x)) (fun _ _ => (unitNorm_pos _ _).le)
    ⟨O * ∑ j, B0 j, fun x => mul_le_mul (hO x) (s1 x) (s0 x) ((o0 x).trans (hO x))⟩ (fun i A => by
      have np (x : X) : 0 ≤ nU i.2 (x.1.2.1 i.1) ^ A := pow_nonneg (unitNorm_pos _ _).le _
      by_cases hi : (i.1 : ℕ) + 1 = n
      · obtain ⟨B, hB⟩ := o1 i.2 A i.1 hi
        exact ⟨B * ∑ j, B0 j, fun x => by
          rw [mul_right_comm]; exact mul_le_mul (hB x) (s1 x) (s0 x) ((mul_nonneg (o0 x) (np x)).trans (hB x))⟩
      · choose B hB using fun j => (W j).2.2 i.2 A i.1 ⟨i.1 + 1, by omega⟩ rfl
        refine ⟨O * ∑ j, B j, fun x => ?_⟩
        rw [mul_assoc]
        refine mul_le_mul (hO x) ?_ (mul_nonneg (s0 x) (np x)) ((o0 x).trans (hO x))
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hB j _) A
  refine ⟨|B| * D, fun u α hu u' hu' κ hκ y e => ?_⟩
  have h1 := h _ u' κ y hu' hκ e
  have h2 := hD ⟨(u, α, y), hu, u', hu', κ, hκ, e⟩
  simp only [absDet_unitriangular_mul_diagonal hu, (W _).1 u _ hu] at h1
  simp only [o, s] at h2
  set P := ∏ i : Fin n × SemilocalPlace S0, (1 + nU i.2 (α i.1)) ^ A
  have P0 : 0 ≤ P := Finset.prod_nonneg fun i _ => pow_nonneg (by linarith [unitNorm_pos i.2 (α i.1)]) _
  set S := ∑ j, ‖WL ψ l (ex (φ j)) (dg (cu α), 1)‖
  have S0' : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have d1 := dp (cu α) (1 / 2)
  have d2 := dp (cu α) (((n : ℝ) + 1) / 2)
  rw [show ((n : ℝ) + 2) / 2 = 1 / 2 + (n + 1) / 2 by ring, Real.rpow_add (zero_lt_DT _), norm_mul]
  calc _ ≤ ‖ωR C ΦR y (eA n F)‖ * (|B| * TorusAbsDet (cu α) ^ (((n : ℝ) + 1) / 2) * S) * P := by
        gcongr; exact h1.trans (by gcongr; exact le_abs_self _)
    _ = |B| * (‖ωR C ΦR y (eA n F)‖ / TorusAbsDet (cu α) ^ (1 / 2 : ℝ) * S * P) *
        (TorusAbsDet (cu α) ^ (1 / 2 : ℝ) * TorusAbsDet (cu α) ^ (((n : ℝ) + 1) / 2)) := by field_simp
    _ ≤ _ := by gcongr
end SymplecticTransfer.LatticeCoverIntegrals
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LatticeCoverIntegrals
open AdelicSymplecticBasics AdelicThetaCover
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {ψ : GlobalAddCharacter F S0}
  {C : SemilocalMetaplecticCovers ψ n} {l : LeviMeasureData F S0 n} [NeZero n]
def τT : (Fin n → (RR F S0)ˣ) →* SAdicSymplecticGroup F S0 n := mR.comp (dgH.comp cu)
theorem mR_diagonal_conj_mem_NR (t : Fin n → (RR F S0)ˣ) : ∀ u ∈ SemilocalUnipotent S0 n, mR (dg t) * u * (mR (dg t))⁻¹ ∈ SemilocalUnipotent S0 n := fun u hu => by
  rw [mem_semilocalUnipotent_iff_forall_place] at hu ⊢
  refine ⟨fun w => ?_, fun v => ?_⟩
  · have := diagonal_conj_mem_unipotentRadicalSp (fun i => Units.map (evR w).toMonoidHom (t i)) (hu.1 w)
    rw [← map_diagonalGL₂] at this; exact this
  · have := diagonal_conj_mem_unipotentRadicalSp (fun i => Units.map (evS v).toMonoidHom (t i)) (hu.2 v)
    rw [← map_diagonalGL₂] at this; exact this
theorem isCompact_semilocal_maximalCompact_slice : IsCompact {k : SAdicSymplecticGroup F S0 n | ((k, 1) : GA F S0 n) ∈ AdelicMaximalCompactSp S0 n} := by
  convert (isCompact_univ_pi fun _ : InfinitePlace F => Kre_compact (n := n)).prod
    (isCompact_univ_pi fun v : S0 => isCompact_integralSp (n := n) (v := v.1)) using 1
  ext k; simp [AdelicMaximalCompactSp]
theorem nU_cumulativeProd_bounds {α : Fin n → (RR F S0)ˣ} (h : ∀ i p, 1 ≤ nU p (α i) ∧ nU p (α i) ≤ bs p) (j p) :
    1 ≤ nU p (cu α j) ∧ nU p (cu α j) ≤ bs p ^ n := by
  have e : nU p (cu α j) = ∏ i ∈ Finset.Ici j, nU p (α i) := map_prod _ _ _
  rw [e]
  refine ⟨(Finset.prod_const_one.symm).trans_le (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => (h i p).1), ?_⟩
  refine (Finset.prod_le_prod₀ (fun i _ => (unitNorm_pos _ _).le) fun i _ => (h i p).2).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (one_lt_placeBase p).le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
theorem main_int {m : SymplecticMeasureData F S0 n} (hm : InMeas m) (hB : InBruhat) (hb : InBddL l) : ∃ X : ℝ, ∀ (ΦR : C.S) FR,
    IsBoundedByCuspForms C l FR → ∀ σ, X < σ → ∫⁻ g, βR S0 n g * ENNReal.ofReal
      (‖ωR C ΦR (C.lift g) (eA n F) * FR (C.lift g)‖ * AdelicIwasawaHeight (g, 1) ^ σ) ∂haarAny _ < ⊤ := by
  have := semilocalUnipotent_haar_right_invariant hm
  obtain ⟨Δ, hΔ⟩ := exists_mod isClosed_semilocalUnipotent (haarAny (SemilocalUnipotent S0 n)) (τT (F := F)) fun t => mR_diagonal_conj_mem_NR _
  let gn : Fin n × SemilocalPlace S0 → Fin n → (RR F S0)ˣ := fun i => Pi.mulSingle i.1 (un i.2)
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2
    fun i : Fin n × SemilocalPlace S0 => (tendsto_rpow_atTop_of_base_gt_one _ (one_lt_torusAbsDet_mulSingle i.1 i.2)).eventually_gt_atTop
      (Δ (gn i) : ℝ)))
  refine ⟨X, fun ΦR FR h σ hσ => ?_⟩
  set σ' := ((n : ℝ) + 2) / 2 + σ
  obtain ⟨s0, hy⟩ := hX σ' (hσ.le.trans (le_add_of_nonneg_left (by positivity)))
  have Δp (t) : (0 : ℝ) < Δ t := by exact_mod_cast pos_iff_ne_zero.2 (hΔ t).1
  obtain ⟨A, hA⟩ := summable_prod_zpow_div_one_add_zpow_pow (y := fun i => TorusAbsDet (cu (gn i)) ^ σ' / Δ (gn i)) (b := fun i => bs i.2)
    (fun i => (one_lt_div (Δp _)).2 (hy i)) fun i => one_lt_placeBase _
  obtain ⟨B, hBd⟩ := all_bd hb ΦR h A
  set R := 1 + ∑ p : SemilocalPlace S0, bs p ^ n
  have bp (p : SemilocalPlace S0) : 0 < bs p := one_pos.trans (one_lt_placeBase p)
  have R1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => (pow_pos (bp p) _).le)
  have R2 (p) : bs p ^ n ≤ R := (Finset.single_le_sum (f := fun p => bs p ^ n) (fun p _ => (pow_pos (bp p) _).le)
    (Finset.mem_univ p)).trans (by linarith)
  set D0 : ℝ := ∏ p : SemilocalPlace S0, ∏ _ : Fin n, bs p ^ n
  have D0p : 0 < D0 := Finset.prod_pos fun p _ => Finset.prod_pos fun _ _ => pow_pos (bp p) _
  let P : (Fin n × SemilocalPlace S0 → ℤ) → ℝ := fun k => ∏ i, (1 + bs i.2 ^ k i) ^ A
  have Pp (k) : 0 < P k := Finset.prod_pos fun i _ => by have := bp i.2; positivity
  have dp (t : Fin n → (RR F S0)ˣ) (r : ℝ) : 0 < TorusAbsDet t ^ r := Real.rpow_pos_of_pos (zero_lt_DT t) r
  refine bruhat_bd isClosed_semilocalUnipotent _ _ (βR_spec hm hB).1 (βR_spec hm hB).2 (fun k => τT (lat k)) (fun k => Δ (lat k))
    (fun k => hΔ _) (((IteratedFiniteDifferences.ball_compact R).image continuous_semilocalSiegelLevi).mul isCompact_semilocal_maximalCompact_slice) _
    (fun k => ⟨|B| * D0 ^ σ' * (TorusAbsDet (cu (lat k)) ^ σ' / P k), by
      have := Pp k; have := dp (cu (lat k)) σ'; positivity⟩) (fun g => ?_) ?_
  · obtain ⟨u, t, hu, u', hu', κ, hκ, e⟩ := borel_iwasawa_decomposition g
    obtain ⟨α, rfl⟩ := cumulativeProd_surjective t
    obtain ⟨k, α0, rfl, h0⟩ := exists_lat α
    have hc := nU_cumulativeProd_bounds h0
    refine ⟨k, mR u * (mR (dg (cu (lat k * α0))) * u'.1 * (mR (dg (cu (lat k * α0))))⁻¹), mul_mem ?_ (mR_diagonal_conj_mem_NR _ _ ?_),
      mR (dg (cu α0)) * κ.1, Set.mul_mem_mul ⟨_, ⟨fun a b => ?_, fun a b => ?_⟩, rfl⟩ ⟨hκ.1, hκ.2.1, one_mem _⟩, ?_, ?_⟩
    · exact mem_semilocalUnipotent_iff_forall_place.2 ⟨fun w => siegelLevi_mem_unipotentRadical_wtB_iff.2 (hu.map _), fun w => siegelLevi_mem_unipotentRadical_wtB_iff.2 (hu.map _)⟩
    · have := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu'
      exact mem_semilocalUnipotent_iff_forall_place.2 ⟨fun w => maximalParabolicRadical_le_borelRadical n le_rfl (this.1 w), fun w => maximalParabolicRadical_le_borelRadical n le_rfl (this.2.1 w)⟩
    · rw [diagonalGL_val, diagonal_apply]
      split_ifs
      · exact norm_le_nr (by linarith) fun p => (hc a p).2.trans (R2 p)
      · rw [norm_zero]; linarith
    · rw [← diagonalGL_inv₃, diagonalGL_val, diagonal_apply]
      split_ifs
      · exact norm_le_nr (by linarith) fun p => le_trans (show nU p (cu α0 a)⁻¹ ≤ 1 by
          rw [map_inv]; exact inv_le_one_of_one_le₀ (hc a p).1) R1
      · rw [norm_zero]; linarith
    · have : mR (dg (cu (lat k * α0))) = τT (lat k) * mR (dg (cu α0)) := map_mul τT _ _
      rw [e, show (mA (u * dg (cu (lat k * α0)), 1) * u' * κ).1 = mR (u * dg (cu (lat k * α0))) * u'.1 * κ.1 from rfl,
        map_mul mR, this]
      group
    · have h1 := hBd u _ hu u' hu' κ hκ (C.lift g) (by rw [semilocalCover_proj_lift, e])
      have h2 : AdelicIwasawaHeight (g, 1) = TorusAbsDet (cu (lat k * α0)) := by
        have := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu'
        rw [← absDet_unitriangular_mul_diagonal hu, ← adelicIwasawaHeight_eq_absDet _ (u := (u'.1, 1)) (k := (κ.1, 1)) (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨this.1, this.2.1, one_mem _⟩)
          ⟨hκ.1, hκ.2.1, one_mem _⟩, e]
        congr 1; exact Prod.ext rfl (by simp [mA])
      have h3 : P k ≤ ∏ i : Fin n × SemilocalPlace S0, (1 + nU i.2 ((lat k * α0) i.1)) ^ A :=
        Finset.prod_le_prod₀ (fun i _ => by have := bp i.2; positivity) fun i _ => by
          have := bp i.2
          rw [Pi.mul_apply, map_mul, unitNorm_torusLattice]
          gcongr
          exact le_mul_of_one_le_right (by positivity) (h0 _ _).1
      have h4 : TorusAbsDet (cu α0) ≤ D0 := by
        rw [DT_eq_prod_nU]
        exact Finset.prod_le_prod₀ (fun p _ => Finset.prod_nonneg fun _ _ => (unitNorm_pos _ _).le) fun p _ =>
          Finset.prod_le_prod₀ (fun _ _ => (unitNorm_pos _ _).le) fun j _ => (hc j p).2
      refine ENNReal.ofReal_le_of_le_toReal ?_
      show _ ≤ |B| * D0 ^ σ' * (TorusAbsDet (cu (lat k)) ^ σ' / P k)
      rw [← mul_div_assoc, le_div_iff₀ (Pp k), h2, mul_right_comm]
      have d1 := dp (cu (lat k * α0)) σ
      have d2 := dp (cu (lat k * α0)) (((n : ℝ) + 2) / 2)
      calc _ ≤ |B| * TorusAbsDet (cu (lat k * α0)) ^ (((n : ℝ) + 2) / 2) * TorusAbsDet (cu (lat k * α0)) ^ σ := by
            refine mul_le_mul_of_nonneg_right ?_ d1.le
            exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans
              (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) d2.le))
        _ = |B| * TorusAbsDet (cu α0) ^ σ' * TorusAbsDet (cu (lat k)) ^ σ' := by
            rw [mul_assoc, ← Real.rpow_add (zero_lt_DT _), map_mul, map_mul, Real.mul_rpow (zero_lt_DT _).le (zero_lt_DT _).le]
            ring
        _ ≤ _ := by
            have := dp (cu (lat k)) σ'
            have := zero_lt_DT (cu α0)
            gcongr
  · rw [← NNReal.summable_coe]
    refine (hA.mul_left (|B| * D0 ^ σ')).congr fun k => ?_
    have e1 : TorusAbsDet (cu (lat k)) = ∏ i, TorusAbsDet (cu (gn i)) ^ k i := map_lat (TorusAbsDet.comp cu) k
    have e2 : (Δ (lat k) : ℝ) = ∏ i, (Δ (gn i) : ℝ) ^ k i := by rw [map_lat Δ k]; simp [gn]
    show _ = |B| * D0 ^ σ' * (TorusAbsDet (cu (lat k)) ^ σ' / P k) / Δ (lat k)
    rw [e1, e2, ← Real.finsetProd_rpow _ _ fun i _ => (zpow_pos (zero_lt_DT _) _).le, mul_div_assoc, div_right_comm,
      ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_zpow, ← Real.rpow_intCast (_ ^ σ'), ← Real.rpow_intCast (TorusAbsDet _), ← Real.rpow_mul (zero_lt_DT _).le,
      ← Real.rpow_mul (zero_lt_DT _).le, mul_comm σ']
theorem conv_of {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} (hm : InMeas m) (hB : InBruhat) (hb : InBddL l)
    (h : ∀ ρ du FR, l.Cusp ρ → SectionOccursIn ψ M C l ρ du FR → IsBoundedByCuspForms C l FR ∧
      ∀ ΦR, Continuous fun g => ωR C ΦR (C.lift g) (eA n F) * FR (C.lift g)) : StConvR ψ M C l := by
  obtain ⟨X, hX⟩ := main_int (C := C) hm hB hb
  refine ⟨X, fun ρ du ΦR FR hρ hF => ?_⟩
  obtain ⟨h1, h2⟩ := h ρ du FR hρ hF
  let u : SAdicSymplecticGroup F S0 n → ℂ := fun g => (βR S0 n g : ℝ) * (ωR C ΦR (C.lift g) (eA n F) * FR (C.lift g))
  have hu : Continuous u :=
    (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (βR_spec hm hB).1)).mul (h2 ΦR)
  have hH : Continuous fun g : SAdicSymplecticGroup F S0 n => AdelicIwasawaHeight ((g, 1) : GA F S0 n) := continuous_adelicHeight.comp (by fun_prop)
  have hi (σ) (hσ : X < σ) : Integrable (fun g => ‖u g‖ * AdelicIwasawaHeight (g, 1) ^ σ) (haarAny _) := by
    refine ⟨(hu.norm.mul (hH.rpow_const fun g => .inl (adelicHeight_pos _).ne')).aestronglyMeasurable,
      lt_of_eq_of_lt (lintegral_congr fun g => ?_) (hX ΦR FR h1 σ hσ)⟩
    have := Real.rpow_pos_of_pos (adelicHeight_pos ((g, 1) : GA F S0 n)) σ
    rw [Real.enorm_of_nonneg (by positivity)]
    simp only [u]
    rw [norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
    simp
  have ew (s g) : semilocalThetaSectionProduct ψ C ΦR FR s g = u g * (AdelicIwasawaHeight (g, 1) : ℂ) ^ s := by simp only [semilocalThetaSectionProduct, u]; ring
  refine ⟨fun s hs => ?_, fun WR hW ⟨B, hB⟩ => ?_⟩
  · rw [funext (ew s)]
    refine (hi _ hs).mono' (hu.aestronglyMeasurable.mul
      ((Complex.measurable_ofReal.comp hH.measurable).pow_const s).aestronglyMeasurable) (.of_forall fun g => ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (adelicHeight_pos _)]
  · have := holo (μ := haarAny _) (u := fun g => WR g * u g) (hW.mul hu).aestronglyMeasurable hH.measurable
      (fun g => adelicHeight_pos _) (x := X) fun σ hσ => ((hi σ hσ).const_mul B).mono'
        ((hW.mul hu).norm.mul (hH.rpow_const fun g => .inl (adelicHeight_pos _).ne')).aestronglyMeasurable
        (.of_forall fun g => by
          have := Real.rpow_pos_of_pos (adelicHeight_pos ((g, 1) : GA F S0 n)) σ
          rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hB g) (by positivity))
    convert this using 2 with s
    simp only [SemilocalZetaIntegral, ew, mul_assoc]
end SymplecticTransfer.LatticeCoverIntegrals
end
end
