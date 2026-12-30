import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries PolarisedDeformation.ca1 PolarisedDeformation.ca2

namespace PolarisedDeformation.th1
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem isAdicComplete_mvPowerSeries₂ (R : CompleteNoetherianLocalAlgebra E) (h : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin h) R.R)) (MvPowerSeries (Fin h) R.R) :=
  have := R.complete
  have := ps_prec (σ := Fin h) (O := R.R)
  ⟨⟩
theorem algebraMap_mem_maximalIdeal_mvPowerSeries (R : CompleteNoetherianLocalAlgebra E) (h : ℕ) (o : OE E) (ho : ‖(o : Ql l)‖ < 1) :
    algebraMap (OE E) (MvPowerSeries (Fin h) R.R) o ∈ maximalIdeal _ :=
  mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using R.lam o ho)
theorem exists_sub_algebraMap_mem_maximalIdeal_mvPowerSeries (R : CompleteNoetherianLocalAlgebra E) (h : ℕ) (r : MvPowerSeries (Fin h) R.R) :
    ∃ o : OE E, r - algebraMap (OE E) _ o ∈ maximalIdeal (MvPowerSeries (Fin h) R.R) :=
  (R.res (constantCoeff r)).imp fun o ho => mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using ho)
noncomputable abbrev psC (R : CompleteNoetherianLocalAlgebra E) (h : ℕ) : CompleteNoetherianLocalAlgebra E where
  R := MvPowerSeries (Fin h) R.R
  complete := isAdicComplete_mvPowerSeries₂ R h
  lam := algebraMap_mem_maximalIdeal_mvPowerSeries R h
  res := exists_sub_algebraMap_mem_maximalIdeal_mvPowerSeries R h
noncomputable def constPowerSeriesAlgHom (R : CompleteNoetherianLocalAlgebra E) (h : ℕ) : R.R →ₐ[OE E] (psC R h).R :=
  IsScalarTower.toAlgHom (OE E) R.R (MvPowerSeries (Fin h) R.R)
theorem jC_eq_C (R : CompleteNoetherianLocalAlgebra E) (h : ℕ) (b : R.R) : constPowerSeriesAlgHom R h b = (C b : MvPowerSeries (Fin h) R.R) := rfl
theorem X_max {R : Type} [CommRing R] [IsLocalRing R] {h : ℕ} (i : Fin h) :
    (X i : MvPowerSeries (Fin h) R) ∈ maximalIdeal _ := mem_max.2 (by simp)
theorem cop_ps (R : CompleteNoetherianLocalAlgebra E) (h : ℕ) :
    IsCop (fun _ : Unit => R) h (psC R h) (fun _ => constPowerSeriesAlgHom R h) (X : Fin h → MvPowerSeries (Fin h) R.R) := by
  refine ⟨X_max, fun A f a ha => ?_⟩
  have := A.complete
  obtain ⟨φ, h1, h2⟩ := Ultrapatching.exists_lift (maximalIdeal A.R) (f () : R.R →+* A.R) a ha
  refine ⟨⟨φ, fun o => ((congrArg φ ((constPowerSeriesAlgHom R h).commutes o)).symm.trans (h1 (algebraMap _ _ o))).trans
      ((f ()).commutes o)⟩,
    ⟨fun _ => AlgHom.ext h1, h2⟩, fun φ' h => AlgHom.coe_ringHom_injective ?_⟩
  exact Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal A.R)
    (fun b => (AlgHom.congr_fun (h.1 ()) b).trans (h1 b).symm) (fun i => (h.2 i).trans (h2 i).symm)
    fun i => by erw [h.2 i]; exact ha i
theorem ps_kill {R A : CompleteNoetherianLocalAlgebra E} {h : ℕ} (f : (psC R h).R →ₐ[OE E] A.R) (c : MvPowerSeries (Fin h) R.R)
    (hc : ∀ n, f (constPowerSeriesAlgHom R h (coeff n c)) = 0) : f c = 0 := by
  have := A.complete
  obtain ⟨φ, h1, h2⟩ := Ultrapatching.exists_lift (maximalIdeal A.R) (RingHom.id A.R)
    (fun i => f (X i : MvPowerSeries (Fin h) R.R)) fun i => map_max f (X_max i)
  let g : R.R →+* A.R := f.comp (constPowerSeriesAlgHom R h)
  have e : (f : (psC R h).R →+* A.R) = φ.comp (map g) :=
    Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal A.R)
      (fun b => by rw [RingHom.comp_apply, map_C, h1]; rfl)
      (fun i => by rw [RingHom.comp_apply, map_X, h2]; rfl) fun i => map_max f (X_max i)
  have e' : map g c = 0 := by ext n; rw [coeff_map]; exact hc n
  exact (RingHom.congr_fun e c).trans (by erw [RingHom.comp_apply, e', map_zero])

def IsTopologicallyGeneratedBy (R : CompleteNoetherianLocalAlgebra E) (s : Set R.R) : Prop :=
  ∀ (x : R.R) (n : ℕ), ∃ b ∈ Algebra.adjoin (OE E) s, x - b ∈ maximalIdeal R.R ^ n
theorem IsTopologicallyGeneratedBy.ext {R : CompleteNoetherianLocalAlgebra E} {s : Set R.R} (h : IsTopologicallyGeneratedBy R s) {D : Type} [Ring D] [Finite D] {α β : R.R →+* D}
    (h0 : ∀ o, α (algebraMap (OE E) _ o) = β (algebraMap (OE E) _ o)) (h1 : ∀ t ∈ s, α t = β t) (x) :
    α x = β x := by
  obtain ⟨b, hb, e⟩ := h x (Nat.card D)
  rw [pow_ker α e, pow_ker β e]
  clear e
  induction hb using Algebra.adjoin_induction with
  | mem t ht => exact h1 t ht
  | algebraMap o => exact h0 o
  | add _ _ _ _ a b => rw [map_add, map_add, a, b]
  | mul _ _ _ _ a b => rw [map_mul, map_mul, a, b]
theorem ps_ext {R D : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Ring D] [Finite D] {h : ℕ}
    {α β : MvPowerSeries (Fin h) R →+* D} (h0 : ∀ b, α (C b) = β (C b)) (h1 : ∀ i, α (X i) = β (X i))
    (x) : α x = β x := by
  have e := Ideal.pow_right_mono variableIdeal_le_maximalIdeal _ (tail x (Nat.card D))
  rw [pow_ker α e, pow_ker β e, alg_eq]
  induction truncTotal (Nat.card D) x using MvPolynomial.induction_on with
  | C a => simpa using h0 a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, h1]
theorem IsTopologicallyGeneratedBy.tend {R : CompleteNoetherianLocalAlgebra E} {s : Set R.R} (h : IsTopologicallyGeneratedBy R s) (x : R.R) : ∃ b : ℕ → R.R,
    (∀ n, b n ∈ Algebra.adjoin (OE E) s) ∧
      ∀ y : Pt R, Filter.Tendsto (fun n => y (b n)) Filter.atTop (nhds (y x)) := by
  choose b h1 h2 using h x
  refine ⟨b, h1, fun y => tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  obtain ⟨c, h3, h4, h5⟩ := pt_pow R y
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one h4 h3)
  rw [norm_sub_rev, ← map_sub]
  exact h5 n _ (h2 n)
theorem IsTopologicallyGeneratedBy.pt_ext {R : CompleteNoetherianLocalAlgebra E} {s : Set R.R} (h : IsTopologicallyGeneratedBy R s) {y y' : Pt R} (e : ∀ t ∈ s, y t = y' t) :
    y = y' := AlgHom.ext fun x => by
  obtain ⟨b, h1, h2⟩ := h.tend x
  refine tendsto_nhds_unique (h2 y) ((h2 y').congr fun n => ?_)
  exact (AlgHom.eqOn_adjoin_iff.2 e (h1 n)).symm
theorem max_of {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) {r : R.R} (h : f r ∈ maximalIdeal A.R) :
    r ∈ maximalIdeal R.R := fun u => h (u.map f)
theorem IsTopologicallyGeneratedBy.surj {R A : CompleteNoetherianLocalAlgebra E} {s : Set A.R} (h : IsTopologicallyGeneratedBy A s) (f : R.R →ₐ[OE E] A.R) (hs : s ⊆ f.range) :
    Function.Surjective f := by
  refine surj_hom f (Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A.R)
    (maximalIdeal A.R).fg_of_isNoetherianRing (maximalIdeal_le_jacobson _) fun x hx => ?_)
  obtain ⟨b, hb, e⟩ := h x 2
  obtain ⟨r, rfl⟩ := Algebra.adjoin_le hs hb
  have h1 : f r ∈ maximalIdeal A.R := by
    simpa using sub_mem hx (Ideal.pow_le_self two_ne_zero e)
  exact Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ (max_of f h1), _, by simpa [pow_two] using e,
    by simp⟩

def coeffwiseMatrix {R A : Type} [CommRing R] [CommRing A] {d h : ℕ} (Ψ : R →+* Matrix (Fin d) (Fin d) A)
    (c : MvPowerSeries (Fin h) R) : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin h) A) :=
  fun i j n => Ψ (coeff n c) i j
theorem coeff_coeffwiseMatrix {R A : Type} [CommRing R] [CommRing A] {d h : ℕ}
    (Ψ : R →+* Matrix (Fin d) (Fin d) A) (c : MvPowerSeries (Fin h) R) (i j n) :
    coeff n (coeffwiseMatrix Ψ c i j) = Ψ (coeff n c) i j := rfl
noncomputable def hat {R A : Type} [CommRing R] [CommRing A] {d : ℕ} (h : ℕ)
    (Ψ : R →+* Matrix (Fin d) (Fin d) A) :
    MvPowerSeries (Fin h) R →+* Matrix (Fin d) (Fin d) (MvPowerSeries (Fin h) A) where
  toFun := coeffwiseMatrix Ψ
  map_one' := by
    ext i j n
    by_cases h1 : n = 0 <;> by_cases h2 : i = j <;>
      simp [coeff_coeffwiseMatrix, coeff_one, Matrix.one_apply, h1, h2]
  map_mul' c c' := by
    ext i j n
    simp only [coeff_coeffwiseMatrix, coeff_mul, map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_comm
  map_zero' := by ext i j n; simp [coeff_coeffwiseMatrix]
  map_add' c c' := by ext i j n; simp [coeff_coeffwiseMatrix]
section
variable {R A : Type} [CommRing R] [CommRing A] {d h : ℕ} (Ψ : R →+* Matrix (Fin d) (Fin d) A)
theorem hat_coeff (c i j n) : coeff n (hat h Ψ c i j) = Ψ (coeff n c) i j := rfl
theorem hat_C (b : R) : hat h Ψ (C b) = (Ψ b).map C := by
  ext i j n
  by_cases h1 : n = 0 <;> simp [hat_coeff, coeff_C, h1]
theorem hat_X (k) : hat h Ψ (X k) = Matrix.scalar _ (X k) := by
  ext i j n
  by_cases h1 : n = Finsupp.single k 1 <;> by_cases h2 : i = j <;>
    simp [hat_coeff, coeff_X, h1, h2]
theorem hat_zero {c} : hat h Ψ c = 0 ↔ ∀ n, Ψ (coeff n c) = 0 :=
  ⟨fun e n => by ext i j; rw [← hat_coeff, e]; rfl, fun e => by ext i j n; rw [hat_coeff, e]; rfl⟩
end

theorem exists_mvPowerSeries_matrix_ringHom {R B : Type} [CommRing R] [CommRing B] {d h : ℕ} (J : Ideal B) [IsAdicComplete J B]
    (Ψ : R →+* Matrix (Fin d) (Fin d) B) (x : Fin h → B) (hx : ∀ i, x i ∈ J) :
    ∃ Ω : MvPowerSeries (Fin h) R →+* Matrix (Fin d) (Fin d) B, (∀ b, Ω (C b) = Ψ b) ∧
      (∀ i, Ω (X i) = Matrix.scalar _ (x i)) ∧ ∀ c, (∀ n, Ψ (coeff n c) = 0) → Ω c = 0 := by
  obtain ⟨φ, h1, h2⟩ := Ultrapatching.exists_lift J (RingHom.id B) x hx
  refine ⟨φ.mapMatrix.comp (hat h Ψ), fun b => ?_, fun i => ?_, fun c hc => ?_⟩
  · ext i j; simp [hat_C, h1]
  · ext a b; by_cases e : a = b <;> simp [hat_X, h2, e]
  · simp [(hat_zero Ψ).2 hc]

noncomputable def gn (E : Cf l) (q N : ℕ) (i : Fin q) : DiamondGroupRing E q N :=
  AddMonoidAlgebra.single (Pi.single i 1) 1
theorem gr_of {q N : ℕ} (δ : Fin q → ZMod (l ^ N)) :
    (AddMonoidAlgebra.single δ 1 : DiamondGroupRing E q N) = ∏ i, gn E q N i ^ (δ i).val := by
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  simp only [gn, AddMonoidAlgebra.single_pow, one_pow]
  have e : δ = ∑ i, (δ i).val • Pi.single i 1 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_one, ZMod.natCast_zmod_val]
  have h := map_prod (AddMonoidAlgebra.of (OE E) (Fin q → ZMod (l ^ N)))
    (fun i => Multiplicative.ofAdd ((δ i).val • Pi.single i 1)) Finset.univ
  rw [← ofAdd_sum, ← e] at h
  exact h
theorem gr_top {q N : ℕ} (W : Subalgebra (OE E) (DiamondGroupRing E q N)) (h : ∀ i, gn E q N i ∈ W) (s) : s ∈ W := by
  induction s using AddMonoidAlgebra.induction_on with
  | of m =>
    have h1 : ∏ i, gn E q N i ^ (m i).val ∈ W := prod_mem fun i _ => pow_mem (h i) _
    rw [← gr_of] at h1
    exact h1
  | add _ _ a b => exact add_mem a b
  | smul r _ a => exact W.smul_mem a r
theorem gr_lift {q N : ℕ} {B : Type} [CommRing B] [Algebra (OE E) B] (u : Fin q → B)
    (hu : ∀ i, u i ^ l ^ N = 1) : ∃ ω : DiamondGroupRing E q N →ₐ[OE E] B, ∀ i, ω (gn E q N i) = u i := by
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  refine ⟨AddMonoidAlgebra.lift _ _ _ ⟨⟨fun δ => ∏ i, u i ^ (δ.toAdd i).val, by simp⟩, fun a b => ?_⟩,
    fun i => ?_⟩
  · simp [ZMod.val_add, ← pow_eq_pow_mod _ (hu _), pow_add, Finset.prod_mul_distrib]
  · rw [gn, AddMonoidAlgebra.lift_single, one_smul]
    change ∏ j, u j ^ ((Pi.single i 1 : Fin q → ZMod (l ^ N)) j).val = _
    rw [Finset.prod_eq_single i (fun j _ e => by simp [e]) (by simp), Pi.single_eq_same,
      ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hu _), pow_one]
omit [Fact l.Prime] in
theorem pow_prime_pow_sub_one_mem_ideal_pow {B : Type} [CommRing B] {I : Ideal B} (hl : (l : B) ∈ I) {u : B} (h : u - 1 ∈ I) (k : ℕ) :
    u ^ l ^ k - 1 ∈ I ^ (k + 1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ l, pow_mul, ← mul_geom_sum, pow_succ]
    refine Ideal.mul_mem_mul ih (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    have h1 := Ideal.Quotient.eq.2 (Ideal.pow_le_self k.succ_ne_zero ih)
    simp only [map_sum, map_pow (Ideal.Quotient.mk I) (u ^ l ^ k), h1, map_one, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_one]
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hl

end PolarisedDeformation.th1
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 PolarisedDeformation.ca2

namespace PolarisedDeformation.th1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {M X : Type} [AddCommGroup M] [Module (OE E) M]

theorem baer : Module.Baer (OE E) (Ql l) := fun I g => by
  by_cases h : I = ⊥
  · subst h
    exact ⟨0, fun x hx => by obtain rfl : x = 0 := hx; exact (map_zero g).symm⟩
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h1 : (a : Ql l) ≠ 0 := fun e => h0 (Subtype.ext e)
  refine ⟨LinearMap.toSpanSingleton _ _ (g ⟨a, ha⟩ / a), fun b hb => ?_⟩
  have e : a • g ⟨b, hb⟩ = b • g ⟨a, ha⟩ := by
    rw [← map_smul, ← map_smul]; exact congrArg g (Subtype.ext (mul_comm a b))
  change (b : Ql l) * (g ⟨a, ha⟩ / a) = _
  change (a : Ql l) * _ = (b : Ql l) * _ at e
  rw [← mul_div_assoc, ← e, mul_div_cancel_left₀ _ h1]

theorem graph_ext {K V V' : Type} [Field K] [AddCommMonoid V] [Module K V] [AddCommGroup V'] [Module K V']
    (U : Submodule K (V × V')) (h : ∀ p ∈ U, ∀ p' ∈ U, p.2 = p'.2 → p.1 = p'.1) :
    ∃ g : V' →ₗ[K] V, ∀ p ∈ U, g p.2 = p.1 := by
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ((LinearMap.snd K V V').comp U.subtype)
    (LinearMap.ker_eq_bot.2 fun p p' e => Subtype.ext (Prod.ext (h _ p.2 _ p'.2 e) e))
  exact ⟨(LinearMap.fst K V V').comp (U.subtype.comp g), fun p hp =>
    congrArg (fun p => p.1.1) (LinearMap.congr_fun hg ⟨_, hp⟩)⟩

def Act (W : X → Submodule (Ql l) (Ql l ⊗[OE E] M)) :
    Subalgebra (Ql l) (Module.End (Ql l) (Ql l ⊗[OE E] M) × (X → Ql l)) where
  carrier := {p | ∀ x, ∀ w ∈ W x, p.1 w = p.2 x • w}
  mul_mem' := fun {a b} ha hb x w hw => by
    simp [hb x w hw, ha x w hw, smul_smul, mul_comm]
  add_mem' := fun {a b} ha hb x w hw => by simp [hb x w hw, ha x w hw, add_smul]
  algebraMap_mem' := fun c x w _ => by simp
variable {W : X → Submodule (Ql l) (Ql l ⊗[OE E] M)}
theorem act_fst (top : ⨆ x, W x = ⊤) {B B' v} (h : (B, v) ∈ Act W) (h' : (B', v) ∈ Act W) : B = B' :=
  LinearMap.ext fun w => by
    have : W ≤ fun _ => LinearMap.eqLocus B B' := fun x w hw => (h x w hw).trans (h' x w hw).symm
    exact (top.ge.trans (iSup_le this)) (Submodule.mem_top (x := w))
theorem act_snd (ne : ∀ x, W x ≠ ⊥) {B v v'} (h : (B, v) ∈ Act W) (h' : (B, v') ∈ Act W) : v = v' :=
  funext fun x => by
    obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne x)
    exact smul_left_injective _ h0 ((h x w hw).symm.trans (h' x w hw))

variable [Module.Finite (OE E) M] [Module.Free (OE E) M]
omit [Module.Finite (OE E) M] in
theorem act_uniq (top : ⨆ x, W x = ⊤) {A A' : Module.End (OE E) M} {v}
    (h : (A.baseChange (Ql l), v) ∈ Act W) (h' : (A'.baseChange (Ql l), v) ∈ Act W) : A = A' :=
  have : FaithfulSMul (OE E) (Ql l) := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  LinearMap.baseChangeHom_injective (OE E) M (Ql l) (act_fst top h h')

omit [Module.Free (OE E) M] in
theorem act_ex (fd : FiniteDimensional ℚ_[l] E) (ne : ∀ x, W x ≠ ⊥) {R : CompleteNoetherianLocalAlgebra E} {s : Set R.R}
    (hs : IsTopologicallyGeneratedBy R s) (y : X → Pt R)
    (h : ∀ t ∈ s, ∃ A : Module.End (OE E) M, (A.baseChange (Ql l), fun x => y x t) ∈ Act W) (b : R.R) :
    ∃ A : Module.End (OE E) M, (A.baseChange (Ql l), fun x => y x b) ∈ Act W := by
  have := noethO fd
  have : CompactSpace (OE E) := isCompact_iff_compactSpace.1 (isCompact_coefficientRing fd)
  let 𝒜 : Subalgebra (OE E) (Module.End (OE E) M × (X → Ql l)) :=
    ((Act W).restrictScalars (OE E)).comap
      ((Module.End.baseChangeHom (OE E) (Ql l) M).prodMap (AlgHom.id _ _))
  have hf : Module.Finite (OE E) 𝒜.toSubmodule := .of_injective
    ((LinearMap.fst _ _ _).comp 𝒜.toSubmodule.subtype) fun p p' e => Subtype.ext (Prod.ext e
      (act_snd ne (B := p.1.1.baseChange (Ql l)) p.2 (by rw [show p.1.1 = p'.1.1 from e]; exact p'.2)))
  let N := 𝒜.map (AlgHom.snd _ _ _)
  have hN : IsClosed (N : Set (X → Ql l)) :=
    (Submodule.isCompact_of_fg (((Submodule.fg_top _).1 hf.fg_top).map (LinearMap.snd _ _ _))).isClosed
  obtain ⟨c, h1, h2⟩ := hs.tend b
  have h3 : Algebra.adjoin (OE E) s ≤ N.comap (AlgHom.pi y) := Algebra.adjoin_le fun t ht =>
    let ⟨A, hA⟩ := h t ht
    ⟨(A, fun x => y x t), hA, rfl⟩
  obtain ⟨p, h4, h5⟩ := hN.mem_of_tendsto (tendsto_pi_nhds.2 fun x => h2 (y x))
    (.of_forall fun n => h3 (h1 n))
  exact ⟨p.1, h5 ▸ h4⟩

theorem hecke [Finite X] (fd : FiniteDimensional ℚ_[l] E) (top : ⨆ x, W x = ⊤) (ne : ∀ x, W x ≠ ⊥)
    {R : CompleteNoetherianLocalAlgebra E} {s : Set R.R} (hs : IsTopologicallyGeneratedBy R s) (y : X → Pt R)
    (h : ∀ t ∈ s, ∃ A : Module.End (OE E) M, (A.baseChange (Ql l), fun x => y x t) ∈ Act W) :
    ∃ ψ : R.R →ₐ[OE E] Module.End (OE E) M,
      (∀ b A, ψ b = A ↔ (A.baseChange (Ql l), fun x => y x b) ∈ Act W) ∧
      (∀ b, ψ b = 0 ↔ ∀ x, y x b = 0) ∧ ∀ χ : Pt R, (∀ b, ψ b = 0 → χ b = 0) → ∃ x, χ = y x := by
  classical
  choose ψ hψ using act_ex fd ne hs y h
  have key : ∀ b A, ψ b = A ↔ (A.baseChange (Ql l), fun x => y x b) ∈ Act W :=
    fun b A => ⟨fun e => e ▸ hψ b, act_uniq top (hψ b)⟩
  let ψ' : R.R →ₐ[OE E] Module.End (OE E) M := AlgHom.ofLinearMap
    ⟨⟨ψ, fun a b => (key _ _).2 (by simp only [map_add, LinearMap.baseChange_add]; exact add_mem (hψ a) (hψ b))⟩,
      fun o a => (key _ _).2 (by
        simp only [map_smul, LinearMap.baseChange_smul]; exact (Act W).smul_mem (hψ a) (o : Ql l))⟩
    ((key _ _).2 (by simp only [map_one, LinearMap.baseChange_one]; exact one_mem (Act W)))
    fun a b => (key _ _).2 (by
      simp only [map_mul, LinearMap.baseChange_mul]; exact mul_mem (hψ a) (hψ b))
  refine ⟨ψ', key, fun b => (key b 0).trans ⟨fun e x => ?_, fun e => ?_⟩, fun χ hχ => ?_⟩
  · exact congrFun (act_snd ne (by simpa using e) (zero_mem (Act W))) x
  · simp only [e, LinearMap.baseChange_zero]; exact zero_mem (Act W)
  obtain ⟨Λ, hΛ⟩ := (baer (E := E)).extension_property _
    (LinearMap.ker_eq_bot.1 ((LinearMap.ker ψ'.toLinearMap).ker_liftQ_eq_bot ψ'.toLinearMap le_rfl le_rfl))
    ((LinearMap.ker ψ'.toLinearMap).liftQ χ.toLinearMap hχ)
  have h1 : ∀ b, Λ (ψ b) = χ b := fun b => LinearMap.congr_fun hΛ (Submodule.Quotient.mk b)
  let e := Module.Free.chooseBasis (OE E) M
  let e' := Algebra.TensorProduct.basis (Ql l) e
  let Λ' : Module.End (Ql l) (Ql l ⊗[OE E] M) →ₗ[Ql l] Ql l := ∑ i, ∑ j,
    Λ ((LinearMap.toMatrix e e).symm (Matrix.single i j 1)) •
      (Matrix.entryLinearMap (Ql l) (Ql l) i j).comp (LinearMap.toMatrix e' e').toLinearMap
  have h2 : ∀ A : Module.End (OE E) M, Λ' (A.baseChange (Ql l)) = Λ A := fun A => by
    have : A = ∑ i, ∑ j, LinearMap.toMatrix e e A i j •
        (LinearMap.toMatrix e e).symm (Matrix.single i j 1) := by
      simp only [← map_smul, ← map_sum, LinearEquiv.eq_symm_apply, Matrix.smul_single, smul_eq_mul,
        mul_one]
      exact Matrix.matrix_eq_sum_single _
    conv_rhs => rw [this]
    simp only [map_sum, map_smul]
    simp [Λ', e', LinearMap.sum_apply, LinearMap.toMatrix_baseChange, Algebra.smul_def, mul_comm]
  obtain ⟨g, hg⟩ := graph_ext (Act W).toSubmodule fun p h p' h' e =>
    act_fst top (v := p.2) h (e ▸ h')
  let L := Λ'.comp g
  have h3 : ∀ b, L (fun x => y x b) = χ b := fun b =>
    (congrArg Λ' (hg _ (hψ b))).trans ((h2 _).trans (h1 b))
  by_contra hc
  have := Fintype.ofFinite X
  refine (linearIndependent_toLinearMap (OE E) R.R (Ql l)).notMem_span_image (s := Set.range y) (x := χ)
    (fun ⟨x, e⟩ => hc ⟨x, e.symm⟩) ?_
  have h4 : χ.toLinearMap = ∑ x, L (fun j => if x = j then 1 else 0) • (y x).toLinearMap := by
    ext b
    rw [AlgHom.toLinearMap_apply, ← h3, LinearMap.pi_apply_eq_sum_univ]
    simp [LinearMap.sum_apply, mul_comm]
  rw [h4]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨x, rfl⟩, rfl⟩)

structure MatrixHeckeAction {a d : ℕ} {K : Subgroup G} {A : Type} [CommRing A] [Algebra (OE E) A]
    (H : HeckeModule E K a (Fin d → A)) (R : CompleteNoetherianLocalAlgebra E) (r : Rep a R.R) (y : H.X → Pt R)
    (Ψ : R.R →ₐ[OE E] Matrix (Fin d) (Fin d) A) : Prop where
  pt : ∀ x, ∃ β, IsPt K r (y x : R.R →+* Ql l) (cj β (H.r x))
  tr : ∀ g ∈ K, ∀ v, Ψ (r g).val.trace *ᵥ v = H.t g v
  ker : ∀ b, Ψ b = 0 ↔ ∀ x, y x b = 0
  chr : ∀ χ : Pt R, (∀ b, Ψ b = 0 → χ b = 0) → ∃ x, χ = y x

theorem tr_pt {a : ℕ} {K : Subgroup G} {A : Type} [CommRing A] {r : Rep a A} {y : A →+* Ql l}
    {σ : Rep a (Ol l)} {β} (h : IsPt K r y (cj β σ)) {g} (hg : g ∈ K) :
    y (r g).val.trace = (gen σ g).val.trace := by
  have h1 := congrArg (fun u => u.val.trace) (h g hg)
  simp only [gen, cj, map_mul, map_inv, Units.val_mul, Matrix.trace_units_conj] at h1
  exact (AddMonoidHom.map_trace y _).trans h1

theorem heckeM {a d : ℕ} {K : Subgroup G} {A ι : Type} [CommRing A] [Algebra (OE E) A]
    [Module.Finite (OE E) A] [Module.Free (OE E) A] (fd : FiniteDimensional ℚ_[l] E)
    (H : HeckeModule E K a (Fin d → A)) (R : CompleteNoetherianLocalAlgebra E) (r : Rep a R.R) (y : H.X → Pt R)
    (hs : IsTopologicallyGeneratedBy R {t | ∃ g ∈ K, t = (r g).val.trace})
    (pt : ∀ x, ∃ β, IsPt K r (y x : R.R →+* Ql l) (cj β (H.r x))) (u : ι → A) (δ : ι → R.R)
    (hu : ∀ W : Subalgebra (OE E) A, (∀ i, u i ∈ W) → ∀ s, s ∈ W)
    (hδ : ∀ i x, ∀ w ∈ H.W x,
      (u i • LinearMap.id : Module.End (OE E) (Fin d → A)).baseChange (Ql l) w = y x (δ i) • w) :
    ∃ Ψ, MatrixHeckeAction H R r y Ψ ∧ ∀ i, Ψ (δ i) = Matrix.scalar _ (u i) := by
  have := H.fin
  have h0 : ∀ g ∈ K, ((H.t g).baseChange (Ql l), fun x => y x (r g).val.trace) ∈ Act H.W :=
    fun g hg x w hw => by
      obtain ⟨β, hβ⟩ := pt x
      exact (H.act g hg x w hw).trans (congrArg (· • w) (tr_pt hβ hg).symm)
  obtain ⟨ψ, h1, h2, h3⟩ := hecke fd H.top H.ne hs y (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, h0 g hg⟩)
  have h4 : ∀ i, ψ (δ i) = u i • LinearMap.id := fun i => (h1 _ _).2 (hδ i)
  have lin : ∀ b (s : A) v, ψ b (s • v) = s • ψ b v := fun b s => hu
    { carrier := {s | ∀ v, ψ b (s • v) = s • ψ b v}
      mul_mem' := fun h h' v => by rw [mul_smul, h, h', mul_smul]
      add_mem' := fun h h' v => by rw [add_smul, map_add, h, h', add_smul]
      algebraMap_mem' := fun o v => by simp }
    (fun i v => by
      have := LinearMap.congr_fun ((map_mul ψ b (δ i)).symm.trans
        ((congrArg ψ (mul_comm _ _)).trans (map_mul ψ _ _))) v
      simpa [h4] using this) s
  let m : R.R → Matrix (Fin d) (Fin d) A := fun b =>
    LinearMap.toMatrix' (⟨⟨ψ b, map_add _⟩, lin b⟩ : (Fin d → A) →ₗ[A] Fin d → A)
  have hm : ∀ b v, m b *ᵥ v = ψ b v := fun b v => LinearMap.toMatrix'_mulVec _ v
  have ex : ∀ {p p' : Matrix (Fin d) (Fin d) A}, (∀ v, p *ᵥ v = p' *ᵥ v) → p = p' := fun h =>
    Matrix.toLin'.injective (LinearMap.ext h)
  let Ψ : R.R →ₐ[OE E] Matrix (Fin d) (Fin d) A := AlgHom.ofLinearMap
    ⟨⟨m, fun b c => ex fun v => by simp [Matrix.add_mulVec, hm]⟩,
      fun o b => ex fun v => by simp [Matrix.smul_mulVec, hm]⟩
    (ex fun v => by simp [hm]) fun b c => ex fun v => by simp [← Matrix.mulVec_mulVec, hm]
  have hk : ∀ b, Ψ b = 0 ↔ ψ b = 0 := fun b => ⟨fun e => LinearMap.ext fun v => by
    rw [← hm, show m b = 0 from e]; simp, fun e => ex fun v => (hm b v).trans (by simp [e])⟩
  refine ⟨Ψ, ⟨pt, fun g hg v => (hm _ v).trans (by rw [(h1 _ _).2 (h0 g hg)]),
    fun b => (hk b).trans (h2 b), fun χ h => h3 χ fun b e => h b ((hk b).2 e)⟩,
    fun i => ex fun v => (hm _ v).trans ?_⟩
  ext j
  simp [h4, Matrix.mulVec_diagonal]

end PolarisedDeformation.th1
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 PolarisedDeformation.ca2 Matrix.GeneralLinearGroup

namespace PolarisedDeformation.th1
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {A B : CompleteNoetherianLocalAlgebra E}

theorem one_iff {β : GL (Fin a) A.R} : One A β ↔ map (rr A) β = 1 := by
  rw [← map_one (map (n := Fin a) (rr A)), ← cong_iff, ker_residueMap]; rfl
theorem one_one : One A (1 : GL (Fin a) A.R) := one_iff.2 (map_one _)
theorem CongruentToOne.mul {β γ : GL (Fin a) A.R} (h : One A β) (h' : One A γ) : One A (β * γ) :=
  one_iff.2 (by rw [map_mul, one_iff.1 h, one_iff.1 h', one_mul])
theorem CongruentToOne.inv {β : GL (Fin a) A.R} (h : One A β) : One A β⁻¹ :=
  one_iff.2 (by rw [map_inv, one_iff.1 h, inv_one])
theorem map_rr_map_algHom (f : A.R →ₐ[OE E] B.R) (β : GL (Fin a) A.R) :
    map (rr B) (map (f : A.R →+* B.R) β) = map (rr A) β := by
  ext i j; exact residueMap_algHom₂ f _
theorem CongruentToOne.map {β : GL (Fin a) A.R} (h : One A β) (f : A.R →ₐ[OE E] B.R) :
    One B (map (f : A.R →+* B.R) β) := one_iff.2 ((map_rr_map_algHom f β).trans (one_iff.1 h))
theorem one_lift (f : A.R →ₐ[OE E] B.R) (hf : Function.Surjective f) {β : GL (Fin a) B.R} (h : One B β) :
    ∃ γ, One A γ ∧ map (f : A.R →+* B.R) γ = β := by
  choose m hm using fun i j => hf (β.val i j)
  obtain ⟨u, hu⟩ := GL_lift A m (map (rr B) β) fun i j => by rw [← residueMap_algHom₂ f, hm]; rfl
  have e : map (f : A.R →+* B.R) u = β := by
    ext i j
    exact (congrArg (fun m => f (m i j)) hu).trans (hm i j)
  exact ⟨u, one_iff.2 (by rw [← map_rr_map_algHom f, e, one_iff.1 h]), e⟩
noncomputable def toO (y : Pt A) : A.R →+* Ol l :=
  (y : A.R →+* Ql l).codRestrict (Ol l) fun r => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le A y r)
theorem isPt_comp_conj {K : Subgroup G} {R : Type} [CommRing R] (f : R →+* A.R) (y : Pt A) {r : Rep a R}
    {s : Rep a A.R} {β σ} (h : ∀ g ∈ K, push f r g = cj β s g) (h' : IsPt K s (y : A.R →+* Ql l) σ) :
    IsPt K r ((y : A.R →+* Ql l).comp f) (cj (map (toO y) β) σ) := fun g hg => by
  have e : push ((y : A.R →+* Ql l).comp f) r g = map (y : A.R →+* Ql l) (push f r g) := rfl
  rw [e, h g hg]
  simp only [gen, cj, map_mul, map_inv]
  rw [show map (y : A.R →+* Ql l) (s g) = gen σ g from h' g hg]
  rfl
theorem conjRep_conjRep₃ {R : Type} [CommRing R] (β γ : GL (Fin a) R) (r : Rep a R) :
    cj β (cj γ r) = cj (β * γ) r := by
  ext1 g; simp [cj, mul_assoc]
theorem conjRep_one₃ {R : Type} [CommRing R] (r : Rep a R) : cj 1 r = r := by ext1 g; simp [cj]
theorem push_conjRep {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (β : GL (Fin a) R) (r : Rep a R)
    (g) : push f (cj β r) g = cj (map f β) (push f r) g := by simp [cj, push]
theorem conjRep_congr {R : Type} [CommRing R] (β : GL (Fin a) R) {r r' : Rep a R} {g} (h : r g = r' g) :
    cj β r g = cj β r' g := by simp [cj, h]

variable {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ} {Q : TaylorWilesData₂ E q}
theorem taylorWiles_nil_ok : (TaylorWilesData₂.nil E).Ok F L T ρb N :=
  ⟨(·.elim0), (·.elim0), (·.elim0), (·.elim0), (·.elim0), (·.elim0), (·.elim0)⟩
theorem globalLift_cj (hW : D.TWb) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r γ}
    (hr : PolarisedTaylorWilesLift F L T ρb Q A r) (hγ : One A γ) : PolarisedTaylorWilesLift F L T ρb Q A (cj γ r) :=
  ((hW l a E F L T ρb q N Q A r h hQ).1 hr).2.1 A (AlgHom.id _ _) γ⁻¹ _ (CongruentToOne.inv hγ) fun g _ => by
    rw [conjRep_conjRep₃, inv_mul_cancel, conjRep_one₃]; rfl
theorem isUnivG_conjRep (hW : D.TWb) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r γ}
    (hr : IsUnivG F L T ρb Q A r) (hγ : One A γ) : IsUnivG F L T ρb Q A (cj γ r) := by
  refine ⟨globalLift_cj hW h hQ hr.1 hγ, fun B σ hσ => (existsUnique_congr fun f => ?_).1 (hr.2 B σ hσ)⟩
  refine ⟨fun ⟨β, h1, h2⟩ => ⟨_, CongruentToOne.mul (CongruentToOne.map hγ f) h1, fun g hg => ?_⟩,
    fun ⟨β, h1, h2⟩ => ⟨_, CongruentToOne.mul (CongruentToOne.inv (CongruentToOne.map hγ f)) h1, fun g hg => ?_⟩⟩
  · rw [push_conjRep, conjRep_congr _ (h2 g hg), conjRep_conjRep₃]
  · rw [← conjRep_conjRep₃, ← conjRep_congr _ ((push_conjRep _ _ _ _).symm.trans (h2 g hg)), conjRep_conjRep₃, inv_mul_cancel, conjRep_one₃]
theorem pts_ex (hW : D.TWb) (hP : D.Pts) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r}
    (hr : IsUnivG F L T ρb Q A r) {σ} {τ : Fin q → G} {c : Fin q → Ql l} (hσ : GPt F L T ρb Q.P σ)
    (hτ : ∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L)
    (hc : ∀ i, IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) σ (τ i) (c i)) :
    ∃ y : Pt A, (∃ β, IsPt (Gal L) r (y : A.R →+* Ql l) (cj β σ)) ∧
      ∀ i e ψ, IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ → y (ψ (τ i)) = c i := by
  obtain ⟨B, y, s, -, h1, h2, h3⟩ := hP l a E F L T ρb q N Q σ τ c h hQ hσ hτ hc
  obtain ⟨f, ⟨β, h4, h5⟩, -⟩ := hr.2 B s h1
  refine ⟨y.comp f, ⟨_, isPt_comp_conj (f : A.R →+* B.R) y h5 h2⟩, fun i e ψ hψ => ?_⟩
  obtain ⟨e', ψ', h6⟩ := h1.tw i
  exact (congrArg y ((((hW l a E F L T ρb q N Q A r h hQ).1 hr.1).1 i e ψ hψ _ (hτ i)).2
    B f β s e' ψ' h4 h5 h6)).trans (h3 i e' ψ' h6)
theorem cls_ex (hW : D.TWb) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv}
    (hv : AreUniversalLocalLifts L ρb Rv ρv) {r γ} (hr : IsFrm F L T ρb Q A r γ) : ∃ f, Cls L ρv r γ f := by
  choose f hf using fun P : T => ((hv P).2 A (cj (γ P) r) (by
    have := (globalLift_cj hW h hQ hr.1 (hr.2.1 P)).lift
    exact ⟨fun x hx y hy => this.hom x hx.2 y hy.2, fun n => (this.cont n).imp fun U hU =>
      ⟨hU.1, fun g hg hg' => hU.2 g hg hg'.2⟩, fun g hg => this.red g hg.2⟩)).exists
  exact ⟨f, hf⟩
theorem univ_pair (hW : D.TWb) (hU : D.Univ) (h : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {r₀}
    (hr : IsUnivG F L T ρb (TaylorWilesData₂.nil E) B r₀) : ∃ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R) (p : A.R →ₐ[OE E] B.R),
      IsUnivG F L T ρb Q A r ∧ Function.Surjective p ∧
      (∀ g ∈ Gal L, push (p : A.R →+* B.R) r g = r₀ g) ∧ ∀ i e ψ,
        IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A r e ψ → ∀ τ ∈ Ine (Q.P i) ⊓ Gal L,
          ψ τ - 1 ∈ maximalIdeal A.R ∧ p (ψ τ) = 1 := by
  obtain ⟨A, r, h1⟩ := (hU l a E F L T ρb q N Q h hQ).1
  obtain ⟨h0, h0'⟩ := (hW l a E F L T ρb q N Q B r₀ h hQ).2 hr.1
  obtain ⟨p, ⟨β, h2, h3⟩, -⟩ := h1.2 B r₀ h0
  have hp : Function.Surjective p :=
    IsTopologicallyGeneratedBy.surj ((hU l a E F L T ρb 0 0 _ h taylorWiles_nil_ok).2 B r₀ hr) p (by
      rintro _ ⟨g, hg, rfl⟩
      have h1 := congrArg (fun u => u.val.trace) (h3 g hg)
      simp only [cj, Units.val_mul, Matrix.trace_units_conj] at h1
      exact ⟨_, (AddMonoidHom.map_trace p _).trans h1⟩)
  obtain ⟨γ, h4, h5⟩ := one_lift p hp (CongruentToOne.inv h2)
  have h6 := isUnivG_conjRep hW h hQ h1 h4
  have h7 : ∀ g ∈ Gal L, push (p : A.R →+* B.R) (cj γ r) g = r₀ g := fun g hg => by
    rw [push_conjRep, conjRep_congr _ (h3 g hg), conjRep_conjRep₃, h5, inv_mul_cancel, conjRep_one₃]
  refine ⟨A, _, p, h6, hp, h7, fun i e ψ hψ τ hτ => ?_⟩
  obtain ⟨e', he⟩ := h0' i
  have := ((hW l a E F L T ρb q N Q A _ h hQ).1 h6.1).1 i e ψ hψ τ hτ
  exact ⟨this.1, this.2 B p 1 r₀ e' 1 one_one (by rwa [conjRep_one₃]) he⟩

theorem kill_J (fd : FiniteDimensional ℚ_[l] E) {d h : ℕ} {D : Type} [CommRing D] [Algebra (OE E) D]
    {H : HeckeModule E (Gal L) a (Fin d → D)} {r : Rep a A.R} {y Ψ} (hH : MatrixHeckeAction H A r y Ψ) {Rv : CompleteNoetherianLocalAlgebra E} {ρv}
    {P : Ideal Zb} {S : Rep a (Ol l) → Prop} {J} (hJ : Cuts (loc L P) ρb Rv ρv S J)
    (hS : ∀ x, S (H.r x) ∧ H.r x ∈ Lifts (Gal L) ρb) (f : Rv.R →ₐ[OE E] (psC A h).R) {γ}
    (hf : ∀ g ∈ loc L P, push (f : Rv.R →+* (psC A h).R) ρv g =
      cj γ (push (constPowerSeriesAlgHom A h : A.R →+* (psC A h).R) r) g) {b} (hb : b ∈ J) (n) :
    Ψ (MvPowerSeries.coeff n (f b : MvPowerSeries (Fin h) A.R)) = 0 := by
  refine (hH.ker _).2 fun x => ?_
  let m : (psC A h).R →+* MvPowerSeries (Fin h) (Ql l) := MvPowerSeries.map (y x : A.R →+* Ql l)
  have : IsDomain (MvPowerSeries (Fin h) (Ql l)) := NoZeroDivisors.to_isDomain _
  suffices e : m (f b) = 0 from congrArg (MvPowerSeries.coeff n) e
  by_contra h0
  obtain ⟨w, h1, h2⟩ := dens_a fd (psC A h) (RingHom.ker m) (RingHom.ker_isPrime m) (fun e => by
    rw [RingHom.mem_ker, map_natCast] at e
    exact l_ne (by simpa using congrArg MvPowerSeries.constantCoeff e)) _ h0
  obtain ⟨x', e⟩ := hH.chr (w.comp (constPowerSeriesAlgHom A h)) fun c hc => h1 (by
    refine (MvPowerSeries.map_C _ c).trans ?_
    rw [show (y x : A.R →+* Ql l) c = 0 from (hH.ker c).1 hc x, map_zero])
  obtain ⟨β, hβ⟩ := hH.pt x'
  rw [← e] at hβ
  have h3 := isPt_comp_conj (f : Rv.R →+* (psC A h).R) w hf (σ := cj β (H.r x')) fun g hg => hβ g hg.2
  rw [conjRep_conjRep₃] at h3
  have h4 := (hS x').2
  exact h2 (hJ _ _ (w.comp f) (hS x').1 ⟨⟨fun x hx y hy => h4.1.1 x hx.2 y hy.2,
    h4.1.2.mono fun g hg => hg.2⟩, fun g hg => h4.2 g hg.2⟩ h3 hb)

end PolarisedDeformation.th1
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 PolarisedDeformation.ca2 MvPowerSeries Module

namespace PolarisedDeformation.th1
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {T : Finset (Ideal Zb)} {κ : Type} {d h₀ q g N : ℕ}

noncomputable def mp {A B : CompleteNoetherianLocalAlgebra E} (h : ℕ) (p : A.R →ₐ[OE E] B.R) : (psC A h).R →ₐ[OE E] (psC B h).R :=
  mapAlgHom (σ := Fin h) p
theorem mp_C {A B : CompleteNoetherianLocalAlgebra E} (h : ℕ) (p : A.R →ₐ[OE E] B.R) (b) : mp h p (constPowerSeriesAlgHom A h b) = constPowerSeriesAlgHom B h (p b) :=
  map_C (p : A.R →+* B.R) b
theorem mp_X {A B : CompleteNoetherianLocalAlgebra E} (h : ℕ) (p : A.R →ₐ[OE E] B.R) (i) :
    mp h p (X i : MvPowerSeries (Fin h) A.R) = (X i : MvPowerSeries (Fin h) B.R) :=
  map_X (p : A.R →+* B.R) i
theorem mp_surj {A B : CompleteNoetherianLocalAlgebra E} (h : ℕ) {p : A.R →ₐ[OE E] B.R} (hp : Function.Surjective p) :
    Function.Surjective (mp h p) := fun (c : MvPowerSeries (Fin h) B.R) => by
  choose b hb using fun n => hp (c n)
  exact ⟨b, funext hb⟩

structure Lev {Rv : T → CompleteNoetherianLocalAlgebra E} (J : κ → ∀ P, Ideal (Rv P).R) (R₀ : CompleteNoetherianLocalAlgebra E)
    (f₀ : ∀ P, (Rv P).R →ₐ[OE E] (psC R₀ h₀).R) (Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E))
    (A : CompleteNoetherianLocalAlgebra E) (p : A.R →ₐ[OE E] R₀.R) (Ψ : κ → A.R →ₐ[OE E] Matrix (Fin d) (Fin d) (DiamondGroupRing E q N))
    (δ : Fin q → A.R) (f : ∀ P, (Rv P).R →ₐ[OE E] (psC A h₀).R) (x : Fin g → (psC A h₀).R) : Prop where
  surj : Function.Surjective p
  dia : ∀ k i, Ψ k (δ i) = Matrix.scalar _ (gn E q N i)
  max : ∀ i, δ i - 1 ∈ maximalIdeal A.R
  one : ∀ i, p (δ i) = 1
  aug : ∀ (D : Type) [CommRing D] [Finite D] (μ : OE E →+* D) k b,
    (Ψ k b).map (μ.comp (aug E q N : DiamondGroupRing E q N →+* OE E)) = (Ψ₀ k (p b)).map μ
  cong : ∀ (D : Type) [CommRing D] [Finite D] (ν : DiamondGroupRing E q N →+* D), maximalIdealExtension E _ ≤ RingHom.ker ν →
    ∀ k k' b, (Ψ k b).map ν = (Ψ k' b).map ν
  loc : ∀ P, (mp h₀ p).comp (f P) = f₀ P
  mem : ∀ i, x i ∈ maximalIdeal (psC A h₀).R
  gen : maximalIdeal (psC A h₀).R =
    loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam (psC A h₀)
  kill : ∀ k P, ∀ b ∈ J k P, ∀ n, Ψ k (coeff n (f P b : MvPowerSeries (Fin h₀) A.R)) = 0

theorem MatrixHeckeAction.ent {K : Subgroup G} {A : Type} [CommRing A] [Algebra (OE E) A]
    {H : HeckeModule E K a (Fin d → A)} {R : CompleteNoetherianLocalAlgebra E} {r y Ψ} (h : MatrixHeckeAction H R r y Ψ) {s} (hs : s ∈ K) (i j) :
    Ψ (r s).val.trace i j = H.t s (Pi.single j 1) i := by
  rw [← h.tr s hs, Matrix.mulVec_single_one]; rfl

def Pat (Γ : T → Fin a → Fin a → Option (Fin h₀)) (A : CompleteNoetherianLocalAlgebra E) (γ : T → GL (Fin a) (psC A h₀).R) : Prop :=
  ∀ P i i', ((γ P).val - 1) i i' =
    ((Γ P i i').map (X : Fin h₀ → MvPowerSeries (Fin h₀) A.R)).getD 0

theorem lev_ex (hW : D.TWb) (hU : D.Univ) (hP : D.Pts) (hG : D.Gen) {F L : Fld} {ρb : Rep a (kl l)}
    {S : κ → Ideal Zb → Rep a (Ol l) → Prop} {M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)}
    {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep a (Rv P).R} {J : κ → ∀ P, Ideal (Rv P).R}
    (h : Res F L T E ρb) (hv : AreUniversalLocalLifts L ρb Rv ρv)
    (hJ : ∀ k (P : T), Cuts (loc L P.1) ρb (Rv P) (ρv P) (S k P.1) (J k P))
    {Q : TaylorWilesData₂ E q} (hQ : Q.Ok F L T ρb N) (D : Ad E F L ρb) {e} (he : D.Prj Q e)
    (z1 : Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)))
    (z2 : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) ≤ g + a ^ 2 + 1)
    {Γ : T → Fin a → Fin a → Option (Fin h₀)}
    (hΓ : ∀ A r, IsUnivG F L T ρb Q A r → ∃ γ, Pat Γ A γ ∧
      IsFrm F L T ρb Q (psC A h₀) (push (constPowerSeriesAlgHom A h₀ : A.R →+* (psC A h₀).R) r) γ)
    {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ γ₀ f₀} {y₀ : ∀ k, (M₀ k).X → Pt R₀}
    {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)} (h0 : IsUnivG F L T ρb (TaylorWilesData₂.nil E) R₀ r₀) (h1 : Pat Γ R₀ γ₀)
    (h2 : Cls L ρv (push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀) γ₀ f₀)
    (h3 : ∀ k, MatrixHeckeAction (M₀ k) R₀ r₀ (y₀ k) (Ψ₀ k))
    (M : κ → HeckeModule E (Gal L) a (Fin d → DiamondGroupRing E q N)) (τ : Fin q → G)
    (m1 : ∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L)
    (m2 : ∀ k x, GPt F L T ρb Q.P ((M k).r x) ∧ (∀ P ∈ T, S k P ((M k).r x)) ∧ ∀ i, ∃ c,
        IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) ((M k).r x) (τ i) c ∧
        ∀ w ∈ (M k).W x, (diamondGenerator E q N d i).baseChange (Ql l) w = c • w)
    (m3 : ∀ k, ∀ g ∈ Gal L, ∀ m, (fun j => aug E q N ((M k).t g m j)) =
        (M₀ k).t g fun j => aug E q N (m j))
    (m4 : ∀ k k', ∀ g ∈ Gal L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ maximalIdealExtension E (DiamondGroupRing E q N)) :
    ∃ A p Ψ δ f x, Lev (N := N) (q := q) (g := g) J R₀ f₀ Ψ₀ A p Ψ δ f x := by
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨A, r, p, a1, a2, a3, a4⟩ := univ_pair hW hU h hQ h0
  have dn : IsTopologicallyGeneratedBy A _ := (hU l a E F L T ρb q N Q h hQ).2 A r a1
  choose ε ψ hψ using a1.1.tw
  choose c c1 c2 using fun k x => (m2 k x).2.2
  choose y y1 y2 using fun k x => pts_ex hW hP h hQ a1 (m2 k x).1 m1 (c1 k x)
  choose Ψ b1 b2 using fun k => heckeM h.fd (M k) A r (y k) dn (y1 k) (gn E q N) (fun i => ψ i (τ i))
    gr_top fun i x w hw => (c2 k x i w hw).trans (by rw [y2 k x i _ _ (hψ i)])
  obtain ⟨γ, g1, g2⟩ := hΓ A r a1
  obtain ⟨f, hf⟩ := cls_ex hW h hQ hv g2
  obtain ⟨x, x1, x2⟩ := hG l a E F L T ρb D q N g Q e Rv ρv _ _ γ f h hQ he hv g2 hf z1 z2
  refine ⟨A, p, Ψ, _, f, x, a2, b2, fun i => (a4 i _ _ (hψ i) _ (m1 i)).1,
    fun i => (a4 i _ _ (hψ i) _ (m1 i)).2, fun D _ _ μ k b => ?_, fun D _ _ ν hν k k' b => ?_,
    fun P => ?_, x1, x2, fun k P b hb => kill_J h.fd (b1 k) (hJ k P)
      (fun x => ⟨(m2 k x).2.1 P P.2, (m2 k x).1.lift⟩) (f P) (hf P) hb⟩
  · refine dn.ext (D := Matrix (Fin d) (Fin d) D)
      (α := (μ.comp (aug E q N : DiamondGroupRing E q N →+* OE E)).mapMatrix.comp (Ψ k).toRingHom)
      (β := (μ.mapMatrix.comp (Ψ₀ k).toRingHom).comp p.toRingHom) (fun o => ?_) ?_ b
    · ext i j
      by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e, aug]
    · rintro _ ⟨s, hs, rfl⟩
      ext i j
      have e : p (r s).val.trace = (r₀ s).val.trace := by
        rw [← a3 s hs]; exact AddMonoidHom.map_trace p _
      change μ (aug E q N (Ψ k _ i j)) = μ (Ψ₀ k (p _) i j)
      rw [e, (b1 k).ent hs, (h3 k).ent hs, congrFun (m3 k s hs _) i]
      refine congrArg (fun v => μ ((M₀ k).t s v i)) (funext fun j' => ?_)
      by_cases e : j' = j <;> simp [e]
  · refine dn.ext (D := Matrix (Fin d) (Fin d) D) (α := ν.mapMatrix.comp (Ψ k).toRingHom)
      (β := ν.mapMatrix.comp (Ψ k').toRingHom) (fun o => by simp) ?_ b
    rintro _ ⟨s, hs, rfl⟩
    ext i j
    change ν (Ψ k _ i j) = ν (Ψ k' _ i j)
    rw [(b1 k).ent hs, (b1 k').ent hs, ← sub_eq_zero, ← map_sub]
    exact hν (m4 k k' s hs _ i)
  · have hl : IsLift E (AutomorphyLiftingStatement.loc L P.1) ρb (maximalIdeal (psC R₀ h₀).R)
        (push (f₀ P : (Rv P).R →+* (psC R₀ h₀).R) (ρv P)) :=
      lift_push (hv P).1 (f₀ P) fun _ => map_max _
    refine ((hv P).2 _ _ hl).unique (fun s hs => ?_) fun _ _ => rfl
    have e1 : Matrix.GeneralLinearGroup.map (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R) (γ P) = γ₀ P := by
      refine Units.ext (sub_left_injective (b := 1) ?_)
      ext i j : 1
      have := congrArg (mp h₀ p) (g1 P i j)
      rw [Matrix.sub_apply, map_sub] at this
      refine .trans ?_ (this.trans (.trans ?_ (h1 P i j).symm))
      · by_cases e : i = j <;> simp [e, Matrix.one_apply]
      · rcases Γ P i j with _ | k
        · exact map_zero _
        · exact mp_X _ _ _
    have e2 : push (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R) (push (constPowerSeriesAlgHom A h₀ : A.R →+* (psC A h₀).R) r) s =
        push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀ s := by
      ext i j : 2
      exact (mp_C _ _ _).trans (congrArg (fun u => constPowerSeriesAlgHom R₀ h₀ (u.val i j)) (a3 s hs.2))
    rw [h2 P s hs, ← e1, ← conjRep_congr _ e2, ← push_conjRep]
    exact congrArg (Matrix.GeneralLinearGroup.map (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R)) (hf P s hs)

end PolarisedDeformation.th1
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 PolarisedDeformation.ca2 MvPowerSeries Module

namespace PolarisedDeformation.th1
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {T : Finset (Ideal Zb)} {κ : Type} {d h₀ q g N : ℕ}

theorem fin_ps (fd : FiniteDimensional ℚ_[l] E) (h n : ℕ) :
    Finite (PS E h ⧸ maximalIdeal (PS E h) ^ n) := fin_pow fd (mvPowerSeriesCompleteLocal fd (Fin h)) n
theorem compl_B (h n : ℕ) : IsAdicComplete ((maximalIdeal (PS E h)).map
    (Ideal.Quotient.mk (maximalIdeal (PS E h) ^ n))) (PS E h ⧸ maximalIdeal (PS E h) ^ n) :=
  compl_nil (N := n) (map_mk_pow _ n)
theorem gr_ext {B : Type} [CommRing B] [Algebra (OE E) B] {α β : DiamondGroupRing E q N →ₐ[OE E] B}
    (h : ∀ i, α (gn E q N i) = β (gn E q N i)) : α = β :=
  AlgHom.ext fun s => gr_top (AlgHom.equalizer α β) h s

theorem mat_ext {A R₀ B B' Z : Type} [CommRing A] [CommRing R₀] [CommRing B] [CommRing B'] [CommRing Z]
    [Finite B'] [IsLocalRing A] [IsNoetherianRing A] {d h : ℕ}
    (Ω : MvPowerSeries (Fin h) A →+* Matrix (Fin d) (Fin d) B)
    (ψ₀ : MvPowerSeries (Fin h) R₀ →+* Matrix (Fin d) (Fin d) Z) (p : A →+* R₀) (fa : B →+* B')
    (fb : Z →+* B') (ΨB : A →+* Matrix (Fin d) (Fin d) B) (Ψ0 : R₀ →+* Matrix (Fin d) (Fin d) Z)
    (hΩC : ∀ b, Ω (C b) = ΨB b) (hψC : ∀ b, ψ₀ (C b) = Ψ0 b) (hb : ∀ b, (ΨB b).map fa = (Ψ0 (p b)).map fb)
    (x : Fin h → B) (z : Fin h → Z) (hΩX : ∀ j, Ω (X j) = Matrix.scalar _ (x j))
    (hψX : ∀ j, ψ₀ (X j) = Matrix.scalar _ (z j)) (hxz : ∀ j, fa (x j) = fb (z j)) (c) :
    (Ω c).map fa = (ψ₀ (MvPowerSeries.map p c)).map fb :=
  ps_ext (α := fa.mapMatrix.comp Ω) (β := (fb.mapMatrix.comp ψ₀).comp (MvPowerSeries.map p))
    (fun b => by simp [hΩC, hψC, hb]) (fun j => by
      simp only [RingHom.comp_apply, map_X, hΩX, hψX]
      ext a b
      by_cases e : a = b <;> simp [e, hxz]) c

abbrev PowerSeriesTruncation (E : Cf l) (h N : ℕ) : Type := PS E h ⧸ maximalIdeal (PS E h) ^ N

theorem p3 (fd : FiniteDimensional ℚ_[l] E) {Rv : T → CompleteNoetherianLocalAlgebra E} {J : κ → ∀ P, Ideal (Rv P).R}
    {R₀ : CompleteNoetherianLocalAlgebra E} {f₀ : ∀ P, (Rv P).R →ₐ[OE E] (psC R₀ h₀).R}
    {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)} (ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀)
    (hρ : ∀ i, ρS (X (Fin.castAdd h₀ i)) = 0)
    (ψ₀ : κ → (psC R₀ h₀).R →+* Matrix (Fin d) (Fin d) (PS E (q + h₀) ⧸ RingHom.ker ρS))
    (hψC : ∀ k b, ψ₀ k (constPowerSeriesAlgHom R₀ h₀ b) = (Ψ₀ k b).map (algebraMap _ _))
    (hψX : ∀ k j, ψ₀ k (X j) = Matrix.scalar _ (Ideal.Quotient.mk _ (X (Fin.natAdd q j))))
    {N' : ℕ} {A p Ψ δ f x} (hL : Lev (N := N') (q := q) (g := g) J R₀ f₀ Ψ₀ A p Ψ δ f x)
    (ω : DiamondGroupRing E q N' →ₐ[OE E] PowerSeriesTruncation E (q + h₀) N)
    (hω : ∀ i, ω (gn E q N' i) = Ideal.Quotient.mk _ (1 + X (Fin.castAdd h₀ i)))
    (Ω : MvPowerSeries (Fin h₀) A.R →+* Matrix (Fin d) (Fin d) (PowerSeriesTruncation E (q + h₀) N)) {k}
    (hΩC : ∀ b, Ω (C b) = ((ω : DiamondGroupRing E q N' →+* PowerSeriesTruncation E (q + h₀) N).mapMatrix.comp (Ψ k).toRingHom) b)
    (hΩX : ∀ j, Ω (X j) = Matrix.scalar _ (Ideal.Quotient.mk _ (X (Fin.natAdd q j)))) (c) :
    (Ω c).map (Ideal.Quotient.factor le_sup_right) =
      (ψ₀ k (mp h₀ p c)).map (Ideal.Quotient.factor (le_sup_left (b := maximalIdeal (PS E (q + h₀)) ^ N))) := by
  have := noethO fd
  have := fin_ps fd (q + h₀) N
  have : Finite (PS E (q + h₀) ⧸ (RingHom.ker ρS ⊔ maximalIdeal (PS E (q + h₀)) ^ N)) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective le_sup_right)
  have e0 : (Ideal.Quotient.factorₐ (OE E) (le_sup_right (a := RingHom.ker ρS))).comp ω =
      (Algebra.ofId _ _).comp (aug E q N') := gr_ext fun i => by
    rw [AlgHom.comp_apply, hω, AlgHom.comp_apply, aug, gn, AddMonoidAlgebra.lift_single, one_smul,
      MonoidHom.one_apply, map_one]
    change Ideal.Quotient.mk _ _ = _
    rw [← map_one (Ideal.Quotient.mk (RingHom.ker ρS ⊔ maximalIdeal (PS E (q + h₀)) ^ N)),
      Ideal.Quotient.eq]
    refine Ideal.mem_sup_left ?_
    simp [RingHom.mem_ker, hρ]
  refine mat_ext Ω (ψ₀ k) (p : A.R →+* R₀.R) _ _ _
    ((algebraMap (OE E) (PS E (q + h₀) ⧸ RingHom.ker ρS)).mapMatrix.comp (Ψ₀ k).toRingHom)
    hΩC (fun b => by rw [RingHom.comp_apply, RingHom.mapMatrix_apply]; exact hψC k b) (fun b => ?_) _ _ hΩX
    (hψX k) (fun j => rfl) c
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_map]
  refine (congrArg (fun μ => (Ψ k b).map μ)
    (congrArg DFunLike.coe (congrArg AlgHom.toRingHom e0))).trans ?_
  exact hL.aug _ (algebraMap (OE E) _) k b


theorem p7 (fd : FiniteDimensional ℚ_[l] E) {Rv : T → CompleteNoetherianLocalAlgebra E} {J : κ → ∀ P, Ideal (Rv P).R}
    {R₀ : CompleteNoetherianLocalAlgebra E} {f₀ : ∀ P, (Rv P).R →ₐ[OE E] (psC R₀ h₀).R}
    {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)}
    {N' : ℕ} {A p Ψ δ f x} (hL : Lev (N := N') (q := q) (g := g) J R₀ f₀ Ψ₀ A p Ψ δ f x)
    (ω : DiamondGroupRing E q N' →ₐ[OE E] PowerSeriesTruncation E (q + h₀) N)
    (Ω : κ → MvPowerSeries (Fin h₀) A.R →+* Matrix (Fin d) (Fin d) (PowerSeriesTruncation E (q + h₀) N))
    (hΩC : ∀ k b, Ω k (C b) = ((ω : DiamondGroupRing E q N' →+* PowerSeriesTruncation E (q + h₀) N).mapMatrix.comp (Ψ k).toRingHom) b)
    (hΩX : ∀ k j, Ω k (X j) = Matrix.scalar _ (Ideal.Quotient.mk _ (X (Fin.natAdd q j)))) (k k' c) :
    (Ω k c).map (Ideal.Quotient.factor (le_sup_right (a := maximalIdealExtension E (PS E (q + h₀))))) =
      (Ω k' c).map (Ideal.Quotient.factor le_sup_right) := by
  have := noethO fd
  have := fin_ps fd (q + h₀) N
  have : Finite (PS E (q + h₀) ⧸ (maximalIdealExtension E (PS E (q + h₀)) ⊔ maximalIdeal (PS E (q + h₀)) ^ N)) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective le_sup_right)
  have := mat_ext (Ω k) (Ω k') (RingHom.id A.R)
    (Ideal.Quotient.factor (le_sup_right (a := maximalIdealExtension E (PS E (q + h₀)))))
    (Ideal.Quotient.factor (le_sup_right (a := maximalIdealExtension E (PS E (q + h₀))))) _ _ (hΩC k) (hΩC k') (fun b => ?_) _ _ (hΩX k) (hΩX k')
    (fun j => rfl) c
  · rwa [MvPowerSeries.map_id, RingHom.id_apply] at this
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_map, RingHom.id_apply]
  refine hL.cong _ ((Ideal.Quotient.factor le_sup_right).comp (ω : DiamondGroupRing E q N' →+* PowerSeriesTruncation E (q + h₀) N))
    (Ideal.span_le.2 ?_) k k' b
  rintro _ ⟨o, ho, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, RingHom.coe_coe, ω.commutes,
    ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨o, ho, rfl⟩)

theorem lev_patch (fd : FiniteDimensional ℚ_[l] E) {Rv : T → CompleteNoetherianLocalAlgebra E} {J : κ → ∀ P, Ideal (Rv P).R}
    {R₀ : CompleteNoetherianLocalAlgebra E} {f₀ : ∀ P, (Rv P).R →ₐ[OE E] (psC R₀ h₀).R}
    {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)} {R : CompleteNoetherianLocalAlgebra E} {fR xR}
    (hR : IsCop Rv g R fR xR) (ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀)
    (θ₀ : PS E h₀ →ₐ[OE E] (psC R₀ h₀).R)
    (hρ : ∀ i, ρS (X (Fin.castAdd h₀ i)) = 0) (hρ' : ∀ j, ρS (X (Fin.natAdd q j)) = X j)
    (hθ : ∀ j, θ₀ (X j) = X j)
    (ψ₀ : κ → (psC R₀ h₀).R →+* Matrix (Fin d) (Fin d) (PS E (q + h₀) ⧸ RingHom.ker ρS))
    (hψC : ∀ k b, ψ₀ k (constPowerSeriesAlgHom R₀ h₀ b) = (Ψ₀ k b).map (algebraMap _ _))
    (hψX : ∀ k j, ψ₀ k (X j) = Matrix.scalar _ (Ideal.Quotient.mk _ (X (Fin.natAdd q j))))
    {N' : ℕ} (hN : N ≤ N') {A p Ψ δ f x} (hL : Lev (N := N') (q := q) (g := g) J R₀ f₀ Ψ₀ A p Ψ δ f x) :
    ∃ (π : R.R →ₐ[OE E] (psC R₀ h₀).R) (φ : PS E (q + h₀) →ₐ[OE E] R.R)
      (ψ : κ → R.R →+* Matrix (Fin d) (Fin d) (PowerSeriesTruncation E (q + h₀) N)),
      Function.Surjective π ∧
      (∀ k s, ψ k (φ s) = Matrix.scalar (Fin d) (Ideal.Quotient.mk _ s)) ∧
      (∀ k r, (ψ k r).map (Ideal.Quotient.factor le_sup_right) =
        (ψ₀ k (π r)).map (Ideal.Quotient.factor (le_sup_left (b := maximalIdeal (PS E (q + h₀)) ^ N)))) ∧
      (∀ P, π.comp (fR P) = f₀ P) ∧ (∀ i, π (φ (X i)) = θ₀ (ρS (X i))) ∧
      (∀ k P, ∀ b ∈ J k P, ψ k (fR P b) = 0) ∧
      ∀ k k' r i j, Ideal.Quotient.factor (le_sup_right (a := maximalIdealExtension E (PS E (q + h₀)))) (ψ k r i j) =
        Ideal.Quotient.factor le_sup_right (ψ k' r i j) := by
  have := noethO fd
  have := fin_ps fd (q + h₀) N
  let B := PowerSeriesTruncation E (q + h₀) N
  let mk := Ideal.Quotient.mk (maximalIdeal (PS E (q + h₀)) ^ N)
  have hm : ∀ i, (X i : PS E (q + h₀)) ∈ maximalIdeal _ := X_max
  obtain ⟨ω, hω⟩ := gr_lift (E := E) (q := q) (N := N') (fun i => mk (1 + X (Fin.castAdd h₀ i))) fun i => by
    rw [← map_pow, ← sub_eq_zero, ← map_one mk, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (by omega) (pow_prime_pow_sub_one_mem_ideal_pow (mem_max.2 (by simpa using mem_lam.2 (norm_natCast_coefficientRing_lt_one (E := E))))
      (by simpa using hm _) N')
  have := compl_B (E := E) (q + h₀) N
  choose Ω hΩC hΩX hΩ0 using fun k => exists_mvPowerSeries_matrix_ringHom (h := h₀) _ ((ω : DiamondGroupRing E q N' →+* B).mapMatrix.comp (Ψ k).toRingHom)
    (fun j => mk (X (Fin.natAdd q j))) fun j => Ideal.mem_map_of_mem _ (hm _)
  obtain ⟨θ, hθ1, hθ2⟩ := (hR.up (psC A h₀) (fun P => f P) x hL.mem).exists
  have hθs : Function.Surjective θ := surj_hom θ (by
    rw [hL.gen, ← lam_map θ]
    refine sup_le (sup_le (iSup_le fun P => ?_) ?_) (Ideal.map_mono lam_le)
    · rw [← hθ1 P, Ideal.map_le_iff_le_comap]
      exact fun r hr => Ideal.mem_map_of_mem θ (map_max (fR P) hr)
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      rw [← hθ2 i]; exact Ideal.mem_map_of_mem _ (hR.mem i))
  let w : Fin (q + h₀) → (psC A h₀).R :=
    Fin.append (fun i => constPowerSeriesAlgHom A h₀ (δ i - 1)) (fun j => (X j : MvPowerSeries (Fin h₀) A.R))
  have hwl : ∀ i, w (Fin.castAdd h₀ i) = constPowerSeriesAlgHom A h₀ (δ i - 1) := fun i => Fin.append_left _ _ _
  have hwr : ∀ j, w (Fin.natAdd q j) = X j := fun j => Fin.append_right _ _ _
  have hw : ∀ i, w i ∈ maximalIdeal (psC A h₀).R := Fin.addCases
    (fun i => by rw [hwl]; exact map_max (constPowerSeriesAlgHom A h₀) (hL.max i)) (fun j => by rw [hwr]; exact X_max j)
  choose v hv using fun i => hθs (w i)
  obtain ⟨φ, hφ⟩ := ps_ex R v fun i => max_of θ (by rw [hv]; exact hw i)
  have fB := fin_ps fd (q + h₀) N
  refine ⟨(mp h₀ p).comp θ, φ, fun k => (Ω k).comp θ.toRingHom, (mp_surj h₀ hL.surj).comp hθs,
    fun k s => ?_, fun k r => ?_, fun P => ?_, fun i => ?_, fun k P b hb => ?_, fun k k' r i j => ?_⟩
  · have h0 : ∀ o : OE E, Ω k (θ (φ (C o))) = Matrix.scalar (Fin d) (mk (C o)) := fun o => by
      have e1 : (θ (φ (C o)) : MvPowerSeries (Fin h₀) A.R) = C (algebraMap (OE E) A.R o) := by
        rw [RingHom.congr_fun c_eq_algebraMap o, φ.commutes, θ.commutes]
        exact ((constPowerSeriesAlgHom A h₀).commutes o).symm
      rw [e1, hΩC]
      ext i j
      have e2 : ω (AddMonoidAlgebra.single 0 o) = mk (C o) := by
        have := ω.commutes o
        rw [AddMonoidAlgebra.coe_algebraMap] at this
        rw [RingHom.congr_fun c_eq_algebraMap o]
        simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
        exact this.trans (Ideal.Quotient.mk_algebraMap _ _ o).symm
      by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e, e2]
    have h1 : ∀ i, Ω k (θ (φ (X i))) = Matrix.scalar (Fin d) (mk (X i)) := fun i => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hφ, hv, hwl, jC_eq_C, hΩC, RingHom.comp_apply]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hL.dia, map_one,
          RingHom.mapMatrix_apply]
        ext a b
        by_cases e : a = b <;> simp [e, hω]
      · rw [hφ, hv, hwr, hΩX]
    exact ps_ext (α := ((Ω k).comp θ.toRingHom).comp φ.toRingHom) (β := (Matrix.scalar (Fin d)).comp mk)
      h0 h1 s
  · exact p3 fd ρS hρ ψ₀ hψC hψX hL ω hω (Ω k) (hΩC k) (hΩX k) (θ r)
  · rw [AlgHom.comp_assoc, hθ1 P]; exact hL.loc P
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [AlgHom.comp_apply, hφ, hv, hwl, hρ, map_zero]
      simp only [map_sub, map_one]
      rw [mp_C, hL.one, map_one, sub_self]
    · rw [AlgHom.comp_apply, hφ, hv, hwr, hρ', hθ, mp_X]
  · change Ω k (θ (fR P b)) = 0
    rw [show θ (fR P b) = f P b from AlgHom.congr_fun (hθ1 P) b]
    exact hΩ0 k _ fun n => by simp [hL.kill k P b hb n]
  · exact congrFun (congrFun (p7 fd hL ω Ω hΩC hΩX k k' (θ r)) i) j

end PolarisedDeformation.th1
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.ca1 PolarisedDeformation.ca2 MvPowerSeries Module

namespace PolarisedDeformation.th1
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {T : Finset (Ideal Zb)} {κ : Type} {d h₀ q : ℕ}

noncomputable def quotientMatrixRingHom (ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀) (ιS : PS E h₀ →ₐ[OE E] PS E (q + h₀))
    {R₀ : CompleteNoetherianLocalAlgebra E} (Ψ₀ : R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)) :
    (psC R₀ h₀).R →+* Matrix (Fin d) (Fin d) (PS E (q + h₀) ⧸ RingHom.ker ρS) :=
  ((Ideal.Quotient.mk (RingHom.ker ρS)).comp ιS.toRingHom).mapMatrix.comp (hat h₀ Ψ₀.toRingHom)

section
variable {ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀} {ιS : PS E h₀ →ₐ[OE E] PS E (q + h₀)} {R₀ : CompleteNoetherianLocalAlgebra E}
  (Ψ₀ : R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E))
theorem quotientMatrixRingHom_C (b) : quotientMatrixRingHom ρS ιS Ψ₀ (constPowerSeriesAlgHom R₀ h₀ b) = (Ψ₀ b).map (algebraMap _ _) := by
  ext i j
  change Ideal.Quotient.mk _ (ιS ((hat h₀ Ψ₀.toRingHom (C b)) i j)) = _
  rw [hat_C, Matrix.map_apply, RingHom.congr_fun c_eq_algebraMap, ιS.commutes, Ideal.Quotient.mk_algebraMap]
  rfl
theorem quotientMatrixRingHom_X (hι : ∀ j, ιS (X j) = X (Fin.natAdd q j)) (j) :
    quotientMatrixRingHom ρS ιS Ψ₀ (X j) = Matrix.scalar _ (Ideal.Quotient.mk _ (X (Fin.natAdd q j))) := by
  ext a b
  by_cases e : a = b <;> simp [quotientMatrixRingHom, hat_X, hι, e]
theorem coeff_eq_zero_of_quotientMatrixRingHom_eq_zero (hρι : ∀ s, ρS (ιS s) = s) {c} (h : quotientMatrixRingHom ρS ιS Ψ₀ c = 0) (n) :
    Ψ₀ (coeff n (c : MvPowerSeries (Fin h₀) R₀.R)) = 0 := by
  refine (hat_zero Ψ₀.toRingHom).1 ?_ n
  ext i j : 2
  have := congrFun (congrFun h i) j
  simp only [quotientMatrixRingHom, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at this
  rw [← hρι (hat h₀ _ c i j)]
  exact this.symm ▸ (map_zero _).symm
end

theorem gen_conjRep₂ (β : GL (Fin a) (Ol l)) (σ : Rep a (Ol l)) (g) :
    gen (cj β σ) g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) β * gen σ g *
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) β)⁻¹ := by
  simp [gen, cj]
theorem charpoly_conj_generalLinear₂ {R : Type} [CommRing R] (β x : GL (Fin a) R) :
    (β * x * β⁻¹).val.charpoly = x.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]

theorem out (fd : FiniteDimensional ℚ_[l] E) (hP : D.Pts) {F L : Fld} {ρb : Rep a (kl l)}
    {M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep a (Rv P).R}
    (h : Res F L T E ρb) {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ γ₀ f₀} (h0 : IsUnivG F L T ρb (TaylorWilesData₂.nil E) R₀ r₀)
    (dn0 : IsTopologicallyGeneratedBy R₀ {t | ∃ g ∈ Gal L, t = (r₀ g).val.trace})
    (h2 : Cls L ρv (push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀) γ₀ f₀)
    (h2' : IsFrm F L T ρb (TaylorWilesData₂.nil E) (psC R₀ h₀) (push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀) γ₀)
    {y₀ : ∀ k, (M₀ k).X → Pt R₀} {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)}
    (h3 : ∀ k, MatrixHeckeAction (M₀ k) R₀ r₀ (y₀ k) (Ψ₀ k)) {ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀}
    {ιS : PS E h₀ →ₐ[OE E] PS E (q + h₀)} {θ₀ : PS E h₀ →ₐ[OE E] (psC R₀ h₀).R}
    (hρι : ∀ s, ρS (ιS s) = s) (hθ : ∀ j, θ₀ (X j) = X j) (hρ : ∀ i, ρS (X (Fin.castAdd h₀ i)) = 0)
    (hρ' : ∀ j, ρS (X (Fin.natAdd q j)) = X j) {R : CompleteNoetherianLocalAlgebra E} (fR : ∀ P, (Rv P).R →ₐ[OE E] R.R)
    (π' : R.R →ₐ[OE E] (psC R₀ h₀).R) (φ' : PS E (q + h₀) →ₐ[OE E] R.R)
    (ψ' : κ → R.R →+* Matrix (Fin d) (Fin d) (PS E (q + h₀))) (hπ : Function.Surjective π')
    (hsc : ∀ k s, ψ' k (φ' s) = Matrix.scalar (Fin d) s)
    (hcomp : ∀ k, ∃ u : GL (Fin d) (PS E (q + h₀) ⧸ RingHom.ker ρS), ∀ r,
      (ψ' k r).map (Ideal.Quotient.mk _) * u.val = u.val * quotientMatrixRingHom ρS ιS (Ψ₀ k) (π' r))
    (hloc : ∀ P, π'.comp (fR P) = f₀ P) (hπφ : ∀ s, π' (φ' s) = θ₀ (ρS s)) (hd : 0 < d) :
    (∀ σ, GPt F L T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → ∃ y : Pt R,
      (∀ P : T, IsPt (loc L P.1) (ρv P) (y.comp (fR P) : (Rv P).R →+* Ql l) σ) ∧
      ∀ k, y ∈ V R (RingHom.ker (ψ' k)) ↔ ∃ z, Iso (Gal L) (gen σ) (gen ((M₀ k).r z))) ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift F L T ρb (TaylorWilesData₂.nil E) A r →
      ∃ (z : R.R →ₐ[OE E] A.R) (γ : T → GL (Fin a) A.R), (∀ P, One A (γ P)) ∧
        Cls L ρv r γ (fun P => z.comp (fR P)) ∧ (∀ i, z (φ' (X i)) = 0) ∧
        ∀ g ∈ Gal L, ∀ i, (r g).val.charpoly.coeff i ∈ z.range := by
  have hu0 : ∀ k r, ψ' k r = 0 → quotientMatrixRingHom ρS ιS (Ψ₀ k) (π' r) = 0 := fun k r hr => by
    obtain ⟨u, hu⟩ := hcomp k
    have := hu r
    rw [hr, Matrix.map_zero _ (map_zero _), zero_mul] at this
    simpa using congrArg (fun m => (u⁻¹).val * m) this.symm
  refine ⟨fun σ hσ => ?_, fun A r hr => ?_⟩
  · obtain ⟨B, yB, rB, y_injective, hB, hyB, -⟩ := hP l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) σ Fin.elim0 Fin.elim0 h
      taylorWiles_nil_ok hσ (·.elim0) (·.elim0)
    obtain ⟨f, ⟨β, -, hβ2, hβ3⟩, -⟩ := h2'.2.2 B rB (fun _ => 1) hB (fun _ => one_one)
    let y := (yB.comp f).comp π'
    let χ := yB.comp (f.comp (constPowerSeriesAlgHom R₀ h₀))
    have hχ : IsPt (Gal L) r₀ (χ : R₀.R →+* Ql l) (cj (Matrix.GeneralLinearGroup.map (toO yB) β) σ) :=
      isPt_comp_conj ((f.comp (constPowerSeriesAlgHom R₀ h₀) : R₀.R →+* B.R)) yB (fun g hg => hβ2 g hg) hyB
    refine ⟨y, fun P => ?_, fun k => ⟨fun hy => ?_, fun ⟨z, X, hX⟩ => ?_⟩⟩
    · have e : y.comp (fR P) = yB.comp (f.comp (f₀ P)) := by
        rw [← hloc P]; rfl
      have := isPt_comp_conj (K := loc L P.1) ((f.comp (f₀ P) : (Rv P).R →+* B.R)) yB (β := 1) (r := ρv P)
        (fun g hg => ?_) (fun g hg => hyB g hg.2)
      · rw [map_one, conjRep_one₃] at this
        rw [e]; exact this
      have e1 := h2 P g hg
      change Matrix.GeneralLinearGroup.map (f : (psC R₀ h₀).R →+* B.R) (push (f₀ P : (Rv P).R →+* _) (ρv P) g) = _
      rw [e1, show ∀ γ s, Matrix.GeneralLinearGroup.map (f : (psC R₀ h₀).R →+* B.R) (cj γ s g) =
        push (f : (psC R₀ h₀).R →+* B.R) (cj γ s) g from fun _ _ => rfl, push_conjRep, hβ3 P, one_mul]
      refine (conjRep_congr _ (hβ2 g hg.2)).trans ?_
      rw [conjRep_conjRep₃, inv_mul_cancel, conjRep_one₃]
    · have hker : ∀ b, Ψ₀ k b = 0 → χ b = 0 := fun b hb => by
        obtain ⟨r, hr⟩ := hπ (constPowerSeriesAlgHom R₀ h₀ b)
        have S := C.supp l E R (q + h₀) d φ' (ψ' k) fd ⟨hd, hsc k⟩
        have h1 : (RingHom.ker ρS).map φ' ≤ RingHom.ker y := Ideal.map_le_iff_le_comap.2 fun s hs => by
          change yB (f (π' (φ' s))) = 0
          rw [hπφ, RingHom.mem_ker.1 hs, map_zero, map_zero, map_zero]
        have h4 : (ψ' k r).map (Ideal.Quotient.mk (RingHom.ker ρS)) = 0 := by
          obtain ⟨u, hu⟩ := hcomp k
          have := hu r
          rw [hr, quotientMatrixRingHom_C, hb, Matrix.map_zero _ (map_zero _), mul_zero] at this
          simpa using congrArg (fun m => m * (u⁻¹).val) this
        have h5 := S.2.2.1 (RingHom.ker ρS) (RingHom.ker y) (RingHom.ker_isPrime _) hy h1 r fun i j =>
          Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h4 i) j)
        change yB (f (constPowerSeriesAlgHom R₀ h₀ b)) = 0
        rw [← hr]; exact h5
      obtain ⟨z, hz⟩ := (h3 k).chr χ hker
      obtain ⟨βz, hβz⟩ := (h3 k).pt z
      rw [← hz] at hβz
      refine ⟨z, (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) βz)⁻¹ *
        Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (Matrix.GeneralLinearGroup.map (toO yB) β),
        fun g hg => ?_⟩
      have e := (hχ g hg).symm.trans (hβz g hg)
      rw [gen_conjRep₂, gen_conjRep₂] at e
      set Y2 := Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) βz
      have e2 : gen ((M₀ k).r z) g = Y2⁻¹ * (Y2 * gen ((M₀ k).r z) g * Y2⁻¹) * Y2 := by group
      rw [e2, ← e]
      group
    · have hz : χ = y₀ k z := dn0.pt_ext (by
        rintro _ ⟨g, hg, rfl⟩
        obtain ⟨βz, hβz⟩ := (h3 k).pt z
        refine (tr_pt hχ hg).trans (Eq.trans ?_ (tr_pt hβz hg).symm)
        rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul])
      intro r hr
      have c0 := coeff_eq_zero_of_quotientMatrixRingHom_eq_zero _ hρι (hu0 k r hr)
      change yB (f (π' r)) = 0
      suffices f (π' r) = 0 by rw [this, map_zero]
      refine ps_kill f _ fun n => y_injective ?_
      rw [map_zero]
      exact (congrArg (fun χ : Pt R₀ => χ _) hz).trans (((h3 k).ker _).1 (c0 n) z)
  · obtain ⟨g₀, ⟨β, hβ1, hβ2⟩, -⟩ := h0.2 A r hr
    obtain ⟨z₀, hz1, hz2⟩ := ((cop_ps R₀ h₀).up A (fun _ => g₀) 0 fun _ => zero_mem _).exists
    have hz1' : ∀ b, z₀ (constPowerSeriesAlgHom R₀ h₀ b) = g₀ b := fun b => AlgHom.congr_fun (hz1 ()) b
    refine ⟨z₀.comp π', fun P => Matrix.GeneralLinearGroup.map (z₀ : (psC R₀ h₀).R →+* A.R) (γ₀ P) * β,
      fun P => CongruentToOne.mul (CongruentToOne.map (h2'.2.1 P) z₀) hβ1, fun P g hg => ?_, fun i => ?_, fun g hg i => ?_⟩
    · have e : (z₀.comp π').comp (fR P) = z₀.comp (f₀ P) := by rw [AlgHom.comp_assoc, hloc]
      beta_reduce
      rw [e]
      change Matrix.GeneralLinearGroup.map (z₀ : (psC R₀ h₀).R →+* A.R) (push (f₀ P : (Rv P).R →+* _) (ρv P) g) = _
      rw [h2 P g hg, show ∀ γ s, Matrix.GeneralLinearGroup.map (z₀ : (psC R₀ h₀).R →+* A.R) (cj γ s g) =
        push (z₀ : (psC R₀ h₀).R →+* A.R) (cj γ s) g from fun _ _ => rfl, push_conjRep, ← conjRep_conjRep₃]
      refine conjRep_congr _ ((congrArg (fun u => Units.map _ u) rfl).trans ?_)
      have := hβ2 g hg.2
      refine Eq.trans ?_ this
      ext i j
      exact hz1' _
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [AlgHom.comp_apply, hπφ, hρ, map_zero, map_zero]
      · rw [AlgHom.comp_apply, hπφ, hρ', hθ, hz2]; rfl
    · have e1 : r g = β⁻¹ * push (g₀ : R₀.R →+* A.R) r₀ g * β⁻¹⁻¹ := by rw [hβ2 g hg, cj]; group
      have e : (r g).val.charpoly = (r₀ g).val.charpoly.map (g₀ : R₀.R →+* A.R) := by
        rw [e1, charpoly_conj_generalLinear₂]; exact Matrix.charpoly_map _ _
      rw [e, Polynomial.coeff_map]
      obtain ⟨c, hc⟩ := hπ (constPowerSeriesAlgHom R₀ h₀ ((r₀ g).val.charpoly.coeff i))
      exact ⟨c, (congrArg z₀ hc).trans (hz1' _)⟩

end PolarisedDeformation.th1
end
