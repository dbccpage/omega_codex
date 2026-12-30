import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Statement
section
open scoped Classical
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CyclicCentraliserAlgebra
open SimpleTraceFormula.GeometricComparison SimpleTraceFormula.SupercuspidalOrbitalVanishing
section fld
variable {K : Type} [Field K] {n : ℕ}
theorem cen_poly (hn : 0 < n) {A x : Matrix (Fin n) (Fin n) K} (h : A.charpoly.Separable)
    (hx : x * A = A * x) : ∃ p : K[X], x = aeval A p := by
  obtain ⟨w, hw⟩ := ex_cyc hn h
  obtain ⟨p, hp⟩ := intertwiner_eq_aeval_mul_cyclicBasis hn hw hx w
  exact ⟨p, ((isUnit_iff_isUnit_det _).2 hw.isUnit).mul_right_cancel hp⟩
theorem cen_comm (hn : 0 < n) {A x y : Matrix (Fin n) (Fin n) K} (h : A.charpoly.Separable)
    (hx : x * A = A * x) (hy : y * A = A * y) : x * y = y * x := by
  obtain ⟨p, rfl⟩ := cen_poly hn h hx
  obtain ⟨q, rfl⟩ := cen_poly hn h hy
  rw [← map_mul, ← map_mul, mul_comm]
theorem nz_det (hn : 0 < n) {A t : Matrix (Fin n) (Fin n) K} (h : Irreducible A.charpoly)
    (ht : t * A = A * t) (t0 : t ≠ 0) : t.det ≠ 0 := by
  obtain ⟨u, hu⟩ : ∃ u, t *ᵥ u ≠ 0 := by
    by_contra! H
    exact t0 (Matrix.ext_of_mulVec_single fun i => by rw [H, Matrix.zero_mulVec])
  have c := (irr_iff hn).1 h _ hu
  rw [← mul_cm ht, det_mul] at c
  exact left_ne_zero_of_mul c
end fld
section abs
variable {G : Type} [Group G]
theorem nrm_mulZ (θ : G →* G) (Z : Subgroup G) (hc : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x) (hθ : ∀ x ∈ Z, θ x ∈ Z)
    (k : ℕ) {x y : G} (hx : x ∈ Z) (hy : y ∈ Z) :
    nrm θ k x ∈ Z ∧ nrm θ k y ∈ Z ∧ nrm θ k (x * y) = nrm θ k x * nrm θ k y := by
  induction k with
  | zero => simp [nrm_zero, Z.one_mem]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [nrm_succ']; exact Z.mul_mem (hθ _ h1) hx
    · rw [nrm_succ']; exact Z.mul_mem (hθ _ h2) hy
    · rw [nrm_succ', nrm_succ', nrm_succ', h3, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (θ (nrm θ k y)) x, hc _ (hθ _ h2) _ hx, mul_assoc]
end abs
section gal
variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ}
theorem exists_algebraMap_eq_of_generator_fixed (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {l : L} (h : σ l = l) : ∃ f : F, algebraMap F L f = l := by
  have hz : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[F] L) l :=
    (Subgroup.zpowers_le).2 h
  have : l ∈ (⊥ : IntermediateField F L) :=
    (IsGalois.mem_bot_iff_fixed l).2 fun τ => hz (hσ τ)
  exact IntermediateField.mem_bot.1 this
abbrev sm (σ : L ≃ₐ[F] L) (n : ℕ) : Matrix (Fin n) (Fin n) L →+* Matrix (Fin n) (Fin n) L := σ.toRingHom.mapMatrix
abbrev mF (F L : Type) [Field F] [Field L] [Algebra F L] (n : ℕ) : Matrix (Fin n) (Fin n) F →+* Matrix (Fin n) (Fin n) L :=
  (algebraMap F L).mapMatrix
theorem sm_mF_eq_mF (x : Matrix (Fin n) (Fin n) F) : sm σ n (mF F L n x) = mF F L n x := by
  ext i j; simp
theorem mF_injective : Function.Injective (mF F L n) := fun x y h => by
  ext i j; exact (algebraMap F L).injective (congrFun (congrFun h i) j)
theorem fix_desc (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {x : Matrix (Fin n) (Fin n) L} (h : sm σ n x = x) :
    ∃ b, mF F L n b = x := by
  have : ∀ i j, ∃ f : F, algebraMap F L f = x i j := fun i j =>
    exists_algebraMap_eq_of_generator_fixed hσ (congrFun (congrFun h i) j)
  choose b hb using this
  exact ⟨Matrix.of b, by ext i j; simp [hb]⟩
theorem galoisMapMatrix_smul (c : L) (z : Matrix (Fin n) (Fin n) L) : sm σ n (c • z) = σ c • sm σ n z := by
  ext i j; simp
theorem sm_iterate_smul (i : ℕ) (c : L) (z : Matrix (Fin n) (Fin n) L) :
    (sm σ n)^[i] (c • z) = σ^[i] c • (sm σ n)^[i] z := by
  induction i generalizing c z with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply, galoisMapMatrix_smul, ih]
theorem sm_iterate_orderOf_eq_self (ho : orderOf σ = m + 1) (z : Matrix (Fin n) (Fin n) L) : (sm σ n)^[m + 1] z = z := by
  have h : ∀ (k : ℕ) (y : Matrix (Fin n) (Fin n) L), (sm σ n)^[k] y = y.map (σ ^ k) := fun k => by
    induction k with
    | zero => intro y; ext i j; simp
    | succ k ih => intro y; rw [Function.iterate_succ_apply', ih]; ext i j; simp [pow_succ']
  rw [h, ← ho, pow_orderOf_eq_one]; ext i j; simp
theorem sum_id {M : Type} [AddCommGroup M] [Module L M] (c b : (L ≃ₐ[F] L) → L)
    (h : ∀ i : Fin (m + 1), ∑ j, c j * σ^[i] (b j) = if i = 0 then 1 else 0) (f : ℕ → M) :
    ∑ j, c j • ∑ i ∈ Finset.range (m + 1), σ^[i] (b j) • f i = f 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_range]
  simp [h]
theorem galoisMapMatrix_commute_of_fixed {A y : Matrix (Fin n) (Fin n) L} (hA : sm σ n A = A) (h : y * A = A * y) :
    sm σ n y * A = A * sm σ n y := by
  rw [← hA]; simp only [← map_mul, h]
theorem galoisMapMatrix_iterate_commute_of_fixed {A y : Matrix (Fin n) (Fin n) L} (hA : sm σ n A = A) (h : y * A = A * y) (i : ℕ) :
    (sm σ n)^[i] y * A = A * (sm σ n)^[i] y := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact galoisMapMatrix_commute_of_fixed hA ih
theorem comm_smul {A y : Matrix (Fin n) (Fin n) L} (c : L) (h : y * A = A * y) :
    (c • y) * A = A * (c • y) := by rw [smul_mul_assoc, mul_smul_comm, h]
theorem comm_sum {ι : Type} {A : Matrix (Fin n) (Fin n) L} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) L)
    (h : ∀ i ∈ s, f i * A = A * f i) : (∑ i ∈ s, f i) * A = A * ∑ i ∈ s, f i := by
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl h
theorem fixed_det (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (hn : 0 < n) {γ : Matrix (Fin n) (Fin n) F}
    (hirr : Irreducible γ.charpoly) {t : Matrix (Fin n) (Fin n) L} (hs : sm σ n t = t)
    (hc : t * mF F L n γ = mF F L n γ * t) (t0 : t ≠ 0) : t.det ≠ 0 := by
  obtain ⟨b, rfl⟩ := fix_desc hσ hs
  have h1 : b * γ = γ * b := mF_injective (L := L) (by simpa only [map_mul] using hc)
  have h2 := nz_det hn hirr h1 (fun e => t0 (by rw [e, map_zero]))
  rw [← RingHom.map_det] 
  exact (_root_.map_ne_zero _).2 h2
theorem hilbert90_centraliser_matrix (hd : Module.finrank F L = m + 1) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ho : orderOf σ = m + 1)
    (hn : 0 < n) {γ : Matrix (Fin n) (Fin n) F} (hirr : Irreducible γ.charpoly)
    (hsep : (mF F L n γ).charpoly.Separable) {a : Matrix (Fin n) (Fin n) L} (e : ℕ → Matrix (Fin n) (Fin n) L)
    (ha : a * mF F L n γ = mF F L n γ * a) (e0 : e 0 = 1) (es : ∀ i, e (i + 1) = a * sm σ n (e i))
    (ed : e (m + 1) = 1) : ∃ w, w * mF F L n γ = mF F L n γ * w ∧ w.det ≠ 0 ∧ a * sm σ n w = w := by
  set A := mF F L n γ with hAdef
  have hA : sm σ n A = A := sm_mF_eq_mF γ
  have cc : ∀ {x y}, x * A = A * x → y * A = A * y → x * y = y * x := fun hx hy => cen_comm hn hsep hx hy
  have he : ∀ i, e i * A = A * e i := fun i => by
    induction i with
    | zero => rw [e0, one_mul, mul_one]
    | succ i ih => rw [es, mul_assoc, galoisMapMatrix_commute_of_fixed hA ih, ← mul_assoc, ha, mul_assoc]
  let W : L → Matrix (Fin n) (Fin n) L := fun x => ∑ i ∈ Finset.range (m + 1), σ^[i] x • e i
  have hW : ∀ x, W x * A = A * W x := fun x => comm_sum _ _ fun i _ => comm_smul _ (he i)
  have hw : ∀ x, a * sm σ n (W x) = W x := fun x => by
    simp only [W, map_sum, galoisMapMatrix_smul, Finset.mul_sum, mul_smul_comm, ← es, ← Function.iterate_succ_apply']
    have hx : σ^[m + 1] x = x := by
      rw [← AlgEquiv.coe_pow, ← ho, pow_orderOf_eq_one]; rfl
    rw [Finset.sum_range_succ' (fun i => σ^[i] x • e i), Finset.sum_range_succ (fun i => σ^[i + 1] x • e (i + 1)),
      hx, ed, e0]
    rfl
  obtain ⟨c, b, h⟩ := DefiniteUnitaryGroup.CyclicAlgebraConstruction.sep' hd hσ (0 : Fin (m + 1))
  have s1 : ∑ j, c j • W (b j) = 1 := (sum_id c b h e).trans e0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j0, hj0⟩ : ∃ j, W (b j) ≠ 0 := by
    by_contra! H
    simp only [H, smul_zero, Finset.sum_const_zero] at s1
    exact zero_ne_one s1
  set w := W (b j0) with hwdef
  have step : ∀ y, y * A = A * y → y * w = 0 → sm σ n y * w = 0 := fun y hy h0 => by
    have e1 : sm σ n y * w = sm σ n y * (a * sm σ n w) := by rw [hw]
    rw [e1, ← mul_assoc, cc (galoisMapMatrix_commute_of_fixed hA hy) ha, mul_assoc, ← map_mul, h0, map_zero, mul_zero]
  have iter : ∀ (i : ℕ) y, y * A = A * y → y * w = 0 → (sm σ n)^[i] y * w = 0 := fun i y hy h0 => by
    induction i with
    | zero => exact h0
    | succ i ih => rw [Function.iterate_succ_apply']; exact step _ (galoisMapMatrix_iterate_commute_of_fixed hA hy i) ih
  have inj : ∀ z, z * A = A * z → z * w = 0 → z = 0 := fun z hz h0 => by
    let Tr : (L ≃ₐ[F] L) → Matrix (Fin n) (Fin n) L := fun j =>
      ∑ i ∈ Finset.range (m + 1), (sm σ n)^[i] (b j • z)
    have hT0 : ∀ j, Tr j = 0 := fun j => by
      by_contra hne
      have fix : sm σ n (Tr j) = Tr j := by
        simp only [Tr, map_sum, ← Function.iterate_succ_apply' (sm σ n)]
        rw [Finset.sum_range_succ' (fun i => (sm σ n)^[i] (b j • z)),
          Finset.sum_range_succ (fun i => (sm σ n)^[i + 1] (b j • z)), sm_iterate_orderOf_eq_self ho]
        rfl
      have comm : Tr j * A = A * Tr j := comm_sum _ _ fun i _ => galoisMapMatrix_iterate_commute_of_fixed hA (comm_smul _ hz) i
      have det := fixed_det hσ hn hirr fix comm hne
      have tw : Tr j * w = 0 := by
        simp only [Tr, Finset.sum_mul]
        exact Finset.sum_eq_zero fun i _ => iter i _ (comm_smul _ hz) (by rw [smul_mul_assoc, h0, smul_zero])
      exact hj0 (((isUnit_iff_isUnit_det _).2 det.isUnit).mul_right_eq_zero.1 tw)
    have e2 := sum_id c b h fun i => (sm σ n)^[i] z
    have e3 : ∀ j, ∑ i ∈ Finset.range (m + 1), σ^[i] (b j) • (sm σ n)^[i] z = Tr j := fun j =>
      Finset.sum_congr rfl fun i _ => (sm_iterate_smul i _ _).symm
    simp only [e3, hT0, smul_zero, Finset.sum_const_zero] at e2
    exact e2.symm
  let S := Subalgebra.centralizer L ({A} : Set (Matrix (Fin n) (Fin n) L))
  have memS : ∀ x, x * A = A * x → x ∈ S := fun x hx => (Subalgebra.mem_centralizer_iff L).2 (by simpa using hx.symm)
  let f : S →ₗ[L] S := LinearMap.mulLeft L ⟨w, memS w (hW _)⟩
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz => by
    have zc : z.1 * A = A * z.1 := ((Subalgebra.mem_centralizer_iff L).1 z.2 A rfl).symm
    have e4 : w * z.1 = 0 := congrArg Subtype.val hz
    exact Subtype.ext (inj z.1 zc (by rw [cc zc (hW _), e4]))
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hi) 1
  have e5 : w * z.1 = 1 := congrArg Subtype.val hz
  exact ⟨w, hW _, (isUnit_det_of_right_inverse e5).ne_zero, hw _⟩
end gal
end SimpleTraceFormula.CyclicCentraliserAlgebra
end
end
section
open scoped Classical
open Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CyclicCentraliserAlgebra
open SimpleTraceFormula.GeometricComparison SimpleTraceFormula.SupercuspidalOrbitalVanishing
theorem nrm_succ'' {G : Type} [Group G] (θ : G → G) (d : ℕ) (δ : G) : nrm θ (d + 1) δ = θ^[d] δ * nrm θ d δ := by
  induction d generalizing δ with
  | zero => simp [nrm_zero, nrm_succ]
  | succ d ih => rw [nrm_succ, ih, Function.iterate_succ_apply, nrm_succ θ d δ, mul_assoc]
section gal
variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ}
theorem gen (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (τ : L ≃ₐ[F] L) : τ ∈ Subgroup.zpowers σ := by
  rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers σ)
    (by rw [Nat.card_zpowers, ho, IsGalois.card_aut_eq_finrank, hd])]
  trivial
abbrev th (σ : L ≃ₐ[F] L) (n : ℕ) : GL (Fin n) L →* GL (Fin n) L := GeneralLinearGroup.map σ.toRingHom
theorem th_val (x : GL (Fin n) L) : (th σ n x).val = sm σ n x.val := rfl
theorem th_iter_val (k : ℕ) (x : GL (Fin n) L) : ((th σ n)^[k] x).val = (sm σ n)^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', th_val, ih]
theorem th_order (ho : orderOf σ = m + 1) (x : GL (Fin n) L) : (th σ n)^[m + 1] x = x :=
  Units.ext ((th_iter_val _ _).trans (sm_iterate_orderOf_eq_self ho _))
theorem charpoly_galoisMapMatrix (x : Matrix (Fin n) (Fin n) L) : (sm σ n x).charpoly = x.charpoly.map σ.toRingHom :=
  Matrix.charpoly_map _ _
theorem part1 (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (β : GL (Fin n) L) :
    ∃ P : F[X], (nrm (th σ n) (m + 1) β).val.charpoly = P.map (algebraMap F L) := by
  set N := nrm (th σ n) (m + 1) β with hN
  have e : th σ n N * β = β * N := by
    have h1 := nrm_succ' (th σ n) (m + 1) β
    rw [nrm_succ'', th_order ho] at h1
    exact h1.symm
  have e' : th σ n N = β * N * β⁻¹ := by rw [← e, mul_inv_cancel_right]
  have e2 : N.val.charpoly.map σ.toRingHom = N.val.charpoly := by
    rw [← charpoly_galoisMapMatrix, ← th_val, e', Units.val_mul, Units.val_mul]
    rw [Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj β N.val
  have : N.val.charpoly ∈ Polynomial.lifts (algebraMap F L) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun k => ?_
    exact exists_algebraMap_eq_of_generator_fixed (gen hd ho) (by simpa using congrArg (fun p => p.coeff k) e2)
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 this
  exact ⟨P, hP.symm⟩
end gal
end SimpleTraceFormula.CyclicCentraliserAlgebra
namespace SimpleTraceFormula
open CyclicCentraliserAlgebra GeometricComparison
theorem cyclicGlobalAlgebra_holds : CyclicGlobalAlgebra := by
  intro F L _ _ _ _ _ _ σ m n hp hd ho hn
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hσ := gen hd ho
  refine ⟨fun β => part1 hd ho β, fun γ hirr => ?_⟩
  set g := GeneralLinearGroup.map (algebraMap F L) γ with hg
  have hgv : g.val = mF F L n γ.val := rfl
  have hsep : (mF F L n γ.val).charpoly.Separable := by
    have := (hirr.separable).map (f := algebraMap F L)
    rwa [← Matrix.charpoly_map] at this
  have hthg : th σ n g = g := Units.ext (sm_mF_eq_mF _)
  let Z := Subgroup.centralizer ({g} : Set (GL (Fin n) L))
  have memZ : ∀ {x}, x ∈ Z ↔ x * g = g * x := by
    intro x; simp [Z, Subgroup.mem_centralizer_iff, eq_comm]
  have hc : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := fun x hx y hy =>
    Units.ext (cen_comm hn hsep (congrArg Units.val (memZ.1 hx)) (congrArg Units.val (memZ.1 hy)))
  have hθ : ∀ x ∈ Z, th σ n x ∈ Z := fun x hx => memZ.2 (by
    rw [← hthg, ← map_mul, memZ.1 hx, map_mul])
  refine ⟨fun δ β hδ hN hβ => ?_, fun δ δ' hδ hδ' hN hN' => ?_, fun g' hg' => ?_⟩
  · have h1 := nrm_conj (th σ n) (m + 1) δ β
    rw [hβ, th_order ho, hN] at h1
    have hb : β ∈ Z := memZ.2 (calc β * g = β * (β⁻¹ * g * β) := by rw [← h1]
      _ = g * β := by group)
    have hcomm := hc δ (memZ.2 hδ) β hb
    have h2 : (th σ n β)⁻¹ * β = 1 := by
      have h := hβ
      rw [mul_assoc, hcomm, ← mul_assoc] at h
      exact mul_eq_right.1 h
    have h3 : th σ n β = β := inv_mul_eq_one.1 h2
    obtain ⟨b, hb'⟩ := fix_desc hσ (congrArg Units.val h3 : sm σ n β.val = β.val)
    have hdet : b.det ≠ 0 := fun e => (Matrix.isUnits_det_units β).ne_zero (by
      rw [← hb', ← RingHom.map_det, e, map_zero])
    have h4 : b * γ.val = γ.val * b := mF_injective (L := L) (by
      rw [map_mul, map_mul, hb']; exact congrArg Units.val (memZ.1 hb))
    refine ⟨SimpleTraceFormula.EllipticCentraliserCocompact.un b hdet, Units.ext ?_, Units.ext ?_⟩
    · rw [Units.val_mul, Units.val_mul, SimpleTraceFormula.EllipticCentraliserCocompact.unitOfDetNeZero_val]; exact h4
    · change β.val = mF F L n (SimpleTraceFormula.EllipticCentraliserCocompact.un b hdet).val
      rw [SimpleTraceFormula.EllipticCentraliserCocompact.unitOfDetNeZero_val, hb']
  · have hz : δ ∈ Z := memZ.2 hδ
    have hz' : δ' ∈ Z := memZ.2 hδ'
    have hnm := nrm_mulZ (th σ n) Z hc hθ
    have e1 : nrm (th σ n) (m + 1) δ⁻¹ * g = 1 := by
      have h := (hnm (m + 1) (Z.inv_mem hz) hz).2.2
      rw [inv_mul_cancel, nrm_fix _ _ _ (map_one _), one_pow, hN] at h
      exact h.symm
    set a := δ⁻¹ * δ' with ha
    have haZ : a ∈ Z := Z.mul_mem (Z.inv_mem hz) hz'
    have e2 : nrm (th σ n) (m + 1) a = 1 := by
      rw [ha, (hnm (m + 1) (Z.inv_mem hz) hz').2.2, hN', e1]
    obtain ⟨w, hw1, hw2, hw3⟩ := hilbert90_centraliser_matrix hd hσ ho hn hirr hsep (fun i => (nrm (th σ n) i a).val)
      (congrArg Units.val (memZ.1 haZ)) rfl (fun i => by
        have h := hc _ (hθ _ (hnm i haZ haZ).1) a haZ
        rw [nrm_succ', h]; rfl) (by simp only [e2, Units.val_one])
    set k := SimpleTraceFormula.EllipticCentraliserCocompact.un w hw2 with hk
    have hkZ : k ∈ Z := memZ.2 (Units.ext (by
      rw [Units.val_mul, Units.val_mul, hk, SimpleTraceFormula.EllipticCentraliserCocompact.unitOfDetNeZero_val]; exact hw1))
    have hak : a * th σ n k = k := Units.ext (by
      rw [Units.val_mul, th_val, hk, SimpleTraceFormula.EllipticCentraliserCocompact.unitOfDetNeZero_val]; exact hw3)
    have hi := Z.inv_mem (hθ k hkZ)
    have h5 : a = (th σ n k)⁻¹ * k := by
      have h : (th σ n k)⁻¹ * k = (th σ n k)⁻¹ * (a * th σ n k) := by rw [hak]
      rw [h, ← mul_assoc, hc _ hi a haZ, mul_assoc, inv_mul_cancel, mul_one]
    refine ⟨k, ?_⟩
    calc δ' = δ * a := by rw [ha, mul_inv_cancel_left]
      _ = δ * ((th σ n k)⁻¹ * k) := by rw [← h5]
      _ = _ := by rw [← mul_assoc, hc δ hz _ hi]
  · exact (SimpleTraceFormula.EllipticCentraliserCocompact.isConj' (g := g) (g' := g') hn hsep hg').symm
end SimpleTraceFormula
end
end
