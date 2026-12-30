import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open Polynomial Matrix Equiv
noncomputable section
namespace ArtinSatoTate.Pd
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S]

def pm (ρ : Perm S) : Matrix S S ℂ := Matrix.of fun i j => if ρ i = j then 1 else 0

theorem permMatrix_apply (ρ : Perm S) (i j : S) : pm ρ i j = if ρ i = j then 1 else 0 := rfl

theorem pm_one : pm (1 : Perm S) = 1 := by
  ext i j; by_cases h : i = j <;> simp [permMatrix_apply, Matrix.one_apply, h]

theorem permMatrix_mul₃ (a b : Perm S) : pm a * pm b = pm (b * a) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (a i)]
  · by_cases h : b (a i) = j <;> simp [permMatrix_apply, h]
  · intro b _ hb; simp [permMatrix_apply, Ne.symm hb]
  · simp

theorem permMatrix_pow₂ (ρ : Perm S) (k : ℕ) : pm ρ ^ k = pm (ρ ^ k) := by
  induction k with
  | zero => simp [pm_one]
  | succ k ih => rw [pow_succ, ih, permMatrix_mul₃, pow_succ']

theorem aeval_zero_of_cyc (ρ : Perm S) (s : S) (n : ℕ) (hinj : ∀ i < n, ∀ j < n, (ρ ^ i) s = (ρ ^ j) s → i = j)
    (r : ℂ[X]) (hr : r.degree < n) (h0 : aeval (pm ρ) r = 0) : r = 0 := by
  by_contra hne
  have hd : r.natDegree < n := (natDegree_lt_iff_degree_lt hne).2 hr
  apply hne
  ext k
  by_cases hk : k < n
  · have := congrFun (congrFun h0 s) ((ρ ^ k) s)
    rw [aeval_eq_sum_range' hd, Matrix.sum_apply] at this
    simp only [permMatrix_pow₂, Matrix.smul_apply, permMatrix_apply, smul_eq_mul, Matrix.zero_apply, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_eq_single k] at this
    · simpa using this
    · intro b hb hbk
      rw [if_neg fun e => hbk (hinj b (Finset.mem_range.1 hb) k hk e)]
    · intro h; exact absurd (Finset.mem_range.2 hk) h
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd (not_lt.1 hk))]

theorem eval_rev (M : Matrix S S ℂ) (z : ℂ) : M.charpolyRev.eval z = (1 - z • M).det := by
  have := (evalRingHom z).map_det (1 - (X : ℂ[X]) • M.map C)
  rw [charpolyRev, ← coe_evalRingHom, this]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]
  exact mul_comm _ _

theorem rev_cyc (n : ℕ) : ((X : ℂ[X]) ^ n - 1).reverse = 1 - X ^ n := by
  have hd : ((X : ℂ[X]) ^ n - 1).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (R := ℂ) (n := n) (r := 1)
  rw [reverse, hd, reflect_sub, ← C_1, reflect_C, ← one_mul ((X : ℂ[X]) ^ n), ← C_1, reflect_C_mul_X_pow, revAt_le le_rfl]
  simp

theorem det_cyc (ρ : Perm S) (s : S) (n : ℕ) (h1 : ∀ y, ∃ m : ℕ, y = (ρ ^ m) s)
    (h2 : ∀ m : ℕ, (ρ ^ m) s = s ↔ n ∣ m) (z : ℂ) : (1 - z • pm ρ).det = 1 - z ^ n := by
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have := (h2 (orderOf ρ)).1 (by simp [pow_orderOf_eq_one])
    subst h
    exact (orderOf_pos ρ).ne' (by simpa using this)
  have hs : (ρ ^ n) s = s := (h2 n).2 dvd_rfl
  have hinj : ∀ i < n, ∀ j < n, (ρ ^ i) s = (ρ ^ j) s → i = j := by
    have key : ∀ i j, i ≤ j → j < n → (ρ ^ i) s = (ρ ^ j) s → i = j := by
      intro i j hij hj e
      have : (ρ ^ (j - i)) s = s := by
        apply (ρ ^ i).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij, e]
      by_contra hne
      have hlt : 0 < j - i := by omega
      have := Nat.le_of_dvd hlt ((h2 _).1 ‹_›)
      omega
    intro i hi j hj e
    rcases le_total i j with h | h
    · exact key i j h hj e
    · exact (key j i h hi e.symm).symm
  have hone : ρ ^ n = 1 := by
    ext y
    obtain ⟨m, rfl⟩ := h1 y
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hs, Perm.one_apply]
  have hcard : Fintype.card S = n := by
    have hb : Function.Bijective (fun k : Fin n => (ρ ^ (k : ℕ)) s) := by
      refine ⟨fun a b e => Fin.ext (hinj _ a.2 _ b.2 e), fun y => ?_⟩
      obtain ⟨m, rfl⟩ := h1 y
      refine ⟨⟨m % n, Nat.mod_lt _ hn⟩, ?_⟩
      conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hone, one_pow, mul_one]
    simpa using (Fintype.card_of_bijective hb).symm
  have hp : ((X : ℂ[X]) ^ n - 1).Monic := by
    simpa using monic_X_pow_sub_C (R := ℂ) (1 : ℂ) hn.ne'
  have hq := (pm ρ).charpoly_monic
  have hdeg : (pm ρ).charpoly.degree = ((X : ℂ[X]) ^ n - 1).degree := by
    rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hp.ne_zero, charpoly_natDegree_eq_dim, hcard]
    simpa using congrArg (fun k : ℕ => (k : WithBot ℕ)) (natDegree_X_pow_sub_C (R := ℂ) (n := n) (r := 1)).symm
  have hlt : ((pm ρ).charpoly - ((X : ℂ[X]) ^ n - 1)).degree < n := by
    have := degree_sub_lt_left hdeg hq.ne_zero (by rw [hq.leadingCoeff, hp.leadingCoeff])
    rw [hdeg] at this
    refine this.trans_le ?_
    rw [degree_eq_natDegree hp.ne_zero]
    simp [natDegree_X_pow_sub_C (R := ℂ) (n := n) (r := 1) |> fun h => by simpa using h]
  have hz := aeval_zero_of_cyc ρ s n hinj _ hlt (by
    rw [map_sub, aeval_self_charpoly]
    simp [permMatrix_pow₂, hone, pm_one])
  have hc : (pm ρ).charpoly = (X : ℂ[X]) ^ n - 1 := sub_eq_zero.1 hz
  rw [← eval_rev, ← reverse_charpoly, hc, rev_cyc n]
  simp
end ArtinSatoTate.Pd
end
end
section
open Matrix Equiv
noncomputable section
namespace ArtinSatoTate.Pd

theorem permMatrix_inv {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : Perm Y) : pm ρ⁻¹ = (pm ρ)ᵀ := by
  ext i j
  have h : ρ⁻¹ i = j ↔ ρ j = i := by rw [Perm.inv_eq_iff_eq, eq_comm]
  simp only [permMatrix_apply, Matrix.transpose_apply, h]

theorem det_one_sub_smul_permMatrix_inv {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : Perm Y) (z : ℂ) :
    (1 - z • pm ρ⁻¹).det = (1 - z • pm ρ).det := by
  rw [← Matrix.det_transpose, permMatrix_inv]
  simp

theorem det_perm {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] (ρ : Perm Y) (b : Y → W) (f : W → ℕ)
    (hs : Function.Surjective b) (h1 : ∀ x y, b x = b y ↔ ∃ m : ℕ, y = (ρ ^ m) x)
    (h2 : ∀ x (m : ℕ), (ρ ^ m) x = x ↔ f (b x) ∣ m) (z : ℂ) :
    (1 - z • pm ρ).det = ∏ w, (1 - z ^ f w) := by
  classical
  let _ : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have hb : ∀ y, b (ρ y) = b y := fun y => ((h1 y (ρ y)).2 ⟨1, by simp⟩).symm
  have ht : (1 - z • pm ρ).BlockTriangular b := by
    intro i j hij
    have h : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    have h' : ρ i ≠ j := by rintro rfl; rw [hb] at hij; exact lt_irrefl _ hij
    simp [permMatrix_apply, h', h]
  rw [ht.det, Finset.image_univ_of_surjective hs]
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨s, rfl⟩ := hs w
  let ρ' : Perm {y // b y = b s} := ρ.subtypePerm (fun x => by rw [hb])
  have hblk : (1 - z • pm ρ).toSquareBlock b (b s) = 1 - z • pm ρ' := by
    ext i j
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, permMatrix_apply, Matrix.one_apply,
      Subtype.ext_iff, ρ']
  rw [hblk]
  refine det_cyc ρ' ⟨s, rfl⟩ (f (b s)) ?_ ?_ z
  · rintro ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := (h1 s y).1 hy.symm
    exact ⟨m, Subtype.ext (by simp [ρ', Perm.subtypePerm_pow])⟩
  · intro m
    rw [← h2 s m, Subtype.ext_iff]
    simp [ρ', Perm.subtypePerm_pow]
end ArtinSatoTate.Pd
end
end
section
open Matrix Equiv MulAction
noncomputable section
namespace ArtinSatoTate.Pd
set_option linter.unusedSectionVars false
variable {D X : Type} [Group D] [MulAction D X] (I : Subgroup D)

def q (x : X) : orbitRel.Quotient I X := Quotient.mk _ x

theorem q_surj : Function.Surjective (q (X := X) I) := Quotient.mk_surjective

theorem q_eq {x y : X} : q I x = q I y ↔ ∃ i : I, (i : D) • y = x :=
  Quotient.eq.trans (orbitRel_apply.trans mem_orbit_iff)

theorem q_smul (i : I) (x : X) : q I ((i : D) • x) = q I x := (q_eq I).2 ⟨i, rfl⟩

variable [I.Normal]

theorem rel_smul (g : D) {a b : X} (h : orbitRel I X a b) : orbitRel I X (g • a) (g • b) := by
  rw [orbitRel_apply] at h ⊢
  obtain ⟨i, rfl⟩ := mem_orbit_iff.1 h
  refine mem_orbit_iff.2 ⟨⟨g * i * g⁻¹, ‹I.Normal›.conj_mem _ i.2 g⟩, ?_⟩
  change (g * i * g⁻¹) • g • b = g • (i : D) • b
  simp [mul_smul]

def sh (σ : D) : Perm (orbitRel.Quotient I X) :=
  Quotient.congr (toPerm σ) fun a b => ⟨rel_smul I σ, fun h => by
    simpa using rel_smul I σ⁻¹ h⟩

theorem sh_q (σ : D) (x : X) : sh I σ (q I x) = q I (σ • x) := rfl

theorem sh_pow (σ : D) (m : ℕ) (x : X) : (sh I σ ^ m) (q I x) = q I (σ ^ m • x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, ih, sh_q, pow_succ', mul_smul]

theorem sh_inv (σ : D) (x : X) : (sh I σ)⁻¹ (q I x) = q I (σ⁻¹ • x) := by
  rw [Perm.inv_eq_iff_eq, sh_q, smul_inv_smul]

theorem one_sub_smul_pm_mulVec_apply {Y : Type} [Fintype Y] [DecidableEq Y] (τ : Perm Y) (z : ℂ) (ψ : Y → ℂ) (y : Y) :
    ((1 - z • pm τ) *ᵥ ψ) y = ψ y - z * ψ (τ y) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [Matrix.mulVec, dotProduct, permMatrix_apply]

theorem mem_inv (ψ : orbitRel.Quotient I X → ℂ) :
    ψ ∘ q I ∈ Representation.invariants ((perm D X).comp I.subtype) := by
  intro i
  funext x
  exact congrArg ψ (q_smul I i⁻¹ x)

def toI : (orbitRel.Quotient I X → ℂ) →ₗ[ℂ] Representation.invariants ((perm D X).comp I.subtype) where
  toFun ψ := ⟨ψ ∘ q I, mem_inv I ψ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toI_bij : Function.Bijective (toI (X := X) I) := by
  constructor
  · intro a b h
    funext u
    obtain ⟨x, rfl⟩ := q_surj I u
    exact congrFun (congrArg Subtype.val h) x
  · intro v
    refine ⟨Quotient.lift v.1 fun a b h => ?_, Subtype.ext rfl⟩
    obtain ⟨i, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    have := congrFun (v.2 i⁻¹) b
    change v.1 (((i⁻¹ : I) : D)⁻¹ • b) = v.1 b at this
    have h2 : v.1 ((i : D) • b) = v.1 b := by simpa using this
    exact h2

theorem det_invariants [Fintype (orbitRel.Quotient I X)] [DecidableEq (orbitRel.Quotient I X)]
    (σ : D) (z : ℂ) :
    LinearMap.det (1 - z • Representation.toInvariants (perm D X) I σ) = (1 - z • pm (sh (X := X) I σ)).det := by
  rw [← det_one_sub_smul_permMatrix_inv, ← LinearMap.det_toLin']
  let E := LinearEquiv.ofBijective (toI (X := X) I) (toI_bij I)
  rw [← LinearMap.det_conj _ E]
  congr 1
  have hc : ∀ ψ, (1 - z • Representation.toInvariants (perm D X) I σ) (E ψ) =
      E (Matrix.toLin' (1 - z • pm (sh (X := X) I σ)⁻¹) ψ) := by
    intro ψ
    apply Subtype.ext
    funext x
    change ψ (q I x) - z * ψ (q I (σ⁻¹ • x)) = ((1 - z • pm (sh (X := X) I σ)⁻¹) *ᵥ ψ) (q I x)
    rw [one_sub_smul_pm_mulVec_apply, sh_inv]
  ext v : 1
  have := hc (E.symm v)
  simpa using this
end ArtinSatoTate.Pd
end
end
section
open Equiv MulAction
noncomputable section
namespace ArtinSatoTate

theorem permDet : PermDet := by
  intro D X W _ _ _ _ I _ σ π f hs h1 h2 z
  classical
  haveI : Finite (orbitRel.Quotient I X) := Quotient.finite _
  letI : Fintype (orbitRel.Quotient I X) := Fintype.ofFinite _
  have hsm : ∀ (x : X) (i : I), π ((i : D) • x) = π x := fun x i =>
    ((h1 x _).2 ⟨0, i, by simp⟩).symm
  let b : orbitRel.Quotient I X → W := Quotient.lift π fun a c h => by
    obtain ⟨i, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
    exact hsm c i
  have hb : ∀ x, b (Pd.q I x) = π x := fun _ => rfl
  rw [Pd.det_invariants]
  refine Pd.det_perm (Pd.sh I σ) b f ?_ ?_ ?_ z
  · intro w
    obtain ⟨x, rfl⟩ := hs w
    exact ⟨Pd.q I x, rfl⟩
  · intro u v
    obtain ⟨x, rfl⟩ := Pd.q_surj I u
    obtain ⟨y, rfl⟩ := Pd.q_surj I v
    rw [hb, hb]
    constructor
    · intro h
      obtain ⟨m, i, rfl⟩ := (h1 x y).1 h
      refine ⟨m, ?_⟩
      rw [mul_smul, ← Pd.sh_pow, Pd.q_smul]
    · rintro ⟨m, e⟩
      rw [Pd.sh_pow] at e
      obtain ⟨i, rfl⟩ := (Pd.q_eq I).1 e
      rw [hsm]
      exact (h1 x _).2 ⟨m, 1, by simp⟩
  · intro u m
    obtain ⟨x, rfl⟩ := Pd.q_surj I u
    rw [hb, ← h2 x m, Pd.sh_pow]
    constructor
    · intro e
      obtain ⟨i, hi⟩ := (Pd.q_eq I).1 e
      refine ⟨⟨(σ ^ m)⁻¹ * (i : D)⁻¹ * σ ^ m, ‹I.Normal›.conj_mem' _ (I.inv_mem i.2) _⟩, ?_⟩
      change (σ ^ m * ((σ ^ m)⁻¹ * (i : D)⁻¹ * σ ^ m)) • x = x
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul, ← hi, inv_smul_smul]
    · rintro ⟨i, e⟩
      have h3 : Pd.q I (σ ^ m • (i : D) • x) = Pd.q I x := by rw [← mul_smul, e]
      rwa [← Pd.sh_pow, Pd.q_smul, Pd.sh_pow] at h3
end ArtinSatoTate
end
end
