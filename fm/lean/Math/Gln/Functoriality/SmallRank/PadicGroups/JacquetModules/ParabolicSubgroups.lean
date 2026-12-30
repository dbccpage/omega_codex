import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.MatrixForm
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (v) in
def weightParabolicGL (μ : ι → ℤ) : Subgroup (GL ι (Fv F v)) where
  carrier := {g | ∀ a b, μ a < μ b → g.val a b = 0}
  one_mem' := fun a b h => one_apply_ne (fun e => by simp [e] at h)
  mul_mem' := fun {g h} hg hh a b e => by
    rw [Units.val_mul, mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : μ a < μ c
    · rw [hg a c h1, zero_mul]
    · rw [hh c b (by omega), mul_zero]
  inv_mem' := fun {g} hg a b e => by
    have hb : BlockTriangular g.val (fun a => -μ a) := fun i j h => hg i j (by simpa using h)
    let _ := g.invertible
    have := blockTriangular_inv_of_blockTriangular hb (i := a) (j := b) (by simpa using e)
    rwa [coe_units_inv]
variable (v) in
def weightLeviGL (μ : ι → ℤ) : Subgroup (GL ι (Fv F v)) := weightParabolicGL v μ ⊓ weightParabolicGL v (-μ)
variable (v) in
def tG (μ : ι → ℤ) : GL ι (Fv F v) :=
  ⟨diagonal fun a => (unif v ^ μ a).val, diagonal fun a => (unif v ^ (-μ a)).val,
    by simp [mul_inv_cancel₀ (zpow_ne_zero _ (unif v).ne_zero)],
    by simp [inv_mul_cancel₀ (zpow_ne_zero _ (unif v).ne_zero)]⟩
variable {μ ν : ι → ℤ} {g p : GL ι (Fv F v)}
theorem mem_weightParabolicGL : g ∈ weightParabolicGL v μ ↔ ∀ a b, μ a < μ b → g.val a b = 0 := Iff.rfl
theorem mem_weightLeviGL : g ∈ weightLeviGL v μ ↔ ∀ a b, μ a ≠ μ b → g.val a b = 0 :=
  ⟨fun h a b e => (lt_or_gt_of_ne e).elim (h.1 a b) fun e' => h.2 a b (by simpa using e'),
   fun h => ⟨fun a b e => h a b e.ne, fun a b e => h a b fun e' => by simp [e'] at e⟩⟩
theorem weightLeviGL_neg : weightLeviGL v (-μ) = weightLeviGL v μ := by rw [weightLeviGL, neg_neg, inf_comm, weightLeviGL]
theorem rad_le_par : unipotentRadicalGL μ (Fv F v) ≤ weightParabolicGL v μ := fun g h a b e => by
  rw [mem_unipotentRadicalGL.1 h a b e.le]; exact one_apply_ne (fun e' => by simp [e'] at e)
theorem isClosed_weightParabolicGL : IsClosed (weightParabolicGL v μ : Set (GL ι (Fv F v))) := by
  have : (weightParabolicGL v μ : Set (GL ι (Fv F v))) = ⋂ a, ⋂ b, ⋂ _ : μ a < μ b, {g | g.val a b = 0} := by
    ext g; simp [mem_weightParabolicGL]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (gl_entry_cont a b) continuous_const
theorem isClosed_weightLeviGL : IsClosed (weightLeviGL v μ : Set (GL ι (Fv F v))) := isClosed_weightParabolicGL.inter isClosed_weightParabolicGL
theorem uniformizerTorus_val : (tG v μ).val = diagonal fun a => (unif v ^ μ a).val := rfl
theorem tG_map_add : tG v (μ + ν) = tG v μ * tG v ν := Units.ext (by simp [uniformizerTorus_val, zpow_add₀])
theorem tG_map_zero : tG v (0 : ι → ℤ) = 1 := Units.ext (by simp [uniformizerTorus_val])
theorem tG_map_neg : tG v (-μ) = (tG v μ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← tG_map_add]; simp [tG_map_zero])
theorem tG_mem_levGL : tG v μ ∈ weightLeviGL v ν := mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ (fun e' => e (by rw [e']))
theorem uniformizerTorus_conj_val : (tG v μ * g * (tG v μ)⁻¹).val = Cj μ g.val := by
  refine Matrix.ext fun a b => ?_
  rw [← tG_map_neg]
  simp [Cj, uniformizerTorus_val, zpow_sub₀, mul_comm, mul_left_comm, div_eq_mul_inv, mul_assoc]
theorem tG_commute_of_mem_levGL (h : g ∈ weightLeviGL v μ) : tG v μ * g = g * tG v μ := Units.ext (by
  refine Matrix.ext fun a b => ?_
  simp only [Units.val_mul, uniformizerTorus_val, diagonal_mul, mul_diagonal]
  by_cases e : μ a = μ b
  · rw [e, mul_comm]
  · simp [mem_weightLeviGL.1 h a b e])
def leviPartMatrix (μ : ι → ℤ) (g : Matrix ι ι (Fv F v)) : Matrix ι ι (Fv F v) :=
  of fun a b => if μ a = μ b then g a b else 0
theorem leviPartMatrix_mul (hg : g ∈ weightParabolicGL v μ) (hp : p ∈ weightParabolicGL v μ) :
    leviPartMatrix μ (g * p).val = leviPartMatrix μ g.val * leviPartMatrix μ p.val := by
  refine Matrix.ext fun a b => ?_
  simp only [leviPartMatrix, of_apply, Units.val_mul, mul_apply]
  split_ifs with e
  · refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (μ a) (μ c) with h | h | h
    · simp [hg a c h]
    · simp [h, ← e]
    · simp [hp c b (by omega)]
  · refine (Finset.sum_eq_zero fun c _ => ?_).symm
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) e
    all_goals simp
theorem leviPartMatrix_one : leviPartMatrix μ (1 : Matrix ι ι (Fv F v)) = 1 := by
  refine Matrix.ext fun a b => ?_; simp only [leviPartMatrix, of_apply, one_apply]; split_ifs with h1 h2 h2 <;> simp_all
theorem leviPartMatrix_of_mem_levi (h : g ∈ weightLeviGL v μ) : leviPartMatrix μ g.val = g.val := by
  refine Matrix.ext fun a b => ?_; simp only [leviPartMatrix, of_apply]; split_ifs with e; rfl; exact (mem_weightLeviGL.1 h a b e).symm
theorem rad_iff : g ∈ unipotentRadicalGL μ (Fv F v) ↔ g ∈ weightParabolicGL v μ ∧ leviPartMatrix μ g.val = 1 := by
  refine ⟨fun h => ⟨rad_le_par h, ?_⟩, fun h => mem_unipotentRadicalGL.2 fun a b e => ?_⟩
  · rw [← leviPartMatrix_one (μ := μ)]; refine Matrix.ext fun a b => ?_; simp only [leviPartMatrix, of_apply]; split_ifs with e
    exacts [mem_unipotentRadicalGL.1 h a b e.le, rfl]
  · rcases e.lt_or_eq with e | e
    · rw [h.1 a b e, one_apply_ne (fun e' => by simp [e'] at e)]
    · rw [← h.2]; simp [leviPartMatrix, e]
theorem exists_lev (hp : p ∈ weightParabolicGL v μ) : ∃ l ∈ weightLeviGL v μ, l.val = leviPartMatrix μ p.val ∧
    (l⁻¹).val = leviPartMatrix μ (p⁻¹).val ∧ p * l⁻¹ ∈ unipotentRadicalGL μ (Fv F v) := by
  let l : GL ι (Fv F v) := ⟨leviPartMatrix μ p.val, leviPartMatrix μ (p⁻¹).val,
    by rw [← leviPartMatrix_mul hp (inv_mem hp)]; simp [leviPartMatrix_one], by rw [← leviPartMatrix_mul (inv_mem hp) hp]; simp [leviPartMatrix_one]⟩
  have hl : l ∈ weightLeviGL v μ := mem_weightLeviGL.2 fun a b e => by simp [l, leviPartMatrix, e]
  refine ⟨l, hl, rfl, rfl, rad_iff.2 ⟨mul_mem hp (inv_mem hl.1), ?_⟩⟩
  rw [leviPartMatrix_mul hp (inv_mem hl.1), leviPartMatrix_of_mem_levi (inv_mem hl)]
  exact l.val_inv
theorem par_norm (hp : p ∈ weightParabolicGL v μ) (hg : g ∈ unipotentRadicalGL μ (Fv F v)) : p * g * p⁻¹ ∈ unipotentRadicalGL μ (Fv F v) := by
  have h := rad_iff.1 hg
  refine rad_iff.2 ⟨mul_mem (mul_mem hp h.1) (inv_mem hp), ?_⟩
  rw [leviPartMatrix_mul (mul_mem hp h.1) (inv_mem hp), leviPartMatrix_mul hp h.1, h.2, mul_one, ← leviPartMatrix_mul hp (inv_mem hp)]
  simp [leviPartMatrix_one]
theorem rad_opp (h : g ∈ unipotentRadicalGL μ (Fv F v)) (h' : g ∈ weightParabolicGL v (-μ)) : g = 1 := Units.ext (by
  rw [← leviPartMatrix_of_mem_levi (⟨rad_le_par h, h'⟩ : g ∈ weightLeviGL v μ), (rad_iff.1 h).2]; rfl)
theorem leviPartMatrix_congruence {m : ℕ} {x : Matrix ι ι (Fv F v)} (h : Cong v m x) : Cong v m (leviPartMatrix μ x) := fun a b => by
  have := h a b
  rw [← leviPartMatrix_one (μ := μ)]
  simp only [leviPartMatrix, Matrix.sub_apply, of_apply] at this ⊢
  split_ifs
  · exact this
  · simp; exact pow_nonneg (residueCard_pos₃ v).le _
theorem iwahori {m : ℕ} (hm : 0 < m) (μ : ι → ℤ) {j : GL ι (Fv F v)} (hj : j ∈ PrincipalCongruenceSubgroupGL v ι m) :
    ∃ u ∈ unipotentRadicalGL μ (Fv F v), u ∈ PrincipalCongruenceSubgroupGL v ι m ∧ u * j ∈ weightParabolicGL v (-μ) := by
  classical
  have H : ∀ a, ∃ x : ι → Fv F v, (∀ b, μ a ≤ μ b → x b = 0) ∧ (∀ b, ‖x b‖ ≤ (qv v)⁻¹ ^ m) ∧
      ∀ b, μ b < μ a → (x ᵥ* j.val) b = -j.val a b := fun a => by
    let S := {b // μ b < μ a}
    have hc : Cong v m (j.val.submatrix (Subtype.val : S → ι) Subtype.val) := fun b c => by
      have := hj.1 b.1 c.1
      simpa [one_apply, Subtype.ext_iff] using this
    obtain ⟨k, hk, ek⟩ := hc.exists_gl hm
    let y : S → Fv F v := (fun b : S => -j.val a b.1) ᵥ* (k⁻¹).val
    refine ⟨fun b => if h : μ b < μ a then y ⟨b, h⟩ else 0, fun b e => dif_neg (by omega), fun b => ?_, fun b hb => ?_⟩
    · have h0 : 0 ≤ (qv v)⁻¹ ^ m := pow_nonneg (inv_residueCard_pos₂ v).le _
      dsimp only; split_ifs with h
      · refine norm_sum_le_of_le_local _ _ h0 fun c _ => ?_
        have h1 := hj.1 a c.1
        rw [Matrix.sub_apply, one_apply_ne (fun e => by have := c.2; simp [e] at this), sub_zero] at h1
        rw [norm_mul, norm_neg]
        exact (mul_le_mul h1 (hk.2.integralMatrix_of_congruent c ⟨b, h⟩) (norm_nonneg _) h0).trans_eq (mul_one _)
      · simpa using h0
    · have : y ᵥ* k.val = fun b : S => -j.val a b.1 := by simp [y]
      have := congrFun this ⟨b, hb⟩
      rw [← this, ek]
      simp only [vecMul, dotProduct, submatrix_apply]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun b => μ b < μ a), Finset.sum_eq_zero
        (s := (Finset.univ : Finset {b // ¬ μ b < μ a})) fun c _ => by rw [dif_neg c.2, zero_mul], add_zero]
      exact Finset.sum_congr rfl fun c _ => by rw [dif_pos c.2]
  choose x h0 h1 h2 using H
  obtain ⟨u, hu, eu⟩ := Cong.exists_gl hm (g := 1 + of x) (fun a b => by simpa using h1 a b)
  refine ⟨u, mem_unipotentRadicalGL.2 fun a b e => by simp [eu, h0 a b e], hu, fun a b e => ?_⟩
  have := h2 a b (by simpa using e)
  simp only [Units.val_mul, eu, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  exact add_eq_zero_iff_eq_neg'.2 this
theorem cong_up {m : ℕ} (k : ℕ) {x : Matrix ι ι (Fv F v)} (h : Cong v m x) (hr : Rad μ x)
    (hν : ∀ a b, μ b < μ a → (x - 1) a b ≠ 0 → (k : ℤ) ≤ ν a - ν b) : Cong v (m + k) (Cj ν x) := fun a b => by
  rw [norm_torusConj_sub_one]
  by_cases e : (x - 1) a b = 0
  · rw [e]; simp; exact pow_nonneg (residueCard_pos₃ v).le _
  · have h1 : μ b < μ a := by by_contra h'; exact e (by simp [hr a b (by omega)])
    have h2 := hν a b h1 e
    rw [pow_add, mul_comm ((qv v)⁻¹ ^ m), residueCard_inv_pow k]
    exact mul_le_mul (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega)) (h a b) (norm_nonneg _)
      (zpow_pos (residueCard_pos₃ v) _).le
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
section abs
variable {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def Inv (π : Representation ℂ G V) (A : Submodule ℂ V) : Prop := ∀ g, ∀ x ∈ A, π g x ∈ A
def sub (π : Representation ℂ G V) (A : Submodule ℂ V) (h : Inv π A) : Representation ℂ G A :=
  π.subrepresentation A fun g x hx => h g x hx
def quo (π : Representation ℂ G V) (A : Submodule ℂ V) (h : Inv π A) : Representation ℂ G (V ⧸ A) :=
  π.quotient A fun g x hx => h g x hx
def gen (π : Representation ℂ G V) (S : Set V) : Submodule ℂ V := Submodule.span ℂ {y | ∃ g, ∃ x ∈ S, y = π g x}
def IsFinitelyGeneratedRep (π : Representation ℂ G V) : Prop := ∃ S : Finset V, gen π S = ⊤
def EqOn (π : Representation ℂ G V) (τ : Representation ℂ G W) (A : Submodule ℂ V) (T : V →ₗ[ℂ] W) : Prop :=
  ∀ g, ∀ x ∈ A, T (π g x) = τ g (T x)
def SubQ (π : Representation ℂ G V) (τ : Representation ℂ G W) : Prop :=
  ∃ (A : Submodule ℂ V) (T : V →ₗ[ℂ] W), Inv π A ∧ A.map T = ⊤ ∧ EqOn π τ A T
def unnormalizedJacquetModule (π : Representation ℂ G V) (L U : Subgroup G) (h : ∀ l ∈ L, ∀ u ∈ U, l * u * l⁻¹ ∈ U) :
    Representation ℂ L (V ⧸ cv π U) :=
  quo (π.comp L.subtype) (cv π U) fun l _ hx => action_mem_coinvariantsKer_of_conj (h l.1 l.2) hx
def IsParabolicModuleMap (π : Representation ℂ G V) {L : Subgroup G} (U : Subgroup G) (σ : Representation ℂ L W)
    (q : V →ₗ[ℂ] W) : Prop := (∀ (l : L) x, q (π l x) = σ l (q x)) ∧ ∀ u ∈ U, ∀ x, q (π u x) = q x
def tw (π : Representation ℂ G V) (χ : G →* ℂˣ) : Representation ℂ G V where
  toFun g := (χ g : ℂ) • π g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]
variable [TopologicalSpace G] [ContinuousMul G]
def ind {L : Subgroup G} (U : Subgroup G) (σ : Representation ℂ L W) : Submodule ℂ (G → W) where
  carrier := {f | FSmooth f ∧ ∀ (l : L), ∀ u ∈ U, ∀ g, f (l.1 * u * g) = σ l (f g)}
  zero_mem' := ⟨FSmooth.zero, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun l u hu g => by simp [a.2 l u hu, b.2 l u hu]⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, fun l u hu g => by simp [a.2 l u hu]⟩
theorem rInv_ind {L : Subgroup G} (U : Subgroup G) (σ : Representation ℂ L W) : IsRightInvariantSpace (ind U σ) :=
  fun h f hf => ⟨hf.1.rt h, fun l u hu g => by simp [mul_assoc, ← hf.2 l u hu]⟩
abbrev parabolicInducedRepresentation₂ {L : Subgroup G} (U : Subgroup G) (σ : Representation ℂ L W) : Representation ℂ G (ind U σ) :=
  (rInv_ind U σ).rep
end abs
theorem exists_big {ι : Type} [Finite ι] (μ : ι → ℤ) : ∃ N : ℕ, ∀ (ν : ι → ℤ) a b, ν a < ν b →
    (N • ν + μ) a < (N • ν + μ) b := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : ι × ι => μ x.1 - μ x.2).bddAbove
  refine ⟨B.toNat + 1, fun ν a b e => ?_⟩
  have := hB ⟨(a, b), rfl⟩
  have h2 : μ a - μ b < ((B.toNat + 1 : ℕ) : ℤ) := by simp only at this; omega
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  nlinarith
variable {F : Type} [Field F] [NumberField F]
structure JD (v : Pl F) (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [Group G] [TopologicalSpace G] where
  φ : G →* GL ι (Fv F v)
  emb : IsClosedEmbedding φ
  Λ : AddSubgroup (ι → ℤ)
  r : Setoid ι
  sym : Λ = ⊤ ∨ ∃ s : Equiv.Perm ι, (∀ μ, μ ∈ Λ ↔ ∀ a, μ (s a) = -μ a) ∧ ∀ a b, r (s a) (s b) ↔ r a b
  tor : ∀ μ ∈ Λ, tG v μ ∈ φ.range
  blk : ∀ g a b, ¬ r a b → (φ g).val a b = 0
  cell : ∀ μ ∈ Λ, ∀ u ∈ unipotentRadicalGL μ (Fv F v), ∀ p ∈ weightParabolicGL v (-μ), u * p ∈ φ.range → u ∈ φ.range
  iwa : ∀ μ ∈ Λ, ∀ g, ∃ p k, φ p ∈ weightParabolicGL v μ ∧ φ k ∈ IntegralGLSubgroup v ι ∧ g = p * k
  piv : ∀ a, ∃ μ ∈ Λ, (∀ b ≠ a, μ a < μ b) ∧ ∀ u, φ u ∈ unipotentRadicalGL μ (Fv F v) →
    (∀ b, ‖(φ u).val b a‖ ≤ 1) → φ u ∈ IntegralGLSubgroup v ι
  diag : ∀ g, (∀ a b, a ≠ b → (φ g).val a b = 0) → ∃ μ ∈ Λ, (tG v μ)⁻¹ * φ g ∈ IntegralGLSubgroup v ι
variable {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G] [TopologicalSpace G]
  (D : JD v ι G) {V : Type} [AddCommGroup V] [Module ℂ V]
namespace JD
theorem odd (f : ℤ → ℤ) (hf : ∀ x, f (-x) = -f x) (μ) (h : μ ∈ D.Λ) : f ∘ μ ∈ D.Λ := by
  rcases D.sym with e | ⟨s, h1, -⟩
  · simp [e]
  · exact (h1 _).2 fun a => by simp [(h1 μ).1 h a, hf]
def K : Subgroup G := (IntegralGLSubgroup v ι).comap D.φ
def J (m : ℕ) : Subgroup G := (PrincipalCongruenceSubgroupGL v ι m).comap D.φ
def P (μ : ι → ℤ) : Subgroup G := (weightParabolicGL v μ).comap D.φ
def L (μ : ι → ℤ) : Subgroup G := (weightLeviGL v μ).comap D.φ
def U (μ : ι → ℤ) : Subgroup G := (unipotentRadicalGL μ (Fv F v)).comap D.φ
def t (μ : ι → ℤ) : G := Function.invFun D.φ (tG v μ)
def Cen (μ : ι → ℤ) : Prop := ∀ a b, D.r a b → μ a = μ b
theorem conj_mem_unipotentRadical₂ (μ) : ∀ p ∈ D.P μ, ∀ u ∈ D.U μ, p * u * p⁻¹ ∈ D.U μ := fun p hp u hu => by
  simpa [U] using par_norm hp hu
def jac (π : Representation ℂ G V) (μ : ι → ℤ) : Representation ℂ (D.L μ) (V ⧸ cv π (D.U μ)) :=
  unnormalizedJacquetModule π (D.L μ) (D.U μ) fun l hl => D.conj_mem_unipotentRadical₂ μ l hl.1
def Cusp (π : Representation ℂ G V) : Prop := ∀ μ ∈ D.Λ, ¬ D.Cen μ → cv π (D.U μ) = ⊤
def Cpt (π : Representation ℂ G V) : Prop := ∀ (m : ℕ) (x : V), ∃ C : Set G, IsCompact C ∧
  ∀ g, π g x ∉ cv π (D.J m) → ∃ μ ∈ D.Λ, D.Cen μ ∧ g * (D.t μ)⁻¹ ∈ C
theorem exists_lev {μ} (hμ : μ ∈ D.Λ) {p} (hp : p ∈ D.P μ) : ∃ l ∈ D.L μ, (D.φ l).val = leviPartMatrix μ (D.φ p).val ∧
    (D.φ l⁻¹).val = leviPartMatrix μ (D.φ p⁻¹).val ∧ p * l⁻¹ ∈ D.U μ := by
  obtain ⟨l, hl, e1, e2, hu⟩ := Jac.exists_lev hp
  obtain ⟨u, eu⟩ := D.cell μ hμ _ hu l hl.2 (by simp)
  have e : D.φ (u⁻¹ * p) = l := by simp [eu]
  refine ⟨u⁻¹ * p, by simpa [L, e] using hl, e ▸ e1, by rw [map_inv, map_inv, e, e2], ?_⟩
  simpa [U, eu] using hu
def levi (ν : ι → ℤ) (hν : ν ∈ D.Λ) : JD v ι (D.L ν) where
  φ := D.φ.comp (D.L ν).subtype
  emb := D.emb.comp (isClosed_weightLeviGL.preimage D.emb.continuous).isClosedEmbedding_subtypeVal
  Λ := D.Λ
  r := ⟨fun a b => D.r a b ∧ ν a = ν b, ⟨fun a => ⟨D.r.refl a, rfl⟩, fun h => ⟨D.r.symm h.1, h.2.symm⟩,
    fun h h' => ⟨D.r.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  sym := D.sym.imp id fun ⟨s, h1, h2⟩ => ⟨s, h1, fun a b => and_congr (h2 a b) (by
    rw [(h1 ν).1 hν, (h1 ν).1 hν, neg_inj])⟩
  tor μ h := let ⟨x, e⟩ := D.tor μ h; ⟨⟨x, show D.φ x ∈ _ from e ▸ tG_mem_levGL⟩, e⟩
  blk g a b h := by
    by_cases e : D.r a b
    · exact mem_weightLeviGL.1 g.2 a b fun e' => h ⟨e, e'⟩
    · exact D.blk g a b e
  cell μ h u hu p hp := by
    rintro ⟨g, e⟩
    obtain ⟨x, rfl⟩ := D.cell μ h u hu p hp ⟨g.1, e⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    have c := tG_commute_of_mem_levGL (show D.φ x * p ∈ weightLeviGL v ν from e ▸ g.2)
    have h1 : (D.φ x)⁻¹ * (tG v ν * D.φ x * (tG v ν)⁻¹) = p * (tG v ν * p * (tG v ν)⁻¹)⁻¹ := by
      have : tG v ν * D.φ x = D.φ x * p * tG v ν * p⁻¹ := by rw [← c]; group
      rw [this]; group
    have h2 := rad_opp (mul_mem (inv_mem hu) (par_norm (tG_mem_levGL (μ := ν)).1 hu))
      (h1 ▸ mul_mem hp (inv_mem (mul_mem (mul_mem tG_mem_levGL.2 hp) (inv_mem tG_mem_levGL.2))))
    have h3 := congrArg Units.val (inv_mul_eq_one.1 h2)
    rw [uniformizerTorus_conj_val] at h3
    refine mem_weightLeviGL.2 fun a b hab => by_contra fun h0 => ?_
    have h4 := congrArg norm (congrFun (congrFun h3 a) b)
    simp only [Cj, of_apply, norm_mul, norm_unif_zpow] at h4
    have := zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'
      ((mul_right_cancel₀ (norm_ne_zero_iff.2 h0) ((one_mul _).trans h4)).symm.trans (zpow_zero _).symm)
    omega
  iwa μ h g := by
    obtain ⟨N, hN⟩ := exists_big μ
    obtain ⟨p, k, hp, hk, e⟩ := D.iwa (N • ν + μ) (add_mem (nsmul_mem hν N) h) g.1
    have hpν : p ∈ D.P ν := fun a b e => hp a b (hN ν a b e)
    have hkν : k ∈ D.P ν := by
      have := mul_mem (inv_mem hpν) (show g.1 ∈ D.P ν from g.2.1); rwa [e, inv_mul_cancel_left] at this
    obtain ⟨l, hl, e1, -, -⟩ := D.exists_lev hν hpν
    obtain ⟨l', hl', e2, e3, -⟩ := D.exists_lev hν hkν
    refine ⟨⟨l, hl⟩, ⟨l', hl'⟩, fun a b hab => ?_, ?_, Subtype.ext (D.emb.injective (Units.ext ?_))⟩
    · show (D.φ l).val a b = 0
      rw [e1]; simp only [leviPartMatrix, of_apply]; split_ifs with h'
      · exact hp a b (by simp [h', hab])
      · rfl
    · have := mem_integralGLSubgroup.1 hk
      refine mem_integralGLSubgroup.2 ⟨?_, ?_⟩
      · show IsIntegralMatrix₃ v (D.φ l').val
        rw [e2]; exact cong_zero.1 (leviPartMatrix_congruence (cong_zero.2 this.1))
      · show IsIntegralMatrix₃ v ((D.φ l')⁻¹).val
        rw [← map_inv, e3, map_inv]; exact cong_zero.1 (leviPartMatrix_congruence (cong_zero.2 this.2))
    · show (D.φ g.1).val = (D.φ (l * l')).val
      rw [map_mul, Units.val_mul, e1, e2, ← leviPartMatrix_mul hpν hkν, ← map_mul, ← e, leviPartMatrix_of_mem_levi g.2]
  piv a := let ⟨μ, h, h1, h2⟩ := D.piv a; ⟨μ, h, h1, fun u => h2 u.1⟩
  diag g := D.diag g.1
end JD
end LocalHarmonicAnalysis.Jac
end
end
section
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer SymplecticTransfer.LB
variable {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {A : Submodule ℂ V} {T : V →ₗ[ℂ] W}
@[simp] theorem sub_val (h : Inv π A) (g) (x : A) : (sub π A h g x : V) = π g x := rfl
@[simp] theorem quo_mk (h : Inv π A) (g) (x : V) :
    quo π A h g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (π g x) := rfl
@[simp] theorem unnormalizedJacquetModule_mk {L U : Subgroup G} (h) (l : L) (x : V) :
    unnormalizedJacquetModule π L U h l (Submodule.Quotient.mk x) = Submodule.Quotient.mk (π l x) := rfl
@[simp] theorem tw_apply (χ : G →* ℂˣ) (g x) : tw π χ g x = (χ g : ℂ) • π g x := rfl
theorem inv_top : Inv π ⊤ := fun _ _ _ => trivial
theorem pi_inv (g) (x : V) : π g⁻¹ (π g x) = x := by simp [← pi_mul]
theorem pi_inv' (g) (x : V) : π g (π g⁻¹ x) = x := by simp [← pi_mul]
theorem pi_eq_zero {g} {x : V} : π g x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← pi_inv (π := π) g x, h, map_zero], fun h => by simp [h]⟩
theorem mem_gen {S : Set V} {x} (h : x ∈ S) (g) : π g x ∈ gen π S := Submodule.subset_span ⟨g, x, h, rfl⟩
theorem mem_gen' {S : Set V} {x} (h : x ∈ S) : x ∈ gen π S := by simpa using mem_gen (π := π) h 1
theorem gen_le' {S : Set V} (h : ∀ g, ∀ x ∈ S, π g x ∈ A) : gen π S ≤ A :=
  Submodule.span_le.2 (by rintro _ ⟨g, x, hx, rfl⟩; exact h g x hx)
theorem gen_le {S : Set V} (hA : Inv π A) (h : S ⊆ A) : gen π S ≤ A := gen_le' fun g x hx => hA g x (h hx)
theorem gen_inv (S : Set V) : Inv π (gen π S) := fun g x hx =>
  gen_le' (A := (gen π S).comap (π g)) (fun h y hy => by rw [Submodule.mem_comap, ← pi_mul]; exact mem_gen hy (g * h)) hx
theorem irr_gen (hi : Irred π) {x : V} (hx : x ≠ 0) : gen π {x} = ⊤ :=
  (hi.2 _ (gen_inv _)).resolve_left fun h => hx (by simpa [h] using mem_gen' (π := π) (S := {x}) rfl)
theorem irr_fg (hi : Irred π) : IsFinitelyGeneratedRep π := by
  have := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact ⟨{x}, by simpa using irr_gen hi hx⟩
theorem EqOn.gen (e : EqOn π τ ⊤ T) (S : Set V) : (gen π S).map T = gen τ (T '' S) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (gen_le' fun g x hx => ?_)) (gen_le' ?_)
  · rw [Submodule.mem_comap, e g x trivial]; exact mem_gen (Set.mem_image_of_mem T hx) g
  · rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, mem_gen hx g, e g x trivial⟩
theorem EqOn.cv (e : EqOn π τ ⊤ T) (U : Subgroup G) {x} (h : x ∈ cv π U) : T x ∈ cv τ U :=
  coinvariantsKer_le₂ (S := (LB.cv τ U).comap T) (fun a ha ξ => by
    rw [Submodule.mem_comap, map_sub, e a ξ trivial]; exact action_sub_mem_coinvariantsKer ha _) h
theorem EqOn.sub (hA : Inv π A) (e : EqOn π τ A T) : EqOn (sub π A hA) τ ⊤ (T ∘ₗ A.subtype) :=
  fun g x _ => e g x.1 x.2
theorem eqOn_val (hA : Inv π A) : EqOn (sub π A hA) π ⊤ A.subtype := fun _ _ _ => rfl
theorem eqOn_mkQ (hA : Inv π A) : EqOn π (quo π A hA) ⊤ A.mkQ := fun _ _ _ => rfl
theorem EqOn.map (e : EqOn π τ A T) {B} (hB : Inv π B) (h : B ≤ A) : Inv τ (B.map T) := by
  rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hB g x hx, e g x (h hx)⟩
theorem EqOn.comap (e : EqOn π τ ⊤ T) {B} (hB : Inv τ B) : Inv π (B.comap T) := fun g x hx => by
  rw [Submodule.mem_comap, e g x trivial]; exact hB g _ hx
theorem EqOn.inj (e : EqOn π τ ⊤ T) (hi : Irred π) (h : T ≠ 0) : Function.Injective T :=
  LinearMap.ker_eq_bot.1 ((hi.2 _ (e.comap (B := ⊥) fun g x hx => by simp_all)).resolve_right
    fun h' => h (LinearMap.ker_eq_top.1 h'))
theorem EqOn.surj (e : EqOn π τ ⊤ T) (hi : Irred τ) (h : T ≠ 0) : (⊤ : Submodule ℂ V).map T = ⊤ :=
  (hi.2 _ (e.map inv_top le_rfl)).resolve_left fun h' => h (by rwa [Submodule.map_top, LinearMap.range_eq_bot] at h')
theorem exists_max (hf : IsFinitelyGeneratedRep π) [Nontrivial V] : ∃ (A : Submodule ℂ V) (h : Inv π A), Irred (quo π A h) := by
  obtain ⟨S, hS⟩ := hf
  obtain ⟨A, -, hA⟩ := zorn_le_nonempty₀ {A : Submodule ℂ V | Inv π A ∧ A ≠ ⊤} (fun c hc hch y hy => by
    have hd : DirectedOn (· ≤ ·) c := hch.directedOn
    refine ⟨sSup c, ⟨fun g x hx => ?_, fun h => ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨B, hB, hx⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hd).1 hx
      exact le_sSup hB ((hc hB).1 g x hx)
    · have : ∀ s : Finset V, ∃ B ∈ c, (s : Set V) ⊆ B := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => exact ⟨y, hy, by simp⟩
        | insert x s _ ih =>
          obtain ⟨B, hB, h1⟩ := ih
          obtain ⟨B', hB', h2⟩ := (Submodule.mem_sSup_of_directed (z := x) ⟨y, hy⟩ hd).1 (by simp [h])
          obtain ⟨C, hC, h3, h4⟩ := hd B hB B' hB'
          exact ⟨C, hC, by rw [Finset.coe_insert]; exact Set.insert_subset (h4 h2) (h1.trans h3)⟩
      obtain ⟨B, hB, h1⟩ := this S
      exact (hc hB).2 (top_le_iff.1 (hS ▸ gen_le (hc hB).1 h1))) ⊥ ⟨fun g x hx => by simp_all, bot_ne_top⟩
  refine ⟨A, hA.1.1, Submodule.Quotient.nontrivial_iff.2 hA.1.2, fun B hB => ?_⟩
  have h1 : A ≤ B.comap A.mkQ := fun x hx => by simp [(Submodule.Quotient.mk_eq_zero A).2 hx]
  by_cases e : B.comap A.mkQ = ⊤
  · right; rw [← Submodule.map_comap_eq_of_surjective A.mkQ_surjective B, e]; simp
  · left
    have := hA.2 ⟨(eqOn_mkQ hA.1.1).comap hB, e⟩ h1
    rw [← Submodule.map_comap_eq_of_surjective A.mkQ_surjective B, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero A).2 (this hx)
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem smooth_iff : Smooth π ↔ ∀ x, ∀ᶠ g in 𝓝 (1 : G), π g x = x :=
  ⟨fun h x => (h x).mem_nhds (by simp), fun h x => by
    let S : Subgroup G := ⟨⟨⟨{g | π g x = x}, fun {a b} ha hb => by simp_all [pi_mul]⟩, by simp⟩,
      fun {a} ha => by have := pi_inv (π := π) a x; simp_all⟩
    exact S.isOpen_of_mem_nhds (h x)⟩
theorem smooth_sub (hs : Smooth π) (hA : Inv π A) : Smooth (sub π A hA) := smooth_iff.2 fun x =>
  (smooth_iff.1 hs x.1).mono fun _ h => Subtype.ext h
theorem EqOn.smooth (e : EqOn π τ A T) (h : A.map T = ⊤) (hs : Smooth π) : Smooth τ := smooth_iff.2 fun y => by
  obtain ⟨x, hx, rfl⟩ : y ∈ A.map T := by simp [h]
  exact (smooth_iff.1 hs x).mono fun g h => by rw [← e g x hx, h]
theorem smooth_quo (hs : Smooth π) (hA : Inv π A) : Smooth (quo π A hA) :=
  (eqOn_mkQ hA).smooth (by simp) hs
theorem smooth_comp {H : Type} [Group H] [TopologicalSpace H] (hs : Smooth π) (f : H →* G) (hf : Continuous f) :
    Smooth (π.comp f : Representation ℂ H V) := fun x => (hs x).preimage hf
theorem smooth_unnormalizedJacquetModule (hs : Smooth π) {L U : Subgroup G} (h) : Smooth (unnormalizedJacquetModule π L U h) :=
  smooth_quo (smooth_comp hs L.subtype continuous_subtype_val) _
theorem orb_fin (hs : Smooth π) {C : Set G} (hC : IsCompact C) (x : V) : ((fun g => π g x) '' C).Finite := by
  have := isCompact_iff_compactSpace.1 hC
  rw [Set.image_eq_range]
  exact ((orb_lc hs x).comp_continuous continuous_subtype_val).range_finite
variable {J : Subgroup G}
def ej (hs : Smooth π) (hJ : IsCompact (J : Set G)) : V →ₗ[ℂ] V := (fx π J).subtype ∘ₗ (exists_proj hs hJ).choose
variable (hs : Smooth π) (hJ : IsCompact (J : Set G))
theorem ej_mem_fx (x) : ej hs hJ x ∈ fx π J := ((exists_proj hs hJ).choose x).2
theorem ej_eq_self_of_mem_fx {x} (h : x ∈ fx π J) : ej hs hJ x = x :=
  congrArg Subtype.val ((exists_proj hs hJ).choose_spec.1 ⟨x, h⟩)
theorem ej_eq_zero_of_mem_cv {x} (h : x ∈ cv π J) : ej hs hJ x = 0 :=
  congrArg Subtype.val ((exists_proj hs hJ).choose_spec.2 x h)
theorem ej_eq_of_mem_fx_of_sub_mem_cv {x e} (h : e ∈ fx π J) (h' : e - x ∈ cv π J) : ej hs hJ x = e := by
  have := ej_eq_zero_of_mem_cv hs hJ h'
  rwa [map_sub, ej_eq_self_of_mem_fx hs hJ h, sub_eq_zero, eq_comm] at this
theorem ej_sub_mem_cv_of_orbit_subset {B : Subgroup G} (hB : B ≤ J) (x) (h : ∀ j ∈ J, ∃ a ∈ B, π j x = π a x) :
    ej hs hJ x - x ∈ cv π B := by
  obtain ⟨e, h1, h2⟩ := mean hs hJ x h
  rwa [ej_eq_of_mem_fx_of_sub_mem_cv hs hJ h1 (cv_mono hB h2)]
theorem ej_sub_mem_cv (x) : ej hs hJ x - x ∈ cv π J := ej_sub_mem_cv_of_orbit_subset hs hJ le_rfl x fun j hj => ⟨j, hj, rfl⟩
theorem ej_eq_zero_iff_mem_cv {x} : ej hs hJ x = 0 ↔ x ∈ cv π J :=
  ⟨fun h => by simpa [h] using ej_sub_mem_cv hs hJ x, ej_eq_zero_of_mem_cv hs hJ⟩
theorem ej_apply_translate {j} (hj : j ∈ J) (x) : ej hs hJ (π j x) = ej hs hJ x := by
  rw [← sub_eq_zero, ← map_sub]; exact ej_eq_zero_of_mem_cv hs hJ (action_sub_mem_coinvariantsKer hj x)
theorem ej_mem_of_invariant (hA : ∀ j ∈ J, ∀ x ∈ A, π j x ∈ A) {x} (hx : x ∈ A) : ej hs hJ x ∈ A := by
  let π' : Representation ℂ J V := π.comp J.subtype
  have hA' : Inv π' A := fun j => hA j.1 j.2
  have := isCompact_iff_compactSpace.1 hJ
  obtain ⟨e, h1, h2⟩ := mean (smooth_sub (smooth_comp hs J.subtype continuous_subtype_val) hA')
    (J := ⊤) (A := ⊤) (by simpa using isCompact_univ) ⟨x, hx⟩ fun j _ => ⟨j, trivial, rfl⟩
  rw [ej_eq_of_mem_fx_of_sub_mem_cv hs hJ (e := e.1) (fun j hj => congrArg Subtype.val (h1 ⟨j, hj⟩ trivial))
    (coinvariantsKer_le₂ (π := π') (S := cv π J) (fun a _ ξ => action_sub_mem_coinvariantsKer a.2 ξ) ((eqOn_val hA').cv _ h2))]
  exact e.2
theorem EqOn.ej (e : EqOn π τ ⊤ T) (hs' : Smooth τ) (x) : T (ej hs hJ x) = ej hs' hJ (T x) :=
  (ej_eq_of_mem_fx_of_sub_mem_cv hs' hJ (fun j hj => by rw [← e j _ trivial, ej_mem_fx hs hJ x j hj])
    (by simpa using e.cv J (ej_sub_mem_cv hs hJ x))).symm
include hs hJ in
theorem EqOn.fx (e : EqOn π τ A T) (hA : Inv π A) (hs' : Smooth τ) {y} (hy : y ∈ fx τ J) (h : y ∈ A.map T) :
    ∃ x ∈ A, x ∈ fx π J ∧ T x = y := by
  obtain ⟨x, hx, rfl⟩ := h
  have h1 := (e.sub hA).ej (smooth_sub hs hA) hJ hs' ⟨x, hx⟩
  refine ⟨_, (Jac.ej (smooth_sub hs hA) hJ ⟨x, hx⟩).2,
    fun j hj => congrArg Subtype.val (ej_mem_fx (smooth_sub hs hA) hJ ⟨x, hx⟩ j hj), h1.trans (ej_eq_self_of_mem_fx hs' hJ hy)⟩
def IsExhaustedByCompactSubgroups (U : Subgroup G) : Prop := ∀ S : Finset G, (S : Set G) ⊆ U →
  ∃ J : Subgroup G, J ≤ U ∧ IsCompact (J : Set G) ∧ (S : Set G) ⊆ J
theorem IsExhaustedByCompactSubgroups.cv {U : Subgroup G} (h : IsExhaustedByCompactSubgroups U) {x} (hx : x ∈ cv π U) :
    ∃ J : Subgroup G, J ≤ U ∧ IsCompact (J : Set G) ∧ x ∈ LB.cv π J := by
  classical
  have : ∃ S : Finset G, (S : Set G) ⊆ U ∧ ∀ J : Subgroup G, (S : Set G) ⊆ J → x ∈ LB.cv π J := by
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨a, ha, ξ, rfl⟩ := h; exact ⟨{a}, by simpa, fun J h => action_sub_mem_coinvariantsKer (by simpa using h) ξ⟩
    | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
    | add x y _ _ a b =>
      obtain ⟨S, h1, h2⟩ := a; obtain ⟨S', h3, h4⟩ := b
      exact ⟨S ∪ S', by simp [h1, h3], fun J h => by
        rw [Finset.coe_union, Set.union_subset_iff] at h; exact add_mem (h2 J h.1) (h4 J h.2)⟩
    | smul c x _ a => obtain ⟨S, h1, h2⟩ := a; exact ⟨S, h1, fun J h => Submodule.smul_mem _ c (h2 J h)⟩
  obtain ⟨S, h1, h2⟩ := this
  obtain ⟨J, a, b, c⟩ := h S h1
  exact ⟨J, a, b, h2 J c⟩
include hs in
theorem IsExhaustedByCompactSubgroups.inter {U : Subgroup G} (h : IsExhaustedByCompactSubgroups U) (hA : Inv π A) {x : A} (hx : x.1 ∈ LB.cv π U) :
    x ∈ LB.cv (sub π A hA) U := by
  obtain ⟨J, a, b, c⟩ := h.cv hx
  refine cv_mono a ((ej_eq_zero_iff_mem_cv (smooth_sub hs hA) b).1 (Subtype.ext ?_))
  exact ((eqOn_val hA).ej (smooth_sub hs hA) b hs x).trans (ej_eq_zero_of_mem_cv hs b c)
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac.JD
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] (D : JD v ι G) {μ ν : ι → ℤ} {m : ℕ}
include D in
theorem sc : SecondCountableTopology G := D.emb.isEmbedding.secondCountableTopology
include D in
theorem t2 : T2Space G := D.emb.isEmbedding.t2Space
include D in
theorem tg : IsTopologicalGroup G := D.emb.isInducing.topologicalGroup D.φ
theorem φ_t (h : μ ∈ D.Λ) : D.φ (D.t μ) = tG v μ := Function.invFun_eq (D.tor μ h)
theorem t_add (h : μ ∈ D.Λ) (h' : ν ∈ D.Λ) : D.t (μ + ν) = D.t μ * D.t ν :=
  D.emb.injective (by rw [map_mul, D.φ_t h, D.φ_t h', D.φ_t (add_mem h h'), tG_map_add])
theorem t_zero : D.t 0 = 1 := D.emb.injective (by rw [D.φ_t (zero_mem _), tG_map_zero, map_one])
theorem t_neg (h : μ ∈ D.Λ) : D.t (-μ) = (D.t μ)⁻¹ :=
  D.emb.injective (by rw [map_inv, D.φ_t h, D.φ_t (neg_mem h), tG_map_neg])
theorem t_nsmul (h : μ ∈ D.Λ) (k : ℕ) : D.t (k • μ) = D.t μ ^ k := by
  induction k with
  | zero => simp [t_zero]
  | succ k ih => rw [succ_nsmul, D.t_add (nsmul_mem h k) h, ih, pow_succ]
theorem t_L (h : μ ∈ D.Λ) (ν) : D.t μ ∈ D.L ν := show D.φ _ ∈ _ from D.φ_t h ▸ tG_mem_levGL
theorem t_comm (h : μ ∈ D.Λ) {g} (hg : g ∈ D.L μ) : D.t μ * g = g * D.t μ :=
  D.emb.injective (by rw [map_mul, map_mul, D.φ_t h, tG_commute_of_mem_levGL hg])
theorem cen_L (c : D.Cen μ) (g) : g ∈ D.L μ := mem_weightLeviGL.2 fun a b e => D.blk g a b fun h => e (c a b h)
theorem t_cen (h : μ ∈ D.Λ) (c : D.Cen μ) (g) : D.t μ * g = g * D.t μ := D.t_comm h (D.cen_L c g)
theorem levi_t (hν : ν ∈ D.Λ) (h : μ ∈ D.Λ) : ((D.levi ν hν).t μ).1 = D.t μ :=
  D.emb.injective (((D.levi ν hν).φ_t h).trans (D.φ_t h).symm)
theorem t_conj (h : μ ∈ D.Λ) (g) : (D.φ (D.t μ * g * (D.t μ)⁻¹)).val = Cj μ (D.φ g).val := by
  rw [map_mul, map_mul, map_inv, D.φ_t h, uniformizerTorus_conj_val]
theorem K_cpt : IsCompact (D.K : Set G) := D.emb.isCompact_preimage integralGLSubgroup_compact
theorem K_open : IsOpen (D.K : Set G) := integralGLSubgroup_open.preimage D.emb.continuous
theorem J_cpt (m) : IsCompact (D.J m : Set G) := D.emb.isCompact_preimage (principalCongruenceSubgroupGL_compact m)
theorem J_open (m) : IsOpen (D.J m : Set G) := (principalCongruenceSubgroupGL_open m).preimage D.emb.continuous
theorem J_le (m) : D.J m ≤ D.K := fun _ h => principalCongruenceSubgroupGL_le₄ m h
theorem J_anti : Antitone D.J := fun _ _ h _ hg => principalCongruenceSubgroupGL_anti h hg
theorem J_conj {k g} (hk : k ∈ D.K) (hg : g ∈ D.J m) : k * g * k⁻¹ ∈ D.J m := by
  simpa [J] using principalCongruenceSubgroupGL_conj hk hg
theorem mem_J (hm : 0 < m) {g} : g ∈ D.J m ↔ Cong v m (D.φ g).val := mem_principalCongruenceSubgroupGL_pos hm
theorem exists_J {s : Set G} (hs : s ∈ 𝓝 1) : ∃ m, 0 < m ∧ ∀ j ∈ D.J m, j ∈ s := by
  rw [D.emb.isInducing.nhds_eq_comap, map_one] at hs
  obtain ⟨s', h, h'⟩ := hs
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL h
  exact ⟨m + 1, m.succ_pos, fun j hj => h' (hm _ (D.J_anti m.le_succ hj))⟩
theorem U_closed (μ) : IsClosed (D.U μ : Set G) := (isClosed_unipotentRadicalGL μ).preimage D.emb.continuous
theorem P_closed (μ) : IsClosed (D.P μ : Set G) := isClosed_weightParabolicGL.preimage D.emb.continuous
theorem L_closed (μ) : IsClosed (D.L μ : Set G) := isClosed_weightLeviGL.preimage D.emb.continuous
theorem U_le (μ) : D.U μ ≤ D.P μ := fun _ h => rad_le_par h
theorem L_le (μ) : D.L μ ≤ D.P μ := fun _ h => h.1
theorem L_neg (μ) : D.L (-μ) = D.L μ := by rw [L, weightLeviGL_neg, L]
theorem U_zero : D.U 0 = ⊥ := eq_bot_iff.2 fun g h =>
  D.emb.injective ((rad_opp h fun a b e => by simp at e).trans (map_one _).symm)
theorem dec (h : μ ∈ D.Λ) {p} (hp : p ∈ D.P μ) : ∃ u ∈ D.U μ, ∃ l ∈ D.L μ, p = u * l ∧
    (D.φ l).val = leviPartMatrix μ (D.φ p).val ∧ ∀ m, p ∈ D.J m → l ∈ D.J m := by
  obtain ⟨l, hl, e1, e2, hu⟩ := D.exists_lev h hp
  refine ⟨_, hu, l, hl, by simp, e1, fun m hm => ⟨e1 ▸ leviPartMatrix_congruence hm.1, ?_⟩⟩
  rw [← map_inv, e2, map_inv]; exact leviPartMatrix_congruence hm.2
theorem iwahori (hm : 0 < m) (h : μ ∈ D.Λ) {j} (hj : j ∈ D.J m) :
    ∃ u ∈ D.U μ ⊓ D.J m, ∃ p ∈ D.P (-μ) ⊓ D.J m, j = u * p := by
  obtain ⟨u, h1, h2, h3⟩ := Jac.iwahori hm μ hj
  obtain ⟨x, e⟩ := D.cell μ h _ (inv_mem h1) _ h3 (by simp)
  have hx : x ∈ D.J m := show D.φ x ∈ _ from e ▸ inv_mem h2
  refine ⟨x, ⟨show D.φ x ∈ _ from e ▸ inv_mem h1, hx⟩, x⁻¹ * j, ⟨?_, (D.J m).mul_mem ((D.J m).inv_mem hx) hj⟩, by simp⟩
  simpa [P, e] using h3
theorem conj_P (hm : 0 < m) (h : ν ∈ D.Λ) {p} (hp : p ∈ D.P ν) (hj : p ∈ D.J m) :
    D.t ν * p * (D.t ν)⁻¹ ∈ D.J m := by
  rw [D.mem_J hm, D.t_conj h]; exact cong_torusConj_of_eq_zero hj.1 hp
def Gap (μ ν : ι → ℤ) (k : ℕ) : Prop := ∀ a b, D.r a b → μ b < μ a → (k : ℤ) ≤ ν a - ν b
theorem gap_nsmul (μ : ι → ℤ) (k : ℕ) : D.Gap μ (k • μ) k := fun a b _ e => by
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]; nlinarith
theorem shrink {C : Set G} (hC : IsCompact C) (hU : C ⊆ D.U μ) (hm : 0 < m) : ∃ k : ℕ, ∀ ν ∈ D.Λ,
    D.Gap μ ν k → ∀ u ∈ C, D.t ν * u * (D.t ν)⁻¹ ∈ D.J m := by
  obtain ⟨B, hB⟩ := (hC.image (continuous_pi fun x : ι × ι =>
    (gl_entry_cont x.1 x.2).comp D.emb.continuous)).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ v)
  refine ⟨N + m, fun ν h g u hu => ?_⟩
  rw [D.mem_J hm, D.t_conj h]
  intro a b
  rw [norm_torusConj_sub_one]
  by_cases e : μ b < μ a ∧ D.r a b
  · have h1 := g a b e.2 e.1
    have h2 : ‖(D.φ u).val a b‖ ≤ qv v ^ (N : ℤ) :=
      ((norm_le_pi_norm _ (a, b)).trans (hB _ ⟨u, hu, rfl⟩)).trans (by simpa using hN.le)
    rw [Matrix.sub_apply, one_apply_ne (fun e' => by simp [e'] at e), sub_zero, residueCard_inv_pow]
    refine (mul_le_mul_of_nonneg_left h2 (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by push_cast at h1; omega)
  · have : ((D.φ u).val - 1) a b = 0 := by
      by_cases e' : μ b < μ a
      · rw [Matrix.sub_apply, D.blk u a b fun h => e ⟨e', h⟩, one_apply_ne (fun e'' => by simp [e''] at e'), sub_zero]
      · rw [Matrix.sub_apply, mem_unipotentRadicalGL.1 (hU hu) a b (by omega), sub_self]
    rw [this, norm_zero, mul_zero]; exact pow_nonneg (inv_residueCard_pos₂ v).le _
theorem isCompact_conj_congruenceSubgroup (g : G) (m) : IsCompact ((D.J m).comap (MulAut.conj g).toMonoidHom : Set G) := by
  have := D.tg
  exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isCompact_preimage.2 (D.J_cpt m)
theorem exh (h : μ ∈ D.Λ) : IsExhaustedByCompactSubgroups (D.U μ) := fun S hS => by
  obtain ⟨k, hk⟩ := D.shrink S.finite_toSet.isCompact hS one_pos
  exact ⟨D.U μ ⊓ (D.J 1).comap (MulAut.conj (D.t (k • μ))).toMonoidHom, inf_le_left,
    (D.isCompact_conj_congruenceSubgroup _ 1).inter_left (D.U_closed μ), fun u hu => ⟨hS hu, hk _ (nsmul_mem h k) (D.gap_nsmul μ k) u hu⟩⟩
open Classical in
def rk : ℕ := (Finset.univ.filter fun x : ι × ι => D.r x.1 x.2).card
theorem rk_levi (h : ν ∈ D.Λ) (c : ¬ D.Cen ν) : (D.levi ν h).rk < D.rk := by
  classical
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hx => c fun a b e => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
  · have := @hx (a, b) (by simpa using e)
    simp only [Finset.mem_filter] at this; exact this.2.2
theorem cartan_aux (N : ℕ) : ∀ (G : Type) [Group G] [TopologicalSpace G] (D : JD v ι G), D.rk = N → ∀ g,
    ∃ k ∈ D.K, ∃ μ ∈ D.Λ, ∃ k' ∈ D.K, g = k * D.t μ * k' := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ D hN g
  classical
  by_cases hr : ∀ a b, D.r a b → a = b
  · obtain ⟨μ, h, hk⟩ := D.diag g fun a b e => D.blk g a b fun h => e (hr a b h)
    exact ⟨1, one_mem _, μ, h, (D.t μ)⁻¹ * g, by simpa [K, D.φ_t h] using hk, by simp⟩
  push Not at hr
  obtain ⟨a₀, b₀, r₀, n₀⟩ := hr
  let row : G → ι → ℝ := fun g a => ‖fun b => (D.φ g).val a b‖
  have hrow : ∀ g k, k ∈ D.K → ∀ a, row (g * k) a ≤ row g a := fun g k hk a =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => by
      rw [map_mul, Units.val_mul, mul_apply]
      refine norm_sum_le_of_le_local _ _ (norm_nonneg _) fun c _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (norm_le_pi_norm (fun b => (D.φ g).val a b) c) ((mem_integralGLSubgroup.1 hk).1 c b) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _)
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter fun a => D.r a₀ a).exists_max_image (row g) ⟨a₀, by simp [D.r.refl]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
  obtain ⟨μ, h, h1, h2⟩ := D.piv a
  obtain ⟨p, k, hp, hk, rfl⟩ := D.iwa μ h g
  obtain ⟨u, hu, l, hl, e, e1, -⟩ := D.dec h hp
  have nc : ¬ D.Cen μ := fun c => by
    by_cases e : a = a₀
    · subst e; exact (h1 b₀ n₀.symm).ne (c _ _ r₀)
    · exact (h1 a₀ (Ne.symm e)).ne' (c _ _ ha)
  have ra : row p a ≤ ‖(D.φ p).val a a‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => by
    by_cases e : b = a
    · rw [e]
    · rw [hp a b (h1 b e), norm_zero]; exact norm_nonneg _
  have hcol : ∀ b, (D.φ p).val b a = (D.φ u).val b a * (D.φ p).val a a := fun b => by
    conv_lhs => rw [e, map_mul, Units.val_mul, mul_apply, e1]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [leviPartMatrix, (h1 c hc).ne']) (by simp)]
    simp [leviPartMatrix]
  have h0 : 0 < ‖(D.φ p).val a a‖ := norm_pos_iff.2 fun h0 => by
    have : ((D.φ p)⁻¹ * D.φ p).val a a = 0 := by
      rw [Units.val_mul, mul_apply]; exact Finset.sum_eq_zero fun b _ => by rw [hcol, h0]; simp
    simp at this
  have huK : u ∈ D.K := h2 u hu fun b => by
    by_cases hb : D.r a₀ b
    · have h3 : ‖(D.φ p).val b a‖ ≤ ‖(D.φ p).val a a‖ := by
        have := hrow (p * k) k⁻¹ (inv_mem hk) b
        rw [mul_inv_cancel_right] at this
        exact (norm_le_pi_norm (fun c => (D.φ p).val b c) a).trans
          (this.trans ((hmax b hb).trans ((hrow p k hk a).trans ra)))
      rw [hcol, norm_mul] at h3
      exact (mul_le_iff_le_one_left h0).1 h3
    · rw [D.blk u b a fun h => hb (D.r.trans ha (D.r.symm h))]; simp
  obtain ⟨k1, a1, ν, hν, k2, a2, e2⟩ := ih _ (hN ▸ D.rk_levi h nc) _ (D.levi μ h) rfl ⟨l, hl⟩
  have e3 : l = k1.1 * D.t ν * k2.1 := by rw [← D.levi_t h hν]; exact congrArg Subtype.val e2
  exact ⟨u * k1.1, mul_mem huK a1, ν, hν, k2.1 * k, mul_mem a2 hk, by rw [e, e3]; group⟩
theorem cartan (g : G) : ∃ k ∈ D.K, ∃ μ ∈ D.Λ, ∃ k' ∈ D.K, g = k * D.t μ * k' := cartan_aux _ G D rfl g
theorem cone (N : ℕ) : ∃ S : Finset (ι → ℤ), (∀ s ∈ S, s ∈ D.Λ) ∧ ∀ μ ∈ D.Λ,
    (∃ s ∈ S, D.Cen (μ - s)) ∨ ∃ ν ∈ D.Λ, ¬ D.Cen ν ∧ D.Gap ν μ N := by
  classical
  let B : ℤ := (2 * Fintype.card ι + 1) * (N + 1)
  let d : (ι → ℤ) → ι × ι → ℤ := fun μ x => if D.r x.1 x.2 then μ x.1 - μ x.2 else 0
  let X := {μ ∈ (D.Λ : Set (ι → ℤ)) | ∀ a b, D.r a b → μ a - μ b ≤ B}
  have hB : 0 ≤ B := by positivity
  have fin : (d '' X).Finite := (Set.finite_Icc (fun _ => -B) fun _ => B).subset (by
    rintro _ ⟨μ, h, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> simp only [d] <;> split_ifs with e
    · have := h.2 _ _ (D.r.symm e); omega
    · omega
    · exact h.2 _ _ e
    · exact hB)
  obtain ⟨S, hS, e⟩ := (Finset.subset_set_image_iff (s := X) (t := fin.toFinset) (f := d)).1 (by simp)
  refine ⟨S, fun s hs => (hS hs).1, fun μ h => ?_⟩
  by_cases hX : μ ∈ X
  · left
    obtain ⟨s, hs, e'⟩ := Finset.mem_image.1 (e.symm ▸ fin.mem_toFinset.2 ⟨μ, hX, rfl⟩)
    refine ⟨s, hs, fun a b r => ?_⟩
    have := congrFun e' (a, b)
    simp only [d, r, if_true] at this
    simp only [Pi.sub_apply]; omega
  right
  have : ∃ a b, D.r a b ∧ B < μ a - μ b := by
    by_contra hc; push Not at hc; exact hX ⟨h, hc⟩
  obtain ⟨a, b, r, hab⟩ := this
  let f : ι ⊕ ι → ℤ := fun c => (Sum.elim μ (-μ) c - μ b - 1) / (N + 1)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.image f)
    (t := Finset.Ico (0 : ℤ) (2 * Fintype.card ι + 1)) (Finset.card_image_le.trans_lt (by simp; omega))
  rw [Finset.mem_Ico] at hj
  set x := μ b + 1 + j * (N + 1) with hx
  have hN : (0 : ℤ) < N + 1 := by positivity
  have key : ∀ c, Sum.elim μ (-μ) c < x ∨ x + N < Sum.elim μ (-μ) c := fun c => by
    by_contra hc; push Not at hc
    refine hj' (Finset.mem_image.2 ⟨c, Finset.mem_univ _, le_antisymm ?_ ?_⟩)
    · exact Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hN).2 (by nlinarith [hc.2]))
    · exact (Int.le_ediv_iff_mul_le hN).2 (by linarith [hc.1])
  have k1 : ∀ c, μ c < x ∨ x + N < μ c := fun c => key (.inl c)
  have k2 : ∀ c, -μ c < x ∨ x + N < -μ c := fun c => key (.inr c)
  have xa : x ≤ μ a := by simp only [B] at hab; nlinarith [hj.2]
  have xb : μ b < x := by nlinarith [hj.1]
  refine ⟨_, D.odd (fun y => (if x ≤ y then 1 else 0) - if x ≤ -y then 1 else 0) (fun y => by simp) μ h,
    fun c => ?_, fun c e _ hh => ?_⟩
  · have := c a b r
    simp only [Function.comp] at this
    split_ifs at this <;> omega
  · have := k1 c; have := k1 e; have := k2 c; have := k2 e
    simp only [Function.comp] at hh
    split_ifs at hh <;> omega
end LocalHarmonicAnalysis.Jac.JD
end
end
