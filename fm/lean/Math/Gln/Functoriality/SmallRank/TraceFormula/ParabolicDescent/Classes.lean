import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.UnitaryDeterminantEisenstein
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.ChangeOfVariable
section
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
def gg (x : GLv (Fin a) w) (y : GLv (Fin b) w) (u : Fin a → Fin b → Fv E w) : GLv (Fin (a + b)) w := conjugatedLeviEmbedding (Matrix.of u) (x, y)
theorem exists_gg_eq_conj {x s : GLv (Fin a) w} {y t : GLv (Fin b) w} (hs : s ∈ Kw w a) (ht : t ∈ Kw w b) (c1 : Commute s x)
    (c2 : Commute t y) {u u' : Fin a → Fin b → Fv E w} (hd : IsIntegralMatrix₃ w (Matrix.of u' - s.val * Matrix.of u * (t⁻¹).val)) :
    ∃ k ∈ Kw w (a + b), gg x y u' = k * gg x y u * k⁻¹ := by
  set v := s.val * Matrix.of u * (t⁻¹).val with hv
  set d := Matrix.of u' - v with hdd
  have eu : Matrix.of u' = v + d := by rw [hdd]; abel
  have hδ : gB s t 0 * gB x y 0 * (gB s t 0)⁻¹ = gB x y 0 := by
    rw [mul_inv_eq_iff_eq_mul, blockTriangularGL_mul, blockTriangularGL_mul, c1.eq, c2.eq]; simp
  have hn := conj_D s t (Matrix.of u)
  refine ⟨(nU d)⁻¹ * gB s t 0, mul_mem (inv_mem (blockUnipotent_mem_maximalCompact hd)) (blockTriangularGL_mem_maximalCompact_iff.2 ⟨hs, ht, fun i j => by simp⟩), ?_⟩
  have key : (nU v)⁻¹ * gB x y 0 * nU v = gB s t 0 * ((nU (Matrix.of u))⁻¹ * gB x y 0 * nU (Matrix.of u)) * (gB s t 0)⁻¹ := by
    calc _ = (gB s t 0 * nU (Matrix.of u) * (gB s t 0)⁻¹)⁻¹ * (gB s t 0 * gB x y 0 * (gB s t 0)⁻¹) *
          (gB s t 0 * nU (Matrix.of u) * (gB s t 0)⁻¹) := by rw [hδ, hn]
      _ = _ := by group
  show conjugatedLeviEmbedding _ _ = _ * conjugatedLeviEmbedding _ _ * _
  rw [eu, pH_eq_conj_nU, pH_eq_conj_nU, blockUnipotent_add₃]
  calc _ = (nU d)⁻¹ * ((nU v)⁻¹ * gB x y 0 * nU v) * nU d := by group
    _ = _ := by rw [key]; group
theorem exists_intertwiners_of_gg_eq_conj {x x' : GLv (Fin a) w} {y y' : GLv (Fin b) w}
    (h1 : x'.val.charpoly.resultant y.val.charpoly a b ≠ 0) (h2 : y'.val.charpoly.resultant x.val.charpoly b a ≠ 0)
    {k : GLv (Fin (a + b)) w} (hk : k ∈ Kw w (a + b)) {u u' : Fin a → Fin b → Fv E w}
    (e : gg x' y' u' = k * gg x y u * k⁻¹) :
    ∃ s t, s ∈ Kw w a ∧ t ∈ Kw w b ∧ s * x = x' * s ∧ t * y = y' * t ∧ IsIntegralMatrix₃ w (s.val * Matrix.of u - Matrix.of u' * t.val) := by
  have e' : (nU (Matrix.of u'))⁻¹ * gB x' y' 0 * nU (Matrix.of u') =
      k * ((nU (Matrix.of u))⁻¹ * gB x y 0 * nU (Matrix.of u)) * k⁻¹ := by
    have := e
    simp only [gg, pH_eq_conj_nU] at this
    exact this
  set n' := nU (Matrix.of u') with hn'
  set n := nU (Matrix.of u) with hn
  have ez : n' * k * n⁻¹ * gB x y 0 = gB x' y' 0 * (n' * k * n⁻¹) := by
    calc _ = n' * (k * (n⁻¹ * gB x y 0 * n) * k⁻¹) * n'⁻¹ * (n' * k * n⁻¹) := by group
      _ = n' * (n'⁻¹ * gB x' y' 0 * n') * n'⁻¹ * (n' * k * n⁻¹) := by rw [e']
      _ = _ := by group
  obtain ⟨s, t, hz, c1, c2⟩ := inter _ h1 h2 ez
  have hk' : k = gB s t (s.val * Matrix.of u - Matrix.of u' * t.val) := by
    have : k = n'⁻¹ * gB s t 0 * n := by rw [← hz]; group
    rw [this, hn', hn, blockUnipotent_inv₅, nU, nU, blockTriangularGL_mul, blockTriangularGL_mul]
    simp [sub_eq_add_neg]
    rw [show Matrix.of (-u') = -Matrix.of u' from rfl, Matrix.neg_mul]
  rw [hk'] at hk
  obtain ⟨k1, k2, k3⟩ := blockTriangularGL_mem_maximalCompact_iff.1 hk
  exact ⟨s, t, k1, k2, c1, c2, k3⟩
theorem ex_gl {n : ℕ} {A : (Fv E w)[X]} (hA : A.Monic) (ha : A.natDegree = n) (h0 : A.coeff 0 ≠ 0) :
    ∃ x : GLv (Fin n) w, x.val.charpoly = A := by
  obtain ⟨C, hC⟩ := UnitaryBaseChange.EisensteinCompanionMatrix.exists_charpoly_eq A hA n ha
  have hd : C.det ≠ 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hC]
    exact mul_ne_zero (by simp) h0
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero C hd, hC⟩
theorem exists_iwasawa_decomposition₂ (h : GLv (Fin (a + b)) w) : ∃ p₁ p₂ m, ∃ k ∈ Kw w (a + b), h = gB p₁ p₂ m * k := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL h
  obtain ⟨P, Q, R, S, hz⟩ := ex_blocks (u * SymplecticTransfer.tμ (a + b) w μ).val
  have hR : R = 0 := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun hz (Fin.natAdd a i)) (Fin.castAdd b j)
    have h2 : (u * SymplecticTransfer.tμ (a + b) w μ).val (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
      rw [Units.val_mul, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.mul_diagonal,
        hu _ _ (by simp [Fin.le_def]; omega), Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega), zero_mul]
    rw [h2] at h1
    simpa [Matrix.reindex_apply] using h1.symm
  subst hR
  obtain ⟨p₁, p₂, -, -, hp⟩ := exists_blockTriangularGL_of_val_eq _ (P := P) (S := S) (Q := Q) hz
  exact ⟨p₁, p₂, Q, k, hk, by rw [← hp]; exact e⟩
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
section fibre
variable {I J : Type}
theorem sum_fib (Φ : I → J) (s : Set I) (t : Set J) (wt : I → ℂ) (W f : J → ℂ) (hs : ∀ i ∈ s, Φ i ∈ t)
    (hfin : {j | j ∈ t ∧ f j ≠ 0}.Finite) (hf : ∀ j ∈ t, {i | i ∈ s ∧ Φ i = j}.Finite)
    (hw : ∀ j ∈ t, ∑ᶠ i ∈ {i | i ∈ s ∧ Φ i = j}, wt i = W j) :
    {i | i ∈ s ∧ f (Φ i) ≠ 0}.Finite ∧ ∑ᶠ j ∈ t, W j * f j = ∑ᶠ i ∈ s, wt i * f (Φ i) := by
  classical
  have h1 : {i | i ∈ s ∧ f (Φ i) ≠ 0}.Finite := by
    refine (hfin.biUnion fun j hj => hf j hj.1).subset fun i hi => ?_
    exact Set.mem_biUnion (x := Φ i) ⟨hs i hi.1, hi.2⟩ ⟨hi.1, rfl⟩
  refine ⟨h1, ?_⟩
  have eL : ∑ᶠ j ∈ t, W j * f j = ∑ j ∈ hfin.toFinset, W j * f j :=
    finsum_mem_eq_sum_of_inter_support_eq _ (by
      ext j; simp only [Set.mem_inter_iff, Function.mem_support, Set.Finite.coe_toFinset, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, b⟩; exact ⟨⟨a, right_ne_zero_of_mul b⟩, b⟩
      · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩)
  have eR : ∑ᶠ i ∈ s, wt i * f (Φ i) = ∑ i ∈ h1.toFinset, wt i * f (Φ i) :=
    finsum_mem_eq_sum_of_inter_support_eq _ (by
      ext i; simp only [Set.mem_inter_iff, Function.mem_support, Set.Finite.coe_toFinset, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, b⟩; exact ⟨⟨a, right_ne_zero_of_mul b⟩, b⟩
      · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩)
  rw [eL, eR, ← Finset.sum_fiberwise_of_maps_to (s := h1.toFinset) (t := hfin.toFinset) (g := Φ) (by
    intro i hi; simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi ⊢; exact ⟨hs i hi.1, hi.2⟩)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hj
  have e : ∑ᶠ i ∈ {i | i ∈ s ∧ Φ i = j}, wt i = ∑ i ∈ h1.toFinset with Φ i = j, wt i :=
    finsum_mem_eq_sum_of_inter_support_eq _ (by
      ext i; simp only [Set.mem_inter_iff, Function.mem_support, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨a, b ▸ hj.2⟩, b⟩, c⟩
      · rintro ⟨⟨⟨a, -⟩, b⟩, c⟩; exact ⟨⟨a, b⟩, c⟩)
  rw [← hw j hj.1, e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]
end fibre
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
def V0 (w : Pl E) (a b : ℕ) : AddSubgroup (Fin a → Fin b → Fv E w) where
  carrier := {n | IsIntegralMatrix₃ w (Matrix.of n)}
  add_mem' h h' := SymplecticTransfer.IsIntegralMatrix₃.add h h'
  zero_mem' := fun i j => by simp
  neg_mem' h := SymplecticTransfer.IsIntegralMatrix₃.neg h
theorem mem_V0_iff_integral {n : Fin a → Fin b → Fv E w} : n ∈ V0 w a b ↔ IsIntegralMatrix₃ w (Matrix.of n) := Iff.rfl
abbrev UnipotentQuotient (w : Pl E) (a b : ℕ) : Type := (Fin a → Fin b → Fv E w) ⧸ V0 w a b
def CompactCentraliserProduct (x : GLv (Fin a) w) (y : GLv (Fin b) w) : Subgroup (GLv (Fin a) w × GLv (Fin b) w) := (T0s x).prod (T0s y)
def LeviMaximalCompact₄ (w : Pl E) (a b : ℕ) : Subgroup (GLv (Fin a) w × GLv (Fin b) w) := (Kw w a).prod (Kw w b)
def LeviIntegralPreimage (u : Fin a → Fin b → Fv E w) : Subgroup (GLv (Fin a) w × GLv (Fin b) w) := (Kw w (a + b)).comap (conjugatedLeviEmbedding (Matrix.of u))
theorem Q_le (u : Fin a → Fin b → Fv E w) : LeviIntegralPreimage u ≤ LeviMaximalCompact₄ w a b := fun r h => by
  have := pH_mem_Kw_iff.1 (Subgroup.mem_comap.1 h)
  exact ⟨this.1, this.2.1⟩
def sg (u : Fin a → Fin b → Fv E w) (r : GLv (Fin a) w × GLv (Fin b) w) : UnipotentQuotient w a b :=
  QuotientAddGroup.mk (r.1.val * Matrix.of u * (r.2⁻¹).val : Matrix (Fin a) (Fin b) (Fv E w))
theorem sg_eq_iff_mem_leviIntegralPreimage (u : Fin a → Fin b → Fv E w) {r r' : GLv (Fin a) w × GLv (Fin b) w} (hr : r ∈ LeviMaximalCompact₄ w a b) (hr' : r' ∈ LeviMaximalCompact₄ w a b) :
    sg u r = sg u r' ↔ r⁻¹ * r' ∈ LeviIntegralPreimage u := by
  obtain ⟨s, t⟩ := r
  obtain ⟨s', t'⟩ := r'
  obtain ⟨k1, k2⟩ := hr
  obtain ⟨k3, k4⟩ := hr'
  simp only at k1 k2 k3 k4
  have i1 := SymplecticTransfer.mem_integralGLSubgroup.1 k1; have i2 := SymplecticTransfer.mem_integralGLSubgroup.1 k2; have i3 := SymplecticTransfer.mem_integralGLSubgroup.1 k3; have i4 := SymplecticTransfer.mem_integralGLSubgroup.1 k4
  set U := (Matrix.of u : Matrix (Fin a) (Fin b) (Fv E w)) with hU
  have hss : (s⁻¹).val * s.val = 1 := Units.inv_mul s
  have hss' : s.val * (s⁻¹).val = 1 := Units.mul_inv s
  have htt : (t'⁻¹).val * t'.val = 1 := Units.inv_mul t'
  have htt' : t'.val * (t'⁻¹).val = 1 := Units.mul_inv t'
  let W : Matrix (Fin a) (Fin b) (Fv E w) := -(s.val * U * (t⁻¹).val) + s'.val * U * (t'⁻¹).val
  let X : Matrix (Fin a) (Fin b) (Fv E w) := (s⁻¹).val * s'.val * U - U * ((t⁻¹).val * t'.val)
  have eX : X = (s⁻¹).val * W * t'.val := by
    have e1 : (s⁻¹).val * (s.val * U * (t⁻¹).val) * t'.val = U * ((t⁻¹).val * t'.val) := by
      simp only [← Matrix.mul_assoc]; rw [hss, Matrix.one_mul]
    have e2 : (s⁻¹).val * (s'.val * U * (t'⁻¹).val) * t'.val = (s⁻¹).val * s'.val * U := by
      simp only [Matrix.mul_assoc]; rw [htt, Matrix.mul_one]
    simp only [W, X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, e1, e2]
    abel
  have eW : W = s.val * X * (t'⁻¹).val := by
    rw [eX]
    calc W = (s.val * (s⁻¹).val) * W * (t'.val * (t'⁻¹).val) := by rw [hss', htt', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have l : sg u (s, t) = sg u (s', t') ↔ IsIntegralMatrix₃ w W := QuotientAddGroup.eq
  have r : ((s, t)⁻¹ * (s', t') : GLv (Fin a) w × GLv (Fin b) w) ∈ LeviIntegralPreimage u ↔ IsIntegralMatrix₃ w X := by
    show conjugatedLeviEmbedding U _ ∈ Kw w (a + b) ↔ _
    rw [pH_mem_Kw_iff]
    constructor
    · intro h; exact h.2.2
    · intro h; exact ⟨mul_mem (inv_mem k1) k3, mul_mem (inv_mem k2) k4, h⟩
  rw [l, r]
  constructor
  · intro h; rw [eX]; exact (i1.2.mul h).mul i4.1
  · intro h; rw [eW]; exact (i1.1.mul h).mul i4.2
theorem orbit_idx (hT : CompactCentraliserCharacterisation w) (x : GLv (Fin a) w) (y : GLv (Fin b) w) (u : Fin a → Fin b → Fv E w)
    (hs : (x.val.charpoly * y.val.charpoly).Separable)
    (h1 : x.val.charpoly.resultant y.val.charpoly a b ≠ 0) (h2 : y.val.charpoly.resultant x.val.charpoly b a ≠ 0) :
    (Set.range fun r : ↥(LeviMaximalCompact₄ w a b ⊓ CompactCentraliserProduct x y) => sg u r.1).ncard * ((Kw w a).relIndex (T0s x) * (Kw w b).relIndex (T0s y)) =
      (Kw w (a + b)).relIndex (T0s (gg x y u)) := by
  have e1 : (Kw w (a + b)).relIndex (T0s (gg x y u)) = (LeviIntegralPreimage u).relIndex (CompactCentraliserProduct x y) :=
    relIndex_compactCentraliser_leviEmbedding hT (Matrix.of u) (x := (x, y)) hs h1 h2
  have e2 : (Kw w a).relIndex (T0s x) * (Kw w b).relIndex (T0s y) = (LeviMaximalCompact₄ w a b).relIndex (CompactCentraliserProduct x y) :=
    (relIndex_prod _ _ _ _).symm
  have e3 := orbit_card (fun r : ↥(LeviMaximalCompact₄ w a b ⊓ CompactCentraliserProduct x y) => sg u r.1) ((LeviIntegralPreimage u ⊓ CompactCentraliserProduct x y).subgroupOf (LeviMaximalCompact₄ w a b ⊓ CompactCentraliserProduct x y)) (by
    intro r r'
    rw [sg_eq_iff_mem_leviIntegralPreimage u r.2.1 r'.2.1, Subgroup.mem_subgroupOf]
    constructor
    · intro h; exact ⟨h, (mul_mem (inv_mem r.2) r'.2).2⟩
    · intro h; exact h.1)
  rw [e1, e2, e3, ← Subgroup.inf_relIndex_right (LeviIntegralPreimage u), ← Subgroup.inf_relIndex_right (LeviMaximalCompact₄ w a b)]
  exact Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_right _ (Q_le u)) inf_le_right
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
abbrev CompactConjugacyClasses (w : Pl E) (N : ℕ) : Type := Quotient (cjK w N)
abbrev ParabolicClassIndex (w : Pl E) (a b : ℕ) : Type := CompactConjugacyClasses w a × CompactConjugacyClasses w b × UnipotentQuotient w a b
def cl {N : ℕ} (x : GLv (Fin N) w) : CompactConjugacyClasses w N := Quotient.mk (cjK w N) x
def ParabolicIndexToClass (i : ParabolicClassIndex w a b) : CompactConjugacyClasses w (a + b) := cl (gg i.1.out i.2.1.out i.2.2.out)
def sI (A B : (Fv E w)[X]) : Set (ParabolicClassIndex w a b) := {i | i.1.out.val.charpoly = A ∧ i.2.1.out.val.charpoly = B}
def sP (N : ℕ) (P : (Fv E w)[X]) : Set (CompactConjugacyClasses w N) := {c | c.out.val.charpoly = P}
structure Hy (A B : (Fv E w)[X]) (a b : ℕ) : Prop where
  hT : CompactCentraliserCharacterisation w
  hI : ∀ (N : ℕ) (γ : GLv (Fin N) w), γ.val.charpoly.Separable → (Kw w N).relIndex (T0s γ) ≠ 0
  sep : (A * B).Separable
  r1 : A.resultant B a b ≠ 0
  r2 : B.resultant A b a ≠ 0
  mA : A.Monic
  mB : B.Monic
  dA : A.natDegree = a
  dB : B.natDegree = b
  cA : A.coeff 0 ≠ 0
  cB : B.coeff 0 ≠ 0
theorem cl_eq {N : ℕ} {x y : GLv (Fin N) w} : cl x = cl y ↔ ∃ k ∈ Kw w N, y = k * x * k⁻¹ := Quotient.eq (r := cjK w N)
theorem cl_out {N : ℕ} (c : CompactConjugacyClasses w N) : cl c.out = c := Quotient.out_eq c
theorem out_rel {N : ℕ} (x : GLv (Fin N) w) : ∃ k ∈ Kw w N, x = k * (cl x).out * k⁻¹ := cl_eq.1 (cl_out (cl x))
theorem charpoly_eq_of_conj {N : ℕ} {x y k : GLv (Fin N) w} (e : y = k * x * k⁻¹) : y.val.charpoly = x.val.charpoly := by
  have := SimpleTraceFormula.SupercuspidalOrbitalVanishing.charpoly_conj_localGL k⁻¹ x
  rw [inv_inv] at this; rw [e]; exact this
theorem charpoly_gg (x : GLv (Fin a) w) (y : GLv (Fin b) w) (u) : (gg x y u).val.charpoly = x.val.charpoly * y.val.charpoly :=
  charpoly_pH _ _
theorem Ph_mem_sP {A B : (Fv E w)[X]} {i : ParabolicClassIndex w a b} (hi : i ∈ sI A B) : ParabolicIndexToClass i ∈ sP (a + b) (A * B) := by
  obtain ⟨k, -, e⟩ := out_rel (gg i.1.out i.2.1.out i.2.2.out)
  show (cl _).out.val.charpoly = _
  rw [← charpoly_eq_of_conj e, charpoly_gg, hi.1, hi.2]
theorem cl_gg_eq_of_integral {x s : GLv (Fin a) w} {y t : GLv (Fin b) w} (hs : s ∈ Kw w a) (ht : t ∈ Kw w b) (c1 : Commute s x)
    (c2 : Commute t y) {u u' : Fin a → Fin b → Fv E w} (hd : IsIntegralMatrix₃ w (Matrix.of u' - s.val * Matrix.of u * (t⁻¹).val)) :
    cl (gg x y u) = cl (gg x y u') := cl_eq.2 (exists_gg_eq_conj hs ht c1 c2 hd)
theorem cl_out_q (x : GLv (Fin a) w) (y : GLv (Fin b) w) (u : Fin a → Fin b → Fv E w) :
    cl (gg x y (QuotientAddGroup.mk u : UnipotentQuotient w a b).out) = cl (gg x y u) := by
  refine cl_gg_eq_of_integral (s := 1) (t := 1) (one_mem _) (one_mem _) (Commute.one_left _) (Commute.one_left _) ?_
  have h : -((QuotientAddGroup.mk u : UnipotentQuotient w a b).out) + u ∈ V0 w a b :=
    QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
  have e : (Matrix.of u - (1 : GLv (Fin a) w).val * Matrix.of (QuotientAddGroup.mk u : UnipotentQuotient w a b).out * ((1 : GLv (Fin b) w)⁻¹).val)
      = Matrix.of (-((QuotientAddGroup.mk u : UnipotentQuotient w a b).out) + u) := by
    simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
    rw [sub_eq_neg_add]; rfl
  rw [e]; exact h
theorem exists_gB_eq_gg_of_resultant_ne_zero {x : GLv (Fin a) w} {y : GLv (Fin b) w} (h : x.val.charpoly.resultant y.val.charpoly a b ≠ 0)
    (n : Matrix (Fin a) (Fin b) (Fv E w)) : ∃ u : Fin a → Fin b → Fv E w, gB x y n = gg x y u := by
  have h0 : LinearMap.det (SylvesterOperator₂ x.val y.val) ≠ 0 := by rwa [det_sylvesterOperator]
  obtain ⟨u, hu⟩ := (LinearMap.equivOfDetNeZero _ h0).surjective n
  refine ⟨u, ?_⟩
  show _ = gB x y _
  congr 1
  exact hu.symm
theorem exists_parabolicClassIndex_eq_class {A B : (Fv E w)[X]} (D : Hy A B a b) {g : GLv (Fin (a + b)) w} (hg : g.val.charpoly = A * B) :
    ∃ i ∈ (sI A B : Set (ParabolicClassIndex w a b)), ParabolicIndexToClass i = cl g := by
  obtain ⟨x0, hx0⟩ := ex_gl D.mA D.dA D.cA
  obtain ⟨y0, hy0⟩ := ex_gl D.mB D.dB D.cB
  have hδ : (gB x0 y0 0).val.charpoly = A * B := by rw [val_blockTriangularGL, charpoly_blockTriangular_eq_mul, hx0, hy0]
  have hc : ∃ h, g = h⁻¹ * gB x0 y0 0 * h := by
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · have : IsEmpty (Fin (a + b)) := ⟨fun i => by have := i.2; omega⟩
      exact ⟨1, Units.ext (Matrix.ext fun i => isEmptyElim i)⟩
    · obtain ⟨c, hc⟩ := isConj_iff.1 (SimpleTraceFormula.SupercuspidalOrbitalVanishing.isConj h (g := gB x0 y0 0) (g' := g) (hδ ▸ D.sep) (hg.trans hδ.symm))
      exact ⟨c⁻¹, by rw [inv_inv]; exact hc.symm⟩
  obtain ⟨h, rfl⟩ := hc
  obtain ⟨p₁, p₂, m, k, hk, rfl⟩ := exists_iwasawa_decomposition₂ h
  obtain ⟨n, hn⟩ : ∃ n, (gB p₁ p₂ m)⁻¹ * gB x0 y0 0 * gB p₁ p₂ m = gB (p₁⁻¹ * x0 * p₁) (p₂⁻¹ * y0 * p₂) n :=
    ⟨_, by rw [blockTriangularGL_inv, blockTriangularGL_mul, blockTriangularGL_mul]⟩
  obtain ⟨k₁, hk₁, e₁⟩ := out_rel (p₁⁻¹ * x0 * p₁)
  obtain ⟨k₂, hk₂, e₂⟩ := out_rel (p₂⁻¹ * y0 * p₂)
  set x := (cl (p₁⁻¹ * x0 * p₁)).out with hx
  set y := (cl (p₂⁻¹ * y0 * p₂)).out with hy
  have cx : x.val.charpoly = A := by rw [← charpoly_eq_of_conj e₁, SimpleTraceFormula.SupercuspidalOrbitalVanishing.charpoly_conj_localGL, hx0]
  have cy : y.val.charpoly = B := by rw [← charpoly_eq_of_conj e₂, SimpleTraceFormula.SupercuspidalOrbitalVanishing.charpoly_conj_localGL, hy0]
  have hD : gB k₁ k₂ 0 ∈ Kw w (a + b) := blockTriangularGL_mem_maximalCompact_iff.2 ⟨hk₁, hk₂, fun i j => by simp⟩
  obtain ⟨u, hu⟩ := exists_gB_eq_gg_of_resultant_ne_zero (x := x) (y := y) (by rw [cx, cy]; exact D.r1) ((k₁⁻¹).val * n * k₂.val)
  have e3 : gB (p₁⁻¹ * x0 * p₁) (p₂⁻¹ * y0 * p₂) n = gB k₁ k₂ 0 * gg x y u * (gB k₁ k₂ 0)⁻¹ := by
    rw [← hu, blockTriangularGL_inv, blockTriangularGL_mul, blockTriangularGL_mul, ← e₁, ← e₂]
    congr 1
    have h1 : k₁.val * ((k₁⁻¹).val * n * k₂.val) * (k₂⁻¹).val = n := by
      simp only [← Matrix.mul_assoc]
      rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    simp [-Matrix.coe_units_inv, h1]
  refine ⟨(cl (p₁⁻¹ * x0 * p₁), cl (p₂⁻¹ * y0 * p₂), QuotientAddGroup.mk u), ⟨cx, cy⟩, ?_⟩
  show cl (gg x y _) = _
  rw [cl_out_q]
  refine cl_eq.2 ⟨k⁻¹ * gB k₁ k₂ 0, mul_mem (inv_mem hk) hD, ?_⟩
  calc _ = k⁻¹ * ((gB p₁ p₂ m)⁻¹ * gB x0 y0 0 * gB p₁ p₂ m) * k := by group
    _ = _ := by rw [hn, e3]; group
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open Polynomial Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem mem_T0s_of_commute (hT : CompactCentraliserCharacterisation w) {N : ℕ} {s x : GLv (Fin N) w} (hx : x.val.charpoly.Separable) (hs : s ∈ Kw w N) (c : Commute s x) :
    s ∈ T0s x :=
  (hT _ _ hx _).2 ⟨c, norm_charpoly_coeff_le_one_of_entries _ (SymplecticTransfer.mem_integralGLSubgroup.1 hs).1, SymplecticTransfer.norm_det_integralGLSubgroup hs⟩
def orb (i : ParabolicClassIndex w a b) : Set (UnipotentQuotient w a b) :=
  Set.range fun r : ↥(LeviMaximalCompact₄ w a b ⊓ CompactCentraliserProduct i.1.out i.2.1.out) => sg i.2.2.out r.1
theorem fib_eq {A B : (Fv E w)[X]} (D : Hy A B a b) {i : ParabolicClassIndex w a b} (hi : i ∈ sI A B) :
    {i' | i' ∈ sI A B ∧ ParabolicIndexToClass i' = ParabolicIndexToClass i} = (fun q : UnipotentQuotient w a b => ((i.1, i.2.1, q) : ParabolicClassIndex w a b)) '' orb i := by
  obtain ⟨c₁, c₂, q⟩ := i
  obtain ⟨h1, h2⟩ := hi
  simp only at h1 h2
  have sA : A.Separable := D.sep.of_mul_left
  have sB : B.Separable := D.sep.of_mul_right
  ext ⟨c₁', c₂', q'⟩
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1', h2'⟩, e⟩
    simp only at h1' h2'
    obtain ⟨k, hk, e'⟩ := cl_eq.1 e.symm
    obtain ⟨s, t, hs, ht, cs, ct, hi⟩ := exists_intertwiners_of_gg_eq_conj (by rw [h1', h2]; exact D.r1) (by rw [h2', h1]; exact D.r2) hk e'
    have ex : cl c₁.out = cl c₁'.out := cl_eq.2 ⟨s, hs, by rw [cs]; group⟩
    have ey : cl c₂.out = cl c₂'.out := cl_eq.2 ⟨t, ht, by rw [ct]; group⟩
    rw [cl_out, cl_out] at ex ey
    subst ex ey
    have s1 : s ∈ T0s c₁.out := mem_T0s_of_commute D.hT (h1 ▸ sA) hs cs
    have s2 : t ∈ T0s c₂.out := mem_T0s_of_commute D.hT (h2 ▸ sB) ht ct
    refine ⟨q', ⟨⟨(s, t), ⟨hs, ht⟩, s1, s2⟩, ?_⟩, rfl, rfl, rfl⟩
    show sg q.out (s, t) = q'
    have hq : (QuotientAddGroup.mk q'.out : UnipotentQuotient w a b) = q' := QuotientAddGroup.out_eq' q'
    conv_rhs => rw [← hq]
    refine QuotientAddGroup.eq.2 ?_
    show IsIntegralMatrix₃ w (-(s.val * Matrix.of q.out * (t⁻¹).val) + Matrix.of q'.out)
    have e : (-(s.val * Matrix.of q.out * (t⁻¹).val) + Matrix.of q'.out) =
        -((s.val * Matrix.of q.out - Matrix.of q'.out * t.val) * (t⁻¹).val) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (Matrix.of q'.out), Units.mul_inv, Matrix.mul_one]; abel
    rw [e]
    exact (hi.mul (SymplecticTransfer.mem_integralGLSubgroup.1 ht).2).neg
  · rintro ⟨q'', ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, s1, s2⟩, rfl⟩, rfl, rfl, rfl⟩
    refine ⟨⟨h1, h2⟩, Eq.symm ?_⟩
    have c1 := ((D.hT _ _ (h1 ▸ sA) _).1 s1).1
    have c2 := ((D.hT _ _ (h2 ▸ sB) _).1 s2).1
    refine cl_gg_eq_of_integral hs ht c1 c2 ?_
    let v : Fin a → Fin b → Fv E w := (s.val * Matrix.of q.out * (t⁻¹).val : Matrix (Fin a) (Fin b) (Fv E w))
    have h : -((sg q.out (s, t)).out) + v ∈ V0 w a b := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    have h' := (V0 w a b).neg_mem h
    rw [neg_add, neg_neg, ← sub_eq_add_neg] at h'
    exact h'
def wt (i : ParabolicClassIndex w a b) : ℂ := ((Kw w a).relIndex (T0s i.1.out) : ℂ) * ((Kw w b).relIndex (T0s i.2.1.out) : ℂ)
def gi (i : ParabolicClassIndex w a b) : GLv (Fin (a + b)) w := gg i.1.out i.2.1.out i.2.2.out
theorem splitOrbitalIntegral_mul_eq_finsum {A B : (Fv E w)[X]} (D : Hy A B a b) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsCompactConjugationInvariant f)
    (hfin : {c | c ∈ (sP (a + b) (A * B) : Set (CompactConjugacyClasses w (a + b))) ∧ f c.out ≠ 0}.Finite) :
    {i | i ∈ (sI A B : Set (ParabolicClassIndex w a b)) ∧ f (gi i) ≠ 0}.Finite ∧ SplitOrbitalIntegral (A * B) f = ∑ᶠ i ∈ (sI A B : Set (ParabolicClassIndex w a b)), wt i * f (gi i) := by
  have hout : ∀ i : ParabolicClassIndex w a b, ∃ k ∈ Kw w (a + b), gi i = k * (ParabolicIndexToClass i).out * k⁻¹ := fun i => out_rel (gi i)
  have hfo : ∀ i : ParabolicClassIndex w a b, f (ParabolicIndexToClass i).out = f (gi i) := fun i => by
    obtain ⟨k, hk, e⟩ := hout i
    rw [e, hf.2 k hk]
  have ho : ∀ i ∈ (sI A B : Set (ParabolicClassIndex w a b)), (orb i).ncard * ((Kw w a).relIndex (T0s i.1.out) * (Kw w b).relIndex (T0s i.2.1.out)) =
      (Kw w (a + b)).relIndex (T0s (ParabolicIndexToClass i).out) := fun i hi => by
    obtain ⟨k, hk, e⟩ := hout i
    have hs : (ParabolicIndexToClass i).out.val.charpoly.Separable := by rw [Ph_mem_sP hi |> show _ from id]; exact D.sep
    rw [← idx_conj D.hT hk hs, ← e]
    exact orbit_idx D.hT _ _ _ (by rw [hi.1, hi.2]; exact D.sep) (by rw [hi.1, hi.2]; exact D.r1) (by rw [hi.1, hi.2]; exact D.r2)
  have hof : ∀ i ∈ (sI A B : Set (ParabolicClassIndex w a b)), (orb i).Finite := fun i hi => by
    apply Set.finite_of_ncard_ne_zero
    intro h0
    have hs : (ParabolicIndexToClass i).out.val.charpoly.Separable := by rw [Ph_mem_sP hi |> show _ from id]; exact D.sep
    have := ho i hi
    rw [h0, zero_mul] at this
    exact D.hI _ _ hs this.symm
  have surj : ∀ j ∈ (sP (a + b) (A * B) : Set (CompactConjugacyClasses w (a + b))), ∃ i ∈ (sI A B : Set (ParabolicClassIndex w a b)), ParabolicIndexToClass i = j := fun j hj => by
    obtain ⟨i, hi, e⟩ := exists_parabolicClassIndex_eq_class D (g := j.out) hj
    exact ⟨i, hi, e.trans (cl_out j)⟩
  have key := sum_fib (ParabolicIndexToClass : ParabolicClassIndex w a b → _) (sI A B) (sP (a + b) (A * B)) wt
    (fun c => ((Kw w (a + b)).relIndex (T0s c.out) : ℂ)) (fun c => f c.out) (fun i hi => Ph_mem_sP hi) hfin
    (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := surj j hj
      rw [fib_eq D hi]
      exact (hof i hi).image _)
    (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := surj j hj
      rw [fib_eq D hi, finsum_mem_image (fun q _ q' _ e => by simpa using e)]
      have : ∀ q : UnipotentQuotient w a b, wt ((i.1, i.2.1, q) : ParabolicClassIndex w a b) = wt i := fun q => rfl
      simp only [this]
      rw [finsum_mem_eq_finite_toFinset_sum _ (hof i hi), Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ (hof i hi), ← ho i hi]
      simp [wt, mul_comm])
  simp only [hfo] at key
  exact key
end UnitaryTraceFormula.ParabolicDescentClasses
end
end
section
open Polynomial Matrix MeasureTheory Function
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
noncomputable section
namespace UnitaryTraceFormula.ParabolicDescentClasses
theorem fin_scale {X : Type} (u v : X → ℂ) (r c : ℂ) (h : ∀ x, r * u x = c * v x) :
    r * ∑ᶠ x, u x = c * ∑ᶠ x, v x := by
  rw [mul_finsum, mul_finsum]
  exact finsum_congr h
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
def eV (w : Pl E) (a b : ℕ) : (Fin a → Fin b → Fv E w) ≃ₗ[Fv E w] (Fin (a * b) → Fv E w) :=
  (LinearEquiv.curry (Fv E w) (Fv E w) (Fin a) (Fin b)).symm ≪≫ₗ LinearEquiv.funCongrLeft (Fv E w) (Fv E w) finProdFinEquiv.symm
theorem eV_cont : Continuous (eV w a b) :=
  continuous_pi fun i => (continuous_apply (finProdFinEquiv.symm i).2).comp (continuous_apply (finProdFinEquiv.symm i).1)
theorem eV_cont' : Continuous (eV w a b).symm :=
  continuous_pi fun i => continuous_pi fun j => continuous_apply (finProdFinEquiv (i, j))
theorem flat_eq (x : GLv (Fin a) w) (y : GLv (Fin b) w) (r0 : x.val.charpoly.resultant y.val.charpoly a b ≠ 0)
    (f : GLv (Fin (a + b)) w → ℂ) (hinv : ∀ u, ∀ d ∈ V0 w a b, f (gg x y (u + d)) = f (gg x y u))
    (hfin : {q : UnipotentQuotient w a b | f (gg x y q.out) ≠ 0}.Finite) :
    flat f x y = ((‖x.val.charpoly.resultant y.val.charpoly a b‖ : ℝ) : ℂ) * ∑ᶠ q : UnipotentQuotient w a b, f (gg x y q.out) := by
  letI : MeasurableSpace (Fin a → Fin b → Fv E w) := borel _
  have : BorelSpace (Fin a → Fin b → Fv E w) := ⟨rfl⟩
  have hb : {n : Fin a → Fin b → Fv E w | ‖n‖ ≤ 1} = (V0 w a b : Set _) := by
    ext n
    show ‖n‖ ≤ 1 ↔ ∀ i j, ‖n i j‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact forall_congr' fun i => pi_norm_le_iff_of_nonneg zero_le_one
  have hball : {n : Fin a → Fin b → Fv E w | ‖n‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext n; simp
  have hO : IsOpen (V0 w a b : Set (Fin a → Fin b → Fv E w)) := by
    rw [← hb, hball]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hc : IsCompact {n : Fin a → Fin b → Fv E w | ‖n‖ ≤ 1} := by
    rw [hball]; exact isCompact_closedBall _ _
  obtain ⟨hH, hm⟩ := SymplecticTransfer.normalizedAddHaar_spec hc le_rfl (by
    rw [hb, hO.interior_eq]; exact ⟨0, (V0 w a b).zero_mem⟩)
  show ∫ n, f (UnitaryTraceFormula.blk x y n) ∂(SymplecticTransfer.normalizedAddHaar _ {n | ‖n‖ ≤ 1}) = _
  rw [hb] at hm hH ⊢
  have h0 : LinearMap.det (SylvesterOperator₂ x.val y.val) ≠ 0 := by rwa [det_sylvesterOperator]
  let L := LinearMap.equivOfDetNeZero _ h0
  have hL : L.toLinearMap = SylvesterOperator₂ x.val y.val := by ext; rfl
  have hψ : ∀ u, f (UnitaryTraceFormula.blk x y (L u)) = f (gg x y u) := fun u => by
    rw [blk_eq]; rfl
  rw [int_lin (eV w a b) eV_cont eV_cont' _ L (fun n => f (UnitaryTraceFormula.blk x y n)), hL, det_sylvesterOperator]
  simp only [hψ]
  rw [int_coset _ (V0 w a b) hO hm _ hinv hfin]
theorem desc_loc {A B : (Fv E w)[X]} (D : Hy A B a b) {f : GLv (Fin (a + b)) w → ℂ} (hf : IsCompactConjugationInvariant f)
    (hfin : {c | c ∈ (sP (a + b) (A * B) : Set (CompactConjugacyClasses w (a + b))) ∧ f c.out ≠ 0}.Finite) :
    SplitOrbitalIntegral (A * B) f = ((‖A.resultant B a b‖⁻¹ : ℝ) : ℂ) * SplitOrbitalIntegral A fun x => SplitOrbitalIntegral B fun y => flat f x y := by
  classical
  obtain ⟨hS, hOS⟩ := splitOrbitalIntegral_mul_eq_finsum D hf hfin
  set c : ℂ := ((‖A.resultant B a b‖ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact_mod_cast norm_ne_zero_iff.2 D.r1
  let G : ParabolicClassIndex w a b → ℂ := (sI A B : Set (ParabolicClassIndex w a b)).indicator fun i => wt i * f (gi i)
  have hG : (support G).Finite := hS.subset fun i hi => by
    have hm : i ∈ (sI A B : Set (ParabolicClassIndex w a b)) := by
      by_contra h; exact hi (Set.indicator_of_notMem h _)
    refine ⟨hm, fun h0 => hi ?_⟩
    show (sI A B : Set (ParabolicClassIndex w a b)).indicator _ i = 0
    rw [Set.indicator_of_mem hm, h0, mul_zero]
  let D1 : CompactConjugacyClasses w a → ℂ := fun c₁ => if c₁.out.val.charpoly = A then ((Kw w a).relIndex (T0s c₁.out) : ℂ) else 0
  let D2 : CompactConjugacyClasses w b → ℂ := fun c₂ => if c₂.out.val.charpoly = B then ((Kw w b).relIndex (T0s c₂.out) : ℂ) else 0
  let g2 : CompactConjugacyClasses w a → CompactConjugacyClasses w b → ℂ := fun c₁ c₂ => ∑ᶠ q, G (c₁, c₂, q)
  have claim : ∀ c₁ c₂, D1 c₁ * (D2 c₂ * flat f c₁.out c₂.out) = c * g2 c₁ c₂ := by
    intro c₁ c₂
    by_cases h : c₁.out.val.charpoly = A ∧ c₂.out.val.charpoly = B
    · obtain ⟨h1, h2⟩ := h
      have hm : ∀ q : UnipotentQuotient w a b, ((c₁, c₂, q) : ParabolicClassIndex w a b) ∈ (sI A B : Set (ParabolicClassIndex w a b)) := fun q => ⟨h1, h2⟩
      have hq : {q : UnipotentQuotient w a b | f (gg c₁.out c₂.out q.out) ≠ 0}.Finite :=
        (hS.preimage (f := fun q : UnipotentQuotient w a b => ((c₁, c₂, q) : ParabolicClassIndex w a b)) (fun q _ q' _ e => by simpa using e)).subset
          fun q hq => ⟨hm q, hq⟩
      have e1 := flat_eq c₁.out c₂.out (by rw [h1, h2]; exact D.r1) f (fun u d hd => by
        obtain ⟨k, hk, e⟩ := exists_gg_eq_conj (x := c₁.out) (y := c₂.out) (s := 1) (t := 1) (u := u) (u' := u + d) (one_mem _) (one_mem _)
          (Commute.one_left _) (Commute.one_left _) (by
            have : (Matrix.of (u + d) - (1 : GLv (Fin a) w).val * Matrix.of u * ((1 : GLv (Fin b) w)⁻¹).val) = Matrix.of d := by
              simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
              exact add_sub_cancel_left _ _
            rw [this]; exact hd)
        rw [e, hf.2 k hk]) hq
      rw [h1, h2] at e1
      have e2 : g2 c₁ c₂ = ((Kw w a).relIndex (T0s c₁.out) : ℂ) * ((Kw w b).relIndex (T0s c₂.out) : ℂ) *
          ∑ᶠ q : UnipotentQuotient w a b, f (gg c₁.out c₂.out q.out) := by
        rw [mul_finsum]
        exact finsum_congr fun q => Set.indicator_of_mem (hm q) _
      simp only [D1, D2, if_pos h1, if_pos h2]
      rw [e1, e2, ← hc]; ring
    · have hz : g2 c₁ c₂ = 0 := finsum_eq_zero_of_forall_eq_zero fun q =>
        Set.indicator_of_notMem (show ((c₁, c₂, q) : ParabolicClassIndex w a b) ∉ (sI A B : Set (ParabolicClassIndex w a b)) from fun hm => h hm) _
      have hd : D1 c₁ * D2 c₂ = 0 := by
        by_cases h1 : c₁.out.val.charpoly = A
        · have h2 : ¬ c₂.out.val.charpoly = B := fun h2 => h ⟨h1, h2⟩
          simp [D2, if_neg h2]
        · simp [D1, if_neg h1]
      rw [hz, mul_zero, ← mul_assoc, hd, zero_mul]
  have eY : ∀ c₁ : CompactConjugacyClasses w a, (SplitOrbitalIntegral B fun y => flat f c₁.out y) = ∑ᶠ c₂, D2 c₂ * flat f c₁.out c₂.out := fun c₁ => by
    rw [SplitOrbitalIntegral, finsum_mem_def]
    refine finsum_congr fun c₂ => ?_
    by_cases h2 : c₂.out.val.charpoly = B
    · rw [Set.indicator_of_mem (show c₂ ∈ {c : CompactConjugacyClasses w b | c.out.val.charpoly = B} from h2)]; simp [D2, if_pos h2]
    · rw [Set.indicator_of_notMem (show c₂ ∉ {c : CompactConjugacyClasses w b | c.out.val.charpoly = B} from h2)]; simp [D2, if_neg h2]
  have eX : (SplitOrbitalIntegral A fun x => SplitOrbitalIntegral B fun y => flat f x y) = ∑ᶠ c₁, D1 c₁ * SplitOrbitalIntegral B fun y => flat f c₁.out y := by
    rw [SplitOrbitalIntegral, finsum_mem_def]
    refine finsum_congr fun c₁ => ?_
    by_cases h1 : c₁.out.val.charpoly = A
    · rw [Set.indicator_of_mem (show c₁ ∈ {c : CompactConjugacyClasses w a | c.out.val.charpoly = A} from h1)]; simp [D1, if_pos h1]
    · rw [Set.indicator_of_notMem (show c₁ ∉ {c : CompactConjugacyClasses w a | c.out.val.charpoly = A} from h1)]; simp [D1, if_neg h1]
  have eZ : ∀ c₁, D1 c₁ * (SplitOrbitalIntegral B fun y => flat f c₁.out y) = c * ∑ᶠ c₂, g2 c₁ c₂ := fun c₁ => by
    rw [eY]; exact fin_scale _ _ _ _ (claim c₁)
  have eT : (SplitOrbitalIntegral A fun x => SplitOrbitalIntegral B fun y => flat f x y) = c * ∑ᶠ c₁, ∑ᶠ c₂, g2 c₁ c₂ := by
    rw [eX, ← one_mul (∑ᶠ c₁, _)]
    exact fin_scale _ _ _ _ fun c₁ => by rw [one_mul]; exact eZ c₁
  have eG : ∑ᶠ i, G i = ∑ᶠ c₁, ∑ᶠ c₂, g2 c₁ c₂ := by
    rw [finsum_curry _ hG]
    refine finsum_congr fun c₁ => ?_
    refine finsum_curry _ ?_
    exact hG.preimage (f := fun p : CompactConjugacyClasses w b × UnipotentQuotient w a b => ((c₁, p) : ParabolicClassIndex w a b)) (fun p _ p' _ e => by simpa using e)
  rw [hOS, finsum_mem_def, eT]
  have eG' : ∑ᶠ i, (sI A B : Set (ParabolicClassIndex w a b)).indicator (fun i => wt i * f (gi i)) i = ∑ᶠ i, G i := rfl
  rw [eG', eG, Complex.ofReal_inv, ← hc, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
end UnitaryTraceFormula.ParabolicDescentClasses
namespace UnitaryTraceFormula
theorem desc : ParabolicDescent₂ := by
  intro h0 E _ _ w a b A B f mA mB dA dB sep c0 hf
  have H := h0 E w
  have hT : ParabolicDescentClasses.CompactCentraliserCharacterisation w := fun N γ hs t => (((H N).2.2.2.2.2.2.2.1) γ hs).2.2 t
  have hI : ∀ (N : ℕ) (γ : GLv (Fin N) w), γ.val.charpoly.Separable → (Kw w N).relIndex (T0s γ) ≠ 0 :=
    fun N γ hs => (((H N).2.2.2.2.2.2.2.1) γ hs).1
  have hco : IsCoprime A B := Polynomial.Separable.isCoprime sep
  have r1 : A.resultant B a b ≠ 0 := by
    subst dA dB
    intro h; exact (resultant_eq_zero_iff.1 h).2 hco
  have r2 : B.resultant A b a ≠ 0 := by
    subst dA dB
    intro h; exact (resultant_eq_zero_iff.1 h).2 hco.symm
  rw [Polynomial.mul_coeff_zero] at c0
  have D : ParabolicDescentClasses.Hy A B a b := ⟨hT, hI, sep, r1, r2, mA, mB, dA, dB, left_ne_zero_of_mul c0, right_ne_zero_of_mul c0⟩
  refine ParabolicDescentClasses.desc_loc D hf ?_
  refine ((H (a + b)).2.2.2.2.2.2.2.2.1 (A * B) (tsupport f) sep hf.1.2).subset fun c hc => ?_
  exact ⟨hc.1, c.out, subset_tsupport _ hc.2, Quotient.out_eq c⟩
end UnitaryTraceFormula
end
end
