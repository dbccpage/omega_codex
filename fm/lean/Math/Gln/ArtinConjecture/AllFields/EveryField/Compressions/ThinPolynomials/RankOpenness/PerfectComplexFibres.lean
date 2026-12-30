import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOpenness.ZariskiSpreading
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.UniformRank
namespace ArtinAllFields.EF.Rat.ThinPolynomials.RankOpenness
open CategoryTheory ParallelLoci.RegularCompressions HomologicalComplex
open ArtinAllFields.OperatorCalculus (tens RankAt Htpy)
open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand
open RankInduction₂ (Vec)
variable {A K : Type} [CommRing A] [Field K] {Y : ArtinAllFields.OperatorCalculus.Cx A} {Z Z₁ Z₃ : ArtinAllFields.OperatorCalculus.Cx K} {i j : ℤ} {r : ℕ} {u : A} {φ : A →+* K} {Ω ι : Type*}

def Low (f : Z ⟶ Z) (i : ℤ) (r : ℕ) : Prop := ∃ s : Z.X i →ₗ[K] Fin r → K, ∀ y c, Cls Z y c → s y = 0 → H f i c = 0

theorem low_zero {f : Z ⟶ Z} (h : homologyMap f i = 0) : Low f i 0 := ⟨0, by simp [H, h]⟩

theorem low_rank {f : Z ⟶ Z} (h : RankAt (.id K) f i r) : Low f i r := by
  obtain ⟨s, t, m⟩ := rank_iff.1 h
  obtain ⟨α, β, e⟩ := mem_triv.1 m
  refine ⟨.pi s, fun y c k z => (k.map f).unique (cls_d Z i (α y)) ?_⟩
  rw [show (f.f i).hom = _ from eq_add_of_sub_eq e]
  simp [k.d, show ∀ k, s k y = 0 from congrFun z]

theorem vec_first {a : Ω → (Z₁ ⟶ Z₁)} {b : Ω → (Z ⟶ Z)} {d : Ω → (Z₃ ⟶ Z₃)} (t : RankInduction₂.InductionComplexes.Tri a b d) (g : ι →₀ A) (U : ι → Ω)
    (z : RankAt (.id K) (g.sum fun T c => φ c • d (U T)) j 0) {e : Ω →₀ K} {val : Ω → K}
    (h : ∃ c : Vec Z j, c.IsProj (Finsupp.linearCombination K b e) ∧ ∀ T, c.val (b T) = val T) (ne : (g.sum fun T c => φ c * val (U T)) ≠ 0) :
    ∃ c : Vec Z₁ j, ∀ T, c.val (a T) = val T := by
  obtain ⟨c, pr, va⟩ := h
  obtain ⟨f, f', cm, ex⟩ := t
  have ht {Z Z' : ArtinAllFields.OperatorCalculus.Cx K} {f : Z ⟶ Z'} {a b} (h : Htpy (a ≫ f) (f ≫ b)) (y) : H f j (H a j y) = H b j (H f j y) := by
    rw [← H_comp, ← H_comp, H, h.some.homologyMap_eq, H]
  let su {Z : ArtinAllFields.OperatorCalculus.Cx K} (y) := AddMonoidHom.mk' (fun f : Z ⟶ Z => H f j y) fun _ _ => by simp [H]
  have s₁ {Z : ArtinAllFields.OperatorCalculus.Cx K} (a : Ω → (Z ⟶ Z)) (s y) : H (∑ T ∈ s, a T) j y = ∑ T ∈ s, H (a T) j y := map_sum (su y) a s
  have s₂ {Z : ArtinAllFields.OperatorCalculus.Cx K} (a : ι → (Z ⟶ Z)) (s y) : H (∑ T ∈ s, a T) j y = ∑ T ∈ s, H (a T) j y := map_sum (su y) a s
  obtain ⟨-, -, ex, -⟩ := ex j
  obtain ⟨h, v⟩ := cls_of_d c.cyc
  obtain ⟨y, (eq : H f j y = _)⟩ := (ex (H (g.sum fun T c => φ c • b (U T)) j h)).1 <| by
    have : H (g.sum fun T c => φ c • d (U T)) j (H f' j h) = 0 := by simp [H, ArtinAllFields.OperatorCalculus.Mod.homologyMap_null z]
    change H f' j _ = 0
    simpa only [Finsupp.sum, s₂, map_sum, H_smul, map_smul, ht (cm _).2] using this
  replace ne : RankInduction₂.ThetaCoefficients.matrixCoeffLinearMap c (g.sum fun T c => φ c • b (U T)) ≠ 0 := by simpa only [map_finsuppSum, map_smul, RankInduction₂.ThetaCoefficients.matrixCoeffLinearMap_apply, va, smul_eq_mul] using ne
  obtain ⟨y, rfl⟩ := ((LinearMap.range (H f j)).smul_mem_iff (x := h) ne).1 ⟨H (Finsupp.linearCombination K a e) j y, .trans (by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, s₁, map_sum, H_smul, map_smul, ht (cm _).1, eq]) (proj_H pr v (v.map (g.sum fun T c => φ c • b (U T))))⟩
  obtain ⟨w, m⟩ := exists_cls y
  exact ⟨⟨w, _, m.d _, RankInduction₂.InductionComplexes.cocyc c f, (form_eq c (m.map f) v).trans c.one⟩, fun T => (form_eq c (ht (cm T).1 y ▸ (m.map (a T)).map f) (v.map (b T))).trans (va T)⟩

variable [Ring Ω] {ρ : Ω →+* End Y} {op : Ω → (Z ⟶ Z)} {P : Subring Ω}
variable (ρ φ op) in
def Fib : Prop := ∃ e : (tens φ).cx.obj Y ≅ Z, ∀ T, (tens φ).cx.map (ρ T) ≫ e.hom = e.hom ≫ op T

variable (ρ P) in
noncomputable def rep : MonoidAlgebra A P →ₐ[A] End Y := MonoidAlgebra.lift A _ _ (ρ.comp P.subtype).toMonoidHom
theorem rep_apply (g) : rep ρ P g = ∑ T ∈ g.coeff.support, g.coeff T • ρ T.1 := MonoidAlgebra.lift_apply _ g

namespace Fib
variable (F : Fib φ ρ op)
include F

theorem sum (s : Finset ι) (a : ι → A) (U : ι → Ω) : ∃ e : (tens φ).cx.obj Y ≅ Z,
    (tens φ).cx.map (∑ T ∈ s, a T • ρ (U T) : End Y) ≫ e.hom = e.hom ≫ ∑ T ∈ s, φ (a T) • op (U T) := F.imp fun e k => by
  obtain ⟨L, h⟩ := exists_lin Y φ
  simp only [h] at k
  simp only [h, map_sum, map_smulₛₗ, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, k]

theorem up {g} (h : RankAt φ (rep ρ P g : End Y) i r) : RankAt (.id K) (g.coeff.sum fun T a => φ a • op T.1) i r := by
  obtain ⟨e, k⟩ := F.sum g.coeff.support g.coeff (·.1)
  have := (((tens φ).rankAt (x := .id K) h).postcomp e.hom).precomp e.inv
  rwa [rep_apply, k, e.inv_hom_id_assoc] at this

theorem coef {v : Ω → K} (h : ∃ c : Vec Z j, ∀ T, c.val (op T) = v T) :
    ∃ L : End Y →ₛₗ[φ] K, (∀ T, L (ρ T) = v T) ∧ L 1 = 1 ∧ ∀ f : End Y, RankAt φ f j 0 → L f = 0 := by
  obtain ⟨⟨e, k⟩, c, va⟩ := And.intro F h
  obtain ⟨c', h⟩ := RankInduction₂.InductionComplexes.vec_iso c e.symm
  exact ⟨RankInduction₂.Purity₃.FlatPurity.coef c', fun T => (h _ _ (CommSq.mk (k T)).vert_inv.w).1.trans (va T), RankInduction₂.Purity₃.FlatPurity.coef_one _, fun _ => RankInduction₂.Purity₃.FlatPurity.coef_null _⟩

theorem null {v : Ω → K} (h : ∃ c : Vec Z j, ∀ T, c.val (op T) = v T) {g} (z : RankAt (.id A) (rep ρ P g : End Y) j 0) : (g.coeff.sum fun T a => φ a * v T.1) = 0 := by
  obtain ⟨L, va, -, k⟩ := F.coef h
  simpa only [rep_apply, map_sum, map_smulₛₗ, va, Finsupp.sum, smul_eq_mul] using k _ (RankInduction₂.Purity₃.FlatPurity.of_id z)

variable (pf : Sh.Perf u Y) (hu : φ u ≠ 0)
include pf hu

theorem down (s : Finset ι) (a : ι → A) (U : ι → Ω) (h : Low (∑ T ∈ s, φ (a T) • op (U T)) i r) : ∃ n : ℕ, RankAt φ ((∑ T ∈ s, a T • ρ (U T)) ^ n : End Y) i r := by
  obtain ⟨e, k⟩ := F.sum s a U
  generalize ∑ T ∈ s, a T • ρ (U T) = w at k
  obtain ⟨σ, h⟩ := h
  obtain ⟨_, B⟩ := pf
  obtain ⟨r', ⟨n, rk⟩, c, inj⟩ := exists_classes (z := w) (ArtinAllFields.OperatorCalculus.riesz_of_rank fun i => ⟨0, _, rank_at B hu.isUnit _ i⟩) (tens φ) i
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (Z.homologyπ i).hom (H e.hom i ∘ₗ c) ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  have := LinearMap.finrank_le_finrank_of_injective (f := σ ∘ₗ (Z.iCycles i).hom ∘ₗ l) <| (injective_iff_map_eq_zero _).2 fun y z => inj 1 y <| by
    rw [pow_one, CoefficientHomologyMap, e.eq_comp_inv.2 k, H_comp, H_comp, h _ (H e.hom i (c y)) ⟨l y, rfl, LinearMap.congr_fun hl y⟩ z, map_zero]
  exact ⟨n, rk.mono (by simpa using this)⟩

theorem down_rep (c : A) {g : MonoidAlgebra A P} (h : Low (g.coeff.sum fun (T : P) a => φ a • op T.1) i r) : ∃ n : ℕ, RankAt φ (rep ρ P (c • (g : MonoidAlgebra A P)) ^ n : End Y) i r :=
  (F.down pf hu g.coeff.support g.coeff (·.1) h).imp fun n h => by rw [map_smul, smul_pow, rep_apply]; exact h.smul (c ^ n)

theorem down_single (c : A) {f : P} (h : homologyMap (op f.1) i = 0) : ∃ n : ℕ, RankAt φ (rep ρ P (c • .single f 1) ^ n : End Y) i 0 :=
  F.down_rep pf hu c (by simpa using low_zero h)

theorem line (fr : ∀ y, ∃ a c, φ c ≠ 0 ∧ φ c * y = φ a) {e : Ω →₀ K} (τ : Ω → A) (one : ∑ U ∈ e.support, e U * φ (τ U) = 1) {c : Vec Z j}
    (pr : c.IsProj (Finsupp.linearCombination K op e)) : ∃ u, φ u ≠ 0 ∧ ∀ T, ∃ a, ∀ {k : Type} [Field k] {y : A →+* k} {Z : ArtinAllFields.OperatorCalculus.Cx k} {op : Ω → (Z ⟶ Z)} (v : Ω → k),
      RingHom.ker φ ≤ RingHom.ker y → Fib y ρ op → (∃ c : Vec Z j, ∀ T, c.val (op T) = v T) → (∀ U ∈ e.support, ∀ T, v (T * U) = y (τ U) * v T) →
        (∀ U ∈ e.support, ∀ T, v (U * T) = y (τ U) * v T) → y u * v T = y a := by
  classical
  obtain ⟨d, a, nd, ha⟩ : ∃ (d : A) (a : Ω → A), φ d ≠ 0 ∧ ∀ U ∈ e.support, φ (a U) = φ d * e U := by
    choose a c ne k using fun U => fr (e U)
    exact ⟨∏ U ∈ e.support, c U, fun U => (∏ U ∈ e.support.erase U, c U) * a U, by simp [Finset.prod_eq_zero_iff, ne], fun U m => by
      rw [← Finset.prod_erase_mul _ _ m, map_mul, map_mul, ← k, mul_assoc]⟩
  obtain ⟨n, rk⟩ := F.down pf hu e.support a (fun U => U) <| low_rank <| ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq ((RankInduction₂.Purity₃.FlatPurity.rank_proj (c := c) (u := 1) (by rw [one_smul]; exact pr)).2.smul (φ d)) <| by
    simp +contextual only [one_smul, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, ha, mul_smul]
  set E : End Y := ∑ U ∈ e.support, a U • ρ U with hE
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ U ∈ e.support, a U * τ U := ⟨_, rfl⟩
  have nt : φ t = φ d := by simp +contextual only [ht, map_sum, map_mul, ha, mul_assoc, ← Finset.mul_sum, one, mul_one]
  clear_value E
  obtain ⟨h, un, md⟩ := ArtinAllFields.OperatorCalculus.RieszCalculus.rankAt_iff.1 rk
  refine ⟨(h * t ^ n) ^ 2, by simp [nt, nd, un.ne_zero], fun T => ?_⟩
  obtain ⟨b, z⟩ := md.sandwich (ρ T)
  refine ⟨-(b * h * t ^ n), fun {k _ y _ _} v le F' has ri li => ?_⟩
  obtain ⟨L, va, l1, nu⟩ := F'.coef has
  let B := Algebra.adjoin A (MonoidHom.mrange ρ : Set (End Y))
  have mρ (T) : ρ T ∈ B := Algebra.subset_adjoin ⟨T, rfl⟩
  have mE : E ∈ B := hE ▸ sum_mem fun U _ => B.smul_mem (mρ U) _
  have k₁ {f} (m : f ∈ B) : L (f * E) = y t * L f ∧ L (E * f) = y t * L f := by
    replace m := (Algebra.adjoin_eq_span A _).le m
    rw [Submonoid.closure_eq] at m
    induction m using Submodule.span_induction with
    | mem f m =>
      obtain ⟨T, rfl⟩ := m
      simp +contextual only [hE, ht, Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smulₛₗ, ← ρ.map_mul, va, ri, li, y.map_mul, smul_eq_mul, mul_assoc, and_self]
    | zero => simp only [zero_mul, mul_zero, map_zero, and_self]
    | add _ _ _ _ a b => simp only [add_mul, mul_add, map_add, a, b, and_self]
    | smul _ _ _ a => simp only [mul_smul_comm, smul_mul_assoc, map_smulₛₗ, a, smul_eq_mul, mul_left_comm, and_self]
  have k₂ {f} (m : f ∈ B) (n : ℕ) : L (f * E ^ n) = y t ^ n * L f ∧ L (E ^ n * f) = y t ^ n * L f := by
    induction n with
    | zero => simp only [pow_zero, one_mul, mul_one, and_self]
    | succ n i => exact ⟨by rw [pow_succ, ← mul_assoc, (k₁ (B.mul_mem m (B.pow_mem mE n))).1, i.1]; ring, by rw [pow_succ', mul_assoc, (k₁ (B.mul_mem (B.pow_mem mE n) m)).2, i.2]; ring⟩
  have := nu (h • E ^ n * ρ T * h • E ^ n + b • h • E ^ n) (z.le le).rankAt
  have o := (k₂ B.one_mem n).1
  rw [one_mul, l1] at o
  simp only [map_add, mul_smul_comm, smul_mul_assoc, map_smulₛₗ, (k₂ (B.mul_mem (B.pow_mem mE n) (mρ T)) n).1, (k₂ (mρ T) n).2, va, o, smul_eq_mul] at this
  simp only [map_neg, map_mul, map_pow]
  linear_combination this
end Fib

end ArtinAllFields.EF.Rat.ThinPolynomials.RankOpenness
