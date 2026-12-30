import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystemExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.GL3Pieri
import Gln.Functoriality.SmallRank.Statements.Ramanujan.ExactLifts
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.SymmetricPowers
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
def sm (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a + ·)
def ExactCalculus (K : Type) [Field K] [NumberField K] : Prop :=
  (∀ A B : UC K, RamanujanSelberg.IsTemperedAlmostEverywhere₄ A → RamanujanSelberg.IsTemperedAlmostEverywhere₄ B → ∃ S : Multiset (UC K), (∀ v, sph A v → sph B v → (∀ D ∈ S, sph D v) ∧
    S.bind (sat · v) = tn (sat A v) (sat B v)) ∧ ∀ τ, S.bind (inf · τ) = sm (inf A τ) (inf B τ)) ∧
  (∀ A : UC K, (∃ B : UC K, (∀ v, sph A v → sph B v ∧ sat B v = (sat A v).map (·⁻¹)) ∧ ∀ τ, inf B τ = (inf A τ).map (-·)) ∧
    ∃ B : UC K, (∀ v, sph A v → sph B v ∧ sat B v = {(sat A v).prod}) ∧ ∀ τ, inf B τ = {(inf A τ).sum}) ∧
  (∃ o : UC K, (∀ v, sph o v ∧ sat o v = {1}) ∧ ∀ τ, inf o τ = {0}) ∧
  (∀ S T : Multiset (UC K), (∀ᶠ v in cofinite, S.bind (sat · v) = T.bind (sat · v)) → S = T) ∧ R3 K
def XEx : Prop := A.TensorProductExists₃ → A.Dua → Tr → TotallyRealCMModelsLowRank → TotallyRealFunctorialityTheorem → (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → TemperedCalculus k) → TemperedCalculusTransport →
  ForallTotallyRealOrCM fun F _ _ => ExactCalculus F
def PieriA : Prop := ∀ (a b : ℕ) (x y z : ℂ),
  sm {x, y, z} (gl3SchurFunctorWeights a b x y z) = gl3SchurFunctorWeights (a + 1) b x y z + (if a ≠ 0 then gl3SchurFunctorWeights (a - 1) (b + 1) x y z else 0) +
    (if b ≠ 0 then (gl3SchurFunctorWeights a (b - 1) x y z).map (x + y + z + ·) else 0) ∧
  (gl3SchurFunctorWeights a b x y z).map (-·) = (gl3SchurFunctorWeights b a x y z).map (· - (a + b : ℕ) * (x + y + z)) ∧
  gl3SchurFunctorWeights a b x y z = gl3SchurFunctorWeights a b y x z ∧ gl3SchurFunctorWeights a b x y z = gl3SchurFunctorWeights a b x z y ∧ gl3SchurFunctorWeights 0 0 x y z = {0}
def SymmetricPowerExactnessReduction : Prop := (ForallTotallyRealOrCM fun F _ _ => ExactCalculus F) → DnF → Up → RkL → SymExact
def SchurLiftExactnessReduction : Prop := (ForallTotallyRealOrCM fun F _ _ => ExactCalculus F) → DnF → Up → IsobaricSumRealization → RkL → Pieri → PieriA → LiftExact
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace SymPowerExactness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open GLTwoTrichotomy

def symmetricPowerWeights (s t : ℂ) (k : ℕ) : Multiset ℂ := (Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t

theorem symmetricPowerWeights_succ (s t : ℂ) (k : ℕ) :
    symmetricPowerWeights s t (k + 1) = (symmetricPowerWeights s t k).map (s + ·) + {((k + 1 : ℕ) : ℂ) * t} := by
  unfold symmetricPowerWeights
  rw [Multiset.range_succ (k + 1), Multiset.map_cons, Multiset.map_map,
    add_comm _ ({_} : Multiset ℂ), Multiset.singleton_add]
  congr 1
  · push_cast; ring
  · refine Multiset.map_congr rfl ?_
    intro j _
    simp only [Function.comp]
    push_cast
    ring

theorem multiset_sumset_pair (s : Multiset ℂ) (a b : ℂ) : sm s {a, b} = s.map (· + a) + s.map (· + b) := by
  have h : ∀ x : ℂ, (({a, b} : Multiset ℂ)).map (x + ·) = {x + a} + {x + b} := fun x => by
    simp [Multiset.insert_eq_cons, Multiset.singleton_add]
  simp only [sm, h, Multiset.bind_add, Multiset.bind_singleton]

theorem multiset_sumset_singleton (s : Multiset ℂ) (g : ℂ) : sm s {g} = s.map (· + g) := by
  simp [sm, Multiset.bind_singleton]

theorem cgA (s t : ℂ) (k : ℕ) :
    sm (symmetricPowerWeights s t (k + 1)) {s, t} = symmetricPowerWeights s t (k + 2) + (symmetricPowerWeights s t k).map (· + (s + t)) := by
  rw [multiset_sumset_pair, symmetricPowerWeights_succ s t (k + 1)]
  have h1 : (symmetricPowerWeights s t (k + 1)).map (· + s) = (symmetricPowerWeights s t (k + 1)).map (s + ·) :=
    Multiset.map_congr rfl (fun a _ => add_comm a s)
  have h2 : (symmetricPowerWeights s t (k + 1)).map (· + t) =
      (symmetricPowerWeights s t k).map (· + (s + t)) + {((k + 1 + 1 : ℕ) : ℂ) * t} := by
    rw [symmetricPowerWeights_succ s t k, Multiset.map_add, Multiset.map_map]
    congr 1
    · exact Multiset.map_congr rfl (fun a _ => by simp only [Function.comp]; ring)
    · simp only [Multiset.map_singleton]
      push_cast
      ring_nf
  rw [h1, h2]
  abel

theorem norm_sym {α β z : ℂ} {k : ℕ} (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) (hz : z ∈ sym α β k) : ‖z‖ = 1 := by
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hz
  simp [ha, hb]

section
variable {F : Type} [Field F] [NumberField F]

def P (π σ : UC F) (k : ℕ) : Prop := σ.1.1 = k + 1 ∧ IsTemperedAlmostEverywhere₄ σ ∧
  (∀ v α β, sph π v → sat π v = {α, β} → sph σ v ∧ sat σ v = sym α β k) ∧
  ∀ τ s t, inf π τ = {s, t} → inf σ τ = symmetricPowerWeights s t k

def ParameterCardEqRank (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ π : UC F, (∀ τ, (inf π τ).card = π.1.1) ∧ (∀ v, sph π v → (sat π v).card = π.1.1) ∧ ∀ᶠ v in cofinite, sph π v

theorem pair_sat (hR : ParameterCardEqRank F) {π : UC F} (h2 : π.1.1 = 2) {v} (hv : sph π v) : ∃ α β, sat π v = {α, β} := by
  have := ((hR π).2.1 v hv).trans h2
  obtain ⟨a, b, h⟩ := Multiset.card_eq_two.1 this
  exact ⟨a, b, h⟩

theorem pair_inf (hR : ParameterCardEqRank F) {π : UC F} (h2 : π.1.1 = 2) (τ) : ∃ s t, inf π τ = {s, t} := by
  have := ((hR π).1 τ).trans h2
  obtain ⟨a, b, h⟩ := Multiset.card_eq_two.1 this
  exact ⟨a, b, h⟩

theorem exactSymmetricPower_zero (hR : ParameterCardEqRank F) (π : UC F) (o : UC F) (ho : (∀ v, sph o v ∧ sat o v = {1}) ∧ ∀ τ, inf o τ = {0}) :
    P π o 0 := by
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hR o).1 τ
    rw [ho.2 τ] at this
    simpa using this.symm
  · refine Eventually.of_forall fun v => ⟨(ho.1 v).1, ?_⟩
    rw [(ho.1 v).2]
    simp
  · intro v α β _ _
    refine ⟨(ho.1 v).1, ?_⟩
    rw [(ho.1 v).2]
    simp [sym]
  · intro τ s t _
    rw [ho.2 τ]
    simp [symmetricPowerWeights]

theorem exactSymmetricPower_one (π : UC F) (h2 : π.1.1 = 2) (hT : IsTemperedAlmostEverywhere₄ π) : P π π 1 := by
  refine ⟨h2, hT, ?_, ?_⟩
  · intro v α β h1 h3
    refine ⟨h1, ?_⟩
    rw [h3, sym_succ α β 0]
    simp [sym, Multiset.insert_eq_cons, Multiset.singleton_add]
  · intro τ s t h3
    rw [h3, symmetricPowerWeights_succ s t 0]
    simp [symmetricPowerWeights, Multiset.insert_eq_cons, Multiset.singleton_add, add_comm]

theorem step (hX : ExactCalculus F) (hR : ParameterCardEqRank F) {π σ₀ σ₁ ρ : UC F} {k : ℕ} (h2 : π.1.1 = 2) (hT : IsTemperedAlmostEverywhere₄ π)
    (h0 : P π σ₀ k) (h1 : P π σ₁ (k + 1)) (hρ : ρ.1.1 = k + 2 + 1)
    (hae : ∀ᶠ v in cofinite, ∃ α β, sph π v ∧ sat π v = {α, β} ∧ sph ρ v ∧ sat ρ v = sym α β (k + 2)) :
    P π ρ (k + 2) := by
  obtain ⟨hten, hops, -, hsmo, -⟩ := hX
  obtain ⟨B, hB, hBi⟩ := (hops π).2
  have hBT : IsTemperedAlmostEverywhere₄ B := by
    filter_upwards [hT] with v hv
    refine ⟨(hB v hv.1).1, ?_⟩
    obtain ⟨α, β, hab⟩ := pair_sat hR h2 hv.1
    have hn := hv.2
    rw [hab] at hn
    rw [(hB v hv.1).2, hab]
    intro z hz
    have ha := hn α (by simp)
    have hb := hn β (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
      Multiset.mem_singleton] at hz
    rw [hz, norm_mul, ha, hb, one_mul]
  obtain ⟨S, hS, hSi⟩ := hten σ₁ π h1.2.1 hT
  obtain ⟨T, hTs, hTi⟩ := hten σ₀ B h0.2.1 hBT
  have key : ∀ v α β, sph π v → sat π v = {α, β} → (∀ D ∈ S, sph D v) ∧
      S.bind (sat · v) = sym α β (k + 2) + (sym α β k).map (α * β * ·) ∧
      T.bind (sat · v) = (sym α β k).map (α * β * ·) := by
    intro v α β hv hab
    obtain ⟨a1, a2⟩ := h1.2.2.1 v α β hv hab
    obtain ⟨b1, b2⟩ := h0.2.2.1 v α β hv hab
    obtain ⟨c1, c2⟩ := hB v hv
    obtain ⟨d1, d2⟩ := hS v a1 hv
    obtain ⟨-, e2⟩ := hTs v b1 c1
    refine ⟨d1, ?_, ?_⟩
    · rw [d2, a2, hab, cg]
    · rw [e2, b2, c2, hab, tn_singleton_eq_map_mul]
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
      exact Multiset.map_congr rfl (fun a _ => mul_comm _ _)
  have hST : S = ρ ::ₘ T := by
    refine hsmo _ _ ?_
    filter_upwards [hae] with v hv
    obtain ⟨α, β, a, b, c, d⟩ := hv
    obtain ⟨-, e, f⟩ := key v α β a b
    rw [Multiset.cons_bind, e, f, d]
  subst hST
  refine ⟨hρ, ?_, ?_, ?_⟩
  · filter_upwards [hT, hae] with v hv hw
    obtain ⟨α, β, a, b, c, d⟩ := hw
    refine ⟨c, ?_⟩
    have hn := hv.2
    rw [b] at hn
    rw [d]
    intro z hz
    exact norm_sym (hn α (by simp)) (hn β (by simp)) hz
  · intro v α β hv hab
    obtain ⟨d, e, f⟩ := key v α β hv hab
    refine ⟨d ρ (Multiset.mem_cons_self _ _), ?_⟩
    rw [Multiset.cons_bind, f] at e
    exact add_right_cancel e
  · intro τ s t hst
    have e := hSi τ
    rw [Multiset.cons_bind, hTi τ, h1.2.2.2 τ s t hst, hst, cgA, h0.2.2.2 τ s t hst, hBi τ, hst] at e
    have : (({s, t} : Multiset ℂ)).sum = s + t := by simp [Multiset.insert_eq_cons]
    rw [this, multiset_sumset_singleton] at e
    exact add_right_cancel e

end
end SymPowerExactness
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open SymPowerExactness

theorem symmetricPowerExactnessReduction_holds : SymmetricPowerExactnessReduction := by
  intro hX hDn hUp hRk F _ _ hF f hf2 hsc k
  have hXF : ExactCalculus F := hX F hF
  have hR : ParameterCardEqRank F := ((hRk hUp) F).1
  obtain ⟨π, hn, hsat, hinf, -, -⟩ := hDn F f
  have h2 : π.1.1 = 2 := hn.trans hf2
  have hT : IsTemperedAlmostEverywhere₄ π := by
    have h3 := (hXF.2.2.2.2 π (by omega)).1
    filter_upwards [(hR π).2.2] with v hv using h3 v hv
  obtain ⟨o, ho⟩ := hXF.2.2.1
  have all : ∀ k : ℕ, (∃ σ, P π σ k) ∧ ∃ σ, P π σ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨⟨o, exactSymmetricPower_zero hR π o ho⟩, ⟨π, exactSymmetricPower_one π h2 hT⟩⟩
    | succ k ih =>
      obtain ⟨⟨σ₀, h0⟩, ⟨σ₁, h1⟩⟩ := ih
      refine ⟨⟨σ₁, h1⟩, ?_⟩
      obtain ⟨g, hg, hae⟩ := hsc (k + 2)
      obtain ⟨ρ, hρn, hρs, -, -, -⟩ := hDn F g
      refine ⟨ρ, step hXF hR h2 hT h0 h1 (hρn.trans hg) ?_⟩
      filter_upwards [hae] with v hv
      obtain ⟨α, β, a, b⟩ := hv
      obtain ⟨c, d⟩ := hsat v _ a
      obtain ⟨e, e'⟩ := hρs v _ b
      exact ⟨α, β, c, d, e, e'⟩
  obtain ⟨⟨σ, hσ⟩, -⟩ := all k
  obtain ⟨g, hgn, hgs, hgi⟩ := hUp F σ
  refine ⟨g, hgn.trans hσ.1, ?_, ?_⟩
  · intro v α β h
    obtain ⟨a, b⟩ := hsat v _ h
    obtain ⟨c, d⟩ := hσ.2.2.1 v α β a b
    have := hgs v c
    rw [show satR σ.1.2 v = _ from d] at this
    exact this
  · intro τ s t h
    have := hgi τ
    rw [show σ.1.2.inf τ = _ from hσ.2.2.2 τ s t (hinf τ _ h)] at this
    exact this

end CyclicBaseChange
end
end
section
open Finset
noncomputable section
namespace CyclicBaseChange.SchurWeightsMonoidAlgebra
open CyclicBaseChange.SchurPieriGLThree (G pieriR schurPoly_swap_first_second schurPoly_swap_second_third schurPoly_pairwise_products schur_zero_zero_ring)
section ring
variable {R : Type*} [CommRing R]
lemma G_hom (a b : ℕ) (c X Y Z : R) : G a b (c * X) (c * Y) (c * Z) = c ^ (a + 2 * b) * G a b X Y Z := by
  simp only [G, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have hk' := mem_Icc.mp hk
  have e : c ^ (a + 2 * b) = c ^ k * c ^ (i + j - k) * c ^ (a + 2 * b - (i + j)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, mul_pow, e]
  ring
lemma schurPoly_inv_eq_dual (a b : ℕ) {X Y Z X' Y' Z' : R} (hX : X * X' = 1) (hY : Y * Y' = 1) (hZ : Z * Z' = 1) :
    G a b X' Y' Z' = (X' * Y' * Z') ^ (a + b) * G b a X Y Z := by
  obtain ⟨W, hWd⟩ : ∃ W, W = X * Y * Z := ⟨_, rfl⟩
  obtain ⟨W', hWd'⟩ : ∃ W', W' = X' * Y' * Z' := ⟨_, rfl⟩
  have hW : W * W' = 1 := by
    calc W * W' = (X * X') * (Y * Y') * (Z * Z') := by rw [hWd, hWd']; ring
      _ = 1 := by rw [hX, hY, hZ]; ring
  have e1 : Y * Z = W * X' := by rw [hWd]; linear_combination (-(Y * Z)) * hX
  have e2 : X * Z = W * Y' := by rw [hWd]; linear_combination (-(X * Z)) * hY
  have e3 : X * Y = W * Z' := by rw [hWd]; linear_combination (-(X * Y)) * hZ
  have h := schurPoly_pairwise_products a b X Y Z
  rw [← hWd, e1, e2, e3, G_hom] at h
  rw [← hWd']
  calc G a b X' Y' Z' = (W * W') ^ (a + 2 * b) * G a b X' Y' Z' := by rw [hW]; simp
    _ = W' ^ (a + 2 * b) * (W ^ (a + 2 * b) * G a b X' Y' Z') := by rw [mul_pow]; ring
    _ = W' ^ (a + 2 * b) * (W ^ b * G b a X Y Z) := by rw [h]
    _ = W' ^ (a + b) * (W * W') ^ b * G b a X Y Z := by
      have : a + 2 * b = (a + b) + b := by omega
      rw [this, pow_add, mul_pow]; ring
    _ = _ := by rw [hW]; simp
lemma g_nat (g : ℂ → R) (h0 : g 0 = 1) (hg : ∀ p q, g (p + q) = g p * g q) (n : ℕ) (p : ℂ) :
    g (n * p) = g p ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hg, ih, pow_succ]
lemma sum_map_gl3IrreducibleWeights (g : ℂ → R) (h0 : g 0 = 1) (hg : ∀ p q, g (p + q) = g p * g q) (a b : ℕ) (x y z : ℂ) :
    ((gl3SchurFunctorWeights a b x y z).map g).sum = G a b (g x) (g y) (g z) := by
  simp only [gl3SchurFunctorWeights, G, Finset.sum, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
    Function.comp_def, hg, g_nat g h0 hg]
end ring
abbrev ComplexGroupRing := MonoidAlgebra ℤ (Multiplicative ℂ)
def e (a : ℂ) : ComplexGroupRing := MonoidAlgebra.of ℤ (Multiplicative ℂ) (Multiplicative.ofAdd a)
lemma e0 : e 0 = 1 := by rw [e, ofAdd_zero, map_one]
lemma e_add (p q : ℂ) : e (p + q) = e p * e q := by simp [e, ofAdd_add]
lemma e_neg (p : ℂ) : e p * e (-p) = 1 := by rw [← e_add, add_neg_cancel, e0]
def ph (s : Multiset ℂ) : ComplexGroupRing := (s.map e).sum
lemma toGroupAlgebra_ofAdd_add (s t) : ph (s + t) = ph s + ph t := by simp [ph]
lemma toGroupAlgebra_ofAdd_zero : ph 0 = 0 := by simp [ph]
lemma toGroupAlgebra_ofAdd_cons (a s) : ph (a ::ₘ s) = e a + ph s := by simp [ph]
lemma toGroupAlgebra_ofAdd_singleton (a) : ph {a} = e a := by simp [ph]
open Classical in
lemma toGroupAlgebra_ofAdd_coeff (s : Multiset ℂ) (c : ℂ) : (ph s).coeff (Multiplicative.ofAdd c) = (s.count c : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [toGroupAlgebra_ofAdd_zero]
  | cons a s ih =>
    rw [toGroupAlgebra_ofAdd_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_cons, e,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = c
    · subst h; simp; ring
    · simp [h, Ne.symm h]
lemma toGroupAlgebra_ofAdd_inj {s t : Multiset ℂ} (h : ph s = ph t) : s = t := by
  classical
  ext c
  have := toGroupAlgebra_ofAdd_coeff s c
  rw [h, toGroupAlgebra_ofAdd_coeff t c] at this
  exact_mod_cast this.symm
lemma toGroupAlgebra_ofAdd_map_add (c : ℂ) (s : Multiset ℂ) : ph (s.map (c + ·)) = e c * ph s := by
  induction s using Multiset.induction_on with
  | empty => simp [toGroupAlgebra_ofAdd_zero]
  | cons a s ih => simp only [Multiset.map_cons, toGroupAlgebra_ofAdd_cons, ih, e_add, mul_add]
lemma ph_sm_eq_mul (s t : Multiset ℂ) : ph (sm s t) = ph s * ph t := by
  induction s using Multiset.induction_on with
  | empty => simp [sm, toGroupAlgebra_ofAdd_zero]
  | cons a s ih =>
    have : sm (a ::ₘ s) t = t.map (a + ·) + sm s t := by simp [sm, Multiset.cons_bind]
    rw [this, toGroupAlgebra_ofAdd_add, ih, toGroupAlgebra_ofAdd_map_add, toGroupAlgebra_ofAdd_cons, add_mul]
lemma ph_schurA_eq_G (a b : ℕ) (x y z : ℂ) : ph (gl3SchurFunctorWeights a b x y z) = G a b (e x) (e y) (e z) :=
  sum_map_gl3IrreducibleWeights e e0 e_add a b x y z
lemma ph_map_neg_schurA_eq_G (a b : ℕ) (x y z : ℂ) : ph ((gl3SchurFunctorWeights a b x y z).map (-·)) = G a b (e (-x)) (e (-y)) (e (-z)) := by
  have h := sum_map_gl3IrreducibleWeights (fun p => e (-p)) (by simp [e0]) (fun p q => by rw [neg_add, e_add]) a b x y z
  simpa only [ph, Multiset.map_map, Function.comp_def] using h
end CyclicBaseChange.SchurWeightsMonoidAlgebra
namespace CyclicBaseChange
open SchurWeightsMonoidAlgebra in
open SchurPieriGLThree (pieriR schurPoly_swap_first_second schurPoly_swap_second_third schur_zero_zero_ring) in
theorem pieriA : PieriA := by
  intro a b x y z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply toGroupAlgebra_ofAdd_inj
    have h : ph {x, y, z} = e x + e y + e z := by
      simp only [Multiset.insert_eq_cons, toGroupAlgebra_ofAdd_cons, toGroupAlgebra_ofAdd_singleton, add_assoc]
    rw [ph_sm_eq_mul, h, ph_schurA_eq_G, pieriR, toGroupAlgebra_ofAdd_add, toGroupAlgebra_ofAdd_add, ph_schurA_eq_G, apply_ite ph, apply_ite ph, toGroupAlgebra_ofAdd_zero]
    simp only [ph_schurA_eq_G, toGroupAlgebra_ofAdd_map_add, e_add]
  · apply toGroupAlgebra_ofAdd_inj
    have r : (gl3SchurFunctorWeights b a x y z).map (· - ((a + b : ℕ) : ℂ) * (x + y + z)) =
        (gl3SchurFunctorWeights b a x y z).map ((((a + b : ℕ) : ℂ) * (-x + -y + -z)) + ·) :=
      Multiset.map_congr rfl fun p _ => by ring
    rw [r, ph_map_neg_schurA_eq_G, toGroupAlgebra_ofAdd_map_add, ph_schurA_eq_G, g_nat e e0 e_add, e_add, e_add]
    exact schurPoly_inv_eq_dual a b (e_neg x) (e_neg y) (e_neg z)
  · apply toGroupAlgebra_ofAdd_inj; simp only [ph_schurA_eq_G]; rw [schurPoly_swap_first_second]
  · apply toGroupAlgebra_ofAdd_inj; simp only [ph_schurA_eq_G]; rw [schurPoly_swap_second_third]
  · apply toGroupAlgebra_ofAdd_inj; rw [ph_schurA_eq_G, schur_zero_zero_ring, toGroupAlgebra_ofAdd_singleton, e0]
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace SchurLiftExactness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg

def tt (f : ℂ → ℂ → ℂ) (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (f a)

theorem tt_bind {α β : Type} (f : ℂ → ℂ → ℂ) (U : Multiset α) (S : Multiset β) (g : α → Multiset ℂ)
    (h : β → Multiset ℂ) : tt f (U.bind g) (S.bind h) = U.bind fun A => S.bind fun D => tt f (g A) (h D) := by
  simp only [tt, Multiset.bind_assoc, Multiset.map_bind]
  congr 1
  funext A
  exact Multiset.bind_bind _ _

theorem norm_prod (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s),
      ih fun z hz => h z (Multiset.mem_cons_of_mem hz), one_mul]

variable {F : Type} [Field F] [NumberField F]

abbrev Fn := ℂ → ℂ → ℂ → Multiset ℂ

def IsExactLift₂ (π : UC F) (s t : Fn) (S : Multiset (UC F)) : Prop :=
  (∀ v, sph π v → (∀ D ∈ S, TpV D v) ∧ ∀ x y z, sat π v = {x, y, z} → S.bind (sat · v) = s x y z) ∧
  ∀ τ x y z, inf π τ = {x, y, z} → S.bind (inf · τ) = t x y z

def ExactTemperedProducts (F : Type) [Field F] [NumberField F] : Prop := ∀ A B : UC F, RamanujanSelberg.IsTemperedAlmostEverywhere₄ A → RamanujanSelberg.IsTemperedAlmostEverywhere₄ B → ∃ S : Multiset (UC F),
  (∀ v, sph A v → sph B v → (∀ D ∈ S, sph D v) ∧ S.bind (sat · v) = tn (sat A v) (sat B v)) ∧
  ∀ τ, S.bind (inf · τ) = sm (inf A τ) (inf B τ)

section
variable {π : UC F} {s t s' t' u u' p p' e e' : Fn} {S S' T U P : Multiset (UC F)}

theorem IsExactLift₂.tp (hae : ∀ᶠ v in cofinite, sph π v) (h : IsExactLift₂ π s t S) : ∀ D ∈ S, RamanujanSelberg.IsTemperedAlmostEverywhere₄ D := fun D hD => by
  filter_upwards [hae] with v hv using (h.1 v hv).1 D hD

theorem IsExactLift₂.congr (hU : ∀ v, sph π v → TpV π v) (h : IsExactLift₂ π s t S)
    (es : ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → s x y z = s' x y z) (et : ∀ x y z, t x y z = t' x y z) : IsExactLift₂ π s' t' S := by
  refine ⟨fun v hv => ⟨(h.1 v hv).1, fun x y z q => ?_⟩, fun τ x y z q => by rw [h.2 τ x y z q, et]⟩
  have n : ∀ w ∈ sat π v, w ≠ 0 := fun w hw h0 => by
    have := (hU v hv).2 w hw
    simp [h0] at this
  rw [(h.1 v hv).2 x y z q, es x y z (n x (by rw [q]; simp)) (n y (by rw [q]; simp)) (n z (by rw [q]; simp))]

theorem IsExactLift₂.add (h : IsExactLift₂ π s t S) (h' : IsExactLift₂ π s' t' S') :
    IsExactLift₂ π (fun x y z => s x y z + s' x y z) (fun x y z => t x y z + t' x y z) (S + S') := by
  refine ⟨fun v hv => ⟨fun D hD => ?_, fun x y z q => ?_⟩, fun τ x y z q => ?_⟩
  · rcases Multiset.mem_add.1 hD with hD | hD
    · exact (h.1 v hv).1 D hD
    · exact (h'.1 v hv).1 D hD
  · rw [Multiset.add_bind, (h.1 v hv).2 x y z q, (h'.1 v hv).2 x y z q]
  · rw [Multiset.add_bind, h.2 τ x y z q, h'.2 τ x y z q]

theorem IsExactLift₂.zero : IsExactLift₂ π (fun _ _ _ => 0) (fun _ _ _ => 0) (0 : Multiset (UC F)) :=
  ⟨fun v hv => ⟨by simp, by simp⟩, by simp⟩

theorem IsExactLift₂.cancel (hP : IsExactLift₂ π p p' P) (hT : IsExactLift₂ π e e' T) (hE : S + T = P)
    (hs : ∀ x y z, p x y z = s x y z + e x y z) (ht : ∀ x y z, p' x y z = t x y z + e' x y z) : IsExactLift₂ π s t S := by
  refine ⟨fun v hv => ⟨fun D hD => (hP.1 v hv).1 D (hE ▸ Multiset.mem_add.2 (Or.inl hD)), fun x y z q => ?_⟩,
    fun τ x y z q => ?_⟩
  · have := (hP.1 v hv).2 x y z q
    rw [← hE, Multiset.add_bind, (hT.1 v hv).2 x y z q, hs] at this
    exact add_right_cancel this
  · have := hP.2 τ x y z q
    rw [← hE, Multiset.add_bind, hT.2 τ x y z q, ht] at this
    exact add_right_cancel this

theorem mul (hC : ExactTemperedProducts F) (hae : ∀ᶠ v in cofinite, sph π v) (hU : IsExactLift₂ π u u' U) (hS : IsExactLift₂ π s t S) :
    ∃ P, IsExactLift₂ π (fun x y z => tn (u x y z) (s x y z)) (fun x y z => sm (u' x y z) (t x y z)) P := by
  have ex : ∀ A B : UC F, ∃ S : Multiset (UC F), RamanujanSelberg.IsTemperedAlmostEverywhere₄ A → RamanujanSelberg.IsTemperedAlmostEverywhere₄ B →
      (∀ v, sph A v → sph B v → (∀ D ∈ S, sph D v) ∧ S.bind (sat · v) = tn (sat A v) (sat B v)) ∧
      ∀ τ, S.bind (inf · τ) = sm (inf A τ) (inf B τ) := fun A B => by
    by_cases h : RamanujanSelberg.IsTemperedAlmostEverywhere₄ A ∧ RamanujanSelberg.IsTemperedAlmostEverywhere₄ B
    · obtain ⟨S, hS⟩ := hC A B h.1 h.2
      exact ⟨S, fun _ _ => hS⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose pr hpr using ex
  have tU := hU.tp hae
  have tS := hS.tp hae
  refine ⟨U.bind fun A => S.bind fun D => pr A D, fun v hv => ⟨?_, ?_⟩, ?_⟩
  · intro E hE
    simp only [Multiset.mem_bind] at hE
    obtain ⟨A, hA, D, hD, hE⟩ := hE
    have a1 := (hU.1 v hv).1 A hA
    have d1 := (hS.1 v hv).1 D hD
    obtain ⟨h1, h2⟩ := (hpr A D (tU A hA) (tS D hD)).1 v a1.1 d1.1
    refine ⟨h1 E hE, fun w hw => ?_⟩
    have hm : w ∈ (pr A D).bind (sat · v) := Multiset.mem_bind.2 ⟨E, hE, hw⟩
    rw [h2] at hm
    obtain ⟨r, hr, h⟩ := Multiset.mem_bind.1 hm
    obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 h
    rw [norm_mul, a1.2 r hr, d1.2 r' hr', one_mul]
  · intro x y z q
    beta_reduce
    rw [← (hU.1 v hv).2 x y z q, ← (hS.1 v hv).2 x y z q]
    refine Eq.trans ?_ (tt_bind (· * ·) U S (sat · v) (sat · v)).symm
    simp only [Multiset.bind_assoc]
    refine Multiset.bind_congr fun A hA => Multiset.bind_congr fun D hD => ?_
    exact ((hpr A D (tU A hA) (tS D hD)).1 v ((hU.1 v hv).1 A hA).1 ((hS.1 v hv).1 D hD).1).2
  · intro τ x y z q
    beta_reduce
    rw [← hU.2 τ x y z q, ← hS.2 τ x y z q]
    refine Eq.trans ?_ (tt_bind (· + ·) U S (inf · τ) (inf · τ)).symm
    simp only [Multiset.bind_assoc]
    refine Multiset.bind_congr fun A hA => Multiset.bind_congr fun D hD => ?_
    exact (hpr A D (tU A hA) (tS D hD)).2 τ

theorem exists_isExactLift_dual (hd : ∀ A : UC F, ∃ B : UC F, (∀ v, sph A v → sph B v ∧ sat B v = (sat A v).map (·⁻¹)) ∧
    ∀ τ, inf B τ = (inf A τ).map (-·)) (h : IsExactLift₂ π s t S) :
    ∃ P, IsExactLift₂ π (fun x y z => (s x y z).map (·⁻¹)) (fun x y z => (t x y z).map (-·)) P := by
  choose d hd using hd
  refine ⟨S.map d, fun v hv => ⟨fun D hD => ?_, fun x y z q => ?_⟩, fun τ x y z q => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.1 hD
    obtain ⟨h1, h2⟩ := (hd A).1 v ((h.1 v hv).1 A hA).1
    refine ⟨h1, fun w hw => ?_⟩
    rw [h2] at hw
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hw
    rw [norm_inv, ((h.1 v hv).1 A hA).2 r hr, inv_one]
  · beta_reduce
    rw [← (h.1 v hv).2 x y z q, Multiset.map_bind]
    have e1 : (S.map d).bind (sat · v) = S.bind fun A => sat (d A) v := by
      simp [Multiset.bind, Function.comp_def]
    rw [e1]
    exact Multiset.bind_congr fun A hA => ((hd A).1 v ((h.1 v hv).1 A hA).1).2
  · beta_reduce
    rw [← h.2 τ x y z q, Multiset.map_bind]
    have e1 : (S.map d).bind (inf · τ) = S.bind fun A => inf (d A) τ := by
      simp [Multiset.bind, Function.comp_def]
    rw [e1]
    exact Multiset.bind_congr fun A hA => (hd A).2 τ

theorem tw (hC : ExactTemperedProducts F) (hae : ∀ᶠ v in cofinite, sph π v) (hU : ∀ v, sph π v → TpV π v)
    {W : Multiset (UC F)} (hW : IsExactLift₂ π (fun x y z => {x * y * z}) (fun x y z => {x + y + z}) W) (h : IsExactLift₂ π s t S) (m : ℕ) :
    ∃ P, IsExactLift₂ π (fun x y z => (s x y z).map ((x * y * z) ^ m * ·))
      (fun x y z => (t x y z).map ((m : ℂ) * (x + y + z) + ·)) P := by
  induction m with
  | zero => exact ⟨S, h.congr hU (by simp) (by simp)⟩
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨P', hP'⟩ := mul hC hae hW hP
    refine ⟨P', hP'.congr hU (fun x y z _ _ _ => ?_) (fun x y z => ?_)⟩
    · simp only [tn, Multiset.singleton_bind, Multiset.map_map]
      refine Multiset.map_congr rfl fun w _ => ?_
      simp only [Function.comp]
      ring
    · simp only [sm, Multiset.singleton_bind, Multiset.map_map]
      refine Multiset.map_congr rfl fun w _ => ?_
      simp only [Function.comp]
      push_cast
      ring
end
end SchurLiftExactness
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace SchurLiftExactness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]

def HasSchurSatakeDataAE (π : UC F) (a b : ℕ) (L : Multiset (UC F)) : Prop :=
  ∀ᶠ v in cofinite, ∀ x y z, sat π v = {x, y, z} → L.bind (sat · v) = schur a b x y z

section
variable {π : UC F} {S0 : Multiset (UC F)} {W : Multiset (UC F)}

theorem isExactLift_schur_succ (hC : ExactTemperedProducts F) (hae : ∀ᶠ v in cofinite, sph π v) (hc : ∀ v, sph π v → (sat π v).card = 3)
    (hM : ∀ S T : Multiset (UC F), (∀ᶠ v in cofinite, S.bind (sat · v) = T.bind (sat · v)) → S = T)
    (hPi : Pieri) (hPA : PieriA)
    (h1 : IsExactLift₂ π (fun x y z => {x, y, z}) (fun x y z => {x, y, z}) {π})
    (hU : ∀ v, sph π v → TpV π v)
    (hW : IsExactLift₂ π (fun x y z => {x * y * z}) (fun x y z => {x + y + z}) W)
    {a b : ℕ} {L : Multiset (UC F)} (hL : HasSchurSatakeDataAE π (a + 1) b L) (h0 : IsExactLift₂ π (schur a b) (gl3SchurFunctorWeights a b) S0)
    (ha : a ≠ 0 → ∃ S, IsExactLift₂ π (schur (a - 1) (b + 1)) (gl3SchurFunctorWeights (a - 1) (b + 1)) S)
    (hb : b ≠ 0 → ∃ S, IsExactLift₂ π (schur a (b - 1)) (gl3SchurFunctorWeights a (b - 1)) S) :
    IsExactLift₂ π (schur (a + 1) b) (gl3SchurFunctorWeights (a + 1) b) L := by
  obtain ⟨P, hP⟩ := mul hC hae h1 h0
  have e1 : ∃ T, IsExactLift₂ π (fun x y z => if a ≠ 0 then schur (a - 1) (b + 1) x y z else 0)
      (fun x y z => if a ≠ 0 then gl3SchurFunctorWeights (a - 1) (b + 1) x y z else 0) T := by
    by_cases h : a ≠ 0
    · obtain ⟨T, hT⟩ := ha h
      exact ⟨T, by simpa only [if_pos h] using hT⟩
    · exact ⟨0, by simpa only [if_neg h] using IsExactLift₂.zero⟩
  have e2 : ∃ T, IsExactLift₂ π (fun x y z => if b ≠ 0 then (schur a (b - 1) x y z).map (x * y * z * ·) else 0)
      (fun x y z => if b ≠ 0 then (gl3SchurFunctorWeights a (b - 1) x y z).map (x + y + z + ·) else 0) T := by
    by_cases h : b ≠ 0
    · obtain ⟨T, hT⟩ := hb h
      obtain ⟨T', hT'⟩ := mul hC hae hW hT
      refine ⟨T', hT'.congr hU (fun x y z _ _ _ => ?_) (fun x y z => ?_)⟩
      · simp only [tn, Multiset.singleton_bind, if_pos h]
      · simp only [sm, Multiset.singleton_bind, if_pos h]
    · exact ⟨0, by simpa only [if_neg h] using IsExactLift₂.zero⟩
  obtain ⟨T1, hT1⟩ := e1
  obtain ⟨T2, hT2⟩ := e2
  have hT := hT1.add hT2
  have hE : L + (T1 + T2) = P := hM _ _ (by
    filter_upwards [hL, hae] with v h hv
    obtain ⟨x, y, z, q⟩ := Multiset.card_eq_three.1 (hc v hv)
    rw [Multiset.add_bind, h x y z q, (hT.1 v hv).2 x y z q, (hP.1 v hv).2 x y z q]
    beta_reduce
    rw [(hPi a b x y z).1, add_assoc])
  refine hP.cancel hT hE (fun x y z => ?_) (fun x y z => ?_)
  · beta_reduce
    rw [(hPi a b x y z).1, add_assoc]
  · beta_reduce
    rw [(hPA a b x y z).1, add_assoc]

theorem exists_isExactLift_schur_zero_left (hC : ExactTemperedProducts F) (hae : ∀ᶠ v in cofinite, sph π v) (hU : ∀ v, sph π v → TpV π v)
    (hd : ∀ A : UC F, ∃ B : UC F, (∀ v, sph A v → sph B v ∧ sat B v = (sat A v).map (·⁻¹)) ∧
      ∀ τ, inf B τ = (inf A τ).map (-·))
    (hPi : Pieri) (hPA : PieriA)
    (hW : IsExactLift₂ π (fun x y z => {x * y * z}) (fun x y z => {x + y + z}) W)
    {n : ℕ} (h : IsExactLift₂ π (schur n 0) (gl3SchurFunctorWeights n 0) S0) : ∃ S, IsExactLift₂ π (schur 0 n) (gl3SchurFunctorWeights 0 n) S := by
  obtain ⟨D, hD⟩ := exists_isExactLift_dual hd h
  obtain ⟨P, hP⟩ := tw hC hae hU hW hD n
  refine ⟨P, hP.congr hU (fun x y z hx hy hz => ?_) (fun x y z => ?_)⟩
  · beta_reduce
    rw [(hPi n 0 x y z).2.1 hx hy hz, Multiset.map_map]
    have c0 : (x * y * z) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero hx hy) hz)
    have : ((x * y * z) ^ n * ·) ∘ (((x * y * z) ^ (n + 0))⁻¹ * ·) = (id : ℂ → ℂ) := by
      funext w
      simp [c0]
    rw [this, Multiset.map_id]
  · beta_reduce
    rw [(hPA n 0 x y z).2.1, Multiset.map_map]
    have : ((n : ℂ) * (x + y + z) + ·) ∘ (· - ((n + 0 : ℕ) : ℂ) * (x + y + z)) = (id : ℂ → ℂ) := by
      funext w
      simp
    rw [this, Multiset.map_id]

theorem exact_all (hC : ExactTemperedProducts F) (hae : ∀ᶠ v in cofinite, sph π v) (hc : ∀ v, sph π v → (sat π v).card = 3)
    (hM : ∀ S T : Multiset (UC F), (∀ᶠ v in cofinite, S.bind (sat · v) = T.bind (sat · v)) → S = T)
    (hPi : Pieri) (hPA : PieriA)
    (h1 : IsExactLift₂ π (fun x y z => {x, y, z}) (fun x y z => {x, y, z}) {π})
    (hU : ∀ v, sph π v → TpV π v)
    (hd : ∀ A : UC F, ∃ B : UC F, (∀ v, sph A v → sph B v ∧ sat B v = (sat A v).map (·⁻¹)) ∧
      ∀ τ, inf B τ = (inf A τ).map (-·))
    (hW : IsExactLift₂ π (fun x y z => {x * y * z}) (fun x y z => {x + y + z}) W)
    {o : UC F} (ho : (∀ v, sph o v ∧ sat o v = {1}) ∧ ∀ τ, inf o τ = {0})
    {l : ℕ} (hl : ∀ a b, a + b ≤ l → ∃ L, HasSchurSatakeDataAE π a b L) (n : ℕ) :
    ∀ a b, a + b = n → n ≤ l → ∃ S, IsExactLift₂ π (schur a b) (gl3SchurFunctorWeights a b) S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab hn
    have A : ∀ a' b', a' + 1 + b' = n → ∃ S, IsExactLift₂ π (schur (a' + 1) b') (gl3SchurFunctorWeights (a' + 1) b') S := by
      intro a' b' e
      obtain ⟨L, hL⟩ := hl (a' + 1) b' (by omega)
      obtain ⟨S0, h0⟩ := ih (a' + b') (by omega) a' b' rfl (by omega)
      exact ⟨L, isExactLift_schur_succ hC hae hc hM hPi hPA h1 hU hW hL h0
        (fun h => ih (a' + b') (by omega) _ _ (by omega) (by omega))
        (fun h => ih (a' + b' - 1) (by omega) _ _ (by omega) (by omega))⟩
    rcases a with _ | a
    · rcases b with _ | b
      · refine ⟨{o}, fun v hv => ⟨fun D hD => ?_, fun x y z q => ?_⟩, fun τ x y z q => ?_⟩
        · rw [Multiset.mem_singleton.1 hD]
          refine ⟨(ho.1 v).1, fun w hw => ?_⟩
          rw [(ho.1 v).2, Multiset.mem_singleton] at hw
          simp [hw]
        · rw [Multiset.singleton_bind, (ho.1 v).2, (hPi 0 0 x y z).2.2.2.2.2.1]
        · rw [Multiset.singleton_bind, ho.2 τ, (hPA 0 0 x y z).2.2.2.2]
      · obtain ⟨S, h⟩ := A b 0 (by omega)
        exact exists_isExactLift_schur_zero_left hC hae hU hd hPi hPA hW h
    · exact A a b hab
end

theorem exists_hasSchurSatakeDataAE (hD : DnF) (hPi : Pieri) {π : UC F} {f : Form F}
    (hs : ∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a) {a b : ℕ} (h : Lift f a b) : ∃ L, HasSchurSatakeDataAE π a b L := by
  obtain ⟨S', hu, hS⟩ := h
  have ex : ∀ i, ∃ A : UC F, ∀ v a, Sat v (S'.f i).φ a → sat A v = a := fun i => by
    obtain ⟨A, _, hA, _⟩ := hD F (S'.f i)
    exact ⟨A, fun v a h => (hA v a h).2⟩
  choose A hA using ex
  refine ⟨Finset.univ.val.map A, ?_⟩
  filter_upwards [hS] with v ⟨x₀, y₀, z₀, hf, b', hb, hsum⟩ x y z q
  have e1 : (Finset.univ.val.map A).bind (sat · v) = ∑ i, sat (A i) v := by
    simp [Multiset.bind, Multiset.join, Finset.sum, Function.comp_def]
  have e2 : schur a b x₀ y₀ z₀ = schur a b x y z :=
    SatoTateGLThree.of_triple_multiset_eq_of_swap (Q := fun x y z => schur a b x₀ y₀ z₀ = schur a b x y z)
      (fun x y z h => h.trans (SatoTateGLThree.s12 hPi a b x y z)) (fun x y z h => h.trans (SatoTateGLThree.s23 hPi a b x y z))
      ((hs v _ hf).2.symm.trans q) rfl
  rw [e1, ← e2, hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hu i, hA i v _ (hb i)]
end SchurLiftExactness

open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open SchurLiftExactness in
theorem schurLiftExactnessReduction_holds : SchurLiftExactnessReduction := fun hX hD hUp hUS hR hPi hPA F _ _ hF f hn l hl a b hab => by
  obtain ⟨hC, hO, ⟨o, ho⟩, hM, h3⟩ := hX F hF
  obtain ⟨R1, -⟩ := hR hUp F
  obtain ⟨π, hr, hs, hi, -, -⟩ := hD F f
  have hr3 : π.1.1 = 3 := hr.trans hn
  have hU : ∀ v, sph π v → TpV π v := (h3 π (by omega)).1
  have hae : ∀ᶠ v in cofinite, sph π v := (R1 π).2.2
  have hc : ∀ v, sph π v → (sat π v).card = 3 := fun v hv => ((R1 π).2.1 v hv).trans hr3
  have h1 : IsExactLift₂ π (fun x y z => {x, y, z}) (fun x y z => {x, y, z}) {π} :=
    ⟨fun v hv => ⟨fun D hD => by rw [Multiset.mem_singleton.1 hD]; exact hU v hv,
      fun x y z q => by rw [Multiset.singleton_bind, q]⟩,
      fun τ x y z q => by rw [Multiset.singleton_bind, q]⟩
  obtain ⟨ω, hω, hω'⟩ := (hO π).2
  have hW : IsExactLift₂ π (fun x y z => {x * y * z}) (fun x y z => {x + y + z}) {ω} := by
    refine ⟨fun v hv => ⟨fun D hD => ?_, fun x y z q => ?_⟩, fun τ x y z q => ?_⟩
    · rw [Multiset.mem_singleton.1 hD]
      refine ⟨(hω v hv).1, fun w hw => ?_⟩
      rw [(hω v hv).2, Multiset.mem_singleton] at hw
      rw [hw]
      exact norm_prod _ (hU v hv).2
    · rw [Multiset.singleton_bind, (hω v hv).2, q]
      simp [mul_assoc]
    · rw [Multiset.singleton_bind, hω' τ, q]
      simp [add_assoc]
  obtain ⟨S, hS⟩ := exact_all (l := l) hC hae hc hM hPi hPA h1 hU (fun A => (hO A).1) hW ho
    (fun a b h => exists_hasSchurSatakeDataAE hD hPi hs (hl a b h)) (a + b) a b rfl hab
  obtain ⟨S', -, hu, hsat, hinf⟩ := hUS hUp F (S.map fun D => (D, (0 : ℝ)))
  refine ⟨S', hu (by simp [IsUnitaryIsobaric]), fun v x y z h => ?_, fun τ x y z h => ?_⟩
  · obtain ⟨hv, q⟩ := hs v _ h
    refine hsat v _ ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.1 hp
      exact ((hS.1 v hv).1 D hD).1
    · rw [← (hS.1 v hv).2 x y z q]
      simp [Multiset.bind, Function.comp_def]
  · have e : isobaricInfChar (S.map fun D => (D, (0 : ℝ))) τ = gl3SchurFunctorWeights a b x y z := by
      rw [← hS.2 τ x y z (hi τ _ h)]
      simp [isobaricInfChar, Multiset.bind, Function.comp_def]
    rw [← e]
    exact hinf τ
end CyclicBaseChange
end
end
