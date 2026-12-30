import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.EtaleExtensions
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open CategoryTheory IsLocalRing
open HomologicalComplex (homologyMap homologyMap_comp)
open scoped Matrix Polynomial
open ArtinAllFields.OperatorCalculus (tens)
variable {T R κ k ι : Type} {Ω : Type*} [CommRing T] [CommRing R] [Field κ] [Field k] [Ring Ω] {p : ℕ} {j : ℤ}

variable (T Ω p) in
structure Sys where
  X : ∀ {R : Type} [CommRing R], (T →+* R) → ArtinAllFields.OperatorCalculus.Cx R
  op : ∀ {R : Type} [CommRing R] (g : T →+* R), Ω → (X g ⟶ X g)
  hom : ∀ {R : Type} [CommRing R] (g : T →+* R), ∃ f : Ω →+* End (X g), ⇑f = op g
  iso : ∀ {R R' : Type} [CommRing R] [CommRing R'] (g : T →+* R) (φ : R →+* R'), ∃ e : (tens φ).cx.obj (X g) ≅ X (φ.comp g),
    Sh.Carries e.hom (fun U => (tens φ).cx.map (op g U)) (op _)
  min : ∀ {R : Type} [CommRing R] [IsLocalRing R] (g : T →+* R), IsUnit (p : R) → ∃ P : ArtinAllFields.OperatorCalculus.Cx R, (∀ i, Module.Free R (P.X i)) ∧ (∀ i, Module.Finite R (P.X i)) ∧
    (∀ i j, LinearMap.range (P.d i j).hom ≤ maximalIdeal R • ⊤) ∧ Nonempty (HomotopyEquiv P (X g))

namespace Sys
variable (C : Sys T Ω p)

def Has (g : T →+* R) (j : ℤ) (val : Ω → R) : Prop := ∃ c : Vec (C.X g) j, ∀ U, c.val (C.op g U) = val U

theorem op_one (g : T →+* R) : C.op g 1 = 𝟙 _ := by obtain ⟨f, e⟩ := C.hom g; rw [← e]; exact f.map_one
theorem op_mul (g : T →+* R) (U V) : C.op g (U * V) = C.op g V ≫ C.op g U := by obtain ⟨f, e⟩ := C.hom g; rw [← e]; exact f.map_mul U V
theorem op_pow (g : T →+* R) (U) (n : ℕ) : C.op g (U ^ n) = (End.of (C.op g U) ^ n : End _) := by obtain ⟨f, e⟩ := C.hom g; rw [← e]; exact f.map_pow U n

theorem exists_model (A : Type) [CommRing A] [Algebra T A] {ρ : A →+* κ} (res : IsRes ρ) (p0 : (p : κ) ≠ 0) :
    ∃ (r : ℤ → ℕ) (m : ∀ j, Model A Ω (r (j - 1)) (r j) (r (j + 1))), (∀ j, (m j).N = (m (j + 1)).M) ∧ (∀ j, ((m j).map ρ).d = 0 ∧ ((m j).map ρ).e = 0) ∧
      ∀ j (R : Type) [CommRing R] (γ : A →+* R) (g : T →+* R), (∀ t, γ (algebraMap T A t) = g t) → Sim ((m j).map γ) (C.op g) j := by
  have := res.isLocal
  obtain ⟨P, _, _, mi, ⟨h⟩⟩ := C.min (algebraMap T A) ((res _).2 (by rwa [map_natCast]))
  obtain ⟨f, e⟩ := C.hom (algebraMap T A)
  have B (j) := Module.finBasis A (P.X j)
  have z (i j) : (mat B (P.d i j)).map ρ = 0 := Matrix.ext fun a b => by
    rw [Matrix.map_apply, mat, LinearMap.toMatrix_apply]
    exact res.max.le ((Submodule.smul_le (P := Submodule.comap ((B j).coord a) (maximalIdeal A))).2
      (fun c m x _ => by rw [Submodule.mem_comap, map_smul]; exact Ideal.mul_mem_right _ _ m) (mi i j ⟨_, rfl⟩))
  refine ⟨fun j => Module.finrank A (P.X j), model B h f, fun _ => rfl, fun j => ⟨z .., z ..⟩, fun j R _ γ g k => ?_⟩
  obtain rfl : γ.comp (algebraMap T A) = g := RingHom.ext k
  obtain ⟨i, c⟩ := C.iso (algebraMap T A) γ
  exact sim_map B h f j γ _ i fun U => by rw [e]; first | exact c U | exact (c U).symm

theorem nil {g₁ : T →+* k} (p0 : (p : k) ≠ 0) {U} (z : homologyMap (C.op g₁ U) j = 0) [IsLocalRing R] [IsArtinianRing R] {g : T →+* R}
    (e : ∀ t, IsUnit (g t) ↔ g₁ t ≠ 0) : ∀ᶠ n : ℕ in .atTop, homologyMap (C.op g (U ^ n)) j = 0 := by
  have := RingHom.ker_isPrime g₁
  obtain ⟨ρ, res, hρ⟩ := exists_res g₁ (Localization.AtPrime (RingHom.ker g₁))
  obtain ⟨r, m, -, mi, s⟩ := C.exists_model _ res p0
  obtain ⟨v, l, cy, co, h⟩ := (s j _ ρ g₁ hρ).entries (mi j)
  obtain ⟨γ, hγ⟩ : ∃ γ : Localization.AtPrime (RingHom.ker g₁) →+* R, ∀ t, γ (algebraMap T _ t) = g t :=
    ⟨_, IsLocalization.lift_eq (M := (RingHom.ker g₁).primeCompl) fun y => (e _).2 y.2⟩
  have le : RingHom.ker ρ ≤ (maximalIdeal R).comap γ := by
    rw [← res.max, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_le_iff_le_comap.2 fun t m u => (e t).1 (hγ t ▸ u) m
  have (n : ℕ) (a b) : (((m j).map γ).M U ^ n) a b ∈ maximalIdeal R ^ n := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      exact sum_mem fun c _ => Ideal.mul_mem_mul (ih c) (le ((h U c b).trans (pair_zero (co c) (cy b) z)))
  obtain ⟨n, nil⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  refine Filter.eventually_atTop.2 ⟨n, fun n' l => ?_⟩
  rw [op_pow]
  exact (s j R γ g hγ).nil U n' (Matrix.ext fun a b => (pow_eq_zero_of_le l nil).le (this n' a b))

variable {C} {O C' : Sys T Ω p} {g : T →+* R} {val : Ω → R}

theorem Has.one (h : C.Has g j val) : val 1 = 1 := by obtain ⟨c, e⟩ := h; rw [← e, op_one]; exact c.one
theorem Has.add (h : C.Has g j val) (U V) : val (U + V) = val U + val V := by
  obtain ⟨⟨c, e⟩, f, k⟩ := And.intro h (C.hom g)
  rw [← e, ← e, ← e, ← k, map_add]; exact c.ℓ.map_add _ _
theorem Has.of {v : (C.X g).X j} {l} (cy : Cyc v) (co : Coc l) (e : ∀ U, l (((C.op g U).f j).hom v) = val U) (one : val 1 = 1) : C.Has g j val :=
  ⟨⟨v, l, cy, co, by rw [← one, ← e, op_one]; rfl⟩, e⟩
theorem Has.coef (h : C.Has g j val) {a b c} {m : Model R Ω a b c} (s : Sim m (C.op g) j) : m.Coef val :=
  h.elim fun c e => funext e ▸ s.coef c

theorem Has.ord (h : C.Has g j val) (t : InductionComplexes.Tri (O.op g) (C.op g) (C'.op g)) {f x} {n : ℕ} (u : IsUnit x) (e : ∀ U, val (U * f) = x * val U)
    (z : homologyMap (C'.op g (f ^ n)) j = 0) : O.Has g j val := by
  have one := h.one
  have pw (n : ℕ) (U) : val (U * f ^ n) = x ^ n * val U := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, e, ih]; ring
  obtain ⟨⟨c, hc⟩, i, k⟩ := And.intro h (tri_lift t z)
  obtain ⟨v, cy, k⟩ := k c.v c.cyc
  obtain ⟨y, hy⟩ := (u.pow n).exists_left_inv
  refine .of (l := y • c.ℓ ∘ₗ (i.f j).hom) cy (by rw [Coc, LinearMap.smul_comp, InductionComplexes.cocyc, smul_zero]) (fun U => ?_) one
  rw [LinearMap.smul_apply, ← k _ c.cocyc, ← op_mul]
  change y * c.val _ = _
  rw [hc, pw, ← mul_assoc, hy, one_mul]

variable (C j) in
structure Char (P : Subring Ω) (H : ι → Ω) (t : ι → T) (g₀ : T →+* κ) (θ : Ω → κ) : Prop where
  has : C.Has g₀ j θ
  mul : ∀ U ∈ P, ∀ V ∈ P, θ (U * V) = θ U * θ V
  eig : ∀ i U, θ (U * H i) = g₀ (t i) * θ U
  comm : ∀ (R : Type) [CommRing R] (g : T →+* R) i, ∀ U ∈ P, homologyMap (C.op g (U * H i - H i * U)) j = 0

variable {P : Subring Ω} {H : ι → Ω} {t : ι → T} {g₀ : T →+* κ} {θ : Ω → κ} {N : Ideal T}

variable (C j P H t g₀ θ N) in
structure Univ (f : Ω) {B : Type} [CommRing B] [Algebra T B] (ρ : B →+* κ) (x : B) (val : Ω → B) : Prop extends Et T ρ x where
  ov : ∀ r, ρ (algebraMap T B r) = g₀ r
  ker : N ≤ RingHom.ker (algebraMap T B)
  has : C.Has (algebraMap T B) j val
  eig : ∀ i U, val (U * H i) = algebraMap T B (t i) * val U ∧ val (H i * U) = algebraMap T B (t i) * val U
  gen : ∀ U, val (U * f) = x * val U
  proj : ∃ (s : Finset ℕ) (q : ℕ → B), ∀ U V, ∑ i ∈ s, q i * val (U * f ^ i * V) = val U * val V
  res_x : ρ x = θ f
  theta : ∀ U ∈ P, ρ (val U) = θ U
  lift : ∀ (R : Type) [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)] (g : T →+* R) (val : Ω → R) μ, N ≤ RingHom.ker g → C.Has g j val →
    (∀ i U, val (U * H i) = g (t i) * val U) → (∀ n : ℕ, residue R (val (f ^ n)) = μ ^ n) → (∀ Q : T[X], Q.eval₂ ((residue R).comp g) μ = 0 → Q.eval₂ g₀ (θ f) = 0) →
    ∃ ψ : B →+* R, ψ.comp (algebraMap T B) = g ∧ residue R (ψ x) = μ

variable (χ : C.Char j P H t g₀ θ)
include χ

theorem Char.pow {U} (m : U ∈ P) (n : ℕ) : θ (U ^ n) = θ U ^ n := by
  induction n with
  | zero => simpa using χ.has.one
  | succ n ih => rw [pow_succ, χ.mul _ (pow_mem m n) _ m, ih, pow_succ]

open Polynomial in
theorem Char.univ_of {A : Type} [CommRing A] [Algebra T A] [(RingHom.ker g₀).IsPrime] [IsLocalization.AtPrime A (RingHom.ker g₀)] {γ₀ : A →+* κ}
    (h₀ : ∀ r, γ₀ (algebraMap T A r) = g₀ r) (hN : N ≤ RingHom.ker g₀) {a b c} (m : Model A Ω a b c)
    (s : ∀ (R : Type) [CommRing R] (γ : A →+* R) (g : T →+* R), (∀ t, γ (algebraMap T A t) = g t) → Sim (m.map γ) (C.op g) j) {f} (hf : f ∈ P)
    (si : (m.M f).charpoly.derivative.eval₂ γ₀ (θ f) ≠ 0) (up : (m.N f).charpoly.eval₂ γ₀ (θ f) ≠ 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T B) (ρ : B →+* κ) (x : B) (val : _), Univ j C P H t g₀ θ N f ρ x val := by
  have ch {R : Type} [CommRing R] (γ : A →+* R) : ((m.map γ).M f).charpoly = (m.M f).charpoly.map γ := Matrix.charpoly_map ..
  have cm {R : Type} [CommRing R] (γ : A →+* R) (i) : (m.map γ).Comm f (H i) := by
    rintro val ⟨l, v, hl, hv, h⟩ n
    obtain ⟨ι, π, cy, co, e⟩ := (s R γ (γ.comp (algebraMap T A)) fun _ => rfl).out
    have := pair_zero (co l hl) (cy v hv) (χ.comm R _ i _ (pow_mem hf n))
    rwa [e, map_sub, Matrix.sub_mulVec, dotProduct_sub, ← h, ← h, sub_eq_zero] at this
  have c₀ := χ.has.coef (s κ γ₀ g₀ h₀)
  obtain ⟨B, _, _, ρ, x, α, et, hα, rfl, ρx, rt, un⟩ := exists_et (RingHom.ker g₀).primeCompl γ₀ (m.M f).charpoly_monic
    (by simpa only [ch, eval₂_map, RingHom.id_comp] using c₀.root (.id κ) (χ.pow hf)) si
  obtain ⟨q, v, l, L⟩ := exists_line (F := (m.map α).M f) (x := x) ρ et.res (by rwa [IsRoot, ch, Polynomial.eval_map])
    ((et.res _).2 (by rwa [ch, derivative_map, Polynomial.eval_map, hom_eval₂, ρx]))
  have hv := Model.line_cyc L ((et.res _).2 (by rwa [show ((m.map α).N f).charpoly = _ from Matrix.charpoly_map _ α, Polynomial.eval_map, hom_eval₂, ρx]))
  let V (U) := l ⬝ᵥ (m.map α).M U *ᵥ v
  have L' {R : Type} [CommRing R] (ψ : B →+* R) : Line ((m.map (ψ.comp α)).M f) (ψ x) (q.map ψ) (ψ ∘ v) (ψ ∘ l) := L.map ψ
  have hv' {R : Type} [CommRing R] (ψ : B →+* R) : (m.map (ψ.comp α)).e *ᵥ ψ ∘ v = 0 := (map_vec ψ (m.map α).e).trans (by ext; simp [hv])
  have hV {R : Type} [CommRing R] (ψ : B →+* R) (U) : ψ (V U) = ψ ∘ l ⬝ᵥ (m.map (ψ.comp α)).M U *ᵥ ψ ∘ v :=
    (ψ.map_dotProduct ..).trans (congrArg _ (map_vec ψ _).symm)
  obtain ⟨I, hI⟩ : ∃ I : Ideal B, ∀ (R : Type) [CommRing R] (ψ : B →+* R), I ≤ RingHom.ker ψ ↔
      N ≤ RingHom.ker (ψ.comp (algebraMap T B)) ∧ ψ ∘ l ᵥ* (m.map (ψ.comp α)).d = 0 ∧ ∀ i, ψ (V (H i)) = ψ (algebraMap T B (t i)) := by
    refine ⟨N.map (algebraMap T B) ⊔ (.span (.range (l ᵥ* (m.map α).d)) ⊔ .span (.range fun i => V (H i) - algebraMap T B (t i))), fun R _ ψ => ?_⟩
    simp only [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, ψ.map_vecMul, funext_iff]
    rfl
  have key {R k : Type} [CommRing R] [Field k] (ψ : B →+* R) (σ : R →+* k) (un : ∀ y, σ y ≠ 0 → IsUnit y) {g val} (e : ψ.comp (algebraMap T B) = g) (hN : N ≤ RingHom.ker g)
      (h : C.Has g j val) (eig : ∀ i U, val (U * H i) = g (t i) * val U) (pw : ∀ n : ℕ, σ (val (f ^ n)) = σ (ψ x) ^ n) : ∀ y ∈ I, ψ y = 0 := by
    subst e
    obtain ⟨a, b⟩ := Model.line_of_coef (L' ψ) (hv' ψ) (h.coef (s R (ψ.comp α) _ fun r => congrArg ψ (hα r))) σ un pw
    exact (hI R ψ).2 ⟨hN, a, fun i => (hV ψ _).trans (b _ _ (cm _ i) (eig i))⟩
  have ov (r) : ρ (algebraMap T B r) = g₀ r := by rw [← hα]; exact h₀ r
  have le := key ρ (.id κ) (fun _ => Ne.isUnit) (RingHom.ext ov) hN χ.has χ.eig (by rw [ρx]; exact χ.pow hf)
  let π := Ideal.Quotient.mk I
  obtain ⟨k₁, hl, k₂⟩ := (hI _ π).1 Ideal.mk_ker.ge
  refine ⟨B ⧸ I, inferInstance, inferInstance, Ideal.Quotient.lift I ρ le, π x, fun U => π (V U), et.quot le, ov, k₁, ?_, fun i U => ?_, fun U => ?_,
    ⟨.range ((q.map π).natDegree + 1), (q.map π).coeff, fun U U' => ?_⟩, ρx,
    fun U hU => (hV ρ U).trans (Model.line_char (L' ρ) (hv' ρ) c₀ hf (ρx ▸ χ.pow hf) χ.mul hU), fun R _ _ _ g val μ hN h eig pw sp => ?_⟩
  · obtain ⟨ι, π', cy, co, e⟩ := (s _ (π.comp α) (algebraMap T _) fun r => congrArg π (hα r)).out
    exact .of (cy _ (hv' π)) (co _ hl) (fun U => by rw [e, hV]) (by rw [hV, Model.pair_one hl (hv' π), (L' π).one])
  · have := Model.line_eigen (L' π) (hv' π) hl (cm _ i) U
    simp only [← hV, k₂] at this; exact this
  · rw [hV, hV, Model.pair_mul hl (hv' π), (L' π).eig, Matrix.mulVec_smul, dotProduct_smul]; rfl
  · simpa only [hV, Model.pair_mul hl (hv' π)] using Model.line_right (L' π) hl (Model.cyc (hv' π) U') U
  obtain ⟨γ, rfl⟩ : ∃ γ : A →+* R, γ.comp (algebraMap T A) = g := ⟨_, IsLocalization.lift_comp (M := (RingHom.ker g₀).primeCompl) fun y =>
    (residue_ne_zero_iff_isUnit _).1 fun z => y.2 ((eval₂_C ..).symm.trans (sp (.C y.1) ((eval₂_C ..).trans z)))⟩
  obtain ⟨ψ, rfl, rfl⟩ := un R γ μ (by simpa only [ch, eval₂_map] using (h.coef (s R γ _ fun _ => rfl)).root (residue R) pw)
    (by rwa [show (ρ.comp α).comp (algebraMap T A) = g₀ from RingHom.ext h₀])
  have e : ψ.comp (algebraMap T B) = (ψ.comp α).comp (algebraMap T A) := RingHom.ext fun r => congrArg ψ (hα r).symm
  exact ⟨Ideal.Quotient.lift I ψ (key ψ (residue R) (fun y => (residue_ne_zero_iff_isUnit y).1) e hN h eig pw), e, rfl⟩

theorem Char.univ [CharZero κ] (p0 : p ≠ 0) (hN : N ≤ RingHom.ker g₀) (tri : InductionComplexes.Tri (O.op g₀) (C.op g₀) (C'.op g₀)) {g₁ : T →+* k} (ker : ∀ r, g₀ r = 0 ↔ g₁ r = 0)
    {U} (hU : U ∈ P) (ne : θ U ≠ 0) (z : ∀ j, homologyMap (C'.op g₁ U) j = 0) {e : Ω →₀ κ} {c : Vec (O.X g₀) j} (pr : c.IsProj (Finsupp.linearCombination κ (O.op g₀) e))
    (su : ∀ V ∈ e.support, V ∈ P) (va : ∀ V ∈ P, c.val (O.op g₀ V) = θ V) : ∃ f ∈ P, θ f ≠ 0 ∧ homologyMap (C'.op g₁ f) j = 0 ∧
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T B) (ρ : B →+* κ) (x : B) (val : _), Univ j C P H t g₀ θ N f ρ x val := by
  have nil (j) := C'.nil (by simpa [p0] using ker p) (z j) (g := g₀) fun r => isUnit_iff_ne_zero.trans (ker r).not
  obtain ⟨n, z₀, z₁⟩ := ((Filter.tendsto_add_atTop_nat 1).eventually ((nil j).and (nil (j + 1)))).exists
  have hW := pow_mem hU (n + 1)
  have := RingHom.ker_isPrime g₀
  obtain ⟨ρ, res, hρ⟩ := exists_res g₀ (Localization.AtPrime (RingHom.ker g₀))
  obtain ⟨r, m, nx, mi, s⟩ := C.exists_model _ res (Nat.cast_ne_zero.2 p0)
  have key (j) (z : homologyMap (C'.op g₀ (U ^ (n + 1))) j = 0) : ∃ (v : Fin (r j) → (O.X g₀).X j) (l : Fin (r j) → (O.X g₀).X j →ₗ[κ] κ), (∀ i, Cyc (v i)) ∧ (∀ i, Coc (l i)) ∧
      ∀ a b, (∑ V ∈ e.support, e V • ((m j).map ρ).M (V * U ^ (n + 1))) a b = l a (((Finsupp.linearCombination κ (O.op g₀) e).f j).hom (v b)) := by
    obtain ⟨v, l, cy, co, h⟩ := (s j _ ρ g₀ hρ).entries (mi j)
    obtain ⟨i, k⟩ := tri_lift tri z
    choose v' cy' k' using fun b => k _ (cy b)
    exact ⟨v', _, cy', fun a => (co a).map i, fun a b => by simp only [Matrix.sum_apply, Matrix.smul_apply, h, op_mul, k' b _ (co a), pair_comb, smul_eq_mul]⟩
  obtain ⟨v, l, cy, co, h⟩ := key j z₀
  obtain ⟨v', l', cy', co', h'⟩ := key _ z₁
  obtain ⟨V, hV, k⟩ := exists_simple (((m j).map ρ).M.comp (.mulRight (U ^ (n + 1)))) (((m (j + 1)).map ρ).M.comp (.mulRight (U ^ (n + 1))))
    ((AddMonoidHom.mk' θ χ.has.add).comp (.mulRight (U ^ (n + 1)))) P.toAddSubgroup (fun V hV => (χ.has.coef (s j _ ρ g₀ hρ)).root (.id κ) (χ.pow (P.mul_mem hV hW)))
    e.support e su (v := fun a => l a c.v) (l := fun b => c.ℓ (v b)) (Matrix.ext fun a b => (h a b).trans ((InductionComplexes.proj_pair pr (cy b) (co a)).trans (mul_comm _ _)))
    (Matrix.ext fun a b => (h' a b).trans (pair_rank (co' a) (cy' b) (pr.above _ (lt_add_one j)))) (by
      have := InductionComplexes.proj_pair pr c.cyc c.cocyc
      rw [pair_comb, c.one, mul_one] at this
      refine ne_of_eq_of_ne ?_ (mul_ne_zero (ne_zero_of_eq_one this) (pow_ne_zero (n + 1) ne))
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun V hV => ?_
      change e V * θ (V * _) = e V * c.val _ * _
      rw [χ.mul _ (su V hV) _ hW, χ.pow hU, va V (su V hV), mul_assoc])
  change θ (V * U ^ (n + 1)) * ((((m j).M (V * U ^ (n + 1))).map ρ).charpoly.derivative.eval (θ (V * U ^ (n + 1))) *
    (((m (j + 1)).M (V * U ^ (n + 1))).map ρ).charpoly.eval (θ (V * U ^ (n + 1)))) ≠ 0 at k
  simp only [mul_ne_zero_iff, Matrix.charpoly_map, Polynomial.derivative_map, Polynomial.eval_map, ← nx] at k
  exact ⟨_, P.mul_mem hV hW, k.1, by rw [pow_succ, ← mul_assoc, op_mul, homologyMap_comp, z, Limits.zero_comp], χ.univ_of hρ hN (m j) (s j) (P.mul_mem hV hW) k.2.1 k.2.2⟩
end Sys
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
