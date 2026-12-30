import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.Evaluation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CocycleWedge
open C Filter Function Matrix
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
open FamDual IsLocalRing
open PadicHodge (epsL)

section
variable {H : Subgroup (PadicHodge.Γ p)} [CompactSpace H] {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [Algebra ℤ_[p] Λ] [Finite (ResidueField Λ)] [Nonempty (Λ →ₐ[ℤ_[p]] ℤ_[p])]
  {X : H →* Λ} (f : Λ →ₐ[ℤ_[p]] Qp p) {μ : PadicHodge.Γ p → (Qp p)ˣ} (hp : (p : Λ) ∈ maximalIdeal Λ) (hμ : ∀ g : H, μ g = f (X g))

theorem finite_range : Module.Finite ℤ_[p] f.range := by
  obtain ⟨n, t, -, h⟩ := D.BoundaryPointRing.pt_gen f
  exact (Module.Finite.iff_fg (N := f.range.toSubmodule)).2 ((Submodule.fg_span (Set.finite_range t)).of_le (by
    rintro _ ⟨a, rfl⟩; exact (Submodule.mem_span_range_iff_exists_fun _).2 (h a)))

include hp hμ

theorem z1_iff_cc [Algebra Λ (Qp p)] (hf : ∀ x, algebraMap Λ (Qp p) x = f x) (c) : c ∈ P.Z1 H (P.ofChar μ) ↔ IsContinuousCocycle₂ X fun g : H => c g := by
  have : IsScalarTower ℤ_[p] Λ (Qp p) := .of_algebraMap_eq (by simp [hf])
  have := finite_range f
  have e (g : H) (v : Qp p) : X g • v = P.ofChar μ g v := by rw [Algebra.smul_def, hf, ← hμ]; rfl
  refine ⟨fun m => ⟨fun a b => by rw [e]; exact m.1 a a.2 b b.2, ?_⟩, fun m => ⟨fun a ha b hb => (m.mul ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [e]), fun φ => ?_⟩⟩
  · exact (P.isCont_cocycle (fun g : H => P.ofChar μ g) (c := fun g : H => c g) (fun a b => m.1 a a.2 b b.2) fun φ => (m.2 φ).restrict).extend (by
      simpa [ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span] using hp)
  · exact continuousOn_iff_continuous_restrict.2 (P.continuous_dual (m.cont.restrict_padic f fun r z x => by
      rw [Algebra.smul_def, hf, z, MulZeroClass.zero_mul]) φ)

theorem z1_iff_sol {n} (R : DemushkinPresentation (Fin n) X) (c) :
    c ∈ P.Z1 H (P.ofChar μ) ↔ ∑ i, f (R.r i) * c (R.x i) = 0 ∧ ∀ g : H, c g = ∑ i, f (R.u g i) * c (R.x i) := by
  obtain ⟨_, hf⟩ : ∃ _ : Algebra Λ (Qp p), ∀ x, algebraMap Λ (Qp p) x = f x := ⟨f.toAlgebra, fun _ => rfl⟩
  simp only [z1_iff_cc f hp hμ hf, ← hf, ← Algebra.smul_def]
  exact ⟨R.sol, fun h => funext h.2 ▸ R.cc_sum _ h.1⟩

open LocalPair in
theorem exists_gram (z : P.Roots p) (odd : p ≠ 2) (o : IsOpen (H : Set (PadicHodge.Γ p))) (cont : IsCont Λ X) (one : ∀ g, X g - 1 ∈ maximalIdeal Λ)
    (R : DemushkinPresentation (Fin (H.index + 2)) X) (ch : P.IsChar H μ) :
    ∃ (x : Fin (H.index + 2) → H) (B : _ → _ → Λ) (u : PadicHodge.Γ p → Λ), ∀ s c Ω, IsExpAt z H (epsL / μ) s c Ω → c ∈ P.Z1 H (P.ofChar (epsL / μ)) →
      ∀ h ∈ P.Z1 H (P.ofChar μ), expStar z μ s h = ∑ i, (f (u s) : ℂ_[p]) * (c (x i) / Ω) * ∑ j, (f (B i j) : ℂ_[p]) * h (R.x j) := by
  obtain ⟨K, w, e, hw, he⟩ := FamDual.exists_place o
  have : CompactSpace H := e.toHomeomorph.compactSpace
  have hε (g : LG K w) : epsA Λ (g : 𝔾 p) = X (e g) * FamDual.dag X (e g) := by rw [mul_dagger_eq_cyclotomic, epsA_eq_map_eps hp (algebraMap _ _), he]; rfl
  have cont' : IsCont Λ (FamDual.dag X) := IsCont.mul (((isCont_epsA hp).comp (map_continuous e.symm)).congr fun g => by rw [hε, mul_dagger_eq_cyclotomic, e.apply_symm_apply])
    (cont.comp continuous_inv)
  obtain ⟨y, r, u, h1, h2, h3⟩ := Demushkin.exists_pres (ε := FamDual.cyc H Λ) (LocEuler.euler_char hp o (FamDual.dag X) fun j => by simpa using isCont_self_iff.1 cont' j 1)
    fun g => by rw [dagger_apply, ← mul_sub_one]; exact Ideal.mul_mem_left _ _ (one _)
  obtain ⟨B, hB⟩ := FamDual.exists_matrix e hp hε R (Mod.pr ⟨y, r, u, h1, h2, h3⟩)
  choose u hu using pair_exp z odd o hw e fun g => by rw [he]; rfl
  refine ⟨y, B, fun s => algebraMap ℤ_[p] Λ (u s), fun s c Ω ex mc h mh => ?_⟩
  have fin := finite_range f
  obtain ⟨_, hf⟩ : ∃ _ : Algebra Λ (Qp p), ∀ x, algebraMap Λ (Qp p) x = f x := ⟨f.toAlgebra, fun _ => rfl⟩
  have : IsScalarTower ℤ_[p] Λ (Qp p) := .of_algebraMap_eq (by simp [hf])
  obtain ⟨two, eq⟩ := hB (Qp p) _ _ ((z1_iff_cc f hp (fun a => by
    rw [Pi.div_apply, Units.val_div_eq_div_val, div_eq_iff (μ a).ne_zero, hμ, mul_comm, ← _root_.map_mul, mul_dagger_eq_cyclotomic, cyc_apply, f.commutes]; rfl) hf c).1 mc)
    ((z1_iff_cc f hp hμ hf h).1 mh)
  rw [← inv_padic (by rwa [show IsScalarTower.toAlgHom ℤ_[p] Λ (Qp p) = f from AlgHom.ext hf]) two, ← FamDual.pair_eq] at eq
  rw [← hu s μ c Ω ch ex h mh, eq]
  simp only [Algebra.smul_def, hf, PadicComplex.coe_eq, _root_.map_mul, map_sum, f.commutes, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end

variable (A : Rec.Ab K 𝒢) {χ : Rec.Char p 𝒢} {μ : PadicAbsoluteGaloisGroup₂ p → (Qp p)ˣ} {z : P.Roots p} {a : ℕ} {s : Fin a → PadicAbsoluteGaloisGroup₂ p} {k : Rec.Emb p K → ℤ}

scoped instance compact : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact

def IsMu (χ : Rec.Char p 𝒢) (μ : PadicAbsoluteGaloisGroup₂ p → (Qp p)ˣ) : Prop := ∀ g : K.fixingSubgroup, μ g = χ (A.gal g)

theorem exists_mu (χ) : ∃ μ, IsMu A χ μ := (Subtype.val_injective.surjective_comp_right fun g => χ (A.gal g)).imp fun _ h => congrFun h

variable (K) in
abbrev GaloisCommutatorSubgroup : Type := commutator K.fixingSubgroup

abbrev dt (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) (g : Fin a → GaloisCommutatorSubgroup K) : ℂ_[p] := (Matrix.of fun i j => e i (g j).1.1).det

def Fine (χ : Rec.Char p 𝒢) (k : Rec.Emb p K → ℤ) : Prop :=
  (∃ y ≠ 0, Rec.smooth (χ.on A.art) k y ≠ 1) ∧ ∀ μ, IsMu A χ μ → ¬ P.HasBePeriod K.fixingSubgroup (P.ofChar μ)

variable {A}

theorem hasWeights_of_eq_on_units {f : K → ℂ_[p]} (h : ∀ a : K, ‖a‖ = 1 → f a = Rec.algChar k a) : Rec.HasIntegerWeights f k :=
  eventually_of_mem ((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).mem_nhds (by simp)) fun a m => h a (mem_sphere_zero_iff_norm.1 m)

theorem hasWts_eps_div₂ (h : Rec.HasIntegerWeights (χ.on A.art) k) : Rec.HasIntegerWeights ((A.eps / χ).on A.art) (1 - k) := by
  filter_upwards [h, A.hasIntegerWeights_eps, eventually_ne_nhds (one_ne_zero' K)] with x h1 h2 x0
  rw [← mul_left_inj' ((map_ne_zero (χ.on A.art)).2 x0), ← Rec.Ops.on_mul, div_mul_cancel, h1, h2, ← Rec.Ops.algChar_add x0, sub_add_cancel]

namespace IsMu
variable (m : IsMu A χ μ)
include m

theorem dual : IsMu A (A.eps / χ) (epsL / μ) := fun g => by rw [Pi.div_apply, m, ← A.eps_gal]; rfl

theorem isChar : P.IsChar K.fixingSubgroup μ :=
  ⟨fun a x b y => (m (⟨a, x⟩ * ⟨b, y⟩)).trans (by rw [_root_.map_mul, _root_.map_mul, ← m, ← m]), continuousOn_iff_continuous_restrict.2
    ((Units.continuous_val.comp (χ.comp A.gal).continuous).congr fun g => congrArg Units.val (m g).symm)⟩

theorem eq_eval_universalChar (g : K.fixingSubgroup) : μ g = at₀ χ (uc A g) := by rw [m]; exact (at_of χ _).symm

theorem sub_one_eq_cb (g : K.fixingSubgroup) : ((μ g - 1 : Qp p) : ℂ_[p]) = cb A χ g := by rw [m, UniformSpace.Completion.coe_sub]; rfl

theorem z1_iff (h) : h ∈ P.Z1 K.fixingSubgroup (P.ofChar μ) ↔ IsCharacterCocycle A χ fun g => h g := by
  obtain ⟨R⟩ := nonempty_universalCharacterModule A (Fintype.card_fin _)
  rw [z1_iff_sol _ (PComplete.mem_maximalIdeal p _) m.eq_eval_universalChar R.pr, isCharacterCocycle_iff R]
  simp only [← (algebraMap (Qp p) ℂ_[p]).injective.eq_iff, map_sum, _root_.map_mul, _root_.map_zero]; rfl

theorem exp {e} (E : A.IsExps z χ k s e) (i) : ∃ c Ω, IsExpAt z K.fixingSubgroup μ (s i) c Ω ∧ ∀ g : K.fixingSubgroup, e i g = c g / Ω := by
  obtain ⟨-, μ', c, Ω, hμ', w, ⟨j, n, x, y, e1, e2, e3, e4, e5, e6, e7⟩, hc⟩ := E.exp i
  refine ⟨c, Ω, ⟨j, n, x, y, e1, by rw [(A.hasWts_iff m).1 E.wts, ← w, e2], e3, e4, e5, e6, fun g h => ?_⟩, fun g => hc g g.2⟩
  rw [← e7 g h, hμ', m ⟨g, h⟩, Rec.Ab.toGal, dif_pos h]

theorem wt {e} (E : A.IsExps z (A.eps / χ) k s e) (i) : ∃ j : ℕ, P.wt μ (s i) = -j := by
  obtain ⟨j, hj⟩ := Int.le.dest (E.exp i).1
  have := hasWts_eps_div₂ E.wts
  rw [div_div_cancel] at this
  exact ⟨j, by simp [(A.hasWts_iff m).1 this, ← hj]⟩
end IsMu

variable (A z χ μ s) in
structure IsForms (c : Fin a → K.fixingSubgroup →₀ ℂ_[p]) : Prop where
  mu : IsMu A χ μ
  wt : ∀ i, ∃ j : ℕ, P.wt μ (s i) = -j
  val : ∀ i (h : PadicAbsoluteGaloisGroup₂ p → Qp p), (IsCharacterCocycle A χ fun g => h g) → Gal.val (c i) (fun g => (h g : ℂ_[p])) = expStar z μ (s i) h

theorem IsForms.kills {c} (F : IsForms A χ μ z s c) {t : Fin a → PadicAbsoluteGaloisGroup₂ p} {e} (E : A.IsExps z χ k t e) (i j) :
    Gal.val (c i) (Option.elim' (cb A χ) (fun j g => e j g.1) j) = 0 := by
  obtain ⟨n, w⟩ := F.wt i
  obtain _ | j := j
  · obtain ⟨L, Ω, -, h1, h2⟩ := expStar_linear z A.odd K.fixingSubgroup_isOpen F.mu.isChar w
    have := zc_cb_self (A := A) (χ := χ)
    rw [← funext F.mu.sub_one_eq_cb] at this ⊢
    refine (F.val i (fun g => μ g - 1) this).trans ?_
    rw [h2 _ ((F.mu.z1_iff _).2 this), h1 _ ⟨1, fun g _ => congrArg (· - 1) (_root_.mul_one (μ g).1).symm⟩]; simp
  · obtain ⟨h, Ω, ex, eq⟩ := F.mu.exp E j
    have := F.val i h ((F.mu.z1_iff _).1 (ex.mem z A.odd K.fixingSubgroup_isOpen F.mu.isChar))
    rw [ex.expStar z A.odd K.fixingSubgroup_isOpen F.mu.isChar w] at this
    simp only [Gal.val, Finsupp.linearCombination_apply, Finsupp.sum, Option.elim'_some, eq, smul_eq_mul, ← mul_div_assoc, ← Finset.sum_div] at this ⊢
    rw [this, zero_div]

theorem exists_forms (m : IsMu A χ μ) {e} (E : A.IsExps z (A.eps / χ) k s e) {y} (hy : cb A (A.eps / χ) y ≠ 0) :
    ∃ c, IsForms A χ μ z s c ∧ ∀ h, ∃ (n : ℕ) (g : Fin n → Fin a → GaloisCommutatorSubgroup K) (b : Fin n → ℂ_[p]),
      cb A (A.eps / χ) y ^ a * pl c h = ∑ l, dt e (g l) * b l ∧ ((∀ j g, ‖h j g‖ ≤ 1) → ∀ l, ‖b l‖ ≤ 1) := by
  obtain ⟨R⟩ := nonempty_universalCharacterModule A (k := Fin (K.fixingSubgroup.index + 2)) (by simp [K.finrank_eq_fixingSubgroup_index])
  obtain ⟨x, B, u, H⟩ := exists_gram _ (PComplete.mem_maximalIdeal p _) m.eq_eval_universalChar z A.odd K.fixingSubgroup_isOpen (isCont_uc A)
    (fun g h => (h.map (atC 1)).ne_zero (by rw [_root_.map_sub, evalChar_universalChar]; simp)) R.pr m.isChar
  obtain ⟨c, hc⟩ : ∃ c : Fin a → K.fixingSubgroup →₀ ℂ_[p], ∀ i h, Gal.val (c i) h =
      atC χ (u (s i)) / cb A (A.eps / χ) y * ∑ l, e i (commutatorOf y (x l)).1.1 * ∑ j, atC χ (B l j) * h (R.x j) :=
    ⟨fun i => (atC χ (u (s i)) / cb A (A.eps / χ) y) • ∑ l, e i (commutatorOf y (x l)).1.1 • ∑ j, .single (R.x j) (atC χ (B l j)), fun i h => by
      simp only [Gal.val, _root_.map_smul, map_sum, Finsupp.linearCombination_single, smul_eq_mul]⟩
  refine ⟨c, ⟨m, m.wt E, fun i h zh => ?_⟩, fun h => ?_⟩
  · have m' := m.dual
    generalize (epsL / μ : PadicAbsoluteGaloisGroup₂ p → (Qp p)ˣ) = ν at m' H
    obtain ⟨v, Ω, ex, eq⟩ := m'.exp E i
    have ex' : IsExpAt z K.fixingSubgroup ν (s i) (fun g => v g - v y / (ν y - 1) * (ν g - 1)) Ω :=
      (ex.iff z A.odd K.fixingSubgroup_isOpen m'.isChar).2 ⟨1, one_ne_zero, (_root_.one_mul Ω).symm, -(v y / (ν y - 1)), fun g _ => by
        change v g - _ - 1 * v g = (ν g).1 * -(v y / (ν y - 1)) - _; ring⟩
    rw [H _ _ _ ex' (ex'.mem z A.odd K.fixingSubgroup_isOpen m'.isChar) h ((m.z1_iff h).2 zh), hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [(isCocycle_iff.1 (E.exp i).isCocycle).apply_commutatorOf, coe_at]
    simp only [eq, ← m'.sub_one_eq_cb, PadicComplex.coe_eq, _root_.map_sub, _root_.map_mul, map_div₀] at hy ⊢
    field_simp
  obtain ⟨n, J, binet⟩ := Rec.exists_minors ℂ_[p] (Fin a) (Fin (K.fixingSubgroup.index + 2))
  refine ⟨n, fun t j => commutatorOf y (x (J t j)), fun t => (∏ i, atC χ (u (s i))) * (Matrix.of fun l i => ∑ j, atC χ (B (J t l) j) * h i (R.x j)).det, ?_, fun b l => ?_⟩
  · have := det_mul_column (fun i => atC χ (u (s i)) / cb A (A.eps / χ) y) (.of fun i t => ∑ l, e i (commutatorOf y (x l)).1.1 * ∑ j, atC χ (B l j) * h t (R.x j))
    simp only [of_apply, ← hc] at this
    rw [pl, this, Finset.prod_div_distrib, Fin.prod_const, ← _root_.mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hy)]
    simp only [mul_left_comm (dt _ _), ← Finset.mul_sum]
    refine congrArg _ (Eq.trans ?_ (binet (detRowAlternating (n := Fin a) (R := ℂ_[p])) (fun l t => ∑ j, atC χ (B l j) * h t (R.x j)) fun i l => e i (commutatorOf y (x l)).1.1).symm)
    exact congrArg (detRowAlternating (n := Fin a) (R := ℂ_[p])) (by funext i t; rw [Finset.sum_apply]; rfl)
  · exact (Rec.padicComplexIntegers₄ p).mul_mem (prod_mem fun _ _ => norm_atC_le_one _ _) (Rec.Ops.det_mem _ fun _ _ => by
      rw [of_apply]; exact (Rec.padicComplexIntegers₄ p).sum_mem fun _ _ => mul_mem (norm_atC_le_one _ _) (b _ _))

theorem IsForms.indep {c} (F : IsForms A χ μ z s c) (inj : Injective (Rec.emb K ∘ s)) (f : Fine A (A.eps / χ) k) :
    ∃ h, (∀ j, IsCharacterCocycle A χ (h j)) ∧ pl c h ≠ 0 := by
  choose h m H using expStar_independent z A.odd K.fixingSubgroup_isOpen F.mu.isChar (s := s)
    (fun i j h => inj (AlgHom.ext fun x => congrArg (algebraMap (Qp p) ℂ_[p]) ((s i).symm_apply_eq.1 (h x)).symm)) (fun h => f.2 _ F.mu.dual h.1) F.wt
  simp only [F.mu.z1_iff] at m
  refine ⟨_, m, ?_⟩
  simp only [pl, fun i j => F.val i _ (m j)]
  rw [det_of_upperTriangular (M := .of fun i j => expStar z μ (s i) (h j)) fun i j l => (H j i).2 (ne_of_gt l)]
  exact Finset.prod_ne_zero_iff.2 fun i _ e => (H i i).1 e rfl

theorem exps_indep [Nonempty (Fin a)] {e} (E : A.IsExps z χ k s e) (inj : Injective (Rec.emb K ∘ s)) (f : Fine A χ k) : ∃ g : _ → GaloisCommutatorSubgroup K, dt e g ≠ 0 := by
  obtain ⟨χ, rfl⟩ : ∃ η, A.eps / η = χ := ⟨_, div_div_cancel _ _⟩
  obtain ⟨μ, m⟩ := exists_mu A χ
  obtain ⟨y, hy⟩ := exists_ne A E.char_ne_one
  rw [Rec.IwasawaFamilies.toC_one] at hy
  obtain ⟨c, F, H⟩ := exists_forms m E hy
  obtain ⟨h, -, ne⟩ := F.indep inj f
  obtain ⟨n, g, b, eq, -⟩ := H h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (eq.symm.trans_ne (mul_ne_zero (pow_ne_zero a hy) ne))
  exact ⟨_, left_ne_zero_of_mul hl⟩

variable (A) in
theorem eventually_fine (k) : ∀ᶠ χ : Rec.Char p 𝒢 in cofinite, Rec.HasIntegerWeights (χ.on A.art) k → Fine A χ k ∧ Fine A (A.eps / χ) (1 - k) := by
  suffices H : ∀ k, ∀ᶠ χ : Rec.Char p 𝒢 in cofinite, Rec.HasIntegerWeights (χ.on A.art) k → Fine A χ k by
    filter_upwards [H k, (div_right_injective (b := A.eps)).tendsto_cofinite.eventually (H (1 - k))] with χ a b h using ⟨a h, b (hasWts_eps_div₂ h)⟩
  intro k
  have h1 : {χ : Rec.Char p 𝒢 | ∀ y ≠ 0, Rec.smooth (χ.on A.art) k y = 1}.Subsingleton := fun χ a η b =>
    Rec.IwasawaFamilies.toC_ext (congrFun (A.artin_dense.equalizer (Rec.IwasawaFamilies.continuous_toC χ) (Rec.IwasawaFamilies.continuous_toC η) (funext fun u => by
      simpa only [Rec.Ops.on_unit _ _ u.ne_zero, Units.mk0_val, Function.comp_apply] using (eq_of_div_eq_one (a _ u.ne_zero)).trans (eq_of_div_eq_one (b _ u.ne_zero)).symm)))
  have h2 : {χ : Rec.Char p 𝒢 | Rec.HasIntegerWeights (χ.on A.art) k ∧ ∃ μ, IsMu A χ μ ∧ P.HasBePeriod K.fixingSubgroup (P.ofChar μ)}.Subsingleton :=
    fun χ ⟨w, μ, m, b⟩ η ⟨w', μ', m', b'⟩ => DFunLike.ext _ _ (A.gal_surj.forall.2 fun g => by
      rw [← m, ← m']
      exact eqOn_of_bePeriod A.odd K.fixingSubgroup_isOpen m.isChar m'.isChar (funext fun s => by rw [(A.hasWts_iff m).1 w, (A.hasWts_iff m').1 w']) b b' g.2)
  filter_upwards [h1.finite.eventually_cofinite_notMem, h2.finite.eventually_cofinite_notMem] with χ a b w
  exact ⟨by by_contra! h; exact a h, fun μ m h => b ⟨w, μ, m, h⟩⟩

variable (A) in
theorem exists_coset (k) : ∃ η : Rec.Char p 𝒢, ∀ θ, IsOfFinOrder θ →
    Rec.HasIntegerWeights ((η * θ).on A.art) k ∧ Fine A (η * θ) k ∧ Fine A (A.eps / (η * θ)) (1 - k) := by
  obtain ⟨η, hη⟩ := A.exists_hasIntegerWeights k
  obtain ⟨U⟩ : Nonempty (Rec.Unif p K) := inferInstance
  obtain ⟨u, h1, h2, -⟩ := A.exists_unr U (c := p + 1) (by
    rw [add_sub_cancel_right, ← norm_algebraMap' ℂ_[p], _root_.map_natCast]; exact Rec.IwasawaFamilies.norm_p)
  have w (n : ℕ) : Rec.HasIntegerWeights ((η * u ^ n).on A.art) k := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [pow_succ, _root_.mul_assoc, add_zero] using Rec.Ops.hasIntegerWeights_mul A ih (hasWeights_of_eq_on_units (k := 0) (by simpa [Rec.algChar] using h2))
  let q := QuotientGroup.mk' (CommGroup.torsion (Rec.Char p 𝒢))
  have inf : ¬ IsOfFinOrder (q u) := fun h => by
    obtain ⟨n, n0, e⟩ := ((Rec.IwasawaFamilies.characterEvaluation (A.art (.mk0 _ U.ne))).isOfFinOrder ((QuotientGroup.eq_one_iff u).1 h.eq_one')).exists_pow_eq_one
    change u.toC _ ^ n = 1 at e
    rw [← Rec.Ops.on_unit _ _ U.ne, h1, PadicComplex.coe_eq, _root_.map_add, _root_.map_natCast, _root_.map_one] at e
    have : (p + 1) ^ n = 1 := by exact_mod_cast e
    simp [n0.ne', (Fact.out : p.Prime).ne_zero] at this
  obtain ⟨n, hn⟩ := (((mul_right_injective (q η)).comp (injective_pow_iff_not_isOfFinOrder.2 inf)).tendsto_cofinite.eventually
    ((eventually_cofinite.1 (eventually_fine A k)).image q).eventually_cofinite_notMem).exists
  refine ⟨η * u ^ n, fun θ h => ?_⟩
  have := Rec.Ops.hasIntegerWeights_mul A (w n) (A.hasIntegerWeights_of_finite h)
  rw [add_zero] at this
  exact ⟨this, by_contra fun b => hn ⟨_, fun c => b (c this), by simp [show q θ = 1 from (QuotientGroup.eq_one_iff θ).2 h]⟩⟩

end ArtinSoluble.L.CharacterCase.CocycleWedge
