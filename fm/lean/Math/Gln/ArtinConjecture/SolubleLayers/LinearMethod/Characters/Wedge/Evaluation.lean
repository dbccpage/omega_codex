import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.HodgeStar
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.Family
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.CauchyBinet
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.DeterminantForms
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CocycleWedge
open C Filter Function Matrix
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  {χ : Rec.Char p 𝒢}

theorem app_cat {G F : Type} [CommRing F] {a : ℕ} (d : (Option (Fin a ⊕ Fin a) → G) → F) (g : Option (Fin a) → G) (x : Fin a → G) :
    Gal.app d (cat (fun i => .single (g i) 1) fun i => .single (x i) 1) = d (cat g x) := by
  rw [← Gal.app_single (Δ := d)]; congr 1; funext i; obtain _ | _ | _ := i <;> rfl

open Mix in
theorem at_of (χ : Rec.Char p 𝒢) : ∀ g, at₀ χ (Iwasawa.of _ g) = χ g := by
  let ι : ℤ_[p] →+* 𝕌 p := Mix.emb.comp (algebraMap ℤ_[p] (Qp p))
  let _ := ι.toAlgebra
  have n : ∀ a : ℤ_[p], ‖ι a‖ = ‖a‖ := fun a => (Ultra.norm_const _).trans (norm_algebraMap' ℂ_[p] (a : ℚ_[p]))
  have : FaithfulSMul ℤ_[p] (𝕌 p) := (faithfulSMul_iff_algebraMap_injective _ _).2 (AddMonoidHomClass.isometry_of_norm _ n).injective
  have : Mix.Coef p ℤ_[p] := ⟨inferInstance, fun a => (n a).trans_le a.2, fun a h => (n a).trans_lt (PadicInt.mem_nonunits.1 h), fun _ => rfl⟩
  obtain ⟨F, h1, h2, -⟩ := PointsOnArcs.exists_pt_mem ℤ_[p] χ fun g => by
    rw [← norm_algebraMap' ℂ_[p], map_sub, map_one]; exact χ.norm_sub_one g
  let i : Qp p →ₐ[ℤ_[p]] 𝕌 p := ⟨Mix.emb, fun _ => rfl⟩
  let j := AlgEquiv.ofInjective i Mix.emb.injective
  obtain ⟨f, k⟩ : ∃ f : _ →ₐ[ℤ_[p]] Qp p, ∀ x, Mix.emb (f x) = F x :=
    ⟨j.symm.toAlgHom.comp (F.codRestrict _ (h2 i.range fun _ => ⟨_, rfl⟩)), fun x => congrArg Subtype.val (j.apply_symm_apply _)⟩
  exact Classical.epsilon_spec (p := fun f : _ →ₐ[ℤ_[p]] Qp p => ∀ g, f (Iwasawa.of ℤ_[p] g) = χ g) ⟨f, fun g => Mix.emb.injective ((k _).trans (h1 g))⟩

def atC (χ : Rec.Char p 𝒢) : Iwasawa ℤ_[p] 𝒢 →+* ℂ_[p] := (algebraMap (Qp p) ℂ_[p]).comp (at₀ χ).toRingHom

theorem coe_at (x) : (at₀ χ x : ℂ_[p]) = atC χ x := rfl
@[simp] theorem atC_of (g) : atC χ (Iwasawa.of _ g) = χ.toC g := congrArg (algebraMap (Qp p) ℂ_[p]) (at_of χ g)
theorem atC_algebraMap (a : ℤ_[p]) : atC χ (algebraMap _ _ a) = algebraMap ℚ_[p] ℂ_[p] a := congrArg (algebraMap (Qp p) ℂ_[p]) ((at₀ χ).commutes a)

open IsLocalRing in
scoped instance finRes : Finite (ResidueField (Iwasawa ℤ_[p] 𝒢)) := .of_injective _
  ((PadicInt.residueField (p := p)).injective.comp (ResidueField.map (Iwasawa.aug ℤ_[p] 𝒢 : Iwasawa ℤ_[p] 𝒢 →+* ℤ_[p])).injective)

scoped instance cnl : CA.IsCNL (Iwasawa ℤ_[p] 𝒢) := {}
scoped instance hasAug : Nonempty (Iwasawa ℤ_[p] 𝒢 →ₐ[ℤ_[p]] ℤ_[p]) := ⟨Iwasawa.aug ℤ_[p] 𝒢⟩

theorem norm_atC_le_one (χ : Rec.Char p 𝒢) (x) : ‖atC χ x‖ ≤ 1 := (PadicComplex.norm_extends p _).trans_le (D.BoundaryPointRing.pt_norm_le (at₀ χ) x)

variable (K) in
open Rec in
theorem atC_mem (x : Iwasawa ℤ_[p] 𝒢) : (atC · x) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) ∧ (x ∈ IsLocalRing.maximalIdeal _ → ∀ χ, ‖atC χ x‖ < 1) := by
  obtain ⟨φ, mem, h1, h2, h3⟩ : ∃ φ : Rec.Char p 𝒢 → Iwasawa ℤ_[p] 𝒢 →+* ℂ_[p], (∀ x, (φ · x) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) ∧
      (∀ g χ, φ χ (Iwasawa.of _ g) = χ.toC g) ∧ (∀ (a : ℤ_[p]) χ, φ χ (algebraMap _ _ a) = algebraMap ℚ_[p] ℂ_[p] a) ∧
      ∀ χ, ∀ a ∈ IsLocalRing.maximalIdeal _, ‖φ χ a‖ < 1 :=
    let ⟨Φ, h⟩ := Demushkin₂.exists_hom K 𝒢; ⟨fun χ => (Pi.evalRingHom _ χ).comp ((Subring.subtype _).comp Φ), fun x => (Φ x).2, h⟩
  suffices e : ∀ χ, atC χ x = φ χ x by simp only [e]; exact ⟨mem x, fun h χ => h3 χ x h⟩
  intro χ
  obtain ⟨f, hf⟩ : ∃ f : _ →+* padicComplexIntegers₄ p, ∀ x, (f x).1 = atC χ x := ⟨(atC χ).codRestrict (padicComplexIntegers₄ p) (norm_atC_le_one χ), fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ f : _ →+* padicComplexIntegers₄ p, ∀ x, (f x).1 = φ χ x := ⟨(φ χ).codRestrict (padicComplexIntegers₄ p) fun x => iwasawaFunctionRing₂.norm_le (mem x) χ, fun _ => rfl⟩
  obtain ⟨g₀, m⟩ := IwasawaFamilies.exists_max χ
  obtain ⟨J, _, hp, -, h⟩ := IwasawaFamilies.exists_ideal {f (Iwasawa.of _ g₀) - 1}
  rw [← hf, ← hg, Iwasawa.ringHom_ext' (F := f) (F' := g) J hp (fun g => J.mem_of_dvd (a := f (Iwasawa.of _ g₀) - 1) (IwasawaFamilies.dvd_iff.2 (by simpa [hf] using m g))
    (h _ (by simp) (by simpa [hf] using χ.norm_sub_one g₀))) (fun a => Subtype.ext (by rw [hf, hg, h2, atC_algebraMap]))
    fun a => Subtype.ext (by rw [hf, hg, h1, atC_of])]

variable (A : Rec.Ab K 𝒢) {k : Type} [Fintype k] [DecidableEq k]

abbrev uc : K.fixingSubgroup →* Iwasawa ℤ_[p] 𝒢 := (Iwasawa.of ℤ_[p]).comp A.gal.toMonoidHom

theorem evalChar_universalChar (g) : atC χ (uc A g) = χ.toC (A.gal g) := atC_of _

theorem atC_cyc (g) : atC χ (FamDual.cyc _ _ g) = A.eps.toC (A.gal g) :=
  (atC_algebraMap _).trans (congrArg (fun u : (Qp p)ˣ => (u.1 : ℂ_[p])) (A.eps_gal g)).symm

theorem isCont_uc : IsCont (Iwasawa ℤ_[p] 𝒢) (uc A) := by
  refine ((isCont_char_iff (χ := Iwasawa.univChar ℤ_[p] 𝒢)).2 fun j => ?_).comp A.gal.continuous
  obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒢 _ (PComplete.mem_maximalIdeal p ℤ_[p]) j
  rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU

theorem isCoc_iff {h} : IsUniversalCharCocycle A h ↔ FamDual.IsContinuousCocycle₂ (uc A) h := mem_cocycleFam (χ := uc A) (fun _ => rfl) _

variable (k) in
abbrev UniversalCharacterModule : Type := Mod k (uc A) (.span (Set.range fun g => uc A g - FamDual.cyc _ _ g))

theorem nonempty_universalCharacterModule (h : Fintype.card k = Module.finrank ℚ_[p] K + 2) : Nonempty (UniversalCharacterModule A k) := by
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  obtain ⟨x, r, u, h1, h2, h3⟩ := Demushkin.exists_pres (ε := FamDual.cyc _ _) (LocEuler.euler_char (PComplete.mem_maximalIdeal p _)
    K.fixingSubgroup_isOpen (uc A) fun j => by simpa using isCont_self_iff.1 (isCont_uc A) j 1)
    fun g hg => (hg.map (atC A.eps)).ne_zero (by rw [map_sub, evalChar_universalChar, atC_cyc A, sub_self])
  exact ⟨Mod.move ⟨x, r, u, h1, h2, h3⟩ (Fintype.equivFinOfCardEq (by rw [h, K.finrank_eq_fixingSubgroup_index])) 1⟩

def IsCharacterCocycle (χ : Rec.Char p 𝒢) (h : K.fixingSubgroup → ℂ_[p]) : Prop := (∀ a b, h (a * b) = h a + χ.toC (A.gal a) * h b) ∧ Continuous h

abbrev cb (χ : Rec.Char p 𝒢) : K.fixingSubgroup → ℂ_[p] := (fun g => χ.toC (A.gal g)) - 1

variable {A}

theorem isCocycle_iff {e} : Rec.IsCocycle K (A.toGal χ) e ↔ IsCharacterCocycle A χ fun g => e g := by
  have h (g : K.fixingSubgroup) : χ.toC (A.gal g) = A.toGal χ g := (Rec.UnitDeterminants.toGal_eq g.2).symm
  simp only [IsCharacterCocycle, h]
  exact ⟨fun k => ⟨fun a b => k.mul a a.2 b b.2, k.cont.comp_continuous continuous_subtype_val Subtype.prop⟩,
    fun k => ⟨fun a ha b hb => k.1 ⟨a, ha⟩ ⟨b, hb⟩, continuousOn_iff_continuous_restrict.2 k.2⟩⟩

theorem zc_cb_self : IsCharacterCocycle A χ (cb A χ) :=
  ⟨fun a b => by simp; ring, ((Rec.IwasawaFamilies.continuous_toC χ).comp (map_continuous A.gal)).sub continuous_const⟩

theorem zc_option_elim {σ : Type} {e : σ → _} (h : ∀ i, IsCharacterCocycle A χ (e i)) (j) : IsCharacterCocycle A χ (Option.elim' (cb A χ) e j) := j.rec zc_cb_self h

theorem zc_atC_of_isCocycle {h} (c : IsUniversalCharCocycle A h) : IsCharacterCocycle A χ fun g => atC χ (h g) :=
  have c := (isCoc_iff A).1 c
  ⟨fun a b => by simp only [c.mul, smul_eq_mul, map_add, map_mul, evalChar_universalChar],
    Zeta.Flip.Leg.Lin.continuous_val _ (norm_atC_le_one χ) (fun x h => (atC_mem K x).2 h χ) c.cont⟩

theorem isCharacterCocycle_iff (P : UniversalCharacterModule A k) (h) :
    IsCharacterCocycle A χ h ↔ ∑ i, atC χ (P.r i) * h (P.x i) = 0 ∧ ∀ g, h g = ∑ i, atC χ (P.u g i) * h (P.x i) := by
  rw [← P.field _ (norm_atC_le_one χ) fun x h => (atC_mem K x).2 h χ]; simp only [IsCharacterCocycle, evalChar_universalChar]

def commutatorOf {G : Type} [Group G] (a b : G) : commutator G := ⟨a * b * a⁻¹ * b⁻¹, Subgroup.commutator_mem_commutator trivial trivial⟩

theorem cb_commutator_eq_zero (g : commutator K.fixingSubgroup) : cb A χ g = 0 := by
  simp [show A.gal g = 1 from Abelianization.commutator_subset_ker A.gal.toMonoidHom g.2]

theorem IsCharacterCocycle.apply_commutatorOf {h} (c : IsCharacterCocycle A χ h) (a b) : h (commutatorOf a b) = cb A χ a * h b - cb A χ b * h a := by
  have := c.1 (CocycleWedge.commutatorOf a b) (b * a)
  rw [show (CocycleWedge.commutatorOf a b).1 * (b * a) = a * b by simp [CocycleWedge.commutatorOf, _root_.mul_assoc], c.1, c.1,
    show χ.toC (A.gal (CocycleWedge.commutatorOf a b)) = 1 from sub_eq_zero.1 (cb_commutator_eq_zero _)] at this
  simp only [Pi.sub_apply, Pi.one_apply]; linear_combination -this

theorem IsCharacterCocycle.val_mapDomain_com {h} (z : IsCharacterCocycle A χ h) (a) (c : _ →₀ ℂ_[p]) :
    Gal.val (c.mapDomain (CocycleWedge.commutatorOf a)) (fun g => h g.1) = cb A χ a * Gal.val c h - Gal.val c (cb A χ) * h a := by
  rw [Gal.val, Finsupp.linearCombination_mapDomain]
  simp only [Gal.val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Function.comp_apply, z.apply_commutatorOf, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (A) in
theorem exists_ne {η} (h : χ ≠ η) : ∃ g, χ.toC (A.gal g) - η.toC (A.gal g) ≠ 0 := by
  by_contra! e; exact h (Rec.IwasawaFamilies.toC_ext (A.gal_surj.forall.2 fun g => sub_eq_zero.1 (e g)))

theorem exists_dot (P : UniversalCharacterModule A k) (y : 𝒢) : ∃ t, ∀ χ, atC χ (P.r ⬝ᵥ t) = χ.toC y - A.eps.toC y := by
  obtain ⟨g, rfl⟩ := A.gal_surj y
  obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.1 (P.span.ge (Ideal.subset_span ⟨g, rfl⟩))
  exact ⟨t, fun χ => by rw [dotProduct_comm, dotProduct, ht, map_sub, evalChar_universalChar, atC_cyc A]⟩

theorem sum_proj (P : UniversalCharacterModule A k) (t) {h} (z : IsCharacterCocycle A χ h) (g) : ∑ l, h (P.x l) * atC χ (P.pr.proj t l g) = atC χ (P.r ⬝ᵥ t) * h g := by
  obtain ⟨a, b⟩ := (isCharacterCocycle_iff P h).1 z
  simp only [FamDual.DemushkinPresentation.proj, map_sub, _root_.map_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [mul_comm (h _), _root_.mul_assoc, ← Finset.mul_sum, a, ← b, MulZeroClass.mul_zero, sub_zero]

variable (A) in
theorem exists_proj (y : 𝒢) : ∃ (n : ℕ) (x : Fin n → K.fixingSubgroup) (E : Fin n → _), (∀ l, IsUniversalCharCocycle A (E l)) ∧
    ∀ χ h, IsCharacterCocycle A χ h → ∀ g, ∑ l, h (x l) * atC χ (E l g) = (χ.toC y - A.eps.toC y) * h g := by
  obtain ⟨P⟩ := nonempty_universalCharacterModule A (Fintype.card_fin _)
  obtain ⟨t, ht⟩ := exists_dot P y
  exact ⟨_, P.x, P.pr.proj t, fun l => (isCoc_iff A).2 (P.pr.cc_proj t l), fun χ h z g => by rw [sum_proj P t z, ht]⟩

theorem comm_iff {g} : g ∈ Rec.comm K ↔ ∃ c : commutator K.fixingSubgroup, c.1.1 = g := by
  rw [Rec.comm, ← Subgroup.map_subtype_commutator]
  exact ⟨fun ⟨c, a, b⟩ => ⟨⟨c, a⟩, b⟩, fun ⟨c, b⟩ => ⟨c, c.2, b⟩⟩

variable (A) in
theorem exists_comm (x) (y : 𝒢) : ∃ (n : ℕ) (c : Fin n → commutator K.fixingSubgroup) (E : Fin n → _), (∀ l, A.IsFamCocycle (E l)) ∧
    ∀ χ h, Rec.IsCocycle K (A.toGal χ) h → ∀ g ∈ Rec.comm K, ∑ l, h (c l).1.1 * E l χ g = cb A χ x * (χ.toC y - A.eps.toC y) * h g := by
  obtain ⟨n, c, E, hE, H⟩ := exists_proj A y
  choose F hF using fun l => Subtype.val_injective.surjective_comp_right (E l)
  obtain rfl := funext hF
  refine ⟨n, fun l => commutatorOf x (c l), fun l χ g => atC χ (F l g), fun l => ⟨fun χ => isCocycle_iff.2 (zc_atC_of_isCocycle (hE l)), fun _ _ => (atC_mem K _).1⟩, fun χ h z g m => ?_⟩
  obtain ⟨g, rfl⟩ := comm_iff.1 m
  rw [isCocycle_iff] at z
  simp only [Function.comp_apply] at H
  simp only [z.apply_commutatorOf, sub_mul _ _ (atC χ _), _root_.mul_assoc (cb A χ x), mul_right_comm _ (h x), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    H χ _ z, H χ _ zc_cb_self, cb_commutator_eq_zero]
  ring

variable {a : ℕ} {d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢} (hd : IsDet₀ A d) (rk : Module.finrank ℚ_[p] K = 2 * a)
include rk

theorem pos_of_rank : Nonempty (Fin a) := ⟨0, by have := Module.finrank_pos (R := ℚ_[p]) (M := K); omega⟩

include hd

theorem exists_universalCharacterModule_det : ∃ P : UniversalCharacterModule A (Unit ⊕ Option (Fin a ⊕ Fin a)), ∀ g, d g = (fromRows (.of fun _ => P.r) (.of fun i => P.u (g i))).det :=
  (nonempty_universalCharacterModule A (by simp; omega)).some.exists_det (fun _ => rfl) hd

theorem exists_vol (hχ : χ ≠ A.eps) : Nonempty (Vol (IsCharacterCocycle A χ) fun g => atC χ (d g)) := by
  obtain ⟨P, e⟩ := exists_universalCharacterModule_det hd rk
  let Q := P.move (Equiv.sumCongr (.refl _) (ix _ _)) 1
  refine vol_of_pres Q.x (fun i => atC χ (Q.r i)) (fun g i => atC χ (Q.u g i)) ?_ (fun i => by ext; simp [Q.one, Pi.single_apply]) (isCharacterCocycle_iff Q) fun g => ?_
  · by_contra! h
    obtain ⟨g, hg⟩ := exists_ne A hχ
    have : _ ∈ RingHom.ker (atC χ) := Ideal.span_le.2 (Set.range_subset_iff.2 h) (Q.span.ge (Ideal.subset_span ⟨g, rfl⟩))
    exact hg (by simpa only [RingHom.mem_ker, map_sub, evalChar_universalChar, atC_cyc A] using this)
  · rw [e, RingHom.map_det, ← det_submatrix_equiv_self (Equiv.sumCongr (.refl _) (ix _ _))]
    congr 1; ext (i | i) j <;> simp [Q, Mod.move]

theorem exists_expand (y : 𝒢) : ∃ (n : ℕ) (x : Fin n → Fin a → K.fixingSubgroup) (E : Fin n → Fin a → _), (∀ l i, IsUniversalCharCocycle A (E l i)) ∧
    ∀ χ ≠ A.eps, ∀ g c, ∑ l, pl c (fun j g => atC χ (E l j g)) * atC χ (d (cat g (x l))) =
      (χ.toC y - A.eps.toC y) ^ a * Gal.app (fun g => atC χ (d g)) (cat (fun i => .single (g i) 1) c) := by
  obtain ⟨n, x, E, hE, H⟩ := exists_proj A y
  obtain ⟨m, l, binet⟩ := Rec.exists_minors ℂ_[p] (Fin a) (Fin n)
  refine ⟨m, fun t j => x (l t j), fun t j => E (l t j), fun _ _ => hE _, fun χ hχ g c => ?_⟩
  have := pos_of_rank rk
  obtain ⟨h, z, e⟩ := (exists_vol hd rk hχ).some.exists_contr g
  have pt (x) : atC χ (d (cat g x)) = mn h x := by rw [← app_cat fun g => atC χ (d g), e]; simp [pl]
  simp only [pt, e]
  refine (binet (detRowAlternating (n := Fin a) (R := ℂ_[p])) (fun t j => h j (x t)) fun i t => Gal.val (c i) fun g => atC χ (E t g)).trans ?_
  refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans ((det_smul (.of fun i j => Gal.val (c i) (h j)) (χ.toC y - A.eps.toC y)).trans (by simp))
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply, of_apply, smul_eq_mul, Gal.val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_left_comm, ← H χ _ (z j), Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

end ArtinSoluble.L.CharacterCase.CocycleWedge
