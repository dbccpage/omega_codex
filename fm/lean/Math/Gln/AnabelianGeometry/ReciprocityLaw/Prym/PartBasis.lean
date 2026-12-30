import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Cocycles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.PartBasis
open Cocycles Filter Topology Module

theorem exists_compact_subring {C : Type} [Field C] [TopologicalSpace C] [IsTopologicalRing C]
    {p n : ℕ} [Fact p.Prime] (φ : ℤ_[p] →+* C) (hφ : Continuous φ) (hn : n ≠ 0) :
    ∃ A : Subring C, IsCompact (A : Set C) ∧ ∀ x, x ^ n = 1 → x ∈ A := by
  let _ := φ.toAlgebra
  have := continuousSMul_of_algebraMap ℤ_[p] C hφ
  have hmem {x : C} := Polynomial.mem_nthRootsFinset (x := x) hn.bot_lt 1
  refine ⟨(Algebra.adjoin ℤ_[p] (Polynomial.nthRootsFinset n (1 : C) : Set C)).toSubring, ?_,
    fun x hx => Algebra.subset_adjoin (hmem.2 hx)⟩
  exact Submodule.isCompact_of_fg (fg_adjoin_of_finite (Finset.finite_toSet _) fun x hx =>
    .of_pow hn.bot_lt ((hmem.1 hx).symm ▸ isIntegral_one (R := ℤ_[p])))

variable {K : Type} [Field K] {X : Extension K} {O : Subgroup X.E} {g p : ℕ} [Fact p.Prime]
  {a b : Fin g → O} {θ l : X.E → ℂ_[p]} {s : Fin g ⊕ Fin g}

theorem exists_presentation (hX : X.HasType g 0) (hg : 1 ≤ g) (hO : X.IsCover O) :
    ∃ a b : Fin (O.relIndex X.Δ * (g - 1) + 1) → O, IsSurfacePresentation a b Fin.elim0 := by
  obtain ⟨a, b, c, h, -⟩ := hX
  obtain rfl : c = Fin.elim0 := Subsingleton.elim _ _
  obtain ⟨a, b, h, -⟩ := AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType AbsoluteGrothendieck.CurveGroupType.openSubgroupHasType_holds X.Δ g a b _ hg
    (presentation_iff.1 h) (Extension.isCover_iff.1 hO).2
  obtain ⟨hrel, huniv⟩ := presentation_iff.2 h
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hO.le_Δ
  refine ⟨e ∘ a, e ∘ b, ?_, fun Q _ _ a' b' c' h' => ?_⟩
  · rw [← e.toMonoidHom.map_one, ← hrel, Layers.Cusps.map_surfaceWord]
    rfl
  · obtain ⟨f, ⟨hf, ha, hb, -⟩, hu⟩ := huniv Q a' b' c' h'
    refine ⟨f.comp e.symm.toMonoidHom,
      ⟨hf.comp_continuous e.symm.continuous, ha, hb, Subsingleton.elim _ _⟩, ?_⟩
    rintro f' ⟨hf, ha, hb, -⟩
    rw [← hu (f'.comp e.toMonoidHom) ⟨hf.comp_continuous e.continuous, ha, hb, Subsingleton.elim _ _⟩]
    rfl

theorem continuous_toMonoidHom (hθ : IsCharacter O θ) : Continuous hθ.toMonoidHom :=
  continuous_of_continuousAt_one _ <| EventuallyEq.continuousAt (y := 1) <|
    ((continuous_subtype_val.tendsto (1 : O)).eventually hθ.eventually_eq_one).mono fun x h => h x.2

theorem exists_generator_ne_one (hO : X.IsCover O) (h : IsSurfacePresentation a b Fin.elim0)
    (hθ : IsCharacter O θ) (hne : ∃ x ∈ O, θ x ≠ 1) : ∃ s, θ (Sum.elim a b s : O) ≠ 1 := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 hO.isCompact
  contrapose! hne
  exact fun x hx => generator_induction h (isClosed_eq (continuous_toMonoidHom hθ) continuous_const)
    hθ.map_one (fun _ _ => hθ.ker.mul_mem) hne ⟨x, hx⟩

def cocycle (l : X.E → ℂ_[p]) (d x : O) : ℂ_[p] := l (x * d * x⁻¹ * d⁻¹ : O)

theorem isCocycle_cocycle (hθ : IsCharacter O θ) (hl : l ∈ part θ) (d : O) :
    IsCocycle hθ.toMonoidHom (cocycle l d) := fun x y => by
  have h (x : O) : θ (x * d * x⁻¹ * d⁻¹ : O) = 1 := Cocycles.map_commutator hθ.toMonoidHom x d
  rw [cocycle, cocycle, cocycle, hθ.toMonoidHom_apply, ← hl.2.2 _ _ (hθ.ne_zero x.2), add_comm,
    ← hl.2.1.map_mul _ ((hθ.map_conj x.2 _).trans (h y)) _ (h x)]
  simp [mul_assoc]

theorem continuous_cocycle (hθ : IsCharacter O θ) (hl : l ∈ part θ) (d : O) :
    Continuous (cocycle l d) :=
  hl.2.1.continuousOn.comp_continuous (f := fun x : O => (x * d * x⁻¹ * d⁻¹).1) (by fun_prop)
    fun x => Cocycles.map_commutator hθ.toMonoidHom x d

theorem cocycle_of_eq_one (hθ : IsCharacter O θ) (hl : l ∈ part θ) (d : O) {x : O} (hx : θ x = 1) :
    cocycle l d x = (1 - θ d) * l x := by
  have := hl.2.1.map_mul x hx _ ((hθ.map_conj d.2 _).trans (hθ.ker.inv_mem hx))
  rw [hl.2.2 _ _ (hθ.ne_zero d.2), hl.2.1.map_inv (O := hθ.ker) hx, ← mul_assoc, ← mul_assoc] at this
  exact this.trans (by ring)

theorem exists_class (hθ : IsCharacter O θ) {c : O → ℂ_[p]} (hcont : Continuous c)
    (hc : IsCocycle hθ.toMonoidHom c) : ∃ l ∈ part θ, ∀ x : O, θ x = 1 → l x = c x := by
  obtain ⟨l, h₀, h₁⟩ : ∃ l : X.E → ℂ_[p], (∀ x, θ x ≠ 1 → l x = 0) ∧ ∀ x : O, θ x = 1 → l x = c x := by
    classical
    exact ⟨fun x => if h : θ x = 1 then c ⟨x, hθ.mem_of_eq_one h⟩ else 0, by simp +contextual,
      by simp +contextual⟩
  refine ⟨l, ⟨h₀, ⟨?_, fun x (hx : θ x = 1) y (hy : θ y = 1) => ?_⟩, fun d x hd => ?_⟩, h₁⟩
  · refine Set.image_preimage_eq_of_subset (f := ((↑) : O → X.E)) (s := {x | θ x = 1})
      (fun x hx => ⟨⟨x, hθ.mem_of_eq_one hx⟩, rfl⟩) ▸ ?_
    exact IsInducing.subtypeVal.continuousOn_image_iff.2 (hcont.continuousOn.congr h₁)
  · lift x to O using hθ.mem_of_eq_one hx
    lift y to O using hθ.mem_of_eq_one hy
    exact (h₁ (x * y) (hθ.ker.mul_mem hx hy)).trans (by simp [hc x y, h₁, hx, hy])
  · lift d to O using (hθ.ne_zero_iff d).1 hd
    by_cases hx : θ x = 1
    · lift x to O using hθ.mem_of_eq_one hx
      rw [h₁ x hx]
      exact (h₁ (d * x * d⁻¹) ((hθ.map_conj d.2 x).trans hx)).trans (hc.apply_conj d hx)
    · rw [h₀ x hx, mul_zero, h₀ _ ((hθ.map_conj d.2 x).trans_ne hx)]

abbrev Index (s : Fin g ⊕ Fin g) := {j // j ≠ s ∧ j ≠ s.swap}

theorem ne_swap (s : Fin g ⊕ Fin g) : s ≠ s.swap := by cases s <;> simp

theorem card_index (s : Fin g ⊕ Fin g) : Fintype.card (Index s) = 2 * g - 2 := by
  rw [Fintype.card_of_subtype {s, s.swap}ᶜ fun j => by simp, Finset.card_compl,
    Finset.card_pair (ne_swap s), Fintype.card_sum, Fintype.card_fin, two_mul]

def loop (a b : Fin g → O) (j : Index s) : O :=
  Sum.elim a b j * Sum.elim a b s * (Sum.elim a b j)⁻¹ * (Sum.elim a b s)⁻¹

theorem apply_loop (hθ : IsCharacter O θ) (j : Index s) : θ (loop a b j) = 1 :=
  Cocycles.map_commutator hθ.toMonoidHom _ _

theorem values_mem (hO : X.IsCover O) (h : IsSurfacePresentation a b Fin.elim0) {Z : Type}
    [Nonempty Z] {θ l : Z → X.E → ℂ_[p]} (hθ : ∀ z, IsCharacter O (θ z)) (hl : ∀ z, l z ∈ part (θ z))
    {P : AddSubgroup (Z → ℂ_[p])} (hP : IsClosed (P : Set (Z → ℂ_[p])))
    (hmul : ∀ x : O, ∀ v ∈ P, (θ · x) * v ∈ P)
    (hdiv : ∀ v, (fun z => 1 - θ z (Sum.elim a b s : O)) * v ∈ P → v ∈ P)
    (hloop : ∀ j : Index s, (l · (loop a b j)) ∈ P) {x : X.E} (hx : ∀ z, θ z x = 1) :
    (l · x) ∈ P := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 hO.isCompact
  lift x to O using (hθ (Classical.arbitrary Z)).mem_of_eq_one (hx _)
  have hc : IsCocycle (MonoidHom.pi fun z => (hθ z).toMonoidHom)
      fun x z => cocycle (l z) (Sum.elim a b s) x :=
    fun x y => funext fun z => isCocycle_cocycle (hθ z) (hl z) _ x y
  have := hc.apply_mem h (continuous_pi fun z => continuous_cocycle (hθ z) (hl z) _) hP hmul hdiv
    (fun j hj => ?_) x
  · simp only [fun z => cocycle_of_eq_one (hθ z) (hl z) (Sum.elim a b s) (hx z)] at this
    exact hdiv _ this
  obtain hs | rfl := ne_or_eq j s
  · exact hloop ⟨j, hs, hj⟩
  · convert P.zero_mem with z
    simpa [cocycle] using (hl z).2.1.map_one (O := (hθ z).ker)

theorem exists_class_single (hO : X.IsCover O) (h : IsSurfacePresentation a b Fin.elim0)
    (hθ : IsCharacter O θ) (hs : θ (Sum.elim a b s : O) ≠ 1) (i : Index s) :
    ∃ l ∈ part θ, ∀ j : Index s, l (loop a b j) = if j = i then 1 else 0 := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 hO.isCompact
  obtain ⟨n, hn, hpow⟩ := hθ.exists_pow_eq_one hO
  obtain ⟨A, hA, hmem⟩ := exists_compact_subring ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
    ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val) hn
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let χ : O →* A := hθ.toMonoidHom.codRestrict A fun x => hmem _ (hpow x x.2)
  obtain ⟨c, hcont, hc, hgen⟩ := exists_cocycle (θ := χ) h ((continuous_toMonoidHom hθ).subtype_mk _)
    (u := fun j => (if j = i then fox χ a b s.swap else 0) - if j = s.swap then fox χ a b i else 0)
    (by simp [-Fintype.sum_sum_type, mul_sub, mul_comm])
  obtain ⟨l, hl, hlc⟩ := exists_class hθ hcont.subtype_val fun x y => congrArg Subtype.val (hc x y)
  have h₁ : 1 - χ (Sum.elim a b s) ≠ 0 := sub_ne_zero.2 fun e => hs (congrArg Subtype.val e.symm)
  have h₂ : fox χ a b s.swap ≠ 0 := by
    obtain e | e := prym_lemma2 χ a b s <;> simpa only [e, neg_ne_zero] using h₁
  refine ⟨_, (part θ).smul_mem ((1 - χ (Sum.elim a b s)) * fox χ a b s.swap).1⁻¹ hl, fun j => ?_⟩
  rw [Pi.smul_apply, inv_smul_eq_iff₀ (by exact_mod_cast mul_ne_zero h₁ h₂), hlc _ (apply_loop hθ j),
    loop, hc.apply_commutator, hgen, hgen]
  by_cases e : j = i <;> simp [e, Subtype.val_inj, i.2.1.symm, i.2.2, j.2.2, ne_swap]

theorem exists_basis (hO : X.IsCover O) (h : IsSurfacePresentation a b Fin.elim0)
    (hθ : IsCharacter O θ) (hs : θ (Sum.elim a b s : O) ≠ 1) :
    ∃ B : Basis (Index s) ℂ_[p] (part θ), ∀ l j, B.repr l j = l.1 (loop a b j) := by
  let f : part θ →ₗ[ℂ_[p]] Index s → ℂ_[p] :=
    LinearMap.funLeft _ _ (fun j => (loop a b j : X.E)) ∘ₗ (part θ).subtype
  suffices hf : Function.Bijective f from ⟨.ofEquivFun (.ofBijective f hf), fun _ _ => rfl⟩
  refine ⟨(injective_iff_map_eq_zero f).2 fun l hl => Subtype.ext (funext fun x => ?_), fun v => ?_⟩
  · obtain hx | hx := ne_or_eq (θ x) 1
    · exact l.2.1 x hx
    exact congrFun (values_mem (Z := Unit) (P := ⊥) (s := s) hO h (fun _ => hθ) (fun _ => l.2)
      isClosed_singleton (by simp) (by simp [funext_iff, sub_eq_zero, hs.symm])
      (fun j => funext fun _ => congrFun hl j) fun _ => hx) ()
  · choose l hl hloop using exists_class_single hO h hθ hs
    exact ⟨∑ i, v i • ⟨l i, hl i⟩, funext fun j => by simp [f, hloop]⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.PartBasis
