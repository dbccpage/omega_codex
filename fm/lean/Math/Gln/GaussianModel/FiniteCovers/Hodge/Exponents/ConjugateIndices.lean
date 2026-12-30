import Gln.GaussianModel.FiniteCovers.Statement.HodgeExponents
import Gln.GaussianModel.FiniteCovers.Assembly.CuspForms
import Gln.GaussianModel.FiniteCovers.Assembly.Reciprocity
import Gln.GaussianModel.FiniteCovers.CuspForms.InfinitesimalCharacter
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.Main

noncomputable section
namespace FiniteCoverTheory.Hodge.Exponents
open NumberField Filter Automorphic.Standard Automorphic.Vectors FiniteCoverTheory.Forms Statement.Covers
open GaussianFoundations (Flow Lin World)
open GaussianFoundations.Ideles (Class primeClass archIdele)
open LanglandsGroupTheory (Labels)
open Statement (HasExponents satake HasEigenvalues)
open ComplexEmbedding (conjugate)
open scoped Classical ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {f : RankTwoForms.Statement.Eigenform F} {s t μ : (F →+* ℂ) → ℂ} {η : Class F →ₜ* Circle} {τ : F →+* ℂ}

def leg (τ : F →+* ℂ) (z : ℂ) := Statement.atEmbedding τ (2 / (InfinitePlace.mk τ).mult * z)

theorem embAt_leg (σ τ : F →+* ℂ) (z) : embAt σ (leg τ z) = (if σ = τ then z else 0) + if σ = conjugate τ then conj z else 0 := by
  have : ((InfinitePlace.mk τ).mult : ℂ) ≠ 0 := Nat.cast_ne_zero.2 InfinitePlace.mult_ne_zero
  simp only [leg, embAt_atEmbedding, map_mul, map_div₀, map_natCast, map_ofNat]
  split_ifs <;> field_simp <;> ring

theorem sum_leg (μ : _ → ℂ) (τ : F →+* ℂ) (z) : ∑ σ, μ σ * embAt σ (leg τ z) = μ τ * z + μ (conjugate τ) * conj z := by
  simp [embAt_leg, mul_add, Finset.sum_add_distrib]

theorem leg_conj (τ : F →+* ℂ) (z) : leg (conjugate τ) z = leg τ (conj z) := embAt_ext fun σ => by simp [embAt_leg, add_comm]

theorem localAdele_exp (τ : F →+* ℂ) (z) : localAdele τ (unitExp z) = (archIdele (expUnit (leg τ z))).1 := by
  have e (x) : Statement.infiniteAdele (F := F) x = GaussianFoundations.Ideles.withArch x 0 := rfl
  refine GaussianFoundations.Ideles.Adele.ext (embAt_ext fun σ => ?_) (by simp [localAdele, e])
  simp only [localAdele, e, map_add, map_one, GaussianFoundations.Ideles.arch_withArch, GaussianFoundations.Ideles.arch_archIdele, embAt_expUnit, embAt_leg, embAt_atEmbedding,
    InfinitePlace.mult, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  split_ifs <;> first | (exfalso; grind) | (simp [unitExp, Complex.exp_add]; try ring)

theorem type_leg (h : HasType η μ) (τ z) : η (archIdele (expUnit (leg τ z))) = unitaryExpCharacter (μ τ) z := by
  have re (z) : (μ τ * z + μ (conjugate τ) * conj z).re = 0 :=
    Real.exp_eq_one_iff _ |>.1 (by rw [← Complex.norm_exp, ← sum_leg, ← h, Circle.norm_coe])
  have : μ (conjugate τ) = -conj (μ τ) := by
    have a := re 1; have b := re .I
    apply Complex.ext <;> simp at a b ⊢ <;> linarith
  rw [h, sum_leg, this, unitaryExpCharacter, map_mul]; ring_nf

variable {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {Λ : Labels N F}
  {ι : QuaternionForms.WeilReal →ₜ* Z} {m : Z ⧸ Λ.group → ℂ} {d : ℕ} {g : Z}

variable (N ι) in
structure Usual : Prop where
  equipped : LanglandsGroupTheory.Equipped L
  absolute : LanglandsGroupTheory.IsAbsolute N
  inf : IsInfinite N ι

theorem roots_one (A : Matrix (Fin 1) (Fin 1) ℂ) : A.charpoly.roots = {A.trace} := by
  obtain ⟨x, e⟩ := Multiset.card_eq_one.1 (show A.charpoly.roots.card = 1 by simp [IsAlgClosed.card_roots_eq_natDegree])
  simp [Matrix.trace_eq_sum_roots_charpoly, e]

theorem exists_unitary {G : Type} [Group G] [TopologicalSpace G] {φ : G → ℂ} :
    Automorphic.IsChar d φ → ∃ ρ : G →ₜ* Matrix.unitaryGroup (Fin d) ℂ, ∀ x, (ρ x).1.trace = φ x :=
  fun ⟨ρ, c, u, e⟩ => ⟨⟨ρ.codRestrict _ u, c.subtype_mk _⟩, e⟩

theorem eq_atCoset {u} {x : Λ.group} : x.1 = g * ι (toWeil u) * g⁻¹ ↔ x = atCoset Λ ι g⁻¹ u := by
  rw [Subtype.ext_iff, show (atCoset Λ ι g⁻¹ u).1 = g⁻¹⁻¹ * _ * _ from rfl, inv_inv]

namespace Usual
variable (U : Usual N ι)
include U

theorem cover (Λ : Labels N F) (type : HasType η μ) : ∃ m, HasCover Λ ι η μ m :=
  exists_hasCover (((Join.represents_character U.equipped Θ η).absolute U.absolute).2 Λ) type

theorem pairs (h : ∀ σ, HasExponents f.φ σ (s σ) (t σ)) {ρ : Join.Unitary Λ.group d} (e : HasEigenvalues Λ ρ (satake f)) {ν}
    (w : HasExponentsOnCosets Λ ι (ρ · |>.1.trace) ν) (un : Unramified η) (cover : HasCover Λ ι η μ m) :
    ∑ c, (ν c).map (·, m c) = ∑ σ, Multiset.map (·, -μ σ) {-s σ, -t σ} := by
  obtain ⟨X, deep⟩ := exists_deep f
  obtain ⟨μ', type'⟩ := exists_type X.χ
  obtain ⟨m', cover'⟩ := U.cover Λ type'
  have map {I : Type} [Fintype I] (φ : ℂ × ℂ → ℂ) (u : I → Multiset _) : (∑ i, u i).map φ = ∑ i, (u i).map φ := map_sum (Multiset.mapAddMonoidHom φ) ..
  refine eq_of_lines <| .of_forall fun j => ?_
  have un : Unramified (η ^ j) := fun u m => by simp [un u m]
  have : ∑ c, (ν c).map (· + j * m c, m' c) = ∑ σ, Multiset.map (· + j * -μ σ, -μ' σ) {-s σ, -t σ} :=
    eq_of_lines <| (frequently_deep deep un).mono fun k deep => by
      simp only [map, Multiset.map_map]
      convert sum_twist U.inf h (LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩) e (ν := ν) (by simpa only [← Matrix.trace_eq_sum_roots_charpoly]) deep
        ((cover'.pow k).mul (cover.pow j)) using 3 <;> simp <;> ring
  simpa only [map, Multiset.map_map] using! congrArg (Multiset.map Prod.fst) this

theorem range_eq (un : Unramified η) (cover : HasCover Λ ι η μ m) (x) : (∃ c, m c = x) ↔ ∃ σ, -μ σ = x := by
  obtain ⟨f, -, -, -, h⟩ := exists_exponents (Automorphic.Existence.nonempty_eigenform F).some
  choose s t h using h
  obtain ⟨d, ρ, e⟩ := ((Join.represents_form U.equipped Θ f).absolute U.absolute).2 Λ
  obtain rfl : d = 2 := Join.dimension_eq e (by simp [satake])
  obtain ⟨ν, w, card⟩ := exists_hasExponentsOnCosets ι (Join.isChar_unitary ρ)
  have := congrArg (x ∈ Multiset.mapAddMonoidHom Prod.snd ·) (U.pairs h e w un cover)
  simp only [map_sum, Multiset.mem_sum] at this
  simpa [card, eq_comm (a := x)] using this

variable (Λ) in
theorem exists_label : ∃ label : Z ⧸ Λ.group ≃ (F →+* ℂ), ∀ {η μ m}, HasCover Λ ι η μ m → ∀ c, m c = -μ (label c) := by
  obtain ⟨η, μ, type, un, inj⟩ := exists_separating F
  obtain ⟨m, cover⟩ := U.cover Λ type
  choose label eq using fun c => (U.range_eq un cover _).1 ⟨c, rfl⟩
  refine ⟨.ofBijective label ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun σ => ?_, ?_⟩), fun {χ ν n} has c => ?_⟩
  · exact ((U.range_eq un cover _).2 ⟨σ, rfl⟩).imp fun c e => inj (neg_injective ((eq c).trans e))
  · rw [Embeddings.card, ← Λ.index, Fintype.card_eq_nat_card]; rfl
  obtain ⟨j, ne, un'⟩ := exists_unramified χ
  obtain ⟨k, sep⟩ := (eventually_all.2 fun σ => eventually_separates (j * n c, m c) (j * -ν σ, -μ σ)).exists
  obtain ⟨σ, e⟩ := (U.range_eq (η := χ ^ j * η ^ k) (fun u m => by simpa [un u m] using un' u m) ((has.pow j).mul (cover.pow k)) _).1 ⟨c, rfl⟩
  obtain ⟨a, b⟩ := Prod.mk.inj (sep σ (by simp at e ⊢; linear_combination -e))
  obtain rfl := inj (neg_injective ((eq c).trans b))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 ne) a

variable (Λ) in
def label := (U.exists_label Λ).choose

theorem label_spec : HasCover Λ ι η μ m → ∀ c, m c = -μ (U.label Λ c) := (U.exists_label Λ).choose_spec

theorem trace_eq {χ : Join.Unitary Λ.group 1} (e : HasEigenvalues Λ χ fun v => {(η (primeClass v) : ℂ)}) (g : Z) (z) :
    (χ (atCoset Λ ι g (unitExp z))).1.trace = (η (archIdele (expUnit (leg (U.label Λ g) z))) : ℂ)⁻¹ := by
  obtain ⟨μ, type⟩ := exists_type η
  obtain ⟨m, cover⟩ := U.cover Λ type
  obtain ⟨ψ, c, w, k⟩ := cover.2
  obtain ⟨ρ, tr⟩ := exists_unitary c
  rw [Join.trace_eq e (ρ' := ρ) (k.mono fun v k u f => by rw [roots_one, tr, k u f]), tr, w, type_leg type]
  simp [waves_apply, U.label_spec cover, unitaryExpCharacter, ← Complex.exp_neg, neg_add_eq_sub]

theorem hasLabel_iff : HasLabel Λ ι g τ ↔ U.label Λ ↑g⁻¹ = τ := by
  constructor
  · intro h
    obtain ⟨η, μ, type, -, inj⟩ := exists_separating F
    obtain ⟨d, χ, e⟩ := ((Join.represents_character U.equipped Θ η).absolute U.absolute).2 Λ
    obtain rfl : d = 1 := Join.dimension_eq e (by simp)
    refine inj (exponentialCharacter_injective (funext fun z => inv_injective ?_))
    rw [← type_leg type, ← type_leg type, ← U.trace_eq e]
    exact h η χ e _ _ _ (eq_atCoset.2 rfl) (localAdele_exp τ z).symm
  · rintro rfl η χ e u x y a b
    obtain ⟨z, rfl⟩ := unitExp_surjective u
    rw [eq_atCoset.1 a, U.trace_eq e, Units.ext (b.trans (localAdele_exp ..))]

variable (Λ) in
theorem exists_hasLabel (τ) : ∃ g, HasLabel Λ ι g τ := ⟨((U.label Λ).symm τ).out⁻¹, U.hasLabel_iff.2 (by simp)⟩

theorem parameters (h : ∀ σ, HasExponents f.φ σ (s σ) (t σ)) {ρ : Join.Unitary Λ.group d} (e : HasEigenvalues Λ ρ (satake f)) (g : Z) (z) :
    (ρ (atCoset Λ ι g (unitExp z))).1.trace = unitaryExpCharacter (-s (U.label Λ g)) z + unitaryExpCharacter (-t (U.label Λ g)) z := by
  obtain ⟨η, μ, type, un, inj⟩ := exists_separating F
  obtain ⟨m, cover⟩ := U.cover Λ type
  obtain ⟨ν, w, -⟩ := exists_hasExponentsOnCosets ι (Join.isChar_unitary ρ)
  have map {I : Type} [Fintype I] (φ : ℂ × ℂ → ℂ) (u : I → Multiset _) : (∑ i, u i).map φ = ∑ i, (u i).map φ := map_sum (Multiset.mapAddMonoidHom φ) ..
  have pairs := U.pairs h e w un cover
  rw [← (U.label Λ).sum_comp] at pairs
  have := congrArg (fun u => (u.map fun x : ℂ × ℂ => unitaryExpCharacter x.1 z * Set.indicator {-μ (U.label Λ g)} 1 x.2).sum) pairs
  simp only [map, Multiset.map_map, Multiset.sum_sum, Function.comp, Multiset.sum_map_mul_right, U.label_spec cover] at this
  exact (w g z).trans (by simpa [inj.eq_iff, waves_apply, Set.indicator_apply, Pi.single_apply] using this)

end Usual
end FiniteCoverTheory.Hodge.Exponents
