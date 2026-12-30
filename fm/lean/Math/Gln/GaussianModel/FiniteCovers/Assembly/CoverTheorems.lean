import Gln.GaussianModel.FiniteCovers.MainStatements
import Gln.GaussianModel.FiniteCovers.Assembly.StageGroups
import Gln.GaussianModel.FiniteCovers.Assembly.TrivialLineAction
import Gln.GaussianModel.FiniteCovers.Assembly.ArtinRepresentations
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.PureSystems

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory FiniteCoverTheory.Statement Polynomial
open QuaternionForms (WeilReal)
open Maass.Legs (eventually_primesAbove)

variable {L L' : Lin} [World L] [World L'] [Integers.Large L] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z : Flow} {N : Cover Θ Z}
  {N' : Cover Θ' Z} {ι : WeilReal →ₜ* Z} {H : Subgroup Z} {d a : ℕ} {F : Type} [Field F] [NumberField F]

scoped instance instInfinitePlace_gaussianModel : Infinite (Ideles.Place F) :=
  have ⟨_, _, ⟨e⟩⟩ := exists_subfield F; (under e).infinite_iff.2 SlidingFunctions.Elliptic.infinite_primes

omit [Integers.Large L] in
theorem symm_id (m : IsMorphism N' N (.id Z)) : IsMorphism N N' (.id Z) := IsMorphism.symm (e := .refl Z) m

omit [Integers.Large L] in
theorem exists_pos (i : IsInfinite N ι) (t : ℝ) : ∃ u, Z.pos (ι (toWeil u)) = t :=
  ⟨.mk0 _ (Complex.exp_ne_zero (t / 2)), by simp [i.pos_toWeil, Complex.norm_exp, mul_div_cancel₀]⟩

theorem exists_moved (h : Equipped L) (abs : IsAbsolute N) (i : IsInfinite N ι) (Λ : Labels N F) {k : IntermediateField ℚ Motives.Qbar} [NumberField k]
    (e : k ≃+* F) : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (_ : Integers.Large L') (S : Stage L' Z) (Λ' : _),
      S.FrobeniusCompatibleLabels e Λ' ∧ IsInfinite S.E.toCover ι ∧ IsMorphism N S.E.toCover (.id Z) ∧ ∃ c : Λ'.group →ₜ* Λ.group, Function.Surjective c ∧
        (∀ {d} {ρ : Unitary Λ.group d} {a}, HasWeight ι ρ a → HasWeight ι (ρ.comp c) a) ∧
          ∀ {d} {ρ : Unitary Λ.group d} {α}, HasEigenvalues Λ ρ α → HasEigenvalues Λ' (ρ.comp c) α := by
  obtain ⟨L', _, _, _, S, -, m, named⟩ := exists_stage h abs
  have := S.ground.large
  obtain ⟨Λ', n⟩ := named F k e
  obtain ⟨g, c, onto, eq, same⟩ := exists_relabel m Λ Λ'
  exact ⟨L', _, _, _, this, S, Λ', n, i.map (symm_id m), symm_id m, c, onto, hasWeight_comp onto eq, same⟩

theorem components [FiniteCovers] : Covers.Components := fun _ _ _ _ _ _ _ h abs _ =>
  have ⟨_, _, _, _, S, _, m, _⟩ := exists_stage h abs
  ⟨_, S.T.surjective, galois_eq_one_iff (FiniteCovers.out S), fun _ => eventually_galois m⟩

theorem artin [FiniteCovers] : Covers.Artin := fun _ _ _ _ _ _ _ h abs i F _ _ Λ _ ρ _ eigen fin => by
  obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
  obtain ⟨_, _, _, _, _, S, _, n, -, -, c, -, -, same⟩ := exists_moved h abs i Λ e
  exact isArtin n (FiniteCovers.out S) (same eigen) (fin.subset (Set.range_comp_subset_range c ρ))

variable [FiniteCoverConverse.NoLegs]

theorem finite_of_still (h : Equipped L) (abs : IsAbsolute N) (i : IsInfinite N ι) (o : IsOpen (H : Set Z)) {ρ : Unitary H d} (s : Still ρ)
    (w : HasWeight ι ρ 0) : (Set.range ρ).Finite := by
  obtain ⟨_, _, _, _, S, -, m, -⟩ := exists_stage h abs
  have := S.ground.large
  exact FiniteCoverConverse.NoLegs.out (toRep o s 0) (i.map (symm_id m)) ((isAlgebraic_toRep i o s).2 w) rfl

theorem stiff (h : Equipped L) (abs : IsAbsolute N) (i : IsInfinite N ι) : Stiff ι := fun _ e pos _ =>
  finite_of_still (N := recast N e pos) h abs (i.map (isMorphism_recast N e pos).symm) isOpen_univ

theorem noFlow : Covers.NoFlow := fun _ _ _ _ _ _ _ h abs i _ _ _ _ o w => (stiff h abs i).still (exists_pos i) o w

theorem noLegs : Covers.NoLegs := fun _ _ _ _ _ _ _ h abs i _ _ _ o k =>
  have w := (hasWeight_zero o).2 k
  finite_of_still h abs i o (noFlow h abs i _ _ _ _ o w) w

theorem generation : Covers.Generation := fun _ _ _ _ Z _ ι h abs i => by
  refine closure_normalClosure (Set.range_subset_iff.2 fun u => mem_component fun H => by simpa using! conj_mem (H := H.1) H.isOpen (ι.comp toWeil) 1 u)
    (fun t => Set.exists_range_iff.2 (exists_pos i t)) fun d π k => ?_
  refine (noLegs h abs i ⊤ d (π.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩) isOpen_univ fun g u x e => ?_).subset
    (Set.range_subset_iff.2 fun z => ⟨⟨z, trivial⟩, rfl⟩)
  show π x.1 = 1
  rw [e, map_mul, map_mul, k _ ⟨u, rfl⟩, mul_one, map_inv, mul_inv_cancel]

variable [FiniteCoverConverse.PureIntegers]

theorem weil : Covers.Weil := fun _ _ _ _ _ _ _ h abs i F _ _ Λ _ _ ρ _ w eigen => by
  obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
  obtain ⟨_, _, _, _, _, S, Λ', -, j, -, c, -, weight, same⟩ := exists_moved h abs i Λ e
  exact (FiniteCoverConverse.PureIntegers.out j ((isAlgebraic_toRep i Λ'.isOpen (noFlow h abs i _ _ _ _ Λ'.isOpen (weight w))).2 (weight w))).isWeil (same eigen)

theorem compatible [FiniteCoverConverse.HasCompanions] : Covers.Compatible := fun _ _ _ _ _ _ _ h abs i F _ _ Λ d a ρ α w eigen => by
  obtain ⟨E, _, rational⟩ := weil h abs i F Λ d a ρ α w eigen
  obtain ⟨P, poly⟩ := (rational.mono fun v h => (mem_lifts (f := E.subtype) (polynomial α a v)).1
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h.1 i⟩, rfl⟩)).choice
  refine ⟨E, P, ‹_›, poly, fun ℓ _ μ => ?_⟩
  obtain ⟨j, inv⟩ : ∃ j : PadicAlgCl ℓ ≃+* ℂ, (j : PadicAlgCl ℓ →+* ℂ).comp μ = E.subtype := by
    obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
    obtain ⟨τ, e⟩ := SlidingFunctions.Relations.exists_automorphism (j.toRingHom.comp μ)
    exact ⟨j.trans τ.symm, RingHom.ext fun x => τ.symm_apply_eq.2 (e x).symm⟩
  obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
  obtain ⟨g, identifies⟩ := exists_identifies e
  obtain ⟨_, _, _, _, _, S, Λ', n, i', -, c, -, weight, same⟩ := exists_moved h abs i Λ e
  have s : Still (ρ.comp c) := noFlow h abs i _ _ _ _ Λ'.isOpen (weight w)
  obtain ⟨r, gal⟩ := FiniteCoverConverse.HasCompanions.galois j (FiniteCoverConverse.PureIntegers.out i' ((isAlgebraic_toRep i Λ'.isOpen s).2 (weight w))) n.mem_iff
  refine ⟨r.comp g, eventually_primesAbove.1 ?_⟩
  filter_upwards [gal, eventually_hasPolynomial n identifies r.1, eventually_primesAbove.2 (poly.and (same eigen))] with p gal has poly v m
  obtain ⟨z, u, cls, pow, f, has⟩ := has gal.1 v m
  have : (r (toGalois n u)).1.charpoly = (P v).map μ := map_injective (j : PadicAlgCl ℓ →+* ℂ) j.injective <| by
    rw [gal.2 z cls _ _ (congrArg S.T.galois pow), ← pow, charpoly_frob s a f ((poly v m).2 u f), Polynomial.map_map, inv, (poly v m).1]
  exact this ▸ has

end FiniteCoverTheory.Join
