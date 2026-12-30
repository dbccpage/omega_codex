import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.InvariantMeasureSupport

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Density
open Density.Torelli hiding eventually_comp_aut_eq frequently_infinite_orbit

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P] {X : Curve p (PadicAlgCl p) P} {t : Character p P}

namespace Support

variable (X) in
theorem eventually_comp_aut_eq (hP : IsProSurfaceGroup p g P) : ∀ᶠ σ in localGalois p,
    ∀ s : Character p P, IsOpen (s.ker : Set P) → s ^ p ^ 2 = 1 → s.comp (X.aut σ).toMonoidHom = s := by
  have fin : {χ : P →* rootsOfUnity (p ^ 2) (PadicAlgCl p) | IsLocallyConstant χ}.Finite :=
    hP.toForms.finite_hom _
  have fix (χ : P →* rootsOfUnity (p ^ 2) (PadicAlgCl p)) (hχ : IsLocallyConstant χ) :
      ∀ᶠ σ in localGalois p, ∀ y, χ (y⁻¹ * X.aut σ y) = 1 :=
    localGalois_le_globalGalois (X.eventually_inv_mul_aut_mem ⟨χ.ker, hχ.isOpen_fiber 1⟩)
  filter_upwards [fin.eventually_all.2 fix] with σ h s hs pow
  refine MonoidHom.ext fun y => s.eq_iff.2 (congrArg Subtype.val <|
    h (s.codRestrict _ (DFunLike.congr_fun pow)) ?_ y)
  exact .desc _ Subtype.val (Character.isLocallyConstant hs) Subtype.val_injective

theorem frequently_infinite_orbit (hP : IsProSurfaceGroup p g P) (ht : IsOpen (t.ker : Set P))
    (weight : ∀ y, (∀ m, IsWeightOne X m → m y = 0) → t y = 1) {f : Character p P → PadicAlgCl p}
    (hf : IsIwasawa f) (ne : f t ≠ f 1) :
    ∃ᶠ τ in localGalois p, IsInertial τ ∧ ∀ i > 0, ∃ s : Character p P, IsOpen (s.ker : Set P) ∧
      f (s.comp (X.aut τ ^ i).toMonoidHom) ≠ f s := by
  contrapose! ne with finite
  obtain ⟨S, hS, h⟩ := (finite.and (eventually_comp_aut_eq X hP)).exists_mem
  refine apply_eq_apply_one hP f t (X.aut '' {σ ∈ S | IsInertial σ}) hf ht
    (Set.forall_mem_image.2 fun σ _ => X.continuous_aut σ)
    (Set.forall_mem_image.2 fun σ hσ => (h σ hσ.1).2)
    (Set.forall_mem_image.2 fun σ hσ => (h σ hσ.1).1 hσ.2)
    fun y hy => weight y fun m ⟨cont, add, twist⟩ => tateInertia p _ ?_
  filter_upwards [hS, twist] with σ hσ twist inertial
  have : m (X.aut σ y) = m y := apply_eq_of_fixesClass (hy _ ⟨σ, ⟨hσ, inertial⟩, rfl⟩)
    (.mk' (fun x => Multiplicative.ofAdd (m x)) add) (isClosed_eq (X := ℂ_[p]) cont continuous_const)
  simpa only [this] using twist y

end Support

theorem hasBigMonodromy_of_bigAtCharacter (hX : IsDeep X g) (big : BigAtCharacter X g) : HasBigMonodromy X := by
  have monsky := monsky hX.surface
  have magnus := magnusTrace hX.surface (le_trans (by decide) hX.six_le)
  obtain ⟨t₀, ht₀, ne₀, weight, gram₀⟩ := big
  have hg := hX.six_le
  have good : ∀ᶠ t in generic p P, IsOpen (t.ker : Set P) ∧ t ≠ 1 ∧
      HasGram (adjoint (memberTrace t)) ((2 * g - 2) ^ 2 - 1) (torelli X) := by
    filter_upwards [eventually_isOpen_ker, hX.surface.eventually_ne_one (by omega),
      eventually_hasGram monsky magnus ht₀ ne₀ gram₀] with t ht ne gram using ⟨ht, ne, gram ne⟩
  refine ⟨good.mono fun t ⟨ht, ne, gram⟩ => actsIrreducibly clifford hX ht ne gram,
    good.mono fun t ⟨ht, ne, gram⟩ _ => isFull clifford hX ht ne gram, ?_⟩
  have := Nat.le_self_pow two_ne_zero (2 * g - 2)
  obtain ⟨n, hn⟩ := exists_ne_of_hasGram (N := part X) gram₀ (by omega) ((2 * g - 2 : ℕ) ^ 2 - 1)
  obtain ⟨f, hf, one, eq⟩ := exists_iwasawa magnus n
  rw [← one, ← eq t₀ ht₀ ne₀] at hn
  refine ((Support.frequently_infinite_orbit hX.surface ht₀ weight hf hn).and_eventually
    (eventually_mem_galois X)).mono fun τ ⟨⟨inertial, moves⟩, hτ⟩ => ⟨inertial, fun i hi => ?_⟩
  obtain ⟨s, hs, moves⟩ := moves i hi
  rw [← show X.aut (τ ^ i) = X.aut τ ^ i from X.autHom.map_pow ⟨τ, hτ⟩ i] at moves
  have cont := X.continuous_aut (τ ^ i)
  filter_upwards [good, (tendsto_generic_comp (continuousAut _ cont).symm).eventually good,
    eventually_ne_comp monsky hf cont hs moves] with t ⟨ht, ne, gram⟩ ⟨ht', ne', _⟩ moved r b linked
  exact moved <| (eq t ht ne).trans <|
    (adjoint_eq_of_isLinked clifford hX ht ne gram b hτ linked n).trans (eq _ ht' ne').symm

end MainClauses.AnabelianReciprocity.ProP.Two
