import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketBaseChange.RightHalfPlane
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
variable {π π₁ ρ : Form}

theorem place_surjective₄ (π : Form) : Function.Surjective π.pl := ArtinSoluble.Main.LayerFamilies.place_surjective₃ (k := π.K)

theorem place_eq_iff₂ (π : Form) {v w : QPlace} : π.pl v = π.pl w ↔ ∃ g ∈ π.G, g • v = w :=
  ArtinSoluble.C.Zeta.place_eq_iff_exists_smul π.K

theorem place_eq_of_le₅ (h : π₁.G ≤ π.G) {v w : QPlace} (e : π₁.pl v = π₁.pl w) : π.pl v = π.pl w := by
  obtain ⟨g, hg, e⟩ := (place_eq_iff₂ π₁).1 e
  exact (place_eq_iff₂ π).2 ⟨g, h hg, e⟩

theorem residueCard_place₂ (π : Form) (v : QPlace) : (LocalCorrespondence.lf (π.pl v)).q = v.char ^ resDeg π.G v :=
  ArtinSoluble.Main.LayerFamilies.absNorm_place (k := π.K)

theorem char_eq_of_same_place (π : Form) {v w : QPlace} (e : π.pl v = π.pl w) : v.char = w.char :=
  QPlace.char_eq_of_mem w.char_prime ((ArtinSoluble.Main.LayerFamilies.natCast_mem_place_iff (k := π.K) (v := v)).1 (by
    show ((w.char : ℕ) : 𝓞 π.K) ∈ (π.pl v).asIdeal
    exact e ▸ (ArtinSoluble.Main.LayerFamilies.natCast_mem_place_iff (k := π.K) (v := w)).2 w.char_mem))

theorem q_pow (h : π₁.G ≤ π.G) {v w : QPlace} (e : π.pl w = π.pl v) :
    (LocalCorrespondence.lf (π.pl v)).q ^ (resDeg π₁.G w / resDeg π.G w) = (LocalCorrespondence.lf (π₁.pl w)).q := by
  rw [← e, residueCard_place₂, residueCard_place₂, ← pow_mul, Nat.mul_div_cancel' (resDeg_dvd h w)]

theorem eval_comp_q (h : π₁.G ≤ π.G) {v w : QPlace} (e : π.pl w = π.pl v) (H : ℂ[X]) (s : ℂ) :
    (H.comp (X ^ (resDeg π₁.G w / resDeg π.G w))).eval (((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)) =
      H.eval (((LocalCorrespondence.lf (π₁.pl w)).q : ℂ) ^ (-s)) := by
  rw [eval_comp, eval_pow, eval_X, ← q_pow h e, Nat.cast_pow, ← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul]

theorem finite_image (π : Form) {T : Set QPlace} (h : (QPlace.char '' T).Finite) : (π.pl '' T).Finite :=
  ArtinSoluble.C.Zeta.finite_place_image π.K h

theorem mem_image_place {S : Set QPlace} (hS : ∀ g ∈ π.G, ∀ v ∈ S, g • v ∈ S) {v : QPlace} : π.pl v ∈ π.pl '' S ↔ v ∈ S := by
  refine ⟨?_, fun h => ⟨v, h, rfl⟩⟩
  rintro ⟨w, hw, e⟩
  obtain ⟨g, hg, rfl⟩ := (place_eq_iff₂ π).1 e
  exact hS g hg w hw

theorem exists_reps (π : Form) {A : Set QPlace} (hA : ∀ g ∈ π.G, ∀ v ∈ A, g • v ∈ A) (hf : (QPlace.char '' A).Finite) :
    ∃ R : Finset QPlace, (∀ v ∈ R, v ∈ A) ∧ Set.BijOn π.pl R (π.pl '' A) := by
  have hs := Function.rightInverse_surjInv (place_surjective₄ π)
  refine ⟨(finite_image π hf).toFinset.image (Function.surjInv (place_surjective₄ π)), fun v hv => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [Set.Finite.mem_toFinset, ← hs x] at hx
    exact (mem_image_place hA).1 hx
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [hs x]
    exact (Set.Finite.mem_toFinset _).1 hx
  · intro a ha b hb e
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    rw [hs x, hs y] at e
    rw [e]
  · intro x hx
    exact ⟨_, Finset.mem_image.2 ⟨x, (Set.Finite.mem_toFinset _).2 hx, rfl⟩, hs x⟩

def fib (π : Form) (π₁ : Form) (v : QPlace) : Set (RamanujanSelberg.Pl π₁.K) := π₁.pl '' {w | π.pl w = π.pl v}

theorem exists_fib (h : π₁.G ≤ π.G) (v : QPlace) :
    ∃ s : Finset QPlace, (∀ w ∈ s, π.pl w = π.pl v) ∧ Set.BijOn π₁.pl s (fib π π₁ v) :=
  exists_reps π₁ (A := {w | π.pl w = π.pl v})
    (fun g hg w (hw : π.pl w = π.pl v) => (π.place_smul₄ (h hg) w).trans hw)
    ((Set.finite_singleton v.char).subset (by rintro _ ⟨w, hw, rfl⟩; exact char_eq_of_same_place π hw))

def down (π π₁ : Form) (x : RamanujanSelberg.Pl π₁.K) : RamanujanSelberg.Pl π.K := π.pl (Function.surjInv (place_surjective₄ π₁) x)

theorem down_place (h : π₁.G ≤ π.G) (v : QPlace) : down π π₁ (π₁.pl v) = π.pl v :=
  place_eq_of_le₅ h (Function.surjInv_eq (place_surjective₄ π₁) _)

theorem down_iff (h : π₁.G ≤ π.G) {v : QPlace} {x : RamanujanSelberg.Pl π₁.K} : down π π₁ x = π.pl v ↔ x ∈ fib π π₁ v := by
  obtain ⟨w, rfl⟩ := place_surjective₄ π₁ x
  rw [down_place h]
  exact ⟨fun e => ⟨w, e, rfl⟩, by rintro ⟨u, hu, e⟩; exact (place_eq_of_le₅ h e).symm.trans hu⟩

def moveEquiv (h : ρ.G = π.G) : RamanujanSelberg.Pl π.K ≃ RamanujanSelberg.Pl ρ.K where
  toFun := down ρ π
  invFun := down π ρ
  left_inv x := by obtain ⟨v, rfl⟩ := place_surjective₄ π x; rw [down_place h.ge, down_place h.le]
  right_inv x := by obtain ⟨v, rfl⟩ := place_surjective₄ ρ x; rw [down_place h.le, down_place h.ge]

theorem moveEquiv_place (h : ρ.G = π.G) (v : QPlace) : moveEquiv h (π.pl v) = ρ.pl v := down_place h.ge v

theorem bijOn_move (h : ρ.G = π.G) {R : Finset QPlace} {T : Set QPlace} (hR : Set.BijOn π.pl R (π.pl '' T)) :
    Set.BijOn ρ.pl R (ρ.pl '' T) := by
  have e : ρ.pl = moveEquiv h ∘ π.pl := funext fun v => (moveEquiv_place h v).symm
  rw [e, Set.image_comp]
  exact ((moveEquiv h).injective.injOn.bijOn_image).comp hR

theorem finprod_bij {α : Type*} {β : Type*} {R : Finset α} {A : Set β} {g : α → β} (h : Set.BijOn g R A) (f : β → ℂ) :
    ∏ᶠ x ∈ A, f x = ∏ v ∈ R, f (g v) := by
  rw [← finprod_mem_coe_finset (fun v => f (g v)) R]
  exact (finprod_mem_eq_of_bijOn g h fun _ _ => rfl).symm

theorem finprod_fibres (h : π₁.G ≤ π.G) {T : Set QPlace} {R : Finset QPlace} (hRT : ∀ v ∈ R, v ∈ T)
    (hT : ∀ g ∈ π.G, ∀ v ∈ T, g • v ∈ T) (hR : Set.BijOn π.pl R (π.pl '' T)) (σ : QPlace → Finset QPlace)
    (hσ : ∀ v ∈ R, Set.BijOn π₁.pl (σ v) (fib π π₁ v)) (f : RamanujanSelberg.Pl π₁.K → ℂ) :
    ∏ᶠ x ∈ π₁.pl '' T, f x = ∏ v ∈ R, ∏ w ∈ σ v, f (π₁.pl w) := by
  have e : π₁.pl '' T = ⋃ v ∈ (R : Set QPlace), fib π π₁ v := by
    ext x
    simp only [Set.mem_iUnion₂, Finset.mem_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, e⟩ := hR.surjOn ⟨w, hw, rfl⟩
      exact ⟨v, hv, w, e.symm, rfl⟩
    · rintro ⟨v, hv, w, hw, rfl⟩
      refine ⟨w, ?_, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (place_eq_iff₂ π).1 (show π.pl v = π.pl w from hw.symm)
      exact hT g hg v (hRT v hv)
  rw [e, finprod_mem_biUnion ?_ R.finite_toSet fun v hv => (hσ v hv).image_eq ▸ (σ v).finite_toSet.image _,
    finprod_mem_coe_finset]
  · exact Finset.prod_congr rfl fun v hv => finprod_bij (hσ v hv) f
  · intro a ha b hb hab
    refine Set.disjoint_left.2 fun x hx hy => hab (hR.injOn ha hb ?_)
    rw [← (down_iff h).2 hx, ← (down_iff h).2 hy]

end ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
