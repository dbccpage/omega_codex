import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Cancellation
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {K F : Fld E} [B.Over K.G] {ι R G μ : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {S : K.Lev} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup μ] [TopologicalSpace μ] [IsFiniteZpModule p μ]

scoped instance : IsCNL (𝕀 R G) := {}

theorem edge_map {K : PField p} [FiniteDimensional ℚ_[p] K] {Λ Λ' A A' : Type} [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A]
    [CommRing A'] [IsCNL A'] {f : Λ →+* A} {f' : Λ' →+* A'} {r : MatRep K.fixingSubgroup ι Λ} (h : AtEdge f r) (φ : Λ →+* Λ') [IsLocalHom φ]
    (a : A →+* A') [IsLocalHom a] (e : ∀ x, a (f x) = f' (φ x)) (s : ∀ y, ∃ x, f' (φ x - y) ∈ nonunits A') : AtEdge f' (r.map φ) := by
  have N {x y} (m : f x ∈ nonunits A) (k : φ x = y) : f' y ∈ nonunits A' := k ▸ e x ▸ map_nonunit a _ m
  have M (g) (c : Λ) : r.map φ g - φ c • 1 = (r g - c • 1).map φ := by ext; simp [Matrix.one_apply, apply_ite φ]
  obtain ⟨χ, c, one, nil, ine, w, d, u⟩ := h.scalar
  refine ⟨h.cont.localHom φ, by simpa using map_nonunit a _ h.char, ⟨φ.toMonoidHom.comp χ, c.localHom φ, fun g => by simpa using map_nonunit φ _ (one g),
    fun g i k => N (nil g i k) (congrFun₂ ((Matrix.map_pow _ φ _).trans congr($((M g (χ g)).symm) ^ _)) i k), fun w d k => N (ine w d k) (by simp),
    w, d, by simpa [e] using u.map a⟩, h.finite.mono fun g ⟨c, m⟩ => ⟨φ c, fun i k => N (m i k) (by rw [M]; rfl)⟩, fun y u T m => ?_⟩
  choose s hs using s
  have E (y) : residue A' (f' (φ (s y))) = residue A' (f' y) := by simpa only [map_sub, sub_eq_zero] using (residue_eq_zero_iff _).2 (hs y)
  obtain ⟨n, b, k⟩ := h.curve (s y) (.of_map a _ (by rwa [← residue_ne_zero_iff_isUnit, e, E, residue_ne_zero_iff_isUnit])) (s T)
    fun u => ((maximalIdeal Λ').sub_mem_iff_left m).1 (fun u => hs T (u.map f')) (u.map φ)
  exact ⟨n, φ b, (residue_eq_zero_iff _).1 (by simpa only [map_sub, map_pow, map_mul, E] using (residue_eq_zero_iff _).2 (N k rfl))⟩

variable (x) (π : S.LevelClassGroup →ₜ* G)

def rep : MatRep K.G ι (𝕀 R G) := (universalTwist K.ε S.toCl.toMonoidHom x).map (push _ π).toRingHom
def cnd : Conds B K ι (𝔸 R G) := .map (push _ π).toRingHom (.map (glob (wildLev K) S) fun v => forms B t j v (cpt x v))

theorem push_inc (π : μ →ₜ* G) (u) : push _ π (inc R μ u) = inc R G (push _ π u) := push_mapCoeff ..

theorem rep_apply (g i k) : rep x π g i k = of _ (π (S.toCl g)) * algebraMap R⟦X⟧ _ (onePow R (unitLog₂ (K.ε g)) * algebraMap R R⟦X⟧ (x g i k)) := by
  rw [← push_of, ← (push _ π).commutes, ← map_mul]; rfl

theorem rep_map (φ : G →ₜ* μ) : (rep x π).map (push _ φ).toRingHom = rep x (φ.comp π) := MonoidHom.ext fun _ => Matrix.ext fun _ _ => push_push ..

theorem xi_utw_cnd_eq_push_Xi : xi ((inc R G).comp (push _ π).toRingHom) (universalTwist K.ε S.toCl.toMonoidHom x) S (cnd B t j x π) = push _ π (Xi B t j x S) := by
  rw [← show (push _ π).toRingHom.comp (inc R _) = (inc R G).comp (push _ π).toRingHom from RingHom.ext (push_inc π)]
  exact (map_xi ..).symm

theorem cnd_eq_of_eq_on_decomposition {π π' : S.LevelClassGroup →ₜ* G} (h : ∀ w ∈ pPlaces p, ∀ g : K.G, g.1 ∈ w.D → π (S.toCl g) = π' (S.toCl g)) : cnd B t j x π = cnd B t j x π' := by
  have : π.comp (S.art.comp ((wildLev K).mapH S le_rfl)) = π'.comp (S.art.comp ((wildLev K).mapH S le_rfl)) :=
    ContinuousMonoidHom.ext ((wildLev K).eq_of_loc _ _ fun w hw g hg => by
      change π (S.art ((wildLev K).mapH S le_rfl _)) = π' (S.art ((wildLev K).mapH S le_rfl _))
      rw [(wildLev K).levelNormHom_loc S le_rfl hw hg.2, S.artin_loc (S.isLevel.2 hw) ⟨g, hg.2⟩ hg.1]; exact h w hw _ hg.1)
  funext v i
  refine Finsupp.ext fun g => ?_
  simp only [cnd, Conds.map, Form.map, Finsupp.mapRange_apply, glob, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_push, this]

variable {x} (h : Small S x)
include h

theorem isRep_rep : (rep x π).IsRep (𝕀 R G) S.set := h.isRep_universalTwist₂.localHom _

theorem atEdge_and_isPos_cnd (v : B.PrimesAboveP K.K) : AtEdge (inc R G) (cpt (rep x π) v) ∧ IsPos t ((algebraMap R _).comp j) (inc R G) (cpt (rep x π) v) (cnd B t j x π v) := by
  have edge := edge_map (f' := inc R G) (h.atEdge B v) (push _ π).toRingHom (push _ π).toRingHom (push_inc π)
    fun y => ⟨algebraMap R⟦X⟧ _ (aug _ _ y), fun u => by simpa [inc, aug_mapCoeff] using u.map (aug _ G)⟩
  have := (h.isPos B t j v).map K.odd (h.atEdge B v) (push _ π).toRingHom (push _ π).toRingHom (RingHom.ext (push_inc π)) edge
  rw [← RingHom.comp_assoc, show (push _ π).toRingHom.comp (algebraMap R (𝕀 R S.LevelClassGroup)) = algebraMap R _ from
    ((push R⟦X⟧ π).restrictScalars R).comp_algebraMap] at this
  exact ⟨edge, this⟩

end ArtinAllFields.EF.MC.XiInduction
