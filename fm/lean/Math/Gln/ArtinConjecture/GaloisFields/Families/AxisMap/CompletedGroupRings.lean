import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharFieldExtFamilyAxis
open ArtinGalois.Fam (IsIwasawaUltralimit iwasawaAlgebraMap)

section lim
variable {O : Type} [CommRing O] {G G' : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  {p : ℕ}

theorem lim_const (y : ArtinSoluble.Iwasawa O G) : IsIwasawaUltralimit p (fun _ => y) y := fun U k =>
  Filter.Eventually.of_forall fun _ => by simp

theorem lim_add {x x' : ℕ → ArtinSoluble.Iwasawa O G} {y y' : ArtinSoluble.Iwasawa O G} (h : IsIwasawaUltralimit p x y) (h' : IsIwasawaUltralimit p x' y') :
    IsIwasawaUltralimit p (x + x') (y + y') := fun U k => by
  filter_upwards [h U k, h' U k] with n a b
  have e : (x + x') n - (y + y') = (x n - y) + (x' n - y') := by simp only [Pi.add_apply]; abel
  rw [e, map_add]; exact Ideal.add_mem _ a b

theorem lim_mul {x x' : ℕ → ArtinSoluble.Iwasawa O G} {y y' : ArtinSoluble.Iwasawa O G} (h : IsIwasawaUltralimit p x y) (h' : IsIwasawaUltralimit p x' y') :
    IsIwasawaUltralimit p (x * x') (y * y') := fun U k => by
  filter_upwards [h U k, h' U k] with n a b
  have e : (x * x') n - y * y' = (x n - y) * x' n + y * (x' n - y') := by simp only [Pi.mul_apply]; ring
  rw [e, map_add, map_mul, map_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ a) (Ideal.mul_mem_left _ _ b)

theorem lim_map {x : ℕ → ArtinSoluble.Iwasawa O G} {y : ArtinSoluble.Iwasawa O G} (h : IsIwasawaUltralimit p x y) (j : G →* G') (hj : Continuous j) :
    IsIwasawaUltralimit p (fun n => iwasawaAlgebraMap (RingHom.id O) j hj (x n)) (iwasawaAlgebraMap (RingHom.id O) j hj y) := fun V k => by
  let U : OpenSubgroup G := ⟨V.toSubgroup.comap j, V.isOpen'.preimage hj⟩
  filter_upwards [h U k] with n a
  have e : ∀ z, ArtinSoluble.Iwasawa.proj V (iwasawaAlgebraMap (RingHom.id O) j hj z) =
      ArtinSoluble.Iwasawa.levelMap O ⟨j, hj⟩ U V (fun g hg => hg) (ArtinSoluble.Iwasawa.proj U z) := fun z => by
    simp only [iwasawaAlgebraMap, RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_id]
    exact ArtinSoluble.Iwasawa.proj_push _ U V _ z
  rw [← map_sub, e]
  rw [Ideal.mem_span_singleton] at a ⊢
  obtain ⟨z, hz⟩ := a
  exact ⟨ArtinSoluble.Iwasawa.levelMap O ⟨j, hj⟩ U V (fun g hg => hg) z, by rw [hz, map_mul, map_pow, map_natCast]⟩

def limHom {R : Type} [CommRing R] (hu : ∀ x : ℕ → ArtinSoluble.Iwasawa O G, ∃! y, IsIwasawaUltralimit p x y)
    (F : ∀ n : ℕ, R →+* ArtinSoluble.Iwasawa O G) : R →+* ArtinSoluble.Iwasawa O G where
  toFun t := (hu fun n => F n t).choose
  map_one' := ((hu _).choose_spec.2 _ (by simpa using lim_const (p := p) (1 : ArtinSoluble.Iwasawa O G))).symm
  map_zero' := ((hu _).choose_spec.2 _ (by simpa using lim_const (p := p) (0 : ArtinSoluble.Iwasawa O G))).symm
  map_add' a b := ((hu _).choose_spec.2 _ (by
    have := lim_add (hu fun n => F n a).choose_spec.1 (hu fun n => F n b).choose_spec.1
    simp only [map_add]; exact this)).symm
  map_mul' a b := ((hu _).choose_spec.2 _ (by
    have := lim_mul (hu fun n => F n a).choose_spec.1 (hu fun n => F n b).choose_spec.1
    simp only [map_mul]; exact this)).symm

theorem limHom_spec {R : Type} [CommRing R] (hu : ∀ x : ℕ → ArtinSoluble.Iwasawa O G, ∃! y, IsIwasawaUltralimit p x y)
    (F : ∀ n : ℕ, R →+* ArtinSoluble.Iwasawa O G) (t : R) : IsIwasawaUltralimit p (fun n => F n t) (limHom hu F t) :=
  (hu fun n => F n t).choose_spec.1

theorem limHom_eq {R : Type} [CommRing R] (hu : ∀ x : ℕ → ArtinSoluble.Iwasawa O G, ∃! y, IsIwasawaUltralimit p x y)
    (F : ∀ n : ℕ, R →+* ArtinSoluble.Iwasawa O G) {t : R} {y : ArtinSoluble.Iwasawa O G} (h : IsIwasawaUltralimit p (fun n => F n t) y) :
    limHom hu F t = y :=
  ((hu fun n => F n t).choose_spec.2 y h).symm

end lim

section ev
variable {p : ℕ} [Fact p.Prime] {O : Subring (PadicAlgCl p)} {G : Type} [CommGroup G] [TopologicalSpace G]

def evU (η : G →* (PadicAlgCl p)ˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, η g = 1) :
    ArtinSoluble.Iwasawa O G →+* PadicAlgCl p :=
  (ArtinSoluble.Iwasawa.evalLevel O.subtype η U h).comp (ArtinSoluble.Iwasawa.proj U).toRingHom

theorem evU_of (η : G →* (PadicAlgCl p)ˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, η g = 1) (g : G) :
    evU (O := O) η U h (ArtinSoluble.Iwasawa.of O g) = η g := by
  change ArtinSoluble.Iwasawa.evalLevel _ η U h (ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of O g)) = _
  rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]

theorem evU_algebraMap (η : G →* (PadicAlgCl p)ˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, η g = 1) (o : O) :
    evU η U h (algebraMap O (ArtinSoluble.Iwasawa O G) o) = (o : PadicAlgCl p) := by
  change ArtinSoluble.Iwasawa.evalLevel _ η U h (ArtinSoluble.Iwasawa.proj U (algebraMap O _ o)) = _
  rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single]; simp

theorem norm_evalLevel_le_one (hO : ∀ o : O, ‖(o : PadicAlgCl p)‖ ≤ 1) (η : G →* (PadicAlgCl p)ˣ) (hf : IsOfFinOrder η)
    (U : OpenSubgroup G) (h : ∀ g ∈ U, η g = 1) (z : ArtinSoluble.Iwasawa.Level O U) :
    ‖ArtinSoluble.Iwasawa.evalLevel O.subtype η U h z‖ ≤ 1 := by
  induction z using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    rw [ArtinSoluble.Iwasawa.evalLevel_single]
    obtain ⟨m, hm, he⟩ := hf.exists_pow_eq_one
    have h1 : ‖((η g : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 ?_
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, he]; exact norm_one
    rw [norm_mul, h1, mul_one]; exact hO a
  | add x y hx hy =>
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem norm_evU_le_one (hO : ∀ o : O, ‖(o : PadicAlgCl p)‖ ≤ 1) (η : G →* (PadicAlgCl p)ˣ) (hf : IsOfFinOrder η)
    (U : OpenSubgroup G) (h : ∀ g ∈ U, η g = 1) (z : ArtinSoluble.Iwasawa O G) : ‖evU η U h z‖ ≤ 1 :=
  norm_evalLevel_le_one hO η hf U h _

theorem tendsto_evU_of_isIwasawaUltralimit (hp : ‖(p : PadicAlgCl p)‖ < 1) (hO : ∀ o : O, ‖(o : PadicAlgCl p)‖ ≤ 1)
    (η : G →* (PadicAlgCl p)ˣ) (hf : IsOfFinOrder η)
    (U : OpenSubgroup G) (h : ∀ g ∈ U, η g = 1) {x : ℕ → ArtinSoluble.Iwasawa O G} {y : ArtinSoluble.Iwasawa O G} (hl : IsIwasawaUltralimit p x y) :
    Tendsto (fun n => evU η U h (x n)) (hyperfilter ℕ : Filter ℕ) (𝓝 (evU η U h y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp
  filter_upwards [hl U k] with n hn
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hn
  have e : evU η U h (x n) - evU η U h y = (p : PadicAlgCl p) ^ k * ArtinSoluble.Iwasawa.evalLevel O.subtype η U h z := by
    rw [← map_sub]
    change ArtinSoluble.Iwasawa.evalLevel O.subtype η U h (ArtinSoluble.Iwasawa.proj U (x n - y)) = _
    rw [hz, map_mul, map_pow, map_natCast]
  rw [dist_eq_norm, e, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (norm_evalLevel_le_one hO η hf U h z)) hk

theorem dense_ev [IsTopologicalGroup G] [CompactSpace G] (x : ArtinSoluble.Iwasawa O G) (hx : x ≠ 0) :
    ∃ (η : G →* (PadicAlgCl p)ˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, η g = 1),
      IsOfFinOrder η ∧ evU η U h x ≠ 0 := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ArtinSoluble.Iwasawa.proj U x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (ArtinSoluble.Iwasawa.ext fun U => by rw [hc U, map_zero])
  let Q := G ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Q : ℕ) : PadicAlgCl p) := NeZero.charZero
  let v : Q → ((Q →* (PadicAlgCl p)ˣ) →* PadicAlgCl p) := fun q => (Units.coeHom _).comp (MonoidHom.eval q)
  have hv : Function.Injective v := by
    intro q r hqr
    by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q (PadicAlgCl p)
      (a := q / r) (by simpa [div_eq_one] using hne)
    refine hφ ?_
    rw [map_div, div_eq_one]
    exact Units.ext (DFunLike.congr_fun hqr φ)
  have li := (linearIndependent_monoidHom (Q →* (PadicAlgCl p)ˣ) (PadicAlgCl p)).comp v hv
  set z := ArtinSoluble.Iwasawa.proj U x with hz
  obtain ⟨φ, hφ⟩ : ∃ φ : Q →* (PadicAlgCl p)ˣ, (z.coeff.sum fun q a => (a : PadicAlgCl p) * v q φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : z.coeff.mapRange O.subtype O.subtype.map_zero = 0 := by
      refine linearIndependent_iff.1 li _ ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      funext φ
      simpa [Finsupp.sum, Finset.sum_apply] using hc φ
    exact hU (by
      apply MonoidAlgebra.coeff_injective
      ext q
      simpa using DFunLike.congr_fun h0 q)
  let η : G →* (PadicAlgCl p)ˣ := φ.comp (QuotientGroup.mk' U.toSubgroup)
  have hη : ∀ g ∈ U, η g = 1 := fun g hg => by
    have : (g : Q) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    show φ (g : Q) = 1
    rw [this, map_one]
  refine ⟨η, U, hη, ?_, fun he => hφ (Eq.trans ?_ he)⟩
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card Q, Nat.card_pos, MonoidHom.ext fun g => ?_⟩
    show φ (g : Q) ^ Nat.card Q = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  · change _ = ArtinSoluble.Iwasawa.evalLevel O.subtype η U hη z
    conv_rhs => rw [show z = z.coeff.sum fun q a => MonoidAlgebra.single q a from (MonoidAlgebra.sum_coeff_single z).symm]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | _ g => rw [ArtinSoluble.Iwasawa.evalLevel_single]; rfl

theorem ev_ext [IsTopologicalGroup G] [CompactSpace G] {x y : ArtinSoluble.Iwasawa O G}
    (h : ∀ (η : G →* (PadicAlgCl p)ˣ) (U : OpenSubgroup G) (hU : ∀ g ∈ U, η g = 1),
      IsOfFinOrder η → evU η U hU x = evU η U hU y) : x = y := by
  by_contra hne
  obtain ⟨η, U, hU, hf, hn⟩ := dense_ev (x - y) (sub_ne_zero.2 hne)
  exact hn (by rw [map_sub, h η U hU hf, sub_self])

end ev
end ArtinGaloisProofs.CharFieldExtFamilyAxis
