import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.TwoVariableDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.EF.An.Two
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries MC
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {R R' : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing R'] [IsCNL R'] [PComplete p R'] {d : G →* Multiplicative ℤ_[p]}

instance instIsNoetherianRing : IsNoetherianRing (Two E R) := inferInstanceAs (IsNoetherianRing (Bdry _ _))
instance instFlat : Module.Flat R (Two E R) :=
  have : Module.Flat R R⟦X⟧ := Bdry.flat_of_pi (α := Unit →₀ ℕ) (LinearEquiv.refl R _)
  have : Module.Flat R (𝕀 R G) := .trans R R⟦X⟧ _
  have (I : Ideal (𝕀 R G)) (T : 𝕀 R G) : Module.Flat R (Bdry I T) := .trans R (𝕀 R G) _
  this _ _

namespace Aux
section
variable {A B : Type} [CommRing A] [IsNoetherianRing A] [CommRing B] {I : Ideal A} {T : A} {F F' : Bdry I T →+* B}

theorem hom_eq {J : Ideal B} [IsHausdorff J B] {φ : A →+* B} (le : I.map φ ≤ J) (F F' : Bdry I T →+* B) (h : ∀ a, F (algebraMap A _ a) = φ a)
    (h' : ∀ a, F' (algebraMap A _ a) = φ a) (x) : F x = F' x :=
  RingHom.congr_fun (Bdry.hom_ext J (fun a m => h a ▸ le (Ideal.mem_map_of_mem φ m)) fun a => (h a).trans (h' a).symm) x

theorem injective (φ : A →+* B) (h : ∀ a, F (algebraMap A _ a) = φ a) (pure : ∀ (n : ℕ) a, φ a ∈ I.map φ ^ n → a ∈ I ^ n) : Function.Injective F := by
  obtain rfl : F.comp (algebraMap A _) = φ := RingHom.ext h
  refine (injective_iff_map_eq_zero F).2 fun x z => Adic.eq_zero (Bdry.ideal I T) fun n => ?_
  obtain ⟨a, m, e⟩ := x.approx n
  refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ (Bdry.algebraMap_mem (pure n a ?_)))).1 e
  have := Ideal.mem_map_of_mem F e
  rwa [map_sub, z, zero_sub, neg_mem_iff, map_mul, Ideal.mul_unit_mem_iff_mem _ ((Bdry.isUnit_inv.pow m).map F), Ideal.map_pow, Bdry.ideal, Ideal.map_map] at this
end

variable (E R d)

abbrev diagonalIdeal : Ideal (𝕀 R G) := (maximalIdeal R).map (algebraMap R (𝕀 R G)) ⊔ augIdeal R⟦X⟧ {g | g ∈ E.D ∧ E.ℓ g = 1}
abbrev elt : 𝕀 R G := algebraMap R⟦X⟧ (𝕀 R G) X * (Iwasawa.of R⟦X⟧ E.γ - 1)

theorem map_I : (E.I R).map (mapCoeff G PowerSeries.C) = diagonalIdeal E R := by
  simp only [Edge.I, diagonalIdeal, Ideal.map_sup, Ideal.map_map, augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one, mapCoeff_of]
  rw [show (mapCoeff G PowerSeries.C).comp (algebraMap R _) = algebraMap R (𝕀 R G) from RingHom.ext (mapCoeff_algebraMap _)]

theorem inc_comp : (inc R G).comp (mapCoeff G PowerSeries.C) = mapCoeff G (algebraMap R (𝕆 R)) :=
  RingHom.ext fun a => (mapCoeff_mapCoeff _ _ a).trans (congrArg (mapCoeff G · a) (RingHom.ext 𝕆.of_C))

theorem I_eq : (E.I R).map (mapCoeff G (algebraMap R (𝕆 R))) = E.I (𝕆 R) := by
  simp only [Edge.I, Ideal.map_sup, 𝕆.maximalIdeal_eq, Ideal.map_map, augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one, mapCoeff_of]
  rw [show (mapCoeff G (algebraMap R (𝕆 R))).comp (algebraMap R _) = (algebraMap (𝕆 R) _).comp (algebraMap R _) from RingHom.ext (mapCoeff_algebraMap _)]

theorem map_inc : (diagonalIdeal E R).map (inc R G) = E.I (𝕆 R) := by rw [← map_I, Ideal.map_map, inc_comp, I_eq]

theorem map_edge : (diagonalIdeal E R).map ((algebraMap _ (E.𝔸 (𝕆 R))).comp (inc R G)) = Bdry.ideal _ _ := by rw [← Ideal.map_map, map_inc]; rfl

theorem pure (n : ℕ) (a) (h : inc R G a ∈ E.I (𝕆 R) ^ n) : a ∈ diagonalIdeal E R ^ n := by
  obtain ⟨l, ret, lin⟩ : ∃ l : 𝕆 R →+ R⟦X⟧, (∀ s, l (𝕆.of R s) = s) ∧ ∀ x r, l (x * algebraMap R _ r) = l x * .C r :=
    ⟨.mk' (fun x => .mk fun k => 𝕆.coeff k x) fun x y => by ext k; simp [(𝕆.isLinear_coeff _).map_add], fun s => by ext k; simp [𝕆.coeff_of],
      fun x r => by rw [mul_comm, ← Algebra.smul_def]; ext k; simp [(𝕆.isLinear_coeff _).map_smul, mul_comm]⟩
  have mul (y : MC.𝔸 R G) (x : Iwasawa R G) : mapAdd G l (y * mapCoeff G (algebraMap R _) x) = mapAdd G l y * mapCoeff G PowerSeries.C x := Iwasawa.ext fun U => by
    simp only [map_mul, proj_mapAdd, proj_mapCoeff]
    induction proj U x using Level.induction with
    | add _ _ a b => simp only [map_add, mul_add, a, b]
    | single g r => induction proj U y using Level.induction with
      | add _ _ a b => simp only [map_add, add_mul, a, b]
      | single => simp [lin]
  rw [← I_eq, ← Ideal.map_pow] at h
  obtain ⟨k, c, g, e⟩ := Submodule.mem_span_set'.1 h
  rw [show a = mapAdd G l (inc R G a) from ext_coeff fun U g => by rw [coeff_proj_mapAdd, inc, coeff_proj_mapCoeff, ret], ← e, map_sum, ← map_I, ← Ideal.map_pow]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨x, m, e⟩ := (g i).2
  rw [← e, smul_eq_mul, mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ m)

theorem onePow_mem (a : Multiplicative ℤ_[p]) : (onePow R a).1 - 1 ∈ maximalIdeal R⟦X⟧ := by
  have : coeff 0 (onePow R a).1 = 1 := (coeff_map (padicIntHom p R) 0 _).trans (by simp)
  rw [coeff_zero_eq_constantCoeff_apply] at this
  simp [isUnit_iff_constantCoeff, this]

theorem onePow_ne {a : Multiplicative ℤ_[p]} (h : a ≠ 1) : IsUnit (𝕆.of R ((onePow R a).1 - 1)) := by
  have := charP_residueField R (Fact.out : p.Prime)
  have : CharP (ResidueField R)⟦X⟧ p := charP_of_injective_ringHom C_injective p
  let f (x : ℤ_[p]) : (ResidueField R)⟦X⟧ := (onePow R (.ofAdd x)).1.map (residue R)
  have n : a.toAdd ≠ 0 := h
  have pw (x : ℤ_[p]) (k : ℕ) : f (x * p ^ k) - 1 = (f x - 1) ^ p ^ k := by
    rw [sub_pow_char_pow, one_pow, ← Nat.cast_pow, ← nsmul_eq_mul']; simp only [f, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
  rw [𝕆.isUnit_of, map_sub, map_one]
  change f a.toAdd - 1 ≠ 0
  rw [PadicInt.unitCoeff_spec n, pw]
  generalize PadicInt.unitCoeff n = u
  exact pow_ne_zero _ fun e => ((u.isUnit.map (padicIntHom p R)).map (residue R)).ne_zero (by simpa [f, onePow] using congrArg (coeff 1) e)

def tw : 𝕀 R G →+* 𝕀 R G :=
  ArtinAllFields.Pt.ofChr (algebraMap R⟦X⟧ (𝕀 R G)) ((Units.map (algebraMap R⟦X⟧ (𝕀 R G)).toMonoidHom).comp ((onePow R).comp d) * univChar _ G)

theorem small (g : G) : algebraMap _ (𝕀 R G) (onePow R (d g)).1 * Iwasawa.of _ g - 1 ∈ maximalIdeal (𝕀 R G) := fun u =>
  onePow_mem R (d g) (by simpa only [map_sub, map_mul, map_one, aug_of, AlgHom.commutes, mul_one, Algebra.algebraMap_self_apply] using u.map (aug R⟦X⟧ G))

theorem tw_alg (a : R⟦X⟧) : tw R d (algebraMap _ _ a) = algebraMap _ _ a := ArtinAllFields.Pt.ofChr_algebraMap _ a

theorem tw_of (g : G) : tw R d (Iwasawa.of _ g) = algebraMap _ (𝕀 R G) (onePow R (d g)).1 * Iwasawa.of _ g := by
  rw [tw, ArtinAllFields.Pt.ofChr_of]
  exacts [rfl, ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, small R d⟩]

theorem tw_bij : Function.Bijective (tw R d) := by
  have m := PComplete.mem_maximalIdeal p R⟦X⟧
  obtain ⟨e, h⟩ := exists_twist _ m ((onePow R).comp d) (.of_sub_one_mem m fun _ => onePow_mem R _)
  rw [ringHom_ext' (F := tw R d) (F' := e) _ (PComplete.mem_maximalIdeal p _) (fun g => by rw [tw_of]; exact small R d g)
    (fun a => (tw_alg R d a).trans (e.commutes a).symm) fun g => (tw_of R d g).trans (h g).symm]
  exact e.bijective

variable {R} in
theorem tw_map (f : R →+* R') (a) : tw R' d (mapCoeff G (PowerSeries.map f) a) = mapCoeff G (PowerSeries.map f) (tw R d a) := by
  have (a : Multiplicative ℤ_[p]) : (onePow R a).1.map f = (onePow R' a).1 :=
    congrArg (PowerSeries.map · (binomialSeries ℤ_[p] a.toAdd)) (padicIntHom_unique (f.comp (padicIntHom p R)))
  refine RingHom.congr_fun (ringHom_ext' (F := (tw R' d).comp (mapCoeff G (PowerSeries.map f))) (F' := (mapCoeff G (PowerSeries.map f)).comp (tw R d)) _
    (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_) a <;> intro g <;> simp only [RingHom.comp_apply, mapCoeff_of, mapCoeff_algebraMap, tw_of, tw_alg, map_mul, this, small]

variable {E d} (hd : ∀ g, ((d g).toAdd : ℚ_[p]) = (E.ℓ g).toAdd)
include hd

theorem d_eq {g} : d g = 1 ↔ E.ℓ g = 1 := by rw [← toAdd_eq_zero, ← toAdd_eq_zero, ← hd, PadicInt.coe_eq_zero]

theorem map_tw : (diagonalIdeal E R).map (tw R d) = diagonalIdeal E R := by
  simp only [diagonalIdeal, Ideal.map_sup, Ideal.map_map, augIdeal, Ideal.map_span, Set.image_image]
  rw [show (tw R d).comp (algebraMap R _) = algebraMap R (𝕀 R G) from RingHom.ext fun r => tw_alg R d (.C r),
    Set.image_congr (g := fun g => Iwasawa.of R⟦X⟧ g - 1)]
  intro g m; simp only [map_sub, tw_of, (d_eq hd).2 m.2, map_one, Units.val_one, one_mul]

theorem map_mc : (diagonalIdeal E R).map ((inc R G).comp (tw R d)) ≤ maximalIdeal _ := by
  rw [← Ideal.map_map, map_tw R hd, map_inc]; exact le_maximalIdeal (E.isPrimary_I _).ne_top

end Aux
open Aux

variable (hd : ∀ g, ((d g).toAdd : ℚ_[p]) = (E.ℓ g).toAdd)
include hd

variable (R) in
theorem nonempty : Nonempty (Unique (Maps E R d)) := by
  have x : IsUnit (inc R G (algebraMap R⟦X⟧ _ X)) := by rw [inc, mapCoeff_algebraMap]; exact (𝕆.isUnit_of.2 (by simp)).map _
  have u := Bdry.isUnit_T (diagonalIdeal E R) (elt E R)
  have u' := IsUnit.mul_iff.1 ((congrArg IsUnit (map_mul _ _ _)).mp u)
  have h₃ : (E.I R).map ((algebraMap _ (Bdry (diagonalIdeal E R) (elt E R))).comp (mapCoeff G PowerSeries.C)) ≤ Bdry.ideal _ _ := by rw [← Ideal.map_map, map_I]; rfl
  have h₄ : ((maximalIdeal R).map PowerSeries.C).map ((algebraMap _ (Bdry (diagonalIdeal E R) (elt E R))).comp (algebraMap R⟦X⟧ (𝕀 R G))) ≤ Bdry.ideal _ _ := by
    rw [← Ideal.map_map]; exact Ideal.map_mono ((Ideal.map_map _ _).trans_le le_sup_left)
  obtain ⟨F₁, e₁⟩ := Bdry.exists_lift (T := elt E R) _ _ (map_mc R hd) (by
    rw [RingHom.comp_apply, map_mul, map_mul, tw_alg]
    refine x.mul ((Iwasawa.isUnit_iff _).2 ?_)
    rw [inc, aug_mapCoeff]
    simpa only [map_sub, tw_of, map_mul, map_one, aug_of, AlgHom.commutes, mul_one, Algebra.algebraMap_self_apply] using onePow_ne R (mt (d_eq hd).1 E.ℓ_γ))
  obtain ⟨F₂, e₂⟩ := Bdry.exists_lift (T := elt E R) _ _ (map_edge E R).le (by
    rw [RingHom.comp_apply, map_mul, map_mul, map_sub, map_one]
    refine (x.map _).mul ?_
    rw [inc, mapCoeff_of]; exact Bdry.isUnit_T _ _)
  obtain ⟨F₃, e₃⟩ := Bdry.exists_lift (T := E.T R) _ _ h₃ (by rw [RingHom.comp_apply, Edge.T, map_sub, map_one, mapCoeff_of]; exact u'.2)
  obtain ⟨F₄, e₄⟩ := Bdry.exists_lift (T := X) _ _ h₄ u'.1
  refine ⟨⟨⟨F₁, F₂, F₃, F₄, e₁, e₂, e₃, e₄⟩, fun ⟨a, b, c, e, k₁, k₂, k₃, k₄⟩ => (Maps.mk.injEq ..).mpr ?_⟩⟩
  exact ⟨RingHom.ext (hom_eq (map_mc R hd) a F₁ k₁ e₁), RingHom.ext (hom_eq (map_edge E R).le b F₂ k₂ e₂), RingHom.ext (hom_eq h₃ c F₃ k₃ e₃),
    RingHom.ext (hom_eq h₄ e F₄ k₄ e₄)⟩

namespace Maps
variable (m : Maps E R d)

omit hd in
theorem apply_away {B : Type} [CommRing B] {J : Ideal B} [IsHausdorff J B] {φ : 𝕀 R G →+* B} (le : (diagonalIdeal E R).map φ ≤ J) (F : Two E R →+* B)
    (h : ∀ a, F (of E R a) = φ a) (ι : 𝕆 R →+* B) (k : ∀ a, ι (𝕆.of R a) = φ (algebraMap _ _ a)) (a) : F (m.away a) = ι a :=
  hom_eq (I := (maximalIdeal R).map PowerSeries.C) (T := X) (J := J) (φ := φ.comp (algebraMap R⟦X⟧ _))
    (by rw [← Ideal.map_map]; exact (Ideal.map_mono ((Ideal.map_map _ _).trans_le le_sup_left)).trans le) (F.comp m.away) ι
    (fun a => (congrArg F (m.away_of a)).trans (h _)) k a

theorem edge_away (a) : m.edge (m.away a) = algebraMap _ _ a :=
  m.apply_away (map_edge E R).le _ m.edge_of _ (fun a => by rw [RingHom.comp_apply, inc, mapCoeff_algebraMap, ← IsScalarTower.algebraMap_apply]) a
theorem mc_away (a) : m.mc (m.away a) = algebraMap _ _ a :=
  m.apply_away (map_mc R hd) _ m.mc_of _ (fun a => by rw [RingHom.comp_apply, tw_alg, inc, mapCoeff_algebraMap]) a
theorem edge_here [IsLocalHom (algebraMap R (𝕆 R))] (a) : m.edge (m.here a) = E.spec (algebraMap R (𝕆 R)) a :=
  hom_eq (J := Bdry.ideal _ _) (φ := (algebraMap _ (E.𝔸 (𝕆 R))).comp (mapCoeff G (algebraMap R (𝕆 R)))) (by rw [← Ideal.map_map, I_eq]; rfl) (m.edge.comp m.here) _
    (fun a => by rw [RingHom.comp_apply, m.here_of, m.edge_of, ← inc_comp]; rfl) (E.extends_spec _).eq a

theorem edge_injective : Function.Injective m.edge :=
  injective (I := diagonalIdeal E R) (T := elt E R) ((algebraMap _ (E.𝔸 (𝕆 R))).comp (inc R G)) m.edge_of fun n a h =>
    Aux.pure E R n a (by rwa [map_edge, RingHom.comp_apply, Bdry.algebraMap_mem_iff] at h)
theorem mc_injective : Function.Injective m.mc := injective (I := diagonalIdeal E R) (T := elt E R) ((inc R G).comp (tw R d)) m.mc_of fun n a h => by
  rw [← Ideal.map_map, map_tw R hd, map_inc] at h
  rw [← Ideal.comap_map_of_bijective (I := diagonalIdeal E R ^ n) _ (tw_bij R d), Ideal.map_pow, map_tw R hd]; exact Aux.pure E R n _ h

theorem exists_map (m' : Maps E R' d) (f : R →+* R') [IsLocalHom f] : ∃ φ : Two E R →+* Two E R',
    (∀ a, φ (of E R a) = of E R' (mapCoeff G (PowerSeries.map f) a)) ∧
    ∀ a, m'.mc (φ a) = measureRingMap f (m.mc a) ∧ m'.edge (φ a) = E.spec (𝕆.map f) (m.edge a) := by
  have le {B : Type} [CommRing B] {φ : 𝕀 R' G →+* B} {J} (h : (diagonalIdeal E R').map φ ≤ J) : (diagonalIdeal E R).map (φ.comp (mapCoeff G (PowerSeries.map f))) ≤ J := by
    rw [← Ideal.map_map]; refine (Ideal.map_mono ?_).trans h
    rw [← map_I, ← map_I, Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro a i
    rw [Ideal.mem_comap, RingHom.comp_apply, mapCoeff_mapCoeff, show (PowerSeries.map f).comp PowerSeries.C = PowerSeries.C.comp f from RingHom.ext (map_C f), ← mapCoeff_mapCoeff]
    exact Ideal.mem_map_of_mem _ ((E.extends_spec f).2 i)
  have nat (a : 𝕀 R G) : mapCoeff G (𝕆.map f) (mapCoeff G (𝕆.of R) a) = inc R' G (mapCoeff G (PowerSeries.map f) a) := by
    rw [inc, mapCoeff_mapCoeff, mapCoeff_mapCoeff]; exact congrArg (mapCoeff G · a) (RingHom.ext (𝕆.map_of f))
  obtain ⟨φ, e⟩ : ∃ φ : Two E R →+* Two E R', ∀ a, φ (of E R a) = of E R' (mapCoeff G (PowerSeries.map f) a) :=
    Bdry.exists_lift (I := diagonalIdeal E R) (T := elt E R) (Bdry.ideal (diagonalIdeal E R') (elt E R')) ((algebraMap (𝕀 R' G) _).comp (mapCoeff G (PowerSeries.map f))) (le le_rfl) (by
      rw [RingHom.comp_apply, show mapCoeff G (PowerSeries.map f) (elt E R) = elt E R' by simp [elt]]; exact Bdry.isUnit_T _ _)
  have a (x : 𝕀 R G) : measureRingMap f (m.mc (of E R x)) = inc R' G (tw R' d (mapCoeff G (PowerSeries.map f) x)) := by rw [m.mc_of, tw_map]; exact nat _
  have b (x : 𝕀 R G) : E.spec (𝕆.map f) (m.edge (of E R x)) = algebraMap _ _ (inc R' G (mapCoeff G (PowerSeries.map f) x)) := by
    rw [m.edge_of, (E.extends_spec _).eq, nat]
  exact ⟨φ, e, fun x => ⟨hom_eq (T := elt E R) (le (map_mc R' hd)) (m'.mc.comp φ) ((measureRingMap f).comp m.mc) (fun a => (congrArg m'.mc (e a)).trans (m'.mc_of _)) a x,
    hom_eq (T := elt E R) (le (map_edge E R').le) (m'.edge.comp φ) ((E.spec (𝕆.map f)).comp m.edge) (fun a => (congrArg m'.edge (e a)).trans (m'.edge_of _)) b x⟩⟩

end Maps
end ArtinAllFields.EF.An.Two
