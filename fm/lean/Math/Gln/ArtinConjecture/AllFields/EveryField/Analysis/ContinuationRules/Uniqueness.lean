import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Norm
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Two.Aux
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped MC
open MC (𝕆)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R R' A B Y : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] [CommRing A] [CommRing B] [TopologicalSpace Y]
  {𝒯 𝒯' : Torus K} {F : Model 𝔈 K} {s : Bool} {φ : GL (Fin N) K → R} {Θ Θ' : MC.𝔸 R 𝒯.G}

theorem evAt_one_of (g : 𝒯.G) : MC.evAt (1 : 𝒯.G →* Rˣ) (of _ g) = 1 := by
  rw [MC.evAt, ArtinAllFields.Pt.ofChr_of]
  exacts [by simp, ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, by simp⟩]
theorem evAt_one_algebraMap (a : 𝕆 R) : MC.evAt (1 : 𝒯.G →* Rˣ) (algebraMap _ _ a) = a := ArtinAllFields.Pt.ofChr_algebraMap _ a

theorem of_mem (g : 𝒯.G) : of R g - 1 ∈ maximalIdeal _ := fun u => by
  simpa [evAt_one_of] using (u.map (mapCoeff _ (algebraMap R (𝕆 R)))).map (MC.evAt 1)

theorem isCont_twist {φ : Y → R} (h : EF.Op.IsCont (maximalIdeal R) φ) (η : 𝒯.G →* Rˣ) (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) {z : Y → Kˣ} (c : Continuous z) :
    EF.Op.IsCont (maximalIdeal R) fun y => η (𝒯.S.π (z y))⁻¹ * φ y := h.mul_left fun e => EF.Op.LocalMeasure.smooth_iff.2 fun x => by
  obtain ⟨U, H⟩ := AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p R) hη e
  filter_upwards [(U.isOpen.preimage (by fun_prop : Continuous fun y => (𝒯.S.π (z y))⁻¹ * 𝒯.S.π (z x))).mem_nhds (x := x) (by simp)] with y m
  simpa [sub_mul] using Ideal.mul_mem_right (η (𝒯.S.π (z x))⁻¹).1 _ (H _ m)

theorem atInf_eq (m : Two.Maps 𝒯.E R 𝒯.d) (μ) (φ : Y → R) (z) : 𝒯.atInf m μ φ z = EF.Op.adic (maximalIdeal _)
    (fun U => ((algebraMap (𝕆 R) (MC.𝔸 R 𝒯.G)).comp ((MC.evAt 1).comp (m.mc.comp m.here))) (μ U))
    fun y => of _ (𝒯.S.π (z y))⁻¹ * algebraMap (𝕆 R) _ (algebraMap R _ (φ y)) := by
  simp only [Torus.atInf, RingHom.comp_apply, Algebra.smul_def, mul_comm (of _ _), IsScalarTower.algebraMap_apply R (𝕆 R) (MC.𝔸 R 𝒯.G)]

theorem dist_map {μ : Set Y → A} (d : Kron.IsDist .univ μ) (f : A →+* B) : Kron.IsDist .univ fun U => f (μ U) := d.map f.toAddMonoidHom

section
variable (π : 𝒯.G →ₜ* 𝒯'.G)
def ch (f : A →+* B) : Iwasawa A 𝒯.G →+* Iwasawa B 𝒯'.G := (push B π).toRingHom.comp (mapCoeff _ f)
theorem changeGroupRing_of (f : A →+* B) (g) : ch π f (of _ g) = of _ (π g) := by simp [ch]
theorem ch_algebraMap (f : A →+* B) (a) : ch π f (algebraMap A _ a) = algebraMap B _ (f a) := by simp [ch]
theorem changeGroupRing_mapCoeff {A' B' : Type} [CommRing A'] [CommRing B'] {f : A →+* B} {f' : A' →+* B'} {g : A →+* A'} {g' : B →+* B'} (e : ∀ a, f' (g a) = g' (f a)) (a) :
    ch π f' (mapCoeff _ g a) = mapCoeff _ g' (ch π f a) := by
  change push _ π (mapCoeff _ _ _) = mapCoeff _ _ (push _ π (mapCoeff _ _ _))
  rw [← push_mapCoeff, mapCoeff_mapCoeff, mapCoeff_mapCoeff, show f'.comp g = g'.comp f from RingHom.ext e]
end

variable {π : 𝒯.G →ₜ* 𝒯'.G} (e : ∀ z, π (𝒯.S.π z) = 𝒯'.S.π z) (d : ∀ g, 𝒯'.d (π g) = 𝒯.d g) (j : R →+* R') [IsLocalHom j]

theorem evAt_one_changeGroupRing (a) : MC.evAt 1 (ch π (MC.𝕆.map j) a) = MC.𝕆.map j (MC.evAt 1 a) := by
  refine RingHom.congr_fun (ringHom_ext' (F := (MC.evAt 1).comp (ch π (MC.𝕆.map j))) (F' := (MC.𝕆.map j).comp (MC.evAt 1)) _
    (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_) a <;> intro g <;> simp only [RingHom.comp_apply, changeGroupRing_of, ch_algebraMap, evAt_one_of, evAt_one_algebraMap, map_one, sub_self, zero_mem]

include e d in
theorem isHom : 𝒯.E.IsHom 𝒯'.E π := ⟨fun g m => by obtain ⟨u, n, rfl⟩ := 𝒯.alone.onto g m; rw [e]; exact 𝒯'.S.mem u n,
  fun g _ => by rw [← Two.Aux.d_eq 𝒯.d_eq, ← Two.Aux.d_eq 𝒯'.d_eq, d]⟩

theorem exists_two (m : Two.Maps 𝒯.E R 𝒯.d) (m' : Two.Maps 𝒯'.E R' 𝒯'.d) : ∃ Φ : Two 𝒯.E R →+* Two 𝒯'.E R',
    (∀ a, m'.mc (Φ a) = ch π (MC.𝕆.map j) (m.mc a)) ∧ (∀ a, m'.edge (Φ a) = Edge.map (isHom e d) (MC.𝕆.map j) (m.edge a)) ∧
      ∀ a, m'.mc (m'.here (Edge.map (isHom e d) j a)) = ch π (MC.𝕆.map j) (m.mc (m.here a)) := by
  have hπ := isHom e d
  have C := changeGroupRing_mapCoeff π (PowerSeries.map_C j)
  have nat := changeGroupRing_mapCoeff π (MC.𝕆.map_of j)
  have le {B : Type} [CommRing B] {φ : MC.𝕀 R' 𝒯'.G →+* B} {J} (h : (diagonalIdeal 𝒯'.E R').map φ ≤ J) : (diagonalIdeal 𝒯.E R).map (φ.comp (ch π (PowerSeries.map j))) ≤ J := by
    rw [← Ideal.map_map]; refine (Ideal.map_mono ?_).trans h
    rw [← map_I, ← map_I, Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro a i
    rw [Ideal.mem_comap, RingHom.comp_apply, C]; exact Ideal.mem_map_of_mem _ (hπ.I_le j i)
  have here (a) : m'.here (Edge.map hπ j (algebraMap (Iwasawa R 𝒯.G) _ a)) = Two.of _ _ (ch π (PowerSeries.map j) (mapCoeff _ PowerSeries.C a)) := by
    rw [Edge.map_algebraMap, m'.here_of, C]; rfl
  have un : IsUnit (Two.of 𝒯'.E R' (ch π (PowerSeries.map j) (elt 𝒯.E R))) := by
    have u : IsUnit (Two.of 𝒯'.E R' (elt 𝒯'.E R')) := Bdry.isUnit_T (diagonalIdeal 𝒯'.E R') _
    have v := ((Bdry.isUnit_T _ _).map (Edge.map hπ j)).map m'.here
    rw [here, show mapCoeff _ PowerSeries.C (𝒯.E.T R) = of _ 𝒯.E.γ - 1 by simp [Edge.T]] at v
    rw [map_mul] at u
    rw [map_mul, map_mul, ch_algebraMap, PowerSeries.map_X]; exact (isUnit_of_mul_isUnit_left u).mul v
  obtain ⟨Φ, E⟩ : ∃ Φ : Two 𝒯.E R →+* Two 𝒯'.E R', ∀ a, Φ (Two.of _ _ a) = Two.of _ _ (ch π (PowerSeries.map j) a) :=
    Bdry.exists_lift (I := diagonalIdeal 𝒯.E R) (T := elt 𝒯.E R) (Bdry.ideal (diagonalIdeal 𝒯'.E R') (elt 𝒯'.E R')) ((algebraMap (MC.𝕀 R' 𝒯'.G) _).comp (ch π (PowerSeries.map j))) (le le_rfl) un
  have tw' : (tw R' 𝒯'.d).comp (ch π (PowerSeries.map j)) = (ch π (PowerSeries.map j)).comp (tw R 𝒯.d) := by
    have (a : Multiplicative ℤ_[p]) : (MC.onePow R a).1.map j = (MC.onePow R' a).1 :=
      congrArg (PowerSeries.map · (PowerSeries.binomialSeries ℤ_[p] a.toAdd)) (padicIntHom_unique (j.comp (padicIntHom p R)))
    refine ringHom_ext' _ (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_ <;> intro g <;> simp only [RingHom.comp_apply, changeGroupRing_of, ch_algebraMap, tw_of, tw_alg, map_mul, this, Two.Aux.small, ← d]
  have a (x) : ch π (MC.𝕆.map j) (m.mc (Two.of _ _ x)) = MC.inc R' _ (tw R' 𝒯'.d (ch π (PowerSeries.map j) x)) := by
    rw [m.mc_of, ← (tw R' _).comp_apply, tw']; exact nat _
  have b (x) : Edge.map hπ (MC.𝕆.map j) (m.edge (Two.of _ _ x)) = algebraMap _ _ (MC.inc R' _ (ch π (PowerSeries.map j) x)) := by
    rw [m.edge_of, Edge.map_algebraMap]; exact congrArg _ (nat x)
  have l := le (map_mc R' 𝒯'.d_eq)
  refine ⟨Φ, hom_eq (T := elt 𝒯.E R) l (m'.mc.comp Φ) ((ch π (MC.𝕆.map j)).comp m.mc) (fun a => (congrArg m'.mc (E a)).trans (m'.mc_of _)) a,
    hom_eq (T := elt 𝒯.E R) (le (map_edge 𝒯'.E R').le) (m'.edge.comp Φ) ((Edge.map hπ (MC.𝕆.map j)).comp m.edge) (fun a => (congrArg m'.edge (E a)).trans (m'.edge_of _)) b, ?_⟩
  rw [← map_I, Ideal.map_map] at l
  exact hom_eq l (m'.mc.comp (m'.here.comp (Edge.map hπ j))) ((ch π (MC.𝕆.map j)).comp (m.mc.comp m.here))
    (fun x => (congrArg m'.mc (here x)).trans (m'.mc_of _)) fun x => by simp only [RingHom.comp_apply, m.here_of, a]

variable [Algebra (Z2 p) R] [Algebra (Z2 p) R']

omit [Algebra (Z2 p) R] in
theorem maps_eq (m m' : Two.Maps 𝒯.E R 𝒯.d) : m = m' := (Two.nonempty R 𝒯.d_eq).elim fun _ => Subsingleton.elim _ _

theorem u_eq (x : 𝒯.Ext F s φ Θ) (y : 𝒯.Ext F s φ Θ') {α} (u : IsUnit (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)) : y.u = x.u := by
  have := y.vec α
  rw [maps_eq y.m x.m, x.vec] at this
  exact ((u.map x.m.here).map x.m.mc).mul_right_cancel this.symm

theorem edge_eq (x : 𝒯.Ext F s φ Θ) (y : 𝒯.Ext F s φ Θ') {α} (u : IsUnit (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)) (c : 𝕆 R) (e : Θ = c • Θ') :
    x.m.edge x.θ = c • y.m.edge y.θ := by
  have := x.eq.symm.trans (e.trans (congrArg _ y.eq))
  rw [u_eq x y u, maps_eq y.m x.m, Algebra.smul_def, mul_left_comm, ← x.m.mc_away 𝒯.d_eq, ← map_mul] at this
  rw [x.m.mc_injective 𝒯.d_eq (x.unit.mul_left_cancel this), map_mul, x.m.edge_away 𝒯.d_eq, maps_eq y.m x.m, Algebra.smul_def]

theorem ext_map (x : 𝒯.Ext F s φ Θ) (hφ : EF.Op.IsCont (maximalIdeal R) φ) (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z)
    (mu : ∀ α, Edge.map (isHom e d) j (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ φ) α) = EF.Op.mu F s 𝒯'.S R' (algebraMap R' _ ∘ j ∘ φ) α) :
    ∃ y : 𝒯'.Ext F s (j ∘ φ) (ch π (MC.𝕆.map j) Θ), y.m.edge y.θ = Edge.map (isHom e d) (MC.𝕆.map j) (x.m.edge x.θ) := by
  obtain ⟨⟨⟨m⟩, -⟩⟩ := Two.nonempty R' 𝒯'.d_eq
  obtain ⟨Φ, a, b, c⟩ := exists_two e d j x.m m
  refine ⟨⟨m, Φ x.θ, ch π (MC.𝕆.map j) x.u, x.unit.map _, MC.BoundaryRing₂.supp_push (MC.BoundaryRing₂.supp_map x.supp _) π (isHom e d).mem, fun α => ?_, by rw [a, ← map_mul, ← x.eq]⟩, b _⟩
  rw [← mu, c, ← map_mul, ← x.vec, atInf_eq, atInf_eq, EF.Op.map_adic (J := maximalIdeal _)]
  · simp only [RingHom.comp_apply, Function.comp_apply, map_mul, ch_algebraMap, changeGroupRing_of, map_inv π, e, ← evAt_one_changeGroupRing (π := π), ← c, ← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C,
      fun U => EF.Op.meas_map F s 𝒯.S R 𝒯'.S (isHom e d) j (fun z _ => e z) hj (U := U) (fun _ _ => e _) α]
  · exact dist_map ((EF.Op.isMeas F s N 𝒯.S R).dist α) _
  · exact isCont_twist ((hφ.map (algebraMap R (𝕆 R)) (map_nonunit _)).map (algebraMap _ (MC.𝔸 R 𝒯.G)) (map_nonunit _)) (univChar _ _) of_mem
      Matrix.GeneralLinearGroup.continuous_det
  · exact fun a n u => n (IsUnit.of_map (mapCoeff _ (MC.𝕆.map j)) _ (IsUnit.of_map (push _ π) _ u))

end ArtinAllFields.EF.An.ContinuationRules
