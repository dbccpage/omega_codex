import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LaurentCoefficients
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Subgroup
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.DivisionWithRemainder
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatRegularElements
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L
open Iwasawa

theorem Bdry.flat_of_pi {α S R : Type} [CommRing S] [IsNoetherianRing S] [AddCommGroup R] [Module S R] (e : R ≃ₗ[S] (α → S)) :
    Module.Flat S R := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} h => ?_
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker (Fintype.linearCombination S f)))
  have : ∀ i, ∃ c : Fin n → S, ∑ j, c j • a j = fun k => e (x k) i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun S).1 (by
      simpa [ha, Fintype.linearCombination_apply, mul_comm] using congrArg (e · i) h)
  choose c hc using this
  refine ⟨n, fun k j => a j k, fun j => e.symm fun i => c i j, fun k => e.injective (funext fun i => ?_), fun j => ?_⟩
  · simpa [mul_comm] using (congrFun (hc i) k).symm
  · simpa [Fintype.linearCombination_apply, mul_comm] using ha.le (Submodule.subset_span ⟨j, rfl⟩)

namespace Bdry
variable {R : Type} [CommRing R] {I : Ideal R} {T : R} [Regular I T]

theorem mem_iff_of_approx {x : Bdry I T} {a : R} {i : ℕ} (h : x - algebraMap R _ a * inv I T ^ i ∈ ideal I T) :
    x ∈ ideal I T ↔ a ∈ I := by
  rw [← Submodule.sub_mem_iff_left _ h, sub_sub_cancel]
  simpa using term_mem_iff (I := I) (T := T) (k := 1) (j := i) (a := a)

theorem algebraMap_mem_ideal {a : R} : algebraMap R _ a ∈ ideal I T ↔ a ∈ I := mem_iff_of_approx (i := 0) (by simp)

theorem isPrimary [IsNoetherianRing R] (h : I.IsPrimary) : (ideal I T).IsPrimary := by
  rw [Ideal.isPrimary_iff, Ideal.ne_top_iff_one] at h ⊢
  refine ⟨fun k => h.1 ((algebraMap_mem_ideal (T := T)).1 (by rwa [map_one])), fun {x y} k => ?_⟩
  obtain ⟨a, i, ha⟩ := approx_one x
  obtain ⟨b, j, hb⟩ := approx_one y
  have := Ideal.mul_sub_mul_mem _ ha hb
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add] at this
  exact (h.2 ((mem_iff_of_approx this).1 k)).imp (mem_iff_of_approx ha).2 fun e =>
    (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ e)))).1
      (Ideal.le_radical hb)
end Bdry

namespace Edge
variable {p : ℕ} [Fact p.Prime] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] (E : Edge p G)

instance isClosed_D : IsClosed (E.D : Set G) := (isCompact_iff_compactSpace.2 E.zpFinite.compactSpace).isClosed

def D₀ : Subgroup G := E.D ⊓ E.ℓ.toMonoidHom.ker

instance isClosed_D₀ : IsClosed (E.D₀ : Set G) :=
  E.isClosed_D.inter (isClosed_eq (X := ℚ_[p]) (continuous_toAdd.comp E.ℓ.continuous) (continuous_const (y := (0 : ℚ_[p]))))
instance : IsFiniteZpModule p E.D₀ := .subgroup _ E.isClosed_D₀

def incl₀ : E.D₀ →ₜ* G := ⟨E.D₀.subtype, continuous_subtype_val⟩
@[simp] theorem incl₀_apply (d) : E.incl₀ d = d := rfl
omit [IsFiniteZpModule p G] in
@[simp] theorem incl_apply (d) : E.incl d = d := rfl

variable (Λ)

theorem I_eq_map : E.I Λ = (maximalIdeal (Iwasawa Λ E.D₀)).map (push Λ E.incl₀).toRingHom := by
  rw [maximalIdeal_eq (p := p), adicIdeal, Ideal.map_sup, Ideal.map_map, I, augIdeal, augIdeal, Ideal.map_span, Set.image_image]
  congr 2
  · exact (push Λ E.incl₀).comp_algebraMap.symm
  · ext x
    exact ⟨fun ⟨d, h, e⟩ => ⟨⟨d, h⟩, trivial, by simpa using e⟩, fun ⟨d, _, e⟩ => ⟨d, d.2, by simpa using e⟩⟩

theorem I_eq_map_units : E.I Λ = (E.units.I Λ).map (push Λ E.incl).toRingHom := by
  refine le_antisymm (E.I_le (fun a ha => ?_) fun d hd e => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
  · simpa using Ideal.mem_map_of_mem (push Λ E.incl).toRingHom (E.units.algebraMap_mem_I ha)
  · simpa using Ideal.mem_map_of_mem (push Λ E.incl).toRingHom (E.units.of_sub_one_mem_I Λ (d := ⟨d, hd⟩) trivial e)
  · simpa using E.isHom_incl.I_le (.id Λ) ha

@[simp] theorem push_T : push Λ E.incl (E.units.T Λ) = E.T Λ := by simp [T, units]

def ℓ₁ (hD : E.D = ⊤) : G →ₜ* Multiplicative ℤ_[p] where
  toMonoidHom := .mk' (fun g => .ofAdd ⟨(E.ℓ g).toAdd / (E.ℓ E.γ).toAdd, by
      rw [norm_div]; exact div_le_one_of_le₀ (E.norm_le g (hD ▸ trivial)) (norm_nonneg _)⟩)
    fun a b => PadicInt.ext (show (E.ℓ (a * b)).toAdd / (E.ℓ E.γ).toAdd =
      (E.ℓ a).toAdd / (E.ℓ E.γ).toAdd + (E.ℓ b).toAdd / (E.ℓ E.γ).toAdd by simp [add_div])
  continuous_toFun := IsFiniteZpModule.continuous (p := p) _

theorem coe_ℓ₁ (hD : E.D = ⊤) (g) : ((E.ℓ₁ hD g).toAdd : ℤ_[p]) = (E.ℓ g).toAdd / (E.ℓ E.γ).toAdd := rfl
theorem ℓ₁_γ (hD : E.D = ⊤) : E.ℓ₁ hD E.γ = .ofAdd 1 := PadicInt.ext (div_self (G₀ := ℚ_[p]) E.ℓ_γ)
theorem ℓ₁_eq_one (hD : E.D = ⊤) {g} : E.ℓ₁ hD g = 1 ↔ E.ℓ g = 1 := by
  rw [← toAdd_eq_zero, ← PadicInt.coe_eq_zero, coe_ℓ₁]; simp [E.ℓ_γ]

theorem nonempty_coord (hD : E.D = ⊤) : Nonempty (Bdry.Coord (E.I Λ) (E.T Λ) (push Λ E.incl₀).toRingHom) := by
  let q : G →ₜ* Multiplicative (Unit → ℤ_[p]) :=
    ⟨(Pi.constAddMonoidHom Unit ℤ_[p]).toMultiplicative.comp (E.ℓ₁ hD).toMonoidHom, IsFiniteZpModule.continuous (p := p) _⟩
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_lift (p := p) fun _ : Unit => E.γ
  have h : q.comp s = .id _ := IsFiniteZpModule.pi_ext fun i => by
    change q (s _) = _
    rw [hs]; exact funext fun _ => E.ℓ₁_γ hD
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_split q s (DFunLike.congr_fun h) E.D₀ fun g =>
    ⟨fun h => funext fun _ => (E.ℓ₁_eq_one hD).2 h.2, fun h => ⟨hD ▸ trivial, (E.ℓ₁_eq_one hD).1 (congrFun h ())⟩⟩
  have h1 : e E.γ = (1, .ofAdd (Pi.single () 1)) := e.symm.injective (by rw [e.symm_apply_apply, he, hs]; simp)
  have h2 : (e : G →ₜ* _).comp E.incl₀ = .inl E.D₀ (Multiplicative (Unit → ℤ_[p])) :=
    DFunLike.ext _ _ fun d => e.symm.injective ((e.symm_apply_apply _).trans (by simp [he]))
  refine ⟨((pushEquiv Λ e).trans (prodEquiv Λ _ _)).toRingEquiv.trans
    (coords (Iwasawa Λ E.D₀) (ContinuousMulEquiv.refl (Multiplicative (Unit → ℤ_[p])))).toRingEquiv, ?_, fun a => ?_, E.I_eq_map Λ⟩
  · rw [T, RingEquiv.map_sub, RingEquiv.map_one, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AlgEquiv.coe_ringEquiv,
      AlgEquiv.trans_apply, pushEquiv_apply, push_of, ContinuousMonoidHom.coe_coe, h1, prodEquiv_of, MonoidHom.map_one,
      RingHom.map_one, one_mul]
    exact sub_eq_of_eq_add' (coords_of_basis (ContinuousMulEquiv.refl (Multiplicative (Unit → ℤ_[p]))) ())
  · rw [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AlgEquiv.coe_ringEquiv, AlgEquiv.trans_apply, pushEquiv_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_push, h2, prodEquiv_push_inl, AlgEquiv.commutes]
    rfl

def coord (hD : E.D = ⊤) : Bdry.Coord (E.I Λ) (E.T Λ) (push Λ E.incl₀).toRingHom := (E.nonempty_coord Λ hD).some

def red : Iwasawa Λ G →+* Iwasawa (ResidueField Λ) (G ⧸ E.D₀) :=
  (push _ ⟨QuotientGroup.mk' E.D₀, QuotientGroup.continuous_mk⟩).toRingHom.comp (mapCoeff G (residue Λ))

theorem red_surjective : Function.Surjective (E.red Λ) :=
  have := charP_residueField Λ (Fact.out : p.Prime)
  (push_surjective (p := p) QuotientGroup.mk_surjective).comp (mapCoeff_surjective (p := p) residue_surjective)

theorem ker_red : RingHom.ker (E.red Λ) = E.I Λ := by
  have := charP_residueField Λ (Fact.out : p.Prime)
  have h := Ideal.comap_map_of_surjective' _ (mapCoeff_surjective (p := p) (G := G) (residue_surjective (R := Λ)))
    (augIdeal Λ (E.D₀ : Set G))
  rw [ker_mapCoeff (p := p) _ (Ideal.fg_of_isNoetherianRing _), ker_residue, sup_comm] at h
  refine Eq.trans (congrArg (Ideal.comap (mapCoeff G (residue Λ))) ((ker_push (p := p) _).trans ?_)) h
  simp only [augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one, mapCoeff_of]
  congr 2; ext g; exact QuotientGroup.eq_one_iff g

variable {Λ}

theorem red_eq_zero {a : Iwasawa Λ G} : E.red Λ a = 0 ↔ a ∈ E.I Λ := SetLike.ext_iff.1 (E.ker_red Λ) a

instance regular : Bdry.Regular (E.I Λ) (E.T Λ) := by
  obtain ⟨_, _, _, -, -, h⟩ := exists_slices (p := p) E.incl Subtype.val_injective
  obtain ⟨e, he, -⟩ := h Λ
  refine ⟨fun k a h => ?_⟩
  rw [E.I_eq_map_units Λ, ← Ideal.map_pow, Bdry.mem_map_iff_of_pi (push Λ E.incl).toRingHom e he] at h ⊢
  exact fun i => (E.units.coord Λ rfl).regular.out _ _ (by rw [← he, push_T]; exact h i)

instance isAdicComplete_T : IsAdicComplete (Ideal.span {E.T Λ}) (Iwasawa Λ G) :=
  CA.isAdicComplete_of_le (I := pIdeal p Λ G) ((Ideal.span_singleton_le_iff_mem _).2 (of_sub_one_mem_adicIdeal _ _))
    (Ideal.fg_of_isNoetherianRing _)

instance flat : Module.Flat Λ (E.𝔸 Λ) := .trans Λ (Iwasawa Λ G) _

variable (Λ) in
theorem isPrimary_I : (E.I Λ).IsPrimary := by
  have := charP_residueField Λ (Fact.out : p.Prime)
  rw [← ker_red]
  refine Ideal.IsPrimary.comap (Ideal.isPrimary_iff.2 ⟨bot_ne_top, fun {x y} h => or_iff_not_imp_right.2 fun k => ?_⟩) _
  exact (mem_nonZeroDivisors_of_not_isNilpotent (p := p) (x := y) k).2 x h

variable (Λ) in
theorem isPrimary : (E.𝕀 Λ).IsPrimary := Bdry.isPrimary (E.isPrimary_I Λ)

instance isPrime_radical : (E.𝕀 Λ).radical.IsPrime := Ideal.isPrime_radical (E.isPrimary Λ)

theorem primitive_of_isUnit {x : E.𝔸 Λ} (h : IsUnit x) : x.Primitive := Ideal.notMem_of_isUnit (E.𝕀 Λ).radical h

instance nontrivial : Nontrivial (E.𝔸 Λ) := ⟨1, 0, fun h => E.primitive_of_isUnit isUnit_one (h ▸ zero_mem _)⟩

theorem primitive_mul {x y : E.𝔸 Λ} : (x * y).Primitive ↔ x.Primitive ∧ y.Primitive :=
  (E.isPrime_radical (Λ := Λ)).mul_mem_iff_mem_or_mem.not.trans not_or

theorem mem_of_primitive_mul' (J : Ideal (Iwasawa Λ E.D₀)) {x y : E.𝔸 Λ} (h : x.Primitive)
    (k : x * y ∈ J.map ((algebraMap _ (E.𝔸 Λ)).comp (push Λ E.incl₀).toRingHom)) :
    y ∈ J.map ((algebraMap _ (E.𝔸 Λ)).comp (push Λ E.incl₀).toRingHom) := by
  let _ := (push Λ E.incl₀).toRingHom.toAlgebra
  obtain ⟨_, _, _, -, -, h'⟩ := exists_slices (p := p) E.incl₀ Subtype.val_injective
  obtain ⟨e, he, -⟩ := h' Λ
  have := Bdry.flat_of_pi (e.toLinearEquiv (R := Iwasawa Λ E.D₀) fun a x => funext (he a x))
  have := Module.Flat.trans (Iwasawa Λ E.D₀) (Iwasawa Λ G) (E.𝔸 Λ)
  have hI : (maximalIdeal (Iwasawa Λ E.D₀)).map (algebraMap _ (E.𝔸 Λ)) = E.𝕀 Λ := by
    rw [IsScalarTower.algebraMap_eq _ (Iwasawa Λ G), ← Ideal.map_map]; exact congrArg _ (E.I_eq_map Λ).symm
  refine FlatRegular.of_le_jacobson (A := Iwasawa Λ E.D₀) (x := x) ?_ (hI.trans_le (IsAdicComplete.le_jacobson_bot _)) k
  rw [hI]
  exact fun y hy => ((Ideal.isPrimary_iff.1 (E.isPrimary Λ)).2 (mul_comm x y ▸ hy)).resolve_right h

theorem mem_of_primitive_mul (J : Ideal Λ) {x y : E.𝔸 Λ} (h : x.Primitive) (k : x * y ∈ J.map (algebraMap Λ _)) :
    y ∈ J.map (algebraMap Λ _) := by
  have := E.mem_of_primitive_mul' (J.map (algebraMap Λ _)) (y := y) h
  rw [Ideal.map_map, RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, ← IsScalarTower.algebraMap_eq] at this
  exact this k

theorem mem_nonZeroDivisors {x : E.𝔸 Λ} (h : x.Primitive) : x ∈ nonZeroDivisors _ :=
  mem_nonZeroDivisors_iff_left.2 fun y => by simpa using E.mem_of_primitive_mul ⊥ (y := y) h

theorem isUnit_of_orderZero {a : Iwasawa Λ G} (h : (algebraMap _ (E.𝔸 Λ) a).OrderZero) : IsUnit a := by
  obtain ⟨u, hu⟩ := h
  rw [← map_sub, Bdry.algebraMap_mem_ideal] at hu
  by_contra k
  exact (Submodule.sub_mem_iff_right (maximalIdeal (Iwasawa Λ G)) (x := a) k).1 (le_maximalIdeal (E.isPrimary_I Λ).ne_top hu) u.isUnit

theorem exists_order (hD : E.D = ⊤) {x : E.𝔸 Λ} (h : x ∉ E.𝕀 Λ) :
    ∃ (k : ℤ) (u : E.𝔸 Λ), u.OrderZero ∧ x = ↑((Bdry.isUnit_T (E.I Λ) (E.T Λ)).unit ^ k) * u := (E.coord Λ hD).exists_order h

theorem isUnit_iff (hD : E.D = ⊤) {x : E.𝔸 Λ} : IsUnit x ↔ x ∉ E.𝕀 Λ := by
  refine ⟨fun h k => E.primitive_of_isUnit h (Ideal.le_radical k), fun h => ?_⟩
  obtain ⟨k, u, hu, rfl⟩ := E.exists_order hD h
  exact (Units.isUnit _).mul hu.isUnit

theorem isLocalRing (hD : E.D = ⊤) : IsLocalRing (E.𝔸 Λ) := .of_nonunits_add fun a b => by
  simp only [mem_nonunits_iff, E.isUnit_iff hD, not_not]; exact add_mem

end Edge
end ArtinSoluble.L
