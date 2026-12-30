import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
noncomputable section
namespace ArtinSoluble.Iwasawa
variable {A B C G : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
set_option linter.unusedSectionVars false
namespace Integral
open Classical

scoped instance (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _

def Inv (U : OpenSubgroup G) (φ : LocallyConstant G ℤ) : Prop := ∀ g h : G, (g : G ⧸ U.toSubgroup) = h → φ g = φ h

theorem Inv.mono {U V : OpenSubgroup G} {φ : LocallyConstant G ℤ} (h : Inv V φ) (hUV : U ≤ V) : Inv U φ :=
  fun _ _ e => h _ _ (QuotientGroup.eq.2 (hUV (QuotientGroup.eq.1 e)))

theorem exists_inv (φ : LocallyConstant G ℤ) : ∃ U, Inv U φ := by
  have ho : IsOpen {x : G × G | φ x.1 = φ (x.1 * x.2)} :=
    (isOpen_discrete {y : ℤ × ℤ | y.1 = y.2}).preimage
      ((φ.continuous.comp continuous_fst).prodMk (φ.continuous.comp continuous_mul))
  obtain ⟨u, v, -, hv, hu, h1, h⟩ := generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (1 : G))) ho
    (by rintro ⟨a, b⟩ ⟨-, rfl⟩; simp)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hv (h1 rfl)
  refine ⟨U.toOpenSubgroup, fun a b e => ?_⟩
  simpa using @h (a, a⁻¹ * b) ⟨hu trivial, hU (QuotientGroup.eq.1 e)⟩

def lev (U : OpenSubgroup G) (φ : G → B) : Level B U →+ B :=
  AddMonoidHom.mk' (fun x => ∑ g, φ g.out * x.coeff g) (by simp [mul_add, Finset.sum_add_distrib])

theorem lev_apply (U : OpenSubgroup G) (φ : G → B) (x : Level B U) : lev U φ x = ∑ g, φ g.out * x.coeff g := rfl

theorem lev_single' (U : OpenSubgroup G) (φ : G → B) (g) (b : B) :
    lev U φ (MonoidAlgebra.single g b) = φ g.out * b := by
  simp [lev_apply, Finsupp.single_apply]

theorem lev_single {U : OpenSubgroup G} {φ : LocallyConstant G ℤ} (h : Inv U φ) (g : G) (b : B) :
    lev U (fun g => (φ g : B)) (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) b) = φ g * b := by
  rw [lev_single', h _ g (QuotientGroup.out_eq' _)]

theorem lev_transition {U V : OpenSubgroup G} {φ : LocallyConstant G ℤ} (h : Inv V φ) (hUV : U ≤ V) (x : Level B U) :
    lev V (fun g => (φ g : B)) (transition B hUV x) = lev U (fun g => (φ g : B)) x := by
  induction x using Level.induction with
  | single g a => rw [transition_single, lev_single h, lev_single (h.mono hUV)]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lev_proj {U V : OpenSubgroup G} {φ : LocallyConstant G ℤ} (hU : Inv U φ) (hV : Inv V φ) (x : Iwasawa B G) :
    lev U (fun g => (φ g : B)) (proj U x) = lev V (fun g => (φ g : B)) (proj V x) := by
  rw [← transition_proj (inf_le_left : U ⊓ V ≤ U), ← transition_proj (inf_le_right : U ⊓ V ≤ V),
    lev_transition hU, lev_transition hV]

def ind (U : OpenSubgroup G) (a : G ⧸ U.toSubgroup) : LocallyConstant G ℤ :=
  ⟨fun g => if (g : G ⧸ U.toSubgroup) = a then 1 else 0,
    ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp
      fun g : G ⧸ U.toSubgroup => if g = a then (1 : ℤ) else 0⟩

theorem inv_ind (U : OpenSubgroup G) (a) : Inv U (ind U a) := fun g h e => by simp [ind, e]

theorem lev_ind (U : OpenSubgroup G) (a) (x : Level B U) : lev U (fun g => (ind U a g : B)) x = x.coeff a := by
  simp [lev_apply, ind]

def shift (φ : LocallyConstant G ℤ) (a : G) : LocallyConstant G ℤ := φ.comap ⟨(a * ·), by fun_prop⟩

theorem Inv.shift {U : OpenSubgroup G} {φ : LocallyConstant G ℤ} (h : Inv U φ) (a : G) : Inv U (shift φ a) :=
  fun x y e => h (a * x) (a * y) (by simp [e])

end Integral
open Integral

def integral (x : Iwasawa B G) : LocallyConstant G ℤ →+ B :=
  AddMonoidHom.mk' (fun φ => lev (exists_inv φ).choose (fun g => (φ g : B)) (proj _ x)) fun φ ψ => by
    obtain ⟨U, hU⟩ := exists_inv φ
    obtain ⟨V, hV⟩ := exists_inv ψ
    have h1 := hU.mono (inf_le_left : U ⊓ V ≤ U)
    have h2 := hV.mono (inf_le_right : U ⊓ V ≤ V)
    have h3 : Integral.Inv (U ⊓ V) (φ + ψ) := fun a b e => by simp [h1 a b e, h2 a b e]
    rw [lev_proj (exists_inv φ).choose_spec h1, lev_proj (exists_inv ψ).choose_spec h2,
      lev_proj (exists_inv (φ + ψ)).choose_spec h3]
    simp only [lev_apply, LocallyConstant.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem integral_eq {U : OpenSubgroup G} {φ : LocallyConstant G ℤ} (h : Integral.Inv U φ) (x : Iwasawa B G) :
    integral x φ = lev U (fun g => (φ g : B)) (proj U x) := lev_proj (exists_inv φ).choose_spec h x

theorem integral_ind (U : OpenSubgroup G) (a) (x : Iwasawa B G) : integral x (ind U a) = (proj U x).coeff a := by
  rw [integral_eq (inv_ind U a), lev_ind]

@[simp] theorem integral_zero : integral (0 : Iwasawa B G) = 0 := by ext φ; simp [integral]

theorem integral_bijective : Function.Bijective (integral : Iwasawa B G → _) := by
  classical
  refine ⟨fun x y h => ext fun U => ?_, fun μ => ?_⟩
  · ext a; rw [← integral_ind, h, integral_ind]
  let x : ∀ U : OpenSubgroup G, Level B U := fun U => ∑ a, MonoidAlgebra.single a (μ (ind U a))
  have hx : ∀ U φ, Integral.Inv U φ → lev U (fun g => (φ g : B)) (x U) = μ φ := by
    intro U φ h
    have : φ = ∑ a : G ⧸ U.toSubgroup, φ a.out • ind U a := by
      ext g
      rw [← LocallyConstant.evalAddMonoidHom_apply g (∑ _, _), map_sum]
      simp only [map_zsmul]
      simp [ind, h _ g (QuotientGroup.out_eq' _)]
    conv_rhs => rw [this]
    simp only [x, map_sum, lev_single', map_zsmul]
    simp
  refine ⟨mk x fun U V h => ?_, ?_⟩
  · ext a
    rw [← lev_ind, ← lev_ind, lev_transition (inv_ind V a), hx _ _ (inv_ind V a), hx _ _ ((inv_ind V a).mono h)]
  · ext φ
    obtain ⟨U, h⟩ := exists_inv φ
    rw [integral_eq h, proj_mk, hx U φ h]

theorem integral_map (ℓ : B →+ C) {x : Iwasawa B G} {y : Iwasawa C G}
    (h : ∀ U g, (proj U y).coeff g = ℓ ((proj U x).coeff g)) (φ : LocallyConstant G ℤ) :
    integral y φ = ℓ (integral x φ) := by
  obtain ⟨U, hU⟩ := exists_inv φ
  simp only [integral_eq hU, lev_apply, h, map_sum, ← zsmul_eq_mul, map_zsmul]

theorem integral_mul {U : OpenSubgroup G} {φ : LocallyConstant G ℤ} (h : Integral.Inv U φ) (θ x : Iwasawa B G) :
    integral (θ * x) φ = lev U (fun g => integral x (shift φ g)) (proj U θ) := by
  simp only [integral_eq h, integral_eq (h.shift _), map_mul]
  induction proj U θ using Level.induction with
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | single g a =>
    rw [lev_single']
    induction proj U x using Level.induction with
    | add a b ha hb => simp only [add_mul, mul_add, map_add, ha, hb]
    | single k b =>
      rw [MonoidAlgebra.single_mul_single, ← QuotientGroup.mk_mul, lev_single h, lev_single (h.shift _),
        show shift φ (g : G ⧸ U.toSubgroup).out k = φ (g * k) from h (_ * k) _ (by simp)]
      ring

end ArtinSoluble.Iwasawa
