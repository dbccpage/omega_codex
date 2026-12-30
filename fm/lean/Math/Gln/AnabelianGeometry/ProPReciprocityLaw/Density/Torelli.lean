import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Generic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Burnside

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density.Torelli
open Filter Topology Forms.Rigidity Forms.Moduli

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P]

def trivialModulo (V : Subgroup P) : Subgroup (MulAut P) where
  carrier := {α | ∀ y, α y * y⁻¹ ∈ V}
  one_mem' := by simp
  mul_mem' {α β} hα hβ y := by simpa [mul_assoc] using mul_mem (hα (β y)) (hβ y)
  inv_mem' {α} hα y := by simpa using inv_mem (hα (α⁻¹ y))

theorem mem_trivialModulo {V : Subgroup P} [V.Normal] {α : MulAut P} :
    α ∈ trivialModulo V ↔ ∀ y, (α y : P ⧸ V) = y :=
  forall_congr' fun y => by rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

variable [TopologicalSpace P] (X : Curve p (PadicAlgCl p) P)

def localPreimage (A : Subgroup (MulAut P)) : Subgroup Gal(PadicAlgCl p/ℚ_[p]) where
  carrier := {σ | σ.toRingEquiv ∈ X.galois ∧ X.aut σ.toRingEquiv ∈ A}
  one_mem' := ⟨X.galois.one_mem, Set.mem_of_eq_of_mem X.aut_one A.one_mem⟩
  mul_mem' hσ hτ := ⟨X.galois.mul_mem hσ.1 hτ.1,
    Set.mem_of_eq_of_mem (X.aut_mul hσ.1 hτ.1) (A.mul_mem hσ.2 hτ.2)⟩
  inv_mem' hσ := ⟨X.galois.inv_mem hσ.1, Set.mem_of_eq_of_mem (X.aut_inv hσ.1) (A.inv_mem hσ.2)⟩

theorem eventually_mem_galois : ∀ᶠ σ in localGalois p, σ ∈ X.galois :=
  localGalois_le_globalGalois X.eventually_mem_galois

variable [IsTopologicalGroup P]

theorem apply_eq_of_fixesClass {α : MulAut P} {y : P} (h : FixesClass α y) {A : Type} [CommGroup A]
    (f : P →* A) (hf : IsClosed (f.ker : Set P)) : f (α y) = f y := by
  simpa [mul_inv_eq_one] using
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker f) hf h

def part : Subgroup (MulAut P) where
  carrier := torelli X
  one_mem' := ⟨⟨1, X.galois.one_mem, X.aut_one⟩, (trivialModulo _).one_mem⟩
  mul_mem' := by
    rintro _ _ ⟨⟨σ, hσ, rfl⟩, h⟩ ⟨⟨τ, hτ, rfl⟩, h'⟩
    exact ⟨⟨σ * τ, X.galois.mul_mem hσ hτ, X.aut_mul hσ hτ⟩, (trivialModulo _).mul_mem h h'⟩
  inv_mem' := by
    rintro _ ⟨⟨σ, hσ, rfl⟩, h⟩
    exact ⟨⟨σ⁻¹, X.galois.inv_mem hσ, X.aut_inv hσ⟩, (trivialModulo _).inv_mem h⟩

variable {X} in
theorem continuous_part (n : part X) : Continuous n.1 :=
  let ⟨_, _, e⟩ := n.2.1
  e ▸ X.continuous_aut _

variable [CompactSpace P]

theorem isOpen_localPreimage (V : OpenNormalSubgroup P) :
    IsOpen (localPreimage X (trivialModulo V.toSubgroup) : Set Gal(PadicAlgCl p/ℚ_[p])) :=
  Subgroup.isOpen_of_mem_nhds (g := 1) _ <| localGalois_le_globalGalois <| X.eventually_mem_galois.and <|
    (X.eventually_inv_mul_aut_mem V.toOpenSubgroup).mono fun _ h y => V.isNormal'.mem_comm (h y)

variable [TotallyDisconnectedSpace P]

theorem eventually_comp_aut_eq (hP : IsProSurfaceGroup p g P) : ∀ᶠ σ in localGalois p,
    ∀ s : Character p P, IsOpen (s.ker : Set P) → s ^ p = 1 → s.comp (X.aut σ).toMonoidHom = s := by
  have fin : {χ : P →* rootsOfUnity p (PadicAlgCl p) | IsLocallyConstant χ}.Finite :=
    hP.toForms.finite_hom _
  have fix (χ : P →* rootsOfUnity p (PadicAlgCl p)) (hχ : IsLocallyConstant χ) :
      ∀ᶠ σ in localGalois p, ∀ y, χ (y⁻¹ * X.aut σ y) = 1 :=
    localGalois_le_globalGalois (X.eventually_inv_mul_aut_mem ⟨χ.ker, hχ.isOpen_fiber 1⟩)
  filter_upwards [fin.eventually_all.2 fix] with σ h s hs pow
  refine MonoidHom.ext fun y => s.eq_iff.2 (congrArg Subtype.val <|
    h (s.codRestrict _ (DFunLike.congr_fun pow)) ?_ y)
  exact .desc _ Subtype.val (Character.isLocallyConstant hs) Subtype.val_injective

variable {q : (PadicAlgCl p ≃+* PadicAlgCl p) → Prop}

theorem exists_level (h : ∀ᶠ σ in localGalois p, q σ) : ∃ V : OpenNormalSubgroup P,
    ∀ τ ∈ localPreimage X (trivialModulo V.toSubgroup), ∃ σ, q σ ∧ X.aut σ = X.aut τ.toRingEquiv := by
  have : Nonempty (OpenNormalSubgroup P) := ⟨⊤, Subgroup.normal_top⟩
  refine exists_subset_nhds_of_compactSpace
    (U := {τ : Gal(PadicAlgCl p/ℚ_[p]) | ∃ σ, q σ ∧ X.aut σ = X.aut τ.toRingEquiv})
    (fun V W => ⟨V ⊓ W, ?_, ?_⟩)
    (fun V => Subgroup.isClosed_of_isOpen _ (isOpen_localPreimage X V))
    (mem_nhdsSet_iff_forall.2 fun τ hτ => ?_)
  · exact fun _ h => ⟨h.1, fun y => (h.2 y).1⟩
  · exact fun _ h => ⟨h.1, fun y => (h.2 y).2⟩
  rw [Set.mem_iInter] at hτ
  have one : X.aut τ.toRingEquiv = 1 :=
    MulEquiv.ext fun y => eq_of_forall_mk_eq fun V => mem_trivialModulo.1 (hτ V).2 y
  rw [← map_mul_left_nhds_one, mem_map]
  filter_upwards [eventually_map.1 (h.and (eventually_mem_galois X))] with σ hσ
  exact ⟨_, hσ.1, .symm <| (X.aut_mul (hτ this.some).1 hσ.2).trans (by rw [one, one_mul])⟩

theorem exists_subgroup (hP : IsProSurfaceGroup p g P) (h : ∀ᶠ σ in localGalois p, q σ) :
    ∃ (H : Subgroup (part X)) (_ : H.Normal), H.FiniteIndex ∧ IsPGroup p (part X ⧸ H) ∧
      ∀ n ∈ H, ∃ σ, q σ ∧ X.aut σ = n := by
  obtain ⟨W, hW⟩ := exists_level X h
  obtain ⟨V, le, hV⟩ := hP.exists_characteristic_le W
  obtain ⟨φ, hφ⟩ : ∃ φ : part X →* MulAut (P ⧸ V.toSubgroup), ∀ n (y : P), φ n y = n.1 y :=
    ⟨.mk' (fun n => QuotientGroup.congr _ _ n.1 <| Subgroup.ext fun y =>
        Subgroup.mem_map_equiv.trans (hV _ (continuous_part n⁻¹) y).symm)
      fun _ _ => MulEquiv.ext (QuotientGroup.forall_mk.2 fun _ => rfl), fun _ _ => rfl⟩
  refine ⟨φ.ker, inferInstance, inferInstance, QuotientGroup.forall_mk.2 fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨k, hk⟩ := Burnside.exists_pow_eq_one (hP.1 V) (β := φ n) <|
      QuotientGroup.forall_mk.2 fun y => Burnside.mem_frattini (hP.1 V) fun χ => χ.eq_iff.1 <| by
        rw [hφ]
        exact apply_eq_of_fixesClass (n.2.2 y) (χ.comp (QuotientGroup.mk' _))
          (((isLocallyConstant_mk V).comp χ).isClosed_fiber 1)
    exact ⟨k, (QuotientGroup.eq_one_iff (n ^ p ^ k)).2 ((φ.map_pow _ _).trans hk)⟩
  · obtain ⟨τ, hτ, e⟩ := n.2.1
    have : n.1 ∈ trivialModulo V.toSubgroup :=
      mem_trivialModulo.2 fun y => by rw [← hφ, MonoidHom.mem_ker.1 hn, MulAut.one_apply]
    rw [← e] at this ⊢
    exact hW τ ⟨hτ, fun y => le (this y)⟩

end MainClauses.AnabelianReciprocity.ProP.Density.Torelli
