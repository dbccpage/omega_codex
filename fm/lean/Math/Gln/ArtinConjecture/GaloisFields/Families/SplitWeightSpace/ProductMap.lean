import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.LocalUnitMaps
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DegreeOneLocalUnits
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem fin_of_inj {G H : Type} [Monoid G] [Monoid H] (φ : G →* H) (hφ : Function.Injective φ) {x : G}
    (h : IsOfFinOrder (φ x)) : IsOfFinOrder x := by
  rw [isOfFinOrder_iff_pow_eq_one] at h ⊢
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn, hφ (by rw [map_pow, he, map_one])⟩

theorem pi_fin {ι : Type} [Finite ι] {M : ι → Type} [∀ i, CommGroup (M i)] (x : ∀ i, M i)
    (h : ∀ i, IsOfFinOrder (x i)) : IsOfFinOrder x := by
  haveI := Fintype.ofFinite ι
  have : x ∈ CommGroup.torsion (∀ i, M i) := by
    rw [← Finset.univ_prod_mulSingle x]
    exact prod_mem fun i _ => (MonoidHom.mulSingle M i).isOfFinOrder (h i)
  exact this

variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)

theorem hspl (hS : Y.Spl) (w : D.P) : ∀ P, Lies P w.1 → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F := fun P hP =>
  hS P ⟨hP.1, by
    have h := ArtinGaloisProofs.F8R_S.p_mem D w.2
    rw [← hP.2, Ideal.under, Ideal.mem_comap, map_natCast] at h
    exact h⟩

theorem ex_e (hS : Y.Spl) (v' : D'.P) (w : D.P) (h : PlaceLiesAbove v'.1 w.1) :
    ∃ e : LocalCorrespondence.Ext (lf w.1) (lf v'.1), EOv Y.L.hF e ∧ e.deg = 1 ∧ ∀ y, Valued.v (e.f y) = Valued.v y := by
  obtain ⟨P, hP, h1, h2⟩ := h
  haveI := hP
  have hD := hspl Y hS w P ⟨hP, h2⟩
  obtain ⟨-, ⟨e, he⟩, hv⟩ := ArtinGaloisProofs.F13_zero.deg_one Y.L.hF P h1 h2 hD
  exact ⟨e, he, (ArtinGaloisProofs.F8f_blk.deg1 Y.L.hF P h1 h2 hD e he).1, hv e he⟩

def ee (hS : Y.Spl) (v' : D'.P) (w : D.P) (h : PlaceLiesAbove v'.1 w.1) : LocalCorrespondence.Ext (lf w.1) (lf v'.1) :=
  (ex_e Y hS v' w h).choose

theorem ee_over_deg_eq_one_and_valued_eq (hS : Y.Spl) (v' : D'.P) (w : D.P) (h : PlaceLiesAbove v'.1 w.1) :
    EOv Y.L.hF (ee Y hS v' w h) ∧ (ee Y hS v' w h).deg = 1 ∧
      ∀ y, Valued.v ((ee Y hS v' w h).f y) = Valued.v y :=
  (ex_e Y hS v' w h).choose_spec

def Lam (hS : Y.Spl) (v' : D'.P) (w : D.P) :
    (w.1.adicCompletionIntegers D.F)ˣ →* (v'.1.adicCompletionIntegers D'.F)ˣ :=
  if h : PlaceLiesAbove v'.1 w.1 then localUnitsMap₂ (ee Y hS v' w h) (ee_over_deg_eq_one_and_valued_eq Y hS v' w h).2.2 else 1

variable (hS : Y.Spl)
include hS

theorem Lam_eq {v' : D'.P} {w : D.P} (h : PlaceLiesAbove v'.1 w.1) :
    Lam Y hS v' w = localUnitsMap₂ (ee Y hS v' w h) (ee_over_deg_eq_one_and_valued_eq Y hS v' w h).2.2 := dif_pos h

theorem Lam_cont (v' : D'.P) (w : D.P) : Continuous (Lam Y hS v' w) := by
  by_cases h : PlaceLiesAbove v'.1 w.1
  · rw [Lam_eq Y hS h]; exact continuous_lU _ _
  · rw [Lam, dif_neg h]; exact continuous_const

theorem Lam_inj {v' : D'.P} {w : D.P} (h : PlaceLiesAbove v'.1 w.1) : Function.Injective (Lam Y hS v' w) := by
  rw [Lam_eq Y hS h]; exact injective_lU _ _

theorem Lam_surj {v' : D'.P} {w : D.P} (h : PlaceLiesAbove v'.1 w.1) : Function.Surjective (Lam Y hS v' w) := by
  rw [Lam_eq Y hS h]; exact surjective_lU_of_deg_eq_one _ _ (ee_over_deg_eq_one_and_valued_eq Y hS v' w h).2.1

variable [NeZero f]

def PlacesAboveFormTorsors : Prop := ∀ w : D.P, ∃ t : ZMod f → RamanujanSelberg.Pl D'.F, Function.Injective t ∧
    (∀ v', PlaceLiesAbove v' w.1 ↔ ∃ g, t g = v') ∧ ∀ g, MvP Y.γ (t g) (t (g + 1))

theorem placesAboveFormTorsors_of_torsor (hT : WeightGaloisAction.PTorsor) : PlacesAboveFormTorsors Y := fun w => by
  obtain ⟨v0, h0⟩ := ex_above Y.L.hF w.1
  obtain ⟨t, -, h1, h2, h3⟩ := hT B D D' A A' f Y w.1 (hspl Y hS w) v0 h0
  exact ⟨t, h1, h2, h3⟩

variable (hT : PlacesAboveFormTorsors Y)
include hT

theorem ex_t (w : D.P) : ∃ t : ZMod f → RamanujanSelberg.Pl D'.F, Function.Injective t ∧
    (∀ v', PlaceLiesAbove v' w.1 ↔ ∃ g, t g = v') ∧ ∀ g, MvP Y.γ (t g) (t (g + 1)) := hT w

def tt (w : D.P) : ZMod f → RamanujanSelberg.Pl D'.F := (ex_t Y hS hT w).choose

theorem tt_inj (w : D.P) : Function.Injective (tt Y hS hT w) := (ex_t Y hS hT w).choose_spec.1
theorem tt_lies_over (w : D.P) (g : ZMod f) : PlaceLiesAbove (tt Y hS hT w g) w.1 :=
  ((ex_t Y hS hT w).choose_spec.2.1 _).2 ⟨g, rfl⟩
theorem tt_all (w : D.P) (v' : RamanujanSelberg.Pl D'.F) (h : PlaceLiesAbove v' w.1) : ∃ g, tt Y hS hT w g = v' :=
  ((ex_t Y hS hT w).choose_spec.2.1 v').1 h
theorem tt_moves_to_add_one (w : D.P) (g : ZMod f) : MvP Y.γ (tt Y hS hT w g) (tt Y hS hT w (g + 1)) :=
  (ex_t Y hS hT w).choose_spec.2.2 g
theorem tt_mem (w : D.P) (g : ZMod f) : tt Y hS hT w g ∈ D'.P :=
  (Y.L.hP _).2 ⟨w.1, w.2, tt_lies_over Y hS hT w g⟩

def tf (p : ZMod f × D.P) : D'.P := ⟨tt Y hS hT p.2 p.1, tt_mem Y hS hT p.2 p.1⟩

theorem bijective_tf : Function.Bijective (tf Y hS hT) := by
  constructor
  · rintro ⟨g, w⟩ ⟨g', w'⟩ h
    have h1 : tt Y hS hT w g = tt Y hS hT w' g' := congrArg Subtype.val h
    have hw : w = w' := Subtype.ext (place_below_unique Y.L.hF (tt_lies_over Y hS hT w g) (by rw [h1]; exact tt_lies_over Y hS hT w' g'))
    subst hw
    rw [tt_inj Y hS hT w h1]
  · intro v'
    obtain ⟨v, hv, hov⟩ := (Y.L.hP v'.1).1 v'.2
    obtain ⟨g, hg⟩ := tt_all Y hS hT ⟨v, hv⟩ v'.1 hov
    exact ⟨(g, ⟨v, hv⟩), Subtype.ext hg⟩

def eqv : ZMod f × D.P ≃ D'.P := Equiv.ofBijective _ (bijective_tf Y hS hT)

theorem eqv_val (p : ZMod f × D.P) : (eqv Y hS hT p).1 = tt Y hS hT p.2 p.1 := rfl

theorem eqv_lies_over_snd (p : ZMod f × D.P) : PlaceLiesAbove (eqv Y hS hT p).1 p.2.1 := tt_lies_over Y hS hT p.2 p.1

theorem eqv_ov' (v' : D'.P) : PlaceLiesAbove v'.1 ((eqv Y hS hT).symm v').2.1 := by
  have := eqv_lies_over_snd Y hS hT ((eqv Y hS hT).symm v')
  rwa [Equiv.apply_symm_apply] at this

def LocalUnitsProductMap : (ZMod f → ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) →* ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D' where
  toFun y v' := Lam Y hS v' ((eqv Y hS hT).symm v').2 (y ((eqv Y hS hT).symm v').1 ((eqv Y hS hT).symm v').2)
  map_one' := by funext _; simp
  map_mul' a b := by funext _; simp

theorem continuous_Rm₂ : Continuous (LocalUnitsProductMap Y hS hT) :=
  continuous_pi fun v' => (Lam_cont Y hS _ _).comp ((continuous_apply _).comp (continuous_apply _))

theorem tors_le (g : ZMod f) : CommGroup.torsion (ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) ≤
    (CommGroup.torsion (ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D')).comap ((LocalUnitsProductMap Y hS hT).comp (MonoidHom.mulSingle (fun _ : ZMod f => ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) g)) := fun y hy => by
  rw [Subgroup.mem_comap, CommGroup.mem_torsion]
  rw [CommGroup.mem_torsion] at hy
  exact MonoidHom.isOfFinOrder _ hy

def psi (g : ZMod f) : WeightGroup D →* WeightGroup D' :=
  QuotientGroup.map (CommGroup.torsion (ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D)) (CommGroup.torsion (ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D'))
    ((LocalUnitsProductMap Y hS hT).comp (MonoidHom.mulSingle (fun _ : ZMod f => ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) g)) (tors_le Y hS hT g)

theorem psi_cont (g : ZMod f) : Continuous (psi Y hS hT g) := by
  rw [(QuotientGroup.isQuotientMap_mk (CommGroup.torsion (ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D))).continuous_iff]
  have hc : Continuous (MonoidHom.mulSingle (fun _ : ZMod f => ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D) g) := by
    apply continuous_pi; intro h
    by_cases hh : h = g
    · subst hh; simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]; exact continuous_id'
    · simpa [Pi.mulSingle_eq_of_ne hh] using continuous_const
  exact continuous_quot_mk.comp ((continuous_Rm₂ Y hS hT).comp hc)

def Rb : (ZMod f → WeightGroup D) →* WeightGroup D' where
  toFun z := ∏ g, psi Y hS hT g (z g)
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]

theorem continuous_Rb : Continuous (Rb Y hS hT) :=
  continuous_finsetProd _ fun g _ => (psi_cont Y hS hT g).comp (continuous_apply g)

end ArtinGaloisProofs.DegreeOneLocalUnits
