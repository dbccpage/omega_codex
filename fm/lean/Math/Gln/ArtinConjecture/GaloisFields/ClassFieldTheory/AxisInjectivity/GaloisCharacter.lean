import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.UnitProductIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GaloisReciprocityTransfer
open ArtinGalois.Fam ArtinGalois.Fam.GaloisReciprocityTransfer
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)

theorem ex_nu {B : Base} {D : Datum B} {A : F0 D} (X : CompositeFieldPlaceFacts A) [NumberField (compositeField A)] {v0 : RamanujanSelberg.Pl D.F}
    (hex : ∀ (v : RamanujanSelberg.Pl D.F) (w : RamanujanSelberg.Pl (compositeField A)) (P : Ideal Zb) (hP : P.IsMaximal) (hv : P.under (𝓞 D.F) = v.asIdeal)
      (hw : P.under (𝓞 (compositeField A)) = w.asIdeal), DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A) → ∃ ν, CarriesReciprocity D.F (compositeField A) v w ν)
    (hdec : ∀ P : Ideal Zb, ArtinGalois.Data.Over B.p P → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A))
    {w : RamanujanSelberg.Pl (compositeField A)} (h : w ∈ S0 A v0 ∪ S1 A v0) : ∃ ν, CarriesReciprocity D.F (compositeField A) v0 w ν := by
  rcases h with ⟨P, ⟨hP, hs, hv⟩, hw⟩ | ⟨P, ⟨hP, hs, hv⟩, hw⟩
  · exact hex v0 w P hP hv hw (hdec P (X.sp P hP hs))
  · have := hP
    exact hex v0 w _ (max_smul A.c0 P) ((smul_same' (cGal X) _).trans hv) hw
      (hdec _ (over_smul A.c0 (X.sp P hP hs)))

end ArtinGaloisProofs.GaloisReciprocityTransfer

open ArtinGalois.Fam ArtinGalois.Fam.GaloisReciprocityTransfer ArtinGaloisProofs.GaloisReciprocityTransfer
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.GaloisReciprocityTransfer.n_join_holds : ArtinGalois.Fam.GaloisReciprocityTransfer.N_join := by
  unfold ArtinGalois.Fam.GaloisReciprocityTransfer.N_join
  intro h1 h2 h3 h4
  unfold ArtinGalois.Fam.LocalUnitInjectivity.GalChar
  intro B D A llc _ _ ar ε r hL v0 l hl
  obtain ⟨nf, cm, hconj, hcGv, hcF, hcc, hsp, hdec, hsep⟩ := h1 B D A
  have hFk : D.F ≤ compositeField A := le_trans (le_sup_right : D.F ≤ B.E ⊔ D.F) (le_sup_left : D.kF ≤ D.kF ⊔ A.M)
  have hci : A.c0⁻¹ = A.c0 := inv_eq_of_mul_eq_one_right hcc
  have hck : ∀ x ∈ compositeField A, A.c0 x ∈ compositeField A := fun x hx => by
    rw [← hconj ⟨x, hx⟩]; exact (IsCMField.complexConj (compositeField A) ⟨x, hx⟩).2
  have hck' : ∀ x ∈ compositeField A, A.c0⁻¹ x ∈ compositeField A := by rw [hci]; exact hck
  have hcGv' : ∀ x ∈ A.Gv, A.c0⁻¹ x ∈ A.Gv := by rw [hci]; exact hcGv
  have X : CompositeFieldPlaceFacts A := ⟨hcGv, hcGv', hcc, hcF, hck, hck', hsep, A.hGv.2, hFk, hsp⟩
  obtain ⟨hex, hrel⟩ := h4 D.F (compositeField A) hFk
  have eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ (v : RamanujanSelberg.Pl D.F) (w : RamanujanSelberg.Pl (compositeField A)) (P : Ideal Zb) (hP : P.IsMaximal)
      (hv : P.under (𝓞 D.F) = v.asIdeal) (hw : P.under (𝓞 (compositeField A)) = w.asIdeal),
      DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A) → ∃ ν, CarriesReciprocity D.F (compositeField A) v w ν :=
    fun v w P hP hv hw hd => (hex v w P hP hv hw hd).1
  have hfin := fin X (v0 := v0.1)
  have hchic : ∀ w, Continuous (chi A v0.1 l w) := by
    intro w
    unfold chi
    split_ifs with h0 h1
    · exact hl.comp (carriesReciprocity_nu_of_exists A (ex_nu X eq_zero_of_refineMap_eq_zero_of_cocycle hdec (Or.inl h0))).1
    · exact (hl.comp (carriesReciprocity_nu_of_exists A (ex_nu X eq_zero_of_refineMap_eq_zero_of_cocycle hdec (Or.inr h1))).1).inv
    · exact continuous_const
  have hchiS : ∀ w ∉ hfin.toFinset, chi A v0.1 l w = 1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    unfold chi
    rw [if_neg (fun h => hw (Or.inl h)), if_neg (fun h => hw (Or.inr h))]
  have hunit : ∀ u : (𝓞 (compositeField A))ˣ, ∏ w ∈ hfin.toFinset, chi A v0.1 l w (gU w u) = 1 := fun u =>
    unit_id X hconj (eq_zero_of_refineMap_eq_zero_of_cocycle v0.1) hdec hrel hfin.toFinset (fun w => Set.Finite.mem_toFinset hfin) l u
  have t1 := @h2 B.p B.fp (compositeField A) nf cm hfin.toFinset (chi A v0.1 l) hchic hchiS hunit
  cases t1 with
  | intro n t1 =>
  cases t1 with
  | intro θ t1 =>
  have hn := t1.1
  have hθc := t1.2.1
  have hθv := t1.2.2.1
  have hθr := t1.2.2.2
  clear t1
  let lam : AbsGaloisRat → ℤ_[B.p] := fun g => if hg : g ∈ Gal (compositeField A) then Multiplicative.toAdd (θ ⟨g, hg⟩) -
    Multiplicative.toAdd (θ ⟨A.c0 * g * A.c0⁻¹, gal_conj _ _ hck' hg⟩) else 0
  refine ⟨lam, 2 * n, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hxy : x * y ∈ Gal (compositeField A) := (Gal (compositeField A)).mul_mem hx hy
    simp only [lam, dif_pos hx, dif_pos hy, dif_pos hxy]
    have e1 : (⟨x * y, hxy⟩ : Gal (compositeField A)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    have e2 : (⟨A.c0 * (x * y) * A.c0⁻¹, gal_conj _ _ hck' hxy⟩ : Gal (compositeField A)) =
        ⟨A.c0 * x * A.c0⁻¹, gal_conj _ _ hck' hx⟩ * ⟨A.c0 * y * A.c0⁻¹, gal_conj _ _ hck' hy⟩ :=
      Subtype.ext (by show A.c0 * (x * y) * A.c0⁻¹ = A.c0 * x * A.c0⁻¹ * (A.c0 * y * A.c0⁻¹); group)
    rw [e1, e2, θ.map_mul, θ.map_mul, toAdd_mul, toAdd_mul]
    abel
  · rw [continuousOn_iff_continuous_restrict]
    have hcj : Continuous fun g : Gal (compositeField A) => (⟨A.c0 * g * A.c0⁻¹, gal_conj _ _ hck' g.2⟩ : Gal (compositeField A)) :=
      Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
    refine ((continuous_toAdd.comp hθc).sub (continuous_toAdd.comp (hθc.comp hcj))).congr fun g => ?_
    show _ = lam (g : AbsGaloisRat)
    simp only [lam, dif_pos g.2]
    rfl
  · intro h hh
    have hc := gal_conj _ _ hck' hh
    have hc2 := gal_conj _ _ hck' hc
    simp only [lam, dif_pos hh, dif_pos hc]
    have e : (⟨A.c0 * (A.c0 * h * A.c0⁻¹) * A.c0⁻¹, hc2⟩ : Gal (compositeField A)) = ⟨h, hh⟩ := by
      apply Subtype.ext
      show A.c0 * (A.c0 * h * A.c0⁻¹) * A.c0⁻¹ = h
      rw [hci]
      simp only [← mul_assoc]
      rw [hcc, one_mul, mul_assoc, hcc, mul_one]
    rw [e]
    abel
  · intro P hP hn1 hn2 h hh
    obtain ⟨hi, hk⟩ := Subgroup.mem_inf.1 hh
    have hc := gal_conj _ _ hck' hk
    simp only [lam, dif_pos hk]
    have a1 : θ ⟨h, hk⟩ = 1 := hθr (@pl _ _ P hP)
      (by rw [Set.Finite.mem_toFinset]; exact not_S X rfl hn1 hn2) P hP rfl h hi hk
    have hn1' : ¬ LieOverSamePlace A.Gv (A.c0 • P) A.Pv := fun e => hn2 (by
      have := samePl_smul _ _ hcGv hcGv' e; rwa [smul_smul_inv _ hcc] at this)
    have hn2' : ¬ LieOverSamePlace A.Gv (A.c0 • P) (A.c0 • A.Pv) := fun e => hn1 (by
      have := samePl_smul _ _ hcGv hcGv' e; rwa [smul_smul_inv _ hcc, smul_smul_inv _ hcc] at this)
    have hP' := @max_smul A.c0 P hP
    have a2 : θ ⟨A.c0 * h * A.c0⁻¹, hc⟩ = 1 := hθr (@pl _ _ (A.c0 • P) hP')
      (by rw [Set.Finite.mem_toFinset]; exact not_S X rfl hn1' hn2') _ hP' rfl _ (mul_mul_inv_mem_inertia_smul _ _ _ hi) hc
    rw [a1, a2, toAdd_one, sub_zero]
  · intro x i σ P u g ho hs hsm hi hx
    obtain ⟨hP, hov, -, -⟩ := h3 llc D.F v0.1 ar ε r hL B.p i σ P u g ho hs hi
    have hd := hdec P (hsp P hP hsm)
    obtain ⟨hk, b, hb, hθ⟩ := @core B D A nf h3 llc ar ε r hL hex n θ (chi A v0.1 l) hθv v0.1 i σ P hP u g x
      ho hs hi hx hd
    obtain ⟨ho', hs', hi'⟩ := transp A.c0 hcF ho hs hi
    obtain ⟨hP', hov', -, -⟩ := h3 llc D.F v0.1 ar ε r hL B.p _ _ _ u _ ho' hs' hi'
    have hd' := hdec _ (over_smul A.c0 (hsp P hP hsm))
    obtain ⟨hk', b', hb', hθ'⟩ := @core B D A nf h3 llc ar ε r hL hex n θ (chi A v0.1 l) hθv v0.1 _ _
      (A.c0 • P) hP' u _ x ho' hs' hi' hx hd'
    have hS0 : @pl _ _ P hP ∈ S0 A v0.1 := ⟨P, ⟨hP, hsm, hov⟩, rfl⟩
    have hS1 : @pl _ _ (A.c0 • P) hP' ∈ S1 A v0.1 := ⟨P, ⟨hP, hsm, hov⟩, rfl⟩
    have hn0 : @pl _ _ (A.c0 • P) hP' ∉ S0 A v0.1 := fun h => disj X h hS1
    have e1 : chi A v0.1 l (@pl _ _ P hP) b = l x := by
      rw [chi, if_pos hS0, MonoidHom.comp_apply, hb _ (carriesReciprocity_nu_of_exists A (eq_zero_of_refineMap_eq_zero_of_cocycle _ _ P hP hov rfl hd))]
    have e2 : chi A v0.1 l (@pl _ _ (A.c0 • P) hP') b' = (l x)⁻¹ := by
      rw [chi, if_neg hn0, if_pos hS1, MonoidHom.inv_apply, MonoidHom.comp_apply,
        hb' _ (carriesReciprocity_nu_of_exists A (eq_zero_of_refineMap_eq_zero_of_cocycle _ _ (A.c0 • P) hP' hov' rfl hd'))]
    simp only [lam, dif_pos hk]
    rw [hθ, hθ', e1, e2, toAdd_pow, toAdd_pow, toAdd_inv, smul_neg, sub_neg_eq_add, ← add_nsmul, two_mul]
  · intro v hne x i σ P u g ho hs hsm hi hx
    have hne' : v.1 ≠ v0.1 := fun e => hne (Subtype.ext e)
    obtain ⟨hP, hov, -, -⟩ := h3 llc D.F v.1 ar ε r hL B.p i σ P u g ho hs hi
    have hd := hdec P (hsp P hP hsm)
    obtain ⟨hk, b, -, hθ⟩ := @core B D A nf h3 llc ar ε r hL hex n θ (chi A v0.1 l) hθv v.1 i σ P hP u g x
      ho hs hi hx hd
    obtain ⟨ho', hs', hi'⟩ := transp A.c0 hcF ho hs hi
    obtain ⟨hP', hov', -, -⟩ := h3 llc D.F v.1 ar ε r hL B.p _ _ _ u _ ho' hs' hi'
    have hd' := hdec _ (over_smul A.c0 (hsp P hP hsm))
    obtain ⟨hk', b', -, hθ'⟩ := @core B D A nf h3 llc ar ε r hL hex n θ (chi A v0.1 l) hθv v.1 _ _
      (A.c0 • P) hP' u _ x ho' hs' hi' hx hd'
    have n1 := notMem_union_of_under_ne X (v0 := v0.1) (Q := P) (w := @pl _ _ P hP) rfl hov hne'
    have n2 := notMem_union_of_under_ne X (v0 := v0.1) (Q := A.c0 • P) (w := @pl _ _ (A.c0 • P) hP') rfl hov' hne'
    have e1 : chi A v0.1 l (@pl _ _ P hP) b = 1 := by
      rw [chi, if_neg (fun h => n1 (Or.inl h)), if_neg (fun h => n1 (Or.inr h))]; rfl
    have e2 : chi A v0.1 l (@pl _ _ (A.c0 • P) hP') b' = 1 := by
      rw [chi, if_neg (fun h => n2 (Or.inl h)), if_neg (fun h => n2 (Or.inr h))]; rfl
    simp only [lam, dif_pos hk]
    rw [hθ, hθ', e1, e2, one_pow, toAdd_one, sub_zero]
