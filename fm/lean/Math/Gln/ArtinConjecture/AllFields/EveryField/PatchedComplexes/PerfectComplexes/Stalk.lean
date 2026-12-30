import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.RieszProjector
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PerfectComplexOperators
open CategoryTheory ArtinSoluble.CA IsLocalRing _root_.ArtinAllFields.OperatorCalculus ScalarKoszulComplex
open _root_.ArtinAllFields.OperatorCalculus.Mod (ho htpy_iff)
variable {Λ A B₀ B C : Type} {κ : Type*} [CommRing Λ] [CommRing A] [CommRing B₀] [CommRing B] [CommRing C] {Y Y' : ArtinAllFields.OperatorCalculus.Cx A}

theorem within_kos (j : ℤ) : ∀ l : List A, ∃ n, Within n (kosList j l)
  | [] => ⟨j.natAbs, fun i h => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩
  | _ :: l => let ⟨n, h⟩ := within_kos j l; ⟨n + 1, fun i k => (CochainComplex.mappingCone.isZero_X_iff _ _).2 ⟨h _ (by omega), h _ (by omega)⟩⟩

theorem iso_kos {P : ArtinAllFields.OperatorCalculus.Cx A} {j} {I J X : Ideal A} {ε : P.X j →ₗ[A] A ⧸ I} (res : IsRes ε) [IsRegularLocalRing (A ⧸ J)] {c} {r : Fin c → A}
    (ind : RegularLocalRings.Indep (Ideal.Quotient.mk J ∘ r)) (sp : X.map (Ideal.Quotient.mk J) = .span (.range (Ideal.Quotient.mk J ∘ r))) {M : Submonoid A}
    (z : J ≤ RingHom.ker (algebraMap A (Localization M))) (e : X.map (algebraMap A (Localization M)) = I.map (algebraMap _ _)) (φ : A →+* C)
    (un : ∀ a : M, IsUnit (φ a)) : Nonempty ((ho C).obj (kosLine (φ ∘ r) j) ≅ (ho C).obj ((tens φ).cx.obj P)) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Localization M →+* C, ψ.comp (algebraMap _ _) = φ := ⟨_, IsLocalization.lift_comp un⟩
  obtain ⟨k⟩ := res.flat (φ := algebraMap A (Localization M)) (RingHom.flat_algebraMap_iff.2 inferInstance) (r := algebraMap _ _ ∘ r) (by
    let _ := (Ideal.Quotient.lift J _ z).toAlgebra
    have := loc_quot z
    have := IsLocalization.flat (Localization M) (M.map (Ideal.Quotient.mk J))
    have := (IsLocalRing.isRegular_of_perm ind.isRegular (rs' := Finset.univ.toList.reverse.map (Ideal.Quotient.mk J ∘ r)) (by
      rw [List.ofFn_eq_map]; exact ((List.perm_ext_iff_of_nodup (List.nodup_finRange _) (List.nodup_reverse.2 (Finset.nodup_toList _))).2 (by simp)).map _)).1.of_flat (S := Localization M)
    rwa [List.map_map, List.map_reverse] at this) ((span_gens sp z).trans e)
  exact ⟨(ho C).mapIso (kosLine_map j (tens ψ) (algebraMap _ _ ∘ r)).some ≪≫ ((tens ψ).F.mapHomotopyCategory _).mapIso k ≪≫ (ho C).mapIso ((Tot.tens_comp _ ψ).some.app P)⟩

theorem eqv_compl [IsCNL A] (φ : A →+* B) {u : A} {r} (h : Betti u Y r) (un : IsUnit (φ u)) (T : κ → (Y ⟶ Y)) :
    Eqv (fun a => (tens φ).cx.map ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal A)).cx.map (T a))) fun a => (tens φ).cx.map (T a) := by
  let o : 𝟭 _ ⟶ (ArtinAllFields.OperatorCalculus.compl (maximalIdeal A)).F := ⟨fun M => ModuleCat.ofHom (AdicCompletion.of (maximalIdeal A) M), fun _ _ _ => rfl⟩
  let η := Functor.whiskerRight o (tens φ).F
  refine (Eqv.of_isHomotopyEquivalence (isHomotopyEquivalence_map_app_of_betti (tens φ) ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal A)).comp (tens φ)) η (fun r => ?_) h un)
    fun a => (NatTrans.mapHomologicalComplex η _).naturality (T a)).symm
  have : IsIso (o.app (.of A (Fin r → A))) := (ConcreteCategory.isIso_iff_bijective _).2 <|
    have := isAdicComplete_of_finite (M := Fin r → A) (maximalIdeal A); AdicCompletion.of_bijective (maximalIdeal A) (Fin r → A)
  exact (tens φ).F.map_isIso (o.app _)

theorem eqv_nat {𝒞 : Type*} [Category 𝒞] {Φ Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} (e : Φ ≅ Ψ) {V : 𝒞} (T : κ → (V ⟶ V)) :
    Eqv (fun a => Φ.map (T a)) fun a => Ψ.map (T a) := .of_isHomotopyEquivalence ⟨.ofIso (e.app V), rfl⟩ fun a => e.hom.naturality (T a)

variable [IsCNL B₀] [IsCNL B] {f : A →+* B}

theorem exists_form {z : End Y} {j I v} (df : Defines f (maximalIdeal B) z j I v) [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q]
    (le : I ≤ RingHom.ker q) : ∃ (c : A) (u : C) (ℓ : End Y →ₗ[A] A), u * q.comp f c = 1 ∧ ∀ a, q (v a) = u * q.comp f (ℓ a) := by
  obtain ⟨k, e, V⟩ := CyclicPatchedModules.Sd.cuts_ideal_val_comp_of_isArtinianRing df q
  obtain ⟨c, u, y, φ, un, h⟩ := k.exists_coeff
  exact ⟨c, u, φ ∘ₗ ⟨⟨fun a => (a.f j).hom y, fun _ _ => rfl⟩, fun _ _ => rfl⟩, un, fun a =>
    sub_eq_zero.1 ((e.trans ((Ideal.map_eq_bot_iff_le_ker q).2 le)).le ((V a).iff.1 (h a)))⟩

theorem defines_one {z : End Y} {j I v} (df : Defines f (maximalIdeal B) z j I v) :
    ∃ v', Defines f (maximalIdeal B) z j I v' ∧ v' 1 = 1 ∧ ∀ a, v' a - v a ∈ I := by
  have d : Defines f (maximalIdeal B) z j I fun a => if a = 1 then 1 else v a := fun C _ g n => (df C g n).imp_right (.imp_right fun h a => by
    beta_reduce; split_ifs with e
    · rw [e, map_one]; exact val_one
    · exact h a)
  exact ⟨_, d, if_pos rfl, (d.unique (maximalIdeal_le_jacobson _) df).2⟩

theorem part_of_stalk [IsNoetherianRing A] [Monoid κ] (T : κ →* End Y) (T' : κ → (Y' ⟶ Y')) {Y₀ : ArtinAllFields.OperatorCalculus.Cx Λ} {δ : Λ →+* A} (L : Lift δ Y₀ Y) {z w}
    (hw : L.map z = T w) {y : Λ →+* B₀} {h : B₀ →+* B} [IsLocalHom h] (eq : f.comp δ = h.comp y) {j I v₀ v} (one : OneModule y z j)
    (df₀ : Defines y (maximalIdeal B₀) z j I v₀) (df : Defines f (maximalIdeal B) (L.map z) j (I.map h) v) (ne : I.map h ≤ RingHom.ker (residue B))
    {u u' : A} {b} (be : Betti u Y' b) (hu : IsUnit (f u)) (pf : Perf u' Y') {res : Y' ⟶ Y} (ca : Carries res T' fun a => T a) :
    ∃ (Q : Polynomial B) (P : ArtinAllFields.OperatorCalculus.Cx B₀) (ε : P.X j →ₗ[B₀] B₀ ⧸ I), IsRes ε ∧ Q.eval (v (T w)) = 1 ∧ ∀ {C : Type} [CommRing C] (g : B →+* C),
      IsUnit (g (f u')) → ∀ {t}, Isog t res → IsUnit (g (f t)) → ∀ {c} {r : Fin c → C},
      ((ho C).obj (kosLine r j) ≅ (ho C).obj ((tens (g.comp h)).cx.obj P)) → Part (kosLine r j) (fun a => (tens (g.comp f)).cx.map (T' a)) g (comb w Q)
        fun a b => b = v (T a) ∧ InWeakClosure₂ (H := End Y') A (T' '' (T ⁻¹' .range L.map)) (T' a) := by
  obtain ⟨m₀, min⟩ := ArtinAllFields.OperatorCalculus.exists_summand one.cuts.riesz
  obtain ⟨ε₀, t₀⟩ := df₀.top m₀ min
  have R : IsRes ε₀ := ⟨m₀.free, t₀.above, one.exact m₀, t₀.exact, t₀.surj⟩
  have bc := m₀.baseChange L eq (by rw [maximalIdeal_comap]; exact one.cuts.riesz)
  rw [hw] at df bc
  obtain ⟨cu, id, V⟩ := CyclicPatchedModules.Sd.cuts_ideal_val_comp_of_isArtinianRing df (residue B)
  obtain ⟨m, min⟩ := ArtinAllFields.OperatorCalculus.exists_summand cu.riesz
  obtain ⟨⟨ε, t⟩, k, hk⟩ := And.intro (df.top m min) (bc m)
  have un : IsUnit (v (T w)) := (residue_ne_zero_iff_isUnit _).1 fun e => by
    have := cu.isUnit (V _)
    rw [e, map_zero, isUnit_zero_iff, Ideal.Quotient.zero_eq_one_iff, id, (Ideal.map_eq_bot_iff_le_ker _).2 ne] at this
    exact bot_ne_top this
  have sc {a : m₀.P ⟶ m₀.P} {c : B₀} {a'} (e : ∀ y, ε₀ ((a.f j).hom y) = c • ε₀ y) (n : Htpy ((tens h).cx.map a ≫ k.hom) (k.hom ≫ a')) :
      (ho B).map a' = h c • 𝟙 _ := by
    have := Mod.equiv_iff.1 ⟨k, rfl⟩
    have e := htpy_iff.1 ((R.spec.1 a (c • 𝟙 _) (by simpa using e)).map (tens h).F.mapHomotopy)
    rw [← cancel_epi ((ho B).map k.hom), ← Functor.map_comp, ← htpy_iff.1 n, Functor.map_comp, e, Coeff.coeffComplex_map_smul]; simp
  have nl : I.map h ≤ Ideal.torsionOf B _ (𝟙 ((ho B).obj m.P)) := Ideal.map_le_of_le_comap fun c m =>
    (sc (a := 0) (a' := 0) (c := c) (by simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 m]) ⟨.ofEq (by simp)⟩).symm
  obtain ⟨Q, o, H⟩ := exists_part T T' t un be hu pf (G := T ⁻¹' .range L.map) ⟨z, hw⟩ (fun b m => htpy_iff.2 (nl m))
    fun a ⟨a₀, e⟩ => ⟨h (v₀ a₀), htpy_iff.2 (sc (t₀.val a₀) (e ▸ hk a₀))⟩
  refine ⟨Q, _, _, R, o, fun {C} _ g up t is ut c r i => ?_⟩
  obtain ⟨n, bd⟩ : ∃ n, Within n (kosLine r j) := by rw [kosLine_eq]; exact within_kos ..
  refine H g up bd (i ≪≫ (ho C).mapIso ((Tot.tens_comp h g).some.app _).symm ≪≫ HomotopyCategory.isoOfHomotopyEquiv ((tens g).F.mapHomotopyEquiv k)) _ ?_
  exact (Eqv.of_isog is ca ((hat f).comp (tens g)) ut).symm.trans
    ((eqv_compl g (be.coeff (tens f)) (hu.map g) fun a => (tens f).cx.map (T' a)).trans (eqv_nat (Tot.tens_comp f g).some T'))

end ArtinAllFields.EF.Sh.PerfectComplexOperators
