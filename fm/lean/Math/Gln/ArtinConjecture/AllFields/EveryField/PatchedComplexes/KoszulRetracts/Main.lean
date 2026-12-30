import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Stalk
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Retracts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.KoszulComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ScalarKoszulComplex
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing _root_.ArtinAllFields.OperatorCalculus
open _root_.ArtinAllFields.OperatorCalculus.Mod (ho htpy_iff)
variable {Λ A B₀ B C κ : Type} [CommRing Λ] [CommRing A] [CommRing B₀] [CommRing B] [CommRing C]

theorem span_gens {J X : Ideal A} {r : κ → A} (sp : X.map (Ideal.Quotient.mk J) = .span (.range (Ideal.Quotient.mk J ∘ r))) {φ : A →+* B} (z : J ≤ RingHom.ker φ) :
    Ideal.span (.range (φ ∘ r)) = X.map φ := by
  have := congrArg (Ideal.map (Ideal.Quotient.lift J φ z)) sp.symm
  rwa [Ideal.map_map, Ideal.map_span, ← Set.range_comp] at this

theorem ret_kos {P : ArtinAllFields.OperatorCalculus.Cx A} {j} {I J X : Ideal A} {ε : P.X j →ₗ[A] A ⧸ I} (res : IsRes ε) [IsRegularLocalRing (A ⧸ J)] {c} {r : Fin c → A}
    (ind : RegularLocalRings.Indep (Ideal.Quotient.mk J ∘ r)) (sp : X.map (Ideal.Quotient.mk J) = .span (.range (Ideal.Quotient.mk J ∘ r))) {M : Submonoid A}
    (z : J ≤ RingHom.ker (algebraMap A (Localization M))) (e : X.map (algebraMap A (Localization M)) = I.map (algebraMap _ _)) (φ : A →+* C) (un : ∀ a : M, IsUnit (φ a))
    {T : κ → (P ⟶ P)} {v : κ → A} (val : ∀ a y, ε (((T a).f j).hom y) = v a • ε y) {t : κ → C} (ht : ∀ a, φ (v a) - t a ∈ X.map φ) :
    Ret (fun a => t a • 𝟙 (kosLine (φ ∘ r) j)) fun a => (tens φ).cx.map (T a) := by
  obtain ⟨⟨k⟩, e⟩ : Nonempty ((ho C).obj (kosLine (φ ∘ r) j) ≅ (ho C).obj ((tens φ).cx.obj P)) ∧ X.map φ = I.map φ := by
    obtain ⟨ψ, rfl⟩ : ∃ ψ : Localization M →+* C, ψ.comp (algebraMap _ _) = φ := ⟨_, IsLocalization.lift_comp un⟩
    obtain ⟨k⟩ := res.flat (φ := algebraMap A (Localization M)) (RingHom.flat_algebraMap_iff.2 inferInstance) (r := algebraMap _ _ ∘ r) (by
      let _ := (Ideal.Quotient.lift J _ z).toAlgebra
      have := loc_quot z
      have := IsLocalization.flat (Localization M) (M.map (Ideal.Quotient.mk J))
      have := (IsLocalRing.isRegular_of_perm ind.isRegular (rs' := Finset.univ.toList.reverse.map (Ideal.Quotient.mk J ∘ r)) (by
        rw [List.ofFn_eq_map]; exact ((List.perm_ext_iff_of_nodup (List.nodup_finRange _) (List.nodup_reverse.2 (Finset.nodup_toList _))).2 (by simp)).map _)).1.of_flat (S := Localization M)
      rwa [List.map_map, List.map_reverse] at this) ((span_gens sp z).trans e)
    exact ⟨⟨(ho C).mapIso (kosLine_map j (tens ψ) (algebraMap _ _ ∘ r)).some ≪≫ ((tens ψ).F.mapHomotopyCategory _).mapIso k ≪≫ (ho C).mapIso ((Tot.tens_comp _ ψ).some.app P)⟩,
      by rw [← Ideal.map_map, e, Ideal.map_map]⟩
  have sc {f : P ⟶ P} {a : A} (h : ∀ y, ε ((f.f j).hom y) = a • ε y) : (ho C).map ((tens φ).cx.map f) = φ a • 𝟙 _ := by
    rw [← (ho C).map_id, ← (ho C).map_smul, ← (tens φ).cx.map_id, ← Coeff.coeffComplex_map_smul]
    exact htpy_iff.1 ⟨(tens φ).F.mapHomotopy (res.spec.1 _ _ (by simpa using h)).some⟩
  have nl : I.map φ ≤ Ideal.torsionOf C _ (𝟙 ((ho C).obj ((tens φ).cx.obj P))) := Ideal.map_le_of_le_comap fun a m =>
    (sc (f := 0) (a := a) (by simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 m])).symm.trans (by simp)
  refine (ret_of_iso k fun a => ?_).1
  rw [sc (val a), sub_eq_zero.1 ((sub_smul ..).symm.trans (nl (e.le (ht a))))]; simp

variable [IsCNL B₀] [IsCNL B]

theorem ret_model {y : Λ →+* B₀} {Y : ArtinAllFields.OperatorCalculus.Cx Λ} {z : Y ⟶ Y} (rz : Riesz ((residue B₀).comp y) (End.of z)) (m : Summand y (End.of z)) (h : B₀ →+* B) [IsLocalHom h]
    {δ : Λ →+* A} (K : Coeff δ) {f : A →+* B} (eq : f.comp δ = h.comp y) {T : κ → (Y ⟶ Y)} (c : ∀ a, Htpy (z ≫ T a) (T a ≫ z)) :
    Ret (fun a => (tens h).cx.map (m.act (T a))) fun a => (hat f).cx.map (K.cx.map (T a)) := by
  obtain ⟨m', -⟩ := ArtinAllFields.OperatorCalculus.exists_summand (x := f) (z := (K.lift Y).map z) ((K.lift Y).riesz (by rw [RingHom.comp_assoc, eq]; exact rz.map (ResidueField.map h)))
  obtain ⟨k, hk⟩ := m.baseChange (K.lift Y) eq (by rw [maximalIdeal_comap]; exact rz) m'
  refine (retract_and_retract_of_homotopyEquivalence ⟨k, rfl⟩ fun a => hk (T a)).1.trans ⟨m'.ι, m'.π, ⟨.ofEq m'.ι_π⟩, fun a => ?_⟩
  have c : Htpy _ _ := ⟨(hat f).F.mapHomotopy (K.F.mapHomotopy (c a).some)⟩
  simp only [Functor.map_comp] at c
  exact ⟨⟨(m'.ι_natural m' (f := (hat f).cx.map (K.cx.map (T a))) c).some.symm⟩, m'.π_natural m' (f := (hat f).cx.map (K.cx.map (T a))) c⟩

theorem ret_patch {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {δ : Λ →+* A} {Y V} (L : Lift δ Y ((patchingFunctor x).obj V)) (f : A →+* B) (g : B →+* C) {u r}
    (fin : Betti u ((patchingFunctor x).obj V) r) (un : IsUnit (g (f u))) {T : κ → (Y ⟶ Y)} (U : κ → (V ⟶ V)) (e : ∀ a, L.map (T a) = (patchingFunctor x).map (U a)) :
    Ret (fun a => (tens g).cx.map ((hat f).cx.map (L.C.cx.map (T a)))) fun a => (patchingFunctor ((g.comp f).comp x)).map (U a) := by
  have a := (retract_and_retract_of_homotopyEquivalence (f := L.e.hom) ⟨.ofIso L.e, rfl⟩ fun a => ⟨.ofEq (L.e.inv_comp_eq.1 (e a))⟩).1
  have b := ret_compl g (fin.coeff (tens f)) un fun a => (tens f).cx.map ((patchingFunctor x).map (U a))
  exact ((a.map (hat f)).map (tens g)).trans (b.trans (((ret_of_nat (nonempty_patF_comp_tens_iso x f).some U).map (tens g)).trans (ret_of_nat (nonempty_patF_comp_tens_iso (f.comp x) g).some U)))

theorem comm_prod {Y : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Y} {l : List (End Y)} (h : ∀ a ∈ l, Htpy (a ≫ f) (f ≫ a)) : Htpy (l.prod ≫ f) (f ≫ l.prod) :=
  Mod.cl_eq.1 (show Commute (Mod.cl f) (Mod.clHom l.prod) by
    rw [map_list_prod]; exact .list_prod_right _ _ (List.forall_mem_map.2 fun a m => Mod.cl_eq.2 (h a m)))

variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O}

theorem ret_sheet (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large) (comm : ∀ (𝒮 : Set (S.Fam (n + 1))), ∀ w ∉ S, ∀ k (a : CyclicPatchedModules.Name S S _),
      Htpy ((Pa.ch (.id (S.Tor (n + 1)))).op 𝒮 a ≫ (Pa.ch (.id _)).hecke 𝒮 (F.prime w) k) ((Pa.ch (.id _)).hecke 𝒮 (F.prime w) k ≫ (Pa.ch (.id _)).op 𝒮 a))
    {δ : ArtinAllFields.Pt O (S.Tor (n + 1)) A} {f : A →+* B} (seed : S.IsSeedPt (δ.map f).centre) (tf : tors O _ ≤ RingHom.ker (δ.map f)) :
    ∃ r : Fin (codim (n + 1) S) → B, Ideal.span (Set.range r) = Th.sheet (δ.map f) ∧ ∀ (C : Type) [CommRing C] [IsLocalRing C] (g : B →+* C), IsUnit (p : C) →
      S.IsInterior (((δ.map f).map g).map (residue C)).chr → ∀ (K : Coeff δ) 𝒮, S.IsSupport 𝒮 →
      Ret (fun a : {w // w ∉ S} × ℕ => g ((Th.hecke (δ.map f) (F.prime a.1)).coeff a.2) • 𝟙 (kosLine (g ∘ r) (CyclicPatchedModules.topDeg F (n + 1))))
        fun a => (tens g).cx.map ((hat f).cx.map (K.cx.map ((Pa.ch (.id (S.Tor (n + 1)))).hecke 𝒮 (F.prime a.1) a.2))) := by
  obtain ⟨B₀, _, _, _, y, h, _, _, ch, eq⟩ := exists_chart _ seed
  obtain ⟨r, ind, sp⟩ := Ideal.Quotient.mk_surjective.comp_left.exists.1 (exists_gens re hS ch)
  obtain ⟨-, z, v, lt, one, df, val⟩ := exists_word re hS ch
  obtain ⟨m, min⟩ := ArtinAllFields.OperatorCalculus.exists_summand one.cuts.riesz
  obtain ⟨ε, t⟩ := df.top m min
  obtain ⟨sh, hk⟩ := sheet_hecke re hS ch h
  rw [eq] at tf ⊢
  have tf : (tors O _).map y ≤ RingHom.ker h := Ideal.map_le_of_le_comap tf
  refine ⟨h ∘ r, (span_gens sp tf).trans sh.symm, fun C _ _ g up int K 𝒮 su => ?_⟩
  obtain ⟨b, bd, fam, ub⟩ := exists_off int
  obtain ⟨z₀, e⟩ := loc_eq re hS ch (M := (IsUnit.submonoid C).comap (g.comp h)) (g.comp h) (fun a m => (congrArg g (tf m)).trans (map_zero g))
    (fun a k e => show IsUnit _ from e ▸ up.pow k) bd ub
  let T (𝒮) (a : {w // w ∉ S} × ℕ) := (Pa.ch (.id (S.Tor (n + 1)))).hecke 𝒮 (F.prime a.1) a.2
  have r₁ := ret_kos ⟨m.free, t.above, one.exact m, t.exact, t.surj⟩ ind sp z₀ e (g.comp h) (·.2) (fun a => t.val (T _ a))
    (t := fun a => g ((Th.hecke (y.map h) (F.prime a.1)).coeff a.2)) fun a => by
      rw [← Ideal.map_map, RingHom.comp_apply, ← map_sub]
      have := add_mem (Ideal.mem_map_of_mem h (val _ a.1.2 a.2)) (sh.le (hk _ a.1.2 a.2))
      rw [map_sub, sub_add_sub_cancel] at this
      exact Ideal.mem_map_of_mem g this
  have r₂ := ret_model one.cuts.riesz m h K eq (T := T _) fun a => comm_prod (List.forall_mem_map.2 fun l k => comm _ _ a.1.2 a.2 (.zeta S le_rfl l (lt l k)))
  obtain ⟨k, α, β, αβ, -, nat⟩ := re.imports.equiv_off (S := S) (by first | exact hS.toFull | exact hS.toFull.ample) (δ := .id _) (CyclicPatchedModules.isSupport_ends fun _ => true) su fun J h _ => fam J h
  have r₃ := ret_of_isog (t := T _) (T := T 𝒮) ((K.comp (hat f)).comp (tens g)) (by rw [← eq] at ub; rw [push_id, map_pow]; exact ub.pow k) αβ fun a => nat (.hecke _ a.1.2 a.2)
  exact (r₁.trans (ret_of_nat (Tot.tens_comp h g).some.symm _)).trans ((r₂.map (tens g)).trans r₃)

end ArtinAllFields.EF.Sh.ScalarKoszulComplex
