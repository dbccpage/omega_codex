import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FibreComplexes
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂.FiniteCoverBranch
open CategoryTheory MonoidalCategory Limits Sh
open HomologicalComplex (homologyMap homologyMap_comp homologyMap_id)
open ArtinAllFields.OperatorCalculus (Htpy tens)
variable {A k : Type} [CommRing A] [Field k] {Y Z : ArtinAllFields.OperatorCalculus.Cx k} {f : A →+* k} {u : A}

def degs (Y : ArtinAllFields.OperatorCalculus.Cx k) : Set ℤ := {j | ¬ Subsingleton (Y.homology j)}

structure HasFiniteTotalHomology (Y : ArtinAllFields.OperatorCalculus.Cx k) : Prop where
  dim : ∀ j, Module.Finite k (Y.homology j)
  bdd : (degs Y).Finite

theorem onto {φ : Y ⟶ Z} {ψ} (s : Htpy (ψ ≫ φ) (𝟙 _)) (j) : Function.Surjective (homologyMap φ j).hom := fun x => by
  have e := s.some.homologyMap_eq j
  rw [homologyMap_comp, homologyMap_id] at e
  exact ⟨_, congr($(e).hom x)⟩

theorem degs_le {φ : Y ⟶ Z} {ψ} (s : Htpy (ψ ≫ φ) (𝟙 _)) : degs Z ⊆ degs Y := fun j n _ => n (onto s j).subsingleton

theorem degs_perf {P : ArtinAllFields.OperatorCalculus.Cx A} (h : Sh.Perf u P) (ne : f u ≠ 0) : (degs ((tens f).cx.obj P)).Finite := h.elim fun r h =>
  r.support.finite_toSet.subset fun j n => Finsupp.mem_support_iff.2 fun z =>
    have ⟨_, l⟩ := HomotopyMultiplicities.finite_homology (h.coeff (tens f)) ne j
    n (Module.finrank_zero_iff.1 (Nat.le_zero.1 (l.trans z.le)))

theorem degs_tensor (a : (degs Y).Finite) (b : (degs Z).Finite) : (degs (Y ⊗ Z)).Finite := by
  obtain ⟨ι, q, h, -⟩ := RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.exists_flat Y
  obtain ⟨ι', q', h', -⟩ := RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.exists_flat Z
  have t := Sh.Kunneth₂.htpy_tensor h h'
  rw [← tensorHom_comp_tensorHom, id_tensorHom_id] at t
  refine (a.add b).subset ((degs_le t).trans fun m n => by_contra fun no => n (ModuleCat.subsingleton_of_isZero ?_))
  have : Subsingleton ((RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.flat Y ⊗ RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.flat Z).X m) := subsingleton_of_forall_eq 0 fun x => by
    refine Sh.Kunneth₂.tensorObj_map_mem_of_tmul .id (⊥ : Submodule k ((RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.flat Y ⊗ RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.flat Z).X m)) (fun j v w => by_contra fun n => ?_) x
    exact no ⟨m - j, fun s => n (by simp [s.elim v 0]), j, fun s => n (by simp [s.elim w 0]), sub_add_cancel ..⟩
  exact (HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton _)).isZero_homology

theorem hasFiniteTotalHomology_tens {P Q K : ArtinAllFields.OperatorCalculus.Cx A} {d : ℤ} {ε : (P ⊗ Q)⟦d⟧ ⟶ K} (cone : Betti u (CochainComplex.mappingCone ε) 0) (be : ∃ r, Betti u K r) {v} (e : v = u)
    (a : Sh.Perf v P) (b : Sh.Perf v Q) (ne : f u ≠ 0) : HasFiniteTotalHomology ((tens f).cx.obj K) := by
  subst e
  obtain ⟨he, -⟩ := cone.isHomotopyEquivalence_coeff_map (tens f) ne.isUnit
  obtain ⟨m, -⟩ := RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.exists_tensor f P Q
  have h := (degs_tensor (degs_perf a ne) (degs_perf b ne)).subset (degs_le ⟨.ofEq m.inv_hom_id⟩)
  have sh (Y : ArtinAllFields.OperatorCalculus.Cx k) : degs (Y⟦d⟧) ⊆ (d + ·) ⁻¹' degs Y := fun j =>
    mt ((CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} k) d j _ rfl).app Y).toLinearEquiv.toEquiv.subsingleton_congr.2
  exact ⟨fun j => (HomotopyMultiplicities.finite_homology (be.choose_spec.coeff (tens f)) ne j).1, (((h.preimage (add_right_injective d).injOn).subset (sh _)).subset
    (degs_le ⟨.ofEq (((tens f).cx.commShiftIso d).app (P ⊗ Q)).hom_inv_id⟩)).subset (degs_le ⟨he.homotopyInvHomId⟩)⟩

theorem HasFiniteTotalHomology.ker {P P' : ArtinAllFields.OperatorCalculus.Cx A} {res : P ⟶ P'} (H : HasFiniteTotalHomology ((tens f).cx.obj (kernel res))) (sp : ∀ i, IsSplitEpi (res.f i)) {res' : Y ⟶ Z}
    (e : (tens f).cx.obj P ≅ Y) (e' : (tens f).cx.obj P' ≅ Z) (sq : (tens f).cx.map res ≫ e'.hom = e.hom ≫ res') : HasFiniteTotalHomology (kernel res') :=
  have i : (tens f).cx.obj (kernel res) ≅ kernel res' :=
    (RankInduction₂.Purity₃.FaceLemmas.FibreComplexes.shortExact_tens f res sp).fIsKernel.conePointUniqueUpToIso (limit.isLimit _) ≪≫ kernel.mapIso _ _ e e' sq
  ⟨fun j => have := H.1 j; .of_surjective _ (onto ⟨.ofEq i.inv_hom_id⟩ j), H.2.subset (degs_le ⟨.ofEq i.inv_hom_id⟩)⟩

theorem HasFiniteTotalHomology.pat {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {P P' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {res : P ⟶ P'}
    (H : HasFiniteTotalHomology ((tens f).cx.obj (kernel ((patchingFunctor x).map res)))) (sp : ∀ i, IsSplitEpi (((patchingFunctor x).map res).f i)) : HasFiniteTotalHomology (kernel ((patchingFunctor (f.comp x)).map res)) :=
  have ⟨e⟩ := Tot.tens_comp x f
  H.ker sp (e.app (ArtinAllFields.OperatorCalculus.pi P)) (e.app (ArtinAllFields.OperatorCalculus.pi P')) (e.hom.naturality (ArtinAllFields.OperatorCalculus.piMap res))

variable {p n N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {C : Ctx F W} {𝔯 : Rings p W} (P : Step C 𝔯 n N)

attribute [local irreducible] patchingFunctor tot in
theorem fin_end [CharZero k] (x : 𝔯.Λ →+* k) (disc : x (𝔯.x P.y.disc) ≠ 0) (b le) : HasFiniteTotalHomology (kernel (P.res x (C.D.faces n 1 C.S {b}) (C.D.faces n 1 C.S ∅) le)) := by
  have : NeZero n := ⟨P.pos⟩
  obtain ⟨y₁, y₂, sum, o₁, o₂⟩ := P.ok.exists_sum P.nb
  obtain ⟨c, sl⟩ := P.slope
  have tw : IsTower P.B.V P.π := P.test.isTower
  have ae := factorsThroughGerm_of_isLim 𝔯.lim
  obtain ⟨e, h⟩ := C.D.face_left 𝔯.lim P.ok o₁ o₂ sum b (B := up P.B) P.wild tw sl (B' := P.B) rfl fun _ _ => rfl
  have a := Sh.Kunneth₂.perf_disc (y := P.y) (z := y₁) (Fin.castAddEmb 1) (fun _ => by rw [sum.δ]; exact Fin.append_left ..)
    (C.D.perf_bcx_of_isSlope (ok := o₁) (nb := sum.nb₁) (ae := ae) (h𝒜 := .inl rfl) P.wild tw sl)
  have a' := Sh.Kunneth₂.perf_disc (y := P.y) (z := y₂) (Fin.natAddEmb n) (fun _ => by rw [sum.δ]; exact Fin.append_right ..)
    (C.D.betti_and_perf_ocx (ok := o₂) (nb := sum.nb₂) (ae := ae) (h𝒜 := .inl rfl)).2
  have H := hasFiniteTotalHomology_tens (f := x) h.cone h.betti (by rw [𝔯.x.map_mul, map_natCast]) a a' (by rw [x.map_mul, map_natCast]; exact mul_ne_zero (NeZero.ne _) disc)
  exact HasFiniteTotalHomology.pat (f := x) (x := 𝔯.x) H h.split

end ArtinAllFields.EF.BlockStep₂.FiniteCoverBranch
