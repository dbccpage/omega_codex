import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.MeasuresModuloTorsion
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.EF.BlockStep₂

variable {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {T : F.Lev} {O O' : Type}
  [CommRing O] [CommRing O'] [CA.IsCNL O] [PComplete p O] [CA.IsCNL O'] [PComplete p O']

instance isCompleteNoetherianLocal_iwasawa₃ : CA.IsCNL (Iwasawa O (ClassGroupModTorsion T)) := {}

theorem isRep_twistBy_toG {ρ : MatRep F.G ι O} (h : ρ.IsRep O T.set) :
    (ρ.twistBy (toG T)).IsRep (Iwasawa O (ClassGroupModTorsion T)) T.set :=
  (h.localHom (algebraMap O (Iwasawa O (ClassGroupModTorsion T)))).twist_cl
    (χ := (univChar O (ClassGroupModTorsion T)).comp (ClassGroupModTorsion.mk T).toMonoidHom)
    ((R.Main.isCont_univChar (p := p)).comp (ClassGroupModTorsion.mk T).continuous)

theorem xi_map {ρ : MatRep F.G ι O} (h : ρ.IsRep O T.set) (f : O →+* O') [IsLocalHom f] :
    Associated (xi T (ρ.map f)) (mapCoeff _ f (xi T ρ)) := by
  have e : (ρ.twistBy (toG T)).map (mapCoeff (ClassGroupModTorsion T) f) = (ρ.map f).twistBy (toG T) := by
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    simp [MatRep.twistBy_apply]
  unfold xi
  rw [← e]
  exact (isRep_twistBy_toG h).selmerDetGenerator_localHom (.xi F.le T.isLevel) (mapCoeff (ClassGroupModTorsion T) f)

theorem xi_add {ρ : MatRep F.G ι O} (h : ρ.IsRep O T.set) {w : Place p} (hw : w ∉ T) {φ : F.G}
    (fr : w.IsFrob F.G φ) {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (e : ∀ g, π (toG _ g) = toG T g) :
    Associated (push O π (xi _ ρ)) ((1 - ρ.twistBy (toG T) φ).det * xi T ρ) := by
  have h' : ρ.IsRep O (T.add w).set := h.mono Set.subset_union_left
  have : IsLocalHom (push O π).toRingHom := ⟨(isLocalHom_push (p := p) π).1⟩
  have e' : (ρ.twistBy (toG (T.add w))).map (push O π).toRingHom = ρ.twistBy (toG T) := by
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    simp [MatRep.twistBy_apply, e g]
  have h1 := (isRep_twistBy_toG h').selmerDetGenerator_localHom (.xi F.le (T.add w).isLevel) (push O π).toRingHom
  rw [e'] at h1
  exact h1.symm.trans
    (Fitting.associated_of_span_eq (Selmer.span_Xi_insert F.odd F.le T.isLevel (isRep_twistBy_toG h) hw fr))

omit [Fact p.Prime] in
theorem integ_translate {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {χ : G →* Oˣ}
    (hχ : AdicCont (maximalIdeal O) χ) (e : Iwasawa O G ≃ₐ[O] Iwasawa O G)
    (he : ∀ g, e (of O g) = algebraMap O _ (χ g : O) * of O g) {l : G → O} (hl : CyclicPatchedModules.IsLetter l)
    (hχl : CyclicPatchedModules.IsLetter fun g => (χ g : O)) (μ : Iwasawa O G) :
    CyclicPatchedModules.integ (e μ) l = CyclicPatchedModules.integ μ (fun g => l g * χ g) := by
  have hlc : CyclicPatchedModules.IsLetter (fun g => l g * χ g) := hl.mul hχl
  have hF : CyclicPatchedModules.LetterLinearForms.Cont fun μ => CyclicPatchedModules.integ (e μ) l := by
    refine ⟨fun x y => by rw [map_add, (CyclicPatchedModules.LetterLinearForms.cont hl).map_add], fun n => ?_⟩
    obtain ⟨U, hU⟩ := hl n
    obtain ⟨V, hV⟩ := hχ n
    refine ⟨U ⊓ V, fun x hx => ?_⟩
    let J : Ideal (Iwasawa O G) :=
      { carrier := {x | ∀ y, CyclicPatchedModules.integ (y * x) l ∈ maximalIdeal O ^ n}
        add_mem' := fun {a b} ha hb y => by
          rw [mul_add, (CyclicPatchedModules.LetterLinearForms.cont hl).map_add]; exact add_mem (ha y) (hb y)
        zero_mem' := fun y => by
          rw [mul_zero, ← map_zero (algebraMap O (Iwasawa O G)), ← mul_one (algebraMap O (Iwasawa O G) 0),
            ← map_one (Iwasawa.of O), CyclicPatchedModules.LetterLinearForms.dirac hl]
          simp
        smul_mem' := fun c a ha y => by rw [smul_eq_mul, ← mul_assoc]; exact ha _ }
    have hJ1 : ∀ u ∈ U, of O u - 1 ∈ J := fun u hu y => by
      rw [mul_comm, ← hl.integ_conv]
      refine hl.conv_isLetter _ |>.integ_mem _ fun g => ?_
      have := hl.translate (u : G)
      rw [CyclicPatchedModules.conv, (CyclicPatchedModules.LetterLinearForms.left hl g).integ_linear.map_sub, (CyclicPatchedModules.LetterLinearForms.left hl g).integ_of,
        ← map_one (Iwasawa.of O), (CyclicPatchedModules.LetterLinearForms.left hl g).integ_of, mul_one]
      exact hU g u hu
    have hJ2 : ∀ c ∈ maximalIdeal O ^ n, algebraMap O _ c ∈ J := fun c hc y => by
      rw [mul_comm, ← Algebra.smul_def, hl.integ_linear.map_smul]
      exact Ideal.mul_mem_right _ _ hc
    have le : augIdeal O ((U ⊓ V : OpenSubgroup G) : Set G) ≤ J.comap (e : Iwasawa O G →ₐ[O] Iwasawa O G) := by
      refine augIdeal_le.2 fun u hu => ?_
      rw [Ideal.mem_comap]
      rw [map_sub, map_one]
      change e (of O u) - 1 ∈ J
      rw [he]
      have : algebraMap O (Iwasawa O G) (χ u : O) * of O u - 1
          = (of O u) * algebraMap O _ ((χ u : O) - 1) + (of O u - 1) := by
        rw [map_sub, map_one]; ring
      rw [this]
      exact add_mem (J.mul_mem_left _ (hJ2 _ (hV u hu.2))) (hJ1 u hu.1)
    have := le (show x ∈ _ by rw [← ker_proj]; exact hx)
    simpa using this 1
  refine hF.eq (CyclicPatchedModules.LetterLinearForms.cont hlc) (fun a g => ?_) μ
  rw [map_mul, AlgEquiv.commutes, he, ← mul_assoc, ← map_mul, CyclicPatchedModules.LetterLinearForms.dirac hl, CyclicPatchedModules.LetterLinearForms.dirac hlc]
  ring

theorem exists_shift {χ : F.G →* Oˣ} (hp : (p : O) ∈ maximalIdeal O) (small : ∀ g, (χ g : O) - 1 ∈ maximalIdeal O)
    (level : ∀ g, toG T g = 1 → χ g = 1) :
    ∃ e : Iwasawa O (ClassGroupModTorsion T) ≃ₐ[O] Iwasawa O (ClassGroupModTorsion T),
    (∀ μ l, CyclicPatchedModules.IsLetter l → CyclicPatchedModules.integ (e μ) l = CyclicPatchedModules.integ μ fun g => l g * χ⁻¹ g.out) ∧
    Associated (e (xi T (MatRep.ofChar χ))) (mapCoeff _ (padicIntHom p O) (push _ (ClassGroupModTorsion.mk T) T.zeta)) := by
  have out : ∀ g : ClassGroupModTorsion T, toG T g.out = g := Function.surjInv_eq (toG_surjective T)
  have key : ∀ g h, toG T g = toG T h → χ g = χ h := fun g h a =>
    (inv_mul_eq_one.1 (by simpa using level (g⁻¹ * h) (by simp [a])))
  let χ' : ClassGroupModTorsion T →* Oˣ := MonoidHom.mk' (fun g => χ g.out) fun a b => by
    rw [← map_mul]; exact key _ _ (by simp [out])
  have hχ' : ∀ g, χ' (toG T g) = χ g := fun g => key _ _ (out _)
  have hc : AdicCont (maximalIdeal O) χ'⁻¹ :=
    (AdicCont.of_sub_one_mem (p := p) hp (χ := χ') fun g => small g.out).inv
  let e := twist (maximalIdeal O) hp χ'⁻¹ hc
  refine ⟨e, fun μ l hl => integ_translate hc e (twist_of _ hp _ hc) hl (CyclicPatchedModules.LetterLinearForms.of_adicCont hc) μ, ?_⟩
  have hrep : (MatRep.ofChar χ).IsRep O T.set := by
    have h1 : IsCont O fun g : T.LevelClassGroup => (χ' (ClassGroupModTorsion.mk T g) : O) :=
      isCont_char_iff.2 fun n => by
        obtain ⟨U, hU⟩ := (AdicCont.of_sub_one_mem (p := p) hp (χ := χ') fun g => small g.out).comp (ClassGroupModTorsion.mk T) n
        exact Filter.mem_of_superset U.mem_nhds_one hU
    have := (MatRep.IsRep.one (K := F.G) (S := T.set) (ι := Unit) (R := O) hp).twist_cl
      (χ := χ'.comp (ClassGroupModTorsion.mk T).toMonoidHom) h1
    have hc' : (χ'.comp (ClassGroupModTorsion.mk T).toMonoidHom).comp T.toCl.toMonoidHom = χ := MonoidHom.ext hχ'
    erw [hc'] at this
    exact this
  have : IsLocalHom e.toAlgHom.toRingHom := ⟨fun a ha => by simpa using ha.map e.symm⟩
  have : IsLocalHom (padicIntHom p O) := ⟨fun a ha => by
    by_contra h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p (p := p) ▸
      (IsLocalRing.mem_maximalIdeal a).2 h)
    exact hp (isUnit_of_mul_isUnit_left (by simpa using ha))⟩
  have hpz : (p : ℤ_[p]) ∈ nonunits ℤ_[p] := PadicInt.p_nonunit
  have : CA.IsCNL ℤ_[p] := {}
  have r0 : (MatRep.ofChar (1 : F.G →* ℤ_[p]ˣ)).IsRep ℤ_[p] T.set :=
    MatRep.IsRep.ofChar hpz (.const 1) fun _ _ => rfl
  have e1 : ((MatRep.ofChar χ).twistBy (toG T)).map e.toAlgHom.toRingHom
      = ((MatRep.ofChar (1 : F.G →* ℤ_[p]ˣ)).map (padicIntHom p O)).twistBy (toG T) := by
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    simp [MatRep.twistBy_apply, MatRep.ofChar, e, twist_of, hχ']
    rw [mul_right_comm, ← map_mul]
    simp
  have h1 := (isRep_twistBy_toG hrep).selmerDetGenerator_localHom (.xi F.le T.isLevel) e.toAlgHom.toRingHom
  rw [e1] at h1
  refine h1.symm.trans ((xi_map r0 (padicIntHom p O)).trans (Associated.map (mapCoeff _ (padicIntHom p O)) ?_))
  have : IsLocalHom (push ℤ_[p] (ClassGroupModTorsion.mk T)).toRingHom := ⟨(isLocalHom_push (p := p) (ClassGroupModTorsion.mk T)).1⟩
  have : CA.IsCNL (Iwasawa ℤ_[p] T.LevelClassGroup) := {}
  have hu : (MatRep.ofChar (C.universalChar ℤ_[p] F.G T.set)).IsRep (Iwasawa ℤ_[p] T.LevelClassGroup) T.set :=
    (MatRep.IsRep.one (PComplete.mem_maximalIdeal p _)).twist_cl
      (χ := univChar ℤ_[p] T.LevelClassGroup) (R.Main.isCont_univChar (p := p))
  have e2 : (MatRep.ofChar (C.universalChar ℤ_[p] F.G T.set)).map (push ℤ_[p] (ClassGroupModTorsion.mk T)).toRingHom
      = (MatRep.ofChar (1 : F.G →* ℤ_[p]ˣ)).twistBy (toG T) := by
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    simp [MatRep.twistBy_apply, MatRep.ofChar]
    rfl
  have h2 := hu.selmerDetGenerator_localHom (.xi F.le T.isLevel) (push ℤ_[p] (ClassGroupModTorsion.mk T)).toRingHom
  rw [e2] at h2
  exact h2

end ArtinAllFieldsProofs.MeasuresModuloTorsion
