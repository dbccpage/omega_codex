import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing R]
  {S : F.Lev} {n : ℕ} {b : Frame F}

theorem y_ext {f g : Y n b S →+* R} (hf : ∀ y ∈ maximalIdeal _, f y = 0) (hg : ∀ y ∈ maximalIdeal _, g y = 0) : f = g := RingHom.ext fun y => by
  obtain ⟨a, ha⟩ := Y.exists_int y
  simpa using (hf _ ha).trans (hg _ ha).symm

theorem p_mem_of_local [IsLocalRing R] (f : Y n b S →+* R) [IsLocalHom f] : (p : R) ∈ maximalIdeal R :=
  map_natCast f p ▸ map_nonunit f _ (PComplete.mem_maximalIdeal p _)

theorem coef_local [IsLocalRing R] (o : O →+* R) (hp : (p : R) ∈ maximalIdeal R) : IsLocalHom o :=
  ((local_hom_TFAE o).out 4 1).1 (by rwa [IsCoef.maximalIdeal_eq (O := O), Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast])

theorem exists_res [IsLocalRing A] {i : O →+* A} (su : Function.Surjective ((residue A).comp i)) (o : O →+* R) (hp : (p : R) = 0) :
    ∃ r : A →+* R, r.comp i = o ∧ ∀ a ∈ maximalIdeal A, r a = 0 := by
  have le : RingHom.ker ((residue A).comp i) ≤ RingHom.ker o := (le_maximalIdeal (RingHom.ker_ne_top _)).trans (by
    rwa [IsCoef.maximalIdeal_eq (O := O), Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast])
  refine ⟨(RingHom.liftOfSurjective _ su ⟨o, le⟩).comp (residue A), RingHom.liftOfRightInverse_comp ((residue A).comp i) _ (Function.rightInverse_surjInv su) ⟨o, le⟩, fun a ha => ?_⟩
  rw [RingHom.comp_apply, (residue_eq_zero_iff a).2 ha, map_zero]

variable (O n b S) in
theorem exists_base : ∃ 𝒜 : Base O n b S, PEtale p 𝒜.ι := by
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p O)
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p (Y n b S))
  obtain ⟨k⟩ : Nonempty (ResidueField (Y n b S) →+* ResidueField O) :=
    ⟨(ZMod.castHom (dvd_refl p) _).comp (RingEquiv.ofBijective (ZMod.castHom (dvd_refl p) (ResidueField (Y n b S))) ⟨RingHom.injective _,
      residue_surjective.forall.2 fun y => let ⟨a, ha⟩ := Y.exists_int y; ⟨a, by
        rw [map_intCast, ← map_intCast (residue (Y n b S))]; exact (Ideal.Quotient.eq.2 ha).symm⟩⟩).symm.toRingHom⟩
  obtain ⟨A, _, ι, r, h, e⟩ := exists_isStalk p (k.comp (residue _))
  have := h.cnl
  obtain ⟨i, ⟨-, hi⟩, -⟩ := Stalk.lift (Sheet.etale_coef (p := p) (O := O)) h.surj (Int.castRingHom A) (residue O) (Subsingleton.elim _ _)
  have : IsLocalHom (r.comp ι) := by rw [e]; infer_instance
  have := isLocalHom_of_comp ι r
  have le : (maximalIdeal _).map ι ≤ maximalIdeal A := ((local_hom_TFAE ι).out 1 3).1 this
  have H : ∀ a, ∃ o, i o - a ∈ maximalIdeal A := fun a => (residue_surjective (r a)).imp fun o ho u =>
    (u.map r).ne_zero (by rw [map_sub, ← ho, ← hi]; exact sub_self _)
  have su : Function.Surjective ((residue A).comp i) := residue_surjective.forall.2 fun a => (H a).imp fun _ => Ideal.Quotient.eq.2
  let _ := i.toAlgebra
  refine ⟨⟨A, ι, h.flat, ?_, su⟩, h.etale⟩
  rw [ringJacobson_eq_maximalIdeal]
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top le)
  let q := Ideal.Quotient.mk ((maximalIdeal _).map ι)
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have q0 : ∀ y ∈ maximalIdeal _, q.comp ι y = 0 := fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem ι hy)
  have p0 := q0 _ (PComplete.mem_maximalIdeal p _)
  rw [map_natCast] at p0
  obtain ⟨s, s1, s2⟩ := exists_res su (q.comp i) p0
  have : s = q := h.etale.ext (maximalIdeal _) (by rw [p0]; exact zero_mem _) (y_ext (fun y hy => s2 _ (map_nonunit ι y hy)) q0) fun a => by
    obtain ⟨o, ho⟩ := H a
    rw [← sub_eq_zero.1 ((s.map_sub _ _).symm.trans (s2 _ ho)), ← s.comp_apply, s1]
    exact map_nonunit q _ ho
  exact le.antisymm fun a ha => Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.congr_fun this a).symm.trans (s2 a ha))

variable (𝒜 : Base O n b S)

instance ι_local : IsLocalHom 𝒜.ι := ((local_hom_TFAE 𝒜.ι).out 3 1).1 (by rw [← 𝒜.max, ringJacobson_eq_maximalIdeal])
instance pComplete : PComplete p 𝒜.A := .of_mem _ (p_mem_of_local 𝒜.ι)
instance alg_local : IsLocalHom (algebraMap O 𝒜.A) := coef_local _ (p_mem_of_local 𝒜.ι)
instance closed : IsAlgClosed (ResidueField 𝒜.A) :=
  .of_ringEquiv _ _ (RingEquiv.ofBijective (ResidueField.map (algebraMap O 𝒜.A)) ⟨RingHom.injective _, .of_comp (g := residue O) 𝒜.res⟩)

theorem isLocPt : IsLocPt b S 𝒜.P := (isLocPt_universalPoint n b S).map 𝒜.ι

theorem hom_of_etale (h : PEtale p 𝒜.ι) [IsCNL R] [Algebra O R] (f : Y n b S →+* R) [IsLocalHom f] :
    ∃! g : 𝒜.A →ₐ[O] R, ∀ y, g (𝒜.ι y) = f y := by
  have := Sheet.IsCoord.charP_residue (p_mem_of_local f)
  obtain ⟨r, r1, r2⟩ := exists_res 𝒜.res ((residue R).comp (algebraMap O R)) (CharP.cast_eq_zero _ p)
  obtain ⟨g, ⟨g1, g2⟩, un⟩ := Stalk.lift h residue_surjective f r
    (y_ext (fun y hy => r2 _ (map_nonunit 𝒜.ι y hy)) fun y hy => (residue_eq_zero_iff _).2 (map_nonunit f y hy))
  have : g.comp (algebraMap O _) = algebraMap O R := (Sheet.etale_coef (p := p) (O := O)).ext (maximalIdeal R) (Ideal.le_radical (p_mem_of_local f))
    (Subsingleton.elim _ _) fun o => Ideal.Quotient.eq.1 ((RingHom.congr_fun g2 _).trans (RingHom.congr_fun r1 o))
  refine ⟨⟨g, RingHom.congr_fun this⟩, RingHom.congr_fun g1, fun k hk => AlgHom.coe_ringHom_injective (un _ ⟨RingHom.ext hk, RingHom.ext fun a => ?_⟩)⟩
  have le : maximalIdeal 𝒜.A ≤ (maximalIdeal R).comap k := by
    rw [← 𝒜.max, ringJacobson_eq_maximalIdeal]
    exact Ideal.map_le_of_le_comap fun y hy => by rw [Ideal.mem_comap, Ideal.mem_comap, hk]; exact map_nonunit f y hy
  obtain ⟨o, ho⟩ := 𝒜.res (residue _ a)
  replace ho : algebraMap O _ o - a ∈ maximalIdeal 𝒜.A := Ideal.Quotient.eq.1 ho
  rw [← sub_eq_zero.1 ((r.map_sub _ _).symm.trans (r2 _ ho)), ← r.comp_apply, r1]
  have := le ho
  rw [Ideal.mem_comap, map_sub, k.commutes] at this
  exact (Ideal.Quotient.eq.2 this).symm

theorem injective_of_flat {B : Type} [CommRing B] [IsLocalRing A] [IsNoetherianRing A] [Nontrivial R] {f : B →+* A} {g : A →+* R} {I : Ideal B}
    (fl : (g.comp f).Flat) (su : Function.Surjective g) (e : I.map f = maximalIdeal A) : Function.Injective g := by
  algebraize [f, g, g.comp f]
  have := LinearMap.ker_inf_smul_top_eq_smul_of_flat I (IsScalarTower.toAlgHom B A R).toLinearMap su
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _ (IsNoetherian.noetherian _) (fun a ha => ?_) (maximalIdeal_le_jacobson _)
  rw [Ideal.smul_top_eq_map] at this
  refine Submodule.smul_induction_on (p := (· ∈ maximalIdeal A • RingHom.ker g)) (this.le ⟨ha, e.ge (le_maximalIdeal (RingHom.ker_ne_top g) ha)⟩)
    (fun r hr k hk => ?_) fun _ _ => add_mem
  rw [Algebra.smul_def r k]
  exact Ideal.mul_mem_mul (e.le (Ideal.mem_map_of_mem f hr)) hk

theorem etale : PEtale p 𝒜.ι := by
  obtain ⟨ℬ, h⟩ := exists_base O S n b
  obtain ⟨g, hg, -⟩ := hom_of_etale ℬ h 𝒜.ι
  have e : g.toRingHom.comp ℬ.ι = 𝒜.ι := RingHom.ext hg
  have m : (maximalIdeal ℬ.A).map g.toRingHom = maximalIdeal 𝒜.A := by rw [← ℬ.max, Ideal.map_map, e, 𝒜.max]
  have : IsHausdorff ((maximalIdeal ℬ.A).map g.toRingHom) 𝒜.A := by rw [m]; infer_instance
  have su : Function.Surjective g.toRingHom := surjective_of_mk_map_comp_surjective (I := maximalIdeal ℬ.A) _ (by
    rw [m]
    intro a
    obtain ⟨o, ho⟩ := 𝒜.res a
    exact ⟨algebraMap O _ o, (congrArg (residue _) (g.commutes o)).trans ho⟩)
  rw [← e]
  exact (PEtale.of_bijective ⟨injective_of_flat (e ▸ 𝒜.flat) su ℬ.max, su⟩).comp h

theorem I0_eq : 𝒜.AugmentationIdealModP = ideal (Matrix.vecCons (p : 𝒜.A) 𝒜.P.t) := by
  rw [Base.AugmentationIdealModP, I0, fibre, Ideal.map_span, Set.image_insert_eq, map_natCast, ← Set.range_comp, ideal, Matrix.range_cons]; rfl

theorem t_mem (j) : 𝒜.P.t j ∈ 𝒜.AugmentationIdealModP := (I0_eq 𝒜).ge (Ideal.subset_span ⟨j.succ, rfl⟩)
theorem p_mem : (p : 𝒜.A) ∈ 𝒜.AugmentationIdealModP := (I0_eq 𝒜).ge (Ideal.subset_span ⟨0, rfl⟩)

theorem faces (h : Clean n b S) (s : Set (Fin (n + 1))) {J : Ideal 𝒜.A} (hJ : J = Ideal.span (Matrix.vecCons (p : 𝒜.A) 𝒜.P.t '' s)) :
    J.IsPrime ∧ IsIntegrallyClosed (𝒜.A ⧸ J) ∧ ∀ i ∉ s, ∀ x, Matrix.vecCons (p : 𝒜.A) 𝒜.P.t i * x ∈ J → x ∈ J := by
  let _ := 𝒜.ι.toAlgebra
  have : Module.Flat (Y n b S) 𝒜.A := 𝒜.flat
  obtain ⟨c, hc⟩ := (finSuccEquiv n '' s).toFinite.exists_finset_coe
  have e : ∀ i, algebraMap _ 𝒜.A ((finSuccEquiv n i).elim (p : Y n b S) (upt n b S).t) = Matrix.vecCons (p : 𝒜.A) 𝒜.P.t i :=
    Fin.cases (by simp) fun i => by rw [finSuccEquiv_succ]; rfl
  obtain rfl : J = (⊥ ⊔ face p (upt n b S).t c).map (algebraMap _ 𝒜.A) := by
    simp only [hJ, bot_sup_eq, face, Ideal.map_span, hc, Set.image_image, e]
  have := h.nice.of_flat c 𝒜.A (by rw [← ringJacobson_eq_maximalIdeal]; exact 𝒜.max)
  refine ⟨this.1, this.2, fun i hi x => ?_⟩
  rw [← e]
  exact FlatColon.prime (h.nice.isPrime c) (h.nice.notMem c (by rw [← Finset.mem_coe, hc]; simpa))

theorem normal (h : Clean n b S) : 𝒜.AugmentationIdealModP.IsPrime ∧ IsIntegrallyClosed (𝒜.A ⧸ 𝒜.AugmentationIdealModP) ∧ IsFrame (Matrix.vecCons (p : 𝒜.A) 𝒜.P.t) :=
  have := faces 𝒜 h .univ (J := 𝒜.AugmentationIdealModP) (by rw [Set.image_univ, I0_eq])
  ⟨this.1, this.2.1, RegAux.isFrame_of_regular (I0_eq 𝒜 ▸ this.1) fun s => (faces 𝒜 h s rfl).2.2⟩

theorem der_ext [hR : IsAdicComplete (Ideal.span {(p : R)}) R] {f : 𝒜.A →+* R} {d d'} (h : d ∈ Der f ∅) (h' : d' ∈ Der f ∅)
    (e : 𝒜.P.map d = 𝒜.P.map d') : d = d' := by
  have : PComplete p R := .of_mem _ (Ideal.mem_span_singleton_self _)
  have k := sub_mem h h'
  have z : ∀ c, (d - d') (𝒜.ι ((upt n b S).coord c)) = 0 := fun c => sub_eq_zero.2 (by simpa [Base.P] using congrArg (·.coord c) e)
  rw [← sub_eq_zero]
  generalize d - d' = δ at k z
  refine (Sheet.IsDer.extend (z := f) (D := fun _ => 0) (etale 𝒜) ⟨by simp, by simp⟩).unique ⟨⟨k.1, k.2.1⟩, fun y => ?_⟩ ⟨⟨by simp, by simp⟩, fun _ => rfl⟩
  refine Iwasawa.eq_of_forall_mk_eq (Ideal.span {(p : R)}) fun m => ?_
  let q := Ideal.Quotient.mk (Ideal.span {(p : R)} ^ m)
  exact Univ.der_zero ⟨m, by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (p : R)) m)⟩
    (q.comp (f.comp 𝒜.ι)) (d := fun y => q (δ (𝒜.ι y))) ⟨by simp [k.1], by simp [k.2.1], by simp [z]⟩ y

theorem existsUnique_flagDer (𝒜 : Base O (n + 1) b S) (α : Root F (n + 1)) : ∃! d, 𝒜.IsFlagDer α d := by
  have : IsAdicComplete (Ideal.span {(p : 𝒜.A ⧸ 𝒜.root α)}) (𝒜.A ⧸ 𝒜.root α) := by
    simpa [Ideal.map_span] using Sheet.complete_of_surjective (complete_of_le (I := Ideal.span {(p : 𝒜.A)}) (J := maximalIdeal _) inferInstance
      (IsNoetherian.noetherian _) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.le_radical (p_mem_of_local 𝒜.ι))))
      (Ideal.Quotient.mk_surjective (I := 𝒜.root α))
  have : PComplete p (𝒜.A ⧸ 𝒜.root α) := .of_mem _ (Ideal.mem_span_singleton_self _)
  refine existsUnique_of_exists_of_unique ?_ fun d d' h h' => der_ext 𝒜 h.der h'.der (h.flag.trans h'.flag.symm)
  obtain ⟨d, hd, e, -⟩ := exists_flagVec b S α ((Ideal.Quotient.mk (𝒜.root α)).comp 𝒜.ι) (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap]
    refine le_sup_of_le_left (le_of_eq ?_)
    rw [GPt.rootIdeal, Ideal.map_span]
    refine congrArg Ideal.span ?_
    simp [Set.image_union, Set.image_image, Base.P])
  obtain ⟨D, ⟨hD, k⟩, -⟩ := Sheet.IsDer.extend (etale 𝒜) (⟨hd.1, hd.2.1⟩ : Sheet.IsDer ((Ideal.Quotient.mk (𝒜.root α)).comp 𝒜.ι) d)
  obtain rfl : D ∘ 𝒜.ι = d := funext k
  exact ⟨D, ⟨hD.add, hD.mul, by simp⟩, e⟩

end ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
