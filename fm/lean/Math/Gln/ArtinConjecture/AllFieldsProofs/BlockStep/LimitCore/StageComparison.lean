import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.StageCharacters
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.UnitBasisTransfer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯 : Rings p W} {T : F.Lev}

theorem exists_unitBasis_kummerCharacters (m : IsDeepModulus C.S T) :
    ∃ (r q : ℕ) (_ : NeZero q) (u : ℕ → Fin (r + 1) → C.D.Kˣ) (τ : ℕ → Fin (r + 1) → ArtinAllFields.Zeta.Chr q C.D.K) (ψs : ℕ → Fin (r + 1) → ArtinAllFields.Zeta.Chr p C.D.K),
      (∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ), ArtinAllFields.Zeta.IsBasis (C.D.lev T k) (u k) 0 (τ k) (ψs k)) ∧
      ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∃ c : Fin (r + 1) → ZMod p, ∀ b : ℕ → (Af C.D.K)ˣ, ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ),
        ∑ a, c a * (ψs k a (b k)).toAdd = (η (ClassGroupModTorsion.mk T (C.D.limCl T b))).toAdd :=
  exists_unitBasis_transfer C m

theorem exists_chi (m : IsDeepModulus C.S T) (ψ : ClassGroupModTorsion T →* StageRingProduct 𝔯.R) (small : ∀ g i, ¬ IsUnit (ψ g i - 1)) {χ : F.G →* 𝔯.Λˣ} (hχ : ∀ g, χ g = 𝔯.x (ψ (toG T g))) :
    ∃ χ' : ∀ i : StageIndex₂, (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ, (∀ i, IsClassFn (C.D.lev T i.2) (χ' i)) ∧
      C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) (fun i a => (χ' i a : 𝔯.R i.1)) ∧
      C.D.Approx 𝔯.x (derivativeLetter T χ 1 ∘ ClassGroupModTorsion.mk T) (fun i a => (χ' i a⁻¹ : 𝔯.R i.1)) :=
  ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.exists_chi_of C ψ small hχ

theorem eta_cls_map {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {Y Z : Type} {f : (Af K)ˣ → Y}
    (hf : IsClassFn S f) (h : Y → Z) : IsClassFn S fun z => h (f z) where
  smooth := hf.smooth.comp h
  princ x u := by simp only [hf.princ]
  unram x u hu := by simp only [hf.unram x u hu]

theorem eta_cls_comp₂ {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {Y₁ Y₂ Z : Type} {f : (Af K)ˣ → Y₁} {g : (Af K)ˣ → Y₂}
    (hf : IsClassFn S f) (hg : IsClassFn S g) (h : Y₁ → Y₂ → Z) : IsClassFn S fun z => h (f z) (g z) where
  smooth := hf.smooth.comp₂ hg.smooth h
  princ x u := by simp only [hf.princ, hg.princ]
  unram x u hu := by simp only [hf.unram x u hu, hg.unram x u hu]

theorem eta_cls_sum {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {Y ι : Type} [AddCommMonoid Y] [Fintype ι]
    {t : ι → (Af K)ˣ → Y} (h : ∀ a, IsClassFn S (t a)) : IsClassFn S fun z => ∑ a, t a z := by
  have k := Finset.sum_induction (s := Finset.univ) t (fun g => IsClassFn S g) (fun f g hf hg => eta_cls_comp₂ hf hg (· + ·))
    (Pat.cls_const 0) fun a _ => h a
  simpa only [Finset.sum_fn] using k

theorem eta_cls_inv {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {Y : Type} {f : (Af K)ˣ → Y}
    (hf : IsClassFn S f) : IsClassFn S fun z => f z⁻¹ where
  smooth := hf.smooth.comp_continuous continuous_inv
  princ x u := by
    have k := hf.princ (x⁻¹ * (princ u)⁻¹) u
    rw [inv_mul_cancel_right] at k
    rw [mul_inv]; exact k.symm
  unram x u hu := by
    have k := hf.unram (x⁻¹ * (part Sᶜ u)⁻¹) u hu
    rw [inv_mul_cancel_right] at k
    rw [mul_inv]; exact k.symm

theorem eta_isLocallyConstant {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (η : G →* Multiplicative (ZMod p)) :
    IsLocallyConstant fun y : G => η y := by
  have ho := IsFiniteZpModule.isOpen_range_pow (p := p) G 1
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  have : IsTopologicalGroup G := IsFiniteZpModule.isTopologicalGroup (p := p)
  have o : IsOpen ((fun z : G => y⁻¹ * z) ⁻¹' ((powMonoidHom (p ^ 1) : G →* G).range : Set G)) := (continuous_const_mul y⁻¹).isOpen_preimage _ ho
  refine ⟨(fun z : G => y⁻¹ * z) ⁻¹' ((powMonoidHom (p ^ 1) : G →* G).range : Set G), o, ?_, fun z hz => ?_⟩
  · show y⁻¹ * y ∈ (powMonoidHom (p ^ 1) : G →* G).range
    rw [inv_mul_cancel]; exact one_mem _
  obtain ⟨w, hw⟩ := hz
  have k : η (y⁻¹ * z) = 1 := by
    have hw' : w ^ p ^ 1 = y⁻¹ * z := hw
    rw [← hw', map_pow, pow_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  calc η z = η (y * (y⁻¹ * z)) := by rw [mul_inv_cancel_left]
    _ = η y := by rw [map_mul, k, mul_one]

theorem approx_eta (m : IsDeepModulus C.S T) {r : ℕ} (ψs : ℕ → Fin (r + 1) → ArtinAllFields.Zeta.Chr p C.D.K) {χ : F.G →* 𝔯.Λˣ} (χ' : ∀ i : StageIndex₂, (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ)
    (cl : ∀ i, IsClassFn (C.D.lev T i.2) (χ' i)) (ap : C.D.Approx 𝔯.x (derivativeLetter T χ 1 ∘ ClassGroupModTorsion.mk T) (fun i a => (χ' i a⁻¹ : 𝔯.R i.1)))
    (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (c : Fin (r + 1) → ZMod p)
    (hc : ∀ b : ℕ → (Af C.D.K)ˣ, ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ), ∑ a, c a * (ψs k a (b k)).toAdd = (η (ClassGroupModTorsion.mk T (C.D.limCl T b))).toAdd)
    (ψcl : ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ), ∀ a, IsClassFn (C.D.lev T k) (ψs k a)) :
    ∃ la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1, (∀ i, IsClassFn (C.D.lev T i.2) (la i)) ∧
      (∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), la i = fun z => (((∑ a, c a * (ψs i.2 a z).toAdd : ZMod p)).val : 𝔯.R i.1) * (χ' i z⁻¹ : 𝔯.R i.1)) ∧
      C.D.Approx 𝔯.x (derivativeLetter T χ (fun g => (η (toG T g)).toAdd) ∘ ClassGroupModTorsion.mk T) la := by
  classical
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  let fo : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1 := fun i z =>
    (((∑ a, c a * (ψs i.2 a z).toAdd : ZMod p)).val : 𝔯.R i.1) * (χ' i z⁻¹ : 𝔯.R i.1)
  have hfo : ∀ i : StageIndex₂, (∀ a, IsClassFn (C.D.lev T i.2) (ψs i.2 a)) → IsClassFn (C.D.lev T i.2) (fo i) := fun i h =>
    eta_cls_comp₂ (eta_cls_sum fun a => eta_cls_map (h a) fun v => c a * v.toAdd)
      (eta_cls_inv (cl i)) fun s v => ((s : ZMod p).val : 𝔯.R i.1) * ((v : (𝔯.R i.1)ˣ) : 𝔯.R i.1)
  let la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1 := fun i => if IsClassFn (C.D.lev T i.2) (fo i) then fo i else 0
  have cls : ∀ i, IsClassFn (C.D.lev T i.2) (la i) := fun i => by
    dsimp only [la]; split_ifs with k
    exacts [k, Pat.cls_const 0]
  have laeq : ∀ i : StageIndex₂, (∀ a, IsClassFn (C.D.lev T i.2) (ψs i.2 a)) → la i = fo i := fun i h => if_pos (hfo i h)
  have ev : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), la i = fo i := Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun _ => ψcl.mono fun _ h => laeq _ h)
  refine ⟨la, cls, ev, ⟨cls, fun a => ?_⟩⟩
  have hap : 𝔯.x (fun i => (χ' i (a i)⁻¹ : 𝔯.R i.1)) =
      (derivativeLetter T χ 1 ∘ ClassGroupModTorsion.mk T) (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl T fun m => a (j, m)) := ap.lim a
  have lc : IsLocallyConstant fun y : T.LevelClassGroup => η (ClassGroupModTorsion.mk T y) := (eta_isLocallyConstant η).comp_continuous (map_continuous (ClassGroupModTorsion.mk T))
  have tl := Pat.tendsto_lim (fun j => C.D.limCl T fun m => a (j, m))
  have evj : ∀ᶠ j in (ArtinSoluble.NatHyperfilter : Filter ℕ), η (ClassGroupModTorsion.mk T (C.D.limCl T fun m => a (j, m))) =
      η (ClassGroupModTorsion.mk T (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl T fun m => a (j, m))) :=
    tl.eventually ((lc.isOpen_fiber _).mem_nhds rfl)
  have key : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), la i (a i) =
      (((η (ClassGroupModTorsion.mk T (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl T fun m => a (j, m)))).toAdd.val : ℕ) : 𝔯.R i.1) *
        (χ' i (a i)⁻¹ : 𝔯.R i.1) := by
    refine Pat.eventually_stageUltrafilter_iff.2 (evj.mono fun j hj => ?_)
    have h2 := hc fun m => a (j, m)
    beta_reduce at h2
    filter_upwards [ψcl, h2] with m h1 h3
    rw [laeq (j, m) h1]
    show (((∑ b, c b * (ψs m b (a (j, m))).toAdd : ZMod p)).val : 𝔯.R j) * (χ' (j, m) (a (j, m))⁻¹ : 𝔯.R j) = _
    rw [h3, hj]
  have ae := factorsThroughGerm_of_isLim 𝔯.lim
  have e1 : 𝔯.x (fun i => la i (a i)) =
      𝔯.x ((((η (ClassGroupModTorsion.mk T (Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) fun j => C.D.limCl T fun m => a (j, m)))).toAdd.val : ℕ) : StageRingProduct 𝔯.R) *
        fun i => (χ' i (a i)⁻¹ : 𝔯.R i.1)) := by
    rw [← sub_eq_zero, ← map_sub]
    exact ae _ (key.mono fun i h => by rw [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, h, sub_self])
  have hg : ∀ g : ClassGroupModTorsion T, toG T g.out = g := Function.surjInv_eq (toG_surjective T)
  rw [e1, map_mul, map_natCast, hap]
  simp only [Function.comp_apply, derivativeLetter, Pi.one_apply, ZMod.val_one, Nat.cast_one, one_mul, hg]

theorem isLetter_small_hom {G Λ : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ]
    (hp : (p : Λ) ∈ maximalIdeal Λ) (f : G →* Λ) (hf : ∀ g, f g - 1 ∈ maximalIdeal Λ) : CyclicPatchedModules.IsLetter f := fun N => by
  refine ⟨⟨(powMonoidHom (p ^ N) : G →* G).range, ArtinSoluble.IsFiniteZpModule.isOpen_range_pow G N⟩, fun g h hh => ?_⟩
  obtain ⟨a, rfl⟩ := hh
  have key : ∀ k : ℕ, f a ^ p ^ k - 1 ∈ maximalIdeal Λ ^ (k + 1) := fun k => by
    induction k with
    | zero => simpa using hf a
    | succ k ih =>
      rw [pow_succ p k, pow_mul, ← geom_sum_mul, pow_succ (maximalIdeal Λ) (k + 1), mul_comm (maximalIdeal Λ ^ (k + 1))]
      refine Ideal.mul_mem_mul ((Ideal.Quotient.eq_zero_iff_mem).1 ?_) ih
      have e : Ideal.Quotient.mk (maximalIdeal Λ) (f a ^ p ^ k) = 1 := by
        rw [map_pow, show Ideal.Quotient.mk (maximalIdeal Λ) (f a) = 1 from (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hf a), one_pow]
      simpa [map_sum, e] using (Ideal.Quotient.eq_zero_iff_mem).2 hp
  rw [powMonoidHom_apply, map_mul, map_pow, ← mul_sub_one]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right N.le_succ (key N))

omit [Fact p.Prime] in
theorem isLetter_lc_cast {G Λ : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ]
    (l : LocallyConstant G ℤ) : CyclicPatchedModules.IsLetter fun g => (l g : Λ) := fun N => by
  have lc := ((l.2.comp_continuous (continuous_snd.mul continuous_fst)).prodMk (l.2.comp_continuous (continuous_snd (X := G)))) {z | z.1 = z.2}
  obtain ⟨V, h, o, m⟩ := eventually_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun u g => l (g * u) = l g)
    fun g _ => lc.mem_nhds (congrArg l (mul_one g)))
  obtain ⟨U, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨U.toOpenSubgroup, fun g u hu => by simp [h u (le hu) g trivial]⟩

theorem exists_lifts (m : IsDeepModulus C.S T) (ψ : ClassGroupModTorsion T →* StageRingProduct 𝔯.R) (small : ∀ g i, ¬ IsUnit (ψ g i - 1)) {χ : F.G →* 𝔯.Λˣ} (hχ : ∀ g, χ g = 𝔯.x (ψ (toG T g)))
    (κ : ∀ i : StageIndex₂, C.D.X.KroneckerData (𝔯.R i.1)) (hκ : ∀ i N₁ N₂ s U, ArtinAllFields.Zeta.kernel (κ i) N₁ N₂ s U = algebraMap W _ (ArtinAllFields.Zeta.kernel (C.D.kr C.th i.2) N₁ N₂ s U))
    (χ' : ∀ i : StageIndex₂, (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ) (cl : ∀ i, IsClassFn (C.D.lev T i.2) (χ' i))
    (ap : C.D.Approx 𝔯.x (fun g => (χ (ClassGroupModTorsion.mk T g).out : 𝔯.Λ)) (fun i a => (χ' i a : 𝔯.R i.1))) (l : LocallyConstant (ClassGroupModTorsion T) ℤ) :
    ∃ la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1, (∀ i, IsClassFn (C.D.lev T i.2) (la i)) ∧
      C.D.Approx 𝔯.x ((fun g => (l g : 𝔯.Λ)) ∘ ClassGroupModTorsion.mk T) (fun i => ArtinAllFields.Zeta.bdLetter (κ i) (C.D.lev T i.2) (χ' i) (la i)) := by
  have st : ∀ j, IsSt p (𝔯.R j) := 𝔯.st
  have sm : ∀ g, 𝔯.x (ψ g) - 1 ∈ maximalIdeal 𝔯.Λ := fun g => (FixedFieldPlaces.mem_max 𝔯.lim st _).2
    ⟨fun i => ψ g i - 1, fun i => (FixedFieldPlaces.nil_iff (st _) _).2 (small g i), (map_sub 𝔯.x (ψ g) 1).trans (by rw [map_one])⟩
  have hp : (p : 𝔯.Λ) ∈ maximalIdeal 𝔯.Λ := (FixedFieldPlaces.mem_max 𝔯.lim st _).2 ⟨(p : StageRingProduct 𝔯.R), fun i => (st i.1).nil, map_natCast 𝔯.x p⟩
  have out : ∀ g : ClassGroupModTorsion T, toG T g.out = g := fun g => Function.surjInv_eq (toG_surjective T) g
  have e : (fun g : ClassGroupModTorsion T => (χ g.out : 𝔯.Λ)) = fun g => 𝔯.x (ψ g) := funext fun g => by rw [hχ, out]
  have hl : CyclicPatchedModules.IsLetter fun g : ClassGroupModTorsion T => (χ g.out : 𝔯.Λ) := by rw [e]; exact isLetter_small_hom hp (𝔯.x.toMonoidHom.comp ψ) sm
  have sχ : ∀ g, ¬ IsUnit ((χ g : 𝔯.Λ) - 1) := fun g => by rw [hχ]; exact (IsLocalRing.mem_maximalIdeal _).1 (sm _)
  have lev : ∀ g, toG T g = 1 → χ g = 1 := fun g h => Units.ext (by rw [hχ, h, map_one, map_one, Units.val_one])
  obtain ⟨ν, -, k, hk, -, hbd⟩ := C.exists_lift sχ lev m (isLetter_lc_cast (Λ := 𝔯.Λ) l)
  obtain ⟨la, hla⟩ := C.D.exists_approx 𝔯.lim (hk.comp (ClassGroupModTorsion.mk T))
  refine ⟨la, hla.cls, ?_⟩
  rw [← hbd]
  exact C.approx_bd m.le hk hla hl ap κ fun i => funext₂ fun s U => hκ i 1 1 s U


theorem isChar_stageCharacters {y : Datum n (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (i : StageIndex₂) : IsChar p (C.D.lev C.S i.2) (C.D.stageCharacter₂ ⟨y.δ, 0, 0⟩ i) :=
  C.D.isChar ok i

end ArtinAllFieldsProofs.ClassFunctionLimit
