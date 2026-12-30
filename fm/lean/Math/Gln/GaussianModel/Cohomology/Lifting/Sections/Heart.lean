import Gln.GaussianModel.Cohomology.Lifting.Sections.ComplexesOnFibre
import Gln.GaussianModel.Cohomology.Lifting.Sections.LineBundleSections
import Gln.GaussianModel.Ramanujan.Pairing.EulerTorsionSections

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianCohomology.Lift.Sections

open CategoryTheory Limits Function Real RamanujanBound RamanujanBound.Variety RamanujanBound.Pairing Cut Cx
open ObjectProperty (homMk)

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {c : ℝ}

theorem nonempty_sectional {D : Type 1} [Category.{1} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [IsTriangulated D] [Linear k D] {σ : Stability D} {h : Y.G} (J : (regular R h).FullSubcategory ⥤ D) [J.Additive] [J.Linear k]
    (thin : ∀ E, σ.Between (-(π / 4)) (π / 4) (J.obj E))
    (tri : ∀ {E F G : (regular R h).FullSubcategory} (u : E ⟶ F) (v : F ⟶ G), Injective u.hom.hom → Exact u.hom.hom v.hom.hom → Surjective v.hom.hom → IsTri (J.map u) (J.map v))
    {α : σ.Heart (-(π / 4)) → ℝ} (add : RamanujanBound.IsAdditive α) (pos : 0 ≤ c) (le : ∀ E, |α E| ≤ c * σ.mass E.obj) {ν : Y.Rep R → ℝ}
    (eq : ∀ E, ν E.obj = 2 * c * σ.proj 0 (J.obj E) + α ⟨_, (thin E).mono⟩) : Nonempty (Sectional h ν) := by
  let τ : Empty → CatCenter D := Empty.elim
  have sector E : Sector τ σ (J.obj E) := ⟨(·.elim), thin E⟩
  let ρ (E : TorsionHeart τ σ) := 2 * c * σ.proj 0 E.obj.obj + α E.obj
  have near E : |ρ E - 2 * c * σ.proj 0 E.obj.obj| ≤ c * σ.mass E.obj.obj := by simpa [ρ] using le _
  have euler : IsEuler ρ := isEuler pos near (.add
    (.const_mul (ν := fun E : TorsionHeart τ σ => σ.proj 0 E.obj.obj) (fun _ s => σ.proj_additive 0 (TorsionHeart.shortExact_iff.1 s).isExt) _) (add.comp (Pairing.nilp _).ι))
  let F : _ ⥤ TorsionHeart τ σ := (Pairing.nilp _).lift ((σ.heart _).lift J fun E => (sector E).heart.obj.2) fun E => (sector E).heart.2
  have : F.Additive := ⟨by intros; ext; exact J.map_add⟩
  have : F.Linear k := ⟨by intros; ext; exact J.map_smul ..⟩
  have short {E G H} (u : E ⟶ G) (v : G ⟶ H) (i e s) : (ShortComplex.mk (F.map u) (F.map v) (by ext; exact (tri u v i e s).zero)).ShortExact :=
    TorsionHeart.shortExact_iff.2 (tri u v i e s)
  have plus E : nuPlus ρ (F.obj E) = ν E.obj := (euler.plus_of_positive ((sector E).positive pos near)).trans (eq E).symm
  refine ⟨F ⋙ euler.sections, fun {E G} f K u i e reg => ((euler.isSections F).rank_map f).trans ?_⟩
  have x : Exact u.hom (Variety.Rep.toImage f.hom).hom := fun y => Subtype.ext_iff.trans (e y)
  have s : Surjective (Variety.Rep.toImage f.hom).hom := fun ⟨_, y, e⟩ => ⟨y, Subtype.ext e⟩
  let I : (regular R h).FullSubcategory := ⟨_, fun n => (Rep.Short.of_exact _ _ i x s).fine₃ (reg n) (E.2 n)⟩
  let p : E ⟶ I := homMk (Variety.Rep.toImage f.hom)
  let j : I ⟶ G := homMk (Variety.Rep.fromImage f.hom)
  have y : Exact j.hom.hom (Variety.Rep.toCoker f.hom).hom := LinearMap.exact_subtype_mkQ _
  have : Mono (F.map j) := (short (H := ⟨_, fun n => (Rep.Short.of_exact _ _ Subtype.val_injective y (Submodule.mkQ_surjective _)).fine₃ (I.2 n) (G.2 n)⟩)
    j (homMk (Variety.Rep.toCoker f.hom)) Subtype.val_injective y (Submodule.mkQ_surjective _)).mono_f
  have iso : kernel (F.map f) ≅ F.obj ⟨K, reg⟩ := kernelIsoOfEq (F.map_comp p j) ≪≫ kernelCompMono (F.map p) (F.map j) ≪≫
    (by exact (kernelIsKernel (F.map p)).conePointUniqueUpToIso (short (E := ⟨K, reg⟩) (homMk u) p i x s).fIsKernel)
  rw [euler.plus_congr iso, plus, plus]

variable (X c) in
def weight (v : ℕ) (n : Fin (X.width + 1 + 1)) : ℝ := 2 * c * ((scale _ v).coef n).re

theorem exists_realised {v : ℕ} {σ : Stability (FiniteComplexes X R)} (st : (polar X).Standard (scale _ v) σ) {P : ObjectProperty (FiniteComplexes X R)} [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (cut : ∀ θ E, P E → P (σ.lo θ E)) (f : Map Y X) [f.Linear] [f.Affine] (mem : ∀ E, P ((FinPart.map (push R f)).obj E))
    {α : (subStability σ cut).Heart (-(π / 4)) → ℝ} (add : RamanujanBound.IsAdditive α) (pos : 0 ≤ c) (le : ∀ E, |α E| ≤ c * σ.mass E.obj.obj) :
    ∃ β : ClassSpace Y R →L[ℝ] ℝ, Realised (f.deg (polar X).deg) (weight X c v) β ∧
      ∀ E : Y.Rep R, E.RegularFrom (f.deg (polar X).deg) 0 → ∃ G, G.obj.obj.obj = (push R f).obj ((of Y R).obj E) ∧ β E.cl = α G := by
  classical
  have ample := (polar X).polarises.ample.comap_finite f
  let reg := regular R (f.deg (polar X).deg)
  let J : reg.FullSubcategory ⥤ P.FullSubcategory := (isFin _).lift (reg.ι ⋙ of Y R) (fun E => isFin_of (E.2.isSheaf ample)) ⋙ P.lift _ mem
  have : J.Linear k := ⟨fun u a => by ext; exact (of Y R ⋙ push R f).map_smul a u.hom⟩
  have hl (E) (n : ℕ) (j) : (J.obj E).obj.obj.hl (n • (polar X).deg) j = if j = 0 then .ofReal (E.obj.dimH 0 (n • f.deg (polar X).deg)) else 0 :=
    (cohomologyLength_push ..).trans (by rw [map_nsmul]; exact cohomologyDim_of_fine (E.2 n).cast j)
  have thin E : σ.Between (-(π / 4)) (π / 4) (J.obj E).obj := (st.between_of_cohomologyLength_eq_zero fun n (l : 0 ≤ n) j z => by
    lift n to ℕ using l; rw [natCast_zsmul, hl, ite_eq_right z]).mono (by dsimp; linarith [two_le_pi]) (by dsimp; linarith [two_le_pi])
  have charge E : ell (f.deg (polar X).deg) (weight X c v) E.obj.cl = 2 * c * σ.proj 0 (J.obj E).obj := by
    have (n : ℕ) : (((polar X).toLarge R).obj (J.obj E).obj.obj).chi (n • (polar X).deg) = E.obj.chi (n • f.deg (polar X).deg) := by
      simp only [Axes.Large.chi, Polar.cohomologyDim_toLarge, hl]
      rw [finsum_eq_single _ 0 (by simp +contextual), (E.2 n).cast.chi]
      simp [Rep.dimH]
    simp only [ell_cl _ (E.2.isSheaf ample), Stability.proj, st.Z_eq, this]
    simp [weight, Finset.mul_sum, mul_assoc]
  have thin' E : (subStability σ cut).Between (-(π / 4)) (π / 4) (J.obj E) := ⟨(thin E).1, (thin E).2⟩
  let heart E : (subStability σ cut).Heart (-(π / 4)) := ⟨_, (thin' E).mono⟩
  have small E : |α (heart E)| ≤ ell (f.deg (polar X).deg) (weight X c v) E.obj.cl := by
    grw [charge, ← σ.mass_mul_cos_le' (w := π / 3) (thin E).mono (by positivity) (by angles), cos_pi_div_three, le]
    exact le_of_eq (by ring)
  obtain ⟨C, -, bound⟩ := ClassSpace.exists_norm_cl_le ample 0
  obtain ⟨β, e⟩ := ClassSpace.exists_lift_regular (μ := fun E => if r : reg E then α (heart ⟨E, r⟩) else 0) (g := 0) (g' := 0) (.inr ample)
    (fun E F G s a b d => by
      obtain ⟨u, w, t⟩ : IsExt (heart ⟨E, a.2⟩).obj (heart ⟨F, b.2⟩).obj (heart ⟨G, d.2⟩).obj :=
        (isExt_map_iff P.ι).1 (FinPart.isExt_iff.2 ((isExt_of_short s).map (push R f)))
      simpa only [dite_eq_left (show reg E from a.2), dite_eq_left (show reg F from b.2), dite_eq_left (show reg G from d.2)] using
        add ⟨homMk u, homMk w, ObjectProperty.hom_ext _ t.zero⟩ (Slicing.Heart.shortExact_iff.2 t))
    ample (C := ‖(ell (f.deg (polar X).deg) (weight X c v) : ClassSpace Y R →L[ℝ] ℝ)‖ * C) fun E (r : reg E) _ => by
      grw [dite_eq_left r, norm_eq_abs, small, le_norm_self (ell _ _ _), ContinuousLinearMap.le_opNorm, bound R E r, mul_assoc]
  replace e (E : reg.FullSubcategory) : β E.obj.cl = α (heart E) := (e _ ⟨E.2.isSheaf ample, E.2⟩).trans (dite_eq_left E.2)
  refine ⟨β, ⟨nonempty_sectional J thin' (fun u w i x s => ?_) add pos (by simpa only [mass_subStability]) fun E => congr($(charge E) + $(e E)),
    fun r => (e ⟨_, r⟩).trans_le ((le_abs_self _).trans (small _))⟩, fun E r => ⟨_, rfl, e ⟨E, r⟩⟩⟩
  exact (isTri_map_iff P.ι).1 (FinPart.isTri_iff.2 ((Derived.isTri_of _ ((shortExact_rep ⟨u.hom, w.hom, Cut.comp_eq_zero x⟩).2 ⟨i, x, s⟩)).map (push R f)))

theorem exists_mass_bound {r : ℕ} [NeZero r] (S : Polar X r) (s : Scale r) : ∃ c ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {μ : ClassSpace X R →L[ℝ] ℝ},
    ‖μ‖ ≤ 1 → ∀ (E : FiniteComplexes X R) {m}, S.size E.obj ≤ s.C * m → |μ E.obj.cl| ≤ c * m := by
  obtain ⟨A, pos, a⟩ := Cx.exists_norm_cl_le X
  obtain ⟨B, b⟩ := S.exists_esize_le
  refine ⟨A * B * s.C, by have := s.one_le_C; positivity, fun {R} _ _ _ _ μ one E m le => ?_⟩
  grw [← norm_eq_abs, μ.le_opNorm, one, one_mul, a, ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (KeepsFin.fin (F := S.toLarge R) E.2).ne) (b R E.obj).2,
    ENNReal.toReal_mul, ← Polar.size, le]
  simp [mul_assoc]

variable (X) in
theorem exists_realised_self : ∃ w : Fin (X.width + 1 + 1) → ℝ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (μ : ClassSpace X R →L[ℝ] ℝ), ‖μ‖ ≤ 1 →
    Realised (polar X).deg w μ := by
  obtain ⟨v, h⟩ := (polar X).eventually_standard.exists
  obtain ⟨c, pos, le⟩ := exists_mass_bound (polar X) (scale _ v)
  refine ⟨weight X c v, fun R _ _ _ _ μ one => ?_⟩
  obtain ⟨σ, st⟩ := h R
  have : (⊤ : ObjectProperty (FiniteComplexes X R)).IsTriangulated := { isStableUnderShiftBy _ := ⟨fun _ => id⟩, toIsTriangulatedClosed₂ := .mk' fun _ _ _ => id }
  obtain ⟨β, r, e⟩ := exists_realised st (P := ⊤) (fun _ _ => id) (.id X) (fun _ => trivial) (α := fun E => μ E.obj.obj.obj.cl) (fun T s =>
    (congrArg μ (((Slicing.Heart.shortExact_iff.1 s).isExt.map (ObjectProperty.ι ⊤ ⋙ (isFin _).ι)).cl T.X₁.obj.obj.2 T.X₃.obj.obj.2)).trans (map_add ..))
    pos fun E => le one _ (st.size_le _)
  suffices β = μ from this ▸ r
  refine ClassSpace.ext_regular (.inr (polar X).polarises.ample) 0 0 fun E s r => ?_
  obtain ⟨G, a, b⟩ := e E r
  rw [b, a, cl_push _ (isFin_of s), cl_of s, ClassSpace.push_id]

theorem exists_realised_near {S : X.System (Fin 2)} (flat : X.InjOn .univ (LinearMap.lsmul X.A X.A (S.val 1))) {P : Variety k} [P.Projective] {j : Map P X}
    [j.Linear] [Immersion j] (e : idealOf j = .span {S.val 1}) : ∃ w : Fin (X.width + 1 + 1) → ℝ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R]
      (μ : ClassSpace P R →L[ℝ] ℝ), ‖μ‖ ≤ 1 → ∀ {Y : Variety k} [Y.Projective] (f : Map Y X) [f.Linear] [f.Affine], IsNilpotent (f.ring (S.val 1)) →
        ∀ (i : Map P Y) [i.Linear] [i.Affine], f.comp i = j → ∃ α : ClassSpace Y R →L[ℝ] ℝ, Realised (f.deg (polar X).deg) w α ∧ α ∘L ClassSpace.push i = μ := by
  let T := (polar X).comap j (Immersion.polarises (polar X).polarises)
  obtain ⟨v, h, h₀, gentle⟩ := ((polar X).eventually_standard.and (T.eventually_standard.and (eventually_gentle (-S.deg)))).exists
  obtain ⟨c, pos, le⟩ := exists_mass_bound T (scale _ v)
  refine ⟨weight X (2 * c) v, fun R _ _ _ _ μ one Y _ f _ _ nil i _ _ w => ?_⟩
  obtain ⟨⟨σ, st⟩, σ₀, st₀⟩ := And.intro (h R) (h₀ R)
  have cut := near_lo S (gentle st)
  obtain ⟨L, fibre⟩ := exists_isFibre (R := R) e flat
  have turns := st.turns_push st₀ (Polar.over_comap ..)
  obtain ⟨α, add, small, eq⟩ := fibre.exists_extension (σ := subStability σ cut) (σ₀ := σ₀) (ε := 1 / 10) ⟨turns.1, turns.2⟩ ⟨by norm_num, by linarith [two_le_pi]⟩
    (st.Z_push st₀ (Polar.over_comap ..)) (α₀ := fun E => μ E.obj.cl) (fun A _ C t => (congrArg μ ((FinPart.isExt_iff.1 t).cl A.2 C.2)).trans (map_add ..)) pos
    (fun E => le one E (by
      rw [mass_subStability]
      refine le_of_eq_of_le ?_ (st.size_le _)
      simp only [Polar.size, Polar.esize_toLarge]
      exact congrArg (fun f => (Axes.finiteSupportSum f).toReal) (funext fun l => Finset.sum_congr rfl fun n _ => ((cohomologyLength_push j E.obj _ l).trans (by rw [map_nsmul]; rfl)).symm)))
    (-(π / 4))
  obtain ⟨β, r, value⟩ := exists_realised st cut f (fun E => nil.imp fun n z => (mem_ann (s := ⟨_, _, SetLike.pow_mem_graded n (S.mem 1)⟩)).2
    (kills_push f ((map_pow ..).trans z) E.obj)) (c := 2 * c) (fun _ s => add _ _ _ (isSES_of_shortExact s) (nilp S _)) (by positivity)
    fun E => mass_subStability σ cut _ ▸ small E (nilp S _)
  refine ⟨β, r, ClassSpace.ext_regular (.inr T.polarises.ample) 0 0 fun E s reg => ?_⟩
  subst w
  obtain ⟨G, a, b⟩ := value (E.push i) fun n => (ClassSpace.isSheaf_push_of_le i Map.Affine.out s).fine fun l =>
    (i.tight_of_le Map.Affine.out).same_push.H_eq_bot.1 (by simpa [T] using (reg n).higher l)
  have like : ((E.push i).push f).Like (E.push (f.comp i)) := Rep.like_of_bijective ⟨(f.pushComp i E.toMod).hom, fun r m =>
    congr($(show ((E.push i).push f).op r ≫ (f.pushComp i E.toMod).hom = (f.pushComp i E.toMod).hom ≫ (E.push _).op r from Map.push_ext _ fun m => by
      simp [E.fromPush_act, (E.push i).fromPush_act]) m)⟩ ((Mod.isIso_iff _).1 (f.pushComp i E.toMod).isIso_hom)
  rw [ContinuousLinearMap.comp_apply, ClassSpace.push_cl_of_le i Map.Affine.out s, b, ← cl_of s]
  exact eq G ⟨_, isFin_of s⟩ <| ObjectProperty.isoMk _ <| ObjectProperty.isoMk _ <|
    (pushOf R (f.comp i)).app E ≪≫ (iso_of_like like.symm).some ≪≫ ((pushOf R f).app (E.push i)).symm ≪≫ eqToIso a.symm

end GaussianCohomology.Lift.Sections
