import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.JointInjectivity

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Rate.Roof HomologicalComplex Function
open FormsAsCovers.Tests.Mods (covers_ofFn)
open scoped ENNReal

abbrev nontrivialInfiniteLength : BigLength ℤ :=
  let ℓ (M : Type) : ℝ≥0∞ := ⨅ _ : Subsingleton M, 0
  have le {M x} (h : x ≠ ∞ → Subsingleton M) : ℓ M ≤ x := (eq_or_ne x ∞).elim (· ▸ le_top) fun n => iInf_le_of_le (h n) bot_le
  have out {M x} (n : x ≠ ∞) (l : ℓ M ≤ x) : Subsingleton M := by_contra fun k => n (top_unique ((iInf_neg k).ge.trans l))
  { elen M := ℓ M
    elength_zero z := iInf_pos (ModuleCat.subsingleton_of_isZero z)
    elength_add S h := by
      have e : Subsingleton S.X₂ ↔ Subsingleton S.X₁ ∧ Subsingleton S.X₃ := by
        have := h.mono_f; have := h.epi_g
        simp only [← ModuleCat.isZero_iff_subsingleton]
        exact ⟨fun z => ⟨z.of_mono S.f, z.of_epi S.g⟩, fun z => h.exact.isZero_X₂ (z.1.eq_of_src ..) (z.2.eq_of_tgt ..)⟩
      by_cases a : Subsingleton S.X₁ <;> by_cases b : Subsingleton S.X₃ <;> simp [ℓ, e, a, b]
    elength_le_iSup_fg M := le fun n => subsingleton_of_forall_eq 0 fun x => Submodule.span_singleton_eq_bot.1 <|
      Submodule.subsingleton_iff_eq_bot.1 (out n (le_iSup₂_of_le _ (@Submodule.fg_span_singleton _ _ _ _ M.isModule x) le_rfl))
    elength_pi_le M := le fun n => @Pi.instSubsingleton _ _ fun k => out n (ENNReal.le_tsum (f := fun k => ℓ (M k)) k)
    elength_le_iSup_quot M N _ z := le fun n => (@Submodule.subsingleton_iff _ _ _ _ M.isModule).1 <| subsingleton_of_bot_eq_top <| z.symm.trans <| iInf_eq_top.2 fun k =>
      (@Submodule.Quotient.subsingleton_iff _ _ _ _ M.isModule _).1 (out n (le_iSup_of_le k le_rfl))
    elength_limOne_le M f := le fun n => by
      let _ k := (M k).isModule
      have onto k : Surjective (f k) := LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 (out n (ENNReal.le_tsum (f := fun k => ℓ (M k ⧸ (f k).range)) k)))
      refine (@Submodule.Quotient.subsingleton_iff _ _ _ _ (_) _).2 (eq_top_iff.2 fun y _ => ⟨Nat.rec 0 fun k x => surjInv (onto k) (x - y k), funext fun k => ?_⟩)
      exact (congrArg _ (surjInv_eq (onto k) _)).trans (sub_sub_cancel ..) }

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} (c : Chart A) {a : G}

theorem Chart.erank_eq {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} (good : ∀ ⦃g⦄, g ∈ A.nef → 𝔸.Good M g) (big : a - c.n • c.u.g ∈ A.nef)
    {T} (p : M.obj (a + c.u.g) ⟶ T) (z : ∀ i, M.act a _ (c.s i).x ≫ p = 0) : erank p = 0 := by
  have nef {k} (l : k ≤ c.n) : a - k • c.u.g ∈ A.nef := Robustness.Ranks.nef_trans big (Robustness.Ranks.nef_sub c.nef l)
  have ma : a ∈ A.nef := by simpa using nef (Nat.zero_le _)
  let X := (𝔸.Q R).obj ((single _ (.up ℤ) 0).obj M)
  obtain ⟨φ, iso⟩ : ∃ φ : M.map (toQuot R) ⟶ (Rows 𝔸 R 0).obj X, ∀ ⦃g⦄, g ∈ A.nef → IsIso (φ.app g) :=
    ⟨(GrMod.mapCoefficientsFunctor 𝒜 (toQuot _)).map ((homologyFunctorSingleIso _ (.up ℤ) 0).inv.app M) ≫ (toRows 𝔸 _ 0).app _,
      fun g m => IsIso.comp_isIso' ((GrMod.mapCoefficientsFunctor 𝒜 (toQuot R) ⋙ GrMod.eval 𝒜 _ g).map_isIso ((homologyFunctorSingleIso _ (.up ℤ) 0).inv.app M)) (isIso_toRows (good m) 0)⟩
  obtain ⟨C, q, t⟩ := IsTri.cone (biproduct.desc fun i => X.times (c.s i).cen c.u.g)
  have k := hrank_add_le_length_mul (a := a - c.u.g) (η := 0) (covers_ofFn c.noZero _) (List.forall_mem_ofFn_iff.2 c.deg)
    (fun k l j p => (cohomologyLength_twist₂ ..).trans <| by
      have := isIso_toRows (good (nef (k := k) (by simpa using l))) j
      rw [show a - c.u.g - k • c.u.g + c.u.g = a - k • c.u.g by abel, Rate.Roof.hl_eq_serreQuotientLength]
      exact (serreQuotientLength_congr (@asIso _ _ _ _ _ this).symm).trans (elength_zero (GrMod.isZero_iff.1 (isZero_single_obj_homology _ _ _ _ p.ne') _))) q <|
    List.forall_mem_ofFn_iff.2 fun i => by
      have := biproduct.ι _ i ≫= t.zero
      rw [biproduct.ι_desc_assoc, comp_zero] at this
      have e : times _ (c.s i).cen c.u.g = (𝔸.twist R c.u.g).map (X.times (c.s i).cen c.u.g) :=
        (cancel_mono ((𝔸.twistAdd R _ _ _ rfl).hom.app X)).1 ((toTwist_twist ..).trans (twist_map_toTwist ..).symm)
      rw [comp_times, e, ← Functor.map_comp, this]; simp
  obtain ⟨e, act⟩ := exists_row_twist X a c.u.g 0
  have := iso ma; have := iso (add_mem ma c.nef)
  rw [sub_add_cancel, mul_zero, le_zero_iff, Robustness.Ranks.hrank_eq_zero] at k
  have := Robustness.Ranks.desc_zero t (v := 𝟙 _) ((Category.id_comp _).trans k) <| show _ ≫ e.hom ≫ inv (φ.app _) ≫ (toQuot R).map p = 0 by
    rw [biproduct.desc_eq, Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Functor.map_comp, Category.assoc, ← Category.assoc _ e.hom, act, (IsIso.eq_inv_comp _).2 (φ.comm ..).symm]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    erw [← (toQuot R).map_comp, z]; simp
  rw [← serreQuotientRank_map, zero_of_epi_comp _ (zero_of_epi_comp _ (zero_of_epi_comp _ this))]
  exact (congrArg serreQuotientRank ((toQuot R).map_zero ..).symm).trans ((serreQuotientRank_map _).trans (by simp))

theorem Chart.skoda (big : a - c.n • c.u.g ∈ A.nef) {x} (m : x ∈ 𝒜 (a + c.u.g)) : ∃ w : _ → B, (∀ k, w k ∈ 𝒜 a) ∧ ∑ k, (c.s k).x * w k = x := by
  let _ := nontrivialInfiniteLength
  let f : (Fin c.n → 𝒜 a) →ₗ[ℤ] 𝒜 (a + c.u.g) := ∑ k, ((Grand.selfMod 𝒜).act a _ (c.s k).x).hom ∘ₗ .proj k
  have z := c.erank_eq (fun _ => A.good) big (cokernel.π (ModuleCat.ofHom f)) fun i => ModuleCat.hom_ext <| LinearMap.ext fun v =>
    (congrArg _ (show _ = f (Pi.single i v) from .symm <| (LinearMap.sum_apply ..).trans <|
      (Fintype.sum_eq_single i fun k n => by simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne n, map_zero]).trans
        (by simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]; rfl))).trans (cokernel.condition_apply (ModuleCat.ofHom f) _)
  rw [imageLength_of_epi] at z
  have := Preadditive.epi_of_isZero_cokernel (ModuleCat.ofHom f) (ModuleCat.isZero_iff_subsingleton.2 (by_contra fun k => ENNReal.top_ne_zero ((iInf_neg (f := fun _ => 0) k).symm.trans z)))
  obtain ⟨w, e⟩ := (ModuleCat.epi_iff_surjective _).1 this ⟨x, m⟩
  refine ⟨(w ·), (w · |>.2), .trans ?_ congr($(e).1)⟩
  simp only [ModuleCat.hom_ofHom, f, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun k _ => (Grand.selfMod_act (by simpa [c.deg] using (c.s k).mem) (w k)).symm

end FormsAsCovers.Summit.Far.Lift
