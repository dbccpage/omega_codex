import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Operators
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Frame
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.RingsAndCharacters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Rank
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Frame
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open scoped ArtinAllFields.CyclicPatchedModules.PolarWords
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem approx_divBy (χ : S.LevelClassGroup →ₜ* Γ) {f} (h : S.IsFn f) (φ : ∀ m, (ArtinAllFields.Cx.Af (F.StageField m))ˣ → ℤ_[p]) {la : ∀ i, StageIdeles F i → StageRing W Γ i.1}
    (cl : ∀ i : StageIndex₂, IsClassFn (S.st i.2) (la i)) (e : ∀ (i : StageIndex₂) x, la i x = algebraMap _ _ (φ i.2 x))
    (t : ∀ x : F.IdeleSequence, ∃ g, S.recCl x = S.toCl g ∧ Tendsto (fun m => φ m (x m)) NatHyperfilter (nhds (f g))) :
    Approx (divBy (OO W) χ f) fun i x => la i x * chrCl W χ i x⁻¹ := by
  refine ⟨fun i => by simpa only [map_inv] using cls_comp₂ (cl i) (isClassFn_chrCl W χ i) fun a b => a * b⁻¹.val, fun x => ?_⟩
  have a : Tendsto (fun i : StageIndex₂ => φ i.2 (x i)) StageUltrafilter₃ (nhds (f (S.out (limCl S x)))) := by
    obtain ⟨c, rfl⟩ := h
    rw [Function.comp_apply, S.toCl_out]
    refine tendsto_nhds.2 fun U o m => eventually_stageUltrafilter_iff.2 ?_
    filter_upwards [((c.continuous.tendsto _).comp (tendsto_lim fun j => S.recCl fun m => x (j, m))).eventually_mem (o.mem_nhds m)] with j m
    obtain ⟨g, e, t⟩ := t fun m => x (j, m)
    rw [Function.comp_apply, e] at m
    exact t (o.mem_nhds m)
  have b : (lim W Γ fun i => (chrCl W χ i (x i)⁻¹).val) = of (OO W) (χ (limCl S x))⁻¹ :=
    left_inv_eq_right_inv (a := of (OO W) (χ (limCl S x))) (by
      rw [← (approx_chrCl W χ).lim x, ← map_mul, ← map_one (lim W Γ)]; exact congrArg _ (funext fun i => by simp))
      (by rw [← map_mul, mul_inv_cancel, map_one])
  rw [divBy, Algebra.smul_def, ← b, ← lim_algebraMap_padicInt a, ← map_mul]
  exact congrArg _ (funext fun i => by rw [e, Pi.mul_apply])

variable (W) in
theorem approx_end (χ : S.LevelClassGroup →ₜ* Γ) (s b : Bool) : Approx (divBy (OO W) χ fun x => if s = b then 1 else F.ε x)
    fun (i : StageIndex₂) x => (if s = !b then (ArtinAllFields.Cx.eps p .univ (StageRing W Γ i.1) x).val else 1) * chrCl W χ i x⁻¹ := by
  have h := CyclicPatchedModules.Sd.isFn_end (S := S) (s = b)
  simp only [Bool.eq_not, ne_eq, ite_not]
  split_ifs at h ⊢
  · exact approx_divBy χ h (fun _ _ => 1) (fun _ => cls_const _) (fun _ _ => (map_one _).symm) fun x =>
      (Fld.exists_artin x).imp fun _ k => ⟨k.1 S, tendsto_const_nhds⟩
  · exact approx_divBy χ h (fun _ x => (ArtinAllFields.Cx.eps p .univ ℤ_[p] x).val) (fun i => cls_eps (F.side i.2) (S.isLev_st _) StageRing.nil)
      (fun _ _ => ArtinAllFields.Cx.EpsilonCharacter.val_eps ..) fun x => (Fld.exists_artin x).imp fun _ k => ⟨k.1 S, (Units.continuous_val.tendsto _).comp k.2⟩

variable (W) in
theorem approx_kum_recH_princ (χ : S.LevelClassGroup →ₜ* Γ) (B : UBasis S) (a) : Approx (divBy (OO W) χ fun x => (S.kummerClass (S.localArtinSymbol fun m => princ (B.u m a)) x).val)
    fun (i : StageIndex₂) x => ((S.chrCl (B.ψ a) i.2 x).toAdd.val : StageRing W Γ i.1) * chrCl W χ i x⁻¹ := by
  have c := S.isChrCl (B.ψ_smooth a)
  simp only [B.kum]
  refine approx_divBy χ ⟨⟨_, ((B.ψ_smooth a).comp fun y => (y.toAdd.val : ℤ_[p])).continuous⟩, rfl⟩ (fun m x => (S.chrCl (B.ψ a) m x).toAdd.val)
    (fun i => cls_comp (c.cls i.2) fun y => (y.toAdd.val : StageRing W Γ i.1)) (fun _ _ => (map_natCast _ _).symm) fun x => ?_
  exact (Fld.exists_artin x).imp fun _ k => ⟨k.1 S, tendsto_const_nhds.congr' ((c.lim x).mono fun _ e => by simp only [e, k.1]; try rfl)⟩

def stOps (δ : S.Tor N →ₜ* Γ) (𝒮 : Set (S.Fam N)) (i : StageIndex₂) : Zeta.Ops (F.StageField i.2) (stY W δ 𝒮 i) := .ofSys (κ.kr F Γ i) _

theorem Approx.ops_Z {l la} (h : Approx (T := T) l la) (le : S ≤ T) (δ : S.Tor (n + 1) →ₜ* Γ) (𝒮) :
    (chains κ δ).Z 𝒮 T l = patchedMap (Pat.lim W Γ) fun i : StageIndex₂ => (stOps κ δ 𝒮 i).Z (T.st i.2) (la i) :=
  (h.chains_Z κ le δ 𝒮).trans (congrArg _ (funext fun i => by simp only [stOps, Zeta.Ops.ofSys, stZ, ordinaryZetaOperator, κ.zetaKernel_eq_ker]))

theorem ops_T (δ : S.Tor N →ₜ* Γ) (𝒮 v k) : (chains κ δ).hecke 𝒮 v k = patchedMap (lim W Γ) fun i : StageIndex₂ => (stOps κ δ 𝒮 i).T (v.st i.2) k :=
  congrArg (patchedMap (lim W Γ)) (funext fun i => by simp only [stOps, Zeta.Ops.ofSys, stT, ordinaryHeckeOperator])

variable (B : UBasis S) (δ : S.Tor (n + 1 + 1) →ₜ* Γ) (e : ℕ → Bool) (st : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
  Zeta.IsStage (F.side i.2) (S.st i.2) (chr W δ i) (chrCl W (δ.comp (S.glob (Fin.last _))) i) (B.u i.2) fun a => S.stageCharacter (B.τ a) i.2)

abbrev StFraming (i : StageIndex₂) (u : Fin (B.r + 1) → StageRing W Γ i.1) (c : Wˣ) (bound : ℤ → ℕ) :=
  Framing (κ.kr F Γ i) (S.st i.2) (F.d * (n + 1 : ℕ)) (chrCl W (δ.comp (S.glob (Fin.last _))) i) u (fun a => S.chrCl (B.ψ a) i.2) (!e (n + 1))
    (algebraMap W _ c) bound (stOps κ (δ.comp (S.trunc _)) (S.ends e (n + 1)) i) (stOps κ δ (S.ends e (n + 1 + 1)) i)

variable (Γ) in
theorem exists_unit {j : ℕ} (c : (W ⧸ Ideal.span {(p : W) ^ (j + 1)})ˣ) : ∃ a : Wˣ, (StageRing.const W Γ j).toRingHom c = algebraMap W _ a := by
  obtain ⟨a, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom _ Ideal.Quotient.mk_surjective (isLocalHom_of_le_jacobson_bot _
    (le_trans (by rw [IsCoef.maximalIdeal_eq, ← Ideal.span_singleton_pow]; exact Ideal.pow_le_self j.succ_ne_zero)
      (IsLocalRing.maximalIdeal_le_jacobson _))) c
  exact ⟨a, rfl⟩

include st

theorem exists_framing : ∃ bound, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    ∃ c, Nonempty (StFraming κ B δ e i (Zeta.params (S.st i.2) (chr W δ i (.last _)) (B.u i.2)) c bound) := by
  obtain ⟨bound, H⟩ := Zeta.framed (n + 1) S.primes.card F.d n.succ_ne_zero
  use bound
  filter_upwards [st, StageUltrafilter₃.snd B.stage, StageUltrafilter₃.snd S.bijOn_st, StageUltrafilter₃.snd F.deg_st, StageUltrafilter₃.snd (agree_ends S (n + 1) e), StageUltrafilter₃.snd (agree_ends S (n + 1 + 1) e)]
    with i st ba bij dg a a'
  obtain ⟨κ₀, k⟩ := exists_kr₀ F κ i
  rw [ArtinAllFields.Cx.fam] at a'
  obtain ⟨c, H⟩ := H (!e (n + 1)) (isDG_ordinaryChains (F.side i.2) (S.st i.2) (chr W (δ.comp (S.trunc _)) i) (supp (S.ends e (n + 1)) i.2))
    (isDG_ordinaryChains (F.side i.2) (S.st i.2) (chr W δ i) (supp (S.ends e (n + 1 + 1)) i.2)) (by rw [← bij.ncard_eq]; simp) dg.le (nil_quot _) (k Γ) ba st
    (ArtinAllFields.Cx.isProper_fam (!e ·) (n + 1)).1 (sys_congr (fun k x => by
      rw [chr, chr, show (δ.comp (S.trunc _)).comp (S.emb k) = δ.comp (S.emb k.castSucc) from
        ContinuousMonoidHom.ext fun a => congrArg δ (S.trunc_emb k a)]) a) (sys_congr (fun _ _ => rfl) a')
  obtain ⟨c', hc⟩ := exists_unit Γ c
  rw [hc] at H
  exact ⟨c', Framing.of_framed H (by rw [dg, Nat.cast_mul])⟩

theorem exists_framings : ∃ (bound : _) (u : Fin (B.r + 1) → ∀ i : StageIndex₂, StageRing W Γ i.1) (c : StageIndex₂ → Wˣ) (_ : ∀ i, StFraming κ B δ e i (u · i) (c i) bound),
    (fun a => of (OO W) (δ (S.emb (Fin.last _) (S.localArtinSymbol fun m => princ (B.u m a)))) - 1) = lim W Γ ∘ u := by
  obtain ⟨bound, H⟩ := exists_framing κ B δ e st
  let U (i : StageIndex₂) := {u // ∃ c, Nonempty (StFraming κ B δ e i u c bound)}
  have : ∀ i, Nonempty (U i) := fun i => ⟨1, 1, Framing.nonempty_framing_unit_ideal⟩
  obtain ⟨u, hu⟩ := skolem.1 (H.mono (q := fun i : StageIndex₂ => ∃ u : U i, u.1 = Zeta.params (S.st i.2) (chr W δ i (.last _)) (B.u i.2))
    fun _ h => ⟨⟨_, h⟩, rfl⟩)
  choose c D using fun i => (u i).2
  refine ⟨bound, fun a i => (u i).1 a, c, fun i => (D i).some, funext fun a => ?_⟩
  rw [← ideleLimit_const, ← lim_chr, ← map_one (lim W Γ), ← map_sub]
  exact (isLim W Γ).congr (hu.mono fun i e => by simp only [e, Zeta.params, chr_part, Pi.sub_apply, Pi.one_apply])

theorem real_framed : (real κ).Framed δ e := by
  obtain ⟨bound, u, c, D, hu⟩ := exists_framings κ B δ e st
  rw [Patched.Framed, real_chains_eq, real_chains_eq]
  refine ⟨B.r, fun a => S.localArtinSymbol fun m => princ (B.u m a), patchedFrame (lim W Γ) fun i => (D i).Φ, ?_⟩
  simp -proj only [hu]
  refine ⟨B.basis, patchedFrame_split fun i => (D i).split, (isLim W Γ).laws (fun i => (D i).laws)
    (fun s => (approx_end W _ s _).ops_Z κ le_rfl _ _) fun a => (approx_kum_recH_princ W _ B a).ops_Z κ le_rfl _ _, ?_, fun T le => ?_, fun w hw φ fr k => ?_⟩
  · have : ∀ l, IsLetter l → ∃ la, Approx l la ∧ (Kills (spanPSupIU p (lim W Γ ∘ u)) (δ.comp (S.glob (Fin.last _))) l →
        ∀ i : StageIndex₂, StKills (p := p) (S.st i.2) (chrCl W (δ.comp (S.glob (Fin.last _))) i) (spanPSupIU p (u · i)) (la i)) := fun l h => by
      by_cases k : Kills (spanPSupIU p (lim W Γ ∘ u)) (δ.comp (S.glob (Fin.last _))) l
      exacts [(exists_stKills u k).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨_, approx_spec h, k.elim⟩]
    choose! la ap kl using this
    refine ⟨fun l => patchedOperator _ _ fun i => (D i).z (la l i), bound, fun l h => ?_, fun l l' m a b hm =>
      patchedOperator_polar (Φ := fun i => (D i).Φ) (fun l i => (D i).z (la l i)) fun i => ?_⟩
    · choose a x y using fun i => (D i).zeta _ ((ap l h).cls i)
      have d := (ap l h).down κ h le_rfl (δ.comp (S.glob (Fin.last _)))
      rw [PolarWords.comp_lower] at d
      exact ⟨patchedOperator_zeta a, (patchedOperator_X x).trans ((ap l h).ops_Z κ le_rfl _ _).symm, (patchedOperator_E y).trans (d.ops_Z κ le_rfl _ _).symm⟩
    · have := (D i).polar _ _ (m.map (la · i)) (kl l a.1 a i) (kl l' b.1 b i) (List.forall_mem_map.2 fun l h => (ap l (hm l h)).cls i)
      rwa [List.map_map] at this
  · obtain ⟨c', hc⟩ := (Pi.isUnit_iff.2 fun i => (c i).isUnit).map (ultraLimitHom W)
    refine ⟨c', fun l h => (isLim W Γ).bdry (.of_forall fun i : StageIndex₂ => (D i).twist _ (T.isLev_st _) (S.st_mono T le _) _ ((approx_spec h).cls i))
      ((approx_spec h).ops_Z κ le _ _) ?_⟩
    rw [patchedMap_smul, lim_algebraMap, hc, ← ((approx_spec h).down κ h le _).ops_Z κ le]
  · refine (isLim W Γ).bdry ((st_notMem hw).mono fun i m => (D i).hecke _ m k) (ops_T κ δ _ _ _) ?_
    rw [patchedMap_sub, patchedMap_smul, ← ops_T, ← ops_T, (approx_chrCl W _).lim, limCl_const fun m => unif ((F.prime w).st m), S.isRecCl.frob w hw φ fr]

end ArtinAllFields.Pat
