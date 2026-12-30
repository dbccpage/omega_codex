import Gln.ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.SmoothMapInvariant
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.TorsionQuotient
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.LowRankSmoothness.LowRankSmooth
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m N k : ℕ} {O A B R : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing B] [CommRing R]
  {Pa : Patched E O} {Th : Theory E O} {j l : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} {e : ℕ → Bool}

theorem span_add (x y d : R) : Ideal.span {x + d * y, y} = Ideal.span {x, y} := eq_of_forall_ge_iff fun K => by
  simp only [Sh.pair_le]; exact and_congr_left fun m => K.add_mem_iff_left (K.mul_mem_left _ m)

theorem smooth_sup_span_pair [IsCNL A] [IsCNL B] {g : A →+* B} {V L L'} (sm : Common.Smooth g V) (hL : Common.IsPair (V ⊔ (maximalIdeal A).map g) L L') : Common.Smooth g (V ⊔ .span {L, L'}) := by
  rw [Ideal.span_insert, ← sup_assoc]
  refine ((sm.cut hL.mem fun h => (hL.indep 1 0 (by simpa using h)).1 isUnit_one).1.cut hL.mem' fun h => ?_).1
  rw [sup_right_comm V, sup_right_comm, Common.mem_sup_span] at h
  obtain ⟨r, hr⟩ := h
  exact (hL.indep (-r) 1 (by convert hr using 1; ring)).2 isUnit_one

theorem closed [IsLocalRing A] [IsLocalRing R] [IsAlgClosed (ResidueField R)] (ι : A →+* R) [IsLocalHom ι] (su : Function.Surjective ((residue R).comp ι)) : IsAlgClosed (ResidueField A) :=
  .of_ringEquiv _ _ (RingEquiv.ofBijective (ResidueField.map ι) ⟨RingHom.injective _, .of_comp (g := residue A) su⟩).symm

variable (Pa) in
structure SuccessiveStalkLevel [IsLocalRing R] (z : List (S.LevelClassGroup → S.𝔸 O k)) (δ : S.Tor m →ₜ* S.Tor N) (x : (ℕ → S.𝔸 O N) →+* R) where
  A : Type
  [ring : CommRing A]
  [cnl : IsCNL A]
  [perfect : PerfectField (ResidueField A)]
  y : (ℕ → S.𝔸 O m) →+* A
  ι : A →+* R
  stalk : IsStalk p (base y) (residue A)
  loc : IsLocalHom ι
  surj : Function.Surjective ((residue R).comp ι)
  comm : ι.comp y = movedPointPullback x δ
  good : ∀ e, Pa.IsGoodPt z e (.id _) y
  T : ∀ e, Pa.movedModuleIdeal z e δ x = (Pa.movedModuleIdeal z e (.id _) y).map ι
attribute [instance] SuccessiveStalkLevel.ring SuccessiveStalkLevel.cnl SuccessiveStalkLevel.perfect SuccessiveStalkLevel.loc

theorem nonempty_levelRaising (H : IsReal Pa Th) [IsCNL R] [PerfectField (ResidueField R)] {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))} {δ : S.Tor (m + 1) →ₜ* S.Tor N} {x : _ →+* R}
    (h : ∀ e, Pa.IsGoodPt z e δ x) : Nonempty (SuccessiveStalkLevel Pa z δ x) := by
  have g (e) := (h e).pull H.imports
  obtain ⟨A, _, _, _, y, ι, st, loc, su, eq, ul⟩ := MovedPoints.lowStalk (S := S) (MovedPoints.good_p (h fun _ => true)) (movedPointPullback x δ)
  have k (e) : Pa.IsGoodPt z e (.id _) y :=
    have u : MovedPoints.IsUltraMove Pa z ((ContinuousMonoidHom.id _).comp (head S _ _)) y := ⟨H.imports, (h e).large, (g e).1.ultra.imp fun _ h => ⟨h.1, ul _ _ _ h.2⟩⟩
    (MovedPoints.good_map u ι).1 (eq ▸ (g e).1)
  exact ⟨A, y, ι, st, loc, su, eq, k, fun e => by rw [← (k e).movedModuleIdeal_comp H.imports ι, eq, (g e).2]⟩

namespace SuccessiveStalkLevel
variable {a : At Pa σ 𝔤 c} (L : SuccessiveStalkLevel Pa a.z (head S m _) a.pt)

theorem eq : (σ.δ.map a.f).pull (head S m _) = (base L.y).map L.ι := by rw [← SmoothCrossing.base_pt]; exact congrArg base L.comm.symm

theorem smooth (hi : m ≤ n + 2) : ∃ V, Common.Smooth L.ι V ∧ V ⊔ ((tors O _).map (base L.y)).map L.ι = (tors O _).map (σ.δ.map a.f) :=
  ArtinAllFields.CyclicPatchedModules.SmoothCrossing.SmoothStalk.smooth_head hi (PComplete.mem_maximalIdeal p a.R) (a.stalk.etale.comp σ.stalk.etale) L.stalk.etale L.eq L.surj (SmoothCrossing.tors_le a)

theorem T₀ {V} (h : V ⊔ ((tors O _).map (base L.y)).map L.ι = (tors O _).map (σ.δ.map a.f)) : a.T₀ e m = V ⊔ (Pa.movedModuleIdeal a.z e (.id _) L.y ⊔ (tors O _).map (base L.y)).map L.ι := by
  rw [At.T₀, At.T, L.T, ← h, Ideal.map_sup, sup_left_comm]

theorem desc {K} (h : a.T₀ e m ≤ K) : a.T₀ e m ≤ (K.comap L.ι).map L.ι ⊔ (tors O _).map (σ.δ.map a.f) := by
  rw [At.T₀, At.T, L.T] at h ⊢
  exact sup_le_sup_right (Ideal.map_mono (Ideal.le_comap_of_map_le (le_sup_left.trans h))) _
end SuccessiveStalkLevel

theorem head_head (h : k ≤ m) : (head S m N).comp (head S k m) = head S k N := ContinuousMonoidHom.ext fun t => funext fun i => by
  change head S m N (head S k m t) i = _
  simp only [Sh.head_apply]; split_ifs <;> first | rfl | omega

theorem exists_two (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (le : j ≤ l) (e) : IsCM (a.R ⧸ a.T₀ e (l + 2)) ∧ ∃ (L : SuccessiveStalkLevel Pa a.z (head S (l + 1) _) a.pt) (V : _), Common.Smooth L.ι V ∧
    V ⊔ ((tors O _).map (base L.y)).map L.ι = (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ (tors O _).map (σ.δ.map a.f) := by
  obtain ⟨M⟩ := nonempty_levelRaising H (SmoothCrossing.good_head (m := l + 2) H a · (by omega) (by omega))
  obtain ⟨W, sw, hW⟩ := M.smooth (by omega)
  obtain ⟨L⟩ := nonempty_levelRaising H (z := a.z) (δ := S.trunc (l + 1)) (x := M.y) fun e => by rw [MovedPoints.trunc_eq]; exact (M.good e).head H.imports (i := l + 1) (by omega) (by omega)
  have hp := MovedPoints.good_p (M.good e)
  have : PComplete p M.A := .of_mem _ hp
  have eq : (base M.y).pull (S.trunc _) = (base L.y).map L.ι := congrArg base L.comm.symm
  have gl : S.GlobalCharacterIdeal O (Fin.last _) ≤ ((base M.y).pull (.id _)).centre := le_trans (le_sup_of_le_right (le_iSup₂_of_le (Fin.last _) (by simpa using le) le_rfl)) (M.good e).global
  have tm : (tors O _).map (base M.y) ≤ maximalIdeal _ := fun x m u => SmoothCrossing.tors_le a (hW.le (Ideal.mem_sup_right (Ideal.mem_map_of_mem M.ι m))) (u.map M.ι)
  constructor
  · have := FFinite.of_completeNoetherianLocal p M.A
    have := FFinite.of_completeNoetherianLocal p L.A
    have o : IsOverStalk (.id _) (base M.y) (base L.y) L.ι := ⟨σ.large.toFull, (M.good e).par, M.stalk, L.stalk, L.loc, eq.symm, gl⟩
    obtain ⟨μ, hμ⟩ := (MovedPoints.isUltraMove_of_isGoodPt H.imports (M.good e)).exists_measure_of_isUltraMove e (Fin.last _)
    obtain ⟨ν, -, -, -, r⟩ := Patched.IsGoodPt.rung H.imports M.stalk (M.good e) (by omega) hμ
    specialize r (e (l + 1))
    rw [Function.update_eq_self, show (ContinuousMonoidHom.id _).comp (S.trunc (l + 1)) = S.trunc (l + 1) from rfl, L.T] at r
    rw [M.T₀ hW]
    refine (quotient_cohenMacaulay_regular_of_smooth sw (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (sup_le (le_maximalIdeal ((M.good e).isCyc H.imports M.stalk).ne) tm))).1
      (o.circ (Pt.pull_id (base L.y) ▸ (L.good e).isCyc H.imports L.stalk) r (fun u m => (map_mem_sup_map_iff_of_smooth sw).1 (Ideal.mem_sup_right ?_)) (by rw [Pt.pull_id])).1
    rw [← M.T, map_sub, map_one, ← Pt.coe_chr_map, ← M.eq, Pt.chr_pull]
    exact SmoothCrossing.central H a e (by omega) (by omega) u m
  have := closed M.ι M.surj
  rw [Pt.pull_id] at gl
  obtain ⟨V, sm, hV⟩ := ArtinAllFieldsProofs.TowerStepSmoothness.smooth_step (BaseChange₃.hypU_of_full σ.large.toFull) hp M.stalk.etale L.stalk.etale eq L.surj (sup_le (Ideal.map_le_of_le_comap gl) tm)
  have comm : (M.ι.comp L.ι).comp L.y = movedPointPullback a.pt (head S (l + 1) _) := by
    rw [RingHom.comp_assoc, L.comm, ← RingHom.comp_assoc, M.comm, MovedPoints.trunc_eq, ← head_head (k := l + 1) (m := l + 2) (N := n + 2) (by omega)]
    exact RingHom.ext fun x => congrArg a.pt (funext fun _ => push_push ..)
  refine ⟨⟨L.A, L.y, M.ι.comp L.ι, L.stalk, inferInstance, (Function.Surjective.of_comp (f := ResidueField.map M.ι) (g := residue _) M.surj).comp L.surj, comm, L.good, fun e => ?_⟩, _, smooth_comp₃ sm sw, ?_⟩
  · rw [← (L.good e).movedModuleIdeal_comp H.imports, comm, ((SmoothCrossing.good_head H a e (by omega) (by omega)).pull H.imports).2]
  dsimp only
  rw [sup_assoc, ← Ideal.map_map L.ι, ← Ideal.map_sup, hV, Ideal.map_sup, sup_left_comm, hW, ← Sheet.map_pt, ← M.eq, Sh.map_IU_pull_eq_castLE _ (by omega)]; rfl

variable {a : At Pa σ 𝔤 c} {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {r : a.R →+* a.R} (h : SmoothCrossing.Refl a v i ρ r)

theorem perm_fix {s : Equiv.Perm (Fin N)} {t : S.Tor N} {i} (e : t (s⁻¹ i) = t i) : S.perm v s t i = t i := by
  change S.part _ _ * S.part _ (t (s⁻¹ i)) = _
  rw [e]; refine funext fun w => ?_
  change S.part _ _ w * S.part _ _ w = _
  by_cases h : w = v <;> simp [SmoothCrossing.CrossingBoundary.part_eq, h]

include h
theorem refl_pt : (σ.δ.map a.f).map r = (σ.δ.map a.f).pull (S.perm v (.swap i j.succ)) := by rw [← SmoothCrossing.base_pt]; exact congrArg base h.pt

theorem refl_chr (t) : r (((σ.δ.map a.f).chr t : a.R) - 1) = (σ.δ.map a.f).chr (S.perm v (.swap i j.succ) t) - 1 := by
  rw [map_sub, map_one, ← Pt.coe_chr_map, refl_pt h, Pt.chr_pull]

theorem refl_tors : ((tors O _).map (σ.δ.map a.f)).map r ≤ (tors O _).map (σ.δ.map a.f) := by
  rw [Ideal.map_le_iff_le_comap, tors, Pt.map_augIdeal, Ideal.span_le]
  rintro _ ⟨t, m, rfl⟩
  exact Ideal.subset_span ⟨_, (S.perm v _).toMonoidHom.isOfFinOrder m, (refl_chr h t).symm⟩

theorem refl_fix {x} (lt : j.succ < x) : Equiv.swap i j.succ x = x := Equiv.swap_apply_of_ne_of_ne (h.sp.lt.trans lt).ne' lt.ne'

theorem map_parameterIdeal_le_comap_reflection (lt : j < l) : (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ ((S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f)).comap r := Sheet.map_globalCharacterIdeal_le_iff.2 fun u m => by
  have : S.perm v (.swap i j.succ) (S.emb l.succ u) = S.emb l.succ u := funext fun x => perm_fix <| by
    simp only [Common.emb_eq, Pi.mulSingle_apply, Equiv.Perm.inv_eq_iff_eq, refl_fix h (Fin.succ_lt_succ_iff.2 lt)]
  rw [Ideal.mem_comap, refl_chr h, this]; exact Sheet.map_globalCharacterIdeal_le_iff.1 le_rfl u m

theorem refl_down (lt : j < l) (L : SuccessiveStalkLevel Pa a.z (head S (l + 1) _) a.pt) : ∃ s, L.ι.comp s = r.comp L.ι := by
  obtain ⟨z, hz⟩ : ∃ z : Pt O _ L.A, z.map L.ι = ((base L.y).map L.ι).map r := by
    use (base L.y).pull ((head S _ _).comp ((S.perm v (.swap i j.succ)).comp (head S _ _)))
    rw [← Pt.map_pull, ← L.eq, ← Pt.map_pull, refl_pt h, Pt.pull_pull, Pt.pull_pull]
    refine congrArg _ (ContinuousMonoidHom.ext fun t => funext fun x => ?_)
    change head S _ _ (head S _ _ (S.perm v _ (head S _ _ t))) x = S.perm v _ (head S _ _ t) x
    rw [Sh.head_apply]; split_ifs with k
    · exact dif_pos x.2
    · rw [perm_fix (by rw [Equiv.swap_inv, refl_fix h (by rw [Fin.lt_def, Fin.val_succ]; omega)]), Sh.head_apply, dif_neg k]
  have res (x) : residue _ (r x) = residue _ x := Ideal.Quotient.eq.2 (Ideal.map_le_of_le_comap (h.coll.trans a.centre.ge) (h.congr x))
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p a.R)
  have := Sheet.IsCoord.charP_residue (MovedPoints.good_p (L.good fun _ => true))
  obtain ⟨s, ⟨e, k⟩, -⟩ := Stalk.lift L.stalk.etale residue_surjective z (residue _) (RingHom.ext fun x =>
    (ResidueField.map L.ι).injective ((congrArg (residue _) (RingHom.congr_fun hz x)).trans (res _)).symm)
  subst e
  exact ⟨s, (Stalk.lift L.stalk.etale residue_surjective ((r.comp L.ι).comp (base L.y)) ((residue _).comp L.ι) (RingHom.ext fun x => (res _).symm)).unique
    ⟨hz, congrArg (ResidueField.map L.ι).comp k⟩ ⟨rfl, RingHom.ext fun x => res _⟩⟩

end ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
