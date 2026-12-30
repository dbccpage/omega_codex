import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.MarkedExtensionOfPuncturedCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem Pp_of_proP (h : AbsoluteGrothendieck.SecondMomentDistributions.ProP p P) : IsProPGroup₃ p P := Pp_of_pow_prime_pow_mem_nhds fun x O hO => by
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  obtain ⟨k, hk⟩ := h V.toSubgroup V.isOpen inferInstance
  exact ⟨k, hV _ (by rw [map_one, map_pow, ← hk]; exact pow_card_eq_one'.symm)⟩
theorem exists_system_cusps_isConj_and_eq {C : FunctionFieldGaloisData} {n : ℕ} {S : Finset (Place C.k C.M)} {b : Fin n → Place C.k C.M} {ε : ℕ → C.k} {π : C.H →* P} {x : Fin n → P}
    (hε : Eps p ε) (hπ : Grp p S π) (hb : IsCuspGeneratorFamily p ε S π b x) (o : Fin n) :
    ∃ (g : ℕ) (T : ProPSurfaceGroup p g n P), g ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M ∧ (∀ i, IsConj (x i) (T.c i (ofAdd 1))) ∧ T.c o (ofAdd 1) = x o := by
  have hP := Pp_of_proP ((AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S).2.2 P π hπ).1
  obtain ⟨g, α, β, y, hg, hy, h1, h2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupTypeLe_holds p C.k C.M C.Ω P π S ε n b x hπ hε hb o.pos
  obtain ⟨q, hq⟩ := isConj_iff.1 (hy o).symm
  choose c hc using fun i => ((padicPowersInProPGroups_holds p).2.2 P hP (MulAut.conj q (y i))).exists
  refine ⟨g, ⟨fun i => MulAut.conj q (α i), fun i => MulAut.conj q (β i), c, hP, ?_, fun D _ _ hD u v w h => ?_⟩, hg,
    fun i => (hy i).trans (isConj_iff.2 ⟨q, (hc i).symm⟩), (hc o).trans hq⟩
  · simp only [hc]
    exact (map_rel (t := (MulAut.conj q).toMonoidHom) ..).symm.trans ((congrArg _ h1).trans (map_one _))
  · obtain ⟨t, ⟨t1, t2, t3, t4⟩, t5⟩ := h2 D hD u v w h
    simp only [hc]
    refine ⟨t.comp (MulAut.conj q).symm.toMonoidHom, ⟨t1.comp_continuous (show Continuous fun z => q⁻¹ * z * q by fun_prop), fun i => ?_, fun i => ?_, fun i => ?_⟩, fun s ⟨s1, s2, s3, s4⟩ => ?_⟩
    · exact (congrArg t ((MulAut.conj q).symm_apply_apply _)).trans (t2 i)
    · exact (congrArg t ((MulAut.conj q).symm_apply_apply _)).trans (t3 i)
    · exact (congrArg t ((MulAut.conj q).symm_apply_apply _)).trans (t4 i)
    · rw [← t5 (s.comp (MulAut.conj q).toMonoidHom) ⟨s1.comp_continuous (show Continuous fun z => q * z * q⁻¹ by fun_prop), s2, s3, s4⟩]
      ext z
      exact congrArg s ((MulAut.conj q).apply_symm_apply z).symm
theorem relator_append_one {D : Type} [Group D] {g d n : ℕ} (a b : Fin g → D) (c : Fin n → D) :
    rel (Fin.append a fun _ : Fin d => 1) (Fin.append b fun _ : Fin d => 1) c = rel a b c := by
  simp only [rel]
  rw [List.ofFn_add]
  simp [Fin.append_left', Fin.append_right]
theorem hopf_genus_eq_and_ker_eq_closure_last_cusp {F : Type} [Group F] [TopologicalSpace F] [Pf F] {g g' n : ℕ} (T : ProPSurfaceGroup p g' (n + 1) P) (S : ProPSurfaceGroup p g n F) (φ : P →ₜ* F) (hs : Function.Surjective φ)
    (hg : g' ≤ g) (h1 : φ (T.c (Fin.last n) (ofAdd 1)) = 1) :
    g' = g ∧ (φ.toMonoidHom.ker : Set P) = closure (Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)} : Set P) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg
  let K := (Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)}).topologicalClosure
  obtain ⟨Q, _, _, _, k, ks, kk⟩ := exists_profinite_quotient_ker_eq K (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)
  have c1 : k (T.c (Fin.last n) (ofAdd 1)) = 1 := kk.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl))
  have le : K ≤ φ.toMonoidHom.ker := Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact h1))
    (isClosed_eq φ.continuous continuous_const)
  obtain ⟨f, f1, f2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift k.toMonoidHom φ.toMonoidHom k.continuous ks φ.continuous fun u o => le (kk.le o)
  replace f2 : ∀ x, f (k x) = φ x := f2
  have hQ : IsProPGroup₃ p Q := fun U => by
    obtain ⟨e, he⟩ := T.pro (U.comap k.toMonoidHom k.continuous)
    exact ⟨e, (Subgroup.index_comap_of_surjective _ ks).symm.trans he⟩
  obtain ⟨ψ, p1, p2, p3⟩ := (surfaceUniversalProperty_holds p _ n F S Q hQ (Fin.append (fun i => k (T.a i)) fun _ => 1) (Fin.append (fun i => k (T.b i)) fun _ => 1)
    (fun i => k (T.c i.castSucc (ofAdd 1))) (by
      have := (map_rel (t := k.toMonoidHom) ..).symm.trans ((congrArg _ T.one).trans (map_one _))
      rw [relator_succ_cusps] at this
      rw [relator_append_one]
      exact ((mul_one _).symm.trans (congrArg _ c1.symm)).trans this)).exists
  have ψs : Function.Surjective ψ := ks.forall.2 fun x => by
    refine closure_minimal (t := (ψ.toMonoidHom.range.comap k.toMonoidHom : Set P)) (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_))
      ((isCompact_range ψ.continuous).isClosed.preimage k.continuous) (T.dense x)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨_, (p1 (Fin.castAdd d i)).trans (Fin.append_left ..)⟩
    · exact ⟨_, (p2 (Fin.castAdd d i)).trans (Fin.append_left ..)⟩
    · induction i using Fin.lastCases with
      | last => exact ⟨1, (map_one _).trans c1.symm⟩
      | cast i => exact ⟨_, p3 i⟩
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p _ n F S (ContinuousMonoidHom.comp ⟨f, f1⟩ ψ) (hs.forall.2 fun x => by
    obtain ⟨y, hy⟩ := ψs (k x)
    exact ⟨y, (congrArg f hy).trans (f2 x)⟩)
  replace hτ : ∀ x, f (ψ x) = 1 → x = 1 := fun x h => τ.injective (((hτ x).trans h).trans (map_one τ).symm)
  refine ⟨?_, Set.Subset.antisymm (fun x hx => ?_) le⟩
  · rcases d with _ | d
    · rfl
    have := (padicPowersInProPGroups_holds p).1
    obtain ⟨l, l1, -⟩ := (surfaceUniversalProperty_holds p _ n F S _ (padicPowersInProPGroups_holds p).2.1 (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [rel])).exists
    have := l1 (Fin.natAdd g' 0)
    rw [hτ (S.a _) (by rw [p1, Fin.append_right, map_one]), map_one] at this
    exact absurd (congrArg toAdd this) zero_ne_one
  · obtain ⟨y, hy⟩ := ψs (k x)
    rw [hτ y (by rw [hy, f2]; exact hx), map_one] at hy
    exact kk.le hy.symm
theorem rootSystem_pow_padic_unit {k : Type} [Field k] {ε : ℕ → k} (h : Eps p ε) (w : ℤ_[p]ˣ) : Eps p fun e => ε e ^ (PadicInt.toZModPow e (w : ℤ_[p])).val := fun e => by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨(h e).1.pow_of_coprime _ (ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow e).toMonoidHom w)), ?_⟩
  dsimp only
  rw [← pow_mul, mul_comm, pow_mul, (h e).2, ← PadicInt.cast_toZModPow e (e + 1) e.le_succ, ZMod.cast_eq_val, ZMod.val_natCast, ← pow_eq_pow_mod _ (h e).1.pow_eq_one]
end ProPGrothendieck.CuspidalExtension
