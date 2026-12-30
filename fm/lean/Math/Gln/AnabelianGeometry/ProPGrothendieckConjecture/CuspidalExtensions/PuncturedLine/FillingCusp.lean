import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem exists_profinite_quotient_ker_eq {G : Type} [Group G] [TopologicalSpace G] [Pf G] (N : Subgroup G) (hn : N.Normal) (c : IsClosed (N : Set G)) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (j : G →ₜ* E), Function.Surjective j ∧ j.toMonoidHom.ker = N := by
  have td : TotallyDisconnectedSpace (G ⧸ N) := by
    rw [totallyDisconnectedSpace_iff_connectedComponent_one]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    by_contra h
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (c.isOpen_compl.preimage (continuous_id.inv.mul (continuous_const (y := g)))) (by simpa using h)
    have ho : IsOpen (U.toSubgroup.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := QuotientGroup.isOpenMap_coe _ U.isOpen
    obtain ⟨u, hu, e⟩ := IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ (one_mem _) hx
    exact hU hu (QuotientGroup.eq.1 e)
  exact ⟨G ⧸ N, _, _, {}, ⟨QuotientGroup.mk' N, continuous_quot_mk⟩, QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩

theorem exists_filled_cusp_extension (hQS : FilledCuspLemma1) (hCU : HyperbolicSurfaceCuspLemma) {p : ℕ} [Fact p.Prime] {n : ℕ} {G P E' : Type} [Group G] [TopologicalSpace G] [Pf G]
    [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : G →* ℤ_[p]ˣ) (hχ : Continuous χ) (hn : 2 < n)
    (T : ProPSurfaceGroup p 0 (n + 1) P) (j : P →ₜ* E') (π : E' →ₜ* G) (inj : Function.Injective j) (surj : Function.Surjective π)
    (ex : ∀ e, π e = 1 ↔ ∃ q, j q = e)
    (mk : ∀ e i, ∃ q, e * j (T.c i (ofAdd 1)) * e⁻¹ = j (q * T.c i (ofAdd (χ (π e) : ℤ_[p])) * q⁻¹)) :
    ∃ (F E : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
      (M : Mx χ 0 n F E) (d : G →* E), Continuous d ∧ (∀ x, M.π (d x) = x) ∧ Nonempty (AddedCusp M d P E') := by
  let c := T.c (Fin.last n)
  let K := (Subgroup.normalClosure {c (ofAdd 1)}).topologicalClosure
  have Kn : K.Normal := Subgroup.is_normal_topologicalClosure _
  obtain ⟨F, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq K Kn (Subgroup.isClosed_topologicalClosure _)
  have c1 : φ (c (ofAdd 1)) = 1 := φk.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl))
  have ct : ∀ t, φ (c t) = 1 := fun t =>
    DFunLike.congr_fun (continuous_hom_padicInt_ext_one (φ.comp c).toMonoidHom 1 (φ.comp c).continuous_toFun continuous_const c1) t
  have hcj : ∀ e q, ∃ r, j r = e * j q * e⁻¹ := fun e q => (ex _).1 (by simp [(ex _).2 ⟨q, rfl⟩])
  have Kc : IsClosed (K.map j.toMonoidHom : Set E') := ((Subgroup.isClosed_topologicalClosure _).isCompact.image j.continuous_toFun).isClosed
  have Kn' : (K.map j.toMonoidHom).Normal := ⟨by
    rintro _ ⟨k, hk, rfl⟩ e
    let s : P →* E' := (MulAut.conj e).toMonoidHom.comp j.toMonoidHom
    have : ((K.map j.toMonoidHom).comap s).Normal := ⟨by
      rintro x ⟨y, hy, h⟩ q
      obtain ⟨r, hr⟩ := hcj e q
      refine ⟨r * y * r⁻¹, Kn.conj_mem y hy r, ?_⟩
      rw [map_mul s, map_mul s, map_inv s, ← h, map_mul, map_mul, map_inv, show s q = j.toMonoidHom r from hr.symm]⟩
    refine Subgroup.topologicalClosure_minimal _ (t := (K.map j.toMonoidHom).comap s) (Subgroup.normalClosure_le_normal ?_)
      (Kc.preimage (by change Continuous fun q => e * j q * e⁻¹; fun_prop)) hk
    rintro _ rfl
    obtain ⟨q, hq⟩ := mk e (Fin.last n)
    exact ⟨_, Kn.conj_mem _ (φk.le (ct _)) q, hq.symm⟩⟩
  obtain ⟨E, _, _, _, f, fs, fk⟩ := exists_profinite_quotient_ker_eq _ Kn' Kc
  obtain ⟨j', j1, j2⟩ := hs_via (.id F) φ.toMonoidHom (f.comp j).toMonoidHom continuous_id φ.continuous_toFun (f.comp j).continuous_toFun φs
    fun u o => fk.ge ⟨u, φk.le o, rfl⟩
  obtain ⟨π', p1, p2⟩ := hs_via (.id E) f.toMonoidHom π.toMonoidHom continuous_id f.continuous_toFun π.continuous_toFun fs
    (fk.le.trans (by rintro _ ⟨u, -, rfl⟩; exact (ex _).2 ⟨u, rfl⟩))
  replace j2 : ∀ q, j' (φ q) = f (j q) := fun q => j2 _ q rfl
  replace p2 : ∀ e, π' (f e) = π e := fun e => p2 _ e rfl
  have ji : Function.Injective j' := (injective_iff_map_eq_one j').2 (φs.forall.2 fun q o => by
    obtain ⟨y, hy, h⟩ := fk.le ((j2 q).symm.trans o)
    exact φk.ge (inj h ▸ hy))
  let D : Subgroup E' :=
    { carrier := {e | ∀ t, e * j (c (ofAdd t)) * e⁻¹ = j (c (ofAdd (χ (π e) * t)))}
      one_mem' := fun t => by simp
      mul_mem' := fun {a b} ha hb t => by
        rw [map_mul π, map_mul χ, Units.val_mul, mul_assoc _ _ t, ← ha, ← hb]; group
      inv_mem' := fun {a} ha t => by
        have := ha (χ (π a⁻¹) * t)
        rw [← mul_assoc, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one, one_mul] at this
        rw [← this]; group }
  have Dc : IsClosed (D : Set E') := by
    change IsClosed {e | ∀ t, _}
    rw [Set.ofPred_forall]
    have := Units.continuous_val.comp (hχ.comp π.continuous_toFun)
    exact isClosed_iInter fun t => isClosed_eq (by fun_prop) (j.continuous_toFun.comp (c.continuous_toFun.comp (continuous_ofAdd.comp (this.mul continuous_const))))
  have : CompactSpace D := isCompact_iff_compactSpace.1 Dc.isCompact
  have Ds : ∀ x, ∃ e : D, π e = x := surj.forall.2 fun e => by
    obtain ⟨q, hq⟩ := mk e (Fin.last n)
    have h0 : π ((j q)⁻¹ * e) = π e := by simp [(ex _).2 ⟨q, rfl⟩]
    refine ⟨⟨(j q)⁻¹ * e, fun t => ?_⟩, h0⟩
    have := map_apply_ofAdd_eq_conj_of_one c (j.comp c) ((MulAut.conj e).toMonoidHom.comp j.toMonoidHom) (by change Continuous fun q => e * j q * e⁻¹; fun_prop)
      (χ (π e)) (j q) (hq.trans (by simp [c])) t
    change e * j _ * e⁻¹ = j q * j (c _) * _ at this
    rw [h0, mul_inv_rev, inv_inv, mul_assoc (j q)⁻¹, mul_assoc (j q)⁻¹, ← mul_assoc _ e⁻¹, this]; group
  obtain ⟨d, d1, d2⟩ := hs_via (.id G) (π.toMonoidHom.comp D.subtype) (f.toMonoidHom.comp D.subtype) continuous_id
    (π.continuous_toFun.comp continuous_subtype_val) (f.continuous_toFun.comp continuous_subtype_val) Ds (by
      rintro ⟨e, he⟩ o
      replace o : π e = 1 := o
      have h := he 1
      rw [o, map_one χ, Units.val_one, one_mul] at h
      obtain ⟨q, rfl⟩ := (ex e).1 o
      rw [← map_inv, ← map_mul, ← map_mul] at h
      obtain ⟨t, rfl⟩ := ((hCU p 0 (n + 1) P T (by omega)).2.2 (Fin.last n)).2.1 q (mul_inv_eq_iff_eq_mul.1 (inj h))
      exact fk.ge ⟨_, φk.le (ct t), rfl⟩)
  replace d2 : ∀ e : D, d (π e) = f e := fun e => d2 _ e rfl
  have d3 : ∀ x, π' (d x) = x := fun x => by obtain ⟨e, rfl⟩ := Ds x; rw [d2, p2]
  have hk : (φ.toMonoidHom.ker : Set P) = closure (Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)} : Set P) := by rw [φk]; rfl
  obtain ⟨S, -, -, hS⟩ := hQS p 0 n P F ⟨T, φ, by omega, φs, hk⟩
  replace hS : ∀ i t, S.c i t = φ (T.c i.castSucc t) := hS
  refine ⟨F, E, _, _, ‹_›, _, _, ‹_›, ⟨S, ⟨j', j1⟩, ⟨π', p1⟩, ji, fun x => ⟨_, d3 x⟩, fs.forall.2 fun e => ⟨fun h => ?_, ?_⟩,
    fs.forall.2 fun e σ h => ⟨fun i => ⟨i, ?_⟩, fun _ _ _ _ => by simp [ProPSurfaceGroup.om]⟩⟩, d, d1, d3,
    ⟨⟨⟨T, j, π, inj, surj, ex, fun e σ h => ⟨fun i => ⟨i, ?_⟩, fun _ _ _ _ => by simp [ProPSurfaceGroup.om]⟩⟩, f, φ, fun q => (j2 q).symm,
      fun e => (p2 e).trans (d3 _).symm, φs, hk, fun i => by rw [← hS], fun _ _ _ _ => by simp [ProPSurfaceGroup.om], fun x => ?_⟩⟩⟩
  · obtain ⟨q, rfl⟩ := (ex e).1 ((p2 e).symm.trans h)
    exact ⟨_, j2 q⟩
  · rintro ⟨y, h⟩
    obtain ⟨q, rfl⟩ := φs y
    rw [← h]
    exact ((congrArg π' (j2 q)).trans (p2 _)).trans ((ex _).2 ⟨q, rfl⟩)
  · obtain ⟨q, hq⟩ := mk e i.castSucc
    refine isConj_iff.2 ⟨φ q, ji (Eq.trans ?_ (h _).symm)⟩
    change j' (_ * S.c i (ofAdd (χ (π' _) : ℤ_[p])) * _) = _ * j' _ * _
    rw [hS, hS, p2, ← map_inv, ← map_mul, ← map_mul, j2, j2, ← hq, map_mul, map_mul, map_inv]
  · obtain ⟨q, hq⟩ := mk e i
    refine isConj_iff.2 ⟨q, inj (Eq.trans ?_ (h _).symm)⟩
    change j (_ * T.c i (ofAdd (χ (π' (d _)) : ℤ_[p])) * _) = _
    rw [d3, hq]
  · obtain ⟨e, rfl⟩ := Ds x
    refine ⟨e, rfl, (d2 e).symm, ?_⟩
    change _ = j (c (ofAdd (χ (π' (d _)) : ℤ_[p])))
    rw [d3]
    simpa using e.2 1
end ProPGrothendieck.CuspidalExtension
