import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension

theorem stableCuspSetFilling_of : OrbifoldQuotientLemma1 → LocalCurveExtensionLemma → StableCuspSetFilling := by
  classical
  intro hFL hFM p _ n k L s hn mk
  have ks := j_kernelConj L.N
  generalize KernelConj L.N = κ at ks
  have ex := L.N.ex
  set T := L.N.S with hT
  set j := L.N.j with hj
  set π := L.N.π with hπ
  let a : Fin n → ℤ_[p] := fun b => if b ∈ Set.range s then 0 else 1
  let K := (Subgroup.normalClosure (Set.range fun i => T.c i (ofAdd (a i)))).topologicalClosure
  have Kn : K.Normal := Subgroup.is_normal_topologicalClosure _
  obtain ⟨F, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq K Kn (Subgroup.isClosed_topologicalClosure _)
  have c1 : ∀ b ∉ Set.range s, φ (T.c b (ofAdd 1)) = 1 := fun b o =>
    φk.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨b, by simp only [a, if_neg o]⟩))
  have ct : ∀ b ∉ Set.range s, ∀ t, φ (T.c b t) = 1 := fun b o t =>
    DFunLike.congr_fun (continuous_hom_padicInt_ext_one (φ.comp (T.c b)).toMonoidHom 1 (φ.comp (T.c b)).continuous_toFun continuous_const (c1 b o)) t
  have Kc : IsClosed (K.map j.toMonoidHom : Set L.E) := ((Subgroup.isClosed_topologicalClosure _).isCompact.image j.continuous_toFun).isClosed
  have Kn' : (K.map j.toMonoidHom).Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ e
    let r : L.P →* L.E := (MulAut.conj e).toMonoidHom.comp j.toMonoidHom
    have : ((K.map j.toMonoidHom).comap r).Normal := ⟨by
      rintro x ⟨y, hy, h⟩ q
      refine ⟨κ e q * y * (κ e q)⁻¹, Kn.conj_mem y hy _, ?_⟩
      rw [map_mul r, map_mul r, map_inv r, ← h, map_mul, map_mul, map_inv, show r q = j.toMonoidHom (κ e q) from (ks e q).symm]⟩
    refine Subgroup.topologicalClosure_minimal _ (t := (K.map j.toMonoidHom).comap r) (Subgroup.normalClosure_le_normal ?_)
      (Kc.preimage (by change Continuous fun q => e * j q * e⁻¹; fun_prop)) hx
    rintro _ ⟨b, rfl⟩
    by_cases o : b ∈ Set.range s
    · simp only [a, if_pos o, ofAdd_zero, map_one]
      exact one_mem _
    · simp only [a, if_neg o]
      obtain ⟨b', o', q, t, hq⟩ := mk e b o
      exact ⟨_, Kn.conj_mem _ (φk.le (ct b' o' t)) q, hq.symm⟩⟩
  obtain ⟨E, _, _, _, f, fs, fk⟩ := exists_profinite_quotient_ker_eq _ Kn' Kc
  obtain ⟨j', j1, j2⟩ := hs_via (.id F) φ.toMonoidHom (f.comp j).toMonoidHom continuous_id φ.continuous_toFun (f.comp j).continuous_toFun φs
    fun u o => fk.ge ⟨u, φk.le o, rfl⟩
  obtain ⟨π', p1, p2⟩ := hs_via (.id E) f.toMonoidHom π.toMonoidHom continuous_id f.continuous_toFun π.continuous_toFun fs
    (fk.le.trans (by rintro _ ⟨u, -, rfl⟩; exact (ex _).2 ⟨u, rfl⟩))
  replace j2 : ∀ q, j' (φ q) = f (j q) := fun q => j2 _ q rfl
  replace p2 : ∀ e, π' (f e) = π e := fun e => p2 _ e rfl
  have ji : Function.Injective j' := (injective_iff_map_eq_one j').2 (φs.forall.2 fun q o => by
    obtain ⟨y, hy, h⟩ := fk.le ((j2 q).symm.trans o)
    exact φk.ge (L.N.inj h ▸ hy))
  have hP : IsCuspPowerQuotient T φ a := ⟨φs, by rw [φk]; rfl⟩
  have a0 : ∀ i, a (s i) = 0 := fun i => if_pos ⟨i, rfl⟩
  obtain ⟨S, ha, hb, hc⟩ := hFL p L.g n L.P F T φ a k s hP a0 c1
  have hS : ∀ i t, IsConj (S.c i t) (φ (T.c (s i) t)) := fun i t => by
    obtain ⟨y, hy⟩ := isConj_iff.1 (hc i)
    have := map_apply_ofAdd_eq_conj_of_one (T.c (s i)) (S.c i) φ.toMonoidHom φ.continuous_toFun 1 y hy.symm (toAdd t)
    rw [one_mul] at this
    exact isConj_iff.2 ⟨y, this.symm⟩
  have om : ∀ l m : F → Multiplicative ℤ_[p], T.om (l ∘ φ) (m ∘ φ) = S.om l m := fun l m => by
    simp only [ProPSurfaceGroup.om, ha, hb]; rfl
  have ps : Function.Surjective π' := L.N.surj.forall.2 fun e => ⟨_, p2 e⟩
  have e1 : ∀ e, π' e = 1 ↔ ∃ q, j' q = e := fs.forall.2 fun e => ⟨fun h => by
      obtain ⟨q, rfl⟩ := (ex e).1 ((p2 e).symm.trans h)
      exact ⟨_, j2 q⟩, by
      rintro ⟨y, h⟩
      obtain ⟨q, rfl⟩ := φs y
      rw [← h]
      exact ((congrArg π' (j2 q)).trans (p2 _)).trans ((ex _).2 ⟨q, rfl⟩)⟩
  have e2 : ∀ e (σ : F → F), (∀ q, j' (σ q) = e * j' q * e⁻¹) → S.HasCuspExponent σ (L.χ (π' e)) := fs.forall.2 fun e σ h => by
    have hσ : ∀ q, σ (φ q) = φ (κ e q) := fun q => ji ((h _).trans (by
      rw [j2, j2, ks, map_mul, map_mul, map_inv]))
    obtain ⟨m1, m2⟩ := L.N.mark e (κ e) (ks e)
    rw [p2]
    refine ⟨fun i => ?_, fun l m hl hm => ?_⟩
    · obtain ⟨i', hi⟩ := m1 (s i)
      obtain ⟨y, hy⟩ := isConj_iff.1 (hc i).symm
      obtain ⟨z, rfl⟩ := φs y
      have h2 : IsConj (φ (T.c i' (ofAdd (L.χ (π e) : ℤ_[p])))) (σ (S.c i (ofAdd 1))) := (φ.toMonoidHom.map_isConj hi).trans (isConj_iff.2 ⟨φ (κ e z), by
        rw [← hy, ← map_inv φ z, ← map_mul φ, ← map_mul φ, hσ, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]; rfl⟩)
      by_cases o : i' ∈ Set.range s
      · obtain ⟨i', rfl⟩ := o
        exact ⟨i', (hS _ _).trans h2⟩
      · rw [ct _ o, isConj_one_right] at h2
        have h3 := h (S.c i (ofAdd 1))
        rw [h2, map_one, eq_comm, conj_eq_one_iff, ← map_one j'] at h3
        have h4 := ((unitriangular_CU_holds p L.g k F S hn).2.2 i).1 ((ji h3).trans (map_one _).symm)
        exact absurd (congrArg toAdd h4) one_ne_zero
    · have k : ∀ l : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → ∀ i t, (l.comp φ) (T.c i t) = 1 := fun l hl i t => by
        by_cases o : i ∈ Set.range s
        · obtain ⟨i, rfl⟩ := o
          exact (isConj_iff_eq.1 (l.toMonoidHom.map_isConj (hS i t))).symm.trans (hl i t)
        · exact (congrArg l (ct i o t)).trans (map_one l)
      have := m2 _ _ (k l hl) (k m hm)
      rw [← om, ← om]
      refine Eq.trans ?_ this
      congr 1 <;> funext q <;> simp [hσ]
  let M : Mx L.χ L.g k F E := ⟨S, ⟨j', j1⟩, ⟨π', p1⟩, ji, ps, e1, e2⟩
  have dm := hFM p n k L L.B F E L.χ M f φ a s 1 hP a0 c1 (fun q => (j2 q).symm) (fun e => congrArg L.χ (p2 e)) hc
  rw [(MonoidHom.range_eq_top (f := (M.π.comp f).toMonoidHom)).2 (ps.comp fs)] at dm
  exact ⟨⟨L.B, F, E, L.χ, L.g, M, dm⟩, f, φ, fs, by convert hP, fun q => (j2 q).symm,
    fun e => ⟨congrArg L.χ (p2 e), fun h => (p2 e).symm.trans h⟩, hc⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
