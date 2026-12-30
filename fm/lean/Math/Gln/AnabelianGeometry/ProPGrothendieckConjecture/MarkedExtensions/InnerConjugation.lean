import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MapToFibre
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FibreCuspStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n r : ℕ} {X : HyperbolicMarkedExtension p g n} {Y : HyperbolicMarkedExtension p g (n + r)}
theorem exists_proj_last_eq_of_movingCuspTower (t : MovingCuspTower X r Y) (q : X.F) : ∃ y, t.pj (Fin.last r) (Y.M.j y) = X.M.j q := by
  induction t with
  | base => exact ⟨q, rfl⟩
  | up t U ih =>
    obtain ⟨y, h⟩ := ih
    obtain ⟨y, rfl⟩ := U.A.onto y
    exact ⟨y, by rw [pj_up_last, ← h, ← U.A.fj]; rfl⟩
theorem exists_conj_cusp_castSucc (U : Up X) (i : Fin n) : ∃ y, ∀ s, U.A.φ (U.A.N.S.c i.castSucc s) = y * X.M.S.c i s * y⁻¹ := by
  obtain ⟨y, hy⟩ := isConj_iff.1 (U.A.old i)
  exact ⟨y, fun t => by simpa using map_apply_ofAdd_eq_conj_of_one _ _ U.A.φ.toMonoidHom U.A.φ.continuous 1 y hy.symm t.toAdd⟩
theorem mem_normalizer_cusp_iff (cc : SurfaceGroupCuspidalElements) (i : Fin n) (e : X.E) : e ∈ Subgroup.normalizer (Set.range fun s => X.M.j (X.M.S.c i s)) ↔ ∃ s, KernelConj X.M e (X.M.S.c i (ofAdd 1)) = X.M.S.c i s := by
  refine ⟨fun h => ((h _).1 ⟨ofAdd 1, rfl⟩).imp fun s a => X.M.inj ((j_kernelConj _ _ _).trans a.symm), fun ⟨s, h⟩ z => ?_⟩
  obtain ⟨k, m⟩ := (X.M.mark e _ (j_kernelConj _ e)).1 i
  obtain ⟨y, m⟩ := isConj_iff.1 (h ▸ m)
  obtain ⟨-, rfl, -⟩ := (cc p g n X.F X.M.S X.hy).2.2.1 _ _ _ _ _ (fun c => Units.ne_zero _ c) m
  have k : ∀ t, e * X.M.j (X.M.S.c i (ofAdd t)) * e⁻¹ = _ := fun t =>
    (j_kernelConj _ _ _).symm.trans (congrArg _ (map_ofAdd_eq_ofAdd_mul_of_map_one (KernelConj X.M e).toMonoidHom (continuous_kernelConj_apply _ continuous_const continuous_id) _ _ _ h t))
  refine ⟨by rintro ⟨t, rfl⟩; exact ⟨_, (k t.toAdd).symm⟩, fun ⟨t, a⟩ => ⟨ofAdd (((X.χ (X.M.π e))⁻¹ : ℤ_[p]ˣ) * t.toAdd), (MulAut.conj e).injective ((k _).trans ?_)⟩⟩
  rw [Units.mul_inv_cancel_left]; exact a
theorem cuspsDeterminedByPoints_of_movingCusp (cc : SurfaceGroupCuspidalElements) (uf : MovingCuspBasicProperties) : CuspsDeterminedByPoints := by
  intro p _ g n X r Y t
  induction t with
  | base => exact ⟨fun k => conjugateByFibre_of_eq fun _ => rfl, fun i => i.elim0, fun x => ⟨X.M.j (x 0), fun i => by rw [Fin.eq_zero i]; rfl⟩⟩
  | @up r Y t U ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have pl : ∀ e, (t.up U).pj (Fin.last _) e = t.pj (Fin.last _) (U.A.f e) := fun e => by rw [pj_up_last]; rfl
    have pc : ∀ i e, (t.up U).pj (Fin.castSucc i) e = t.pj i (U.A.N.π e) := fun i e => by rw [pj_up_castSucc]; rfl
    refine ⟨fun k => ?_, fun i => ?_, fun x => ?_⟩
    · obtain ⟨y, hy⟩ := exists_conj_cusp_castSucc U (Fin.castAdd r k)
      exact towerProjection_tr (conjugateByFibre_of_eq fun s => pl _) (towerProjection_tr (Sm_pj_comp_of_Sm t ⟨y, fun s => (U.A.fj _).trans (by erw [hy]; simp)⟩ _) (i1 k))
    · induction i using Fin.lastCases with
      | last =>
        refine ⟨fun s => (pl _).trans (by erw [U.A.fj, phi_last_cusp_generator_eq_one U.A]; simp), ?_⟩
        rintro _ rfl
        refine ⟨fun x => (exists_mem_subgroupD_proj_eq U.A x).imp fun e h => ⟨(mem_normalizer_cusp_iff (X := U.fo) cc _ e).2 ⟨_, h.1.2 1⟩, h.2⟩, conjugateByFibre_of_eq fun e => ?_⟩
        obtain ⟨s, h⟩ := (mem_normalizer_cusp_iff (X := U.fo) cc _ _).1 e.2
        rw [pl, pc, (uf p g _ Y U).2.2.2.1 _ _ _ (by simp) h]
      | cast i =>
        obtain ⟨y, hy⟩ := exists_conj_cusp_castSucc U (Fin.natAdd n i)
        obtain ⟨a1, a2⟩ := i2 i
        obtain ⟨a2, a3⟩ := a2 _ rfl
        refine ⟨fun s => (pl _).trans (by erw [U.A.fj, hy]; simp [a1]), ?_⟩
        rintro _ rfl
        refine ⟨fun x => ?_, ?_⟩
        · obtain ⟨d, d1, d2⟩ := a2 (Y.M.π x)
          obtain ⟨s, d1⟩ := (mem_normalizer_cusp_iff cc _ _).1 d1
          obtain ⟨e, rfl, rfl⟩ := (uf p g _ Y U).1 x d d2.symm
          obtain ⟨k, m⟩ := (U.A.N.mark e _ (j_kernelConj _ e)).1 (Fin.natAdd n i).castSucc
          have h := U.A.φ.toMonoidHom.map_isConj m
          erw [phi_kernelConj_eq_kernelConj_phi U.A] at h
          have h := h.trans ((KernelConj Y.M (U.A.f e)).toMonoidHom.map_isConj (U.A.old _)).symm
          obtain rfl : k = (Fin.natAdd n i).castSucc := by
            induction k using Fin.lastCases with
            | last =>
              erw [phi_last_cusp_generator_eq_one U.A, isConj_one_right, map_eq_one_iff _ (MulEquiv.injective _)] at h
              simpa using ((unitriangular_CU_holds p g _ Y.F Y.M.S Y.hy).2.2 _).1 (h.trans (map_one _).symm)
            | cast k =>
              obtain ⟨z, hz⟩ := isConj_iff.1 ((isConj_map_ofAdd_of_isConj_one U.A.φ.toMonoidHom U.A.φ.continuous _ _ (U.A.old k) _).trans h)
              rw [((cc p g _ Y.F Y.M.S Y.hy).2.2.1 _ _ _ _ _ (fun c => Units.ne_zero _ c) (hz.trans d1)).1]
          obtain ⟨q, hq⟩ := isConj_iff.1 m.symm
          exact ⟨U.A.N.j q * e, (mem_normalizer_cusp_iff (X := U.fo) cc _ _).2 ⟨_, by erw [map_mul, kernelConj_j_eq_conj]; exact hq⟩, by erw [map_mul, Mx_proj_comp_j, one_mul]⟩
        · refine towerProjection_tr (conjugateByFibre_of_eq fun e => pl _) (towerProjection_tr (Sm_pj_comp_of_Sm t (β := fun e => (Y.M.j y)⁻¹ * U.A.f e.1 * Y.M.j y) ⟨y, fun e => by group⟩ _) (towerProjection_tr (towerProjection_co a3 fun e => ⟨_, (mem_normalizer_cusp_iff cc _ _).2 ?_⟩)
            (conjugateByFibre_of_eq fun e => ((proj_eq_of_ne_last_of_image_eq t).2 _ (Fin.castSucc_ne_last i) _ _ (by simpa [Mx_proj_comp_j] using U.A.base e.1)).trans (pc _ _).symm)))
          refine ((mem_normalizer_cusp_iff (X := U.fo) cc _ _).1 e.2).imp fun s h => ?_
          have h := congrArg U.A.φ h
          erw [phi_kernelConj_eq_kernelConj_phi U.A, hy, hy] at h
          rw [map_mul, map_mul, map_inv, kernelConj_j_eq_conj, MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, h]; simp [mul_assoc]
    · obtain ⟨d, hd⟩ := i3 (x ∘ Fin.castSucc)
      obtain ⟨y, hy⟩ := exists_proj_last_eq_of_movingCuspTower t (x (Fin.last _) * (x (Fin.last r).castSucc)⁻¹)
      obtain ⟨e, e1, e2⟩ := (uf p g _ Y U).1 d (Y.M.j y * d) (by simp [Mx_proj_comp_j])
      refine ⟨e, fun i => ?_⟩
      induction i using Fin.lastCases with
      | last => rw [pl, e2, map_mul, hy, hd]; simp
      | cast i => rw [pc, e1, hd]; rfl
theorem cs_tr {X X' X'' : HyperbolicMarkedExtension p g n} {b e b' e'} (h : IsMarkedExtensionIso₂ X X' b e) (h' : IsMarkedExtensionIso₂ X' X'' b' e') : IsMarkedExtensionIso₂ X X'' (b.trans b') (e.trans e') := by
  obtain ⟨a1, a2, f, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, f', b3, b4, b5⟩ := h'
  refine ⟨fun x => (b1 _).trans (a1 x), fun x => (b2 _).trans (congrArg _ (a2 x)), f.trans f', fun q => (b3 _).trans (congrArg _ (a3 q)), fun i => ?_, fun l m hl hm => ?_⟩
  · obtain ⟨k, c⟩ := a4 i
    exact (b4 k).imp fun _ d => d.trans (f'.toMulEquiv.toMonoidHom.map_isConj c)
  · have k : ∀ i, ∃ i' t, IsConj (X''.M.S.c i' t) ((f' : X'.F →ₜ* X''.F) (X'.M.S.c i (ofAdd 1))) := fun i => (b4 i).imp fun _ a => ⟨_, a⟩
    exact (a5 _ _ (l2_kill _ k l hl) (l2_kill _ k m hm)).trans (b5 l m hl hm)
def cs_in {G : Type} [Group G] [TopologicalSpace G] [Pf G] (y : G) : G ≃ₜ* G := ⟨MulAut.conj y, continuous_mulAut_conj₂ y, by change Continuous fun z => y⁻¹ * z * y; fun_prop⟩
theorem cs_chi (t : MovingCuspTower X r Y) (e : Y.E) : Y.χ (Y.M.π e) = X.χ (X.M.π (t.pj 0 e)) := by
  induction t with
  | base => rfl
  | up t U ih => rw [proj_zero_up_eq, ← ih]; rfl
theorem cs_of (cc : SurfaceGroupCuspidalElements) (pc : CuspsDeterminedByPoints) (aj : SwapAdjacentPoints) (rg : MovingCuspTowerStatement) : LastFibreCuspsPermuted := by
  intro p _ g n X r Y t σ Θ hi hU h1 h2
  obtain ⟨p1, p2, p3⟩ := pc p g n X r Y t
  have k : ∃ (Ξ : Y.E ≃ₜ* Y.E) (b : _), IsMarkedExtensionIso₂ Y Y b Ξ ∧ (∀ i, X.ConjugateByFibre (t.pj (σ i).castSucc ∘ Ξ) (t.pj i.castSucc)) ∧ X.ConjugateByFibre (t.pj (Fin.last r) ∘ Ξ) (t.pj (Fin.last r)) := by
    clear h1 p1 p2 p3
    rcases r with _ | r
    · exact ⟨_, _, Is_refl₂, fun i => i.elim0, conjugateByFibre_of_eq fun _ => rfl⟩
    have m : σ ∈ Submonoid.closure (Set.range fun i : Fin r => Equiv.swap i.castSucc i.succ) := by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction m using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨k, rfl⟩ := h
      obtain ⟨Ξ, a, b⟩ := aj p g n X _ Y t k.castSucc hi hU
      rw [Fin.succ_castSucc] at a b
      obtain ⟨b, c⟩ := b (Fin.castSucc_ne_last _)
      have l := a (Fin.last _)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm] at l
      exact ⟨Ξ, b, c, fun i => (Fin.castSucc_injective _).swap_apply _ _ i ▸ a i.castSucc, l⟩
    | one => exact ⟨_, _, Is_refl₂, fun _ => conjugateByFibre_of_eq fun _ => rfl, conjugateByFibre_of_eq fun _ => rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, _, u1, u2, u3⟩ := ha; obtain ⟨v, _, v1, v2, v3⟩ := hb
      exact ⟨v.trans u, _, cs_tr v1 u1, fun i => towerProjection_tr (towerProjection_co (u2 (b i)) v) (v2 i), towerProjection_tr (towerProjection_co u3 v) v3⟩
  obtain ⟨Ξ, b, k1, k2, k3⟩ := k
  obtain ⟨y, y1, y2⟩ := rg p g n X r Y t Y.E (Θ : Y.E →ₜ* Y.E) (Ξ : Y.E →ₜ* Y.E) hi hU Ξ.surjective ⟨∅, by rw [(MonoidHom.ker_eq_bot_iff _).2 Ξ.injective]; simp⟩ fun i => by
    induction i using Fin.lastCases with
    | last => exact towerProjection_tr h2 (Sm_symm₂ k3)
    | cast i => obtain ⟨i, rfl⟩ := σ.surjective i; exact towerProjection_tr (h1 i) (Sm_symm₂ (k2 i))
  have m := Y.M.mark y _ (j_kernelConj _ y)
  rw [cs_chi t, y1, map_one] at m
  have is : IsMarkedExtensionIso₂ Y Y (b.trans (cs_in (Y.M.π y))) Θ := (show Ξ.trans (cs_in y) = Θ from ContinuousMulEquiv.ext fun e => (y2 e).symm) ▸ cs_tr k1
    ⟨fun x => show Y.χ (_ * x * _) = _ by simp, fun x => show Y.M.π (_ * x * _) = _ * _ * _ by simp, ⟨KernelConj Y.M y, continuous_kernelConj_apply _ continuous_const continuous_id,
      continuous_kernelConj_apply _ (a := fun _ => y⁻¹) continuous_const continuous_id⟩, j_kernelConj _ y, m.1, fun l m' a b => (m.2 l m' a b).trans (one_mul _)⟩
  refine ⟨⟨_, is⟩, ?_⟩
  obtain ⟨-, b2, f, f1, f2, -⟩ := is
  have sm : ∀ i, ∃ k, Y.ConjugateByFibre (fun s => Θ (Y.M.j (Y.M.S.c i s))) fun s => Y.M.j (Y.M.S.c k s) := fun i => (f2 i).imp fun k h => (isConj_iff.1 h).imp fun q h s => by
    exact (f1 _).symm.trans ((congrArg Y.M.j (map_apply_ofAdd_eq_conj_of_one _ _ f.toMulEquiv.toMonoidHom f.continuous_toFun 1 q h.symm s.toAdd)).trans (by simp))
  have sl : ∀ {i k}, (Y.ConjugateByFibre (fun s => Θ (Y.M.j (Y.M.S.c i s))) fun s => Y.M.j (Y.M.S.c k s)) →
      X.ConjugateByFibre (fun s => t.pj (Fin.last r) (Y.M.j (Y.M.S.c i s))) fun s => t.pj (Fin.last r) (Y.M.j (Y.M.S.c k s)) := fun h => towerProjection_tr (Sm_symm₂ (towerProjection_co h2 _)) (Sm_pj_comp_of_Sm t h _)
  have cu := unitriangular_CU_holds p g n X.F X.M.S X.hy
  have no : ∀ k i, ¬ X.ConjugateByFibre (fun s => t.pj (Fin.last r) (Y.M.j (Y.M.S.c (Fin.castAdd r k) s))) fun s => t.pj (Fin.last r) (Y.M.j (Y.M.S.c (Fin.natAdd n i) s)) := fun k i h => by
    obtain ⟨q, h⟩ := towerProjection_tr (Sm_symm₂ (p1 k)) h
    simpa using (cu.2.2 k).1 (X.M.inj ((h (ofAdd 1)).trans (by simp [(p2 i).1]) : _ = X.M.j (X.M.S.c k 1)))
  refine ⟨fun k => (sm (Fin.castAdd r k)).elim fun m h => ?_, fun i => (sm (Fin.natAdd n i)).elim fun m h => ?_⟩ <;> induction m using Fin.addCases
  · obtain ⟨q, a⟩ := towerProjection_tr (Sm_symm₂ (p1 k)) (towerProjection_tr (sl h) (p1 _))
    obtain rfl := ((cc p g n X.F X.M.S X.hy).2.2.1 _ k (ofAdd 1) (ofAdd 1) q (by simp) (X.M.inj (((map_mul _ _ _).trans (by rw [map_mul, map_inv])).trans (a _).symm))).1
    exact h
  · exact (no _ _ (sl h)).elim
  · exact (no _ _ (Sm_symm₂ (sl h))).elim
  rename_i m
  suffices e : m = σ i from e ▸ h
  by_contra c
  obtain ⟨q, h⟩ := h
  obtain ⟨a1, a2⟩ := (p2 i).2 _ rfl
  obtain ⟨z, hz⟩ := towerProjection_tr (towerProjection_co (h1 i) Subtype.val) (towerProjection_tr (Sm_symm₂ a2) (towerProjection_tr (Sm_symm₂ (towerProjection_co h2 Subtype.val))
    (towerProjection_tr (Sm_pj_comp_of_Sm t (β := fun e => (Y.M.j q)⁻¹ * Θ e.1 * Y.M.j q) ⟨q, fun e => by simp [mul_assoc]⟩ _) (towerProjection_co ((p2 m).2 _ rfl).2 fun e => ⟨_, (mem_normalizer_cusp_iff cc _ _).2
      (((mem_normalizer_cusp_iff cc _ _).1 e.2).imp fun s a => Y.M.inj (by
        have := congrArg (fun x => Θ (Y.M.j x)) a
        simp only [j_kernelConj, map_mul, map_inv, show ∀ s, Θ (Y.M.j (Y.M.S.c _ s)) = _ from h] at this
        rw [j_kernelConj, show ∀ a b c : Y.E, a⁻¹ * b * a * c * (a⁻¹ * b * a)⁻¹ = a⁻¹ * (b * (a * c * a⁻¹) * b⁻¹) * a from fun _ _ _ => by group, this]; group))⟩))))
  have tr : ∀ x : X.F, x = 1 := fun x => by
    obtain ⟨e, he⟩ := p3 (Pi.mulSingle (σ i).castSucc x)
    obtain ⟨e, rfl⟩ := Θ.surjective e
    obtain ⟨d, d1, d2⟩ := a1 (Y.M.π e)
    have u : Y.M.π (Θ d) = Y.M.π (Θ e) := by rw [b2, b2, d2]
    have : t.pj _ (Θ d) = _ * t.pj _ (_ * Θ d * _) * _ := hz ⟨d, d1⟩
    rw [(proj_eq_of_ne_last_of_image_eq t).2 _ (Fin.castSucc_ne_last _) _ _ u, (proj_eq_of_ne_last_of_image_eq t).2 _ (Fin.castSucc_ne_last m) _ (Θ e) (by simpa [Mx_proj_comp_j] using u), he, he,
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by simpa using c)] at this
    exact X.M.inj (by simpa using this)
  have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
  rcases n with _ | n
  · obtain ⟨l, ⟨l1, -⟩, -⟩ := surfaceGroupBasicProperties_holds.2.1 p g 0 X.F X.M.S _ (surfaceGroupBasicProperties_holds.2.2.1 p).2.1 (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel])
    have := l1 ⟨0, by have := X.hy; omega⟩
    rw [tr (X.M.S.a _), map_one] at this
    exact zero_ne_one (congrArg toAdd this)
  · simpa using (cu.2.2 0).1 ((tr (X.M.S.c 0 (ofAdd 1))).trans (tr (X.M.S.c 0 1)).symm)
end ProPGrothendieck.MarkedExtensions₂
