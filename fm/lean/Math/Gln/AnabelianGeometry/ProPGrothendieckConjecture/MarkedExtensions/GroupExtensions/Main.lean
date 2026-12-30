import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackReduction

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  {χ : B →* ℤ_[p]ˣ}
def lb_re (M : Mx χ g n F E) (χ' : B →* ℤ_[p]ˣ) (h : ∀ x, χ' x = χ x) : Mx χ' g n F E :=
  ⟨M.S, M.j, M.π, M.inj, M.surj, M.ex, fun e σ k => by rw [h]; exact M.mark e σ k⟩
def lb_in [Pf F] (y : F) : F →ₜ* F := ⟨(MulAut.conj y).toMonoidHom, by change Continuous fun q => y * q * y⁻¹; fun_prop⟩
theorem lb_in_eq_conj [Pf F] (y q : F) : lb_in y q = y * q * y⁻¹ := rfl
theorem lb_kill (c : Multiplicative ℤ_[p] →ₜ* P) (d : F) (φ : P →ₜ* F) (h : IsConj d (φ (c (ofAdd 1)))) (l : F →ₜ* Multiplicative ℤ_[p]) (hl : l d = 1) (t) :
    (l.comp φ) (c t) = 1 := by
  have := isConj_iff_eq.1 (l.toMonoidHom.map_isConj h)
  exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one ((l.comp φ).comp c).toMonoidHom 1 ((l.comp φ).comp c).continuous_toFun continuous_const
    (this.symm.trans hl)) t
variable {M : Mx χ g n F E} {r : B' →* E} (A : AddedCusp M r P E')
theorem lb_kills [Pf F] (l : F →ₜ* Multiplicative ℤ_[p]) (hl : ∀ i t, l (M.S.c i t) = 1) (i t) : (l.comp A.φ) (A.N.S.c i t) = 1 := by
  induction i using Fin.lastCases with
  | last => exact (congrArg l (phi_last_cusp_generator_eq_one A (toAdd t))).trans (map_one l)
  | cast i => exact lb_kill _ _ _ (A.old i) l (hl _ _) t
theorem lb_onto (h : Function.Surjective (M.π ∘ r)) : Function.Surjective A.f := fun x => by
  obtain ⟨y, hy⟩ := h (M.π x)
  obtain ⟨e, -, h2, -⟩ := A.pt y
  obtain ⟨q, hq⟩ := (M.ex (x * (r y)⁻¹)).1 (by rw [map_mul, map_inv, ← hy]; simp)
  obtain ⟨s, rfl⟩ := A.onto q
  exact ⟨A.N.j s * e, by rw [map_mul, A.fj, hq, h2]; simp⟩
theorem lb_le [Pf P] (L : Subgroup P) [L.Normal] (hL : IsClosed (L : Set P)) (h : A.N.S.c (Fin.last n) (ofAdd 1) ∈ L) (q : P) (o : A.φ q = 1) : q ∈ L := by
  have : q ∈ (A.φ.toMonoidHom.ker : Set P) := o
  rw [A.ker] at this
  exact closure_minimal (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact h)) hL this
omit [TopologicalSpace P] in
theorem lb_mem (L : Subgroup P) [k : L.Normal] {x y : P} (h : IsConj x y) (o : x ∈ L) : y ∈ L := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact k.conj_mem _ o c
theorem proj_conj_fibre_eq [Pf E] (y : F) (x : E) : M.π (lb_in (M.j y) x) = M.π x := by
  rw [lb_in_eq_conj, map_mul, map_mul, map_inv, Mx_proj_comp_j]; simp
def conjByFibreElement [Pf F] [Pf E] (y : F) : AddedCusp M ((lb_in (M.j y)).toMonoidHom.comp r) P E' where
  N := lb_re A.N _ fun _ => congrArg χ (proj_conj_fibre_eq y _)
  f := (lb_in (M.j y)).comp A.f
  φ := (lb_in y).comp A.φ
  fj q := by
    change _ * A.f (A.N.j q) * _ = M.j (_ * A.φ q * _)
    rw [A.fj, map_mul, map_mul, map_inv]
  base e := (proj_conj_fibre_eq y _).trans ((A.base e).trans (proj_conj_fibre_eq y _).symm)
  onto := (MulAut.conj y).surjective.comp A.onto
  ker := Eq.trans (Set.ext fun q => (MulAut.conj y).map_eq_one_iff) A.ker
  old i := (A.old i).trans (isConj_iff.2 ⟨y, rfl⟩)
  orientationCompat l m hl hm := by
    have k : ∀ l : F →ₜ* Multiplicative ℤ_[p], l ∘ (lb_in y).comp A.φ = l ∘ A.φ := fun l => funext fun q => by
      change l (_ * A.φ q * _) = l (A.φ q)
      simp
    rw [k, k]; exact A.orientationCompat l m hl hm
  pt x := by
    obtain ⟨e, h1, h2, h3⟩ := A.pt x
    refine ⟨e, h1, congrArg (lb_in (M.j y)) h2, h3.trans ?_⟩
    rw [← proj_conj_fibre_eq y (r x)]; rfl
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {U : Up X} (V : Up U.fo)
theorem lb_fill (sw : SwapLastTwoCusps) : ∃ (F E : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
    (M : Mx V.fo.χ g (n + 1) F E) (r : U.E →* E) (A : AddedCusp M r V.P V.E), Continuous r ∧ (∀ x, M.π (r x) = x) ∧ A.N.j = V.A.N.j ∧ A.N.π = V.A.N.π ∧
    A.N.S.a = V.A.N.S.a ∧ A.N.S.b = V.A.N.S.b ∧ (∀ i s, IsConj (A.N.S.c i s) (V.A.N.S.c (Equiv.swap (Fin.last n).castSucc (Fin.last _) i) s)) ∧
    ∀ t, A.φ (V.A.N.S.c (Fin.last _) t) = M.S.c (Fin.last n) t := by
  obtain ⟨N, hj, hp, ha, hb, hc, mk⟩ := sw p g n X U V
  obtain ⟨F, E, _, _, _, _, _, _, M, r, A, rc, rp, hS, aj, ap⟩ := movingCusp_FC_holds p g (n + 1) _ _ _ _ N U.fo.hy V.fo.ct mk
  rw [← hS] at ha hb hc
  have h := (A.old (Fin.last n)).trans (A.φ.toMonoidHom.map_isConj (hc _ _))
  rw [Equiv.swap_apply_left] at h
  obtain ⟨y, hy⟩ := isConj_iff.1 h.symm
  refine ⟨F, E, _, _, ‹_›, _, _, ‹_›, M, _, conjByFibreElement A y, (lb_in _).continuous.comp rc, fun x => (proj_conj_fibre_eq y _).trans (rp x), aj.trans hj, ap.trans hp, ha, hb, hc, fun t => ?_⟩
  exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one ((conjByFibreElement A y).φ.comp (V.A.N.S.c _)).toMonoidHom (M.S.c _).toMonoidHom
    ((conjByFibreElement A y).φ.comp (V.A.N.S.c _)).continuous_toFun (M.S.c _).continuous_toFun hy) t
theorem lb_mid {F E : Type} [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
    {M : Mx V.fo.χ g (n + 1) F E} {r : U.E →* E} (A : AddedCusp M r V.P V.E) (rp : ∀ x, M.π (r x) = x) (hj : A.N.j = V.A.N.j) (hp : A.N.π = V.A.N.π)
    (ha : A.N.S.a = V.A.N.S.a) (hb : A.N.S.b = V.A.N.S.b) (hc : ∀ i s, IsConj (A.N.S.c i s) (V.A.N.S.c (Equiv.swap (Fin.last n).castSucc (Fin.last _) i) s))
    (hl : ∀ t, A.φ (V.A.N.S.c (Fin.last _) t) = M.S.c (Fin.last n) t) :
    ∃ C : AddedCusp X.M U.A.f.toMonoidHom F E, C.N.S = M.S ∧ C.N.j = M.j ∧ C.N.π = M.π ∧ ∀ e, C.f (A.f e) = U.A.f (V.A.f e) := by
  have fs := lb_onto A fun x => ⟨x, rp x⟩
  have pf : ∀ e, M.π (A.f e) = V.A.N.π e := fun e => by rw [A.base, rp, hp]
  have fj : ∀ q, A.f (V.A.N.j q) = M.j (A.φ q) := fun q => by rw [← hj, A.fj]
  have c1 := hc (Fin.last _) (ofAdd 1)
  rw [Equiv.swap_apply_right] at c1
  have c2 : IsConj (U.A.N.S.c (Fin.last n) (ofAdd 1)) (V.A.φ (A.N.S.c (Fin.last _) (ofAdd 1))) :=
    (V.A.old _).trans (V.A.φ.toMonoidHom.map_isConj c1.symm)
  let ψ := U.A.φ.comp V.A.φ
  have k0 : ∀ q, A.φ q = 1 → ψ q = 1 := lb_le A ψ.toMonoidHom.ker (isClosed_eq ψ.continuous continuous_const)
    (lb_mem U.A.φ.toMonoidHom.ker c2 (phi_last_cusp_generator_eq_one U.A 1))
  obtain ⟨φ, φ1, φ2⟩ := hs_via (.id F) A.φ.toMonoidHom ψ.toMonoidHom continuous_id A.φ.continuous ψ.continuous A.onto k0
  obtain ⟨f, f1, f2⟩ := hs_via (.id E) A.f.toMonoidHom (U.A.f.comp V.A.f).toMonoidHom continuous_id A.f.continuous (U.A.f.comp V.A.f).continuous fs fun e o => by
    replace o : A.f e = 1 := o
    obtain ⟨q, rfl⟩ := (V.A.N.ex e).1 (by rw [← pf, o, map_one])
    change U.A.f (V.A.f _) = 1
    rw [V.A.fj, U.A.fj]
    exact (congrArg _ (k0 q (M.inj (by rw [← fj, o, map_one])))).trans (map_one _)
  replace φ2 : ∀ q, φ (A.φ q) = U.A.φ (V.A.φ q) := fun q => φ2 _ q rfl
  replace f2 : ∀ e, f (A.f e) = U.A.f (V.A.f e) := fun e => f2 _ e rfl
  let φ' : F →ₜ* X.F := ⟨φ, φ1⟩
  have old : ∀ i, IsConj (X.M.S.c i (ofAdd 1)) (φ' (M.S.c i.castSucc (ofAdd 1))) := fun i => by
    have h := hc i.castSucc.castSucc (ofAdd 1)
    rw [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne (Fin.castSucc_ne_last i)) (Fin.castSucc_ne_last _)] at h
    refine (((U.A.old i).trans (U.A.φ.toMonoidHom.map_isConj ((V.A.old _).trans (V.A.φ.toMonoidHom.map_isConj h.symm)))).trans ?_).trans (φ.map_isConj (A.old _)).symm
    rw [φ2]; rfl
  have c3 : ∀ t, φ (M.S.c (Fin.last n) t) = 1 := fun t => by
    rw [← hl, φ2]; exact (congrArg _ (phi_last_cusp_generator_eq_one V.A (toAdd t))).trans (map_one _)
  refine ⟨⟨lb_re M _ fun x => congrArg X.χ (U.A.base x), ⟨f, f1⟩, φ', A.onto.forall.2 fun q => ?_, fs.forall.2 fun e => ?_,
    U.A.onto.forall.2 (V.A.onto.forall.2 fun q => ⟨_, φ2 q⟩), ?_, old, fun l m h h' => ?_, fun x => ?_⟩, rfl, rfl, rfl, f2⟩
  · change f (M.j _) = X.M.j (φ _)
    rw [← fj, f2, φ2, V.A.fj, U.A.fj]
  · change X.M.π (f _) = X.M.π (U.A.f (M.π _))
    rw [f2, pf, U.A.base, U.A.base, V.A.base]; rfl
  · let K := (Subgroup.normalClosure {M.S.c (Fin.last n) (ofAdd 1)}).topologicalClosure
    have Kn : K.Normal := Subgroup.is_normal_topologicalClosure _
    refine Set.Subset.antisymm (A.onto.forall.2 fun q o => ?_)
      (closure_minimal (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact c3 _)) (isClosed_eq φ1 continuous_const))
    let L := K.comap A.φ.toMonoidHom
    have Lc : IsClosed (L : Set V.P) := (Subgroup.isClosed_topologicalClosure _).preimage A.φ.continuous
    have : (L.map V.A.φ.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ V.A.onto
    obtain ⟨s, hs, h⟩ := lb_le U.A (L.map V.A.φ.toMonoidHom) (Lc.isCompact.image V.A.φ.continuous).isClosed
      (lb_mem _ c2.symm ⟨_, show A.φ _ ∈ K by rw [phi_last_cusp_generator_eq_one A 1]; exact K.one_mem, rfl⟩) _ ((φ2 q).symm.trans o)
    have := lb_le V.A L Lc (show A.φ _ ∈ K by rw [hl]; exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)) (q * s⁻¹)
      (by rw [map_mul, map_inv, ← h]; exact mul_inv_cancel _)
    exact (L.mul_mem_cancel_right (L.inv_mem hs)).1 this
  · have k : ∀ l : X.F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (X.M.S.c i t) = 1) → ∀ i t, (l.comp φ') (M.S.c i t) = 1 := fun l h i t => by
      induction i using Fin.lastCases with
      | last => exact (congrArg l (c3 t)).trans (map_one l)
      | cast i => exact lb_kill _ _ _ (old i) l (h _ _) t
    refine (A.orientationCompat _ _ (k l h) (k m h')).symm.trans (Eq.trans ?_ ((V.A.orientationCompat _ _ (lb_kills U.A l h) (lb_kills U.A m h')).trans (U.A.orientationCompat l m h h')))
    have e : ∀ l : X.F →ₜ* Multiplicative ℤ_[p], l.comp φ' ∘ A.φ = l.comp U.A.φ ∘ V.A.φ := fun l => funext fun q => congrArg l (φ2 q)
    rw [e, e, ProPSurfaceGroup.om, ha, hb]; rfl
  · obtain ⟨e, h1, h2, h3⟩ := V.A.pt x
    refine ⟨A.f e, (pf e).trans h1, (f2 e).trans (congrArg _ h2), ?_⟩
    have := congrArg A.f h3
    rw [map_mul, map_mul, map_inv, fj, fj, hl, hl] at this
    refine this.trans ?_
    change _ = M.j (M.S.c _ (ofAdd (X.χ (X.M.π (U.A.f x)) : ℤ_[p])))
    rw [U.A.base]; rfl
end
theorem lb_of (uf : MovingCuspBasicProperties) (kz : KernelActsTrivially) (eh : MapToMovingCusp) (sw : SwapLastTwoCusps) : ForgetMiddlePoint := by
  intro p _ g n X U V hi
  obtain ⟨F, E, _, _, _, _, _, _, M, r, A, rc, rp, hj, hp, ha, hb, hc, hl⟩ := lb_fill V sw
  obtain ⟨C, cS, cj, cp, cf⟩ := lb_mid V A rp hj hp ha hb hc hl
  have fs := lb_onto U.A X.M.surj
  obtain ⟨-, -, -, -, u⟩ := uf p g n X U
  rw [show X.M.π.comp U.A.N.π = X.M.π.comp U.A.f from ContinuousMonoidHom.ext fun e => (U.A.base e).symm] at u
  obtain ⟨α, hα⟩ := pullbackReduction_XV_holds p g n _ _ _ _ _ _ _ _ _ _ _ C U.A X.hy X.ct U.A.f.continuous (fun _ => fs _)
    (by obtain ⟨x, hx⟩ := hi; obtain ⟨y, rfl⟩ := (X.M.surj.comp fs) x; exact ⟨y, hx⟩) (kz p g n X _ _ _ U.A.f C hi fs u.1 u.2)
  obtain ⟨mi, Θ, t1, t2, -⟩ := eh p g n X U _ _ _ U.A.f C α hα
  have old := hα.2.1
  rw [cS] at old mi
  rw [cp] at t1
  rw [cj] at t2
  have ps : ∀ x, U.A.N.π (Θ (r x)) = U.A.f x := fun x => by rw [(t1 _).1, rp]
  have ch : ∀ x, U.fo.χ (U.A.N.π (Θ (r x))) = V.fo.χ (M.π (r x)) := fun x => by
    rw [ps, rp]; exact congrArg X.χ (U.A.base x)
  let a : F →ₜ* U.P := ⟨α.toMulEquiv.toMonoidHom, α.continuous⟩
  refine ⟨Θ.comp ⟨r, rc⟩, ⟨lb_re A.N _ ch, Θ.comp A.f, a.comp A.φ, fun q => (congrArg Θ (A.fj q)).trans (t2 _),
    fun e => (t1 _).1.trans ((congrArg _ (A.base e)).trans (t1 _).1.symm), α.surjective.comp A.onto,
    Eq.trans (Set.ext fun q => α.toMulEquiv.map_eq_one_iff) A.ker, fun i => (old i).trans (a.toMonoidHom.map_isConj (A.old i)), fun l m h h' => ?_, fun x => ?_⟩,
    hj, hp, ⟨fun i => ⟨Equiv.swap (Fin.last n).castSucc (Fin.last _) i, ?_⟩, fun l m _ _ => ?_⟩, fun s => ?_, ps, fun e => (t1 _).2.trans (cf e)⟩
  · exact (A.orientationCompat (l.comp a) (m.comp a) (fun i => lb_kill _ _ _ (old i) l (h _ _)) fun i => lb_kill _ _ _ (old i) m (h' _ _)).trans (mi.2 l m h h')
  · obtain ⟨e, h1, h2, h3⟩ := A.pt x
    refine ⟨e, h1, congrArg Θ h2, h3.trans ?_⟩
    rw [← ch]; rfl
  · have := hc (Equiv.swap (Fin.last n).castSucc (Fin.last _) i) (ofAdd 1)
    rwa [Equiv.swap_apply_self] at this
  · change _ = A.N.S.om l m
    rw [ProPSurfaceGroup.om, ← ha, ← hb]; rfl
  · have := hc (Fin.last _) s
    rwa [Equiv.swap_apply_right] at this
end ProPGrothendieck.MarkedExtensions₂
