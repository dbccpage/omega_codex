import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.RestrictionInjective

namespace ArtinSoluble.R.Main

open TensorProduct LinearMap IsLocalRing RelFitting Lift Topology

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A] {𝔫 : Ideal A} {n m : ℕ} {lam : ℤ_[p]ˣ}
  {C : Complexes (D.frame n lam) 𝔫} {V : MatRep D.GK (ZMod p) A} {t : Bool} {L L' : D.Adm n}
  {E E' : Type} [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E']

theorem unipotent {B L : D.Layer} (l : L ≤ B) (ρ : Representation A D.GK E) (hp : ∀ x : E, p • x = 0)
    (hfix : ∀ g ∈ L.sub, ∀ x, ρ g x = x) : Unipotent ρ B.sub := by
  intro T S hT hS step w hw
  let _ : Module (ZMod p) T := AddCommGroup.zmodModule fun x => Subtype.ext (hp x.1)
  let ρ' : Representation A B.sub T := (ρ.subrepresentation T fun g w hw => hT g w hw).comp B.sub.subtype
  have : Finite (D.GK ⧸ L.sub) := inferInstanceAs (Finite L.Gal)
  have : L.sub.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, hk⟩ := (Setting.Layer.isGalPExt l).pow_mem
  exact Local.unipotent_induction (Local.toZModRepresentation p ρ') (L.sub.subgroupOf B.sub) (fun g => ⟨k, hk _ g.2⟩)
    ((S.comap T.subtype).toAddSubgroup.toZModSubmodule p) (fun g w hw => hS g w hw)
    (fun w _ h => step w w.2 fun g hg => h ⟨g, hg⟩) (w := ⟨w, hw⟩) fun g hg => Subtype.ext (hfix g hg w)

variable (C t) in
theorem resInj (hp : (p : A) ∈ 𝔫) (l : L ≤ L') : ResInj ((C.S t).tensor (A ⧸ 𝔫)) l := by
  obtain ⟨B, b⟩ := L.adm
  obtain ⟨B', b'⟩ := L'.adm
  replace b' := b'.inf b
  rw [inf_eq_left.2 (Setting.Adm.le_def.1 l)] at b'
  have k := (kills_quot 𝔫).torsion
  have G := C.goodS t
  let B₁ : D.Adm n := ⟨B, _, b.bottom.hasBottom⟩
  let B₂ : D.Adm n := ⟨B' ⊓ B, _, b'.bottom.hasBottom⟩
  have hB : B₁ ≤ B₂ := Setting.Adm.le_def.2 inf_le_right
  refine resInj_of_bottom (F := D.frame n lam) ((C.S t).tensor (A ⧸ 𝔫)) (G.g0.descends _ k) (G.g1.descends _ k)
    (G.g2.descends _ k) (fun L => (C.matrix t L).d0_injective _) (B := B₁) (B' := B₂) b b' b.le b'.le hB l
    (fix_tensor G.g1 _) (unipotent b.le _ (fun x => ?_) (fix_tensor G.g1 _ L))
    (C.truthS t hB b.bottom.hasBottom b'.bottom.hasBottom)
  rw [← Nat.cast_smul_eq_nsmul A]
  induction x using TensorProduct.induction_on with
  | zero => exact smul_zero _
  | tmul a e => rw [← tmul_smul, kills_quot 𝔫 _ hp, tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

theorem mvec_eq_self_of_sub_one_mem {σ : Type} [Fintype σ] [DecidableEq σ] {J : Ideal A} (k : Kills J E) {M : Matrix σ σ A}
    (h : ∀ i j, (M - 1) i j ∈ J) (x : σ → E) : mvec M x = x := by
  refine Eq.trans (funext fun i => Finset.sum_congr rfl fun j _ => ?_) (matVec_one (R := A) x)
  rw [← sub_eq_zero, ← sub_smul]; exact k _ (h i j) _

variable (D t) in
theorem isPrimeSet_side_conjugatePlaces : IsPrimeSet D.K (D.side t).ConjugatePlaces :=
  (IsBalanced.tilde (side_le D t) D.isGoodModulus_basePlaces.toIsLevel).isPrimeSet

theorem smul_mem_side_conjugatePlaces (g : D.GK) (v) (hv : v ∈ (D.side t).ConjugatePlaces) : g • v ∈ (D.side t).ConjugatePlaces :=
  (isPrimeSet_side_conjugatePlaces D t).stable g g.2 v hv

variable (C t E) in
theorem ex0 : Sys.Exact ((C.inc t).tensor E).f0 ((C.loc t).tensor E).f0 :=
  exact_tensor (C.exact0 t) (C.goodY t).g0.flat E

variable (C t E) in
theorem ex1 : Sys.Exact ((C.inc t).tensor E).f1 ((C.loc t).tensor E).f1 :=
  exact_tensor (C.exact1 t) (C.goodY t).g1.flat E

namespace Input

variable (I : Input C.toPair V) (M : (C.S t).Matrix L) (k : Kills (𝔫 ^ (m + 1)) E) {x : Fin M.n1 → E}
  {f : Place p → ZMod p → E}

def Has (L' : D.Adm n) (x : Fin M.n1 → E) (f : Place p → ZMod p → E) : Prop :=
  (I.val t k).Rel ((C.inc t).tensor E) (L := L) L' (M.cyc x) f

theorem exists_has {T : Dir (D.Adm n)} (hT : (C.X.tensor E).Acyclic T) (hL : L ∈ T.set) (hx : mvec M.dMat x = 0) :
    ∃ L' ∈ T.set, ∃ f, I.Has M k L' x f := by
  obtain ⟨L', hL', l, a, ha⟩ := hT L hL (((C.inc t).tensor E).f1.app L (M.cyc x))
    ((((C.inc t).tensor E).comm1 _).trans ((congrArg _ (M.d1_cyc hx)).trans (map_zero _)))
  exact ⟨L', hL', _, l, a, ha.trans (((C.inc t).tensor E).f1.app_res l _).symm, fun _ _ => rfl⟩

variable {I M k}

theorem Has.map (h : I.Has M k L' x f) (k' : Kills (𝔫 ^ (m + 1)) E') (φ : E →ₗ[A] E') :
    I.Has M k' L' (φ ∘ x) fun v => φ ∘ f v := by
  obtain ⟨l, a, ha, hf⟩ := h
  refine ⟨l, φ.lTensor _ a, ?_, fun v hv => ?_⟩
  · dsimp only at ha ⊢
    rw [← M.lTensor_cyc, rl, ha, rl, rl]
  · beta_reduce
    rw [hf v hv, ← I.val_nat t k k' φ (Values.d0_loc (ex1 C t E) ha) hv]
    exact congrArg (fun y => (I.val t k').r L' y v) (rl _ φ a).symm

theorem Has.isLocallyConstant (h : I.Has M k L' x f) {v} (hv : v ∈ (D.side t).ConjugatePlaces) :
    IsLocallyConstant fun g : D.GK => f (g • v) := by
  have h1 : ∀ᶠ g in 𝓝 (1 : D.GK), ∀ v ∈ (D.side t).ConjugatePlaces, f (g • v) = f v := by
    filter_upwards [I.isLift.cont (m + 1), (L'.L.U.isOpen.preimage
      (continuous_subtype_val (p := (· ∈ D.K.toSubgroup)))).mem_nhds (x := (1 : D.GK)) L'.L.U.one_mem] with g a b v hv
    exact Values.Rel.fix (ex1 C t E) smul_mem_side_conjugatePlaces h (fix_tensor (C.goodY t).g0 E L' g b) (mvec_eq_self_of_sub_one_mem k a) hv
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  filter_upwards [((continuous_mul_const g⁻¹).tendsto' g 1 (mul_inv_cancel g)).eventually h1] with a ha
  simpa only [smul_smul, inv_mul_cancel_right] using ha _ (smul_mem_side_conjugatePlaces g v hv)

theorem Has.finite (h : I.Has M k L' x f) : (f '' (D.side t).ConjugatePlaces).Finite := by
  obtain ⟨_, v, hv⟩ := (isPrimeSet_side_conjugatePlaces D t).exists_reps
  refine (Set.finite_iUnion fun i => (h.isLocallyConstant (hv.mem i)).range_finite).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw
  exact Set.mem_iUnion.2 ⟨i, ⟨g, hg⟩, rfl⟩

theorem Has.unique {L'' f'} (h : I.Has M k L' x f) (h' : I.Has M k L'' x f') {v v'} (hv : v ∈ (D.side t).ConjugatePlaces)
    (hv' : v' ∈ (D.side t).ConjugatePlaces) : f v - f v' = f' v - f' v' :=
  Values.Rel.unique (ex0 C t E) (ex1 C t E) h h' (s := 0) (by rw [map_zero, add_zero]) hv hv'

variable [IsLocalRing A] (hne : 𝔫 ≠ ⊤) (hnil : maximalIdeal A ≤ 𝔫.radical) (hp : (p : A) ∈ 𝔫)
include hne hnil hp

theorem Has.eq_zero (h : I.Has M k L' x f) (hx : mvec M.dMat x = 0)
    (hc : ∀ v ∈ (D.side t).ConjugatePlaces, ∀ v' ∈ (D.side t).ConjugatePlaces, f v = f v') : x = 0 := by
  have hle : 𝔫 ^ (m + 1) ≤ 𝔫 := Ideal.pow_le_self m.succ_ne_zero
  let s₁ : Set (Fin M.n1 → A) := Set.range fun k => M.dMat k
  let s := s₁ ∪ {r | ∃ a ∈ 𝔫 ^ (m + 1), ∃ r', a • r' = r}
  have k₀ : Kills (𝔫 ^ (m + 1)) (Pres s) := by
    rintro a ha ⟨r⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inr ⟨a, ha, r, rfl⟩))
  have desc {E : Type} [AddCommGroup E] [Module A E] (k : Kills (𝔫 ^ (m + 1)) E) (u : (Fin M.n1 → A) →ₗ[A] E)
      (hu : ∀ r ∈ s₁, u r = 0) : ∃ φ : Pres s →ₗ[A] E, ∀ r, φ (Submodule.mkQ _ r) = u r :=
    ⟨(Submodule.span A s).liftQ u (Submodule.span_le.2 (Set.union_subset hu (by
      rintro _ ⟨a, ha, r, rfl⟩; exact (map_smul u a r).trans (k a ha _)))), fun _ => rfl⟩
  have h0 : mvec M.dMat (gen s) = 0 := funext fun k => solves_gen s _ (.inl ⟨k, rfl⟩)
  obtain ⟨L₀, -, f₀, H⟩ := I.exists_has M k₀ (I.acyclic _ ⟨_, k₀⟩) (I.all L) h0
  have := H.finite.to_subtype
  choose r hr using fun i : ↥(f₀ '' (D.side t).ConjugatePlaces) × ↥(f₀ '' (D.side t).ConjugatePlaces) × ZMod p =>
    Submodule.mkQ_surjective _ (i.1.1 i.2.2 - i.2.1.1 i.2.2)
  have top : Submodule.span A (s₁ ∪ Set.range r) = ⊤ := by
    refine span_eq_top_of_no_solution hne hnil ((Set.finite_range _).union (Set.finite_range _)) fun u hu => ?_
    have k₁ := (kills_quot 𝔫).anti hle
    obtain ⟨φ, hφ⟩ := desc k₁ u fun r hr => hu r (.inl hr)
    obtain ⟨N, l, hy⟩ := Values.Rel.exists_res_eq_coboundary (ex0 C t _) (ex1 C t _) (I.val_inj t k₁) (H.map k₁ φ) fun v hv v' hv' =>
      funext fun i => by
        have := hu _ (.inr ⟨(⟨_, v, hv, rfl⟩, ⟨_, v', hv', rfl⟩, i), rfl⟩)
        rwa [← hφ, hr, map_sub, sub_eq_zero] at this
    have := eq_zero_of_res hne hnil M (C.matrix t N) l (resInj C t hp l) (M.d_comp h0 φ) hy
    ext i
    exact (hφ _).symm.trans (congrFun this i)
  let u := Fintype.linearCombination A x
  have hu : ∀ r ∈ s₁, u r = 0 := by rintro _ ⟨k, rfl⟩; exact congrFun hx k
  obtain ⟨φ, hφ⟩ := desc k u hu
  have h1 : φ ∘ gen s = x := funext fun i => (hφ _).trans (by simp [u])
  have H' := H.map k φ
  rw [h1] at H'
  have h3 : u = 0 := LinearMap.ext_on top (by
    rintro a (ha | ⟨⟨⟨_, v, hv, rfl⟩, ⟨_, v', hv', rfl⟩, i⟩, rfl⟩)
    · exact hu a ha
    · rw [← hφ, hr, map_sub]
      exact congrFun ((H'.unique h hv hv').trans (sub_eq_zero.2 (hc v hv v' hv'))) i)
  ext i
  simpa [u] using congr($h3 (Pi.single i 1))

variable (I M)
include I

theorem selmerIdeal_le_fittingIdeal {S : Set (Place p)} (hS : D.pR ⊆ S) (hL : UnramOutside D.K L.L.U S) (A₀ : Type) {R : Type}
    [CommRing A₀] [CommRing R] [Algebra A₀ R] (φ : A →+* R) (hφ : 𝔫 ^ m ≤ RingHom.ker φ) (η : D.GK →* Rˣ) :
    ((V.map φ).twist η).selmerDetIdeal A₀ S (D.side t).ConjugatePlaces ≤ M.fittT φ fun g => η g := by
  classical
  obtain ⟨E, _, _, x, hx, hspan, e⟩ : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E) (x : Fin M.n1 → E),
      Solves (M.rels φ fun g => η g) x ∧ Submodule.span R (Set.range x) = ⊤ ∧ fitt R E = M.fittT φ fun g => η g :=
    ⟨_, _, _, _, solves_gen _, span_gen _, fitt_quot _⟩
  let _ : Algebra A R := φ.toAlgebra
  let _ : Module A E := .compHom E φ
  have : IsScalarTower A R E := .of_algebraMap_smul fun _ _ => rfl
  let _ : Module A₀ E := .compHom E (algebraMap A₀ R)
  have st : IsScalarTower A₀ R E := .of_algebraMap_smul fun _ _ => rfl
  have k : Kills (𝔫 ^ (m + 1)) E := fun a ha y => by
    change φ a • y = 0
    rw [RingHom.mem_ker.1 (hφ (Ideal.pow_le_pow_right m.le_succ ha)), zero_smul]
  obtain ⟨hd, hg⟩ := (solves_twistRels _ _ _ _ _).1 hx
  replace hd : mvec M.dMat x = 0 := funext hd
  obtain ⟨L', -, f, H⟩ := I.exists_has M k (I.acyclic _ ⟨_, k⟩) (I.all L) hd
  have hZ (g : D.GK) (v) : g • v ∈ (D.side t).ConjugatePlaces ↔ v ∈ (D.side t).ConjugatePlaces :=
    ⟨fun h => by simpa using smul_mem_side_conjugatePlaces g⁻¹ _ h, smul_mem_side_conjugatePlaces g v⟩
  let b (z : Place p × Place p) := if z.1 ∈ (D.side t).ConjugatePlaces ∧ z.2 ∈ (D.side t).ConjugatePlaces then f z.1 - f z.2 else 0
  have hb {v v'} (hv : v ∈ (D.side t).ConjugatePlaces) (hv' : v' ∈ (D.side t).ConjugatePlaces) : b (v, v') = f v - f v' := if_pos ⟨hv, hv'⟩
  refine sInf_le ⟨E, _, _, _, st, b, ⟨fun _ _ h => if_neg h, fun _ h _ h' _ h'' => ?_, fun g v v' => ?_, ?_,
    fun v hv => ?_⟩, ?_, e⟩
  · rw [hb h h', hb h' h'', hb h h'', sub_add_sub_cancel]
  · by_cases h : v ∈ (D.side t).ConjugatePlaces ∧ v' ∈ (D.side t).ConjugatePlaces
    swap
    · simp only [b, hZ, h, if_false, map_zero]
    let ψ : E →ₗ[A] E := (LinearMap.lsmul R E ((η g)⁻¹ : Rˣ)).restrictScalars A
    have hψ (y : E) : ψ y = (η g)⁻¹ • y := rfl
    obtain ⟨s, hs⟩ := M.ρ_cyc hd g
    rw [show mvec (M.gMat g) x = ψ ∘ x from funext fun i => (eq_inv_smul_iff (g := η g)).2 (hg g i)] at hs
    have := Values.Rel.unique (ex0 C t E) (ex1 C t E) (Values.Rel.act (ex1 C t E) smul_mem_side_conjugatePlaces H g) (H.map k ψ) hs
      (smul_mem_side_conjugatePlaces g _ h.1) (smul_mem_side_conjugatePlaces g _ h.2)
    simp only [inv_smul_smul, ← map_sub] at this
    rw [hb h.1 h.2, hb (smul_mem_side_conjugatePlaces g _ h.1) (smul_mem_side_conjugatePlaces g _ h.2)]
    ext i
    have h1 := eq_inv_smul_iff.1 (((congrFun this i).trans (map_sub ψ _ _).symm).trans (hψ _))
    refine h1.symm.trans ?_
    simp only [MatRep.tensor_apply, mvec, Finset.smul_sum, MatRep.twist_apply, Matrix.smul_apply, smul_eq_mul, mul_smul]
    rfl
  · rintro v hv g ⟨w, hw, hg⟩
    obtain ⟨T, hLT, hT, ac⟩ := I.forbid w (mt (@hS w) hw) L (hL w hw)
    obtain ⟨N, hN, f', H'⟩ := I.exists_has M k (ac E ⟨_, k⟩) hLT hd
    rw [hb hv (smul_mem_side_conjugatePlaces g v hv), H.unique H' hv (smul_mem_side_conjugatePlaces g v hv), sub_eq_zero]
    exact (Values.Rel.fix (ex1 C t E) smul_mem_side_conjugatePlaces H' (fix_tensor (C.goodY t).g0 E N g (hT N hN ⟨hg, g.2⟩))
      (fun y => by simp [I.isLift.unr g ⟨w, mt (@hS w) hw, hg⟩]) hv).symm
  · exact ((IsCont.const (f v)).sub (.of_isLocallyConstant (H.isLocallyConstant hv))).congr
      fun g => (hb hv (smul_mem_side_conjugatePlaces g v hv)).symm
  · let N := Submodule.span R {y | ∃ z i, b z i = y}
    let π := N.mkQ.restrictScalars A
    have := (H.map (k.of_surjective π N.mkQ_surjective) π).eq_zero hne hnil hp (M.d_comp hd π) fun v hv v' hv' =>
      funext fun i => (Submodule.Quotient.eq N).2 (Submodule.subset_span ⟨(v, v'), i, congrFun (hb hv hv') i⟩)
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero N).1 (congrFun this i)

open Iwasawa in
theorem xi_mem_fittingIdeal {S : Set (Place p)} (hS : D.IsModulus S) (hL : UnramOutside D.K L.L.U S) {B : Type} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] {W : MatRep D.GK (ZMod p) B}
    (hW : W.IsRep B S) {j : B →+* A} (e : W.map j = V) (b : Bool) {R : Type} [CommRing R]
    (ψ : Iwasawa A (Cl D.K.toSubgroup S) →+* R) (hψ : 𝔫 ^ m ≤ RingHom.ker (ψ.comp (algebraMap A _))) :
    ψ (mapCoeff _ j ((D.univ W b S).XiTilde (Iwasawa B (Cl D.K.toSubgroup S)) (D.side t) S)) ∈
      M.fittT (ψ.comp (algebraMap A _)) fun g => D.branch R b g * ψ (of A (toCl _ S g)) := by
  have := zpFinite_proPClassGroup hS.toIsPrimeSet
  have : PComplete p B := .of_mem (maximalIdeal B) hW.p_mem
  let _ := (ψ.comp (mapCoeff _ j)).toAlgebra
  have hZ := IsBalanced.tilde (side_le D t) hS.toIsLevel
  have hr := isRep_univ D hW hS.toIsPrimeSet b
  let η := D.branch R b * (ψ.toMonoidHom.comp ((of A).comp (toCl D.K.toSubgroup S).toMonoidHom)).toHomUnits
  refine I.selmerIdeal_le_fittingIdeal M hne hnil hp (Set.union_subset hS.pPlaces_subset hS.R_subset) hL
    (Iwasawa B (Cl D.K.toSubgroup S)) _ hψ η ?_
  have h1 : (V.map (ψ.comp (algebraMap A _))).twist η = (D.univ W b S).base R := by
    refine MonoidHom.ext fun g => Matrix.ext fun i k => ?_
    change D.branch R b g * ψ (of A (toCl _ S g)) * ψ (algebraMap A _ (V g i k)) =
      ψ (mapCoeff _ j (D.univ W b S g i k))
    simp only [MatRep.twistBy_apply, ← e, MatRep.twist_apply, Matrix.smul_apply, smul_eq_mul, map_mul, D.map_branch,
      mapCoeff_of, mapCoeff_algebraMap, MatRep.map_apply, Matrix.map_apply]
    ring
  rw [h1, hr.selmerDetIdeal_base R hZ, ← hr.span_selDet hZ]
  exact Ideal.mem_map_of_mem (algebraMap _ R) (Ideal.mem_span_singleton_self _)

end Input

end ArtinSoluble.R.Main
