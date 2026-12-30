import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaPairing
import Gln.ArtinConjecture.AllFields.Chains.CorrespondenceProduct
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.DistributionFamilies
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.Lev
open Ch ArtinAllFields.Cx Lc Filter Function Topology
open Box (firstComponents secondComponents)
open Kron (IsTest IsDist)
attribute [-simp] Matrix.coe_units_inv
variable {p N n n' : ℕ} [Fact p.Prime] {K R W V ι ι' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] [Fintype ι] [Fintype ι']
  (X : Side p K) (S' : Set (Pl K)) (χ : Kˣ →* R) (𝒮 : Submodule R (LA n n' K → W)) (A : Set (Pos K))

variable (n n') in
abbrev scal := (Cx.ZetaPairing.scal n X S').prod (Cx.ZetaPairing.scal n' X S') (leviAct X) fun _ _ => rfl

def pt (z : LA n n' K × LeviMatrix₃ n n' K) : LA n n' K := (Cx.ZetaPairing.pt S' (firstComponents z), Cx.ZetaPairing.pt S' (secondComponents z))

abbrev pair (la : (Af K)ˣ → (Af K)ˣ → R) (h : LA n n' K → W) := Cx.ZetaPairing.mulAt R (pt S') (leviKer X S' la h)

def push (cL : LeviKernel n n' K R) (r : List ((FibreVertex₂ K n × FibreVertex₂ K n') × SubspaceFlagVertex K n × SubspaceFlagVertex K n')) (k : LA n n' K × LeviMatrix₃ n n' K → W) (a : LA n n' K) : W :=
  integ (cL (r.map leviPair)) fun y => k (a, y)

def fac (γ : LeviGroup n n' K × LeviGroup n n' K) : R := (X.zetaShape n S' S' χ).fac (firstComponents γ) * (X.zetaShape n' S' S' χ).fac (secondComponents γ)

def mv (γ : LeviGroup n n' K × LeviGroup n n' K) (z : LA n n' K × LeviMatrix₃ n n' K) : LA n n' K × LeviMatrix₃ n n' K := Box.swap (X.mv (firstComponents γ) (firstComponents z), X.mv (secondComponents γ) (secondComponents z))

def mvH (γ : LeviGroup n n' K × LeviGroup n n' K) : LeviMatrix₃ n n' K ≃ₜ LeviMatrix₃ n n' K := (Tr.mvHomeo X (firstComponents γ)).prodCongr (Tr.mvHomeo X (secondComponents γ))

variable (n n') in
abbrev site := KernelFaces.both (zetaSite n X S' χ) (zetaSite n' X S' χ)

def corr : Sys R (LeviGroup n n' K × LeviGroup n n' K) ((FibreVertex₂ K n × FibreVertex₂ K n') × SubspaceFlagVertex K n × SubspaceFlagVertex K n') (LA n n' K × LeviMatrix₃ n n' K → W) where
  act γ i := ((γ.1.1 • i.1.1, γ.1.2 • i.1.2), γ.2.1 • i.2.1, γ.2.2 • i.2.2)
  ρ γ k z := fac X S' χ γ • k (mv X γ⁻¹ z)
  sub _ := schwartzTensorOn (invOn n S' ×ˢ invOn n' S') 𝒮
  null r := slices ((site n n' X S' χ).supp (r.map leviPair)) ((lev X 𝒮 A).null (r.map leviForget))

def pull (f : LeviFamily n n' K) (la : (Af K)ˣ → (Af K)ˣ → R) := Sys.pairing ((scal n n' X S').sys (leviFib n n' K) (lev X 𝒮 A)) (lev X 𝒮 A) (corr X S' χ 𝒮 A) (pair X S' la)
  ((scal n n' X S').lift _ _ (dimX K n + dimX K n') f (Prod.map Vx.g Vx.g) · 1)

structure IsTw (la : (Af K)ˣ → (Af K)ˣ → R) : Prop where
  smooth : IsLocallyConstant (uncurry la)
  left : ∀ y, IsTwFn S' χ (la · y)
  right : ∀ x, IsTwFn S' χ (la x)

variable {X S' χ 𝒮 A} {S : Set (Pl K)} {σ : Submodule R (LA n n' K → W)} {h : LA n n' K → W}

theorem isTw (X : Side p K) (lv : IsLev p S') (nil : IsNilpotent (p : R)) {la} (k : IsTwFn S' χ la) (e : ℕ) :
    IsTw S' χ fun x y => (eps p .univ R x⁻¹ : R) ^ e * la (x * y) := by
  have s : IsLocallyConstant fun x : (Af K)ˣ × (Af K)ˣ => (eps p .univ R x.1⁻¹ : R) ^ e * la (x.1 * x.2) :=
    (((eps_smooth .univ nil).comp (·.val ^ e)).comp_continuous continuous_fst.inv).mul (k.smooth.comp_continuous continuous_mul)
  refine ⟨s, fun y => ⟨(s.comp_continuous (.prodMk_left y) :), fun x u => ?_, fun x u m => ?_⟩, fun x => ⟨(s.comp_continuous (.prodMk_right x) :), fun y u => ?_, fun y u m => ?_⟩⟩
  · simp only [mul_right_comm x _ y, k.princ, map_inv, map_mul]
    rw [show eps p .univ R (princ u) = 1 from .trans (left_eq_mul.2 (Units.ext (by simp [eps]))) (eps_princ (p := p) (R := R) .univ u), mul_one, mul_left_comm]
  · simp only [mul_right_comm x _ y, k.unram _ _ m, map_inv, map_mul]
    rw [eps_unit _ _ lv.wild m, mul_one]
  · simp only [← mul_assoc x, k.princ]; ring
  · simp only [← mul_assoc x, k.unram _ _ m]

theorem continuous_leviPart₅ (T : Set (Pl K)) : Continuous (pm T : LA n n' K → _) := (continuous_part T).prodMap (continuous_part T)

theorem left_mem (m : h ∈ lcoef p S σ) (g) : (fun a => h (g * a)) ∈ lcoef p S σ := by
  obtain ⟨a, b, c, C, k, e⟩ := m
  refine ⟨fun x => by simpa only [mul_assoc] using a (g * x), fun u m x => by simp only [← mul_assoc, b u m], ?_, _,
    (Homeomorph.mulLeft (pm Sᶜ g)).isCompact_preimage.2 k, fun a n => e _ (by rwa [map_mul])⟩
  filter_upwards [(((continuous_const_mul g).mul_const g⁻¹).tendsto' 1 1 (by simp)).eventually c] with x e a
  simpa only [mul_assoc, inv_mul_cancel_left] using e (g * a)

theorem inner_iff {s : List (SubspaceFlagVertex K N)} {a} : a ∈ X.alive ∅ s ↔ Inner s := by simp [Side.alive, Side.Allows, Sh.Face.Inner]

theorem mem_null {r} : h ∈ (lev X 𝒮 A).null r ↔ ∀ a ∈ X.alive A (r.map Prod.fst), ∀ b ∈ X.alive ∅ (r.map Prod.snd), h (a, b) = 0 :=
  ⟨fun m a i b j => m (a, b) ⟨i, inner_iff.1 j⟩, fun m a i => m a.1 i.1 a.2 (inner_iff.2 i.2)⟩

theorem inv_emb_mul_mem_alive_of_smul {s : List (SubspaceFlagVertex K N)} {a} {γ : GeneralLinearOver K N} (m : a ∈ X.alive A (s.map (γ • ·))) : (X.emb γ)⁻¹ * a ∈ X.alive A s := by
  have v : (X.sys (coef (R := ℤ) (W := ℤ) ∅ (cong p K N) ⊤) A).Valid := BorelIwasawa.valid_sys X
  simpa using v.null_act γ s (fun a => if a ∈ X.alive A s then 0 else 1) (fun _ m => if_pos m) a m

theorem valid : (lev X (lcoef p S σ) A).Valid where
  act_one _ := by simp
  act_mul _ _ _ := by simp [mul_smul, Prod.map]
  free γ i e := Prod.ext (mul_eq_right.1 (congrArg (·.1.g) e)) (mul_eq_right.1 (congrArg (·.2.g) e))
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by ext; simp [Prod.mk_one_one]
  ρ_mul _ _ _ := by ext; simp [← mul_assoc]
  sub_anti _ _ _ _ := le_rfl
  null_anti s t _ l k m := mem_null.2 fun a i b j => mem_null.1 m a (fun F sh => i F fun v m => sh v (List.map_subset _ l m)) b
    fun F sh => j F fun v m => sh v (List.map_subset _ l m)
  sub_act _ _ _ m := left_mem m _
  null_act γ s k m := mem_null.2 fun a i b j => mem_null.1 m _ (inv_emb_mul_mem_alive_of_smul (by rw [List.map_map] at i ⊢; exact i)) _ (inv_emb_mul_mem_alive_of_smul (by rw [List.map_map] at j ⊢; exact j))

theorem framed : Scal.Framed (lev X (lcoef p S σ) A) .univ (Prod.map Vx.g Vx.g) := ⟨valid, fun _ _ _ => ⟨trivial, rfl⟩, fun _ _ _ _ _ _ => trivial⟩

theorem mv_one (z : LA n n' K × _) : mv X 1 z = z := by simp [mv, firstComponents, secondComponents, Prod.mk_one_one, Tr.mv_one, Box.swap]
theorem mv_mul (γ δ) (z : LA n n' K × _) : mv X (γ * δ) z = mv X γ (mv X δ z) := by simp only [mv, Box.firstComponents_swap, Box.secondComponents_swap, ← Tr.mv_mul]; rfl

theorem ρ_slice (γ k y) : (fun a => (corr X S' χ 𝒮 A).ρ γ k (a, y)) = fac X S' χ γ • (lev X 𝒮 A).ρ γ.1 fun a => k (a, (mvH X γ).symm y) := by
  simp only [lev, Prod.inv_mk, ← map_inv]; rfl

theorem move_mem_invOn_prod (γ y) (m : y ∈ invOn n S' ×ˢ invOn n' S') : mvH X γ y ∈ invOn n S' ×ˢ invOn n' S' :=
  ⟨(Tr.isShape_z (R := ℤ_[p]) X S' S' 1).dom (firstComponents γ) _ m.1, (Tr.isShape_z (R := ℤ_[p]) X S' S' 1).dom (secondComponents γ) _ m.2⟩

theorem isLeviKernel_iff_isCocycle {cL} : IsLKer X S' χ cL ↔ (site n n' X S' χ).IsCocycle (dimX K n + dimX K n') cL := by
  have tt : True ∧ True := ⟨trivial, trivial⟩
  refine ⟨fun h => ⟨⟨h.nil, fun s _ => h.dist s tt, fun s U _ => h.supp s U tt, ?_⟩, h.deg, fun s U _ => h.closed s U tt⟩,
    fun h => ⟨⟨h.nil, fun s _ => h.dist s trivial, fun s U _ => h.supp s U trivial, ?_⟩, h.deg, fun s U _ => h.closed s U trivial⟩⟩
  · rintro _ ⟨g, a, g', b, rfl⟩ s U - t
    rw [← h.sym _ (.inl ⟨g, a, rfl⟩) s U tt t, ← h.sym _ (.inr ⟨g', b, rfl⟩) (s.map (Prod.map g.1 id)) (Prod.map g.2.1 id '' U) tt, List.map_map, Set.image_image]
    · exact mul_assoc ..
    obtain ⟨γ, rfl⟩ := a
    let e := (Tr.mvHomeo X γ).prodCongr (.refl (Mat K n' n'))
    exact ⟨e.isCompact_image.2 t.1, e.isOpen_image.2 t.2, Set.image_subset_iff.2 fun y m => ⟨(Tr.isShape_z X S' S' χ).dom γ _ (t.3 m).1, (t.3 m).2⟩⟩
  have one (N) : (id, id, 1) ∈ (zetaSite N X S' χ).sym := by
    refine ⟨1, Prod.ext (funext fun v => ?_) (Prod.ext (funext fun _ => Tr.mvMat_one ..) (Tr.isShape_z (N := N) X S' S' χ).one)⟩
    have e : CoordSubspace.move (1 : GeneralLinearOver K N) = .id := DFunLike.ext _ _ fun F => show F.map _ = F by simp
    simp [Vx.map, e]
  rintro _ (⟨g, a, rfl⟩ | ⟨g, a, rfl⟩) s U - t
  · simpa using h.sym _ ⟨g, a, _, one _, rfl⟩ s U trivial t
  · simpa using h.sym _ ⟨_, one _, g, a, rfl⟩ s U trivial t

theorem supp_mono {s t} (l : t ⊆ s) : (site n n' X S' χ).supp t ⊆ (site n n' X S' χ).supp s := fun _ k =>
  ⟨fun F sh => k.1 F fun v m => sh v (List.map_subset _ l m), fun F sh => k.2 F fun v m => sh v (List.map_subset _ l m)⟩

variable [NeZero n] [NeZero n'] [NeZero N]

theorem forget_smul_and_pairUp_smul (X : Side p K) (γ : GeneralLinearOver K N × GeneralLinearOver K N) (i : FibreVertex₂ K N × SubspaceFlagVertex K N) :
    forget (γ.1 • i.1, γ.2 • i.2) = γ.1 • forget i ∧ pairUp (γ.1 • i.1, γ.2 • i.2) = Tr.movePairVertex γ (pairUp i) :=
  let Ψ : OrdinaryCoefficientSystem N K ℤ_[p] ℤ_[p] := X.sys (coef ∅ (cong p K N) ⊤) ∅
  have o : X.IsOver (X.shape N N ℤ_[p]) ⊤ Ψ (.id _) id Ψ := ⟨Tr.isShape X, X.valid_sys, X.valid_sys, fun _ _ => rfl, rfl, rfl, fun _ _ _ => trivial⟩
  ⟨o.forget_act γ i, List.singleton_inj.1 (o.pairUp_act γ [i])⟩

theorem forget_act (γ i) : leviForget ((corr X S' χ 𝒮 A).act γ i) = (lev X 𝒮 A).act γ.1 (leviForget i) :=
  Prod.ext (forget_smul_and_pairUp_smul X (firstComponents γ) (firstComponents i)).1 (forget_smul_and_pairUp_smul X (secondComponents γ) (secondComponents i)).1

theorem pair_act (γ r) : (List.map ((corr X S' χ 𝒮 A).act γ) r).map leviPair = (r.map leviPair).map (Prod.map (Tr.movePairVertex (firstComponents γ)) (Tr.movePairVertex (secondComponents γ))) := by
  simp only [List.map_map]
  exact List.map_congr_left fun i _ => Prod.ext (forget_smul_and_pairUp_smul X (firstComponents γ) (firstComponents i)).2 (forget_smul_and_pairUp_smul X (secondComponents γ) (secondComponents i)).2

theorem leviTotalSystem_valid : (corr X S' χ (lcoef p S σ) A).Valid where
  act_one _ := by simp [corr]
  act_mul _ _ _ := by simp [corr, mul_smul]
  free γ i e := Prod.ext (Prod.ext (mul_eq_right.1 (congrArg (·.1.1.g) e)) (mul_eq_right.1 (congrArg (·.1.2.g) e)))
    (Prod.ext (mul_eq_right.1 (congrArg (·.2.1.g) e)) (mul_eq_right.1 (congrArg (·.2.2.g) e)))
  lin _ := ⟨fun _ _ => funext fun _ => smul_add .., fun _ _ => funext fun _ => smul_comm ..⟩
  ρ_one _ := by simp [corr, mv_one, fac, firstComponents, secondComponents, Prod.mk_one_one, (Tr.isShape_z X S' S' χ).one]
  ρ_mul γ δ _ := by
    ext
    simp only [corr, mul_inv_rev, mv_mul, fac, show firstComponents (γ * δ) = firstComponents γ * firstComponents δ from rfl, show secondComponents (γ * δ) = secondComponents γ * secondComponents δ from rfl, (Tr.isShape_z X S' S' χ).mul]
    module
  sub_anti _ _ _ _ := le_rfl
  null_anti s t n l k m y i := valid.null_anti (by simpa using n) (List.map_subset _ l) (m y (supp_mono (List.map_subset _ l) i))
  sub_act γ _ k m := by
    obtain ⟨s, m⟩ := Tr.mem_testsOn_iff_isSch.1 m
    refine Tr.mem_testsOn_iff_isSch.2 ?_
    simp only [ρ_slice]
    refine ⟨IsSch.comp (F := fun y a => k (a, (mvH X γ).symm y)) ⟨(s.1.comp_continuous (mvH X γ).symm.continuous :), (s.2.comp_homeomorph (mvH X γ).symm :), fun y n => ?_⟩
      (fun f => fac X S' χ γ • (lev X (lcoef p S σ) A).ρ γ.1 f) (smul_zero _), fun y => Submodule.smul_mem _ _ (valid.sub_act γ.1 [] _ (m _))⟩
    simpa only [Homeomorph.apply_symm_apply] using move_mem_invOn_prod (X := X) γ ((mvH X γ).symm y) (s.3 n)
  null_act γ s k m y i := by
    have su {N} {γ : GeneralLinearOver K N × GeneralLinearOver K N} {s y} (m : y ∈ (zetaSite N X S' χ).supp (List.map (Tr.movePairVertex γ) s)) : X.mvMat γ⁻¹ y ∈ (zetaSite N X S' χ).supp s := fun F sh => by
      have := (Tr.isShape (R := R) X).st γ⁻¹ _ y (m (CoordSubspace.move γ.1 F.1, CoordSubspace.move γ.2 F.2) (List.forall_mem_map.2 fun v k => ⟨F, sh v k, rfl⟩))
      have e (γ : GeneralLinearOver K N) (F) : CoordSubspace.move γ⁻¹ (CoordSubspace.move γ F) = F := (Submodule.map_comp ..).symm.trans (by simp [← Matrix.mulVecLin_mul])
      simpa only [Prod.fst_inv, Prod.snd_inv, e] using! this
    rw [pair_act] at i
    rw [ρ_slice, List.map_map, List.map_congr_left (f := leviForget ∘ _) (g := (lev X (lcoef p S σ) A).act γ.1 ∘ leviForget) fun i _ => forget_act γ i, ← List.map_map]
    obtain ⟨i, j⟩ := i
    exact Submodule.smul_mem _ _ (valid.null_act _ _ _ (m _ ⟨su (γ := firstComponents γ) (y := y.1) (by rw [List.map_map] at i ⊢; exact i),
      su (γ := secondComponents γ) (y := y.2) (by rw [List.map_map] at j ⊢; exact j)⟩))

theorem isSchwartz_of_mem_leviTotalSystem_sub {r k} (m : k ∈ (corr X S' χ 𝒮 A).sub r) (a) : IsSch (invOn n S' ×ˢ invOn n' S') fun y => k (a, y) := (Tr.mem_testsOn_iff_isSch.1 m).1.comp (· a) rfl

theorem isCocycle {cL : LeviKernel n n' K R} (hc : IsLKer X S' χ cL) : (corr X S' χ 𝒮 A).IsCocycle (lev X 𝒮 A) Prod.fst leviForget (dimX K n + dimX K n') (push cL) := by
  rw [isLeviKernel_iff_isCocycle] at hc
  have ds (u) : IsDist (invOn n S' ×ˢ invOn n' S') (cL u) := hc.dist u trivial
  refine ⟨⟨forget_act, fun t _ => ⟨fun x m x' m' => funext fun a => integ_add (ds _) (isSchwartz_of_mem_leviTotalSystem_sub m a) (isSchwartz_of_mem_leviTotalSystem_sub m' a), fun r x m => funext fun a => integ_smul (ds _) (isSchwartz_of_mem_leviTotalSystem_sub m a) r⟩,
    fun γ t _ x m => funext fun a => ?_, fun s t _ _ x m => ?_, fun s t le _ x m z a i => ?_⟩, fun s t _ _ x m a _ => ?_⟩
  · have e (y) := congrFun (ρ_slice (X := X) (S' := S') (χ := χ) (𝒮 := 𝒮) (A := A) γ x y) a
    simp only [push, pair_act, e, Pi.smul_apply, lev_ρ]
    generalize t.map leviPair = u
    have d := (ds (u.map (Prod.map (Tr.movePairVertex (firstComponents γ)) (Tr.movePairVertex (secondComponents γ))))).image (O := invOn n S' ×ˢ invOn n' S') (mvH X γ) (move_mem_invOn_prod γ)
    rw [← integ_image (mvH X γ).surjective]
    simp only [Homeomorph.symm_apply_apply]
    rw [integ_smul d (isSchwartz_of_mem_leviTotalSystem_sub m _), ← integ_mul_left (μ := fun U => cL _ (mvH X γ '' U)) d.empty (isSchwartz_of_mem_leviTotalSystem_sub m _)]
    exact integ_congr (isSchwartz_of_mem_leviTotalSystem_sub m _) fun U hU _ => hc.sym _ ⟨_, ⟨firstComponents γ, rfl⟩, _, ⟨secondComponents γ, rfl⟩, rfl⟩ u U trivial hU
  · obtain ⟨s, m⟩ := Tr.mem_testsOn_iff_isSch.1 m
    rw [show push cL t x = integ (cL (t.map leviPair)) fun y a => x (a, y) from funext fun a => integ_map (ds _) s (.proj a)]
    exact integ_mem (ds _).empty s m
  · exact integ_eq_zero (isSchwartz_of_mem_leviTotalSystem_sub m a) fun U t su => hc.supp _ U trivial t (Set.disjoint_left.2 fun y u k => su u (z y (supp_mono (List.map_subset _ le) k) a i))
  · refine (ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => W) a) _ _).trans ((ArtinSoluble.Z.K.cob_map leviPair (fun u => integ (cL u) fun y => x (a, y)) t).symm.trans ?_)
    rw [← integ_cob (fun u _ => ds u) (isSchwartz_of_mem_leviTotalSystem_sub m a)]
    exact integ_eq_zero (isSchwartz_of_mem_leviTotalSystem_sub m a) fun U t _ => hc.closed _ U trivial t

end ArtinAllFields.EF.Op.Bd.Lev
