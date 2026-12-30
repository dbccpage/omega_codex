import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.DualDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
namespace OperatorDuality
open CategoryTheory Ch _root_.ArtinAllFields.Cx Lc Sh Sh.ExactFreeChains _root_.ArtinAllFields.EF.Op.DualOperator
open RankInduction₂ (Vec)
attribute [-simp] Matrix.coe_units_inv
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {L : Set (Pl K)} {v : Pl K}

theorem vec_htpy {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} (y : Vec Y j) {f g : Y ⟶ Y} (h : Homotopy f g) : y.val f = y.val g := by
  have := LinearMap.congr_fun y.cocyc
  simp only [LinearMap.comp_apply] at this
  rw [Vec.val, h.comm, dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl), prevD_eq _ (show (ComplexShape.up ℤ).Rel (j - 1) j by simp)]
  simp [y.cyc, this, Vec.val]

theorem vec_iso {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {j} (y : Vec Y' j) (e : Y ≅ Y') : ∃ z : Vec Y j, ∀ f g, f ≫ e.hom = e.hom ≫ g → z.val f = y.val g := by
  have k : (e.hom.f j).hom ((e.inv.f j).hom y.v) = y.v := congr((HomologicalComplex.Hom.f $(e.inv_hom_id) j).hom y.v)
  refine ⟨⟨(e.inv.f j).hom y.v, y.ℓ ∘ₗ (e.hom.f j).hom, ?_, ?_, (congrArg y.ℓ k).trans y.one⟩, fun f g h => ?_⟩
  · exact (congr(ModuleCat.Hom.hom $(e.inv.comm j (j + 1)) y.v)).trans ((congrArg (e.inv.f _).hom y.cyc).trans (map_zero _))
  · rw [LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← e.hom.comm, ModuleCat.hom_comp, ← LinearMap.comp_assoc, y.cocyc]; rfl
  · exact congrArg y.ℓ ((congr((HomologicalComplex.Hom.f $h j).hom ((e.inv.f j).hom y.v))).trans (congrArg (g.f j).hom k))

theorem rev_inv {A B : Matrix (Fin N) (Fin N) R} (e : B * A = 1) {k} (le : k ≤ N) :
    A.charpolyRev.coeff k * B.charpolyRev.coeff N = B.charpolyRev.coeff (N - k) := by
  nontriviality R
  have : B.charpoly = Polynomial.C (-B).det * A.charpolyRev := by
    rw [RingHom.map_det, Matrix.charpolyRev, ← Matrix.det_mul, mul_sub, mul_smul_comm, ← RingHom.mapMatrix_apply, ← map_mul, neg_mul, e, Matrix.charpoly]
    congr 1; ext1 i j; by_cases h : i = j <;> simp [h, sub_eq_neg_add, add_comm]
  simp only [← B.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [Polynomial.revAt_le le_rfl, Polynomial.revAt_le (Nat.sub_le ..), Nat.sub_sub_self le, this]
  simp [Polynomial.coeff_zero_eq_eval_zero, mul_comm]

theorem class_number (X : Side p K) (x : (Af K)ˣ) : ∃ (h : ℕ) (γ : _), ∃ u ∈ cong p K 1, x ^ (h + 1) = princ γ * X.cls u := by
  obtain ⟨T, k⟩ := X.finite_classes (isOpen_cong (p := p) (N := 1))
  choose γ u m t using fun i : ℕ => k (X.nat (Cx.diag fun _ => x ^ i))
  obtain ⟨a, b, lt, e⟩ := T.finite_toSet.exists_lt_map_eq_of_forall_mem t
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_lt lt
  replace e := congrArg X.cls e
  simp only [map_mul, X.cls_emb, cls_nat, det_diag, Fin.prod_univ_one] at e
  refine ⟨h, (γ a).det / (γ (a + h + 1)).det, _, div_mem (m a) (m (a + h + 1)), ?_⟩
  rw [map_div, map_div, div_mul_div_comm, eq_div_iff_mul_eq', ← mul_left_inj (x ^ a), mul_right_comm _ (X.cls (u a)), e]
  simp only [pow_add, mul_comm, mul_left_comm, mul_assoc]

variable (N X) in
def cen : (Af K)ˣ →* GA K N := X.nat.comp (Cx.diag.comp (Pi.constMonoidHom _ _))

theorem cen_apply (x) : cen N X x = X.nat (Cx.diag fun _ => x) := rfl

theorem cen_comm (x) (a : GA K N) : a * cen N X x = cen N X x * a := by
  rw [cen_apply, nat_diag]; refine Units.ext (Matrix.ext fun _ _ => ?_); simp [val_diag, mul_comm]

theorem cen_mem {u} (mu : u ∈ cong p K 1) : cen N X (X.cls u) ∈ cong 1 K N := by
  have k {u} (m : u ∈ cong p K 1) {t} (e : ∀ i, t i = X.cls u) (i j : Fin N) : (Cx.diag t).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
    by_cases h : i = j <;> simp [val_diag, h, e, Side.cls, entry_mem_integers_of_mem_cong (nat_mem_cong X m)]
  have n {a} (m : a ∈ cong 1 K N) : X.nat a ∈ cong 1 K N := mix_mem_cong X.P (contra_mem_cong m) m
  rw [cen_apply]; refine n ?_
  rw [mem_cong_one, ← map_inv]
  exact ⟨k mu fun _ => rfl, k (inv_mem mu) fun _ => by simp⟩

variable (lev : IsLev p L)
include lev

theorem hecke_zero (hv : v ∉ L) : (Oper.hecke X L v 0 : Oper N R X L) = 1 := Oper.injective_operator_ch <| funext fun C => Sys.hom_ext fun s n f m => by
  rw [Oper.ch_hecke_eq_hecke_sy lev hv, hecke_of lev hv C 0 m, (heckeP_comm lev hv hv 0 0 m).2, map_one]; rfl

theorem hecke_big {i} (hv : v ∉ L) (lt : N < i) : (Oper.hecke X L v i : Oper N R X L) = 0 := Oper.injective_operator_ch <| funext fun C => Sys.hom_ext fun s n f m => by
  rw [Oper.ch_hecke_eq_hecke_sy lev hv, hecke_of lev hv C i m, show heckeP v i f = (0 : R) • f by ext; simp [heckeP, heckeT, lt.not_ge], ((Sys.isCo_of _).lin _).smul _ _ m]; simp

theorem hecke_top (hv : v ∉ L) (C : X.Coef N R L) (h : ℕ) : ∃ c : R, ∀ s, ∀ f ∈ (sy C).sub s,
    (Oper.hecke X L v N ^ h).ch C ((sy C).of s f) = (sy C).of s fun a => c • f (a * cen N X ((unif v)⁻¹ ^ h)) := by
  induction h with
  | zero => exact ⟨1, by simp⟩
  | succ h ih =>
  obtain ⟨c, ih⟩ := ih
  refine ⟨c * ((-1) ^ N * Ideal.absNorm v.asIdeal ^ N.choose 2 : ℤ), fun s f m => ?_⟩
  have z : (Cx.diag fun j : Fin N => if j.1 < N then (unif v)⁻¹ else 1) = cen N X (unif v)⁻¹ := by
    rw [cen_apply, nat_diag]; refine congrArg _ (funext fun j => idele_ext fun w => ?_)
    obtain rfl | ne := eq_or_ne w v
    · simp [HeckeOperators.notMem_P X lev hv]
    · simp [HeckeOperators.evalUnits_uniformiser_of_ne ne]
  have orb (U : Subgroup (GA K N)) (x) : MulAction.orbit U (cen N X x : GA K N ⧸ U) = {(cen N X x : GA K N ⧸ U)} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, Set.forall_mem_range.2 fun u =>
      (congrArg QuotientGroup.mk (cen_comm x u.1)).trans (QuotientGroup.mk_mul_of_mem _ u.2)⟩
  have top (a) : heckeT v N f a = f (a * cen N X (unif v)⁻¹) := by
    simp only [heckeT, le_refl, if_true]; rw [z, orb, finsum_mem_singleton]
    exact HeckeOperators.apply_out (Φ := fun x => f (a * x)) (fun u k _ => by rw [← mul_assoc]; exact (HeckeOperators.sph_of lev hv m.2.1).inv u k _) _
  rw [pow_succ, map_mul, Pi.mul_apply, Module.End.mul_apply, Oper.ch_hecke_eq_hecke_sy lev hv, hecke_of lev hv C N m, ih s _ (HeckeOperators.heckeP_mem lev hv m)]
  refine congrArg _ (funext fun a => ?_)
  rw [heckeP, Pi.smul_apply, top, mul_smul c, Int.cast_smul_eq_zsmul, pow_succ, map_mul, mul_assoc]

variable [Algebra ℤ_[p] R] {δ δ' : Fin N → (Af K)ˣ →* Rˣ}

variable (X L δ) in
abbrev ord : X.Coef N R L := ⟨R, X.principalSeriesAt R L δ, ∅, nofun⟩

theorem hecke_order (hv : v ∉ L) : ∃ (h : ℕ) (c : R), Nonempty (Homotopy ((Oper.hecke X L v N ^ (h + 1) : Oper N R X L).1 (ord X L δ)) (c • 𝟙 _)) := by
  obtain ⟨h, γ, u, mu, e⟩ := class_number X (unif v)⁻¹
  obtain ⟨c, k⟩ := hecke_top lev hv (ord X L δ) (h + 1)
  obtain ⟨g, hg⟩ : ∃ g : GeneralLinearOver K N, g.val = γ.val • 1 := ⟨Units.map (algebraMap K _).toMonoidHom γ, Algebra.algebraMap_eq_smul_one _⟩
  have eg : cen N X (princ γ) = X.emb g := congrArg X.nat <| Units.ext <| Matrix.ext fun i j => by
    by_cases h : i = j <;> simp [val_diag, rat, hg, princ, h]
  have fl (x : SubspaceFlagVertex K N) : (g • x).fl = x.fl := by
    have (U : CoordSubspace K N) : CoordSubspace.move g U = U := by
      rw [CoordSubspace.move_coe, show g.val.mulVecLin = γ.val • LinearMap.id from LinearMap.ext fun _ => by simp [hg, Matrix.smul_mulVec],
        Submodule.map_smul _ _ _ γ.ne_zero, Submodule.map_id]
    exact (Set.image_congr fun U _ => this U).trans (Set.image_id' _)
  have al (s : List (SubspaceFlagVertex K N)) : X.alive ∅ (s.map (g • ·)) = X.alive ∅ s ∧ X.alive ∅ (s.map (g • ·) ++ s) = X.alive ∅ s := by
    simp only [Side.alive, Shares, List.forall_mem_append, List.forall_mem_map, fl, and_self]
  have a : (sy (ord X L δ)).IsMap (sy (ord X L δ)) id (g • ·) id := ⟨fun a x => by
      simp only [Side.sys_act, id, smul_smul, show g * a = a * g from Units.ext (by simp [hg])],
    fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun s _ f _ h => by simpa only [Side.sys_null, (al s).1, id] using h⟩
  have b : (sy (ord X L δ)).IsMap (sy (ord X L δ)) id id id := ⟨fun _ _ => rfl, a.lin, a.eqv, fun _ _ _ => id, fun s _ _ _ h => by rwa [List.map_id]⟩
  have H := a.htpy_retract b X.valid_sys (fun _ => rfl) fun s _ f m => ⟨rfl, m, fun h => by simpa only [Side.sys_null, Function.id_comp, (al s).2] using h⟩
  have cu := cen_mem (N := N) (X := X) mu
  have eq : (Oper.hecke X L v N ^ (h + 1)).ch (ord X L δ) = (c * X.wt L δ fun _ => X.cls u) •
      (sy (ord X L δ)).map (sy (ord X L δ)) id id ∘ₗ (sy (ord X L δ)).map (sy (ord X L δ)) (g • ·) id := Sys.hom_ext fun s n f m => by
    have m' : (fun a => f (X.emb g * a)) ∈ (sy (ord X L δ)).sub s := BorelIwasawa.coef_left m _
    have i := (Sys.isCo_of (sy (ord X L δ))).inv g s _ m' (BorelIwasawa.coef_left m' _)
    simp only [Side.sys_ρ, Side.sys_act, mul_inv_cancel_left] at i
    rw [k s f m, LinearMap.smul_apply, LinearMap.comp_apply, a.map_of m, b.map_of (a.sub s n f m), List.map_id]
    refine .trans (congrArg _ (funext fun a => ?_)) ((((Sys.isCo_of _).lin _).smul _ _ m').trans (congrArg _ (i.symm.trans (congrArg _ (funext fun _ => by simp)))))
    have o := m.2.1 _ (part_mem_cong_of_tame (T := Lᶜ) (fun _ a b => a (lev.wild b)) cu)
    have w := m.1 (X.emb g * a) (cen N X (X.cls u)) (fun _ => X.cls u) (fun _ _ _ => rfl) 1
    simp only [part_part, Set.inter_self, one_mul, map_one, mul_one] at o w
    rw [e, map_mul, ← mul_assoc, cen_comm _ a, eg, ← part_mul_compl L (cen N X _), ← mul_assoc, o, w, smul_smul]; rfl
  have ha := a.isHom X.valid_sys X.valid_sys
  have hb := b.isHom X.valid_sys X.valid_sys
  let D := dg (ord X L δ)
  have va (i x) := (D.val_toHom D (i := i) hb _).trans (congrArg _ (D.val_toHom D ha x))
  obtain ⟨t⟩ := D.homotopy D (a := D.toHom D (Ch.Sys.map _ _ (g • ·) id) ≫ D.toHom D (Ch.Sys.map _ _ id id)) (b := 𝟙 _) H va fun _ _ => rfl
  refine ⟨h, _, ⟨.trans (.ofEq ?_) (t.smul (c * X.wt L δ fun _ => X.cls u))⟩⟩
  rw [← Oper.toHom_chainMap, eq, ← IsDifferentialGraded.toHom_comp _ _ _ ha hb]
  exact IsDifferentialGraded.toHom_smul D D (by exact hb.comp ha) _

theorem val_order (hv : v ∉ L) {d} (y : Vec (functionChainComplex X L (X.principalSeriesAt R L δ) ∅) d) : ∃ (h : ℕ) (c : R), ∀ A B : Oper N R X L,
    y.val ((A * (Oper.hecke X L v N ^ (h + 1) * B)).on _ _) = c * y.val ((A * B).on _ _) := by
  obtain ⟨h, c, ⟨t⟩⟩ := hecke_order (X := X) (δ := δ) lev hv
  refine ⟨h, c, fun A B => ?_⟩
  rw [Oper.on, Oper.on, dif_pos (ord X L δ).supp, dif_pos (ord X L δ).supp]
  exact (vec_htpy y ((t.compLeft (B.1 (ord X L δ))).compRight (A.1 (ord X L δ)))).trans ((y.ℓ ∘ₗ ((A.1 (ord X L δ)).f d).hom).map_smul c _)

variable (nil : IsNilpotent (p : R))
include nil

theorem exists_iso (e : ∀ i, δ' i = (δ i.rev)⁻¹) : ∃ f : functionChainComplex X L (X.principalSeriesAt R L δ) ∅ ≅ functionChainComplex X L (X.principalSeriesAt R L δ') ∅,
    ∀ T : Oper N R X L, T.flip.on _ _ ≫ f.hom = f.hom ≫ T.on _ _ := by
  have t : IsCoeffTwist X L (ep p K R (1 - N)) (fn rfl (X.principalSeriesAt R L δ)) (X.principalSeriesAt R L δ') := by
    rw [fn_flagged_eq_flagged_chr, show chr p δ = (δ' · * ep p K R (1 - N)) from funext fun i => MonoidHom.ext fun a => by
      rw [show (1 - N : ℤ) = -(N - 1 : ℕ) by have := i.2; omega]; simp [chr, e, ep_apply_eq_eps_pow, mul_comm]]
    refine ⟨isClassFn_epsPow X lev nil _, fun f => ⟨fun m => ?_, BorelIwasawa.twist_mem X (isClassFn_epsPow X lev nil _)⟩⟩
    rw [← twistFun_inv_twistFun (X := X) (χ := ep p K R (1 - N)) f]
    refine BorelIwasawa.twist_mem X (by rw [ep_inv_eq_ep_neg]; exact isClassFn_epsPow X lev nil _) ?_
    rwa [show (fun i => δ' i * ep p K R (1 - N) * (ep p K R (1 - N))⁻¹) = δ' from funext fun _ => MonoidHom.ext fun _ => by simp]
  have s := sys_sys (S := L) (π := X.principalSeriesAt R L δ) (supp_empty rfl X)
  obtain ⟨F, hF, bij, k⟩ : ∃ F : (sy (ord X L δ)).Ch →ₗ[R] (sy (ord X L δ')).Ch, IsHom 0 F ∧ Function.Bijective F ∧
      ∀ (T : Oper N R X L) x, F (T.flip.ch (ord X L δ) x) = T.ch (ord X L δ') (F x) := by
    refine ⟨_, ?_, ?_, fun T => T.flip_comm (ord X L δ) (ord X L δ).supp (supp_empty rfl X) t⟩
    · exact ((t.sys ∅).isHom X.valid_sys X.valid_sys).comp (isHom_D s X.valid_sys)
    · exact (Function.bijective_iff_has_inverse.2 ⟨_, map_twistFun_inv_map_twistFun X.valid_sys (t.sys ∅) (t.symm.sys ∅),
        map_twistFun_inv_map_twistFun (χ := (ep p K R (1 - N))⁻¹) X.valid_sys (t.symm.sys ∅) (t.sys ∅)⟩).comp (bijective_D s)
  refine ⟨@asIso _ _ _ _ _ (isIso_toHom (dg (ord X L δ)) (dg (ord X L δ')) hF bij), fun T => ?_⟩
  rw [Oper.on, Oper.on, dif_pos (ord X L δ).supp, dif_pos (ord X L δ).supp, ← Oper.toHom_chainMap, ← Oper.toHom_chainMap]
  exact (IsDifferentialGraded.toHom_comp _ _ _ (T.flip.isHom_zero_operator_ch (ord X L δ)) hF).symm.trans
    ((congrArg _ (LinearMap.ext (k T))).trans (IsDifferentialGraded.toHom_comp _ _ _ hF (T.isHom_zero_operator_ch (ord X L δ'))))

theorem exists_vec (e : ∀ i, δ' i = (δ i.rev)⁻¹) {d} (y' : Vec (functionChainComplex X L (X.principalSeriesAt R L δ') ∅) d) {ι : Type} (pl : ι → Pl K) (a a' : ι × ℕ → R)
    (un : ∀ v, IsUnit (a' (v, N))) (rel : ∀ v, ∀ k ≤ N, a (v, k) * a' (v, N) = a' (v, N - k)) (big : ∀ v, ∀ k > N, a (v, k) = 0) :
    let H (w : List (ι × ℕ)) : Oper N R X L := (w.map fun a => Oper.hecke X L (pl a.1) a.2).prod
    let G (T : Oper N R X L) (t : R) : Prop := ∀ w, y'.val ((H w * T).on _ _) = (w.map a').prod * t
    G 1 1 → ∃ y : Vec (functionChainComplex X L (X.principalSeriesAt R L δ) ∅) d, ∀ T t, G T t → ∀ w, y.val ((H w * T.flip).on _ _) = (w.map a).prod * t := by
  intro H G one
  obtain ⟨f, hf⟩ := exists_iso (X := X) lev nil e
  obtain ⟨y, hy⟩ := vec_iso y' f
  have zero : y'.val ((0 : Oper N R X L).on _ _) = 0 := by rw [Oper.on, dif_pos (ord X L δ).supp]; exact map_zero y'.ℓ
  have mul {T t} (g : G T t) (v k) : G (Oper.hecke X L (pl v) k * T) (a' (v, k) * t) := fun w => by simpa [H, mul_assoc] using g (w ++ [(v, k)])
  have pow {T t} (g : G T t) (v) (h : ℕ) : G (Oper.hecke X L (pl v) N ^ h * T) (a' (v, N) ^ h * t) := by
    induction h with
    | zero => simpa using g
    | succ h ih => simpa only [pow_succ', mul_assoc] using mul ih v N
  have step {T t} (g : G T t) (v k) : G ((Oper.hecke X L (pl v) k).flip * T) (a (v, k) * t) := fun w => by
    by_cases hv : pl v ∈ L
    · have : 0 = a' (v, N) := by simpa [Oper.hecke, hv, zero] using mul one v N []
      exact (un v).mul_left_cancel (by simp [← this])
    obtain lt | le := lt_or_ge N k
    · simp [hecke_big lev hv lt, big v k lt, zero]
    obtain ⟨h, c, o⟩ := val_order lev hv y'
    have := o (H []) 1
    rw [pow one, one] at this
    simp only [List.map_nil, List.prod_nil, one_mul, mul_one] at this; subst this
    refine ((un v).pow (h + 1)).mul_left_cancel ?_
    rw [← mul_assoc (H w), ← o, pow_succ', mul_assoc, mul_assoc, ← mul_assoc (Oper.flip _), Oper.flip_hecke lev nil _ le, mul (pow g v h), ← rel v k le]; ring
  refine ⟨y, fun T t g w => ?_⟩
  have : G ((H w).flip * T) ((w.map a).prod * t) := by
    induction w with
    | nil => simpa [H] using g
    | cons b w ih => simpa [H, mul_assoc] using step ih b.1 b.2
  rw [← (H w).flip_flip lev nil, ← map_mul, hy _ _ (hf _)]
  simpa [H] using this []

theorem flip_central {T : Oper N R X L} (h : ∀ k ≤ N, (T * Oper.hecke X L v k - Oper.hecke X L v k * T).Null) (k) :
    (T.flip * Oper.hecke X L v k - Oper.hecke X L v k * T.flip).Null := by
  by_cases hv : v ∈ L
  · simpa [Oper.hecke, hv] using Oper.null_zero
  obtain lt | le := lt_or_ge N k
  · simpa [hecke_big lev hv lt] using Oper.null_zero
  have a := Oper.flip_hecke (X := X) lev nil v N.le_refl
  rw [Nat.sub_self, hecke_zero lev hv] at a
  have c := congrArg Oper.flip (Oper.flip_hecke (X := X) lev nil v le)
  have := ((h (N - k) (by omega)).flip.sandwich 1 (Oper.hecke X L v N)).add ((h N le_rfl).flip.sandwich (-Oper.hecke X L v k) (Oper.hecke X L v N))
  simp only [map_sub, map_mul, ← c, Oper.flip_flip _ lev nil, one_mul, sub_mul, mul_sub, mul_assoc, a, mul_one, neg_mul] at this
  convert this using 1; abel
end OperatorDuality

open ArtinSoluble ArtinSoluble.CA
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {R : Type} [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] [Algebra (Witt p) R] {𝔫 : Sh.Num F}

theorem OperatorMeasure.IsEig.dual {𝔷 : OperatorMeasure 𝔫} {Q : F.Lev} {δ : Fin (n + 1) → Q.H →* Rˣ} {x x' : MatRep F.G (Fin (n + 1)) R} {Θ} (h : 𝔷.IsEig (fun i => (δ i.rev)⁻¹) x' Θ)
    (hp : ¬ IsUnit (p : R)) (e : ∀ g, (x' g).charpoly = (x g⁻¹).charpoly) : 𝔷.dual.IsEig δ x Θ := by
  refine h.imp fun d => .imp_right fun h j => (h j).elim fun y' h => ?_
  have rel (g k) (le : k ≤ n + 1) : (x g).charpolyRev.coeff k * (x' g).charpolyRev.coeff (n + 1) = (x' g).charpolyRev.coeff (n + 1 - k) := by
    rw [← (x' g).reverse_charpoly, e, Matrix.reverse_charpoly]; exact OperatorDuality.rev_inv (by rw [← map_mul]; simp) le
  simp only [map_mul, map_list_prod, List.map_map] at h ⊢
  obtain ⟨y, k⟩ := OperatorDuality.exists_vec (𝔫.isLev Q 0) (Sh.isSt_st hp j).nil
    (δ := fun i => (Units.map (algebraMap R (Sh.TruncatedStageRing R j)).toMonoidHom).comp ((δ i).comp ((𝔫.lim Q).comp (Pi.constMonoidHom ℕ _))))
    (fun _ => by rfl) y' (fun v : {v : F.Prime // v.place.IsFixed ∧ v ∉ Q.primes} => 𝔫.pl v.1 0)
    (algebraMap R _ ∘ fun a => (x (Gal.frob a.1.1)).charpolyRev.coeff a.2) (algebraMap R _ ∘ fun a => (x' (Gal.frob a.1.1)).charpolyRev.coeff a.2)
    (fun v => (IsUnit.of_mul_eq_one_right _ ((rel _ _ le_rfl).trans (by simp [Polynomial.coeff_zero_eq_eval_zero]))).map _)
    (fun v k le => (map_mul ..).symm.trans (congrArg _ (rel _ k le)))
    (fun v k lt => by
      simp only [Function.comp, ← Matrix.reverse_charpoly]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.reverse_natDegree_le _).trans_lt (by simpa using lt)), map_zero])
    fun w => h w none nofun
  refine ⟨y, fun w c m => ?_⟩
  have := k _ _ (h · c m) w
  cases c
  · rwa [Option.elim_none, map_one] at this
  · exact this

end ArtinAllFields.EF.MC
