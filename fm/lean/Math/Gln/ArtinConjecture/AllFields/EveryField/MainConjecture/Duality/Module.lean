import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.OperatorDuality
open CategoryTheory Ch _root_.ArtinAllFields.Cx Lc Sh Sh.ExactFreeChains _root_.ArtinAllFields.EF.Op.DualOperator Topology
attribute [-simp] Matrix.coe_units_inv
variable {p N : ℕ} [Fact p.Prime] {K R M M' : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {X : Side p K} {L T : Set (Pl K)} {V V' : _root_.Rep.{0} R (GA K N)}

theorem isMap_val {π : Submodule R (GA K N → M)} {π' : Submodule R (GA K N → M')} (e : M →ₗ[R] M') (h : ∀ f ∈ π, e ∘ f ∈ π') :
    (X.sys (coef L (cong p K N) π) ∅).IsMap (X.sys (coef L (cong p K N) π') ∅) id id (e ∘ ·) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add e _ _, fun _ _ _ => funext fun _ => map_smul e _ _⟩
  eqv _ _ _ _ _ := rfl
  sub := fun _ _ f ⟨a, b, c, C, k, z⟩ => ⟨fun x => h _ (a x), fun u h x => congrArg e (b u h x), c.mono fun _ h x => congrArg e (h x), C, k, fun x h => by simp [z x h]⟩
  null _ _ f _ h := mem_vanish.2 fun y m => by rw [List.map_id] at m; simp [mem_vanish.1 h y m]

theorem map_inv' {Φ : OrdinaryCoefficientSystem N K R M} {Ψ : OrdinaryCoefficientSystem N K R M'} {f g} (a : Φ.IsMap Ψ id id f) (b : Ψ.IsMap Φ id id g) (e : ∀ x, g (f x) = x) :
    Function.LeftInverse (Ψ.map Φ id g) (Φ.map Ψ id f) := LinearMap.congr_fun (f := Ψ.map Φ id g ∘ₗ Φ.map Ψ id f) (g := .id) <| Sys.hom_ext fun s n x m => by
  rw [LinearMap.comp_apply, a.map_of m, b.map_of (a.sub s n x m), e]; simp

theorem eventually_nhds_one_iff_dual {P : GA K N → Prop} : (∀ᶠ x in 𝓝 1, P x) ↔ ∀ᶠ x in 𝓝 1, P (dl rfl x) := by
  have t := (continuous_groupDual (B := Af K) (Eq.refl N)).tendsto' 1 1 (map_one _)
  exact ⟨t.eventually, fun h => by simpa using t.eventually h⟩

theorem mem_id {f} : f ∈ indSub (idRel N R L) V ↔ (∀ b g, V.ρ (part L b) (f (g * b)) = f g) ∧ ∀ᶠ x in 𝓝 1, ∀ g, f (x * g) = f g :=
  ⟨fun h => ⟨fun b g => by simpa using h.1 (b, _, 1) ⟨rfl, rfl⟩ g, h.2.1⟩, fun h => ⟨fun b k g => by rw [← k.1, k.2, h.1, one_smul], h.2,
    {1}, isCompact_singleton, fun g k => (k (g⁻¹, part L g⁻¹, 1) ⟨rfl, rfl⟩ (by simp)).elim⟩⟩

variable [Algebra ℤ_[p] R] {δ δ' : Fin N → (Af K)ˣ →* Rˣ}

variable (R X T) in
def tw : GA K N →* Rˣ := (ep p K R (1 - N)).comp (X.cls.comp (part T))

theorem tw_eq (a : GA K N) : tw R X T a = ep p K R (1 - N) (X.cls (part T a)) := rfl

theorem tw_smul_mem_flagged (e : ∀ i, δ' i = (δ i.rev)⁻¹) {f} (m : f ∈ X.principalSeriesAt R T δ) : (fun a => tw R X T a • f (dl rfl a)) ∈ X.principalSeriesAt R T δ' := fun b t h a => by
  have : (fun a => f (dl rfl a)) ∈ X.principalSeriesAt R T (chr p δ) := by rw [← fn_flagged_eq_flagged_chr]; simpa using m
  have w : X.wt T δ' t = tw R X T (part T b) * X.wt T (chr p δ) t := by
    rw [BorelIwasawa.wt_apply, BorelIwasawa.wt_apply, tw_eq, part_part, Set.inter_self, cls_part, BorelIwasawa.cls_tri X h, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (1 - N : ℤ) = -(N - 1 : ℕ) by have := i.2; omega]
    simp only [e, ep_apply_eq_eps_pow, zpow_neg, zpow_natCast, chr, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, mul_inv, inv_inv, mul_assoc]
    rw [mul_left_comm _ (δ _ _), inv_mul_cancel_left]
  beta_reduce
  rw [show f (dl rfl _) = _ from this b t h a, w]
  simp only [Units.smul_def, smul_eq_mul, map_mul, Units.val_mul]; ring

variable (lev : IsLev p L) (nil : IsNilpotent (p : R))
include lev nil

variable (X T) in
theorem tw_one : ∀ᶠ x : GA K N in 𝓝 1, tw R X T x = 1 :=
  ((continuous_part T).tendsto' (1 : GA K N) 1 (map_one _)).eventually (near_one (X := X) (isClassFn_epsPow X lev nil (1 - N)))

theorem ps_mem (e : ∀ i, δ' i = (δ i.rev)⁻¹) {f : GA K N → R} (m : f ∈ indSub (psRel X T δ) (.trivial R Unit R)) :
    (fun a => tw R X T a • f (dl rfl a)) ∈ indSub (psRel X T δ') (.trivial R Unit R) := by
  have k {b t} (h : X.IsTri (part T b) t) (g) : f (g * b) = X.wt T δ t * f g := (Units.inv_mul_eq_iff_eq_mul _).1 (m.1 (b, (), _) ⟨t, h, rfl⟩ g)
  have fl := tw_smul_mem_flagged (X := X) (T := T) e (f := f) fun b t h a => by rw [k (BorelIwasawa.isTri_part X (BorelIwasawa.isTri_part X h T) T), BorelIwasawa.wt_part, BorelIwasawa.wt_part]; rfl
  have loc (g) : f g = f (part T g) := by
    simpa only [part_mul_compl, map_one, Units.val_one, one_mul] using @k (part Tᶜ g) 1 (fun _ _ _ => by simp [part_part]) (part T g)
  refine ⟨fun b ⟨t, h, w⟩ g => ?_, ?_, _, isCompact_cong (p := 1), fun g h => ?_⟩
  · rw [w]
    refine (Units.inv_mul_eq_iff_eq_mul (α := R) _).2 (Eq.trans (show tw R X T (g * b.1) • f (dl rfl (g * b.1)) = _ from ?_) (fl _ t h g))
    beta_reduce
    rw [loc, loc (dl rfl _)]; simp [tw_eq, dl_part_comm, part_part]
  · filter_upwards [eventually_nhds_one_iff_dual.1 m.2.1, tw_one X T lev nil] with x h e g
    rw [map_mul, map_mul, e, h, one_mul]
  obtain ⟨b, t, c⟩ := BorelIwasawa.iwasawa g
  exact (h (b, (), _) ⟨_, BorelIwasawa.isTri_part X (BorelIwasawa.isTri_tor X ⟨b, t⟩) T, rfl⟩ c).elim

theorem exists_ps (e : ∀ i, δ' i = (δ i.rev)⁻¹) : ∃ f : ps X T δ ≃ₗ[R] ps X T δ', ∀ b v, f ((ps X T δ).ρ (dl rfl b) v) = (tw R X T b).1 • (ps X T δ').ρ b (f v) := by
  have inv (f : GA K N → R) (a) : tw R X T a • tw R X T (dl rfl a) • f (dl rfl (dl rfl a)) = f a := by simp [tw_eq, cls_part]
  refine ⟨⟨⟨⟨fun f => ⟨_, ps_mem lev nil e f.2⟩, fun _ _ => Subtype.ext (funext fun _ => smul_add ..)⟩, fun r f => Subtype.ext (funext fun a => mul_left_comm (tw R X T a).1 r (f.1 (dl rfl a)))⟩,
    fun f => ⟨_, ps_mem (δ := δ') lev nil (fun i => by ext; simp [e]) f.2⟩, fun f => Subtype.ext (funext (inv f.1)), fun f => Subtype.ext (funext (inv f.1))⟩,
    fun b v => Subtype.ext (funext fun a => ?_)⟩
  have (f : GA K N → R) : tw R X T a • f ((dl rfl b)⁻¹ * dl rfl a) = tw R X T b • tw R X T (b⁻¹ * a) • f (dl rfl (b⁻¹ * a)) := by simp [smul_smul]
  exact this v.1

theorem exists_mod (h : IsMod T V) : ∃ (V' : _root_.Rep.{0} R (GA K N)) (f : V ≃ₗ[R] V'), IsMod T V' ∧ (∀ b v, f (V.ρ (dl rfl b) v) = (tw R X T b).1 • V'.ρ b (f v)) ∧
    ∀ φ : V ⟶ V, ∃ ψ : V' ⟶ V', ∀ v, ψ.hom (f v) = f (φ.hom v) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : Representation R (GA K N) V, ∀ b v, ρ b v = (tw R X T b)⁻¹.1 • V.ρ (dl rfl b) v :=
    ⟨⟨⟨fun b => (tw R X T b)⁻¹.1 • V.ρ (dl rfl b), by simp⟩, fun _ _ => by ext; simp [smul_smul, mul_comm]⟩, fun _ _ => rfl⟩
  refine ⟨.of ρ, .refl _ _, ⟨fun v => ?_, h.2, fun g => LinearMap.ext fun v => ?_⟩, fun b v => by simp [e, smul_smul],
    fun φ => ⟨Rep.ofHom ⟨φ.hom.toLinearMap, fun g => by ext; simp [e, Rep.hom_comm_apply]⟩, fun _ => rfl⟩⟩
  · filter_upwards [eventually_nhds_one_iff_dual.1 (h.1 v), tw_one X T lev nil] with x a b; simp [e, a, b]
  · simp [e, dl_part_comm, h.3, tw_eq, part_part]

variable (e : V ≃ₗ[R] V') (he : ∀ b v, e (V.ρ (dl rfl b) v) = (tw R X .univ b).1 • V'.ρ b (e v))
include he

theorem mem_dual (f) : f ∈ tsub X L (ep p K R (1 - N)) (fn rfl (indSub (idRel N R L) V)) ↔ e ∘ f ∈ indSub (idRel N R L) V' := by
  simp only [mem_tsub, mem_fn, mem_id, ← tw_eq]
  refine and_congr ((groupDual_surjective rfl).forall.trans (forall_congr' fun b => (groupDual_surjective rfl).forall.trans (forall_congr' fun g => ?_)))
    (eventually_nhds_one_iff_dual.trans (Filter.eventually_congr ((tw_one X L lev nil).mono fun x h => (groupDual_surjective rfl).forall.trans (forall_congr' fun g => by simp [h]))))
  rw [← e.injective.eq_iff, ← dl_part_comm, he, show tw R X .univ (part L b) = tw R X L b by simp [tw_eq], ← smul_left_cancel_iff (tw R X L g)]
  simp [Units.smul_def, smul_smul]

theorem exists_map : ∃ F : (sysOf X L (idRel N R L) V ∅).Ch →ₗ[R] (sysOf X L (idRel N R L) V' ∅).Ch, IsHom 0 F ∧ Function.Bijective F ∧
    (∀ (Z : Oper N R X L) x, F (Z.flip.ch ⟨V, indSub (idRel N R L) V, ∅, nofun⟩ x) = Z.ch ⟨V', indSub (idRel N R L) V', ∅, nofun⟩ (F x)) ∧
    ∀ s, ∀ f ∈ (sysOf X L (idRel N R L) V ∅).sub s, F (Sys.of _ s f) = Sys.of _ (s.map (vx rfl)) fun a => e ((ep p K R (1 - N) (X.cls a)).1 • f (dl rfl a)) := by
  have z : X.IsSupp L ∅ := nofun
  have t := tw_tsub X (fn rfl (indSub (idRel N R L) V)) (isClassFn_epsPow X lev nil (1 - N))
  have m := mem_dual lev nil e he
  generalize tsub X L (ep p K R (1 - N)) (fn rfl (indSub (idRel N R L) V)) = π at t m
  have s := sys_sys (S := L) (π := indSub (idRel N R L) V) (supp_empty rfl X)
  have a := isMap_val (X := X) (L := L) e.toLinearMap fun f => (m f).1
  have b := isMap_val (X := X) (L := L) (π := indSub (idRel N R L) V') e.symm.toLinearMap fun f h => (m _).2 (by simpa [Function.comp_def] using h)
  refine ⟨(X.sys (coef L (cong p K N) π) ∅).map _ id (e.toLinearMap ∘ ·) ∘ₗ
    (X.sys (coef L (cong p K N) (fn rfl (indSub (idRel N R L) V))) ∅).map _ id (tf X (ep p K R (1 - N))) ∘ₗ D rfl _ _, ?_, ?_, fun Z x => ?_, fun l f k => ?_⟩
  · exact (a.isHom X.valid_sys X.valid_sys).comp (((t.sys ∅).isHom X.valid_sys X.valid_sys).comp (isHom_D s X.valid_sys))
  · exact (Function.bijective_iff_has_inverse.2 ⟨_, map_inv' a b fun _ => by ext; simp, map_inv' b a fun _ => by ext; simp⟩).comp <|
      (Function.bijective_iff_has_inverse.2 ⟨_, map_inv' (t.sys ∅) (t.symm.sys ∅) twistFun_inv_twistFun, map_inv' (t.symm.sys ∅) (t.sys ∅) tf_tf_inv_cancel⟩).comp (bijective_D s)
  · have n := Z.isNat_operator_ch ⟨V, π, ∅, z⟩ ⟨V', indSub (idRel N R L) V', ∅, z⟩ fun f => e (f 1)
    rw [show locOp (N := N) L (fun f => e (f 1)) = (e.toLinearMap ∘ ·) by ext; simp [locOp]] at n
    rw [LinearMap.comp_apply]
    exact (congrArg _ (Z.flip_comm ⟨V, indSub (idRel N R L) V, ∅, z⟩ z (supp_empty rfl X) t x)).trans (LinearMap.congr_fun (n a a) _).symm
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, D_of s k, (t.sys ∅).map_of (mem_sub s k), a.map_of ((t.mem _).2 (mem_sub s k)), List.map_id, List.map_id]; rfl

theorem exists_chains : ∃ f : (chains X L (idRel N R L) ∅).obj V ≅ (chains X L (idRel N R L) ∅).obj V',
    (∀ Z : Oper N R X L, (Z.flip.nat (idRel N R L) ∅).app V ≫ f.hom = f.hom ≫ (Z.nat (idRel N R L) ∅).app V') ∧ ∀ (φ : V ⟶ V) (ψ : V' ⟶ V'),
      (∀ v, ψ.hom (e v) = e (φ.hom v)) → (chains X L (idRel N R L) ∅).map φ ≫ f.hom = f.hom ≫ (chains X L (idRel N R L) ∅).map ψ := by
  obtain ⟨F, hF, bij, k, o⟩ := exists_map lev nil e he
  have z : X.IsSupp L ∅ := nofun
  refine ⟨@asIso _ _ _ _ _ (isIso_toHom X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ hF bij), fun Z => ?_, fun φ ψ c => ?_⟩
  · simp only [Oper.nat, Oper.on, dif_pos z, ← Oper.toHom_chainMap]
    exact (IsDifferentialGraded.toHom_comp _ _ _ (Z.flip.isHom_zero_operator_ch ⟨V, _, ∅, z⟩) hF).symm.trans
      ((congrArg _ (LinearMap.ext (k Z))).trans (IsDifferentialGraded.toHom_comp _ _ _ hF (Z.isHom_zero_operator_ch ⟨V', _, ∅, z⟩)))
  refine (IsDifferentialGraded.toHom_comp _ _ _ (isHom_sysOf X L _ φ le_rfl) hF).symm.trans
    ((congrArg _ (Sys.hom_ext fun s n f m => ?_)).trans (IsDifferentialGraded.toHom_comp _ _ _ hF (isHom_sysOf X L _ ψ le_rfl)))
  have a := isMap_sysOf X L (idRel N R L) φ (le_refl ∅)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, a.map_of m, o _ _ (a.sub s n f m), o s f m, (isMap_sysOf X L _ ψ le_rfl).map_of]
  · simp [Function.comp_def, c]
  exact (isMap_val (X := X) (L := L) e.toLinearMap fun f => (mem_dual lev nil e he f).1).sub s n _ (((tw_tsub X _ (isClassFn_epsPow X lev nil (1 - N))).mem _).2 (comp_groupDual_mem_coef rfl m))

end ArtinAllFields.EF.MC.OperatorDuality
