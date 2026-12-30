import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Par
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function Topology
variable {p N M : ℕ} {K R R' H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {X : Side p K} {S T Q : Set (Pl K)}
  {B : Blk N M K} {v : Pl K} {b b' : GA K N} {g g' : GA K M} {t u : Fin N → (Af K)ˣ}
  [Fact p.Prime] [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ} {V : Rep.{0} R (GA K M)}

theorem IsSec.tensor {C} (s : IsSec X T B C) (W : Type) [AddCommGroup W] [Module R W] :
    ∃ E : TensorProduct R W (LocallyConstant C R) ≃ₗ[R] LocallyConstant C W, ∀ w f c, E (w ⊗ₜ f) c = f c • w := by
  obtain ⟨ι, _, b⟩ := s.basis
  obtain ⟨E, hE⟩ := b R R
  obtain ⟨F, hF⟩ := b R W
  refine ⟨E.symm.lTensor W ≪≫ₗ TensorProduct.finsuppScalarRight R R W ι ≪≫ₗ F, fun w => E.surjective.forall.2 fun x c => ?_⟩
  induction x using Finsupp.induction_linear with
  | add x y a b => simp only [map_add, TensorProduct.tmul_add, LocallyConstant.add_apply, a, b, add_smul]
  | _ => simp [TensorProduct.finsuppScalarRight_apply_tmul, hE, hF, mul_smul, Int.cast_smul_eq_zsmul]

variable (X) (fin : T.Finite)
include fin

theorem par_ps (nil : IsNilpotent (p : R)) (le : B.V ⊆ T) {δ' : Fin M → (Af K)ˣ →* Rˣ} (h : ∀ v ∈ B.V, ∀ i a, δ' i (part {v} a) = δ (B.idx v i) (part {v} a)) :
    ∃ e : (par X T δ B).obj (ps X B.V δ') ≅ ps X T δ, ∀ f a, (e.hom.hom f).1 a = (f.1 a).1 1 := by
  have fn := fin.subset le
  obtain ⟨ι, cι, hι⟩ := exists_levi X fn
  have ap (f : (par X T δ B).obj (ps X B.V δ')) {b g t} (k : B.IsTri X b g t) (a) : (f.1 a).1 g = ((X.wt T δ t)⁻¹ * nu R X B g).val * (f.1 (a * b)).1 1 := by
    rw [← ((mem_par fin le).1 f.2).eqv k a, ← inv_mul_cancel g]; rfl
  have nm {b g t u t'} (k : B.IsTri X b g t) (hb : X.IsTri b u) (hg : X.IsTri g t') (r : R) :
      ((X.wt T δ t)⁻¹ * nu R X B g).val * (X.wt T δ u * r) = X.wt B.V δ' t' * r := by
    rw [← mul_assoc, ← Units.val_mul, mul_assoc, wt_block X fn le h k hb hg, inv_mul_cancel_left]
  have mem (f : (par X T δ B).obj (ps X B.V δ')) : IsPs X T δ fun a => (f.1 a).1 1 := by
    have m := (mem_par fin le).1 f.2
    refine ⟨fun a => by rw [m.off], fun {b u} hb a => ?_, m.sm.mono fun x e a => by rw [e]⟩
    have borel₂ := ((BorelIwasawa.isTri_iff X).1 hb).1
    obtain ⟨g, t, k⟩ := exists_tri X fn (borel_le_parabolic borel₂)
    have hg := BorelIwasawa.isTri_tor X ⟨g, (mem_borel_iff_of_isTri k).1 borel₂⟩
    rw [← Units.mul_right_inj ((X.wt T δ t)⁻¹ * nu R X B g), ← ap f k, nm k hb hg, ← ((mem_ps fn).1 (f.1 a).2).eqv hg, one_mul]
  let E : (par X T δ B).obj (ps X B.V δ') →ₗ[R] ps X T δ := ⟨⟨fun f => ⟨_, (mem_ps fin).2 (mem f)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (exists_iso E ⟨(injective_iff_map_eq_zero E).2 fun f z => ?_, fun ⟨F, m⟩ => ?_⟩ fun _ _ => rfl).imp fun e k f a => by rw [k]; rfl
  · refine Subtype.ext (funext fun a => Subtype.ext (funext fun g => ?_))
    rw [← ((mem_ps fn).1 (f.1 a).2).off, ap f (hι g).2]
    exact mul_eq_zero_of_right _ (congrFun (congrArg Subtype.val z) _)
  have hF := (mem_ps fin).1 m
  have key {b g t t'} (k : B.IsTri X b g t) (hg : X.IsTri g t') (a) : ((X.wt T δ t)⁻¹ * nu R X B g).val * F (a * b) = X.wt B.V δ' t' * F a := by
    have hb := BorelIwasawa.isTri_tor X ⟨b, (mem_borel_iff_of_isTri k).2 ((BorelIwasawa.isTri_iff X).1 hg).1⟩
    rw [hF.eqv hb, nm k hb hg]
  have ins (a) : IsPs X B.V δ' fun g => nu R X B g * F (a * ι g) := by
    refine ⟨fun g => by rw [nu_part X fn, (hι g).1], fun {g t} k x => ?_, ?_⟩
    · have := key (hι g).2 (BorelIwasawa.isTri_part X k _) (a * ι x)
      rw [map_one, inv_one, one_mul, nu_part X fn, wt_part, Set.inter_self, mul_assoc] at this
      rw [map_mul, map_mul, Units.val_mul, mul_assoc, this, mul_left_comm]
    · filter_upwards [(nu_smooth X fn nil).eventually_eq 1, ((conj_nhds a).comp (cι.tendsto' 1 1 ι.map_one)).eventually hF.sm] with x e k g
      simp [← k (a * ι g), e, mul_assoc]
  refine ⟨⟨fun a => ⟨_, (mem_ps fn).2 (ins a)⟩, (mem_par fin le).2 ⟨fun a => ?_, fun {b g t} k a => ?_, hF.sm.mono fun y e a => ?_⟩⟩, ?_⟩ <;>
    refine Subtype.ext (funext fun x => ?_)
  · dsimp only; rw [← hF.off, ← hF.off (a * _)]; simp [part_part]
  · change ((X.wt T δ t)⁻¹ * nu R X B g).val * (nu R X B (g⁻¹ * x) * F (a * b * ι (g⁻¹ * x))) = nu R X B x * F (a * ι x)
    have tri : B.IsTri X (ι x⁻¹ * b * ι (g⁻¹ * x)) 1 t := by simpa [k.at_, mul_assoc] using tri_mul (tri_mul (hι x⁻¹).2 k) (hι (g⁻¹ * x)).2
    have := key (t' := 1) tri (by simp [Side.IsTri]) (a * ι x)
    simp only [map_one, Units.val_one, one_mul] at this
    rw [← this, mul_left_comm (nu R X B x).val]; simp [mul_assoc]
  · simp only [mul_assoc, e]
  · exact show nu R X B 1 * F (x * ι 1) = F x by simp

theorem par_self {B : Blk N N K} (eq : T = B.V) {V} (sm : IsSmoothRep V) (h : ∀ g, V.ρ (part B.V g) = V.ρ g) :
    ∃ e : V ≅ (par X T δ B).obj V, ∀ v a, (e.hom.hom v).1 a = V.ρ a⁻¹ v := by
  subst eq
  have o (v) : B.o v = 0 := by have := B.le v; omega
  have one : nu R X B = 1 := by simp [nu, o]
  have tri (a) : B.IsTri X (part B.V a) (part B.V a) 1 := ⟨by simp [part_part], by simp [Blk.idx, o], by simp, fun v i j _ n => by
    change (evG v (part B.V a)).val i j = (evG v (X.nat (Cx.diag 1))).val i j
    rw [map_one, map_one, map_one, evalGL_part, if_neg (by simpa [Blk.Has, o] using n)]⟩
  have mem (w : V) : IsPar X B.V B δ V fun a => V.ρ a⁻¹ w := by
    refine ⟨fun a => by rw [← map_inv, h], fun {b g t} k a => ?_, ((continuous_inv.tendsto' 1 1 inv_one).eventually (sm w)).mono fun x e a => by simp [e]⟩
    obtain ⟨rfl, e⟩ := tri_unique (tri_on k le_rfl) (tri b)
    simp [one, h, show X.wt B.V δ t = 1 by simpa [wt_part] using congrArg (X.wt B.V δ) e]
  obtain ⟨E, k⟩ : ∃ E : V →ₗ[R] (par X B.V δ B).obj V, ∀ w a, (E w).1 a = V.ρ a⁻¹ w :=
    ⟨(LinearMap.pi fun a => V.ρ a⁻¹).codRestrict _ fun w => (mem_par fin le_rfl).2 (mem w), fun _ _ => rfl⟩
  refine (exists_iso E ⟨fun x y e => by simpa [k] using congrFun (congrArg Subtype.val e) 1, fun f => ⟨f.1 1, Subtype.ext (funext fun a => ?_)⟩⟩
    fun g w => Subtype.ext (funext fun a => show _ = (E w).1 (g⁻¹ * a) by simp [k])).imp fun e h w a => by rw [h, k]
  have m := (mem_par fin le_rfl).1 f.2
  simpa [one, k, ↓h, m.off] using m.eqv (tri a⁻¹) (part B.V a)

variable (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (le : Q ⊆ T) (hB : B.V ⊆ T \ Q) (V)
include le hB

variable (δ) in
theorem exists_mul : ∃ μ : TensorProduct R (indSub (parRel X (T \ Q) δ B) V) (indSub (psRel X Q δ) (.trivial R Unit R)) →ₗ[R] indSub (parRel X T δ B) V,
    ∀ f g a, (μ (f ⊗ₜ g)).1 a = g.1 a • f.1 a := by
  have mem {f g} (hf : IsPar X (T \ Q) B δ V f) (hg : IsPs X Q δ g) : IsPar X T B δ V fun a => g a • f a := by
    refine ⟨fun a => ?_, fun {b γ t} k a => ?_, (hf.sm.and hg.sm).mono fun x e a => by rw [e.1, e.2]⟩
    · rw [← hf.off, ← hg.off, part_part, part_part, Set.inter_eq_left.2 le, Set.inter_eq_left.2 fun _ h => h.1, hf.off, hg.off]
    · rw [← hf.eqv k a, ← hg.off, map_mul, hg.eqv (tri_off k fun _ m => (hB m).2), hg.off, map_smul, smul_smul, smul_smul, wt_split X le]
      congr 1
      simp only [mul_inv, Units.val_mul, wt_part, Set.inter_self]
      linear_combination g a * (X.wt (T \ Q) δ t)⁻¹.val * (nu R X B γ).val * (X.wt Q δ t).inv_mul
  refine ⟨TensorProduct.lift (.mk₂ R (fun f g => ⟨_, (mem_par fin fun _ m => (hB m).1).2
    (mem ((mem_par (fin.subset fun _ h => h.1) hB).1 f.2) ((mem_ps (fin.subset le)).1 g.2))⟩) ?_ ?_ ?_ ?_), fun _ _ _ => rfl⟩ <;>
    refine fun _ _ _ => Subtype.ext (funext fun _ => ?_)
  exacts [smul_add .., smul_comm (α := V) .., add_smul .., mul_smul ..]

include nil sm in
theorem split : ∃ e : (par X (T \ Q) δ B).obj V ⊗ ps X Q δ ≅ (par X T δ B).obj V,
    ∀ (f : (par X (T \ Q) δ B).obj V) (g : ps X Q δ) a, (e.hom.hom (f ⊗ₜ g)).1 a = g.1 a • f.1 a := by
  have fn : (T \ Q).Finite := fin.subset fun _ h => h.1
  have lT : B.V ⊆ T := fun _ m => (hB m).1
  obtain ⟨μ, hμ⟩ := exists_mul X δ V fin le hB
  suffices Bijective μ by
    have eqv (g z) : μ (TensorProduct.map (indRho _ _ g) (indRho _ _ g) z) = indRho _ _ g (μ z) := by
      induction z with
      | zero => simp only [LinearMap.map_zero]
      | add x y a b => simp only [LinearMap.map_add, a, b]
      | tmul f h => ext; simp only [TensorProduct.map_tmul, hμ, indRho_apply]
    obtain ⟨e, k⟩ := exists_iso (V := (par X (T \ Q) δ B).obj V ⊗ ps X Q δ) (V' := (par X T δ B).obj V) μ this eqv
    exact ⟨e, fun f g a => (congrFun (congrArg Subtype.val (k _)) a).trans (hμ f g a)⟩
  obtain ⟨C, s⟩ := exists_sec (B := noBlk N K) X (fin.subset le) (Set.empty_subset _)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : TensorProduct R (indSub (parRel X (T \ Q) δ B) V) (indSub (psRel X Q δ) (.trivial R Unit R)) ≃ₗ[R]
      LocallyConstant C (indSub (parRel X (T \ Q) δ B) V), ∀ z c a, (Θ z c).1 a = (μ z).1 (mix Q (c.1, a)) := by
    obtain ⟨E, hE⟩ := s.equiv R δ nil (fun i => by
      simpa only [comp_def, part_part, Set.inter_eq_right.2 le] using (sm i).comp_continuous (continuous_part Q)) _ isSm_trivial_rep
    obtain ⟨F, hF⟩ := s.tensor (R := R) (indSub (parRel X (T \ Q) δ B) V)
    refine ⟨(psEquiv X Q δ ≪≫ₗ E).lTensor _ ≪≫ₗ F, fun z c a => ?_⟩
    induction z with
    | zero => rw [LinearEquiv.map_zero, μ.map_zero]; rfl
    | add x y a b => rw [LinearEquiv.map_add, μ.map_add]; exact congrArg₂ (· + ·) a b
    | tmul f g =>
      have hf := ((mem_par fn hB).1 f.2).off
      have hg := ((mem_ps (fin.subset le)).1 g.2).off
      rw [hμ, ← hf, ← hg, show part Q (mix Q (c.1, a)) = part Q c.1 from ga_ext (by simp +contextual),
        show part (T \ Q) (mix Q (c.1, a)) = part (T \ Q) a from ga_ext (by simp +contextual), hf, hg, LinearEquiv.trans_apply,
        LinearEquiv.lTensor_tmul, hF, LinearEquiv.trans_apply, hE]; rfl
  refine ⟨fun x y e => Θ.injective (by ext; rw [hΘ, hΘ, e]), fun F => ?_⟩
  have m := (mem_par fin lT).1 F.2
  have near (A : Set (Pl K)) := ((continuous_part A).tendsto' (1 : GA K N) 1 (map_one _)).eventually m.sm
  have mem (c) : IsPar X (T \ Q) B δ V fun a => F.1 (mix Q (c, a)) := by
    refine ⟨fun a => ?_, fun k a => ?_, (near Qᶜ).mono fun x e a => .trans (congrArg F.1 (ga_ext fun v => ?_)) (e _)⟩
    · exact (m.off _).symm.trans ((congrArg F.1 (ga_ext (by simp +contextual))).trans (m.off _))
    · simpa only [wt_part, mix_eq, map_mul, mul_assoc, Set.diff_eq] using m.eqv (tri_on (T := Qᶜ) k fun _ m => (hB m).2) (mix Q (c, a))
    · by_cases h : v ∈ Q <;> simp [h]
  have lc : IsLocallyConstant fun c => (⟨_, (mem_par fn hB).2 (mem c)⟩ : indSub (parRel X (T \ Q) δ B) V) := Cx.Ind.lc_of_smooth <|
    (near Q).mono fun x e c => Subtype.ext (funext fun a => .trans (congrArg F.1 (ga_ext fun v => by by_cases h : v ∈ Q <;> simp [h])) (e _))
  obtain ⟨z, e⟩ := Θ.surjective ⟨_, lc.comp_continuous continuous_subtype_val⟩
  refine ⟨z, Subtype.ext (funext fun a => ?_)⟩
  obtain ⟨b, hb, c⟩ := s.meets a
  obtain ⟨g, t, k⟩ := exists_tri X (b := part Q b) (fin.subset lT) fun v i j l => hb v (lab_lt_lab_iff.2 ⟨(lab_lt_lab_iff.1 l).1, (·.1.1)⟩)
  rw [← m.eqv k, ← ((mem_par fin lT).1 (μ z).2).eqv k, show a * part Q b = mix Q (a * b, a) from ga_ext (by simp), ← hΘ z ⟨_, c⟩, e]; rfl

end ArtinAllFields.EF.Sh.Par
