import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ExactFunctorDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.FreeComplex
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical Pointwise
namespace ArtinAllFields.EF.Sh.ExactFreeChains
open CategoryTheory MonoidalCategory Function Topology Ch _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K R H W W' : Type} [Group H] [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  (X : Side p K) {S T : Set (Pl K)} {A : Set (Pos K)} {𝔅 : Set (GA K N × H × R)} {V V' : Rep.{0} R H}

theorem flat_quot [Module.Flat R W] (P : Submodule R W) (h : ∀ f ∈ P, ∃ θ : W →ₗ[R] W, θ f = f ∧ ∀ x, θ x ∈ P) : Module.Flat R (W ⧸ P) := by
  refine .of_forall_isTrivialRelation fun {l r x} e => ?_
  obtain ⟨x, rfl⟩ := P.mkQ_surjective.comp_left x
  simp only [Function.comp_apply, ← map_smul, ← map_sum] at e
  obtain ⟨θ, fix, m⟩ := h _ ((Submodule.Quotient.mk_eq_zero P).1 e)
  obtain ⟨k, a, y, h₁, h₂⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := r) (x := fun i => x i - θ (x i))
    (by simpa [smul_sub, sub_eq_zero] using fix.symm)
  refine ⟨k, a, P.mkQ ∘ y, fun i => ?_, h₂⟩
  simp only [Function.comp_apply, ← map_smul, ← map_sum, ← h₁]
  exact (Submodule.Quotient.eq P).2 (by simp [m])

theorem cut_mem (un : ∀ b ∈ 𝔅, IsUnit b.2.2) {f g} (m : f ∈ coef S (cong p K N) (indSub 𝔅 V)) (m' : g ∈ coef S (cong p K N) (indSub 𝔅 V')) :
    (fun a => if g a = 0 then 0 else f a) ∈ coef S (cong p K N) (indSub 𝔅 V) := by
  have one {f g} (m : f ∈ indSub 𝔅 V) (m' : g ∈ indSub 𝔅 V') : (fun a => if g a = 0 then 0 else f a) ∈ indSub 𝔅 V := by
    obtain ⟨a, c, C, k, e⟩ := m
    refine ⟨fun b h x => ?_, (c.and m'.2.1).mono fun _ h _ => by simp [h.1, h.2], C, k, fun x h => by simp [e x h]⟩
    have : g (x * b.1) = 0 ↔ g x = 0 := by rw [← m'.1 b h x, (un b h).smul_eq_zero, map_eq_zero_iff _ (V'.ρ.apply_bijective _).1]
    by_cases z : g x = 0 <;> simp [this, z, a b h]
  obtain ⟨a, b, c, C, k, e⟩ := m
  exact ⟨fun x => one (a x) (m'.1 x), fun u h _ => by simp [b u h, m'.2.1 u h], (c.and m'.2.2.1).mono fun _ h _ => by simp [h.1, h.2], C, k, fun x h => by simp [e x h]⟩

variable (p V) in
theorem exists_lattices (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) : ∃ E : (GA K N ⧸ Tr.off S (cong p K N) →₀ indSub 𝔅 V) ≃ₗ[R] coef S (cong p K N) (indSub 𝔅 V),
    ∀ z a, (E z).1 a = (z a).1 a := by
  have lv := isLv_congruence_group (p := p) (K := K) (N := N)
  have cg (u : indSub 𝔅 V) {a b} (e : part S a = part S b) : u.1 a = u.1 b := by
    have k (a) : u.1 a = u.1 (part S a) := by simpa [part_mul_compl] using u.2.1 _ (off a) (part S a)
    rw [k a, e, ← k]
  have mk {a b : GA K N} (e : part Sᶜ a = part Sᶜ b) : (a : GA K N ⧸ Tr.off S (cong p K N)) = b := QuotientGroup.eq.2 (by simp [Tr.mem_off, e])
  let G : (GA K N ⧸ Tr.off S (cong p K N) →₀ indSub 𝔅 V) →ₗ[R] GA K N → V := ⟨⟨fun z a => (z a).1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hG (z a) : G z a = (z a).1 a := rfl
  clear_value G
  have mem (z) : G z ∈ coef S (cong p K N) (indSub 𝔅 V) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add _ _ a b => simpa using add_mem a b
    | single l u =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective l
    have base (u : indSub 𝔅 V) : (fun a => if a ∈ Tr.off S (cong p K N) then u.1 a else 0) ∈ coef S (cong p K N) (indSub 𝔅 V) := by
      refine ⟨fun x => ?_, fun k hk a => if_congr ?_ (cg u (by simp [part_part])) rfl, ?_, _, lv.isCompact, fun a n => if_neg n⟩
      · simp only [mul_mem_cancel_right (Tr.part_mem_off subset_rfl)]
        split_ifs
        exacts [by convert left_mem u.2 x⁻¹ using 2; exact cg u (by simp [part_part]), Submodule.zero_mem _]
      · simp [Tr.mem_off, part_part, mul_mem_cancel_right (lv.part Sᶜ k hk)]
      · filter_upwards [(Tr.isOpen_off (S := S) lv).mem_nhds (one_mem _), u.2.2.1] with x hx e a
        simp [Subgroup.mul_mem_cancel_left _ hx, e]
    convert BorelIwasawa.coef_left (base (indRho 𝔅 V x⁻¹ u)) x⁻¹ using 2 with a
    by_cases n : x⁻¹ * a ∈ Tr.off S (cong p K N) <;> simp [hG, Finsupp.single_apply, QuotientGroup.eq, n]
  refine ⟨.ofBijective (G.codRestrict _ mem) ⟨fun z z' e => ?_, fun ⟨f, m⟩ => ?_⟩, hG⟩
  · ext l a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective l
    have e : G z (mix S (a, x)) = G z' (mix S (a, x)) := congr($(e).1 _)
    rwa [hG, hG, mk (b := x) (by simp), cg _ (b := a) (by simp), cg (z' _) (b := a) (by simp)] at e
  obtain ⟨ι, _, o, r⟩ := Tr.exists_reps lv m
  refine ⟨.ofSupportFinite (fun l => ⟨_, m.1 (part Sᶜ l.out)⟩) ((Set.finite_range fun i => QuotientGroup.mk (o i)).subset fun l n => ?_),
    Subtype.ext (funext fun a => (hG _ a).trans ?_)⟩
  · obtain ⟨a, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact (r.cover _ n).imp fun i h => (QuotientGroup.eq.2 h).trans ((mk (by simp [part_part])).trans l.out_eq')
  · obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (Tr.off S (cong p K N)) a
    simp only [Finsupp.ofSupportFinite_coe, e]
    rw [← m.2.1 _ (Tr.mem_off.1 u.2) a]
    exact congrArg f (by rw [Tr.eq_iff S]; simp [part_part])

theorem val_chMap (φ : V ⟶ V') (i x) : IsDifferentialGraded.val _ i (((chMap X S 𝔅 φ (le_refl A)).f i).hom x) = (sysOf X S 𝔅 V A).map (sysOf X S 𝔅 V' A) id (φ.hom ∘ ·) (IsDifferentialGraded.val _ i x) :=
  IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S 𝔅 φ le_rfl) x

instance : (chains X S 𝔅 A).Linear R where
  map_smul {V V'} f r := by
    have k := fun f : V ⟶ V' => isMap_sysOf X S 𝔅 f (le_refl A)
    refine .trans (congrArg (IsDifferentialGraded.toHom _ _) (Sys.hom_ext fun s n a m => ?_)) (IsDifferentialGraded.toHom_smul _ _ (isHom_sysOf X S 𝔅 f le_rfl) r)
    rw [(k (r • f)).map_of m, LinearMap.smul_apply, (k f).map_of m]
    exact ((Sys.isCo_of _).lin _).smul r _ ((k f).sub s n a m)

theorem nonpos (π : Submodule R (GA K N → W)) (i) (h : i > 0) : Subsingleton ((functionChainComplex X S π A).X i) := subsingleton_of_forall_eq 0 fun x =>
  Subtype.ext ((X.valid_sys.isDifferentialGraded₂.neg (-i) (by omega)).le x.2)

section
variable (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (un : ∀ b ∈ 𝔅, IsUnit b.2.2)
include off un

theorem free_chains [st : IsSt p R] (fr : Module.Free R (indSub 𝔅 V)) (i) : Module.Free R ((functionChainComplex X S (indSub 𝔅 V) A).X i) := by
  obtain ⟨_, _, -⟩ := st
  obtain ⟨E, -⟩ := exists_lattices p V off
  have := Module.Free.of_equiv E
  have v : (sysOf X S 𝔅 V A).Valid := X.valid_sys
  have : Module.Projective R (sysOf X S 𝔅 V A).Ch := v.projective fun s _ => by
    have := flat_quot ((vanish R V (X.alive A s)).comap (coef S (cong p K N) (indSub 𝔅 V)).subtype) fun g n =>
      ⟨⟨⟨fun f => ⟨_, cut_mem un f.2 g.2⟩, fun _ _ => by ext; simp [ite_add_ite]⟩, fun _ _ => by ext; simp⟩,
        Subtype.ext (funext fun _ => ite_eq_right_iff.2 Eq.symm), fun f a m => if_pos (n a m)⟩
    have : Module.Flat R ((sysOf X S 𝔅 V A).Stalk s) := this
    have : Module.Free R ((sysOf X S 𝔅 V A).Stalk s) := by apply Top.HomotopyCayleyHamilton.free_of_flat
    infer_instance
  have : Module.Flat R (v.isDifferentialGraded₂.term i) := .of_retract (v.isDifferentialGraded₂.term i).subtype ((v.isDifferentialGraded₂.part (-i)).codRestrict _ (v.isDifferentialGraded₂.part_mem _))
    (LinearMap.ext fun x => Subtype.ext (v.isDifferentialGraded₂.part_self x.2))
  show Module.Free R (v.isDifferentialGraded₂.term i)
  apply Top.HomotopyCayleyHamilton.free_of_flat

theorem exact_chains {U} (f : U ⟶ V) (g : V ⟶ V') (z : ∀ x, g.hom (f.hom x) = 0) (ex : Exact (indMap 𝔅 f) (indMap 𝔅 g)) (i) :
    Exact ((chMap X S 𝔅 f (le_refl A)).f i).hom ((chMap X S 𝔅 g (le_refl A)).f i).hom := by
  have lift (F : coef S (cong p K N) (indSub 𝔅 V)) (h : ∀ a, g.hom (F.1 a) = 0) : ∃ G ∈ coef S (cong p K N) (indSub 𝔅 U), f.hom ∘ G = F.1 := by
    choose E e using fun V => exists_lattices p V off
    obtain ⟨y, rfl⟩ := (E V).surjective F
    have : y.mapRange (indMap 𝔅 g) (map_zero _) = 0 := (E V').map_eq_zero_iff.1 (by ext a; simpa [e] using h a)
    obtain ⟨x, rfl⟩ : y ∈ Set.range (Finsupp.mapRange (indMap 𝔅 f) (map_zero _)) := by
      rw [Finsupp.range_mapRange]; exact fun l => (ex _).1 congr($this l)
    exact ⟨_, (E U x).2, by ext; simp [e]⟩
  have le : LinearMap.ker ((sysOf X S 𝔅 V A).map (sysOf X S 𝔅 V' A) id (g.hom ∘ ·)) ≤ LinearMap.range ((sysOf X S 𝔅 U A).map (sysOf X S 𝔅 V A) id (f.hom ∘ ·)) := by
    rw [(isMap_sysOf X S 𝔅 g le_rfl).ker X.valid_sys X.valid_sys, Submodule.span_le]
    rintro _ ⟨s, F, m, n, rfl⟩
    have c := cut_mem un m ((isMap_sysOf X S 𝔅 g (le_refl A)).sub [default] (by simp) F m)
    obtain ⟨G, mG, e⟩ := lift ⟨_, sub_mem m c⟩ fun a => by by_cases h : g.hom (F a) = 0 <;> simp [h]
    refine ⟨Sys.of _ s G, ?_⟩
    rw [(isMap_sysOf X S 𝔅 f le_rfl).map_of mG, e, List.map_id]
    exact (((sysOf X S 𝔅 V A).isCo_of.lin s).lm.map_sub ⟨_, m⟩ ⟨_, c⟩).trans (sub_eq_self.2 (Sys.of_null fun a h => if_pos (n a h)))
  refine fun y => ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, e⟩ := le ((val_chMap X g i y).symm.trans (by rw [h, map_zero]) : _ = (0 : (sysOf X S 𝔅 V' A).Ch))
    have k (V) : IsDifferentialGraded R (sysOf X S 𝔅 V A).Ch := X.valid_sys.isDifferentialGraded₂
    refine ⟨⟨_, (k U).part_mem (-i) x⟩, (k V).val_injective ((val_chMap X f i _).trans (((isHom_sysOf X S 𝔅 f le_rfl).deg.map_part (k U) (k V) _ x).trans ?_))⟩
    rw [e, add_zero, (k V).part_self ((k V).val_mem y)]
  · rintro ⟨x, rfl⟩
    have := (chains X S 𝔅 A).map_comp f g
    rw [show f ≫ g = 0 by ext x; exact z x, Functor.map_zero] at this
    exact congr(($(this.symm).f i).hom x)
end

theorem isEx [IsSt p R] {𝔅 : Set (GA K N × GA K M × R)} (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (un : ∀ b ∈ 𝔅, IsUnit b.2.2) (fr : ∀ V, IsMod T V → Module.Free R (indSub 𝔅 V))
    (ex : ∀ {U V W : Rep.{0} R (GA K M)} (f : U ⟶ V) (g : V ⟶ W), IsAt T U → IsAt T V → IsAt T W → Exact f.hom g.hom → Exact (indMap 𝔅 f) (indMap 𝔅 g)) :
    IsEx T (chains X S 𝔅 A) :=
  ⟨inferInstance, fun _ => nonpos X _, fun V m => free_chains X off un (fr V m), fun f g a b c e => exact_chains X off un f g e.apply_apply_eq_zero (ex f g a b c e)⟩

theorem exists_id {V : Rep.{0} R (GA K N)} (h : IsAt S V) : ∃ E : V ≃ₗ[R] indSub (idRel N R S) V, ∀ v g, (E v).1 g = V.ρ g⁻¹ v := by
  have mem (v : V) : (fun g => V.ρ g⁻¹ v) ∈ indSub (idRel N R S) V := by
    refine ⟨fun b m g => by simp [← m.1, m.2, h.2], (h.1 v).mono fun x e g => ?_, {1}, isCompact_singleton,
      fun g n => (n (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ (mul_inv_cancel g)).elim⟩
    nth_rw 1 [← e]; simp
  refine ⟨⟨(LinearMap.pi fun g => V.ρ g⁻¹).codRestrict _ mem, fun f => f.1 1, fun v => show V.ρ 1⁻¹ v = v by simp,
    fun f => Subtype.ext (funext fun g => show V.ρ g⁻¹ (f.1 1) = _ from ?_)⟩, fun _ _ => rfl⟩
  rw [← f.2.1 (g, part S g, 1) ⟨rfl, rfl⟩ 1]; simp [h.2]

theorem off_id (b) : (part Sᶜ b, 1, 1) ∈ idRel N R S := by simp [idRel, part_part]

theorem isEx_id [IsSt p R] : IsEx S (chains X S (idRel N R S) A) := by
  choose E e using @exists_id N K R _ _ _ S
  refine isEx X off_id (fun b m => m.2 ▸ isUnit_one) (fun V m => have := m.2; .of_equiv (E ⟨m.1, m.3⟩)) fun f g a b c ex => ?_
  refine Exact.of_ladder_linearEquiv_of_exact (f₁₂ := f.hom.toLinearMap) (f₂₃ := g.hom.toLinearMap) (g₁₂ := (indMap _ f).toLinearMap) (g₂₃ := (indMap _ g).toLinearMap)
    (e₁ := E a) (e₂ := E b) (e₃ := E c) ?_ ?_ ex <;> ext <;> simp [e, Rep.hom_comm_apply]

variable [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ)

theorem off_ps (b) : (part Sᶜ b, 1, 1) ∈ psRel X S δ := ⟨1, by simp [Side.IsTri, part_part], by simp⟩

theorem off_par (B : Blk N M K) (b) : (part Sᶜ b, 1, 1) ∈ parRel X S δ B :=
  ⟨1, ⟨by simp, by simp [part_part, Matrix.one_apply, Blk.idx, Fin.val_inj], by simp, by simp [part_part]⟩, by simp⟩
end ArtinAllFields.EF.Sh.ExactFreeChains
