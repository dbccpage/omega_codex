import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FrameVariables
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Characters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedFrameDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRoots
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ ι : Type} [CommRing W] [CommRing A] [CommRing B]
  [IsScal p W] {𝔣 : RankInduction₂.Frame W n S}

theorem exists_ringHom_limO [IsCNL A] [IsCNL B] (f : A →+* B) [IsLocalHom f] : ∃ g : OO A →+* OO B, ∀ a, g (ultraLimitHom A a) = ultraLimitHom B fun i => f (a i) :=
  ⟨UltraRing.map (UltraRing.map f), fun _ => rfl⟩

theorem lim_red [IsCNL A] (a) : Sh.lim A (Sh.red A a) = ultraLimitHom A a := RingHom.liftOfSurjective_comp_apply ..

theorem lim_const [IsCNL A] (a : A) : Sh.lim A (algebraMap A _ a) = Fr.const A a := lim_red fun _ => a

theorem map_poly (y : Datum N A S) (f : A →+* B) (v x) : f ((y.poly v).eval x) = ∑ j, f (y.η v j) * f x ^ j.1 := by simp [Datum.poly, Polynomial.eval_finsetSum]

theorem local_equiv (e : A ≃+* B) : IsLocalHom e.toRingHom := ⟨fun a u => .of_map e a u⟩

variable (𝔣) in
structure IsSub (e : MvPowerSeries (Fin 𝔣.r) A ≃+* B) (s : MvPowerSeries (Fin 𝔣.r) A →+* B) : Prop where
  c : ∀ w, e (.C w) = s (.C w)
  off : ∀ k, (∀ v i, 𝔣.var k ≠ .a v i) → e (.X k) = s (.X k)
  q : ∀ v, (qOf fun i => s (.X (ka 𝔣 (v, i)))) = rt fun i => 1 + e (.X (ka 𝔣 (v, i)))

theorem coeff_rt_mem_maximalIdeal [IsLocalRing B] {x : Fin (n + 1) → B} (m : ∀ i, x i ∈ maximalIdeal B) (i : Fin (n + 1)) : (rt fun i => 1 + x i).coeff i ∈ maximalIdeal B := by
  simp only [← residue_eq_zero_iff] at m ⊢
  rw [← Polynomial.coeff_map, map_rootPolynomial]; simp [rt, m, i.2.ne]

theorem IsSub.spec [IsScal p A] [IsCNL B] {e : MvPowerSeries (Fin 𝔣.r) A ≃+* B} {s} (h : IsSub 𝔣 e s) : IsLocalHom s ∧ s.Finite ∧ s.Flat := by
  have m {a} (m : a ∈ maximalIdeal _) : e a ∈ maximalIdeal B := fun u => m (.of_map e a u)
  have le : maximalIdeal _ ≤ (maximalIdeal B).comap s := ps_le (fun w k => show s _ ∈ maximalIdeal B from h.c w ▸ m (map_nonunit _ _ k)) fun k => by
    obtain ⟨x, rfl⟩ | o := mem_range_ka_or_var_ne 𝔣 k
    · have := coeff_rt_mem_maximalIdeal (fun i => m (X_mem (ka 𝔣 (x.1, i)))) x.2
      rwa [← h.q, coeff_qOf] at this
    · exact show s _ ∈ maximalIdeal B from h.off k o ▸ m (X_mem k)
  have l : IsLocalHom s := ⟨fun _ u => by_contra fun k => le k u⟩
  refine ⟨l, finite_flat e s (e.surjective.forall.2 fun f => ?_) fun P pr le => (Ideal.comap_le_comap_iff_of_surjective e e.surjective ..).1 ((le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)).trans (ps_le (fun w k => ?_) fun k => ?_))⟩
  · exact (ps_dec f).elim fun c k => ⟨.C c, by rw [← h.c, ← map_sub]; exact m (k _ X_mem)⟩
  · exact show e _ ∈ P from (h.c w).symm ▸ le (map_nonunit _ _ k)
  obtain ⟨x, rfl⟩ | o := mem_range_ka_or_var_ne 𝔣 k
  · simpa using root_mem (h.q x.1) pr (fun _ => le (X_mem _)) x.2
  · exact show e _ ∈ P from (h.off k o).symm ▸ le (X_mem k)

variable (𝔣) in
theorem nonempty_selfNumbering [Algebra ℤ_[p] W] (dp : S.IsDeep) : Nonempty (Purity₃.NumberedSplittingAlgebra 𝔣) := by
  obtain ⟨Λ, _, _, _, _, _, ⟨e⟩⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : Algebra W Λ) (_ : Algebra ℤ_[p] Λ), IsLocalHom (algebraMap W Λ) ∧ Nonempty (𝔣.Λ ≃ₐ[W] Λ) :=
    ⟨𝔣.Λ, inferInstance, inferInstance, inferInstance, inferInstance, local_C, ⟨.refl⟩⟩
  have m (k) : e (.X k) ∈ maximalIdeal Λ := fun u => X_mem k (.of_map e _ u)
  have no {k} (o : ∀ v i, 𝔣.var k ≠ .a v i) : ¬ ∃ x, ka 𝔣 x = k := by rintro ⟨x, rfl⟩; exact o _ _ (var_aIndex ..)
  obtain ⟨s, l, c, x, -⟩ := ps_ex (algebraMap W Λ) (extend (ka 𝔣) (fun x => (rt fun i => 1 + e (.X (ka 𝔣 (x.1, i)))).coeff x.2) fun k => e (.X k)) fun k => by
    obtain ⟨x, rfl⟩ | o := mem_range_ka_or_var_ne 𝔣 k
    · rw [(ka_injective₂ 𝔣).extend_apply]; exact coeff_rt_mem_maximalIdeal (fun _ => m _) _
    · rw [extend_apply' _ _ _ (no o)]; exact m k
  have h : IsSub 𝔣 e.toRingEquiv s := ⟨fun w => (e.commutes w).trans (c w).symm, fun k o => by rw [x, extend_apply' _ _ _ (no o)]; rfl,
    fun v => by simp only [x, (ka_injective₂ 𝔣).extend_apply]; exact qOf_coeff (isMonicOfDegree_rt _)⟩
  choose δ sm w g using fun i => exists_chr dp (p_of (algebraMap W Λ)) ((𝔣.y.map s).δ i) (fun a => by simpa only [map_sub, map_one] using! map_nonunit s _ (𝔣.small.δ i a))
    (fun v b => bif b then ((𝔣.y.map s).poly v).eval (e (.X (ka 𝔣 (v, i)))) else e (.X (ka 𝔣 (v, i)))) fun v b => by
      cases b
      · exact m _
      · rw [cond_true, ← RingHom.id_apply (Polynomial.eval _ _), map_poly]
        exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (map_nonunit s _ (𝔣.small.η v j))
  have φ (i) (v : Tame S) : (δ i v.φ).1 = 1 + e (.X (ka 𝔣 (v, i))) := g i v false
  obtain ⟨oo, ho⟩ := exists_ringHom_limO s
  let _ := s.toAlgebra
  have : IsScalarTower W 𝔣.Λ Λ := .of_algebraMap_eq fun w => (c w).symm
  have : Module.Finite 𝔣.Λ Λ := h.spec.2.1
  have : Module.Flat 𝔣.Λ Λ := h.spec.2.2
  have : Module.Free 𝔣.Λ Λ := Module.free_of_flat_of_isLocalRing
  exact ⟨{
    Λ, oo
    y := { 𝔣.y.map s with δ }
    small := ⟨sm, fun v i => map_nonunit s _ (𝔣.small.η v i)⟩
    nb := ⟨fun v => (y_s 𝔣 s v).trans (by simp only [h.q, sP_rt_eq_esym, φ]; rfl), fun v i => (g i v true).trans (by simp only [φ, add_sub_cancel_left]; rfl)⟩
    same := ⟨w, rfl, rfl⟩
    disc := ⟨e, fun k => ⟨fun v i k => by simp only [φ, add_sub_cancel_left, var_inj 𝔣 (k.trans (var_aIndex 𝔣 (v, i)).symm)], h.off k⟩⟩
    st j := ⟨Ideal.quotientMap _ s ((Ideal.pow_right_mono (map_nonunit s) _).trans (Ideal.le_comap_pow ..)), fun _ => rfl⟩
    ultrapowerMap_lim := (Sh.red_surjective _).forall.2 fun a => by rw [lim_red, ho, ← lim_red]; rfl }⟩

end NumberedRoots
namespace Purity₃.NumberedSplittingAlgebra
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr NumberedRoots
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W B : Type} [CommRing W] [CommRing B] [IsScal p W] {𝔣 : RankInduction₂.Frame W n S} (ν : NumberedSplittingAlgebra 𝔣)

theorem oo_limO_eq_limO_algebraMap (a) : ν.oo (ultraLimitHom _ a) = ultraLimitHom _ fun i => algebraMap 𝔣.Λ ν.Λ (a i) := by
  rw [← lim_red, ← lim_red, ν.ultrapowerMap_lim]; exact congrArg _ (funext fun i => (ν.st i.1).commutes (a i))

theorem oo_const_eq_const_algebraMap (a) : ν.oo (Fr.const _ a) = Fr.const _ (algebraMap 𝔣.Λ ν.Λ a) := ν.oo_limO_eq_limO_algebraMap _

theorem δ_wild {a} (h : wildProjection S a = a) (i) : (ν.y.δ i a).1 = algebraMap 𝔣.Λ _ (𝔣.y.δ i a) := by rw [← h]; exact congrArg Units.val (ν.same.δ i a)

theorem δ_tors (dp : S.IsDeep) (i) {a} (h : IsOfFinOrder a) : ν.y.δ i a = 1 := Units.ext (by simp [ν.δ_wild (torsion_wildProjection_of_isOfFinOrder dp h), 𝔣.tors i a h])

theorem η_eq (v i) : ν.y.η v i = algebraMap 𝔣.Λ _ (𝔣.y.η v i) := congr($(ν.same.η) v i)

theorem exists_discs : ∃ (e₀ : MvPowerSeries (Fin 𝔣.r) (OO W) ≃+* OO 𝔣.Λ) (e : MvPowerSeries (Fin 𝔣.r) (OO W) ≃+* OO ν.Λ),
    (∀ c, e₀ (.C (ultraLimitHom W c)) = ultraLimitHom _ fun i => .C (c i)) ∧ (∀ k, e₀ (.X k) = Fr.const _ (.X k)) ∧
    (∀ v i, 1 + e (.X (ka 𝔣 (v, i))) = Fr.const _ (ν.y.δ i v.φ).1) ∧ IsSub 𝔣 e (ν.oo.comp e₀.toRingHom) := by
  obtain ⟨e₀, c, x⟩ : ∃ e₀ : MvPowerSeries (Fin 𝔣.r) (OO W) ≃+* OO 𝔣.Λ, (∀ c, e₀ (.C (ultraLimitHom W c)) = ultraLimitHom _ fun i => .C (c i)) ∧ ∀ k, e₀ (.X k) = Fr.const _ (.X k) := by
    obtain ⟨a, c, x⟩ := exists_ser W (Fin 𝔣.r)
    obtain ⟨b, y⟩ := Ser.exists_equiv (O := OO W) (σ := Fin 𝔣.r)
    exact ⟨(a.trans b.toRingEquiv).symm, fun w => (RingEquiv.symm_apply_eq _).2 ((congrArg b (c w)).trans (b.commutes _)).symm,
      fun k => (RingEquiv.symm_apply_eq _).2 ((congrArg b (x k)).trans (y k)).symm⟩
  obtain ⟨d, hd⟩ := ν.disc
  obtain ⟨e, he⟩ : ∃ e : OO 𝔣.Λ ≃+* OO ν.Λ, ∀ a, e (ultraLimitHom _ a) = ultraLimitHom _ fun i => d (a i) := by
    have := @local_equiv
    obtain ⟨f, a⟩ := exists_ringHom_limO d.toRingEquiv.toRingHom
    obtain ⟨g, b⟩ := exists_ringHom_limO d.toRingEquiv.symm.toRingHom
    refine ⟨.ofRingHom f g ?_ ?_, a⟩ <;> refine RingHom.ext (Sh.Tot.ultralimit_surjective.forall.2 fun _ => ?_) <;>
      simp only [RingHom.comp_apply, a, b, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply, RingHom.id_apply]
  have X (k) : e₀.trans e (.X k) = Fr.const _ (d (.X k)) := (congrArg e (x k)).trans (he _)
  have Y (k) : ν.oo.comp e₀.toRingHom (.X k) = Fr.const _ (algebraMap 𝔣.Λ ν.Λ (.X k)) := (congrArg ν.oo (x k)).trans (ν.oo_const_eq_const_algebraMap _)
  have φ (v i) : 1 + e₀.trans e (.X (ka 𝔣 (v, i))) = Fr.const _ (ν.y.δ i v.φ).1 := by rw [X, (hd _).1 v i (var_aIndex 𝔣 (v, i))]; simp
  refine ⟨e₀, e₀.trans e, c, x, φ, Sh.Tot.ultralimit_surjective.forall.2 fun w => ?_, fun k o => by rw [X, Y, (hd k).2 o], fun v => ?_⟩
  · change e (e₀ _) = ν.oo (e₀ _)
    rw [c, he, oo_limO_eq_limO_algebraMap]; exact congrArg _ (funext fun i => (d.commutes _).trans (IsScalarTower.algebraMap_apply W 𝔣.Λ _ _))
  simp only [φ, Y]
  rw [← map_qOf, ← map_rootPolynomial]
  exact congrArg _ (eq_of_sP_eq_of_isMonicOfDegree (monic_qOf _) (isMonicOfDegree_rt _) (by rw [← y_s, sP_rt_eq_esym, ← ν.nb.s, ν.same.s]))

theorem point [IsCNL B] (dp : S.IsDeep) (g : OO 𝔣.Λ →+* B) [IsLocalHom g] {δ : Fin (n + 1) → S.H →* Bˣ} (sm : ∀ i a, (δ i a).1 - 1 ∈ maximalIdeal B)
    (w : ∀ (v : WildPrime F) (a : Dec v.1) i, δ i (S.loc v.1.place a.1) = g (Fr.const _ (𝔣.y.δ i (S.loc v.1.place a.1)).1))
    (nb : Datum.Numbered { 𝔣.y.map (g.comp (Fr.const _)) with δ }) : ∃ f : OO ν.Λ →+* B, IsLocalHom f ∧ (f.comp ν.oo = g ∧ ∀ i a, f (Fr.const _ (ν.y.δ i a).1) = δ i a) ∧
      ∀ f' : OO ν.Λ →+* B, (f'.comp ν.oo = g ∧ ∀ i a, f' (Fr.const _ (ν.y.δ i a).1) = δ i a) → f' = f := by
  obtain ⟨e₀, e, -, x, φ, h⟩ := ν.exists_discs
  have := @local_equiv
  have no {k} (o : ∀ v i, 𝔣.var k ≠ .a v i) : ¬ ∃ x, ka 𝔣 x = k := by rintro ⟨x, rfl⟩; exact o _ _ (var_aIndex ..)
  obtain ⟨f₀, l₀, c, X, -⟩ := ps_ex ((g.comp e₀.toRingHom).comp MvPowerSeries.C) (extend (ka 𝔣) (fun x => (δ x.2 x.1.φ).1 - 1) fun k => g.comp e₀.toRingHom (.X k)) fun k => by
    unfold extend; split_ifs; exacts [sm _ _, map_nonunit _ _ (X_mem k)]
  obtain ⟨f, l, rfl⟩ : ∃ f : OO ν.Λ →+* B, IsLocalHom f ∧ f.comp e.toRingHom = f₀ := ⟨f₀.comp e.symm.toRingHom, inferInstance, RingHom.ext fun _ => congrArg f₀ (e.symm_apply_apply _)⟩
  have r (v : Tame S) (i) : f (Fr.const _ (ν.y.δ i v.φ).1) = δ i v.φ := by
    rw [← φ, map_add, map_one]; exact add_eq_of_eq_sub' ((X _).trans ((ka_injective₂ 𝔣).extend_apply ..))
  have ov : f.comp ν.oo = g := (RingHom.cancel_right (f := e₀.toRingHom) e₀.surjective).1 <| ps_ext _ _ inferInstance (fun w => (congrArg f (h.c w)).symm.trans (c w)) fun k => by
    obtain ⟨⟨v, i⟩, rfl⟩ | o := mem_range_ka_or_var_ne 𝔣 k
    · have a := congr(($(h.q v).map f).coeff i)
      simp only [φ, map_rootPolynomial, r] at a
      rwa [← eq_of_sP_eq_of_isMonicOfDegree (monic_qOf _) (isMonicOfDegree_rt fun i => (δ i v.φ).1) ((y_s 𝔣 (g.comp (Fr.const _)) v).symm.trans ((nb.s v).trans (sP_rt_eq_esym _).symm)),
        map_qOf, coeff_qOf, coeff_qOf, g.comp_apply, ← x] at a
    · exact (congrArg f (h.off k o)).symm.trans ((X k).trans (extend_apply' _ _ _ (no o)))
  clear c X
  have co (a) : f (Fr.const _ (algebraMap 𝔣.Λ ν.Λ a)) = g (Fr.const _ a) := by rw [← oo_const_eq_const_algebraMap, ← ov]; rfl
  refine ⟨f, l, ⟨ov, fun i a => congrArg Units.val (mem_of_gens dp (((ν.y.map (f.comp (Fr.const _))).δ i).eqLocus (δ i)) (closed_eq (p_of ((g.comp e₀.toRingHom).comp MvPowerSeries.C))
    (fun a => by simpa only [map_sub, map_one] using! map_nonunit (f.comp (Fr.const _)) _ (ν.small.δ i a)) (sm i)) (fun v a => Units.ext ?_) (fun v s => Units.ext ?_) a)⟩, fun f' k => ?_⟩
  · rw [w, ← co, ← ν.δ_wild (wildProjection_loc v _)]; rfl
  · cases s
    · exact r v i
    refine ((congrArg (f.comp (Fr.const _)) (ν.nb.τ v i)).trans ?_).trans (nb.τ v i).symm
    simp [Datum.poly, Polynomial.eval_finsetSum, r, η_eq, co, Datum.map]
  have same {a b} (q : e a = ν.oo b) : f' (e a) = f (e a) := q ▸ congr($(k.1.trans ov.symm) b)
  refine (RingHom.cancel_right (f := e.toRingHom) e.surjective).1 (ps_ext _ _ l₀ (fun w => same (h.c w)) fun j => ?_)
  obtain ⟨⟨v, i⟩, rfl⟩ | o := mem_range_ka_or_var_ne 𝔣 j
  · simpa [← φ] using (k.2 i v.φ).trans (r v i).symm
  · exact same (h.off j o)

end ArtinAllFields.EF.RankInduction₂.Purity₃.NumberedSplittingAlgebra
