import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.SubspaceLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.SubspaceLimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety RamanujanBound Filter Topology MulOpposite Robustness.Covers
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W]

theorem Rk_image (f : V →ₗ[Kᵐᵒᵖ] W) (v : V) : Rk (Kᵐᵒᵖ ∙ f v) ⊥ = Rk (Kᵐᵒᵖ ∙ v) f.ker := by rw [← Rk.map_bot, Submodule.map_span, Set.image_singleton]

theorem exists_near_mem {v : V} {Z} {ε} (h : Rk (Kᵐᵒᵖ ∙ v) Z < ε) : ∃ w ∈ Z, Rk (Kᵐᵒᵖ ∙ (v - w)) ⊥ < ε := by
  let f : K →ₗ[Kᵐᵒᵖ] V := ⟨⟨(op · • v), fun _ _ => add_smul ..⟩, fun _ _ => mul_smul ..⟩
  obtain ⟨δ, pos, lt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h
  obtain ⟨U, le, fg, near⟩ := Rk.exists_fg_near (X := Z.comap f) (Y := ⊥) (by finiteness) (ENNReal.coe_pos.2 pos).ne'
  rw [sup_bot_eq] at near
  obtain ⟨a, rfl⟩ := exists_eq_img fg
  obtain ⟨b, e⟩ := OpField.regular a
  refine ⟨f (a * b), le (Submodule.mem_span_singleton.2 ⟨op b, rfl⟩), lt.trans_le' ?_⟩
  rw [show v - f (a * b) = (f ∘ₗ DistribSMul.toLinearMap _ _ (1 - a * b)) 1 by simp [f, sub_smul], Rk_image]
  refine (Rk.triangle _ (Z.comap f) _).trans (add_le_add (by rw [← Rk.map_left]; simp [Submodule.map_span, f]) (le_trans (Rk.anti_right ?_) near.le))
  exact (Submodule.span_singleton_le_iff_mem ..).2 (by simp [sub_mul, e])

variable (γ : 𝔖)

structure Ultra (X : Tests.Limit.Fam fun _ : I => Kᵐᵒᵖ) where
  U : ModuleCat.{0} (Next K)ᵐᵒᵖ
  vec : (∀ q, X q) →+ U
  smul (c : I → K) (v) : op (γ • mk₃ c) • vec v = vec fun q => op (c q) • v q
  onto : Function.Surjective vec
  null {v} : vec v = 0 ↔ Tendsto (fun q => Rk (Kᵐᵒᵖ ∙ v q) ⊥) tripleUltrafilter (𝓝 0)

namespace Ultra
variable {γ} {X Y : Tests.Limit.Fam fun _ : ℕ × ℕ × ℕ => Kᵐᵒᵖ} (p : Ultra γ X)

theorem scalars : Function.Surjective fun c : I → K => op (γ • mk₃ c) := op_surjective.comp ((MulAction.surjective γ).comp mk₃_surjective)

instance instNonempty : Nonempty (Ultra γ X) := by
  let M := (ModuleCat.restrictScalars (MulSemiringAction.toRingHom 𝔖 (Next K) γ⁻¹).op).obj (.of _ (Power K (∀ q, X q)))
  let f : (∀ q, X q) →+ M := (Power.mk K).comp (.mk' (fun v q => Pi.single q (v q)) fun _ _ => funext fun _ => Pi.single_add ..)
  have smul (c : I → K) (v) : op (γ • mk₃ c) • f v = f fun q => op (c q) • v q := by
    change op (γ⁻¹ • γ • mk₃ c) • Power.mk K (V := ∀ q, X q) _ = Power.mk K _
    rw [inv_smul_smul, Power.smul_mk]; exact congrArg _ (funext fun _ => (Pi.single_smul ..).symm)
  let U : Submodule (Next K)ᵐᵒᵖ M := ⟨AddMonoidHom.mrange f, (scalars (γ := γ)).forall.2 fun c _ ⟨v, e⟩ => ⟨_, e ▸ (smul c v).symm⟩⟩
  refine ⟨.of _ U, f.mrangeRestrict, fun c v => Subtype.ext (smul c v), f.mrangeRestrict_surjective, fun {v} => Subtype.ext_iff.trans (Power.mk_eq_zero.trans (tendsto_congr fun q => ?_))⟩
  exact (Rk_image (LinearMap.single Kᵐᵒᵖ (X ·) q) (v q)).trans (by rw [LinearMap.ker_single])

theorem exists_factor {U : Type} [AddCommGroup U] [Module (Next K)ᵐᵒᵖ U] (f : (∀ q, X q) →+ U) (null : ∀ v, p.vec v = 0 → f v = 0)
    (smul : ∀ (c : I → K) v, op (γ • mk₃ c) • f v = f fun q => op (c q) • v q) : ∃ g : p.U →ₗ[(Next K)ᵐᵒᵖ] U, ∀ v, g (p.vec v) = f v := by
  have e (v) : p.vec.liftOfSurjective p.onto ⟨f, null⟩ (p.vec v) = f v := AddMonoidHom.liftOfRightInverse_comp_apply ..
  generalize p.vec.liftOfSurjective p.onto ⟨f, null⟩ = g at e
  exact ⟨⟨g, (scalars (γ := γ)).forall.2 fun c => p.onto.forall.2 fun v => show g _ = op _ • g _ by rw [p.smul, e, e]; exact (smul c v).symm⟩, e⟩

theorem exists_map (r : Ultra γ Y) (f : X ⟶ Y) : ∃ g : p.U →ₗ[(Next K)ᵐᵒᵖ] r.U, ∀ v, g (p.vec v) = r.vec fun q => f q (v q) :=
  p.exists_factor (r.vec.comp (LinearMap.piMap (f · |>.hom)).toAddMonoidHom) (fun _ z => r.null.2 (squeeze (p.null.1 z) fun q => (Rk_image (f q).hom _).trans_le (Rk.anti_right bot_le)))
    fun c _ => (r.smul c _).trans (congrArg r.vec (funext fun q => ((f q).hom.map_smul ..).symm))

theorem ext {U} {f g : p.U ⟶ U} (h : ∀ v, f.hom (p.vec v) = g.hom (p.vec v)) : f = g := ModuleCat.hom_ext (LinearMap.ext (p.onto.forall.2 h))

theorem tendsto {b} (fin : b ≠ ∞) (bound : ∀ᶠ q in tripleUltrafilter, elen (X q) ≤ b) : Tendsto (fun q => elen (X q)) tripleUltrafilter (𝓝 (elen p.U)) := by
  obtain ⟨x, lim⟩ : ∃ x, Tendsto (fun q => elen (X q)) tripleUltrafilter (𝓝 x) := ⟨_, (tripleUltrafilter.map fun q => elen (X q)).le_nhds_lim⟩
  let P : Robustness.Covers.Limit K (Next K) p.U (X ·) := ⟨MulSemiringAction.toRingHom 𝔖 _ γ, p.vec, p.smul⟩
  convert lim
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r l => ?_) (le_of_forall_lt_imp_le_of_dense fun r l => ?_)
  · exact (P.lim_top p.onto ▸ P.Rk_bot _ ▸ P.los (A := fun _ => ⊤) (B := fun _ => ⊥) (lim.eventually_le_const l) :)
  obtain ⟨n, lt⟩ := ENNReal.exists_nat_gt fin
  choose! ι null using fun q (h : elen (X q) ≤ n) => Model.exists_embedding (K := K) (M := X q) h
  let Q : Robustness.Covers.Limit K (Next K) (Fin n → Next K) fun _ => Fin n → K := ⟨MulSemiringAction.toRingHom 𝔖 _ γ,
    .mk' (fun v j => γ • mk₃ (v · j)) fun _ _ => funext fun _ => (congrArg _ (map_add mk₃ ..)).trans (smul_add ..),
    fun c v => funext fun j => ((congrArg _ (map_mul mk₃ (v · j) c)).trans (smul_mul' ..)).symm⟩
  obtain ⟨g, e⟩ := p.exists_factor (Q.vec.comp (LinearMap.piMap ι).toAddMonoidHom) (fun v z => by
    refine saturated_bot ((Q.Rk_bot _).symm.trans (Rk.self _)) (Q.le_of_null (A := fun q => Kᵐᵒᵖ ∙ ι q (v q)) (B := fun _ => ⊥)
      (squeeze (p.null.1 z) fun q => (Rk_image ..).trans_le (Rk.anti_right bot_le)) (Q.mem fun _ => Submodule.mem_span_singleton_self _)))
    fun c _ => (Q.smul c _).trans (congrArg Q.vec (funext fun q => ((ι q).map_smul ..).symm))
  have k := Q.los (A := fun _ => ⊤) (B := (ι · |>.range)) (r := n - r) ((bound.and (lim.eventually_const_le l)).mono fun q h => ENNReal.le_sub_of_add_le_right l.ne_top (by
    grw [h.2.trans (Rk.range_add_ker (ι q)).ge, null q (h.1.trans lt.le), add_zero, Rk.add_of_le le_top bot_le]; simp))
  rw [Q.lim_top fun v => let ⟨c, h⟩ := ((MulAction.surjective γ).comp mk₃_surjective).comp_left v; ⟨Function.swap c, h⟩] at k
  replace k := (Rk.anti_right (Q.lim_le (A := (ι · |>.range)) (Rk.closed_closure g.range) fun v m =>
    Rk.le_closure _ ⟨_, (e _).trans (congrArg Q.vec (funext fun q => (LinearMap.mem_range.1 (m q)).choose_spec))⟩)).trans k
  rw [Rk.closure_right] at k
  refine ENNReal.le_of_add_le_add_left (a := n - r) (by simp) ?_
  rw [tsub_add_cancel_of_le ((l.le.trans (le_of_tendsto lim bound)).trans lt.le)]
  exact le_trans (by simp) ((Rk.triangle ⊤ g.range ⊥).trans (add_le_add k (le_self_add.trans (Rk.range_add_ker g).le)))

end Ultra

variable (K) [Algebra ℚ K] in
theorem exists_ultra : ∃ (Φ : (Tests.Limit.Fam fun _ : I => Kᵐᵒᵖ) ⥤ ModuleCat.{0} (Next K)ᵐᵒᵖ) (_ : Φ.Additive), Φ.PreservesHomology ∧
    (∀ X b, b ≠ ∞ → (∀ᶠ q in tripleUltrafilter, elen (X q) ≤ b) → Tendsto (fun q => elen (X q)) tripleUltrafilter (𝓝 (elen (Φ.obj X)))) ∧
    ∃ vec : ∀ X : Tests.Limit.Fam fun _ : I => Kᵐᵒᵖ, (∀ q, X q) →+ Φ.obj X, (∀ X, Function.Surjective (vec X)) ∧ (∀ X (c : I → K) v, op (γ • mk₃ c) • vec X v = vec X fun q => op (c q) • v q) ∧
      ∀ X Y (f : X ⟶ Y) v, Φ.map f (vec X v) = vec Y fun q => f q (v q) := by
  have p (X) : Ultra (K := K) γ X := Classical.ofNonempty
  choose g e using fun X Y => (p X).exists_map (p Y)
  let Φ : (Tests.Limit.Fam fun _ : I => Kᵐᵒᵖ) ⥤ _ := ⟨(p · |>.U), fun f => ModuleCat.ofHom (g _ _ f), fun X => (p X).ext fun _ => e ..,
    fun f h => (p _).ext fun v => (e ..).trans ((congrArg (g _ _ h) (e _ _ f v)).trans (e ..)).symm⟩
  have add : Φ.Additive := ⟨fun {X Y f h} => (p X).ext fun v => (e ..).trans (((p Y).vec.map_add ..).trans congr($(e X Y f v) + $(e X Y h v)).symm)⟩
  refine ⟨Φ, add, Φ.preservesHomology_of_map_exact fun S exact => (ShortComplex.moduleCat_exact_iff _).2 ((p _).onto.forall.2 fun v z => ?_), fun X _ => (p X).tendsto,
    (p · |>.vec), (p · |>.onto), (p · |>.smul), e⟩
  obtain ⟨δ, pos, tiny⟩ : Nonempty Model.Tiny := inferInstance
  choose w mem near using fun q => exists_near_mem (ENNReal.lt_add_right (Rk_ne_top (Submodule.fg_span_singleton (v q)) (S.g q).hom.ker) (ENNReal.ofReal_pos.2 (pos q)).ne')
  choose u eq using fun q => (ShortComplex.moduleCat_exact_iff _).1 (exact.map (Tests.Limit.ev _ q)) (w q) (mem q)
  refine ⟨(p _).vec u, ((e ..).trans (congrArg _ (funext eq))).trans (sub_eq_zero.1 ((map_sub _ v w).symm.trans ((p _).null.2 (squeeze ?_ (near · |>.le))))).symm⟩
  simpa [Rk_image] using ((p _).null.1 ((e ..).symm.trans z)).add (ENNReal.tendsto_ofReal tiny)

end FormsAsCovers.Summit.Diagonal
