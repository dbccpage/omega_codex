import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
import Gln.ArtinConjecture.AllFields.Chains.Shapiro
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta
open Ch hiding cut
open Matrix ArtinAllFields.Cx AmalgamFibre Ch.Sys.Shapiro
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
  (a : GA K n × GA K 1)

def AmalgamFibre.leviGrp : Subgroup (grp X S a) where
  carrier := {g | g.1.t = 0}
  one_mem' := rfl
  mul_mem' := by simp +contextual
  inv_mem' := by simp +contextual

def AmalgamFibre.autGrp : Subgroup (grp X S a) := leviGrp X S a ⊓ ((MonoidHom.snd _ _).comp (Aff.levi.comp (grp X S a).subtype)).ker

theorem Lat.classes (n) : ∃ T : Finset (GA K n), ∀ x, ∃ a ∈ T, ∃ γ, a⁻¹ * (X.emb γ * x) ∈ lat p n S :=
  (X.finite_classes (Lat.isOpen (p := p) (S := S))).imp fun T h x => let ⟨γ, u, m, k⟩ := h x; ⟨_, k, γ, by simpa [mul_assoc] using m⟩

theorem Lat.point_one : point (R := R) X S 1 a = fun x => if a.2⁻¹ * x ∈ lat p 1 S then 1 else 0 := by ext; simp [point]

namespace Hyp
variable {X S} (H : Hyp n R X S) (Γ : Subgroup (grp X S a))

def toProd : (H.base a Γ).Ch →ₗ[R] (X.leviSys S H.π 1 H.𝓘).Ch := Sys.map _ _ id fun f m => point (R := R) X S 1 a m.2 • f m.1

variable {a} in
theorem _root_.ArtinAllFields.Zeta.Lat.fixes {g} (h : g ∈ grp X S a) : Fixes X S a.1 g.m.1 ∧ Fixes X S a.2 g.m.2 :=
  have : grp X S a ≤ ((cosetStabilizer₂ X.emb (lat p n S) a.1).prod (cosetStabilizer₂ X.emb (lat p 1 S) a.2)).comap Aff.levi :=
    (Subgroup.closure_le _).2 fun _ h => ⟨(mem_fixer _ _).2 h.2.1, (mem_fixer _ _).2 h.2.2⟩
  ⟨(mem_fixer _ _).1 (this h).1, (mem_fixer _ _).1 (this h).2⟩

theorem _root_.ArtinAllFields.Zeta.Lat.fixes_iff {x : GA K n} {γ} (h : Fixes X S x γ) (y) : x⁻¹ * ((X.emb γ)⁻¹ * y) ∈ lat p n S ↔ x⁻¹ * y ∈ lat p n S := by
  rw [← Subgroup.mul_mem_cancel_left _ h]; simp [mul_assoc]

theorem base_valid (le : Γ ≤ leviGrp X S a) : (H.base a Γ).Valid := by
  have v : H.low.Valid := X.valid_sys
  have w : (X.one S (1 : (Af K)ˣ →* Rˣ)).Valid := X.valid_sys
  refine ⟨fun i => Prod.ext (v.act_one _) (w.act_one _), fun _ _ i => Prod.ext (v.act_mul _ _ _) (w.act_mul _ _ _),
    fun g i e => Subtype.ext (Subtype.ext (Aff.ext (le g.2) (Prod.ext (v.free _ _ congr($e.1)) (w.free _ _ congr($e.2))))),
    fun _ => v.lin _, v.ρ_one, fun _ _ => v.ρ_mul _ _, fun _ _ _ _ => le_rfl, fun t s ne k => v.null_anti (by simpa using ne) (List.map_subset _ k),
    fun g s f m => ⟨v.sub_act _ [] f m.1, fun x k => m.2 _ (mt (Lat.fixes_iff (Lat.fixes g.1.2).1 x).1 k)⟩, fun g s f m => ?_⟩
  have := v.null_act g.1.1.m.1 _ f m
  rw [base_null]
  rwa [List.map_map] at this ⊢

theorem base_isMap_low : (H.base a Γ).IsMap H.low (·.1.1.m.1) Prod.fst id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ m => m⟩

theorem cut_atLat {f} (m : f ∈ coef S (cong p K n) H.π) : cut (lat p n S) a.1 f ∈ H.atLat a := by
  unfold cut
  simp only [QuotientGroup.eq]
  exact ⟨Lat.cut_mem m _, fun x k => if_neg k⟩

theorem shapiro_low (a₂ : GA K 1) : ∃ (T : Finset (GA K n)) (r : ∀ a₁, H.low.Ch →ₗ[R] (H.base (a₁, a₂) (autGrp X S _)).Ch), (∀ a₁, IsHom 0 (r a₁)) ∧
    ∀ x, ∑ a₁ ∈ T, Sys.map _ H.low Prod.fst id (r a₁ x) = x := by
  have i : IsInd H.low X.emb (lat p n S) := ⟨X.valid_sys, fun _ _ _ => rfl, fun _ _ => Lat.finite⟩
  refine i.exists_split (σ := (·, default)) (fun _ => rfl) (fun a => cut (lat p n S) a) (Lat.classes X S n) (fun _ => H.base_valid _ _ inf_le_left)
    (fun _ => ⟨_, H.base_isMap_low _ _⟩) (fun a => ?_) (fun _ _ => id) fun _ _ _ _ => rfl
  refine ⟨fun γ => ⟨⟨⟨0, γ, 1⟩, Subgroup.subset_closure ⟨by simp [IsInt, Fixes], (mem_fixer _ _).1 γ.2, by simp [Fixes]⟩⟩, rfl, rfl⟩,
    fun _ _ => Prod.ext rfl ((X.valid_sys : (X.one S (1 : (Af K)ˣ →* Rˣ)).Valid).act_one _).symm, fun _ _ => .of_comb fun _ _ _ _ _ => ?_, fun γ _ _ f _ => ?_,
    fun _ _ _ => H.cut_atLat (a, a₂), fun _ _ f _ m x k => ite_eq_right_iff.2 fun _ => m x (by simpa [Function.comp_def] using k)⟩
  · ext; simp only [cut, Pi.add_apply, Pi.smul_apply]; split_ifs <;> simp
  · have := i.cut_act γ a f
    rwa [show X.emb γ.1 • (a : GA K n ⧸ lat p n S) = a from γ.2] at this

def tidy : Sys R (GeneralLinearOver K n × GeneralLinearOver K 1) (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (GA K n × GA K 1 → H.W) := { X.leviSys S H.π 1 H.𝓘 with
  sub := fun _ => .span R {h | ∃ f ∈ coef S (cong p K n) H.π, ∃ g ∈ X.ps R S fun _ : Fin 1 => (1 : (Af K)ˣ →* Rˣ), h = fun a => g a.2 • f a.1} }

theorem base_isMap_tidy : (H.base a Γ).IsMap H.tidy (·.1.1.m) id fun f m => point (R := R) X S 1 a m.2 • f m.1 := by
  rw [Lat.point_one]
  refine ⟨fun _ _ => rfl, fun _ _ => .of_comb fun r _ _ _ _ => ?_, fun g _ _ f _ => ?_,
    fun _ _ f m => Submodule.subset_span ⟨f, m.1, _, Lat.ind_mem a.2, rfl⟩, fun _ _ f _ m x k => smul_eq_zero_of_right _ (m _ (by simpa using k))⟩ <;> ext x
  · simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm r]
  · simp [tidy, Side.leviSys, Lat.fixes_iff (Lat.fixes g.1.2).2]

theorem base_isMap_levi : (H.base a Γ).IsMap (X.leviSys S H.π 1 H.𝓘) (·.1.1.m) id fun f m => point (R := R) X S 1 a m.2 • f m.1 :=
  have k := H.base_isMap_tidy a Γ
  ⟨k.act, k.lin, k.eqv, fun s ne f m => Submodule.mem_sup_left (k.sub s ne f m), k.null⟩

variable {H}

theorem tidy_spec {s F} (m : F ∈ H.tidy.sub s) : (∀ y, (fun x => F (x, y)) ∈ coef S (cong p K n) H.π) ∧
    ∀ x y y', y⁻¹ * y' ∈ lat p 1 S → F (x, y') = F (x, y) := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, hf, g, hg, rfl⟩ := m
    exact ⟨fun y => Submodule.smul_mem _ (g y) hf, fun x y y' e => by simp only [Lat.ps_eq hg e]⟩
  | zero => exact ⟨fun _ => Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ a b => exact ⟨fun y => Submodule.add_mem _ (a.1 y) (b.1 y), fun x y y' e => by simp [a.2 x y y' e, b.2 x y y' e]⟩
  | smul r _ _ a => exact ⟨fun y => Submodule.smul_mem _ r (a.1 y), fun x y y' e => by simp [a.2 x y y' e]⟩

variable (h : H.Ok 1)
include h

theorem tidy_isInd : IsInd H.tidy (X.emb.prodMap X.emb) ((lat p n S).prod (lat p 1 S)) := by
  have v := h.kunneth.1
  refine ⟨⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, fun _ _ _ _ => le_rfl, v.null_anti, fun γ s => ?_, v.null_act⟩, fun _ _ _ => rfl, fun s F m => ?_⟩
  · refine (Submodule.span_le (p := (H.tidy.sub s).comap ((v.lin γ).mk' _))).2 ?_
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact Submodule.subset_span ⟨_, Lc.coef_translate hf (X.emb γ.1)⁻¹, _, Lc.coef_translate hg (X.emb γ.2)⁻¹, rfl⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, hf, g, hg, rfl⟩ := m
    obtain ⟨T, t⟩ := Lat.finite hf
    obtain ⟨U, u⟩ := Lat.finite hg
    exact ⟨(T ×ˢ U).image (QuotientGroup.prodEquiv _ _).symm, fun x k => Finset.mem_image.2
      ⟨_, Finset.mk_mem_product (t _ (right_ne_zero_of_smul k)) (u _ (left_ne_zero_of_smul k)), rfl⟩⟩
  | zero => simp
  | add f _ _ _ a b =>
    obtain ⟨T, t⟩ := a
    obtain ⟨U, u⟩ := b
    exact ⟨T ∪ U, fun x k => Finset.mem_union.2 ((ne_or_eq (f x) 0).imp (t x) fun e => u x (by simpa [e] using k))⟩
  | smul r _ _ a => exact a.imp fun T t x k => t x fun e => k (by simp [e])

theorem shapiro_levi : ∃ (T : Finset (GA K n × GA K 1)) (r : ∀ a, (X.leviSys S H.π 1 H.𝓘).Ch →ₗ[R] (H.base a (leviGrp X S a)).Ch), (∀ a, IsHom 0 (r a)) ∧
    ∀ x, ∑ a ∈ T, H.toProd a _ (r a x) = x := by
  have i := tidy_isInd h
  have j : H.tidy.IsMap (X.leviSys S H.π 1 H.𝓘) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => Submodule.mem_sup_left, fun _ _ _ _ m => by rwa [List.map_id]⟩
  obtain ⟨g, hg, eg⟩ := exists_section i.valid h.kunneth.1 j (fun _ => le_rfl) fun _ => le_rfl
  have := i.exists_split (π := id) (σ := id) (fun _ => rfl) (fun a F => cut (lat p n S) a.1 fun x => F (x, a.2)) ?_ (fun a => H.base_valid a _ le_rfl)
    (fun a => ⟨_, H.base_isMap_tidy a _⟩) (fun a => ?_) (fun a F e => ?_) fun a s F m => ?_
  · obtain ⟨T, r, hr, er⟩ := this
    refine ⟨T, fun a => r a ∘ₗ g, fun a => (hr a).comp hg, fun x => ?_⟩
    conv_rhs => rw [← eg x, ← er (g x), map_sum]
    refine Finset.sum_congr rfl fun a _ => LinearMap.congr_fun (g := H.tidy.map _ id id ∘ₗ Sys.map _ H.tidy _ _) (Sys.hom_ext fun s ne f m => ?_) _
    rw [toProd, (H.base_isMap_levi a _).map_of m, LinearMap.comp_apply, (H.base_isMap_tidy a _).map_of m, j.map_of ((H.base_isMap_tidy a _).sub s ne f m)]
    simp
  · obtain ⟨T, t⟩ := Lat.classes X S n
    obtain ⟨U, u⟩ := Lat.classes X S 1
    exact ⟨T ×ˢ U, fun x => let ⟨a, m, γ, k⟩ := t x.1; let ⟨a', m', γ', k'⟩ := u x.2; ⟨_, Finset.mk_mem_product m m', (γ, γ'), k, k'⟩⟩
  · refine ⟨fun γ => ⟨⟨⟨0, γ⟩, Subgroup.subset_closure ⟨by simp [IsInt, Fixes], (mem_fixer _ _).1 γ.2⟩⟩, rfl⟩,
      fun _ _ => rfl, fun _ _ => .of_comb fun _ _ _ _ _ => ?_, fun γ s _ F m => ?_,
      fun s _ _ m => H.cut_atLat a ((tidy_spec (s := s) m).1 _), fun _ _ f _ m x k => ite_eq_right_iff.2 fun _ => m _ (by simpa using k)⟩
    · ext; simp only [cut, Pi.add_apply, Pi.smul_apply]; split_ifs <;> simp
    · have k : Fixes X S a.1 γ.1.1 ∧ Fixes X S a.2 γ.1.2 := (mem_fixer _ _).1 γ.2
      ext x
      simp only [cut, base_ρ, Side.sys_ρ, QuotientGroup.eq, Lat.fixes_iff k.1]
      exact if_congr .rfl ((tidy_spec (s := s) m).2 _ _ _ ((Lat.fixes_iff k.2 _).2 (by simp))) rfl
  · ext x
    simpa [cut, QuotientGroup.eq, Subgroup.mem_prod] using congrFun e (x, a.2)
  · ext x
    by_cases k : a.2⁻¹ * x.2 ∈ lat p 1 S
    · simp [cut, QuotientGroup.eq, Subgroup.mem_prod, Lat.point_one, k, ← (tidy_spec m).2 x.1 _ _ k]
    · simp [cut, QuotientGroup.eq, Subgroup.mem_prod, Lat.point_one, k]

theorem mass_toProd : (TensorProduct.rid R _).toLinearMap ∘ₗ (mass R X S).lTensor _ ∘ₗ X.leviAlexanderWhitney₂ S H.π 1 H.𝓘 ∘ₗ H.toProd a Γ =
    Sys.map _ H.low Prod.fst id := Sys.hom_ext fun s ne f m => by
  have := List.length_pos_iff.2 ne
  simp only [LinearMap.comp_apply]
  rw [toProd, (H.base_isMap_levi a Γ).map_of m, (H.base_isMap_low a Γ).map_of m, Lat.point_one, h.kunneth.2.1 _ f m.1 _ (Lat.ind_mem a.2)]
  simp only [map_sum, LinearMap.lTensor_tmul, Lat.mass_ind, LinearEquiv.coe_coe, TensorProduct.rid_tmul, List.map_id, List.length_map, List.length_drop]
  rw [Finset.sum_eq_single_of_mem (s.length - 1) (by simpa) fun k _ _ => by rw [if_neg (by omega), zero_smul], if_pos (by omega),
    List.take_of_length_le (by omega), one_smul]
  rfl

end ArtinAllFields.Zeta.Hyp
