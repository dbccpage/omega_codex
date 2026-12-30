import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.PieceLimit
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.MarriageTheorem
import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.WildCokernelBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety Hall Filter Topology
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength)
open QuaternionForms (NRing)
open Glue (own rank_act_self)

attribute [local instance] Abelian.hasFiniteBiproducts

universe u₁ v₁

variable {K R 𝔄 E V : Type} [OpField K] [OpField R] [NRing 𝔄] [AddCommGroup E] [Module ℚ E] {C : Type u₁} [Category.{v₁} C] [Abelian C] [SemiLength C] {X : C}
  (W : Words K 𝔄) (ρ : 𝔄 →+* End X) (𝒰 : Ultrafilter (𝔄 × 𝔄)) (T : 𝔄 →+* R)

structure IsField : Prop extends IsEigen ρ 𝒰 where
  smul (g : GaussianFoundations.Laurent.Sym) (x) : T (g • x) = g • T x
  norm (x) : ‖T x‖ = share ρ 𝒰 (ρ x)

variable {ρ 𝒰 T} {Y : Pads K E} {S : Set Site} {deg : V → Val E → ℝ} {u v w : V} {δ ε : ℝ}

theorem exists_generator {s : Set R} (h : s.Finite) : ∃ z ∈ Submodule.span Rᵐᵒᵖ s, ∀ x ∈ s, z ∣ x := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨z, m, dvd⟩ := ih
    replace m := Submodule.span_mono (Set.subset_insert a s) m
    obtain ⟨z', p⟩ := OpField.regular z
    obtain ⟨b, hb⟩ : ∃ b, b = a - z * (z' * a) := ⟨_, rfl⟩
    obtain ⟨b', q⟩ := OpField.regular b
    have mul {x} (y : R) (k : x ∈ Submodule.span Rᵐᵒᵖ (insert a s)) : x * y ∈ Submodule.span Rᵐᵒᵖ (insert a s) := Submodule.smul_mem _ (MulOpposite.op y) k
    have zero : z * z' * b = 0 := by rw [hb, mul_sub, ← mul_assoc _ z, p, mul_assoc, sub_self]
    have db : z * z' + b * b' ∣ b := ⟨b, by rw [add_mul, zero, q, zero_add]⟩
    have dz : z * z' + b * b' ∣ z := by
      have := dvd_sub (dvd_mul_right _ z) ((db.mul_right b').mul_right z)
      rwa [add_mul, p, add_sub_cancel_right] at this
    refine ⟨_, add_mem (mul z' m) (mul b' (hb ▸ sub_mem (Submodule.subset_span (.inl rfl)) (mul _ m) : b ∈ _)),
      Set.forall_mem_insert.2 ⟨?_, fun x k => dz.trans (dvd x k)⟩⟩
    exact eq_add_of_sub_eq hb.symm ▸ dvd_add db (dz.mul_right _)

namespace IsField

variable (h : IsField ρ 𝒰 T)
include h

theorem lies {x} (o : Lies S x) : Lies S (T x) := o.of fun g e => by rw [← h.smul, e]

def const : K →ₒ R := ⟨T.comp W.const, fun g a => by simp [W.const_smul, h.smul], norm_act _⟩

include W in
theorem exists_small_common_divisor {ι : Type} [Finite ι] {f : ι → 𝔄} (k : JointImageSmall ρ f ε) (pos : 0 ≤ ε) : ∃ z : R, ‖z‖ ≤ ε ∧ ∀ i, z ∣ T (f i) := by
  classical
  obtain _ | n := isEmpty_or_nonempty ι
  · exact ⟨0, by simpa, by simp⟩
  have := Fintype.ofFinite ι
  obtain ⟨E, un, -, d⟩ := W.exists_units ι Set.countable_empty f
  obtain ⟨o⟩ := n
  obtain ⟨z, m, dvd⟩ := exists_generator (Set.finite_range fun i => T (f i))
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
  refine ⟨_, ?_, Set.forall_mem_range.1 dvd⟩
  trans Fintype.card ι * ‖T (∑ i, E o i * f i)‖
  · have := rank_desc_units (un.map ((own R).comp T)) _ (fun k l i => commute_map ((own R).comp T) ((d k l).apply i)) o
    simp only [← map_mul, ← map_sum] at this
    rw [← rank_act_self, ← rank_act_self]
    refine le_of_eq_of_le (congrArg rank ?_) ((RamanujanBound.rank_comp_le_right (biproduct.lift fun i => act (own R) (b i).unop) _).trans this.le)
    rw [biproduct.lift_desc, map_sum]; exact Finset.sum_congr rfl fun i _ => (act_comp ..).symm
  obtain ⟨S, s, l⟩ := exists_lies (E, f)
  obtain ⟨oE, of⟩ := lies_prod.1 l
  rw [h.norm]
  refine le_of_tendsto ((tendsto_mean ..).const_mul _) ?_
  filter_upwards [h.pos, h.le k, h.le (eventually_all.2 fun i => eventually_keeps s (wildOn_of_lies (ρ := ρ) (of.apply i))),
    h.le (eventually_all.2 fun i => eventually_all.2 fun j => eventually_keeps s (wildOn_of_lies (ρ := ρ) ((oE.apply i).apply j)))] with p big small kf kE
  obtain ⟨Z, π, r, _, same, comm, rk⟩ := exists_restriction (piece ρ p)
  have un' : IsUnits fun i j => (⟨_, kE i j⟩ : keeps (piece ρ p)) :=
    ⟨fun i j k l => Subtype.ext (((un.map ρ).mul i j k l).trans (by split_ifs <;> rfl)), Subtype.ext ((AddSubmonoidClass.coe_finsetSum ..).trans (un.map ρ).sum)⟩
  have := rank_desc_units (un'.map r) (fun i => r ⟨_, kf i⟩) (fun k l i => 
    Commute.map (x := (⟨_, kf i⟩ : keeps (piece ρ p))) (y := ⟨_, kE k l⟩) (Subtype.ext (commute_map ρ ((d k l).apply i)).eq) r) o
  simp only [← map_mul, ← map_sum, rk, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul] at this
  rw [mean, ← mul_div_assoc, div_le_iff₀ big, ← this, ← RamanujanBound.rank_epi_comp (biproduct.map fun _ : ι => π)]
  refine le_of_eq_of_le ((congrArg rank ?_).trans (same _)) small
  ext i; simp only [biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc]; exact comm ⟨_, kf i⟩

variable {W} (M : Letter Y W S deg)

@[simps] def secMod : SecMod Y (h.const W) S deg where
  countable := M.countable
  subset := M.subset
  act v w s := T (M.act v w s)
  act_add a b := by rw [M.act_add a b, map_add]
  act_mul a b := by rw [← map_mul, M.act_mul a b]
  act_cst v a := by rw [M.act_cst, map_mul]; exact congrArg _ (show h.const W (ev a) = _ by simp)
  lies a o := h.lies (M.lies a o)

variable {M}

theorem generates (k : M.Generates ρ u v δ ε) : (h.secMod M).Generates u v δ ε := fun σ m l => by
  simp only [SecMod.one, secMod_act, h.norm]
  refine le_of_tendsto_of_tendsto (tendsto_mean ..) ((tendsto_mean ..).add_const _) ?_
  filter_upwards [h.pos, h.le (k σ m l)] with p big le
  rwa [mean, mean, div_add' _ _ _ big.ne', div_le_div_iff_of_pos_right big]

theorem calmWith (k : M.SmallJointImageWith ρ v w δ ε) (pos : 0 ≤ ε) : (h.secMod M).SmallJointImageWith v w δ ε := fun _ _ f y a b c => h.exists_small_common_divisor W (k f y a b c) pos

theorem acts {s A} (k : M.Acts ρ u v w s A δ ε) (pos : 0 ≤ ε) : (h.secMod M).Acts u v w s (T A) δ ε := fun _ _ α β y a b c d => by
  simpa using h.exists_small_common_divisor W (k α β y a b c d) pos

end IsField

namespace Letter

variable {W} (M M' : Letter Y W S deg)

theorem one_one (v) : M.one v * M.one v = M.one v := by rw [one, M.act_mul (one_mem_sections _) (one_mem_sections _), mul_one]

theorem lies_one (v) : Lies S (M.one v) := by simpa [one] using M.lies (one_mem_sections (deg v)) (T := ∅) QuaternionForms.lies_one

theorem mem_natural {g : GaussianFoundations.Laurent.Sym} {s} (m : s ∈ Y.𝒜 (deg w - deg v)) (fix : ∀ t ∈ S, g t = t) : (g • M.act v w s, g • M'.act v w s) ∈ M.natural M' :=
  Subring.subset_closure (.inr ⟨g, v, w, s, m, fix, rfl⟩)

variable (ρ) in
theorem exists_surjection : ∃ (F : Hall.Extension.{max 1 u₁ v₁} ℤ C) (φ : End (F.J.obj X)),
    (∀ b ∈ M.natural M', φ * mapAction ρ F.J.toFunctor b.1 = mapAction ρ F.J.toFunctor b.2 * φ) ∧
    ∀ v, M.Dominates ρ M' v → size (mapAction ρ F.J.toFunctor (M'.one v)) ≤ size (mapAction ρ F.J.toFunctor (M'.one v) * φ) := by
  obtain ⟨_, _, h⟩ := exists_genericMap_int (ρ.comp ((RingHom.fst 𝔄 𝔄).comp (M.natural M').subtype)) (ρ.comp ((RingHom.snd 𝔄 𝔄).comp (M.natural M').subtype))
  obtain ⟨F, φ, h⟩ := h.exists_self
  refine ⟨F, φ, fun b m => h.comm ⟨b, m⟩, fun v dom => (h.le_rank (Hall.act ρ (M.one v)) (Hall.act ρ (M'.one v)) fun a b => ?_).trans (RamanujanBound.rank_comp_le_right ..)⟩
  have key {N : C} (t : N ⟶ X) (o : X ⟶ X) (i : o ≫ o = o) : rank o ≤ rank (o ≫ cokernel.π t) + rank (t ≫ o) := by
    have p := RamanujanBound.rank_frobenius biprod.inl (biprod.desc t o) o
    have q := RamanujanBound.rank_comp_le_right biprod.inr (biprod.desc t o ≫ o)
    simp only [biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, i, rank_desc] at p q
    linarith
  refine ((RamanujanBound.rank_map F.J.toFunctor (Hall.act ρ (M'.one v))).trans (one_mul _)).trans_le ((key _ _ ?_).trans (add_le_add (dom a b) le_rfl))
  rw [act_comp, one_one]

end Letter

variable {D : Type*} [Category D] [Abelian D] [SemiLength D] [Linear ℤ D] (J : RamanujanBound.LenFunctor ℤ C D 1)

theorem rank_cokernel_map (f : X ⟶ X) {b : X ⟶ X} {b'} (e : b' = J.map b) : rank (J.map f ≫ cokernel.π b') = rank (f ≫ cokernel.π b) := by
  subst e
  have := RamanujanBound.rank_comp_mono (J.map f ≫ J.map (cokernel.π b)) (PreservesCokernel.iso J.toFunctor b).hom
  rwa [Category.assoc, PreservesCokernel.π_iso_hom, ← Functor.map_comp, RamanujanBound.rank_map, one_mul] at this

theorem share_map (w : End X) : share (mapAction ρ J.toFunctor) 𝒰 (mapAction (.id (End X)) J.toFunctor w) = share ρ 𝒰 w := by
  have e : (mapAction (.id (End X)) J.toFunctor w).asHom = J.map w.asHom := rfl
  have k (p) : mean (mapAction ρ J.toFunctor) p (mapAction (.id (End X)) J.toFunctor w) = mean ρ p w := by
    unfold mean piece
    have b := act_mapAction ρ J.toFunctor p.2
    rw [e, act_mapAction ρ _ p.1, ← Functor.map_comp_assoc, rank_cokernel_map J _ b, rank_cokernel_map J _ b, Category.assoc]
  simp only [share, k]

theorem mixed_map {ι : Type} (ω : ι → End X) (g f) :
    mixed (mapAction ρ J.toFunctor) (fun i => mapAction (.id _) J.toFunctor (ω i)) g f = mapAction (.id _) J.toFunctor (mixed ρ ω g f) := by
  rw [← RingHom.comp_apply]; congr 1
  exact FreeRing.hom_ext (by rintro (a | i) <;> simp only [RingHom.comp_apply, mixed_word, mixed_wild]; rfl)

theorem share_onto {o φ : End X} (h : size o ≤ size (o * φ)) : share ρ 𝒰 o ≤ share ρ 𝒰 (o * φ) :=
  le_of_tendsto_of_tendsto' (tendsto_mean ..) (tendsto_mean ..) fun p => div_le_div_of_nonneg_right (by
    have := RamanujanBound.rank_frobenius φ.asHom o.asHom (piece ρ p)
    change rank o.asHom ≤ rank (φ.asHom ≫ o.asHom) at h
    change _ ≤ rank ((φ.asHom ≫ o.asHom) ≫ _)
    rw [Category.assoc]; linarith) (RamanujanBound.rank_nonneg _)

end FormsAsCovers.Bound.Field
