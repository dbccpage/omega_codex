import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Duality.InducedModuleDual
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.BlockTriangular
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.FaceMap
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace DualCharts
open CategoryTheory Ch _root_.ArtinAllFields.Cx Lc Sh Topology _root_.ArtinAllFields.EF.Op.DualOperator
attribute [-simp] Matrix.coe_units_inv
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {B B' : Sh.Blk N M K}

section
variable {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] {G : 𝒞 ⥤ 𝒞} [G.Additive] {Φ Ψ Φ' Ψ' : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]

def totAlong (e : Φ ≅ G ⋙ Ψ) (π) : (tot Φ).obj π ≅ (tot Ψ).obj ((onComplexes G).obj π) := (totIso e).app π

theorem totAlong_sq {e : Φ ≅ G ⋙ Ψ} {e' : Φ' ≅ G ⋙ Ψ'} {a b} (h : a ≫ e'.hom = e.hom ≫ Functor.whiskerLeft G b) (π) :
    (totMap a).app π ≫ (totAlong e' π).hom = (totAlong e π).hom ≫ (totMap b).app _ := by
  have := congr((totMap $h).app π)
  simp only [totMap_comp] at this; exact this
end

variable (B B') in
structure Opp : Prop where
  V : B'.V = B.V
  o : ∀ v ∈ B.V, B'.o v + B.o v + M = N
  fin : B.V.Finite

namespace Opp
variable (op : Opp B B')
include op

theorem symm : Opp B' B := ⟨op.V.symm, fun v m => by have := op.o v (op.V ▸ m); omega, op.V ▸ op.fin⟩

theorem has (v) (i : Fin N) : B'.Has v i ↔ B.Has v i.rev := by
  rw [Blk.Has, op.V]
  exact and_congr_right fun m => by have := op.o v m; simp only [Fin.val_rev]; omega

theorem tri {b g t} (h : B.IsTri X b g t) : B'.IsTri X (dl rfl b) (dl rfl g) fun i => (t i.rev)⁻¹ := by
  obtain ⟨g', t', k⟩ := Par.exists_tri X op.fin (inv_mem (Par.tri_mem h))
  obtain ⟨a, c⟩ := Par.tri_unique (mul_inv_cancel b ▸ Par.tri_mul h k) Par.tri_one
  rw [eq_inv_of_mul_eq_one_right a, eq_inv_of_mul_eq_one_right c] at k
  refine ⟨by rw [← dl_part_comm, op.V, h.1], fun v m i j => ?_, fun v i m => k.one v _ ((op.has v i).1 m), fun v i j l n => ?_⟩
  · rw [op.V] at m
    have e (i) : (B'.idx v i).rev = B.idx v i.rev := Fin.ext (by have := op.o v m; simp only [Blk.idx, Fin.val_rev]; omega)
    simp only [val_groupDual, rv_eq_rev, e, k.block v m]
  · refine (k.tri v j.rev i.rev (Fin.rev_le_rev.2 l) (by rwa [← op.has, ← op.has, and_comm])).trans ?_
    rw [← show _ = Cx.diag fun i : Fin N => (t i.rev)⁻¹ from groupDual_diag rfl t, ← groupDual_nat, map_inv, map_inv]; rfl

variable (X) {δ δ' : Fin N → (Af K)ˣ →* Rˣ} (lev : IsLev p S) (nil : IsNilpotent (p : R)) (le : B.V ⊆ S) (e : ∀ i, δ' i = (δ i.rev)⁻¹)
include lev nil le e

theorem ind_eq (V) : indSub (parRel X S δ' B') ((tw (dl rfl) (MC.OperatorDuality.tw R X B.V)⁻¹).obj V) = tsub X S (ep p K R (1 - N)) (fn rfl (indSub (parRel X S δ B) V)) := by
  have mem {B : Sh.Blk N M K} (fin : B.V.Finite) {δ : Fin N → (Af K)ˣ →* Rˣ} {b g c} :
      (b, g, c) ∈ parRel X S δ B ↔ ∃ t, B.IsTri X (part S b) g t ∧ c = ((X.wt S δ t)⁻¹ * Par.nu R X B g).1 := by
    rw [Par.nu_eq X fin, ← finprod_mem_eq_finite_toFinset_prod]; rfl
  have key {b g t} (h : B'.IsTri X (part S b) g t) : (X.wt S δ fun i => (t i.rev)⁻¹)⁻¹ * Par.nu R X B (dl rfl g) =
      (X.wt S δ' t)⁻¹ * Par.nu R X B' g * (MC.OperatorDuality.tw R X B.V g)⁻¹ * MC.OperatorDuality.tw R X S b := by
    have at_ := op.V ▸ h.1
    have c := Face.InductionInStages₄.blk_cls (Par.tri_on h (op.V ▸ le))
    rw [part_part, Set.inter_self] at c
    have w : X.wt S (chr p δ) t = X.wt S δ' t / ep p K R (1 - N) (∏ i, part S (t i)) := by
      simp only [Side.wt, MonoidHom.finsetProd_apply, map_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show (1 - N : ℤ) = -(N - 1 : ℕ) by have := i.2; omega]
      simp [chr, e, ep_apply_eq_eps_pow, mul_comm, mul_left_comm, mul_assoc]
    have n : Par.nu R X B (dl rfl g) = Par.nu R X B' g * ep p K R (M - N) (X.cls g) := by
      rw [Par.nu_eq X op.fin, Par.nu_eq X op.symm.fin, ep_apply_eq_eps_pow, Face.InductionInStages₄.eps_prod op.fin at_ .univ, ← Finset.prod_zpow]
      simp only [op.V, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v m => ?_
      have := op.o v (by simpa using m)
      rw [if_pos (Set.mem_univ v), pow_one, cls_groupDual, map_inv, ← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add]
      congr 1; split_ifs <;> omega
    rw [← wt_chr, w, n, MC.OperatorDuality.tw_eq, MC.OperatorDuality.tw_eq, c, at_, map_mul]
    simp only [ep_apply_eq_eps_pow]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div, ofMul_zpow]; module
  refine Submodule.ext (mem_ind (MC.OperatorDuality.tw_one X S lev nil) ?_ ?_ V)
  · rintro ⟨b, g, c⟩ m
    obtain ⟨t, h, rfl⟩ := (mem op.fin).1 m
    have h := dl_part_comm rfl S b ▸ op.tri h
    have k := key h
    simp only [groupDual_groupDual, Fin.rev_rev, inv_inv] at k
    exact ⟨_, (mem op.symm.fin).2 ⟨_, h, rfl⟩, by simp only [Rel, groupDual_groupDual, k]; rfl⟩
  · rintro ⟨b, g, c⟩ m
    obtain ⟨t, h, rfl⟩ := (mem op.symm.fin).1 m
    exact ⟨_, (mem op.fin (b := dl rfl b)).2 ⟨_, dl_part_comm rfl S b ▸ op.symm.tri h, rfl⟩, by rw [key h]; rfl⟩

variable (N S) in
def Pair (A A' : Set (Pos K)) : Prop := Supp (N := N) rfl X A A' ∧ X.IsSupp S A ∧ X.IsSupp S A'

theorem exists_chains : ∃ F : ∀ {A A'}, Pair N X S A A' → (chains X S (parRel X S δ B) A ≅ tw (dl rfl) (MC.OperatorDuality.tw R X B.V)⁻¹ ⋙ chains X S (parRel X S δ' B') A'),
    ∀ {A A'} (k : Pair N X S A A'), (∀ T : Oper N R X S, T.flip.nat _ _ ≫ (F k).hom = (F k).hom ≫ Functor.whiskerLeft _ (T.nat _ _)) ∧
      ∀ {C C'} (k' : Pair N X S C C') l l', (F k).hom ≫ Functor.whiskerLeft _ (chainsRestrict X S _ l') = chainsRestrict X S _ l ≫ (F k').hom := by
  have eq := op.ind_eq X lev nil le e
  generalize parRel X S δ B = 𝔅, parRel X S δ' B' = 𝔅', (MC.OperatorDuality.tw R X B.V : GA K M →* _)⁻¹ = κ at eq ⊢
  have ex {A A'} (k : Pair N X S A A') (V) : ∃ (f : functionChainComplex X S (indSub 𝔅 V) A ≅ functionChainComplex X S (indSub 𝔅' ((tw (dl rfl) κ).obj V)) A')
      (F : (sysOf X S 𝔅 V A).Ch →ₗ[R] (sysOf X S 𝔅' ((tw (dl rfl) κ).obj V) A').Ch), (∀ i v, IsDifferentialGraded.val _ i ((f.hom.f i).hom v) = F (IsDifferentialGraded.val _ i v)) ∧
      (∀ T : Oper N R X S, T.flip.on _ _ ≫ f.hom = f.hom ≫ T.on _ _) ∧ ∀ s, ∀ g ∈ coef S (cong p K N) (indSub 𝔅 V),
        (tf X (ep p K R (1 - N)) fun a => g (dl rfl a)) ∈ coef S (cong p K N) (indSub 𝔅' ((tw (dl rfl) κ).obj V)) ∧
        F (Sys.of _ s g) = Sys.of _ (s.map (vx rfl)) (tf X (ep p K R (1 - N)) fun a => g (dl rfl a)) := by
    have t := tw_tsub X (fn rfl (indSub 𝔅 V)) (isClassFn_epsPow X lev nil (1 - N))
    rw [← eq] at t
    have s := sys_sys (S := S) (π := indSub 𝔅 V) k.1
    let F : (sysOf X S 𝔅 V A).Ch →ₗ[R] (sysOf X S 𝔅' ((tw (dl rfl) κ).obj V) A').Ch :=
      (X.sys (coef S (cong p K N) (fn rfl (indSub 𝔅 V))) A').map _ id (tf X (ep p K R (1 - N))) ∘ₗ D rfl _ _
    have h : IsHom 0 F := ((t.sys A').isHom X.valid_sys X.valid_sys).comp (isHom_D s X.valid_sys)
    have b : Function.Bijective F := (Function.bijective_iff_has_inverse.2 ⟨_, map_twistFun_inv_map_twistFun X.valid_sys (t.sys A') (t.symm.sys A'),
      map_twistFun_inv_map_twistFun (χ := (ep p K R (1 - N))⁻¹) X.valid_sys (t.symm.sys A') (t.sys A')⟩).comp (bijective_D s)
    refine ⟨@asIso _ _ _ _ _ (ExactFreeChains.isIso_toHom _ _ h b), F, fun _ => IsDifferentialGraded.val_toHom _ _ h, fun T => ?_,
      fun c g m => ⟨(t.mem _).2 (comp_groupDual_mem_coef rfl m), (congrArg _ (D_of s m)).trans (((t.sys A').map_of (mem_sub s m)).trans (by rw [List.map_id]))⟩⟩
    simp only [Oper.on, dif_pos k.2.1, dif_pos k.2.2]
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => IsDifferentialGraded.val_injective _ ?_)
    exact (IsDifferentialGraded.val_toHom _ _ h _).trans ((congrArg F (T.flip.chainMap_val ⟨_, _, A, k.2.1⟩ i v).symm).trans ((T.flip_comm ⟨_, _, A, k.2.1⟩ k.2.2 k.1 t _).trans
      ((congrArg _ (IsDifferentialGraded.val_toHom _ _ h v).symm).trans (T.chainMap_val ⟨_, _, A', k.2.2⟩ i _))))
  choose f F val o mem of using @ex
  have nat {A A' C C'} (k : Pair N X S A A') (k' : Pair N X S C C') (l l') {V V'} (φ : V ⟶ V') :
      chMap X S 𝔅 φ l ≫ (f k' V').hom = (f k V).hom ≫ chMap X S 𝔅' ((tw (dl rfl) κ).map φ) l' := by
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun v => IsDifferentialGraded.val_injective _ ?_)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [val, chMap, chMap, IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S _ _ l), IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S _ _ l'), val]
    generalize IsDifferentialGraded.val _ i v = x
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s g m =>
      by_cases ne : s = []
      · simp only [ne, Sys.of_nil, map_zero]
      have a := isMap_sysOf X S 𝔅 φ l
      rw [a.map_of m, of k V _ _ m, of k' V' _ _ (a.sub s ne g m), (isMap_sysOf X S _ _ l').map_of (mem k V s g m), List.map_id, List.map_id]
      exact congrArg _ (funext fun _ => (φ.hom.toLinearMap.map_smul _ _).symm)
  exact ⟨fun k => NatIso.ofComponents (f k) (nat k k le_rfl le_rfl), fun k => ⟨fun T => NatTrans.ext (funext fun V => o k V T),
    fun k' l l' => NatTrans.ext (funext fun V => (nat k k' l l' (𝟙 V)).symm)⟩⟩

theorem exists_tot (π) : ∃ F : ∀ {A A'}, Pair N X S A A' →
      ((tot (chains X S (parRel X S δ B) A)).obj π ≅ (tot (chains X S (parRel X S δ' B') A')).obj ((onComplexes (tw (dl rfl) (MC.OperatorDuality.tw R X B.V)⁻¹)).obj π)),
    ∀ {A A'} (k : Pair N X S A A'), (∀ T : Oper N R X S, (totMap (T.flip.nat _ _)).app _ ≫ (F k).hom = (F k).hom ≫ (totMap (T.nat _ _)).app _) ∧
      ∀ {C C'} (k' : Pair N X S C C') l l', (F k).hom ≫ (totMap (chainsRestrict X S _ l')).app _ = (totMap (chainsRestrict X S _ l)).app _ ≫ (F k').hom := by
  obtain ⟨F, h⟩ := op.exists_chains X lev nil le e
  exact ⟨fun k => totAlong (F k) π, fun k => ⟨fun T => totAlong_sq ((h k).1 T) π, fun k' l l' => (totAlong_sq ((h k).2 k' l l').symm π).symm⟩⟩

end Opp

end DualCharts

end ArtinAllFields.EF.BlockStep₂
