import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Places
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.LocalModules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Places
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ)
  {R R' : Type} [CommRing R] [CommRing R'] (x : V.ι → Fin N → R) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) {M M' : ∀ u, LocalMonoidModule N R (V.𝒦 u)}

theorem good_crit (hp : 2 < p) (nil : IsNilpotent (p : R)) (w) : V.Good (V.crit 𝒱 k j w) :=
  ⟨fun _ => LocalMonoidModule.isAct_of _ _ _ (Crit.isAct hp), fun u => basis_lev.mem_iff.1 <| LocalMonoidModule.smooth_of (k u) (j u) w nil fun n =>
    Filter.eventually_of_mem (basis_lev.mem _) ((Crit.smooth (V.𝒦 u) (V.s u) 𝒱 hp).choose_spec n)⟩
theorem isAct_alg (u) : IsAct (intg _ N) fun g => (V.alg 𝒱 k j u).A g := LocalMonoidModule.isAct_rows ..
theorem good_alg (nil : IsNilpotent (p : R)) : V.Good (V.alg 𝒱 k j) :=
  ⟨fun u => have h := V.isAct_alg 𝒱 k j u; ⟨iwahori_le_monoid, h.add, h.one, fun x a y b => h.mul x (mon_le a) y (mon_le b)⟩,
    fun u => basis_lev.mem_iff.1 (LocalMonoidModule.smooth_rows 𝒱 (k u) (j u) nil)⟩
theorem ofRow_act (hp : 2 < p) (u) : ∀ g ∈ mon _ N, LocalMonoidModule.ofRow (V.s u) 𝒱 (k u) (j u) ∘ₗ (V.alg 𝒱 k j u).A g =
    (V.crit 𝒱 k j 0 u).A g ∘ₗ LocalMonoidModule.ofRow (V.s u) 𝒱 (k u) (j u) := fun _ => LocalMonoidModule.ofRow_act _ _ _ hp _

theorem exists_baseChange_piTensorProduct {f : R →+* R'} {M' : ∀ u, LocalMonoidModule N R' (V.𝒦 u)} (b : ∀ u, LocalMonoidModule.LocalModuleBaseChange f (M u) (M' u)) :
    ∃ η : (⨂[R] u, (M u).M) →ₛₗ[f] ⨂[R'] u, (M' u).M, IsBC η ∧ ∀ m, η (PiTensorProduct.tprod R m) = ⨂ₜ[R'] u, (b u).η (m u) := by
  have key (W : Type) [AddCommGroup W] [Module R' W] (t : MultilinearMap R' (fun u => (M' u).M) W) :
      ∃ η : (⨂[R] u, (M u).M) →ₛₗ[f] W, ∀ m, η (PiTensorProduct.tprod R m) = t fun u => (b u).η (m u) := by
    let _ := Module.compHom W f
    let g : MultilinearMap R (fun u => (M u).M) W := ⟨fun m => t fun u => (b u).η (m u),
      fun m i x y => by simp only [Function.apply_update (fun u => (b u).η), map_add]; exact t.map_update_add ..,
      fun m i c x => by simp only [Function.apply_update (fun u => (b u).η), map_smulₛₗ]; exact t.map_update_smul ..⟩
    exact ⟨⟨(PiTensorProduct.lift g).toAddHom, (PiTensorProduct.lift g).map_smul⟩, PiTensorProduct.lift.tprod⟩
  obtain ⟨η, h⟩ := key _ (PiTensorProduct.tprod R')
  choose ι B B' e using fun u => (b u).bc
  exact ⟨η, ⟨_, Basis.piTensorProduct B, Basis.piTensorProduct B', fun _ => by simp [h, e]⟩, h⟩

namespace Good
variable {V} (h : V.Good M) {u u' : V.ι} {Δ : Submonoid (GL (Fin N) (V.𝒦 u))} {a b : IwahoriModuleEnd (V.𝒦 u) N}
include h
theorem hecke_apply (hΔ : IsAct Δ fun g => (M u).A g) (ha : a ∈ IwahoriModuleEnd.ring Δ) (f) : ((V.hecke M u a).hom f).1 =
    a.op (fun x φ a => PiTensorProduct.map (Function.update (fun v => (1 : Module.End R (M v).M)) u ((M u).A x)) (φ (a * (V.inc u x)⁻¹))) f.1 := by
  simp only [h.map_update_eq_rt_inc]; exact h.hecke_eq_op_rightTranslate hΔ ha f

omit h in
theorem hom_ext {S T : V.ind M ⟶ V.ind M'} (e : ∀ f, (S.hom f).1 = (T.hom f).1) : S = T := Rep.hom_ext (DFunLike.ext _ _ fun f => Subtype.ext (e f))

theorem hecke_one : V.hecke M u 1 = 𝟙 _ := hom_ext fun f => (h.hecke_eq_op_rightTranslate (h.act u) (one_mem _) f).trans ((h.isAct (h.act u)).one_op (h.fixed f))

theorem hecke_mul (hΔ : IsAct Δ fun g => (M u).A g) (ha : a ∈ IwahoriModuleEnd.ring Δ) (hb : b ∈ IwahoriModuleEnd.ring Δ) : V.hecke M u (a * b) = V.hecke M u a ≫ V.hecke M u b :=
  hom_ext fun f => by
    refine .trans ?_ (h.hecke_eq_op_rightTranslate hΔ hb ((V.hecke M u a).hom f)).symm
    rw [h.hecke_eq_op_rightTranslate hΔ ha, h.hecke_eq_op_rightTranslate hΔ (mul_mem ha hb), (h.isAct hΔ).mul_op (h.fixed f) ha hb]

theorem hecke_add (hΔ : IsAct Δ fun g => (M u).A g) (ha : a ∈ IwahoriModuleEnd.ring Δ) (hb : b ∈ IwahoriModuleEnd.ring Δ) : V.hecke M u (a + b) = V.hecke M u a + V.hecke M u b :=
  hom_ext fun f => by rw [h.hecke_eq_op_rightTranslate hΔ (add_mem ha hb), IwahoriModuleEnd.add_op, ← h.hecke_eq_op_rightTranslate hΔ ha, ← h.hecke_eq_op_rightTranslate hΔ hb]; rfl

theorem exists_hom (hΔ : IsAct Δ fun g => (M u).A g) : ∃ r : (IwahoriModuleEnd.ring Δ)ᵐᵒᵖ →+* End (V.ind M), ∀ a, r (.op a) = V.hecke M u a :=
  ⟨.mk' ⟨⟨fun a => V.hecke M u a.unop, h.hecke_one⟩, fun a b => h.hecke_mul hΔ b.unop.2 a.unop.2⟩ fun a b => h.hecke_add hΔ a.unop.2 b.unop.2, fun _ => rfl⟩

theorem hecke_comm (ne : u ≠ u') (hΔ : IsAct Δ fun g => (M u).A g) (ha : a ∈ IwahoriModuleEnd.ring Δ) {Δ' b} (hΔ' : IsAct Δ' fun g => (M u').A g) (hb : b ∈ IwahoriModuleEnd.ring Δ') :
    V.hecke M u a ≫ V.hecke M u' b = V.hecke M u' b ≫ V.hecke M u a := hom_ext fun f => by
  refine (h.hecke_eq_op_rightTranslate hΔ' hb ((V.hecke M u a).hom f)).trans (.trans ?_ (h.hecke_eq_op_rightTranslate hΔ ha ((V.hecke M u' b).hom f)).symm)
  rw [h.hecke_eq_op_rightTranslate hΔ ha, h.hecke_eq_op_rightTranslate hΔ' hb]
  simp only [IwahoriModuleEnd.op, Finsupp.sum, map_sum, map_zsmul, ← Finset.sum_zsmul, h.rightTranslate_comm₃ (V.loc_inc_ne ne _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← mul_zsmul, mul_zsmul'])

omit h in
theorem ϖ_le (u) : ‖(V.ϖ u).val‖ ≤ 1 := (((V.unif u).lt _).2 le_rfl).le

theorem op_comm (a b) : V.op M e x a ≫ V.op M e x b = V.op M e x b ≫ V.op M e x a := by
  have key {W : Rep.{0} R (GA K N)} (S T : W ⟶ W) (m n : ℕ) (c d : R) (e : S ≫ T = T ≫ S) :
      (m • S - c • 𝟙 _) ≫ (n • T - d • 𝟙 _) = (n • T - d • 𝟙 _) ≫ (m • S - c • 𝟙 _) := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, e]; module
  have m (u i) : IwahoriModuleEnd.U N (V.ϖ u) i ∈ _ := IwahoriModuleEnd.U_mem (ϖ_le u)
  obtain ⟨u, i⟩ := a
  obtain ⟨v, l⟩ := b
  apply key
  obtain rfl | n := eq_or_ne u v
  · rw [← h.hecke_mul (h.act u) (m _ _) (m _ _), ← h.hecke_mul (h.act u) (m _ _) (m _ _), IwahoriModuleEnd.U_comm (ϖ_le u)]
  · exact h.hecke_comm n (h.act u) (m _ _) (h.act v) (m _ _)

theorem ops_U (a) : (V.ops M e x).U a = one.map (V.op M e x a) :=
  congrFun (if_pos fun a b => by rw [← one.map_comp, ← one.map_comp, h.op_comm]) a

section
variable (h' : V.Good M') {φ : ∀ u, (M u).M →ₗ[R] (M' u).M}
include h'

theorem indMap_apply (hφ : ∀ u, ∀ g ∈ iwahoriSubgroup₈ _ N, φ u ∘ₗ (M u).A g = (M' u).A g ∘ₗ φ u) (f a) : ((V.indMap φ).hom f).1 a = PiTensorProduct.map φ (f.1 a) := by
  refine congrFun (lin_apply (V := V.rep M) (V' := V.rep M') (PiTensorProduct.map φ) fun g v => ?_) _
  rw [h.rep_apply, h'.rep_apply]
  simp only [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, fun u => hφ u (V.loc u g.1⁻¹) (V.loc_J g⁻¹ u)]

variable (hφ : ∀ u, ∀ g ∈ mon _ N, φ u ∘ₗ (M u).A g = (M' u).A g ∘ₗ φ u)
include hφ

theorem hecke_indMap (ha : a ∈ IwahoriModuleEnd.ring (mon _ N)) : V.hecke M u a ≫ V.indMap φ = V.indMap φ ≫ V.hecke M' u a := hom_ext fun f => by
  have i (f) : ((V.indMap φ).hom f).1 = (PiTensorProduct.map φ).toAddMonoidHom.compLeft _ f.1 := funext (h.indMap_apply h' (fun u g m => hφ u g (iwahori_le_monoid m)) f)
  refine (i ((V.hecke M u a).hom f)).trans (.trans ?_ (h'.hecke_eq_op_rightTranslate (h'.act u) ha ((V.indMap φ).hom f)).symm)
  rw [i, h.hecke_eq_op_rightTranslate (h.act u) ha]
  refine IwahoriModuleEnd.map_op iwahori_le_monoid ha _ fun y m => funext fun g => ?_
  have k (v) := hφ v (V.loc v (V.inc u y)) (by obtain rfl | n := eq_or_ne v u; exacts [by rwa [loc_inc], V.loc_inc_ne n y ▸ one_mem _])
  change (PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _) (f.1 _) = (PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _) (f.1 _)
  simp only [← PiTensorProduct.map_comp, k]

theorem op_indMap (a) : V.op M e x a ≫ V.indMap φ = V.indMap φ ≫ V.op M' e x a := by
  simp only [op, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
    h.hecke_indMap h' hφ (IwahoriModuleEnd.U_mem (ϖ_le _))]

theorem map_eq : ∃ f : V.ops M e x ⟶ V.ops M' e x, f.1 = one.map (V.indMap φ) ∧ V.map e x φ = kos.map f := by
  have : ∃ f : V.ops M e x ⟶ V.ops M' e x, f.1 = one.map (V.indMap φ) := ⟨⟨one.map (V.indMap φ), fun a => by
    rw [h.ops_U, h'.ops_U]; exact (one.map_comp ..).symm.trans ((congrArg _ (h.op_indMap e x h' hφ a)).trans (one.map_comp ..))⟩, rfl⟩
  exact ⟨_, this.choose_spec, dif_pos this⟩
end

theorem hecke_centre {z : (V.𝒦 u)ˣ} (hz : ‖z.val‖ ≤ 1) {c : R} (hc : (M u).A (dg N 0 z) = c • 1) (f) :
    (V.hecke M u (.U N z 0)).hom f = c • (V.ind M).ρ (V.inc u (dg N 0 z)) f := Subtype.ext <| by
  have z₁ (g) : dg N 0 z * g = g * dg N 0 z := Units.ext (Matrix.scalar_commute z.val (Commute.all _) g.val)
  have z₂ (g) : Commute (V.inc u (dg N 0 z)) g := by
    rw [← part_mul_compl {V.pl u} g, ← inc_loc]
    exact .mul_right (by rw [commute_iff_eq, ← inc_mul, z₁, inc_mul]) (V.inc_comm (by simp [loc_part]) _)
  rw [h.hecke_eq_op_rightTranslate (h.act u) (IwahoriModuleEnd.U_mem hz), IwahoriModuleEnd.U, (h.isAct (h.act u)).op_T (h.fixed f) (stepDiagonal_mem_monoid hz) (fun _ : Unit => 1) fun g m => by simpa [z₁ g],
    Fintype.sum_unique, OneMemClass.coe_one, mul_one]
  funext g
  rw [← h.map_update_eq_rt_inc, hc, PiTensorProduct.map_update_smul, Function.update_eq_self u fun v => (1 : Module.End R (M v).M), PiTensorProduct.map_one, ← (z₂ g).inv_left.eq]
  rfl

variable {f : R →+* R'} {P P' : ∀ u, LocalMonoidModule N R' (V.𝒦 u)}

theorem exists_baseChange_induction_hecke (g : V.Good P) (b : ∀ u, LocalMonoidModule.LocalModuleBaseChange f (M u) (P u)) {η : (⨂[R] u, (M u).M) →ₛₗ[f] ⨂[R'] u, (P u).M} (bc : IsBC η)
    (t : ∀ m, η (PiTensorProduct.tprod R m) = ⨂ₜ[R'] u, (b u).η (m u)) : ∃ w : Semi f (V.ind M) (V.ind P), IsBC w.f ∧ (∀ φ, (w.f φ).1 = η ∘ φ.1) ∧
      ∀ u, ∀ a ∈ IwahoriModuleEnd.ring (mon _ N), ∀ φ, w.f ((V.hecke M u a).hom φ) = (V.hecke P u a).hom (w.f φ) := by
  have r (c φ) : V.rt P c (η ∘ φ) = η ∘ V.rt M c φ := funext fun y => by
    simp only [rightTranslate_apply₇, Function.comp_apply]
    induction φ (y * c⁻¹) using PiTensorProduct.induction_on with
    | smul_tprod => simp [t, LocalMonoidModule.LocalModuleBaseChange.act]
    | add _ _ a b => simp only [map_add, a, b]
  have m (φ : V.ind M) : ∃ ψ : V.ind P, ψ.1 = η ∘ φ.1 :=
    have ⟨i, s, C, c, z⟩ := h.exists_iff.1 ⟨φ, rfl⟩
    g.exists_iff.2 ⟨fun c m => by rw [r, i c m], s.mono fun _ e y => congrArg η (e y), C, c, fun y n => (congrArg η (z y n)).trans η.map_zero⟩
  obtain ⟨w, e⟩ : ∃ w : Semi f (V.ind M) (V.ind P), ∀ φ, (w.f φ).1 = η ∘ φ.1 :=
    ⟨⟨⟨⟨fun φ => ⟨η ∘ φ.1, (m φ).elim fun ψ e => e ▸ ψ.2⟩, fun _ _ => Subtype.ext (funext fun _ => η.map_add ..)⟩,
      fun _ _ => Subtype.ext (funext fun _ => η.map_smulₛₗ ..)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  refine ⟨w, ?_, e, fun u a ha φ => Subtype.ext (funext fun y => ?_)⟩
  · obtain ⟨C, hC⟩ := (V.isCompactOpenSubgroupAt_J (N := N)).exists_sum
    obtain ⟨E, hE⟩ := hC R _ h.isSm_rep
    obtain ⟨E', hE'⟩ := hC R' _ g.isSm_rep
    obtain ⟨ι, B, B', k⟩ := bc
    refine ⟨_, (Finsupp.basis fun _ => B).map E.symm, (Finsupp.basis fun _ => B').map E'.symm, fun i => E'.injective (Finsupp.ext fun c => ?_)⟩
    rw [hE', e, Function.comp_apply, ← hE]
    simp [Finsupp.single_apply, apply_ite η, k]
  · rw [e, h.hecke_eq_op_rightTranslate (h.act u) ha, g.hecke_eq_op_rightTranslate (g.act u) ha, e]
    simp only [IwahoriModuleEnd.op, Finsupp.sum, r, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

theorem baseChange_comm_ops (g : V.Good P) {w : Semi f (V.ind M) (V.ind P)}
    (k : ∀ u, ∀ a ∈ IwahoriModuleEnd.ring (mon _ N), ∀ φ, w.f ((V.hecke M u a).hom φ) = (V.hecke P u a).hom (w.f φ))
    {c : ComplexBaseChangeData f (one.obj (V.ind M)) (one.obj (V.ind P))} (hc : c.η 0 = w) (a) : KosBC.Comm c c ((V.ops M e x).U a) ((V.ops P e fun u i => f (x u i)).U a) := by
  have key {R : Type} [CommRing R] {W : Rep.{0} R (GA K N)} (S : W ⟶ W) (m : ℕ) (c : R) (v) : (m • S - c • 𝟙 W).hom v = m • S.hom v - c • v := rfl
  rw [h.ops_U, g.ops_U]
  refine KosBC.comm_single hc hc fun φ => ?_
  rw [op, op, key, key, map_sub, map_nsmul, LinearMap.map_smulₛₗ, k _ _ (IwahoriModuleEnd.U_mem (ϖ_le _)), map_prod]

theorem exists_baseChange_comm_map (h' : V.Good M') (g : V.Good P) (g' : V.Good P') (b : ∀ u, LocalMonoidModule.LocalModuleBaseChange f (M u) (P u)) (b' : ∀ u, LocalMonoidModule.LocalModuleBaseChange f (M' u) (P' u))
    (φ : ∀ u, (M u).M →ₗ[R] (M' u).M) (hφ : ∀ u, ∀ g ∈ mon _ N, φ u ∘ₗ (M u).A g = (M' u).A g ∘ₗ φ u)
    (ψ : ∀ u, (P u).M →ₗ[R'] (P' u).M) (hψ : ∀ u, ∀ g ∈ mon _ N, ψ u ∘ₗ (P u).A g = (P' u).A g ∘ₗ ψ u) (sq : ∀ u m, (b' u).η (φ u m) = ψ u ((b u).η m)) :
    ∃ (a : ComplexBaseChangeData f _ _) (b : _), KosBC.Comm a b (V.map e x φ) (V.map e (fun u i => f (x u i)) ψ) := by
  obtain ⟨η, i, t⟩ := V.exists_baseChange_piTensorProduct b
  obtain ⟨η', i', t'⟩ := V.exists_baseChange_piTensorProduct b'
  obtain ⟨w, i, v, k⟩ := h.exists_baseChange_induction_hecke g b i t
  obtain ⟨w', i', v', k'⟩ := h'.exists_baseChange_induction_hecke g' b' i' t'
  obtain ⟨c, hc⟩ := KosBC.single w i
  obtain ⟨c', hc'⟩ := KosBC.single w' i'
  obtain ⟨F, F₁, F₂⟩ := h.map_eq e x h' hφ
  obtain ⟨G, G₁, G₂⟩ := g.map_eq e (fun u i => f (x u i)) g' hψ
  rw [F₂, G₂]
  refine KosBC.Pair.kos ⟨c, c', h.baseChange_comm_ops e x g k hc, h'.baseChange_comm_ops e x g' k' hc', ?_⟩
  rw [F₁, G₁]
  refine KosBC.comm_single hc hc' fun s => Subtype.ext (funext fun y => ?_)
  rw [v', g.indMap_apply g' fun u g m => hψ u g (iwahori_le_monoid m), v, Function.comp_apply, Function.comp_apply, h.indMap_apply h' fun u g m => hφ u g (iwahori_le_monoid m)]
  induction s.1 y using PiTensorProduct.induction_on with
  | smul_tprod => simp [t, t', sq]
  | add _ _ a b => simp only [map_add, a, b]
end Good

theorem crit_centre (hp : 2 < p) (nil : IsNilpotent (p : R)) (w u) {z : (V.𝒦 u)ˣ} (hz : ‖z.val‖ ≤ 1) : (V.crit 𝒱 k j w u).A (dg N 0 z) =
    (j u (normUnitPart (z.val ^ (N * k u)) * (∏ σ, integralEmbedding σ z.val) ^ ∑ i, 𝒱.hw i) * letI := (Polynomial.eval₂RingHom (j u) w).toAlgebra; characterPow (V.s u) R z.val) • 1 :=
  LocalMonoidModule.crit_centre _ _ _ _ hp nil _ hz

theorem nonempty_baseChange_critical_test (hp : 2 < p) (nil : IsNilpotent (p : R)) (f : R →+* R') (w) :
    Nonempty (ComplexBaseChangeData f (V.test (V.crit 𝒱 k j w) e x) (V.test (V.crit 𝒱 k (fun u => f.comp (j u)) (f w)) e fun u i => f (x u i))) := by
  choose b _ using fun u => LocalMonoidModule.exists_baseChange_critical_action 𝒱 (k u) (j u) w hp nil (V.s u) f rfl
  have h := V.good_crit 𝒱 k j hp nil w
  have g := V.good_crit 𝒱 k (fun u => f.comp (j u)) hp (by simpa using nil.map f) (f w)
  exact (h.exists_baseChange_comm_map e x h g g b b (fun _ => .id) (fun _ _ _ => rfl) (fun _ => .id) (fun _ _ _ => rfl) fun _ _ => rfl).nonempty

theorem exists_baseChange_comm_toCrit (hp : 2 < p) (nil : IsNilpotent (p : R)) (f : R →+* R') :
    ∃ (a : ComplexBaseChangeData f (V.test (V.alg 𝒱 k j) e x) (V.test (V.alg 𝒱 k fun u => f.comp (j u)) e fun u i => f (x u i)))
      (b : ComplexBaseChangeData f (V.test (V.crit 𝒱 k j 0) e x) (V.test (V.crit 𝒱 k (fun u => f.comp (j u)) 0) e fun u i => f (x u i))),
      ∀ i v, (b.η i).f (((V.toCrit e x 𝒱 k j).f i).hom v) = ((V.toCrit e _ 𝒱 k _).f i).hom ((a.η i).f v) := by
  choose b sq using fun u => LocalMonoidModule.exists_baseChange_comm_ofRow 𝒱 (k u) (j u) hp nil (V.s u) f
  have nil' : IsNilpotent (p : R') := by simpa using nil.map f
  exact (V.good_alg 𝒱 k j nil).exists_baseChange_comm_map e x (V.good_crit 𝒱 k j hp nil 0) (V.good_alg 𝒱 k (fun u => f.comp (j u)) nil') (V.good_crit 𝒱 k (fun u => f.comp (j u)) hp nil' 0)
    (fun _ => LocalMonoidModule.baseChangeRows _ _ _ f) b _ (V.ofRow_act 𝒱 k j hp) _ (V.ofRow_act 𝒱 k _ hp) sq

end ArtinAllFields.EF.An.Places
