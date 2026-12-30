import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Chains
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
noncomputable section
open scoped Classical TensorProduct
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.DualOperator
open Ch _root_.ArtinAllFields.Cx Lc
attribute [-simp] coe_units_inv
open Sh (Oper indSub)
open Sh.ExactFreeChains
variable {p N : ℕ} [Fact p.Prime] {K R R' W W' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] {X : Side p K} {S T : Set (Pl K)}

theorem fn_indSub {H : Type} [Group H] (𝔅 : Set (GA K N × H × R)) (V) : fn rfl (indSub 𝔅 V) = indSub {b | (dl rfl b.1, b.2) ∈ 𝔅} V := by
  suffices ∀ 𝔅 : Set (GA K N × H × R), fn rfl (indSub 𝔅 V) ≤ indSub {b | (dl rfl b.1, b.2) ∈ 𝔅} V from
    fn_eq _ (this _) (by simpa using this {b | (dl rfl b.1, b.2) ∈ 𝔅})
  rintro 𝔅 f ⟨a, c, C, k, e⟩
  refine ⟨fun b m g => by simpa using a _ m (dl rfl g), (((continuous_groupDual rfl).tendsto' 1 1 (map_one _)).eventually c).mono fun _ k g => by simpa using k (dl rfl g),
    _, k.image (continuous_groupDual rfl), fun g n => ?_⟩
  simpa using e (dl rfl g) fun b m k => n (dl rfl b.1, b.2) (by simpa using m) ⟨_, k, by simp⟩

abbrev cf (C : X.Coef N R S) : X.Coef N R S := ⟨C.W, fn rfl C.π, supp N X S C.A, isSupp_supp⟩
theorem dualSystem_eq_system_dualCoef (C : X.Coef N R S) : sys rfl (sy C) = sy (cf C) := sys_sys (supp_supp _ C.supp)

def eqv (C : X.Coef N R S) : (sy C).Ch ≃ₗ[R] (sy (cf C)).Ch :=
  { D rfl (sy C) (sy (cf C)) with invFun := D rfl (sy (cf C)) (sy C), left_inv := D_D (dualSystem_eq_system_dualCoef C), right_inv := D_D (sys_symm (dualSystem_eq_system_dualCoef C)) }
theorem isHom_eqv (C : X.Coef N R S) : IsHom 0 (eqv C) ∧ IsHom 0 (eqv C).symm := ⟨isHom_D (dualSystem_eq_system_dualCoef C) X.valid_sys, isHom_D (sys_symm (dualSystem_eq_system_dualCoef C)) X.valid_sys⟩

def tp : Fam N R X S →ₐ[R] Fam N R X S := Pi.algHom _ _ fun C => ((eqv C).symm.conjAlgEquiv R).toAlgHom.comp (Pi.evalAlgHom _ _ (cf C))
theorem dualTransport_apply (H : Fam N R X S) (C x) : tp H C x = D rfl (sy (cf C)) (sy C) (H (cf C) (D rfl (sy C) (sy (cf C)) x)) := rfl

theorem isNat_dualTransport {H : Fam N R X S} (nat : IsNat H) : IsNat (tp H) := fun C C' φ k _ => LinearMap.ext fun x => by
  obtain ⟨a, b⟩ := map_dual (dualSystem_eq_system_dualCoef C) (dualSystem_eq_system_dualCoef C') k (F' := locOp S fun f => φ fun a => f (dl rfl a)) (by simp [locOp, dl_part_comm])
  simp only [LinearMap.comp_apply, dualTransport_apply]
  rw [b, ← (map_dual (sys_symm (dualSystem_eq_system_dualCoef C)) (sys_symm (dualSystem_eq_system_dualCoef C')) a (F' := locOp S φ) (by simp [locOp, dl_part_comm])).2]
  exact congrArg _ (LinearMap.congr_fun (nat (cf C) (cf C') _ a a) _)

theorem ch_of_tp_eq_tp_ch (Z : Oper N R X S) : (Oper.of X S (tp Z.ch)).ch = tp Z.ch :=
  Oper.chainMap_of (fun C => (isHom_eqv C).2.comp ((Z.isHom_zero_operator_ch (cf C)).comp (isHom_eqv C).1)) (isNat_dualTransport Z.isNat_operator_ch)

theorem orbit_sum {G : Type} [Group G] {U : Subgroup G} (θ : G →* G) (inv : Involutive θ) (st : ∀ u ∈ U, θ u ∈ U) {z : G} (c : ∀ x, x * z = z * x)
    (f : G → W) (sph : ∀ x : G, f (x : G ⧸ U).out = f x) (t : G) :
    ∑ᶠ x ∈ MulAction.orbit U (t : G ⧸ U), f (θ x.out * z) = ∑ᶠ x ∈ MulAction.orbit U (↑(θ t * z) : G ⧸ U), f x.out := by
  have i (x y : G) : (↑(θ x * z) : G ⧸ U) = ↑(θ y * z) ↔ (x : G ⧸ U) = y := by
    rw [QuotientGroup.eq, QuotientGroup.eq, c, c, show (z * θ x)⁻¹ * (z * θ y) = θ (x⁻¹ * y) by simp [mul_assoc]]
    exact ⟨fun m => inv (x⁻¹ * y) ▸ st _ m, st _⟩
  have e (u : U) : (↑(θ (u • t : G ⧸ U).out * z) : G ⧸ U) = ↑(θ u * (θ t * z)) := by rw [← mul_assoc, ← map_mul, i, QuotientGroup.out_eq']; rfl
  refine finsum_mem_eq_of_bijOn (fun x => ↑(θ x.out * z)) ⟨?_, fun x _ y _ k => by simpa using (i _ _).1 k, ?_⟩ fun _ _ => (sph _).symm <;> rintro _ ⟨u, rfl⟩
  exacts [⟨⟨_, st u u.2⟩, (e u).symm⟩, ⟨_, ⟨⟨_, st u u.2⟩, rfl⟩, (e _).trans (by rw [inv]; rfl)⟩]

theorem heckeT_dual {v i} (le : i ≤ N) {f : GA K N → W} (sph : ∀ u ∈ cong 1 K N, ∀ a, f (a * part {v} u) = f a) (a) :
    heckeT v i (fun a => heckeT v N f (dl rfl a)) (dl rfl a) = heckeT v (N - i) f a := by
  simp only [heckeT, le, le_refl, Nat.sub_le, Fin.is_lt, if_true]
  set U := (cong 1 K N).map (part {v})
  set z : GA K N := Cx.diag fun _ => (unif v)⁻¹ with hz
  have c (x) : x * z = z * x := by ext i j : 2; simp [hz, val_diag, mul_comm]
  have out (a x : GA K N) : f (a * (x : _ ⧸ U).out) = f (a * x) := by
    obtain ⟨⟨_, u, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul U x
    rw [e, ← mul_assoc, sph u m]
  have o : MulAction.orbit U (z : _ ⧸ U) = {(z : _ ⧸ U)} := Set.range_eq_singleton fun u => (congrArg QuotientGroup.mk (c u)).trans (QuotientGroup.mk_mul_of_mem z u.2)
  dsimp only [U] at o out
  simp only [o, finsum_mem_singleton, out]
  simp only [map_mul, groupDual_groupDual, mul_assoc]
  refine (orbit_sum (U := U) (dl rfl) (groupDual_groupDual _ _) (fun _ ⟨u, m, e⟩ => ⟨_, dl_mem_cong rfl m, by rw [← e, dl_part_comm]⟩) c (fun x => f (a * x)) (out a) _).trans ?_
  rw [groupDual_diag, hz, ← map_mul]
  refine congrArg (fun t : Fin N → (Af K)ˣ => ∑ᶠ x ∈ MulAction.orbit U (↑(Cx.diag t) : _ ⧸ U), f (a * x.out)) (funext fun j => ?_)
  simp only [Pi.mul_apply, show (rv rfl j).1 < i ↔ ¬ j.1 < N - i by rw [val_reverseIndex]; omega]
  by_cases m : j.1 < N - i <;> simp [m]

theorem heckeP_dual {v i} (le : i ≤ N) {f : GA K N → W} (sph : ∀ u ∈ cong 1 K N, ∀ a, f (a * part {v} u) = f a) :
    (fun a => heckeP v i (fun a => heckeP v N f (dl rfl a)) (dl rfl a)) = Ideal.absNorm v.asIdeal ^ (i * (N - 1)) • heckeP v (N - i) f := funext fun a => by
  refine (congrFun (map_heckeP (v := v) (zsmulAddGroupHom ((-1) ^ N * Ideal.absNorm v.asIdeal ^ N.choose 2)) i fun a => heckeT v N f (dl rfl a)) _).symm.trans ?_
  simp only [Function.comp_apply, heckeP, Pi.smul_apply, heckeT_dual le sph, zsmulAddGroupHom_apply, ← smul_assoc]
  congr 1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  have e : (i + j).choose 2 + i.choose 2 = i * (i + j - 1) + j.choose 2 := by
    rcases i with _ | i; · simp
    rw [show i + 1 + j - 1 = i + j by omega, ← Nat.cast_inj (R := ℚ)]
    push_cast [Nat.cast_choose_two]; ring
  rw [smul_eq_mul, mul_mul_mul_comm, ← pow_add, ← pow_add, e, show i + j + i = 2 * i + j by omega]
  simp [pow_add, mul_left_comm]

end Op.DualOperator
namespace Sh.Oper
open Ch _root_.ArtinAllFields.Cx ExactFreeChains _root_.ArtinAllFields.EF.Op.DualOperator
variable {p N : ℕ} [Fact p.Prime] {K R R' W : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] {X : Side p K} {S T : Set (Pl K)}

def dual : Oper N R X S →ₐ[R] Oper N R X S where
  toFun Z := Oper.of X S (tp Z.ch)
  map_one' := injective_operator_ch (by rw [ch_of_tp_eq_tp_ch]; simp only [map_one])
  map_zero' := injective_operator_ch (by rw [ch_of_tp_eq_tp_ch]; simp only [map_zero])
  map_mul' _ _ := injective_operator_ch (by rw [ch_of_tp_eq_tp_ch]; simp only [map_mul, ch_of_tp_eq_tp_ch])
  map_add' _ _ := injective_operator_ch (by rw [ch_of_tp_eq_tp_ch]; simp only [map_add, ch_of_tp_eq_tp_ch])
  commutes' _ := injective_operator_ch (by rw [ch_of_tp_eq_tp_ch]; simp only [AlgHom.commutes])

variable (Z : Oper N R X S)
theorem ch_dual_eq_dualTransport : Z.dual.ch = tp Z.ch := ch_of_tp_eq_tp_ch Z

theorem ch_dual_eq_dual_sy (C : X.Coef N R S) (F : ∀ Ψ : OrdinaryCoefficientSystem N K R C.W, Module.End R Ψ.Ch) (e : Z.ch (cf C) = F _) : Z.dual.ch C = Op.DualOperator.dual F (sy C) := by
  ext x; rw [ch_dual_eq_dualTransport, dualTransport_apply, e, Op.DualOperator.dual, dualSystem_eq_system_dualCoef]; rfl

theorem D_dual (C : X.Coef N R S) {π A a} (e : sys rfl (sy C) = sy (⟨C.W, π, A, a⟩ : X.Coef N R S)) (x) :
    D rfl (sy C) _ (Z.dual.ch C x) = Z.ch ⟨C.W, π, A, a⟩ (D rfl (sy C) _ x) := by
  have l : locOp S (fun f : GA K N → C.W => f 1) = id := by ext; simp [locOp]
  have k : (sy C).IsMap (sy C) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  have i : (sy C).map (sy C) id id = .id := Sys.hom_ext fun s _ f m => by rw [k.map_of m]; simp
  obtain ⟨m, b⟩ := map_dual (dualSystem_eq_system_dualCoef C) e k (F' := locOp S fun f => f 1) (by simp [l])
  simp only [i, LinearMap.id_apply] at b
  rw [b, b, ch_dual_eq_dualTransport, dualTransport_apply, D_D (sys_symm (dualSystem_eq_system_dualCoef C))]
  exact (LinearMap.congr_fun (Z.isNat_operator_ch (cf C) ⟨C.W, π, A, a⟩ _ m m) _).symm

@[simp] theorem dual_dual : Z.dual.dual = Z := injective_operator_ch <| funext fun C => LinearMap.ext fun x => by
  rw [ch_dual_eq_dualTransport, dualTransport_apply]
  exact (Z.D_dual (cf C) (a := C.supp) (sys_symm (dualSystem_eq_system_dualCoef C)) _).trans (congrArg _ (D_D (dualSystem_eq_system_dualCoef C) x))

theorem Null.dual {Z : Oper N R X S} (h : Z.Null) : Z.dual.Null := by
  obtain ⟨H, nat, k⟩ := Z.null_iff.1 h
  refine (null_iff _).2 ⟨tp H, isNat_dualTransport nat, fun C => ?_⟩
  have a := isHom_D (dualSystem_eq_system_dualCoef C) X.valid_sys
  have b := isHom_D (sys_symm (dualSystem_eq_system_dualCoef C)) X.valid_sys
  refine ⟨fun n x m => ?_, fun x => ?_⟩
  · rw [dualTransport_apply, show n + 1 = n + 0 + 1 + 0 by simp]; exact b.deg ((k (cf C)).1 (a.deg m))
  · rw [ch_dual_eq_dualTransport, dualTransport_apply Z.ch, (k (cf C)).2, map_add, a.comm, ← b.comm]; rfl

theorem Over.dual {Z : Oper N R X S} {φ : R →+* R'} {Z' : Oper N R' X T} (h : Z.Over φ Z') : Z.dual.Over φ Z'.dual := by
  rw [over_iff_chainMap_over] at h ⊢
  intro C C' w k x
  obtain ⟨a, b⟩ := change_dual (dualSystem_eq_system_dualCoef C) (dualSystem_eq_system_dualCoef C') k
  rw [ch_dual_eq_dualTransport, ch_dual_eq_dualTransport, dualTransport_apply, dualTransport_apply, b, h (cf C) (cf C') w a, (change_dual (sys_symm (dualSystem_eq_system_dualCoef C)) (sys_symm (dualSystem_eq_system_dualCoef C')) a).2]

theorem push_dual (φ : R →+* R') (le : T ⊆ S) : Z.dual.push φ T = (Z.push φ T).dual :=
  push_eq φ le _ ((over_iff_chainMap_over ..).1 (Over.dual ((over_iff_chainMap_over ..).2 (Z.ov_ch_push_ch φ le))))

theorem dual_hecke (lev : IsLev p S) (v) {i} (le : i ≤ N) :
    (Oper.hecke X S v i : Oper N R X S).dual * Oper.hecke X S v N = (Ideal.absNorm v.asIdeal : R) ^ (i * (N - 1)) • Oper.hecke X S v (N - i) := by
  by_cases hv : v ∈ S; · simp [Oper.hecke, hv]
  refine injective_operator_ch (funext fun C => Sys.hom_ext fun s _ f m => ?_)
  have mem {C : X.Coef N R S} {s f} (m : f ∈ (sy C).sub s) (i) : heckeP v i f ∈ (sy C).sub s := HeckeOperators.heckeP_mem lev hv m
  have m' := mem_sub (dualSystem_eq_system_dualCoef C) (mem m N)
  simp only [map_mul, map_smul, ch_dual_eq_dualTransport, ch_hecke_eq_hecke_sy lev hv, Pi.mul_apply, Module.End.mul_apply, dualTransport_apply, Pi.smul_apply, LinearMap.smul_apply, hecke_of lev hv C _ m]
  rw [D_of (dualSystem_eq_system_dualCoef C) (mem m N), hecke_of lev hv (cf C) _ m', D_of (sys_symm (dualSystem_eq_system_dualCoef C)) (mem (C := cf C) m' i), ← ((Sys.isCo_of _).lin s).smul _ _ (mem m _),
    heckeP_dual le fun u k a => ?_, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · simp [comp_def]
  have := m.2.1 _ (Lc.part_mem_cong_of_tame (T := {v}) (fun _ e k => hv (e ▸ lev.2 k)) k) a
  rwa [part_part, Set.inter_singleton_of_mem hv] at this

end ArtinAllFields.EF.Sh.Oper
