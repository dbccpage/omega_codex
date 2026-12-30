import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory Ch _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {X : Side p K} {S T : Set (Pl K)}

namespace ExactFreeChains
theorem exists_addHom {Γ I A M : Type} [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup M] {Φ : Sys R Γ I A} (v : Φ.Valid) (η : List I → A → M)
    (nil : ∀ a, η [] a = 0) (add : ∀ s, ∀ a ∈ Φ.sub s, ∀ b ∈ Φ.sub s, η s (a + b) = η s a + η s b) (null : ∀ s, ∀ a ∈ Φ.null s, η s a = 0)
    (inv : ∀ γ s, ∀ a ∈ Φ.sub s, η (s.map (Φ.act γ)) (Φ.ρ γ a) = η s a) : ∃ F : Φ.Ch →+ M, ∀ s, ∀ a ∈ Φ.sub s, F (Φ.of s a) = η s a := by
  let _ : SMul R (R →+ M) := ⟨fun r f => f.comp (.mulRight r)⟩
  have sm (r x : R) (f : R →+ M) : (r • f) x = f (x * r) := rfl
  let _ : Module R (R →+ M) := .ofMinimalAxioms (fun _ _ _ => rfl) (by intros; ext; simp [sm, mul_add]) (by intros; ext; simp [sm, mul_assoc]) (by intros; ext; simp [sm])
  let θ (s a) : R →+ M := if m : a ∈ Φ.sub s then
    .mk' (fun r => η s (r • a)) fun r r' => by rw [add_smul, add _ _ (Submodule.smul_mem _ r m) _ (Submodule.smul_mem _ r' m)] else 0
  have e {s a} (m : a ∈ Φ.sub s) (r) : θ s a r = η s (r • a) := by simp [θ, m]
  have co : Φ.IsCo θ := by
    refine ⟨fun a => ?_, fun s => ⟨fun a m b m' => ?_, fun c a m => ?_⟩, fun s a m n => ?_, fun γ s a m m' => ?_⟩ <;> ext r
    · simp only [θ]; split_ifs <;> simp [nil]
    · rw [AddMonoidHom.add_apply, e m, e m', e (add_mem m m'), smul_add, add _ _ (Submodule.smul_mem _ r m) _ (Submodule.smul_mem _ r m')]
    · rw [e (Submodule.smul_mem _ c m), smul_smul, ← e m]; rfl
    · exact (e m r).trans (null _ _ (Submodule.smul_mem _ r n))
    · rw [e m, e m', ← (v.lin γ).map_smul, inv _ _ _ (Submodule.smul_mem _ r m)]
  exact ⟨.mk' (fun x => Φ.desc θ x 1) (by simp), fun s a m => by simp [co.desc_of m, e m]⟩

variable (φ : R →+* R')

structure IsRes (C : X.Coef N R S) (C' : X.Coef N R' T) (w : C.W →ₛₗ[φ] C'.W) : Prop where
  bij : Function.Bijective w
  sub : ∀ f, f ∈ coef S (cong p K N) C.π ↔ w ∘ f ∈ coef T (cong p K N) C'.π
  null : ∀ s f, f ∈ (sy C).null s ↔ w ∘ f ∈ (sy C').null s

theorem exists_res (le : T ⊆ S) (C' : X.Coef N R' T) : ∃ (C : X.Coef N R S) (w : _), IsRes φ C C' w := by
  let _ := Module.compHom C'.W φ
  let π : Submodule R (GA K N → C'.W) := ⟨C'.π.toAddSubmonoid, fun r _ => C'.π.smul_mem (φ r)⟩
  have e := BorelIwasawa.coef_enlarge (π := π) le (isLv_congruence_group (p := p))
  exact ⟨⟨C'.W, _, C'.A, fun I m I' s => C'.supp I m I' fun v hv => s v (le hv)⟩, ⟨.id _, fun _ _ => rfl⟩, Function.bijective_id,
    fun f => (SetLike.ext_iff.1 e f).symm, fun _ _ => .rfl⟩

def AreCompatibleFamilies (H : Fam N R X S) (H' : Fam N R' X T) : Prop :=
  ∀ (C : X.Coef N R S) (C' : X.Coef N R' T) (w : C.W →ₛₗ[φ] C'.W), IsChange w (sy C) (sy C') → ∀ x, H' C' (change w (sy C) (sy C') x) = change w (sy C) (sy C') (H C x)

variable {φ}
namespace IsRes
variable {C : X.Coef N R S} {C' : X.Coef N R' T} {w : C.W →ₛₗ[φ] C'.W} (h : IsRes φ C C' w)
include h

theorem isChange : IsChange w (sy C) (sy C') := ⟨rfl, fun _ _ => rfl, fun _ f => (h.sub f).1, fun s f => (h.null s f).1⟩

theorem exists_of {s f'} (m : f' ∈ (sy C').sub s) : ∃ f, change w (sy C) (sy C') ((sy C).of s f) = (sy C').of s f' := by
  obtain ⟨f, rfl⟩ := h.bij.2.comp_left f'
  exact ⟨f, h.isChange.of ((h.sub f).2 m)⟩

theorem exists_inv : ∃ u : C'.W →+ C.W, (∀ f : GA K N → C'.W, w ∘ u ∘ f = f) ∧ ∀ f : GA K N → C.W, u ∘ w ∘ f = f :=
  let e := AddEquiv.ofBijective w h.bij
  ⟨e.symm, fun _ => funext fun _ => e.apply_symm_apply _, fun _ => funext fun _ => e.symm_apply_apply _⟩

theorem bijective : Function.Bijective (change w (sy C) (sy C')) := by
  obtain ⟨u, r, l⟩ := h.exists_inv
  have sub {f} (m : f ∈ coef T (cong p K N) C'.π) := (h.sub (u ∘ f)).2 (by rwa [r])
  obtain ⟨F, e⟩ := exists_addHom (Φ := sy C') X.valid_sys (fun s f => (sy C).of s (u ∘ f)) (by simp)
    (fun s a m b m' => by rw [map_comp_add]; exact ((sy C).isCo_of.lin s).add _ (sub m) _ (sub m'))
    (fun s a m => Sys.of_null ((h.null _ _).2 (by rwa [r]))) fun γ s a m => X.valid_sys.of_act γ (sub m)
  refine ⟨Function.LeftInverse.injective (g := F) fun x => ?_, fun x => ?_⟩
  · induction x using Sys.Ch.ind with
    | of s f m => rw [h.isChange.of m, e _ _ ((h.sub f).1 m), l]
    | add x y a b => simp only [map_add, a, b]
  · induction x using Sys.Ch.ind with
    | of s f m => exact ⟨_, (h.exists_of m).choose_spec⟩
    | add x y a b => obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro a b; exact ⟨x + y, map_add _ _ _⟩

theorem exists_op {H : Fam N R X S} (nat : IsNat H) : ∃ t : (sy C').Ch →+ (sy C').Ch, ∀ (D : X.Coef N R S) (F : (sy D).Ch →ₛₗ[φ] (sy C').Ch)
    (θ : (GA K N → D.W) → GA K N → C'.W), (∀ f a, θ (fun x => f (a * part S x)) 1 = θ f a) →
    (∀ s, s ≠ [] → ∀ f ∈ (sy D).sub s, θ f ∈ (sy C').sub s ∧ (f ∈ (sy D).null s → θ f ∈ (sy C').null s) ∧ F ((sy D).of s f) = (sy C').of s (θ f) ∧
      ∀ r : R, ∀ g ∈ (sy D).sub s, θ (r • f + g) = φ r • θ f + θ g) → ∀ x, t (F x) = F (H D x) := by
  obtain ⟨u, r, -⟩ := h.exists_inv
  obtain ⟨t, ht⟩ : ∃ t : (sy C').Ch →+ (sy C').Ch, ∀ x, t (change w (sy C) (sy C') x) = change w (sy C) (sy C') (H C x) := by
    obtain ⟨e, he⟩ : ∃ e : (sy C).Ch ≃+ (sy C').Ch, ⇑e = change w (sy C) (sy C') := ⟨.ofBijective _ h.bijective, rfl⟩
    exact ⟨.mk' (fun x => e (H C (e.symm x))) (by simp), by simp [← he]⟩
  refine ⟨t, fun D F θ loc P x => ?_⟩
  have e : locOp S (fun f => u (θ f 1)) = fun f => u ∘ θ f := by ext; simp [locOp, loc]
  have k : (sy D).IsMap (sy C) id id (locOp S fun f => u (θ f 1)) := by
    refine ⟨fun _ _ => rfl, fun s ne => .of_comb fun c f m g m' => ?_, fun _ _ _ _ _ => by ext; simp [locOp, mul_assoc], fun s ne f m => (h.sub _).2 ?_,
      fun s ne f m n => (h.null _ _).2 ?_⟩ <;> simp only [e, r, List.map_id]
    · have r (x) : w (u x) = x := congrFun (r fun _ => x) 1
      exact funext fun a => h.bij.1 (by simp [(P s ne f m).2.2.2 c g m', r])
    exacts [(P s ne f m).1, (P s ne f m).2.1 n]
  have fac (x) : F x = change w (sy C) (sy C') ((sy D).map (sy C) id (locOp S fun f => u (θ f 1)) x) := by
    induction x using Sys.Ch.ind' with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | of s ne f m => rw [k.map_of m, h.isChange.of (k.sub s ne f m), e, r, List.map_id, (P s ne f m).2.2.1]
  rw [fac, fac, ht]
  exact congrArg _ (LinearMap.congr_fun (nat D C _ k k) x)
end IsRes

variable (le : T ⊆ S) {H : Fam N R X S} {H' H'' : Fam N R' X T}
include le

variable (φ) in
theorem exists_over_isNat (nat : IsNat H) : ∃ H' : Fam N R' X T, AreCompatibleFamilies φ H H' ∧ IsNat H' := by
  choose res w h using exists_res (N := N) (X := X) φ le
  choose t ht using fun C' => (h C').exists_op nat
  have sm (r : R') (C : X.Coef N R S) (C' : X.Coef N R' T) (w : C.W →ₛₗ[φ] C'.W) (k : IsChange w (sy C) (sy C')) (x) :
      t C' (r • change w (sy C) (sy C') x) = r • change w (sy C) (sy C') (H C x) :=
    ht C' C (r • change w (sy C) (sy C')) (r • w ∘ ·) (by simp) (fun s _ f m => ⟨Submodule.smul_mem _ r (k.sub s f m), fun n => Submodule.smul_mem _ r (k.null s f n),
      by rw [LinearMap.smul_apply, k.of m, ((sy C').isCo_of.lin s).smul r _ (k.sub s f m)], fun c g _ => by ext; simp [smul_comm r]⟩) x
  have ov := sm 1
  simp only [one_smul] at ov
  refine ⟨fun C' => ⟨t C', fun r x => ?_⟩, ov, fun C C' ψ k _ => LinearMap.ext fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := (h C').bijective.2 x
    exact (sm r _ _ _ (h C').isChange x).trans (congrArg _ (ov _ _ _ (h C').isChange x).symm)
  obtain ⟨x, rfl⟩ := (h C).bijective.2 x
  have c := (h C).isChange
  refine (ht C' (res C) (((sy C).map (sy C') id (locOp T ψ)).comp (change (w C) _ (sy C))) (fun f => locOp T ψ (w C ∘ f)) (by simp [locOp, part_part, Set.inter_eq_right.2 le])
    (fun s ne f m => ?_) x).trans (congrArg ((sy C).map (sy C') id (locOp T ψ)) (ov _ _ _ c x).symm)
  have m' := c.sub s f m
  refine ⟨k.sub s ne _ m', fun n => by simpa only [List.map_id] using k.null s ne _ m' (c.null s f n),
    by rw [LinearMap.comp_apply, c.of m, k.map_of m', List.map_id], fun r g mg => ?_⟩
  rw [← (k.lin s ne).comb _ m' (c.sub s g mg)]
  exact congrArg _ (by ext; simp)

theorem AreCompatibleFamilies.unique (a : AreCompatibleFamilies φ H H') (b : AreCompatibleFamilies φ H H'') : H' = H'' := funext fun C' => LinearMap.ext fun x => by
  obtain ⟨C, w, h⟩ := exists_res φ le C'
  obtain ⟨x, rfl⟩ := h.bijective.2 x
  rw [a _ _ _ h.isChange, b _ _ _ h.isChange]

theorem AreCompatibleFamilies.deg (a : AreCompatibleFamilies φ H H') {e} (deg : ∀ C, Deg e (H C)) (C') : Deg e (H' C') := fun n x => Sys.mem_of_deg (H' C') fun s f m l => by
  obtain ⟨C, w, h⟩ := exists_res φ le C'
  obtain ⟨g, q⟩ := h.exists_of m
  rw [← q, a _ _ _ h.isChange]
  simpa only [add_zero] using (h.isChange.isHom X.valid_sys X.valid_sys).deg (deg C (Sys.of_mem (a := g) l))
end ExactFreeChains
open ExactFreeChains

namespace Oper
variable (φ : R →+* R') (le : T ⊆ S) (Z : Oper N R X S) {Z' : Oper N R' X T}

theorem over_iff_chainMap_over : Z.Over φ Z' ↔ AreCompatibleFamilies φ Z.ch Z'.ch := forall₄_congr fun C C' w k => by
  refine ⟨fun h => val_ind (dg C) (fun i x => ?_) (by simp +contextual), fun h i x x' e => by rw [← chainMap_val, ← chainMap_val, e, h]⟩
  obtain ⟨j, y, q, e⟩ := exists_val (dg C') ((k.isHom X.valid_sys X.valid_sys).deg ((dg C).val_mem x))
  obtain rfl : i = j := by omega
  rw [← e, chainMap_val, chainMap_val, h i x y e]

include le

theorem ov_ch_push_ch : AreCompatibleFamilies φ Z.ch (Z.push φ T).ch := by
  obtain ⟨H, ov, nat⟩ := exists_over_isNat φ le Z.isNat_operator_ch
  refine (over_iff_chainMap_over φ Z).1 (Classical.epsilon_spec (p := Z.Over φ) ⟨.of X T H, ?_⟩)
  rwa [over_iff_chainMap_over, chainMap_of (fun C' => ⟨ov.deg le (fun C => (Z.isHom_zero_operator_ch C).deg) C', fun x => ?_⟩) nat]
  obtain ⟨C, w, h⟩ := exists_res φ le C'
  obtain ⟨x, rfl⟩ := h.bijective.2 x
  simp only [ov _ _ _ h.isChange, (h.isChange.isHom X.valid_sys X.valid_sys).comm, (Z.isHom_zero_operator_ch C).comm]

theorem push_eq (h : AreCompatibleFamilies φ Z.ch Z'.ch) : Z.push φ T = Z' := injective_operator_ch ((Z.ov_ch_push_ch φ le).unique le h)

def pushHom : Oper N R X S →+* Oper N R' X T where
  toFun Z := Z.push φ T
  map_one' := push_eq φ le _ (by simp [AreCompatibleFamilies])
  map_zero' := push_eq φ le _ (by simp [AreCompatibleFamilies])
  map_add' _ _ := push_eq φ le _ fun C C' w k x => by simp [fun Z => ov_ch_push_ch φ le Z C C' w k]
  map_mul' _ _ := push_eq φ le _ fun C C' w k x => by simp [fun Z => ov_ch_push_ch φ le Z C C' w k]

theorem push_algebraMap (r : R) : (algebraMap R (Oper N R X S) r).push φ T = algebraMap R' _ (φ r) := push_eq φ le _ (by simp [AreCompatibleFamilies])

theorem push_null (h : Z.Null) : (Z.push φ T).Null := by
  rw [null_iff] at *
  obtain ⟨H, n, e⟩ := h
  obtain ⟨H', ov, nat⟩ := exists_over_isNat φ le n
  refine ⟨H', nat, fun C' => ⟨ov.deg le (fun C => (e C).1) C', fun x => ?_⟩⟩
  obtain ⟨C, w, h⟩ := exists_res φ le C'
  obtain ⟨x, rfl⟩ := h.bijective.2 x
  simp only [ov _ _ _ h.isChange, Z.ov_ch_push_ch φ le _ _ _ h.isChange, (h.isChange.isHom X.valid_sys X.valid_sys).comm, (e C).2, map_add]

theorem push_hecke (lev : IsLev p S) (lev' : IsLev p T) (v) (hv : v ∉ S) (i) : (Oper.hecke X S v i : Oper N R X S).push φ T = Oper.hecke X T v i := by
  refine push_eq φ le _ fun C C' w k x => ?_
  rw [ch_hecke_eq_hecke_sy lev hv, ch_hecke_eq_hecke_sy lev' (hv <| le ·)]
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s f m => rw [k.of m, hecke_of lev hv C i m, hecke_of lev' (hv <| le ·) C' i (k.sub s f m), k.of (HeckeOperators.heckeP_mem lev hv m), map_heckeP]
end ArtinAllFields.EF.Sh.Oper
