import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical
namespace ArtinAllFields.EF.Sh.ChartTwist
open CategoryTheory Ch _root_.ArtinAllFields.Cx ExactFreeChains
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)} {χ χ' : (Af K)ˣ →* Rˣ}

def IsTw (χ : (Af K)ˣ →* Rˣ) (C C' : X.Coef N R S) (m : (sy C).Ch →ₗ[R] (sy C').Ch) : Prop := ∃ F φ, (sy C).IsMap (sy C') id id F ∧
  (∀ s, s ≠ [] → ∀ f ∈ (sy C).sub s, ∀ a, F f a = (χ (X.cls a) : R) • (locOp S φ f a : C'.W)) ∧ m = (sy C).map (sy C') id F

variable {C C' C'' : X.Coef N R S}

theorem IsTw.isHom {m} (h : IsTw χ C C' m) : IsHom 0 m := by
  obtain ⟨F, -, k, -, rfl⟩ := h
  exact k.isHom X.valid_sys X.valid_sys

theorem IsTw.comp {m m'} (h : IsTw χ C C' m) (h' : IsTw χ' C' C'' m') {ξ} (e : χ * χ' = ξ) : IsTw ξ C C'' (m' ∘ₗ m) := by
  obtain ⟨F, φ, k, l, rfl⟩ := h
  obtain ⟨F', φ', k', l', rfl⟩ := h'
  have c : (sy C).IsMap (sy C'') id id fun f => F' (F f) := ⟨fun _ _ => rfl,
    fun s n => .of_comb fun c f m g m' => by rw [(k.lin s n).comb c m m', (k'.lin s n).comb c (k.sub s n f m) (k.sub s n g m')],
    fun γ s n f m => by rw [k.eqv γ s n f m]; exact k'.eqv γ s n _ (k.sub s n f m), fun s n f m => k'.sub s n _ (k.sub s n f m),
    fun s n f m z => k'.null s n _ (k.sub s n f m) (by simpa only [List.map_id] using k.null s n f m z)⟩
  refine ⟨_, fun f => φ' fun a => (χ (X.cls (part S a)) : R) • φ fun b => f (a * b), c, fun s n f m a => ?_, Sys.hom_ext fun s n f m => ?_⟩
  · have m' := Submodule.smul_mem _ (χ (X.cls a))⁻¹.val (k.sub s n f m)
    have := (k'.lin s n).smul (χ (X.cls a)) _ m'
    rw [smul_smul, Units.mul_inv, one_smul] at this
    rw [this, Pi.smul_apply, l' s n _ m', ← e]
    simp only [locOp, Pi.smul_apply, l s n f m, smul_smul, map_mul, mul_assoc, Units.val_mul, Units.inv_mul_cancel_left, MonoidHom.mul_apply]
  · rw [LinearMap.comp_apply, k.map_of m, k'.map_of (k.sub s n f m), c.map_of m, List.map_id]

theorem IsTw.comm {m} (h : IsTw 1 C C' m) (Z : Oper N R X S) (x) : Z.ch C' (m x) = m (Z.ch C x) := by
  obtain ⟨F, φ, k, l, rfl⟩ := h
  replace l (s n f m) : locOp S φ f = F f := funext fun a => ((l s n f m a).trans (one_smul _ _)).symm
  have c : (sy C).IsMap (sy C') id id (locOp S φ) := ⟨fun _ _ => rfl,
    fun s n => .of_comb fun c f m g m' => by rw [l s n f m, l s n g m', l s n _ (add_mem (Submodule.smul_mem _ c m) m'), (k.lin s n).comb c m m'],
    fun _ _ _ _ _ => by ext; simp [locOp, mul_assoc], fun s n f m => l s n f m ▸ k.sub s n f m, fun s n f m => l s n f m ▸ k.null s n f m⟩
  rw [show (sy C).map (sy C') id F = (sy C).map (sy C') id (locOp S φ) from Sys.hom_ext fun s n f m => by rw [k.map_of m, c.map_of m, l s n f m]]
  exact LinearMap.congr_fun (Z.isNat_operator_ch C C' φ c c) x

variable (χ C C') in
structure Rel (w : C.W →ₗ[R] C'.W) : Prop where
  cls : IsClassFn S χ
  supp : C'.A = C.A
  mem : ∀ f ∈ C.π, (fun a => (χ (X.cls (part S a)) : R) • w (f a)) ∈ C'.π

variable (χ C C') in
def tm (w : C.W →ₗ[R] C'.W) : (sy C).Ch →ₗ[R] (sy C').Ch := (sy C).map (sy C') id fun f a => (χ (X.cls a) : R) • w (f a)

theorem classFn_inv (h : IsClassFn S χ) : IsClassFn S ⇑χ⁻¹ :=
  ⟨h.smooth.comp (·⁻¹), fun x u => congrArg (·⁻¹) (h.princ x u), fun x u k => congrArg (·⁻¹) (h.unram x u k)⟩

namespace Rel
variable {w : C.W →ₗ[R] C'.W} (h : Rel χ C C' w)
include h

theorem sub {f} (m : f ∈ coef S (cong p K N) C.π) : (fun a => (χ (X.cls a) : R) • w (f a)) ∈ coef S (cong p K N) C'.π := by
  obtain ⟨a, b, c, U, k, e⟩ := m
  refine ⟨fun x => ?_, fun u m x => ?_, ?_, U, k, fun x n => by simp only [e x n, map_zero, smul_zero]⟩
  · simp only [map_mul, Units.val_mul, mul_smul]
    exact C'.π.smul_mem _ (h.mem _ (a x))
  · beta_reduce
    rw [b u m, map_mul X.cls, Lc.cls_part, h.cls.unram _ _ (Lc.isSUnit_cls X S m)]
  · filter_upwards [c, (h.cls.smooth.comp_continuous (Lc.continuous_cls X)).eventually_eq (1 : GA K N)] with x c (d : χ _ = χ _) y
    simp only [map_mul, c, d, map_one, one_mul]

theorem isMap : (sy C).IsMap (sy C') id id fun f a => (χ (X.cls a) : R) • w (f a) := by
  refine ⟨fun _ _ => rfl, fun _ _ => .of_comb fun c _ _ _ _ => by ext; simp [smul_comm c],
    fun γ _ _ f _ => funext fun a => ?_, fun _ _ _ => h.sub, fun _ _ f _ z => mem_vanish.2 fun a m => ?_⟩
  · change (χ _ : R) • w (f _) = (χ _ : R) • w (f _)
    rw [id_eq, map_mul X.cls, ← map_inv, X.cls_emb, mul_comm (princ _), h.cls.princ]
  · rw [List.map_id, h.supp] at m
    rw [mem_vanish.1 z a m, map_zero, smul_zero]

theorem of {s f} (m : f ∈ coef S (cong p K N) C.π) : tm χ C C' w ((sy C).of s f) = (sy C').of s fun a => (χ (X.cls a) : R) • w (f a) := by
  rw [tm, h.isMap.map_of (s := s) m, List.map_id]

theorem isTw : IsTw χ C C' (tm χ C C' w) := ⟨_, fun f => w (f 1), h.isMap, fun _ _ _ _ _ => by simp [locOp], rfl⟩

theorem inv {w'} (h' : Rel χ' C' C w') (e : χ' * χ = 1) (k : ∀ x, w' (w x) = x) : tm χ' C' C w' ∘ₗ tm χ C C' w = .id := Sys.hom_ext fun s _ f m => by
  rw [LinearMap.comp_apply, h.of m, h'.of (h.sub m)]
  exact congrArg _ (funext fun a => by rw [map_smul, k, smul_smul, ← Units.val_mul, ← MonoidHom.mul_apply, e]; exact one_smul _ _)
end Rel

def Conj (χ : (Af K)ˣ →* Rˣ) (Z Z' : Oper N R X S) : Prop := ∀ C C' w, Rel χ C C' w → tm χ C C' w ∘ₗ Z.ch C = Z'.ch C' ∘ₗ tm χ C C' w

theorem exists_conj (h : IsClassFn S χ) (Z : Oper N R X S) : ∃ Z', Conj χ Z Z' := by
  have (C : X.Coef N R S) : ∃ B a b, IsTw χ B C a ∧ IsTw χ⁻¹ C B b ∧ ∀ x, a (b x) = x := by
    let B : X.Coef N R S := ⟨C.W, C.π.comap (LinearMap.pi fun a => (χ (X.cls (part S a)) : R) • LinearMap.proj a), C.A, C.supp⟩
    have a : Rel χ B C .id := ⟨h, rfl, fun _ m => m⟩
    have b : Rel χ⁻¹ C B .id := ⟨classFn_inv h, rfl, fun f m =>
      Set.mem_of_eq_of_mem (s := (C.π : Set (GA K N → C.W))) (funext fun a => smul_inv_smul (χ (X.cls (part S a))) (f a)) m⟩
    exact ⟨B, _, _, a.isTw, b.isTw, LinearMap.congr_fun (b.inv a (mul_inv_cancel χ) fun _ => rfl)⟩
  choose B a b ha hb e using this
  let H : Fam N R X S := fun C => a C ∘ₗ Z.ch _ ∘ₗ b C
  have k {C C' m} (t : IsTw χ C C' m) (x) : H C' (m x) = m (Z.ch C x) :=
    (congrArg (a C') ((t.comp (hb C') (mul_inv_cancel χ)).comm Z x)).trans (e C' _)
  have hom (C) : IsHom 0 (H C) := ⟨fun n x m => by
      have := (ha C).isHom.deg ((Z.isHom_zero_operator_ch _).deg ((hb C).isHom.deg m))
      rwa [add_zero, add_zero] at this,
    fun x => by simp only [H, LinearMap.comp_apply, (ha C).isHom.comm, (hb C).isHom.comm, (Z.isHom_zero_operator_ch _).comm]⟩
  clear_value H
  refine ⟨.of X S H, fun C C' w r => ?_⟩
  rw [Oper.chainMap_of hom fun C C' φ m _ => LinearMap.ext fun x => ?_]
  · exact LinearMap.ext fun x => (k r.isTw x).symm
  rw [← e C x, LinearMap.comp_apply, LinearMap.comp_apply, k (ha C)]
  exact k ((ha C).comp (χ' := 1) ⟨_, φ, m, fun _ _ _ _ _ => (one_smul _ _).symm, rfl⟩ (mul_one χ)) _

theorem conj_hecke (lev : IsLev p S) {v} (hv : v ∉ S) (i) :
    Conj χ (Oper.hecke X S v i : Oper N R X S) ((χ (unif v) : R) ^ i • Oper.hecke X S v i) := fun C C' w r => Sys.hom_ext fun s _ f m => by
  simp only [map_smul, Oper.ch_hecke_eq_hecke_sy lev hv, LinearMap.comp_apply, Pi.smul_apply, LinearMap.smul_apply]
  rw [hecke_of lev hv C i m, r.of m, r.of (HeckeOperators.heckeP_mem lev hv m), hecke_of lev hv C' i (s := s) (r.sub m),
    ← ((sy C').isCo_of.lin s).smul _ _ (HeckeOperators.heckeP_mem lev hv (r.sub m))]
  have := X.twist_heckeP lev hv r.cls i (w ∘ f)
  rw [← map_heckeP] at this
  exact congrArg _ this

end ArtinAllFields.EF.Sh.ChartTwist
