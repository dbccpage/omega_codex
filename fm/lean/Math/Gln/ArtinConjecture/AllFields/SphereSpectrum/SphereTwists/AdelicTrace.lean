import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SphericalCocycles
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open ArtinAllFields.Cx (integ IsAdic)
open Kron (IsTest IsDist kuhn)
open Filter ArtinAllFields.Cx.Lc
variable {p n : ℕ} [Fact p.Prime] {N Γ Γ' H V A B Δ Q X Y : Type} [Group N] [Group Γ] [Group Γ'] [Group H] [AddCommGroup A] [Module (ZMod p) A]
  [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup Δ] [AddCommGroup Q] [TopologicalSpace X] [TopologicalSpace Y]

variable (p N) in
structure IsVec : Prop where
  comm : IsMulCommutative N
  div : Bijective fun γ : N => γ ^ p

theorem IsVec.of (h : Bijective fun x : Δ => p • x) (v : N → Δ) (b : Bijective v) (mul : ∀ a b, v (a * b) = v a + v b) : IsVec p N :=
  ⟨⟨⟨fun x y => b.1 (by rw [mul, mul, add_comm])⟩⟩, (b.of_comp_iff' _).1 (by
    convert h.comp b using 1; exact funext fun x => (MonoidHom.mk' (fun x => Multiplicative.ofAdd (v x)) mul).map_pow x p)⟩

theorem bijective_of_rat [Module ℚ Δ] : Bijective fun x : Δ => p • x := by
  simpa only [Nat.cast_smul_eq_nsmul] using (NeZero.ne (p : ℚ)).isUnit.smul_bijective (β := Δ)

@[ext] structure Aff (r : Representation ℤ H Q) where
  v : Q
  g : H

namespace Aff
variable {r : Representation ℤ H Q} {r' : Representation ℤ Γ Δ}

@[simps] instance instMul : Mul (Aff r) := ⟨fun a b => ⟨a.v + r a.g b.v, a.g * b.g⟩⟩
@[simps] instance instOne : One (Aff r) := ⟨0, 1⟩
@[simps] instance instInv : Inv (Aff r) := ⟨fun a => ⟨-r a.g⁻¹ a.v, a.g⁻¹⟩⟩
instance instGroup : Group (Aff r) := .ofLeftAxioms (by intros; ext <;> simp [mul_assoc, add_assoc]) (by intros; ext <;> simp) (by intros; ext <;> simp)

variable (r) in
@[simps!] def lin : Aff r →* H := .mk' g fun _ _ => rfl
variable (r) in
@[simps!] def inr : H →* Aff r := .mk' (⟨0, ·⟩) fun _ _ => by ext <;> simp
@[simps!] def map (f : Γ →* H) (τ : Δ →+ Q) (e : ∀ γ x, τ (r' γ x) = r (f γ) (τ x)) : Aff r' →* Aff r := .mk' (fun a => ⟨τ a.v, f a.g⟩) fun _ _ => by ext <;> simp [e]

theorem lin_surj : Surjective (lin r) := fun g => ⟨⟨0, g⟩, rfl⟩
@[simp] theorem ker_g (x : (lin r).ker) : x.1.g = 1 := x.2

theorem ker_bij : Bijective fun x : (lin r).ker => x.1.v := ⟨fun _ _ e => by ext; exacts [e, by simp], fun v => ⟨⟨⟨v, 1⟩, rfl⟩, rfl⟩⟩
theorem isVec (h : Bijective fun x : Q => p • x) : IsVec p (lin r).ker := .of h _ ker_bij (by simp +contextual)

variable [TopologicalSpace Q] [TopologicalSpace H]
instance instTopologicalSpace : TopologicalSpace (Aff r) := .induced (fun a => (a.v, a.g)) inferInstance
@[fun_prop] theorem continuous_v : Continuous fun a : Aff r => a.v := (continuous_induced_dom (f := fun a : Aff r => (a.v, a.g))).fst
@[fun_prop] theorem continuous_g : Continuous fun a : Aff r => a.g := (continuous_induced_dom (f := fun a : Aff r => (a.v, a.g))).snd
theorem cont {f : X → Aff r} (a : Continuous fun x => (f x).v) (b : Continuous fun x => (f x).g) : Continuous f := continuous_induced_rng.2 (a.prodMk b)
end Aff

variable (p X) in
abbrev Sc : Type := schwartzFunctions₃ (ZMod p) X

def Sc.pull (e : X ≃ₜ Y) : Sc p Y →ₗ[ZMod p] Sc p X := (LinearMap.funLeft _ _ e).restrict fun _ m => comp_mem_schwartz_of_isProperMap m e.isProperMap
@[simp] theorem Sc.pull_apply (e : X ≃ₜ Y) (f : Sc p Y) (x) : (pull e f).1 x = f.1 (e x) := rfl
theorem Sc.pull_bij (e : X ≃ₜ Y) : Bijective (pull (p := p) e) := bijective_iff_has_inverse.2 ⟨pull e.symm, fun _ => by ext; simp, fun _ => by ext; simp⟩

def Sc.slice [T2Space X] [T2Space Y] (y : Y) : Sc p (Y × X) →ₗ[ZMod p] Sc p X := (LinearMap.funLeft _ _ (y, ·)).restrict fun _ m => slice_mem_schwartz m y
@[simp] theorem Sc.slice_apply [T2Space X] [T2Space Y] (f : Sc p (Y × X)) (y x) : (slice y f).1 x = f.1 (y, x) := rfl

variable (Γ X) in
structure HomeomorphismAction where
  f : Γ → X → X
  f_one : ∀ x, f 1 x = x
  f_mul : ∀ γ δ x, f (γ * δ) x = f γ (f δ x)
  cont : ∀ γ, Continuous (f γ)

namespace HomeomorphismAction
attribute [simp] f_one f_mul
attribute [fun_prop] cont
variable (α : HomeomorphismAction Γ X)

@[simp] theorem inv_f (γ x) : α.f γ⁻¹ (α.f γ x) = x := by rw [← f_mul, inv_mul_cancel, f_one]
@[simp] theorem f_inv (γ x) : α.f γ (α.f γ⁻¹ x) = x := by rw [← f_mul, mul_inv_cancel, f_one]

@[simps] def comap (w : Γ' →* Γ) : HomeomorphismAction Γ' X := ⟨fun γ => α.f (w γ), by simp, by simp, fun _ => α.cont _⟩
@[simps] def prod (β : HomeomorphismAction Γ Y) : HomeomorphismAction Γ (X × Y) := ⟨fun γ z => (α.f γ z.1, β.f γ z.2), by simp, by simp, fun _ => by fun_prop⟩

variable (p) in
def rep : ModPRepresentation p Γ (Sc p X) :=
  ⟨⟨fun γ => Sc.pull ⟨⟨α.f γ⁻¹, α.f γ, α.f_inv γ, α.inv_f γ⟩, α.cont _, α.cont _⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩

@[simp] theorem rep_apply (γ a x) : (α.rep p γ a).1 x = a.1 (α.f γ⁻¹ x) := rfl
theorem rep_f (γ a x) : (α.rep p γ a).1 (α.f γ x) = a.1 x := by simp
theorem mn : ActsByMeans (α.rep p) := fun _ _ => rfl
end HomeomorphismAction

variable [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] [TopologicalSpace H] [IsTopologicalGroup H]

variable (p) in
structure Frame (r : Representation ℤ H Q) where
  g : ℕ
  adic : ∃ e : Q →+ Fin g → ℚ_[p], IsAdic p e
  cont : Continuous fun z : H × Q => r z.1 z.2
  χ : H →* ZMod p
  lc : IsLocallyConstant χ
  neg : ∀ h, (∀ x, r h x = -x) → χ h = (-1) ^ g
  t : List (Aff r) → Set Q → ZMod p
  dist : ∀ s, IsDist .univ (t s)
  deg : ∀ s, s.length ≠ g + 1 → t s = 0
  closed : ∀ s U, IsTest .univ U → cob (t · U) s = 0
  sym : ∀ (a : Aff r) s U, IsTest .univ U → t (s.map (a * ·)) ((a.v + r a.g ·) '' U) = χ a.g * t s U
  smooth : ∀ U, IsTest .univ U → IsLocallyConstant fun v : Fin (g + 1) → Aff r => t (.ofFn v) U
  unit : ∃ (x : Fin g → Q) (U : _), IsTest .univ U ∧ (∀ i, (x i + ·) '' U = U) ∧ kuhn (t · U) (fun T => ⟨∑ i ∈ T, x i, 1⟩) = 1

variable {r : Representation ℤ H Q}

theorem toZMod_lc : IsLocallyConstant (PadicInt.toZMod (p := p)) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y m => (RingHom.sub_mem_ker_iff _).1 (by
    rwa [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, ← dist_eq_norm])

theorem exists_frame {g} {e : Q →+ Fin g → ℚ_[p]} (ad : IsAdic p e) (cont : Continuous fun z : H × Q => r z.1 z.2) (χ : H →* ℤ_[p]) (cχ : Continuous χ)
    (ori : ∀ h, ArtinAllFields.Cx.ActsOnOrientationBy e (r h).toAddMonoidHom (χ h)) : ∃ D : Frame p r, D.g = g := by
  let := DistribMulAction.compHom Q r
  have : ContinuousSMul H Q := ⟨cont⟩
  obtain ⟨t, h, -⟩ := ad.exists_trace χ ori
  let φ := PadicInt.toZMod (p := p)
  let u (a : Aff r) := (a.v, a.g)
  refine ⟨⟨g, ⟨e, ad⟩, cont, invMonoidHom.comp (φ.toMonoidHom.comp χ), (toZMod_lc.comp_continuous cχ).comp (·⁻¹), fun a n => ?_, fun s U => φ (t (s.map u) U),
    fun s => (h.1.dist _ trivial).map φ.toAddMonoidHom, fun s l => funext (by simp [h.1.deg (s.map u) (by simpa)]), fun s U k => ?_, fun a s U k => ?_,
    fun U k => ?_, ?_⟩, rfl⟩
  · obtain ⟨A, L, a1, -, a2⟩ := ori a
    obtain rfl : A = -1 := Matrix.ext_iff_mulVec.2 (ad.quot.1.forall.2 fun x => by rw [← a1]; simp [n, Matrix.neg_mulVec])
    rw [show L.map (r a).toAddMonoidHom = L by ext; simp [n, neg_eq_iff_eq_neg]] at a2
    have : χ a * (-1) ^ g = 1 := PadicInt.ext (by simpa [Matrix.det_neg] using a2)
    exact inv_eq_of_mul_eq_one_right (by simpa using congrArg φ this)
  · rw [← ArtinSoluble.Z.K.map_cob, ← φ.map_zero, ← h.1.closed (s.map u) U trivial k, ArtinSoluble.Z.K.cob_map]
  · refine (eq_inv_mul_iff_mul_eq₀ (((Group.isUnit a.g).map χ).map φ).ne_zero).2 ?_
    rw [← h.1.sym _ ⟨u a, rfl⟩ (s.map u) U trivial k, map_mul, List.map_map, List.map_map]; rfl
  · simp only [List.map_ofFn]
    exact toZMod_lc.comp_continuous ((h.2 U k).comp (continuous_pi fun i => continuous_induced_dom.comp (continuous_apply i)))
  · obtain ⟨x, U, a, b, c⟩ := h.3
    exact ⟨x, U, a, b, by rw [← Kron.map_kuhn, Kron.kuhn_map _ _ (t · U), c, map_one]⟩

theorem Sc.isSch (f : Sc p X) : IsSch .univ f.1 := ⟨f.2.1, f.2.2, by simp⟩

theorem tests_schwartzFunctions [T2Space X] [T2Space Y] : ArtinAllFields.Cx.schwartzTensor X (schwartzFunctions₃ (ZMod p) Y) = schwartzFunctions₃ _ _ := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun h m => ?_
  · rintro _ ⟨f, m, U, u, rfl⟩
    simpa [Set.indicator] using prod_mem_schwartz m (indicator_mem_schwartz u.1 u.2)
  · have k := comp_mem_schwartz_of_isProperMap m (Homeomorph.prodComm X Y).isProperMap
    exact mem_schwartzTensor.2 ⟨⟨(curry_schwartz_locallyConstant_compactSupport k).1, (curry_schwartz_locallyConstant_compactSupport k).2, by simp⟩, slice_mem_schwartz k⟩

namespace Frame
variable (D : Frame p r)

include D in
theorem div : Bijective fun x : Q => p • x := D.adic.choose_spec.homeo.bijective

include D in
theorem cont' {h : X → H} {x : X → Q} (a : Continuous h) (b : Continuous x) : Continuous fun y => r (h y) (x y) := D.cont.comp (a.prodMk b)

@[simps] def act : HomeomorphismAction (Aff r) Q := ⟨fun a x => a.v + r a.g x, by simp, by simp [add_assoc], fun _ => continuous_const.add (D.cont' continuous_const continuous_id)⟩

def tr (s : List (Aff r)) : Sc p Q →ₗ[ZMod p] ZMod p :=
  ⟨⟨fun f => integ (D.t s) f.1, fun f g => integ_add (D.dist s) f.isSch g.isSch⟩, fun c f => integ_smul (D.dist s) f.isSch c⟩

theorem tr_closed (s f) : cob (D.tr · f) s = 0 :=
  (integ_cob (fun t _ => D.dist t) f.isSch).symm.trans (integ_eq_zero f.isSch fun U u _ => D.closed s U u)

theorem tr_sym (a : Aff r) (s) {f f' : Sc p Q} (h : ∀ x, f'.1 (a.v + r a.g x) = f.1 x) : D.tr (s.map (a * ·)) f' = D.χ a.g * D.tr s f := by
  refine (integ_image (e := (a.v + r a.g ·)) (fun x => ⟨_, D.act.f_inv a x⟩) _ _).symm.trans ?_
  simp only [h]
  exact (integ_congr f.isSch fun U u _ => D.sym a s U u).trans (integ_mul_left (D.dist s).empty f.isSch _)

theorem t_lc (s : List C(Y, Aff r)) {U} (u : IsTest .univ U) : Continuous fun y => D.t (s.map (· y)) U := by
  induction s using List.ofFnRec with | _ n s => ?_
  simp only [List.map_ofFn]
  rcases eq_or_ne n (D.g + 1) with rfl | ne
  · exact (D.smooth U u).continuous.comp (continuous_pi fun i => (s i).2)
  · exact (continuous_const (y := 0)).congr fun y => by rw [D.deg _ (by simpa)]; rfl

theorem tr_lc (s : List C(Y, Aff r)) (f) : IsLocallyConstant fun y => D.tr (s.map (· y)) f := by
  simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, integ, finsum_eq_sum_of_fintype, IsLocallyConstant.iff_continuous]
  refine continuous_finset_sum _ fun w _ => ?_
  rcases eq_or_ne w 0 with rfl | ne
  exacts [by simp [continuous_const], (D.t_lc s (f.isSch.fibre ne)).mul continuous_const]

def ptr [T2Space Y] (s : List C(Y, Aff r)) : Sc p (Y × Q) →ₗ[ZMod p] Sc p Y := (LinearMap.pi fun y => D.tr (s.map (· y)) ∘ₗ Sc.slice y).codRestrict _ fun f => by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, (curry_schwartz_locallyConstant_compactSupport f.2).2.mono fun y ne e => ne ?_⟩
  · filter_upwards [(D.tr_lc s (Sc.slice y f)).eventually_eq y, (curry_schwartz_locallyConstant_compactSupport f.2).1.eventually_eq y] with z a b
    exact (congrArg (D.tr _) (Subtype.ext b)).trans a
  · exact (congrArg (D.tr _) (Subtype.ext e)).trans (map_zero _)

@[simp] theorem parametrizedTrace_apply [T2Space Y] (s f) (y : Y) : (D.ptr s f).1 y = D.tr (s.map (· y)) (Sc.slice y f) := rfl

open Kron.EulerLocalisation in
theorem unit' (v : Aff r) {τ : V → Q} (de : DenseRange τ) :
    ∃ (x : Fin D.g → V) (U : _), IsTest .univ U ∧ (∀ i, (τ (x i) + ·) '' U = U) ∧ kuhn (D.t · U) (fun T => ⟨∑ i ∈ T, τ (x i), 1⟩ * v) = 1 := by
  obtain ⟨x, U, u, fix, one⟩ := D.unit
  let : AddAction Q (Aff r) := { vadd x v := ⟨x, 1⟩ * v, zero_vadd := one_mul, add_vadd x y v := show _ * v = _ * (_ * v) by ext <;> simp [add_assoc] }
  open Pointwise in let L := AddAction.stabilizer Q U
  have z : (D.t · U) ∈ Z _ _ L := ⟨funext fun s => D.closed s U u, fun l (m : (l + ·) '' U = U) => funext fun s => by
    have := D.sym ⟨l, 1⟩ s U u
    simp only [map_one, Module.End.one_apply, m, one_mul] at this; exact this⟩
  have c : Continuous fun x : Fin D.g → Q => kuhn (D.t · U) fun T => ⟨∑ i ∈ T, x i, 1⟩ * v :=
    continuous_finset_sum _ fun σ _ => ((D.smooth U u).continuous.comp (continuous_pi fun i => Aff.cont (by dsimp; fun_prop) (by dsimp; fun_prop))).zsmul _
  obtain ⟨t, t1, t2⟩ := (DenseRange.piMap fun _ : Fin D.g => de).exists_mem_open
    ((isOpen_set_pi Set.finite_univ fun _ _ => L.isOpen_of_mem_nhds (stab_mem u)).inter ((isOpen_discrete {1}).preimage c))
    ⟨x, fun j _ => fix j, (Kron.EulerLocalisation.kuhn_eq x v _).trans <| (ω_base v z (List.forall_mem_ofFn_iff.2 fix) 1).trans <|
      (Kron.EulerLocalisation.kuhn_eq x 1 _).symm.trans ((congrArg _ (funext fun _ => mul_one _)).trans one)⟩
  exact ⟨t, U, u, fun j => t1 j trivial, t2⟩

theorem isTrace [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [ne : Nonempty V] {Φ : Sys (ZMod p) N V A} (v : Φ.Valid) (vec : IsVec p N)
    (E : A → Sc p (Y × Q)) (add : ∀ s, ∀ a ∈ Φ.sub s, ∀ b ∈ Φ.sub s, E (a + b) = E a + E b) (bij : ∀ s, Set.BijOn E (Φ.sub s) .univ)
    (null : ∀ s, Φ.null s = ⊥) (τ : N → Y → Q) (de : ∀ y, DenseRange (τ · y))
    (ρ : ∀ γ s, ∀ a ∈ Φ.sub s, ∀ y x, (E (Φ.ρ γ a)).1 (y, τ γ y + x) = (E a).1 (y, x))
    (fr : V → C(Y, Aff r)) (hfr : ∀ γ i y, fr (Φ.act γ i) y = ⟨τ γ y, 1⟩ * fr i y) : Tr Φ D.g fun s a => D.ptr (s.map fr) (E a) := by
  obtain ⟨i⟩ := ne
  obtain ⟨e, ad⟩ := D.adic
  have := vec.1
  have mul (γ δ y) : τ (γ * δ) y = τ γ y + τ δ y := by simpa [hfr, ← add_assoc] using congrArg (fun i => (fr i y).v) (v.act_mul γ δ i)
  have one (y) : τ 1 y = 0 := by simpa using mul 1 1 y
  have ct (γ) : Continuous (τ γ) := Continuous.congr (f := fun y => (fr (Φ.act γ i) y).v - (fr i y).v) (by fun_prop) (by simp [hfr])
  let Ψ : Sys (ZMod p) N V (Y × Q → ZMod p) := ⟨Φ.act, fun γ h z => h (z.1, z.2 - τ γ z.1), fun _ => schwartzFunctions₃ _ _, fun _ => ⊥⟩
  have w : Ψ.Valid := ⟨v.act_one, v.act_mul, v.free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [Ψ, one], by simp [Ψ, mul, sub_sub],
    by simp [Ψ], by simp [Ψ], fun γ _ _ m => comp_mem_schwartz_of_isProperMap m (Homeomorph.isProperMap
      ⟨⟨fun z : Y × Q => (z.1, z.2 - τ γ z.1), fun z => (z.1, z.2 + τ γ z.1), fun _ => by simp, fun _ => by simp⟩, by dsimp; fun_prop, by dsimp; fun_prop⟩),
    by rintro _ _ _ rfl; rfl⟩
  have bot (Z : Type) : vanish (ZMod p) (ZMod p) (.univ : Set Z) = ⊥ := eq_bot_iff.2 fun f m => funext fun z => m z trivial
  have k : ArtinAllFields.Cx.IsAffSys p Ψ (schwartzFunctions₃ _ Y) .univ id τ := ⟨by simp, w, fun _ _ _ => rfl, fun _ => tests_schwartzFunctions.symm, fun _ => (bot _).symm,
    loc_compact_Haus_tot_disc_of_zero_dim, fun f m U u => ⟨(LocallyConstant.indicator ⟨f, m.1⟩ u).2, m.2.mono (by simp)⟩,
    fun f m => ⟨_, m.2, subset_tsupport f⟩, ct, fun y => ⟨vec.2, (mul · · y), de y⟩⟩
  have T := k.isTrace ad (fun y s => D.t (s.map (fr · y))) (fun y =>
    { nil := D.deg _ (by simp), dist := fun _ _ => D.dist _, deg := fun s l => D.deg _ (by simpa)
      supp := fun s U _ _ dj => by rw [show U = ∅ by simpa [ArtinAllFields.Cx.transSite] using dj]; exact (D.dist _).empty
      sym := by rintro _ ⟨γ, rfl⟩ s U - u; simpa [Ψ, comp_def, hfr] using D.sym ⟨τ γ y, 1⟩ (s.map (fr · y)) U u
      closed := fun s U _ u => by rw [← D.closed (s.map (fr · y)) U u, ArtinSoluble.Z.K.cob_map] })
    (fun s U u => (IsLocallyConstant.iff_continuous _).2 (by simpa [comp_def] using D.t_lc (s.map fr) u)) fun y => by
      obtain ⟨t, U, u, fix, e⟩ := D.unit' (fr i y) (de y)
      have this (l : List N) : τ l.prod y = (l.map (τ · y)).sum := by induction l <;> simp [*]
      exact ⟨i, t, U, u, fix, by rw [ArtinAllFields.Cx.torus, Kron.kuhn_map _ _ (D.t · U)]; simp [Ψ, hfr, this, e]⟩
  have E0 : E 0 = 0 := by simpa using add [] 0 (zero_mem _) 0 (zero_mem _)
  have eqv (γ s a) (m : a ∈ Φ.sub s) : (E (Φ.ρ γ a)).1 = Ψ.ρ γ (E a).1 := funext fun z => by simpa using ρ γ s a m z.1 (z.2 - τ γ z.1)
  have mp : Φ.IsMap Ψ id id fun a => (E a).1 := ⟨fun _ _ => rfl, fun s _ => linOn_of_add fun a x b y => by rw [add s a x b y]; rfl,
    fun γ s _ => eqv γ s, fun _ _ a _ => (E a).2, by simp +contextual [null, E0]⟩
  have su {s} {P : _ → Prop} (k : ∀ a ∈ Φ.sub s, P (E a).1) (h) (m : h ∈ Ψ.sub s) : P h := by
    obtain ⟨a, ma, e⟩ := (bij s).2.2 (Set.mem_univ ⟨h, m⟩); simpa [e] using k a ma
  let I (s) := invFunOn (fun a => (E a).1) (Φ.sub s)
  have hI {s a} (m : a ∈ Φ.sub s) : I s (E a).1 = a := (Subtype.val_injective.comp_injOn (bij s).2.1).leftInvOn_invFunOn m
  have co : Ψ.IsCo fun s h => Φ.of s (I s h) := ⟨by simp, fun s => linOn_of_add (su fun a x => su fun b y => by
      rw [← Submodule.coe_add, ← add s a x b y, hI x, hI y, hI (add_mem x y), (Φ.isCo_of.lin s).add a x b y]),
    by rintro s _ _ rfl; exact Sys.of_null (by simpa [null, E0] using hI (zero_mem (Φ.sub s))),
    fun γ s => su fun a m _ => by rw [← eqv γ s a m, hI m, hI (v.sub_act γ s a m), v.of_act γ m]⟩
  have li := LinearMap.congr_fun (Sys.hom_ext (f := (Ψ.desc fun s h => Φ.of s (I s h)) ∘ₗ Φ.map Ψ id fun a => (E a).1) (g := .id) fun s _ a m => by
    simp [mp.map_of m, co.desc_of (E a).2, hI m])
  have ri := LinearMap.congr_fun (Sys.hom_ext (f := (Φ.map Ψ id fun a => (E a).1) ∘ₗ Ψ.desc fun s h => Φ.of s (I s h)) (g := .id) fun s _ => su fun a m => by
    simp [mp.map_of m, co.desc_of (E a).2, hI m])
  have bi : Bijective (Φ.map Ψ id fun a => (E a).1) := bijective_iff_has_inverse.2 ⟨Ψ.desc fun s h => Φ.of s (I s h), li, ri⟩
  let q := (vanish (ZMod p) (ZMod p) (.univ : Set Y)).mkQ ∘ₗ (schwartzFunctions₃ _ Y).subtype
  have qi : Injective q := (LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans (bot Y))).comp Subtype.val_injective
  have val (s a) : ((vanish (ZMod p) (ZMod p) .univ).mkQ fun y => integ (D.t (List.map (fr · (id y)) s)) fun x => (E a).1 (y, x)) = q (D.ptr (s.map fr) (E a)) :=
    congrArg (Submodule.mkQ _) (funext fun y => by simp [comp_def]; rfl)
  have ic : Φ.IsCo fun s a => D.ptr (s.map fr) (E a) := ⟨fun a => qi ((val [] a).symm.trans (T.1.1 _)),
    fun s => linOn_of_add fun a x b y => by rw [add s a x b y, map_add], by simp +contextual [null, E0],
    fun γ s a m _ => qi (by rw [← val, ← val, eqv γ s a m]; exact T.1.4 γ s _ (E a).2 (w.sub_act γ s _ (E a).2))⟩
  have dm := desc_map mp T.1 ic q fun s a _ => by rw [List.map_id]; exact val s a
  have cm := (mp.isHom v w).comm
  refine .of_trace ⟨ic, fun s l a _ => qi ((val s a).symm.trans (T.deg s l _ (E a).2)), by simp, fun s a _ => qi ?_, fun x cl z => ?_, fun f _ => ?_⟩ v
  · simp only [ArtinSoluble.Z.K.map_cob, ← val]; exact T.closed s _ (E a).2
  · obtain ⟨y, e⟩ := bi.2.exists.1 (T.inj _ (by rw [cm x, cl, map_zero]) (by rw [dm, z, map_zero]))
    exact ⟨y, bi.1 (by rw [← e, cm])⟩
  · obtain ⟨x, cl, e⟩ := bi.2.exists.1 (T.surj (q f) ⟨f, f.2, rfl⟩)
    exact ⟨x, bi.1 (by rw [← cm, cl, map_zero]), qi (by rw [← e, dm])⟩

end Frame
end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
