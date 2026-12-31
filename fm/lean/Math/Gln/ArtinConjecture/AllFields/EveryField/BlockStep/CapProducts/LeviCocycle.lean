import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.Main
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.TopClass
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx Lc _root_.ArtinAllFields.Cx.Blk _root_.ArtinAllFields.Cx.End EndMap AffineBundleTrace Topology Matrix
variable {p n q g : ℕ} [Fact p.Prime] [NeZero q] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q}
open ArtinAllFields.Zeta (latOne IsBasis Chr Hyp)
open ArtinAllFields.Zeta.RankOneChains (Pic)
variable {r : ℕ} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

variable (S) in
def ta (τ : Chr q K) (x : Kˣ) : ZMod q := (τ (part S (princ x))).toAdd

theorem exists_coords (lev : IsLev p S) (ba : IsBasis S u 0 τ ψ) : ∃ l : S.unit K → Fin r → ℤ, (∀ x y, l (x * y) = l x + l y) ∧ (∀ x a, l x a = ta S (τ a.succ) x) ∧
    ∀ θ : Kˣ → ZMod q, (∀ x, ∀ y ∈ S.unit K, θ (x * y) = θ x + θ y) → ∀ x ∈ S.unit K, θ x = ∑ a, θ (u a) * ta S (τ a) x := by
  obtain rfl : r = Zeta.rk S := by cases ba; assumption
  have du := ArtinAllFields.Zeta.RankOneChains.RankOneCoordinates.dual lev ba
  have mem (a) : u a ∈ S.unit K := Zeta.RankOneChains.sUnit_princ.1 (ba.unit a)
  obtain ⟨N, un, ex⟩ : ∃ N : ℕ, (N : ZMod p) ≠ 0 ∧ ∀ x : S.unit K, ∃ l : Fin (Zeta.rk S) → ℤ, (x.1 / u 0 ^ (ta S (τ 0) x).val) ^ N = ∏ a, u a.succ ^ l a :=
    ⟨_, du.index, fun x => Subgroup.exists_of_mem_closure_range (u ∘ Fin.succAbove 0) _ (Subgroup.pow_relIndex_mem _ <| Subgroup.mem_inf.2 ⟨div_mem x.2 (pow_mem (mem 0) _),
      Multiplicative.toAdd.injective (by simp [Zeta.RankOneChains.onK, ba.dual, ta])⟩)⟩
  choose l e using ex
  obtain ⟨c, hc⟩ : ∃ c : ZMod q, c * N = 1 := by
    obtain ⟨j, rfl⟩ := ba.pow
    exact ((ZMod.isUnit_iff_coprime ..).2 ((Fact.out : p.Prime).coprime_pow_of_not_dvd (mt (ZMod.natCast_eq_zero_iff ..).2 un))).exists_left_inv
  have key (θ : Kˣ → ZMod q) (h : ∀ x, ∀ y ∈ S.unit K, θ (x * y) = θ x + θ y) (x : S.unit K) : θ x = θ (u 0) * ta S (τ 0) x + c * ∑ a, l x a * θ (u a.succ) := by
    have : (x / ⟨_, mem 0⟩ ^ (ta S (τ 0) x).val) ^ N = ∏ a, ⟨_, mem a.succ⟩ ^ l x a := Subtype.ext (by simpa using e x)
    replace := congrArg (fun y => (MonoidHom.mk' (fun x : S.unit K => Multiplicative.ofAdd (θ x)) (fun x y => by rw [← ofAdd_add, ← h x y y.2]; rfl) y).toAdd) this
    simp only [map_pow, map_div, map_prod, map_zpow] at this
    simp at this
    linear_combination c * this - (θ x - θ (u 0) * ta S (τ 0) x) * hc
  have val (x a) : c * l x a = ta S (τ a.succ) x := by rw [key (ta S (τ a.succ)) (by simp [ta])]; simp [ta, ba.dual]
  refine ⟨fun x a => c.val * l x a, fun x y => funext fun a => ?_, by simpa using val, fun θ h x m => ?_⟩
  · have pw (x : S.unit K) : ∏ a, u a.succ ^ (l x a * q) = (x.1 ^ q) ^ N := by
      simp only [_root_.zpow_mul, zpow_natCast, Finset.prod_pow, ← e]
      rw [pow_right_comm, div_pow x.1, pow_right_comm (u 0), ba.root, one_pow, div_one]
    have : ∏ a, u a.succ ^ (l (x * y) a * q - (l x a * q + l y a * q)) = 1 := by
      simp only [_root_.zpow_sub, _root_.zpow_add, Finset.prod_mul_distrib, Finset.prod_inv_distrib, pw, Subgroup.coe_mul, mul_pow, mul_inv_cancel]
    rw [Fintype.prod_eq_mul_prod_compl a, mul_eq_one_iff_eq_inv] at this
    have := du.free a _ (Set.mem_of_eq_of_mem this (Subgroup.inv_mem _ (Subgroup.prod_mem _ fun b m => Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem _ (by simpa using m))) _)))
    exact mul_right_cancel₀ (NeZero.ne (q : ℤ)) (by rw [Pi.add_apply]; linear_combination c.val * this)
  rw [key θ h ⟨x, m⟩, Fin.sum_univ_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [← val ⟨x, m⟩]; ring)

variable (p S k) in
structure Good {Z : Type} (φ : LeviBlockGroup n (Af K) → Z) : Prop where
  sm : IsLocallyConstant φ
  inv : ∀ j ∈ stab k, j.2 ∈ latOne p S → ∀ m, φ (m * j) = φ m

namespace Good
variable {Z Z' Z'' ι : Type} {φ : LeviBlockGroup n (Af K) → Z} {φ' : LeviBlockGroup n (Af K) → Z'}
theorem const (z : Z) : Good p S k fun _ => z := ⟨.const z, by simp⟩
theorem bind (a : Good p S k φ) {F : Z → _ → Z'} (b : ∀ z, Good p S k (F z)) : Good p S k fun m => F (φ m) m :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun m => ((a.1.eventually_eq m).and ((b (φ m)).1.eventually_eq m)).mono fun _ h => by rw [h.1, h.2],
    fun j i l m => by rw [a.2 j i l, (b _).2 j i l]⟩
theorem map (a : Good p S k φ) (f : Z → Z') : Good p S k fun m => f (φ m) := a.bind fun z => const (f z)
theorem op (f : Z → Z' → Z'') (a : Good p S k φ) (b : Good p S k φ') : Good p S k fun m => f (φ m) (φ' m) := a.bind fun z => b.map (f z)
theorem list {φ : ι → _ → Z} (a : ∀ i, Good p S k (φ i)) : ∀ t : List ι, Good p S k fun m => t.map (φ · m)
  | [] => const []
  | i :: t => op List.cons (a i) (list a t)
theorem sum [AddCommMonoid Z] {φ : ι → _ → Z} (a : ∀ i, Good p S k (φ i)) (s) : Good p S k fun m => ∑ i ∈ s, φ i m := by simpa using (list a s.toList).map List.sum
theorem left (a : Good p S k φ) (x) : Good p S k fun m => φ (x * m) := ⟨a.1.comp_continuous (continuous_const_mul x), fun j i l m => by rw [← mul_assoc, a.2 j i l]⟩
theorem lat : Good p S k fun m => (m.2 : GA K 1 ⧸ latOne p S) :=
  have : DiscreteTopology (GA K 1 ⧸ latOne p S) := QuotientGroup.discreteTopology (isOpen_cong.preimage (continuous_part Sᶜ))
  ⟨(IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_snd), fun _ _ l _ => QuotientGroup.mk_mul_of_mem _ l⟩
end Good

variable (k) in
def kL (γ : LeviBlockGroup n K) (m : LeviBlockGroup n (Af K)) : ZMod q := k (levi γ) (levi m)
variable (X S k) in
def leviCocycleAtClass (γ : LeviBlockGroup n K) (m : LeviBlockGroup n (Af K)) : ZMod q := kL k γ (m.1, (m.2 : Pic X S).out)
def sc : Kˣ →* LeviBlockGroup n K := .prod 1 (GeneralLinearGroup.scalar (Fin 1))

theorem pic_em (γ : LeviBlockGroup n K) (m) : ((em X γ * m).2 : Pic X S) = m.2 :=
  (congrArg _ (Zeta.RankOneChains.RankOneCoordinates.comm (X.emb γ.2) m.2)).trans (QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_sup_right ⟨_, rfl⟩))

variable (X k) in
theorem exists_frame (lev : IsLev p S) : ∃ Y : LeviBlockGroup n (Af K) → Kˣ, Good p S k Y ∧ (∀ m, ∃ j ∈ latOne p S, em X (sc (Y m)) * m = (m.1, (m.2 : Pic X S).out) * (1, j)) ∧
    ∀ γ m, Y (em X γ * m) * γ.2.det / Y m ∈ S.unit K := by
  have _n : (latOne p S).Normal := ⟨fun a m g => by rwa [Zeta.RankOneChains.RankOneCoordinates.comm g, mul_inv_cancel_right]⟩
  have ex (x : GA K 1 ⧸ latOne p S) : ∃ y, ↑(X.emb (GeneralLinearGroup.scalar (Fin 1) y)) * x = ↑(Subgroup.quotientMapOfLE le_sup_left x : Pic X S).out := by
    induction x using QuotientGroup.induction_on with | H x
    obtain ⟨⟨_, m⟩, e⟩ := QuotientGroup.mk_out_eq_mul (latOne p S ⊔ X.emb.range) x
    obtain ⟨j, l, _, ⟨γ, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m
    obtain ⟨y, rfl⟩ := Zeta.RankOneChains.RankOneCoordinates.exists_scalar γ
    exact ⟨y, by rw [Subgroup.quotientMapOfLE_apply_mk, e, ← mul_assoc, Zeta.RankOneChains.RankOneCoordinates.comm (x * j), ← mul_assoc, QuotientGroup.mk_mul_of_mem _ l]; rfl⟩
  choose Y e using ex
  refine ⟨_, Good.lat.map Y, fun m => ⟨_, QuotientGroup.eq.1 (e m.2).symm, Prod.ext (by simp [EndMap.em, sc]) (mul_inv_cancel_left ..).symm⟩, fun γ m => ?_⟩
  have := (e (em X γ * m).2).trans ((congrArg (fun c : Pic X S => (c.out : GA K 1 ⧸ latOne p S)) (pic_em γ m)).trans (e m.2).symm)
  obtain ⟨y, h⟩ := Zeta.RankOneChains.RankOneCoordinates.exists_scalar γ.2
  rw [← Zeta.RankOneChains.RankOneCoordinates.emb_mem X lev, map_div, map_div, ← QuotientGroup.eq_iff_div_mem, map_mul, map_mul, ← h, Zeta.RankOneChains.RankOneCoordinates.det_scalar, h]
  exact mul_right_cancel ((mul_assoc (G := GA K 1 ⧸ latOne p S) _ (X.emb γ.2) m.2).trans this)

variable (X k) in
theorem exists_int (lev : IsLev p S) (ba : IsBasis S u 0 τ ψ) (a : Fin r) : ∃ L : LeviBlockGroup n K → _ → ℤ, (∀ γ, Good p S k (L γ)) ∧ (∀ γ δ m, L (γ * δ) m = L γ (em X δ * m) + L δ m) ∧
    ∀ γ m, L γ m = ta S (τ a.succ) γ.2.det := by
  classical
  obtain ⟨l, add, val, -⟩ := exists_coords lev ba
  obtain ⟨Y, g, -, mem⟩ := exists_frame X k lev
  refine ⟨_, fun γ => Good.op (fun x y => (if h : x * γ.2.det / y ∈ S.unit K then l ⟨_, h⟩ a else 0) - (ta S (τ a.succ) x).val + (ta S (τ a.succ) y).val) (g.left (em X γ)) g,
    fun γ δ m => ?_, fun γ m => by simp [mem, val, ta]; ring⟩
  simp only [mem, dif_pos]
  rw [show (⟨_, mem (γ * δ) m⟩ : S.unit K) = ⟨_, mem γ (em X δ * m)⟩ * ⟨_, mem δ m⟩ from Subtype.ext (by simp [div_eq_mul_inv, mul_assoc]), add, map_mul, mul_assoc, Pi.add_apply]; ring

variable {M : ℕ} {B : Sh.Blk (n + 1) M K} {ζ : K} (co : Sh.Meta.IsCocycle X S B ζ k) {G : Type} [Group G] {𝔅 : Set (GA K n × G × R)} (ab : Absorbs p S 𝔅 (stab k))

include ab in
theorem Absorbs.lat {j} (l : j ∈ latOne p S) : (1, j) ∈ stab k := by
  simpa [pm, part_part, part_mul_compl] using mul_mem (ab.snd j) (ab.off (1, part Sᶜ j) ⟨one_mem _, l⟩)

include co

theorem good_kL (γ) : Good p S k (kL k γ) := ⟨(co.smooth _).comp_continuous continuous_levi, fun j l _ m => by simp only [kL, map_mul, l _]⟩
theorem kL_mul (γ δ m) : kL k (γ * δ) m = kL k γ (em X δ * m) + kL k δ m := by simp only [kL, map_mul, co.mul, emb_levi]; rfl
theorem kP_mul_fst_cocycle (g) (δ : LeviBlockGroup n K) (m) : leviCocycleAtClass X S k (g * δ.1, 1) m = leviCocycleAtClass X S k (g, 1) (em X δ * m) + leviCocycleAtClass X S k (δ.1, 1) m := by
  simp only [leviCocycleAtClass, pic_em]; simpa [EndMap.em] using kL_mul co (g, 1) (δ.1, 1) (m.1, _)

include ab

theorem good_at (γ ℓ) : Good p S k fun m => kL k γ (m.1, ℓ) := ⟨(good_kL co γ).1.comp_continuous (continuous_fst.prodMk continuous_const), fun ⟨a, b⟩ i l m => by
  simpa using (good_kL co γ).2 _ (mul_mem i (ab.lat (inv_mem l))) (by simp) (m.1, ℓ)⟩
theorem good_leviCocycleAtClass (γ) : Good p S k (leviCocycleAtClass X S k γ) := (Good.lat.bind fun x => good_at co ab γ (Subgroup.quotientMapOfLE le_sup_left x : Pic X S).out :)

variable (lev : IsLev p S)
include lev

theorem kL_mul_sc_of_mem_unit {y} (h : y ∈ S.unit K) (γ m) : kL k (γ * sc y) m = kL k γ m + kL k (sc y) m := by
  have l := (Zeta.RankOneChains.RankOneCoordinates.emb_mem X lev).2 h
  rw [kL_mul co, ← (good_kL co γ).2 _ (ab.lat l) l m]
  exact congrArg (kL k γ · + _) (Prod.ext (by simp [EndMap.em, sc]) (Zeta.RankOneChains.RankOneCoordinates.comm ..))

theorem kP_em_mul_of_mem_unit {y} (h : y ∈ S.unit K) (γ m) : leviCocycleAtClass X S k (sc y) (em X γ * m) = leviCocycleAtClass X S k (sc y) m := by
  have := kL_mul_sc_of_mem_unit co ab lev h (γ.1, 1) (m.1, (m.2 : Pic X S).out)
  rw [show (γ.1, 1) * sc y = sc y * (γ.1, 1) by simp [sc], kL_mul co, add_comm, add_right_inj] at this
  simp only [leviCocycleAtClass, pic_em]; simpa [EndMap.em] using this

theorem exists_cob (ba : IsBasis S u 0 τ ψ) : ∃ φ, Good p S k φ ∧
    ∀ γ m, kL k γ m = leviCocycleAtClass X S k (γ.1, 1) m + ∑ a, leviCocycleAtClass X S k (sc (u a)) m * ta S (τ a) γ.2.det + φ (em X γ * m) - φ m := by
  obtain ⟨-, -, -, sum⟩ := exists_coords lev ba
  obtain ⟨Y, g, fr, mem⟩ := exists_frame X k lev
  refine ⟨_, g.bind fun y => Good.op (· - ·) (.sum (fun a => (good_leviCocycleAtClass co ab (sc (u a))).map (· * ta S (τ a) y)) .univ) (good_kL co (sc y)), fun γ m => ?_⟩
  have a := kL_mul co (sc (Y (em X γ * m))) γ m
  have b := sum (fun y => leviCocycleAtClass X S k (sc y) m) (fun x y h => by rw [map_mul]; exact kL_mul_sc_of_mem_unit co ab lev h ..) _ (mem γ m)
  obtain ⟨j, l, e⟩ := fr m
  obtain ⟨y, h⟩ := Zeta.RankOneChains.RankOneCoordinates.exists_scalar γ.2
  rw [show sc (Y (em X γ * m)) * γ = (γ.1, 1) * sc (Y (em X γ * m) * γ.2.det / Y m) * sc (Y m) by
    rw [mul_assoc, ← map_mul, div_mul_cancel, ← h, Zeta.RankOneChains.RankOneCoordinates.det_scalar]; exact Prod.ext (by simp [sc]) (by simp [sc, h]),
    kL_mul co, e, (good_kL co _).2 _ (ab.lat l) l, kL_mul_sc_of_mem_unit co ab lev (mem γ m), ← leviCocycleAtClass, ← leviCocycleAtClass, b] at a
  simp only [kP_em_mul_of_mem_unit co ab lev (Zeta.RankOneChains.sUnit_princ.1 (ba.unit _)), ta, map_mul, map_div, toAdd_mul, toAdd_div, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at a ⊢
  linear_combination -a

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
