import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.InertiaEigenvectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  (F : Frame K) {σ : Emb p K} {δ δ' χ ψ : Kˣ →ₜ* Rˣ} {x s X Y : Per p R} {k : Emb p K → ℕ} {n : ℕ} {c : weil K → Unit → Per p R}

theorem nat_ind {ι : Type} [Finite ι] [DecidableEq ι] {P : (ι → ℕ) → Prop} (zero : P 0) (succ : ∀ k i, P k → P (k + Pi.single i 1)) (k) : P k := by
  simpa using Pi.single_induction (fun j : ι → ℕ => ∀ k, P k → P (k + j)) k (by simp) (fun _ _ a b k h => add_assoc k _ _ ▸ b _ (a k h))
    (fun i n k h => by
      induction n with
      | zero => simpa
      | succ n ih => rw [Pi.single_add, ← add_assoc]; exact succ _ _ ih) 0 zero

variable (p R) in
include p in
theorem char0 : CharZero R :=
  have := NormOneClass.nontrivial (G := R)
  charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) R).injective

variable (p R) in
include p in
theorem unit_nat (h : n ≠ 0) : IsUnit (n : R) := map_natCast (algebraMap (PadicAlgCl p) R) n ▸ (Nat.cast_ne_zero.2 h).isUnit.map _

variable (R) in
def xz (m : Emb p K → ℤ) : Kˣ →ₜ* Rˣ := ∏ σ, emb R σ ^ m σ

theorem xz_add (m m' : Emb p K → ℤ) : xz R (fun σ => m σ + m' σ) = xz R m * xz R m' := by simp only [xz, zpow_add, Finset.prod_mul_distrib]
theorem xz_neg (m : Emb p K → ℤ) : xz R (-m ·) = (xz R m)⁻¹ := by simp only [xz, zpow_neg, Finset.prod_inv_distrib]
theorem wt_xz (m : Emb p K → ℤ) : wt (xz R m) σ = m σ := wt_prod_char m σ

theorem xz_apply (m : Emb p K → ℤ) (u) : (xz R m u : R) = algebraMap _ R (mono m u) := by
  let e : (Kˣ →ₜ* Rˣ) →* Rˣ := .mk' (· u) fun _ _ => rfl
  have : ∀ σ : Emb p K, e (emb R σ) = Units.map (algebraMap (PadicAlgCl p) R).toMonoidHom (Units.map σ.toMonoidHom u) := fun _ => rfl
  change (e _ : R) = _
  rw [xz, mono, map_prod, map_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun σ _ => by rw [map_zpow, this, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl

theorem shift_iff : Shift k δ' δ ↔ δ' = δ * xz R (k ·) := by
  simp only [Shift, ContinuousMonoidHom.ext_iff, Units.ext_iff, ContinuousMonoidHom.mul_apply, Units.val_mul, xz_apply, mono, zpow_natCast]

theorem shift_one : Shift (Pi.single σ 1) δ' δ ↔ δ' = δ * emb R σ := by simp [shift_iff, xz, Pi.single_apply]
theorem shift_wt (h : Shift k δ' δ) (σ) : wt δ' σ = wt δ σ + k σ := by rw [shift_iff.1 h, wt_mul, wt_xz, Int.cast_natCast]

theorem shift_split {j} (h : Shift (k + j) δ' δ) : ∃ χ, Shift k χ δ ∧ Shift j δ' χ :=
  ⟨_, shift_iff.2 rfl, by rw [shift_iff, mul_assoc, ← xz_add]; exact shift_iff.1 h⟩

structure Eig (χ : Kˣ →ₜ* Rˣ) (X : Per p R) : Prop where
  smul : ∀ w : weil K, w.1 • X = (χ (recip w) : R) • X
  emb : IsEmbedding (X * ·)

namespace Eig
theorem one : Eig (1 : Kˣ →ₜ* Rˣ) 1 := ⟨fun w => by simp, by simp only [one_mul]; exact .id⟩
theorem mul (a : Eig χ X) (b : Eig ψ Y) : Eig (χ * ψ) (X * Y) :=
  ⟨fun w => by rw [smul_mul', a.1, b.1, smul_mul_smul_comm]; rfl, by simp only [mul_assoc]; exact a.2.comp b.2⟩
theorem pow (a : Eig χ X) : ∀ n : ℕ, Eig (χ ^ n) (X ^ n)
  | 0 => by simpa only [pow_zero] using one
  | n + 1 => by simpa only [pow_succ] using (a.pow n).mul a

theorem characterCoboundary_eigen_mul (a : Eig χ X) (w) : dd δ w (X * x) = X * dd (δ * χ) w x := by simp [characterCoboundary_apply, a.1, mul_sub, mul_smul]

theorem mem (a : Eig χ X) : (fun w _ => X * c w ()) ∈ Z1 (ofChar δ) ↔ c ∈ Z1 (ofChar (δ * χ)) := by
  rw [mem_oneCocycles_ofChar, mem_oneCocycles_ofChar]
  exact and_congr a.2.continuous_iff.symm (forall₂_congr fun v w => .trans (by simp [a.1, mul_add, mul_smul]) a.2.injective.eq_iff)

theorem mem_of (a : Eig χ X) {b} (hb : b ∈ Z1 (ofChar δ)) (h : ∀ w, b w () - dd δ w x = X * c w ()) : c ∈ Z1 (ofChar (δ * χ)) ∧
    cls (ofChar δ) (fun w _ => X * c w ()) = cls _ b := by
  rw [← a.mem, show (fun w _ => X * c w ()) = b - cob (ofChar δ) fun _ => x by ext w ⟨⟩; simp [← h, cob_char], cls_sub hb (cob_mem ..),
    (cls_eq_zero (cob_mem ..)).2 ⟨_, rfl⟩]
  exact ⟨sub_mem hb (cob_mem ..), sub_zero _⟩

theorem mem_cob (a : Eig χ X) (h : ∀ w, dd δ w x = X * c w ()) : c ∈ Z1 (ofChar (δ * χ)) := (a.mem_of (x := -x) (zero_mem _) fun w => by simp [h]).1
end Eig

theorem cls_zero_iff (h : c ∈ Z1 (ofChar δ)) : cls (ofChar δ) c = 0 ↔ ∃ x, ∀ w, dd δ w x = c w () := by
  simp only [cls_eq_zero h, funext_iff, cob_char]
  exact ⟨fun ⟨_, h⟩ => ⟨_, (h · ())⟩, fun ⟨x, h⟩ => ⟨fun _ => x, fun w _ => h w⟩⟩

variable (R) in
def lk (k : Emb p K → ℕ) : Per p R := ∏ σ, F.ell R σ ^ k σ
theorem ellMonomial_single : lk R F (Pi.single σ 1) = F.ell R σ := by simp [lk, Pi.single_apply]
theorem ellMonomial_add (j) : lk R F (k + j) = lk R F k * lk R F j := by simp [lk, pow_add, Finset.prod_mul_distrib]

theorem shift_cls (h : Shift k δ' δ) (m : c ∈ Z1 (ofChar δ')) : F.shift h (cls _ c) = cls _ fun w _ => lk R F k * c w () :=
  ((F.isPeriod h).mul_cls m).trans (congrArg _ (by ext; simp [Matrix.mulVec, dotProduct, lk]))

theorem polar_iff : F.IsPolar (δ * emb R σ ^ n) σ n s c ↔ ∀ w, dd δ w s = F.ell R σ ^ n * c w () := forall_congr' fun w => by
  rw [eq_comm, characterCoboundary_apply, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, emb_apply, ← map_pow,
    mul_assoc, ← map_mul, mul_inv_cancel₀ (by simp), map_one, mul_one]

theorem wt_twist : wt ⇑(δ * emb R σ ^ n) σ = wt δ σ + n := by rw [wt_mul, wt_pow, wt_emb, if_pos rfl, mul_one]

def val (σ : Emb p K) : Per p R →ₐ[R] R := fontaineHom.comp (MulSemiringAction.toAlgHom R _ (F.pt σ))
theorem fontaineMap_pt_smul_eq_val : fontaineMap (F.pt σ • x) = val F σ x := rfl

variable (hp : p ≠ 2)
include hp

variable (R σ) in
theorem eig_ell : Eig (emb R σ) (F.ell R σ) := ⟨F.smul_ell σ, (F.isClosedEmbedding_mul hp σ).1⟩

variable (R k) in
theorem eig_prod (T : Finset (Emb p K)) : Eig (∏ σ ∈ T, emb R σ ^ (k σ : ℤ)) (∏ σ ∈ T, F.ell R σ ^ k σ) :=
  Finset.prod_hom_rel .one fun σ _ _ => by rw [zpow_natCast]; exact ((eig_ell R F σ hp).pow _).mul

variable (R k) in
theorem eigen_ellMonomial : Eig (xz R (k ·)) (lk R F k) := eig_prod R F k hp _

theorem val_ell : val F σ (F.ell R σ) = 0 := by rw [← fontaineMap_pt_smul_eq_val, F.fontaineMap_smul_ell hp, (F.per_eq_zero hp σ σ).2 rfl, map_zero]

theorem val_prod (T : Finset (Emb p K)) : val F σ (∏ τ ∈ T, F.ell R τ ^ k τ) = cp p R (∏ τ ∈ T, F.per σ τ ^ k τ) := by
  simp only [map_prod, map_pow, ← F.fontaineMap_smul_ell hp, fontaineMap_pt_smul_eq_val]

theorem per_prod (T : Finset (Emb p K)) : ∏ τ ∈ T, F.per σ τ ^ k τ = 0 ↔ σ ∈ T ∧ k σ ≠ 0 := by simp [Finset.prod_eq_zero_iff, F.per_eq_zero hp]

theorem exists_polar (h : wt δ σ = 0) (n : ℕ) : ∃ s, (∀ w, F.ell R σ ^ n ∣ dd δ w s) ∧ val F σ s = 1 := by
  obtain _ | n := n
  · exact ⟨1, by simp⟩
  induction n with
  | zero => rw [pow_one]; exact (h0 F hp 1).2 (by rw [h, zero_mul])
  | succ n ih =>
    choose s d v using ih
    choose c e using d
    have E := (eig_ell R F σ hp).pow (n + 1)
    obtain ⟨f, k⟩ := h1 F σ (δ * emb R σ ^ (n + 1)) hp
    obtain ⟨a, t, -, b, -⟩ := k ⟨fun w _ => c w, E.mem_cob e⟩
    obtain ⟨x, d⟩ := a.1 (b.trans ((Ideal.Quotient.eq_zero_iff_dvd ..).2 (by rw [wt_twist, h, zero_add]; exact (unit_nat p R n.succ_ne_zero).dvd)))
    exact ⟨s - F.ell R σ ^ (n + 1) * x, fun w => by rw [map_sub, E.characterCoboundary_eigen_mul, e, ← mul_sub, pow_succ]; exact mul_dvd_mul_left _ (d w), by simp [v, val_ell F hp]⟩

omit hp in
theorem Eig.cancel (E : Eig χ X) {w} (d : X * Y ∣ dd δ w (X * x)) : Y ∣ dd (δ * χ) w x :=
  d.imp fun _ e => E.2.injective (by rwa [E.characterCoboundary_eigen_mul, mul_assoc] at e)

theorem polar_unique (h : wt δ σ = 0) (d : ∀ w, F.ell R σ ^ n ∣ dd δ w s) (v : val F σ s = 0) : F.ell R σ ^ n ∣ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at d ⊢
    obtain ⟨x, rfl⟩ := ih fun w => dvd_of_mul_right_dvd (d w)
    have := fun w => ((eig_ell R F σ hp).pow n).cancel (d w)
    refine mul_dvd_mul_left _ ?_
    obtain rfl | n0 := eq_or_ne n 0
    · exact h0_inj F hp this (by rwa [pow_zero, one_mul] at v)
    · exact dvd_of_regular F hp this (by rw [wt_twist, h, zero_add]; exact (unit_nat p R n0).isRegular)

theorem ellMonomial_dvd_of_dvd_coboundary (r : ∀ σ, ∀ i < k σ, IsRegular (wt δ σ + i)) (d : ∀ w, lk R F k ∣ dd δ w x) : lk R F k ∣ x := by
  induction k using nat_ind with
  | zero => simp [lk]
  | succ k σ ih =>
    rw [ellMonomial_add, ellMonomial_single] at d ⊢
    obtain ⟨x, rfl⟩ := ih (fun τ i l => r τ i (Nat.lt_add_right _ l)) fun w => dvd_of_mul_right_dvd (d w)
    exact mul_dvd_mul_left _ (dvd_of_regular F hp (fun w => (eigen_ellMonomial R F k hp).cancel (d w)) (by rw [shift_wt (shift_iff.2 rfl)]; exact r _ _ (by simp)))

theorem polar_mem (h : F.IsPolar δ σ n s c) : c ∈ Z1 (ofChar δ) := by
  obtain ⟨δ, rfl⟩ := mul_right_surjective (emb R σ ^ n) δ
  exact ((eig_ell R F σ hp).pow n).mem_cob ((polar_iff F).1 h)

theorem exp_spec (h : wt δ σ = n) : ∃ s c, F.IsPolar δ σ n s c ∧ val F σ s = 1 ∧ F.exp δ σ = cls _ c := by
  have := char0 p R
  obtain ⟨m, s, e, v, P⟩ := Classical.epsilon_spec (p := fun c => ∃ (k : ℕ) (s : Per p R), wt δ σ = k ∧ fontaineMap (F.pt σ • s) = 1 ∧ F.IsPolar δ σ k s c) (by
    obtain ⟨δ, rfl⟩ := mul_right_surjective (emb R σ ^ n) δ
    obtain ⟨s, d, v⟩ := exists_polar F hp (add_eq_right.1 (wt_twist.symm.trans h)) n
    choose c e using d
    exact ⟨fun w _ => c w, n, s, h, v, (polar_iff F).2 e⟩)
  obtain rfl := Nat.cast_injective (e.symm.trans h)
  exact ⟨s, _, P, v, rfl⟩

theorem polar_cls (h : wt δ σ = n) (P : F.IsPolar δ σ n s c) : cls _ c = val F σ s • F.exp δ σ := by
  obtain ⟨t, b, Q, v, e⟩ := exp_spec F hp h
  have m := Submodule.smul_mem _ (val F σ s) (polar_mem F hp Q)
  rw [e, ← cls_smul _ (polar_mem F hp Q), ← sub_eq_zero, ← cls_sub (polar_mem F hp P) m, cls_zero_iff (sub_mem (polar_mem F hp P) m)]
  obtain ⟨δ, rfl⟩ := mul_right_surjective (emb R σ ^ n) δ
  have d : ∀ w, dd δ w (s - val F σ s • t) = F.ell R σ ^ n * (c - val F σ s • b) w () := fun w => by
    simp [(polar_iff F).1 P, (polar_iff F).1 Q, mul_sub]
  have E := (eig_ell R F σ hp).pow n
  exact (polar_unique F hp (add_eq_right.1 (wt_twist.symm.trans h)) (fun w => ⟨_, d w⟩) (by simp [v])).imp fun x e w =>
    E.2.injective (by beta_reduce; rw [← d, e, E.characterCoboundary_eigen_mul])

theorem polar_shift (h : Shift k δ' δ) (P : F.IsPolar δ' σ n s c) (e : χ * emb R σ ^ n = δ * emb R σ ^ k σ) (w) :
    dd χ w ((∏ τ ∈ {σ}ᶜ, F.ell R τ ^ k τ) * s) = (∏ τ ∈ {σ}ᶜ, F.ell R τ ^ k τ) * (F.ell R σ ^ n * c w ()) := by
  rw [shift_iff.1 h, xz, Fintype.prod_eq_mul_prod_compl σ, zpow_natCast, ← mul_assoc, ← e, mul_right_comm, polar_iff] at P
  rw [(eig_prod R F k hp _).characterCoboundary_eigen_mul, P]

theorem shift_exp_zero (h : Shift k δ' δ) (w : wt δ' σ = n) (l : n ≤ k σ) : F.shift h (F.exp δ' σ) = 0 := by
  obtain ⟨s, c, P, -, e⟩ := exp_spec F hp w
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' l
  rw [e, shift_cls F h (polar_mem F hp P), cls_zero_iff ((eigen_ellMonomial R F k hp).mem.2 (shift_iff.1 h ▸ polar_mem F hp P))]
  exact ⟨F.ell R σ ^ m * ((∏ τ ∈ {σ}ᶜ, F.ell R τ ^ k τ) * s), fun w => by
    rw [((eig_ell R F σ hp).pow m).characterCoboundary_eigen_mul, polar_shift F hp h P (by rw [hm, pow_add, mul_assoc]), lk, Fintype.prod_eq_mul_prod_compl σ, hm]; ring⟩

theorem shift_eq_zero (h : Shift k δ' δ) (m : c ∈ Z1 (ofChar δ')) : F.shift h (cls _ c) = 0 ↔ ∃ x, ∀ w, dd δ w x = lk R F k * c w () := by
  rw [shift_cls F h m, cls_zero_iff ((eigen_ellMonomial R F k hp).mem.2 (shift_iff.1 h ▸ m))]

theorem mem_range (h : Shift (Pi.single σ 1) δ' δ) (m : c ∈ Z1 (ofChar δ)) :
    cls _ c ∈ LinearMap.range (F.shift h) ↔ ∃ x, ∀ w, F.ell R σ ∣ c w () - dd δ w x := by
  obtain rfl := shift_one.1 h
  have E := eig_ell R F σ hp
  refine ⟨fun ⟨y, e⟩ => ?_, fun ⟨x, d⟩ => ?_⟩
  · obtain ⟨b, mb, rfl⟩ := y.exists_cls
    rw [shift_cls F h mb, ellMonomial_single, eq_comm, cls_eq_iff m (E.mem.2 mb)] at e
    exact e.imp' (· ()) fun x e w => by simp [← cob_char x w (), e]
  · choose b d using d
    obtain ⟨mb, e⟩ := E.mem_of (c := fun w _ => b w) m d
    exact ⟨cls _ fun w _ => b w, by rw [shift_cls F h mb, ellMonomial_single, e]⟩

theorem exists_star (h : Shift (Pi.single σ 1) δ' δ) :
    ∃ e : H δ →ₗ[R] R ⧸ Ideal.span {wt δ σ}, LinearMap.ker e = LinearMap.range (F.shift h) ∧
      ∀ x, ∃ a y, e x = Ideal.Quotient.mk _ a ∧ F.shift h y = wt δ σ • x ∧
        ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C) (η η')
          (s : Spec f δ η) (s' : Spec f δ' η') (t : Shift (Pi.single σ 1) η' η), IsLin p f → f (wt δ σ) = 0 →
            s'.map y = f a • F.exp η' σ ∧ (f a = 0 → s.map x ∈ LinearMap.range (F.shift t)) := by
  obtain ⟨e, k⟩ := h1 F σ δ hp
  obtain ⟨E, hE⟩ : ∃ E : H δ →ₗ[R] R ⧸ Ideal.span {wt δ σ}, ∀ c m, E (cls _ c) = e ⟨c, m⟩ :=
    ⟨Submodule.liftQ _ e fun c ⟨x, (h : _ = c.1)⟩ => (k c).1.2 ⟨x (), fun w => by simp [← h, cob_char]⟩, fun c m => by rw [cls_eq m]; rfl⟩
  refine ⟨-E, Submodule.ext fun x => ?_, fun x => ?_⟩ <;> obtain ⟨c, m, rfl⟩ := x.exists_cls
  · rw [LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero, hE c m, (k _).1, mem_range F hp h m]
  obtain ⟨s, d, v, bc⟩ := (k ⟨c, m⟩).2
  choose b d using d
  obtain ⟨mb, eb⟩ := (eig_ell R F σ hp).mem_of (c := fun w _ => b w) (Submodule.smul_mem _ (wt δ σ) m) d
  rw [← shift_one.1 h] at mb
  refine ⟨-fontaineMap (F.pt σ • s), cls _ fun w _ => b w, by rw [LinearMap.neg_apply, hE c m, v, map_neg], by rw [shift_cls F h mb, ellMonomial_single, eb, cls_smul _ m],
    fun C _ _ _ _ f η η' S S' t l z => ⟨?_, fun a => ?_⟩⟩
  · rw [Spec.map, Over.map_cls _ mb, map_neg, ← fontaineMap_map S.hom l, Per.map_act, fontaineMap_pt_smul_eq_val, ← map_neg]
    refine polar_cls (n := 1) F hp (by rw [shift_wt t, wt_map δ f S.hom.cont l fun u => (S.eq u).symm]; simp [z]) ?_
    rw [congrArg F.IsPolar (shift_one.1 t), ← pow_one (emb C σ), polar_iff]
    intro w
    rw [map_neg]; simpa [z, map_ell F _ l, characterCoboundary_apply, S.eq] using congrArg (Per.map S.hom) (d w)
  · rw [Spec.map, Over.map_cls _ m, mem_range F hp t (S.over.mem m)]; exact bc C f η S l (by simpa using a)

theorem const_of_inertia (h : ∀ w ∈ inertia K, w • x = x) : ∃ a, x = algebraMap R _ a := by
  obtain ⟨F⟩ := nonempty_frame K hp
  exact ⟨val F K.val x, sub_eq_zero.1 (eigen_eq_zero (δ := 1) (σ := K.val) F hp (fun g => by simp [characterCoboundary_apply, h g g.2, smul_sub])
    (by rw [fontaineMap_pt_smul_eq_val]; simp) fun m => by rw [wt_one, zero_add, ← Nat.cast_succ]; exact unit_nat p R m.succ_ne_zero)⟩

theorem h0_eq (w : ∀ σ, wt δ σ + k σ = 0) (h : ∀ w, dd δ w x = 0) : ∃ a : R, x = a • lk R F k := by
  obtain ⟨y, rfl⟩ := ellMonomial_dvd_of_dvd_coboundary (k := k) (δ := δ) (x := x) F hp (fun σ i l => by
    refine ((congrArg IsUnit ?_).mpr (unit_nat p R (Nat.sub_ne_zero_of_lt l)).neg).isRegular; rw [Nat.cast_sub l.le]; linear_combination w σ) fun w => by simp [h]
  have E := eigen_ellMonomial R F k hp
  have : ∀ᶠ g : inertia K in 𝓝 1, g.1 • y = y := (((map_continuous (recip.comp ofI)).tendsto' 1 1 (map_one _)).eventually
    ((wt_eq_zero_iff (p := p) (δ * xz R (k ·))).1 fun σ => (shift_wt (shift_iff.2 rfl) σ).trans (w σ))).mono fun g (e : (δ * xz R (k ·)) (recip (ofI g)) = _) => by
      have := E.2.injective (((E.characterCoboundary_eigen_mul _).symm.trans (h (ofI g))).trans (mul_zero _).symm)
      rwa [characterCoboundary_apply, e, Units.val_one, one_smul, sub_eq_zero] at this
  obtain ⟨L, _, -, l⟩ := Tilt.exists_inertia_subset (s := {g | g • y = y}) (((isOpen_inertia (K := K)).isOpenEmbedding_subtypeVal.map_nhds_eq (1 : inertia K)).ge this)
  exact (const_of_inertia hp l).imp fun a e => by rw [e, Algebra.smul_def, mul_comm]

variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

omit hp in
theorem avoids_mono {δ : Kˣ →ₜ* Cˣ} {m} : Avoids δ (mono m) ↔ δ ≠ xz C m := by
  simp only [avoids_iff, isUnit_iff_ne_zero, sub_ne_zero, DFunLike.ne_iff, ← xz_apply, Units.val_injective.ne_iff]

theorem characterCoboundary_inv_ellMonomial (w) : dd (xz R (k ·))⁻¹ w (lk R F k) = 0 := by
  rw [← mul_one (lk R F k), (eigen_ellMonomial R F k hp).characterCoboundary_eigen_mul, inv_mul_cancel]; simp [characterCoboundary_apply]

theorem exists_mono {δ : Kˣ →ₜ* Cˣ} {x} (h : ∀ w, dd δ w x = 0) (ne : x ≠ 0) : ∃ k : Emb p K → ℕ, δ = (xz C (k ·))⁻¹ := by
  obtain ⟨F⟩ := nonempty_frame K hp
  have : ∀ σ : Emb p K, ∃ k : ℕ, wt δ σ + k = 0 := fun σ => by
    by_contra! n
    exact ne (eigen_eq_zero F hp (fun _ => h _) ((mul_eq_zero.1 ((h0 (σ := σ) (δ := δ) F hp _).1 ⟨x, fun w => by simp [h], rfl⟩)).resolve_left (by simpa using n 0))
      fun m => by simpa using n (m + 1))
  choose k w using this
  obtain ⟨a, rfl⟩ := h0_eq F hp w h
  refine ⟨k, eq_inv_of_mul_eq_one_left (ContinuousMonoidHom.ext (recip_surjective.forall.2 fun w => Units.ext (smul_left_injective C ne ?_)))⟩
  have := h w
  rw [characterCoboundary_apply, smul_comm w.1, (eigen_ellMonomial C F k hp).1, smul_comm a, smul_smul, sub_eq_zero] at this
  exact this.trans (one_smul C _).symm

theorem dependent_iff {δ δ' : Kˣ →ₜ* Cˣ} (h : Shift k δ' δ) {I : Set (Emb p K)} (ne : I.Nonempty) (hI : ∀ σ, σ ∈ I ↔ k σ ≠ 0) (w : ∀ σ ∈ I, wt δ σ = 0) :
    ¬ LinearIndepOn C (F.exp δ') I ↔ ∃ j : Emb p K → ℕ, δ = (xz C (j ·))⁻¹ := by
  have := char0 p C
  choose s c P v e using fun σ : I => exp_spec (n := k σ) F hp (by rw [shift_wt h σ, w σ σ.2, zero_add] : wt δ' σ.1 = _)
  have E := eigen_ellMonomial C F k hp
  obtain ⟨y, D, V⟩ : ∃ y : I → Per p C, (∀ σ w, dd δ w (y σ) = lk C F k * c σ w ()) ∧ ∀ σ τ : I, val F σ (y τ) = 0 ↔ σ ≠ τ :=
    ⟨fun σ => (∏ τ ∈ {σ.1}ᶜ, F.ell C τ ^ k τ) * s σ, fun σ w => by rw [polar_shift F hp h (P σ) rfl, lk, Fintype.prod_eq_mul_prod_compl σ.1]; ring, fun σ τ => by
      rw [map_mul, mul_eq_zero, val_prod F hp, map_eq_zero, per_prod F hp]
      obtain rfl | n := eq_or_ne σ τ
      · simp [v]
      · simp [n, Subtype.val_inj, (hI σ).1 σ.2]⟩
  have S : ∀ (a : I → C) (σ : I), val F σ (∑ τ, a τ • y τ) = a σ * val F σ (y σ) := fun a σ => by
    rw [map_sum, Fintype.sum_eq_single σ fun τ n => by simp [(V σ τ).2 n.symm], map_smul, smul_eq_mul]
  have Z : ∀ a : I → C, ∑ σ, a σ • F.exp δ' σ = 0 ↔ ∃ z, ∀ w, dd δ w (lk C F k * z) = dd δ w (∑ σ, a σ • y σ) := fun a => by
    have m := fun σ => polar_mem F hp (P σ)
    rw [show ∑ σ, a σ • F.exp δ' σ = cls _ (∑ σ, a σ • (⟨c σ, m σ⟩ : Z1 _)).1 by
      rw [cls_eq (Subtype.prop _), Subtype.coe_eta]; simp only [map_sum, map_smul, e, cls_eq (m _)], cls_zero_iff (Subtype.prop _)]
    exact exists_congr fun z => forall_congr' fun w => E.2.injective.eq_iff.symm.trans (by simp [E.characterCoboundary_eigen_mul, ← shift_iff.1 h, D, Finset.mul_sum])
  have L : ∀ j σ, val F σ (lk C F j) = 0 ↔ j σ ≠ 0 := fun j σ => by rw [lk, val_prod F hp, map_eq_zero, per_prod F hp]; simp
  simp only [LinearIndepOn, Fintype.not_linearIndependent_iff, Z]
  refine ⟨fun ⟨a, ⟨z, e⟩, σ, n⟩ => exists_mono (x := lk C F k * z - ∑ σ, a σ • y σ) hp (fun w => by rw [map_sub, e, sub_self])
    (ne_zero_of_map (f := val F σ) (by rw [map_sub, S]; simp [(L k σ).2 ((hI σ).1 σ.2), n, V])), fun ⟨j, hj⟩ => ?_⟩
  choose a ha using fun σ : I => mul_right_surjective₀ ((V σ σ).not_left.2 rfl) (val F σ (lk C F j))
  beta_reduce at ha
  have d : ∀ w, dd δ w (∑ σ, a σ • y σ - lk C F j) = dd δ w (∑ σ, a σ • y σ) := fun w => by rw [map_sub, hj, characterCoboundary_inv_ellMonomial F hp, sub_zero]
  obtain ⟨z, e⟩ : lk C F k ∣ ∑ σ, a σ • y σ - lk C F j := Fintype.prod_dvd_of_coprime (fun σ τ n => (F.isCoprime_ell hp σ n).pow) fun σ => by
    by_cases m : σ ∈ I
    · refine polar_unique F hp (w σ m) (fun w => (Finset.dvd_prod_of_mem (fun σ => F.ell C σ ^ k σ) (Finset.mem_univ σ)).trans ⟨∑ σ, a σ • c σ w (), ?_⟩)
        (by rw [map_sub, S a ⟨σ, m⟩, ha, sub_self])
      rw [d]; simp [D, Finset.mul_sum, lk]
    · simp [(hI σ).not_left.1 m]
  obtain ⟨σ, m⟩ := ne
  refine ⟨a, ⟨z, e ▸ d⟩, ⟨σ, m⟩, left_ne_zero_of_mul ((ha _).trans_ne ((L j σ).not_left.2 ?_))⟩
  have := w σ m
  rw [hj, wt_inv, wt_xz] at this
  simpa using this

end ArtinSoluble.L.Blk.Sen
