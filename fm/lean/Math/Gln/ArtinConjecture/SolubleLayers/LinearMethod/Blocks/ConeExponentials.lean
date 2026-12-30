import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.PolarParts
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
open scoped Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  (F : Frame K) (hp : p ≠ 2) {δ δ' δ'' : Kˣ →ₜ* Rˣ} {σ : Emb p K} {k j : Emb p K → ℕ} {f : R →+* S} {η η' : Kˣ →ₜ* Sˣ}

def wtPoly (δ : Kˣ →ₜ* Rˣ) (k : Emb p K → ℕ) : R := ∏ σ, ∏ i ∈ Finset.range (k σ), (wt δ σ + i)

theorem Shift.wt_eq (h : Shift k δ' δ) (σ) : wt δ' σ = wt δ σ + k σ := Sen.shift_wt h σ
theorem Spec.wt_eq (h : Spec f δ η) (l : IsLin p f) (σ : Emb p K) : wt η σ = f (wt δ σ) := wt_map δ f h.hom.cont l (fun u => (h.eq u).symm) σ

namespace Frame
theorem shift_shift {m} (h : Shift k δ' δ) (h' : Shift j δ'' δ') (h'' : Shift m δ'' δ) (x) :
    F.shift h (F.shift h' x) = F.shift h'' x := by
  have := Sen.char0 p R
  obtain rfl : m = k + j := funext fun σ => Nat.cast_injective (R := R) (by
    rw [Pi.add_apply, Nat.cast_add]; linear_combination h.wt_eq σ + h'.wt_eq σ - h''.wt_eq σ)
  exact IsPeriod.mul_mul _ _ _ (by ext; simp [Matrix.mul_apply, pow_add, Finset.prod_mul_distrib]) x
theorem shift_self (h : Shift k δ δ) (x) : F.shift h x = x := by
  have := Sen.char0 p R
  obtain rfl : k = 0 := funext fun σ => by simpa using h.wt_eq σ
  obtain ⟨c, m, rfl⟩ := x.exists_cls
  rw [Sen.shift_cls F h m]; exact congrArg _ (by ext w ⟨⟩; simp [Sen.lk])
theorem map_shift (h : Spec f δ η) (h' : Spec f δ' η') (l : IsLin p f) (s : Shift k δ' δ) (t : Shift k η' η) (x) :
    h.map (F.shift s x) = F.shift t (h'.map x) := Over.map_mul _ _ _ _ (by ext; simp [Sen.map_ell F _ l]) x

include hp

theorem exists_isPolar_iff (a : R) : (∃ s c, F.IsPolar δ σ 1 s c ∧ fontaineMap (F.pt σ • s) = a) ↔ (wt δ σ - 1) * a = 0 := by
  obtain ⟨δ, rfl⟩ := mul_right_surjective (emb R σ ^ 1) δ
  simp only [Sen.polar_iff, Sen.wt_twist, Nat.cast_one, add_sub_cancel_right]
  rw [← Sen.h0 F hp, pow_one]
  exact exists_congr fun s => ⟨fun ⟨c, d, v⟩ => ⟨fun w => ⟨_, d w⟩, v⟩, fun ⟨d, v⟩ => ⟨fun w _ => (d w).choose, fun w => (d w).choose_spec, v⟩⟩
theorem ell_dvd_of_isPolar {s c} (h : F.IsPolar δ σ 1 s c) (e : fontaineMap (F.pt σ • s) = 0) : F.ell R σ ∣ s := by
  obtain ⟨δ, rfl⟩ := mul_right_surjective (emb R σ ^ 1) δ
  exact Sen.h0_inj (δ := δ) F hp (fun w => by simp [(Sen.polar_iff F).1 h w]) e

open Classical in
theorem exists_expStar (h : Shift (Pi.single σ 1) δ' δ) :
    ∃ e : H δ →ₗ[R] R ⧸ Ideal.span {wt δ σ}, LinearMap.ker e = LinearMap.range (F.shift h) := 
  (Sen.exists_star F hp h).imp fun _ => And.left

theorem exists_shift_eq (h : Shift k δ' δ) (x : H δ) : ∃ y, F.shift h y = wtPoly δ k • x := by
  classical
  induction k using Sen.nat_ind generalizing δ' with
  | zero =>
    obtain rfl : δ' = δ := by simpa [Sen.xz] using Sen.shift_iff.1 h
    exact ⟨_, F.shift_self h _⟩
  | succ k σ ih =>
    obtain ⟨χ, a, b⟩ := Sen.shift_split h
    obtain ⟨y, hy⟩ := ih a
    obtain ⟨_, -, e⟩ := Sen.exists_star F hp b
    obtain ⟨_, z, -, e, -⟩ := e y
    refine ⟨z, ?_⟩
    rw [← F.shift_shift a b, e, map_smul, hy, smul_smul, wtPoly, ← Fintype.prod_ite_eq' σ (wt χ), ← Finset.prod_mul_distrib]
    exact congrArg (· • x) (Finset.prod_congr rfl fun τ _ => by by_cases e : τ = σ <;> simp [e, Finset.prod_range_succ_comm, a.wt_eq])
theorem shift_injective (h : Shift k δ' δ) (u : IsRegular (wtPoly δ k)) : Function.Injective (F.shift h) := by
  refine (injective_iff_map_eq_zero _).2 fun x e => ?_
  obtain ⟨c, m, rfl⟩ := x.exists_cls
  obtain ⟨x, e⟩ := (Sen.shift_eq_zero F hp h m).1 e
  obtain ⟨y, rfl⟩ := Sen.ellMonomial_dvd_of_dvd_coboundary F hp (fun σ i l => by
    obtain ⟨r, e⟩ : wt δ σ + i ∣ wtPoly δ k := (Finset.dvd_prod_of_mem (fun i : ℕ => wt δ σ + i) (Finset.mem_range.2 l)).trans
      (Finset.dvd_prod_of_mem (fun σ => ∏ i ∈ Finset.range (k σ), (wt δ σ + i)) (Finset.mem_univ σ))
    exact (isRegular_mul_iff.1 (e ▸ u)).1) fun w => ⟨_, e w⟩
  have E := Sen.eigen_ellMonomial R F k hp
  exact (Sen.cls_zero_iff m).2 ⟨y, fun w => E.2.injective (by beta_reduce; rw [← e, E.characterCoboundary_eigen_mul, Sen.shift_iff.1 h])⟩
theorem shift_bijective (h : Shift k δ' δ) (u : IsUnit (wtPoly δ k)) : Function.Bijective (F.shift h) := 
  ⟨F.shift_injective hp h u.isRegular, u.smul_bijective.2.forall.2 (F.exists_shift_eq hp h)⟩

theorem isPolar_mem {n s c} (h : F.IsPolar δ σ n s c) : c ∈ Z1 (ofChar δ) := Sen.polar_mem F hp h
theorem exists_isPolar {n : ℕ} (h : wt δ σ = n) : ∃ s c, F.IsPolar δ σ n s c ∧ fontaineMap (F.pt σ • s) = 1 := 
  let ⟨s, c, P, v, _⟩ := Sen.exp_spec F hp h
  ⟨s, c, P, v⟩
theorem cls_isPolar {n : ℕ} {s c} (h : wt δ σ = n) (k : F.IsPolar δ σ n s c) : cls _ c = fontaineMap (F.pt σ • s) • F.exp δ σ := Sen.polar_cls F hp h k

theorem map_exp (h : Spec f δ η) (l : IsLin p f) (w : Pos δ σ) : h.map (F.exp δ σ) = F.exp η σ := by
  obtain ⟨n, -, w⟩ := w
  obtain ⟨s, c, P, v, e⟩ := Sen.exp_spec F hp w
  rw [e, Spec.map, Over.map_cls _ (F.isPolar_mem hp P), F.cls_isPolar (σ := σ) (n := n) (s := Per.map h.hom s) hp (by rw [h.wt_eq l, w, map_natCast]) ?_,
    ← Per.map_act, fontaineMap_map _ l, Sen.fontaineMap_pt_smul_eq_val, v, map_one, one_smul]
  exact fun w => by simpa [Sen.map_ell F _ l, h.eq, l _] using congrArg (Per.map h.hom) (P w)

open Classical in
theorem shift_exp (h : Shift k δ' δ) (w : Pos δ σ) :
    F.shift h (F.exp δ' σ) = cp p R (∏ τ ∈ {σ}ᶜ, F.per σ τ ^ k τ) • F.exp δ σ := by
  obtain ⟨n, -, w⟩ := w
  obtain ⟨s, c, P, v, e⟩ := Sen.exp_spec (δ := δ') (σ := σ) (n := n + k σ) F hp (by rw [h.wt_eq, w, Nat.cast_add])
  rw [e, Sen.shift_cls F h (F.isPolar_mem hp P), Sen.polar_cls (s := (∏ τ ∈ {σ}ᶜ, F.ell R τ ^ k τ) * s) F hp w ?_, map_mul, v, mul_one, Sen.val_prod F hp]
  obtain ⟨δ, rfl⟩ := mul_right_surjective (emb R σ ^ n) δ
  exact (Sen.polar_iff F).2 fun w => by rw [Sen.polar_shift F hp h P (by rw [pow_add, mul_assoc]), Sen.lk, Fintype.prod_eq_mul_prod_compl σ]; ring

theorem ker_shift (h : Shift k δ' δ) (w : ∀ σ, ∀ i < k σ, wt δ σ + i = 0 ∨ IsUnit (wt δ σ + i)) :
    LinearMap.ker (F.shift h) = .span R (F.exp δ' '' {σ | Pos δ' σ ∧ ¬ Pos δ σ}) := by
  classical
  have := Sen.char0 p R
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.forall_mem_image.2 fun σ ⟨⟨n, _, e⟩, no⟩ => Sen.shift_exp_zero F hp h e (not_lt.1 fun l =>
    no ⟨n - k σ, by omega, by rw [Nat.cast_sub l.le, ← e, h.wt_eq, add_sub_cancel_right]⟩)))
  induction k using Sen.nat_ind generalizing δ' with
  | zero => rw [LinearMap.ker_eq_bot.2 (F.shift_injective hp h (by simp [wtPoly, isRegular_one]))]; exact bot_le
  | succ k σ ih =>
    obtain ⟨χ, a, b⟩ := Sen.shift_split h
    rw [← show F.shift a ∘ₗ F.shift b = F.shift h from LinearMap.ext (F.shift_shift a b h), LinearMap.ker_comp]
    refine (Submodule.comap_mono ((ih a fun τ i l => w τ i (Nat.lt_add_right _ l)).trans (Submodule.span_le.2
      (Set.forall_mem_image.2 fun τ ⟨P, no⟩ => ?_)))).trans (Submodule.comap_map_eq_self ?_).le
    · have ⟨n, n0, e⟩ := P
      refine (Submodule.smul_mem_iff_of_isUnit _ ?_).1 (Submodule.mem_map.2 ⟨_, Submodule.subset_span
        ⟨τ, ⟨⟨n + Pi.single (M := fun _ => ℕ) σ 1 τ, by omega, by rw [b.wt_eq, e, Nat.cast_add]⟩, no⟩, rfl⟩, F.shift_exp hp b P⟩)
      exact (Ne.isUnit (mt (Sen.per_prod F hp _).1 (by simp))).map _
    obtain z | u := w σ (k σ) (by simp)
    · intro x e
      obtain ⟨c, m, rfl⟩ := x.exists_cls
      obtain ⟨s, e⟩ := (Sen.shift_eq_zero F hp b m).1 e
      have W : wt δ' σ = (1 : ℕ) := by simp [b.wt_eq, a.wt_eq, z]
      rw [F.cls_isPolar (s := s) (c := c) hp W (by rwa [Sen.shift_one.1 b, ← pow_one (emb R σ), Sen.polar_iff, pow_one, ← Sen.ellMonomial_single])]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, ⟨⟨1, one_pos, W⟩, fun ⟨n, n0, e⟩ => by rw [e] at z; norm_cast at z; omega⟩, rfl⟩)
    · rw [LinearMap.ker_eq_bot.2 (F.shift_injective hp b (by
        rw [wtPoly, Fintype.prod_eq_single σ fun τ n => by simp [n]]; simpa [a.wt_eq] using u.isRegular))]; exact bot_le

theorem exp_change (F' : Frame K) {c : ℂ_[p]} {w : weil K} {n : ℕ} (hl : F'.l σ = c • F.l σ) (ht : F'.pt σ = F.pt σ * w)
    (h : wt δ σ = n) : (cp p R c * algebraMap _ R (σ (recip w))) ^ n • F'.exp δ σ = (δ (recip w) : R) • F.exp δ σ := by
  obtain rfl | n0 := eq_or_ne n 0
  · have S : Shift 0 δ δ := fun u => by simp
    have := fun F : Frame K => (F.shift_self S _).symm.trans (Sen.shift_exp_zero F hp S h le_rfl)
    simp only [this, smul_zero]
  obtain ⟨s, b, P, v, e⟩ := Sen.exp_spec F hp h
  have V := congrArg (Sen.val F σ) (P w)
  simp only [map_mul, map_pow, Sen.val_ell F hp, zero_pow n0, map_sub, map_smul, v, smul_eq_mul] at V
  have i : algebraMap _ R (σ (recip w)) ^ n * algebraMap _ R (σ (recip w) ^ n)⁻¹ = 1 := by rw [← map_pow, ← map_mul, mul_inv_cancel₀ (by simp), map_one]
  rw [e, F'.cls_isPolar (s := cp p R c ^ n • s) (c := b) hp h fun u => by
    rw [ell, hl, Per.map_smul, ← ell, smul_pow, smul_mul_assoc, P u, smul_comm u.1, smul_sub, smul_comm],
    ht, mul_smul, Sen.fontaineMap_pt_smul_eq_val, smul_comm w.1, map_smul, smul_smul, smul_eq_mul, mul_pow]
  exact congrArg (· • F'.exp δ σ) (by
    linear_combination cp p R c ^ n * (algebraMap _ R (σ (recip w)) ^ n * V + (δ (recip w) : R) * Sen.val F σ (w.1 • s) * i))

theorem eigen_iff (x : Per p R) : (∀ w : weil K, w.1 • x = algebraMap _ R (∏ σ : Emb p K, σ (recip w) ^ k σ) • x) ↔
    ∃ a : R, x = a • ∏ σ, F.ell R σ ^ k σ := by
  have e : ∀ u : Kˣ, algebraMap _ R (∏ σ : Emb p K, σ u ^ k σ) = Sen.xz R (k ·) u := by simp [Sen.xz_apply, mono]
  simp only [e]
  refine ⟨fun h => Sen.h0_eq (δ := (Sen.xz R (k ·))⁻¹) F hp (fun σ => by rw [wt_inv, Sen.wt_xz]; simp) fun w => ?_, ?_⟩
  · rw [Sen.characterCoboundary_apply, h, sub_eq_zero]; exact inv_smul_smul (Sen.xz R (k ·) (recip w)) x
  · rintro ⟨a, rfl⟩ w; rw [smul_comm, ← Sen.lk, (Sen.eigen_ellMonomial R F k hp).1, smul_comm]

theorem exp_independent {δ : Kˣ →ₜ* Cˣ} {I : Set (Emb p K)} (ne : I.Nonempty) (h : ∀ σ ∈ I, Pos δ σ) :
    LinearIndepOn C (F.exp δ) I ↔ ∀ m, (∀ σ ∉ I, m σ ≤ 0) → Avoids δ (mono m) := by
  have := Sen.char0 p C
  obtain ⟨k, hI, w⟩ : ∃ k : Emb p K → ℕ, (∀ σ, σ ∈ I ↔ k σ ≠ 0) ∧ ∀ σ ∈ I, wt δ σ = k σ := by
    choose! n a b using h
    exact ⟨I.indicator n, fun σ => by simpa using fun m => (a σ m).ne', fun σ m => by simp [m, b]⟩
  obtain ⟨χ, S⟩ : ∃ χ, Shift k δ χ := ⟨_, Sen.shift_iff.2 (div_mul_cancel ..).symm⟩
  rw [← not_iff_not, Sen.dependent_iff F hp S ne hI fun σ m => add_eq_right.1 ((S.wt_eq σ).symm.trans (w σ m))]
  simp only [Sen.avoids_mono]; push Not
  have E : ∀ j : Emb p K → ℕ, χ = (Sen.xz C (j ·))⁻¹ ↔ δ = Sen.xz C fun σ => -j σ + k σ := fun j => by rw [Sen.xz_add, Sen.xz_neg, Sen.shift_iff.1 S, mul_left_inj]
  refine ⟨fun ⟨j, e⟩ => ⟨_, fun σ m => ?_, (E j).1 e⟩, fun ⟨m, l, e⟩ => ⟨fun σ => (k σ - m σ).toNat, (E _).2 (e.trans (congrArg _ (funext fun σ => ?_)))⟩⟩
  · simp [(hI σ).not_left.1 m]
  by_cases i : σ ∈ I
  · have := w σ i
    rw [e, Sen.wt_xz] at this; norm_cast at this; omega
  · have := l σ i; omega

end Frame

include hp

theorem exists_const_of_inertia {x : Per p R} (h : ∀ w ∈ inertia K, w • x = x) : ∃ a, x = algebraMap R _ a := Sen.const_of_inertia hp h

open Classical in
theorem rank_h0 (δ : Kˣ →ₜ* Cˣ) : Module.rank C (LinearMap.ker (cob (ofChar δ))) = if AvoidsH0Collisions δ then 0 else 1 := by
  have M : ∀ x, x ∈ LinearMap.ker (cob (ofChar δ)) ↔ ∀ w, Sen.dd δ w (x ()) = 0 := fun x => by simp [funext_iff, Sen.cob_char]
  split_ifs with h <;> simp only [AvoidsH0Collisions, Sen.avoids_mono] at h
  · refine Submodule.rank_eq_zero.2 (eq_bot_iff.2 fun x m => funext fun _ => by_contra fun n => ?_)
    obtain ⟨k, e⟩ := Sen.exists_mono hp ((M x).1 m) n
    exact h _ (by simp) (e.trans (Sen.xz_neg _).symm)
  push Not at h
  obtain ⟨m, l, e⟩ := h
  choose k hk using fun σ => Int.exists_eq_neg_ofNat (l σ)
  rw [funext hk, Sen.xz_neg] at e
  subst e
  obtain ⟨F⟩ := nonempty_frame K hp
  refine rank_eq_one ⟨fun _ => Sen.lk C F k, (M _).2 (Sen.characterCoboundary_inv_ellMonomial F hp)⟩ (fun z => ?_) fun x =>
    (Sen.h0_eq (k := k) F hp (fun σ => by rw [wt_inv, Sen.wt_xz]; simp) ((M x).1 x.2)).imp fun a e => Subtype.ext (funext fun _ => e.symm)
  have : (1 : Per p C) = 0 := (Sen.eigen_ellMonomial C F k hp).2.injective (by simp [show Sen.lk C F k = 0 from congr($z.1 ())])
  simpa using congrArg Sen.fontaineHom this

end ArtinSoluble.L.Blk
