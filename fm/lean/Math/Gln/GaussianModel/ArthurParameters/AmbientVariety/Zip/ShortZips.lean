import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.HasseOverField

noncomputable section

namespace ArthurParameters.Ambient.Zip

open Matrix Finset Module

variable {K R : Type} [Field K] [CommRing R]

section

variable {N p e : ℕ} [hp : Fact p.Prime] {C A : Finset (Fin N)} {X Y : Matrix (Fin N) (Fin N) R}

variable (R) in
def proj (C : Finset (Fin N)) : Matrix (Fin N) (Fin N) R := diagonal fun i => if i ∈ C then 1 else 0

theorem sends_proj : Sends (proj R C) A (A ∩ C) := fun i n j m => by simp only [proj, diagonal_apply]; grind

theorem Link.proj_mul (h : Link C (p ^ e) X Y) : proj R C * Y = X.map (· ^ p ^ e) * proj R C := by
  ext i j; by_cases a : i ∈ C <;> by_cases b : j ∈ C <;> simp [proj, a, b, h.eq i j, hp.out.ne_zero, (h.left i · j), (h.right i · j)]

theorem Link.mul_proj (h : Link C (p ^ e) X Y) : Y * proj R Cᶜ = proj R Cᶜ * X.map (· ^ p ^ e) := by
  ext i j; by_cases a : i ∈ C <;> by_cases b : j ∈ C <;> simp [proj, a, b, h.eq i j, hp.out.ne_zero, (h.left i · j), (h.right i · j)]

theorem rel_le_kernel {P Q : Submodule K (Matrix (Fin N) (Fin N) K)} (G : Matrix (Fin N) (Fin N) K) (f : Matrix (Fin N) (Fin N) K →ₗ[K] C → Fin N → K)
    (h : ∀ X ∈ P, f X = 0 → X ∈ Q) (z : ∀ X ∈ P, ∀ i, G *ᵥ f X i = 0) : rel P Q ≤ #C * (N - G.rank) := by
  refine le_trans (b := finrank K (P.map f)) (by
    have := rel_add P Q; have := finrank_map_add f P
    have := Submodule.finrank_mono (s := P ⊓ f.ker) (t := P ⊓ Q) fun X m => ⟨m.1, h X m.1 m.2⟩
    omega) ?_
  refine (Submodule.finrank_mono (t := (G.mulVecLin.ker.subtype.compLeft C).range)
    (Submodule.map_le_iff_le_comap.2 fun X m => ⟨fun i => ⟨_, z X m i⟩, rfl⟩)).trans ((LinearMap.finrank_range_le _).trans_eq ?_)
  simp [finrank_pi_fintype, rank, Nat.eq_sub_of_add_eq' G.mulVecLin.finrank_range_add_finrank_ker]

end

namespace Shape

variable {𝔗 : Shape} {x : 𝔗.Point K} {n : ℕ}

theorem Kind.exists_fixed (τ : 𝔗.Kind) : ∃ s, τ.A false s = τ.A false (𝔗.M.next true (𝔗.M.next false s)) := by
  have mono {l b s t} (h : τ.A l s ⊆ τ.A l t) : τ.A (!l) (𝔗.M.next b s) ⊆ τ.A (!l) (𝔗.M.next b t) := by
    rw [τ.next, τ.next]; cases b; exacts [inter_subset_inter_right (τ.mono h), union_subset_union_left (τ.mono h)]
  obtain ⟨s, l, max⟩ := exists_maximalFor_of_wellFoundedGT (fun s => τ.A false s ⊆ τ.A false (𝔗.M.next true (𝔗.M.next false s))) (τ.A false)
    ⟨𝔗.M.start, by simp [τ.start]⟩
  exact ⟨s, l.antisymm (max (mono (mono l)) l)⟩

theorem Kind.le_length (τ : 𝔗.Kind) (s : Bool → 𝔗.M.Q) : ∑ l, #(τ.J l (s l) \ 𝔗.C l) * #(𝔗.C l \ τ.J l (s l)) ≤ τ.length :=
  sum_le_sum fun l _ => (pairs_prod ..).ge.trans <| pairs_mono fun a b h => by
    simp only [mem_sdiff] at h
    exact ⟨fun t m => ((τ.lower l t).chain (τ.lower l (s l))).elim (fun k => (h.2.2 (τ.mono k m)).elim) (τ.mono · h.1.1), h.2.1, h.1.2⟩

def Point.back (x : 𝔗.Point R) : Matrix (Fin 𝔗.N) (Fin 𝔗.N) R := (x true)⁻¹.1.map (· ^ 𝔗.p ^ 𝔗.e true) * proj R (𝔗.C true) * (x false)⁻¹.1

def Point.turn (x : 𝔗.Point R) (b : ℕ) : Matrix (Fin 𝔗.N) (Fin 𝔗.N) R :=
  (fun M : Matrix _ _ R => (M.map (· ^ 𝔗.p ^ 𝔗.e false)).map (· ^ 𝔗.p ^ 𝔗.e true) * x.back)^[b] x.back

theorem Point.turn_map {S : Type} [CommRing S] (f : R →+* S) (x : 𝔗.Point R) (b : ℕ) : (x.map f).turn b = (x.turn b).map f := by
  have pow (M : Matrix (Fin 𝔗.N) (Fin 𝔗.N) R) (n : ℕ) : (M.map (· ^ n)).map f = (M.map f).map (· ^ n) := by ext; simp
  have : (x.map f).back = x.back.map f := by
    simp only [back, Matrix.map_mul, pow, show (proj R (𝔗.C true)).map f = proj S (𝔗.C true) by simp [proj]]; rfl
  induction b <;> simp_all only [turn, Function.iterate_zero, id, Function.iterate_succ_apply', Matrix.map_mul]

variable [CharP K 𝔗.p] (dual : 𝔗.C true = (𝔗.C false)ᶜ)

include dual

theorem Below.turn (h : Below n x) (le : n + #(𝔗.C false) ≤ 𝔗.N) (b : ℕ) : Sends (x.turn b) (𝔗.C false) (𝔗.C false)ᶜ := by
  obtain ⟨y, ⟨γ⟩, τ, sp, lt⟩ := h
  obtain ⟨s, fix⟩ := τ.exists_fixed
  have down : τ.A true _ = _ := τ.next false false s
  generalize 𝔗.M.next false s = t at *
  replace fix := fix.trans (τ.next true ..)
  simp only [cut_true, cut_false, dual, compl_compl] at fix down
  have sub : 𝔗.C false ⊆ τ.J false s := by
    rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]
    have len := τ.le_length (bif · then t else s)
    have a := τ.card false s
    have b := τ.card true t
    rw [fix, ← card_sdiff_add_card] at a
    rw [down, ← sdiff_eq_inter_compl] at b
    have c := card_sdiff_add_card_inter (𝔗.C false)ᶜ (τ.J true t)
    rw [inter_comm, ← sdiff_eq_inter_compl, card_compl, Fintype.card_fin] at c
    have := card_sdiff_add_card_inter (τ.J true t) (𝔗.C false)
    have := card_sdiff_add_card_inter (τ.J false s) (𝔗.C false)
    have := inter_comm (𝔗.C false) _ ▸ card_sdiff_add_card_inter (𝔗.C false) (τ.J false s)
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, dual, sdiff_compl, inf_eq_inter] at len
    by_contra ne
    have := Nat.le_mul_of_pos_right #(τ.J false s \ 𝔗.C false) (Nat.pos_of_ne_zero ne)
    have := Nat.le_mul_of_pos_left #((𝔗.C false)ᶜ \ τ.J true t) (show 0 < #(τ.J true t ∩ 𝔗.C false) by omega)
    omega
  have ne := 𝔗.prime.out.ne_zero
  have back : Sends y.back (τ.J false s) (τ.J false s ∩ (𝔗.C false)ᶜ) :=
    ((down ▸ ((sp true t).inv (τ.card ..).symm).map (iterateFrobenius K 𝔗.p (𝔗.e true))).mul
      (sends_proj.mono subset_rfl (by simp +contextual [fix, dual, subset_iff, or_imp]))).mul ((sp false s).inv (τ.card ..).symm)
  have inv (l) : (x l)⁻¹.1 * (γ.h l).1 = (γ.Φ l).1 * (y l)⁻¹.1 := congrArg Units.val (by rw [eq_mul_inv_of_mul_eq (γ.eq l)]; group : (x l)⁻¹ * γ.h l = γ.Φ l * (y l)⁻¹)
  have eq : x.back * (γ.h false).1 = (γ.Φ true).1.map (· ^ 𝔗.p ^ 𝔗.e true) * y.back := by
    simp only [Point.back, mul_assoc, inv]
    rw [← mul_assoc (proj K (𝔗.C true)), show _ * (γ.Φ false).1 = _ from (γ.link true).proj_mul]
    simp only [← mul_assoc, ← map_pow_mul, inv]
  suffices k : Sends (x.turn b * (γ.h false).1) (τ.J false s) (𝔗.C false)ᶜ by
    simpa only [Units.mul_inv_cancel_right] using k.mul ((γ.link false).left.inv.mono subset_rfl sub)
  induction b with
  | zero => exact (eq ▸ ((γ.link false).right.map (iterateFrobenius K 𝔗.p (𝔗.e true))).mul (back.mono subset_rfl inter_subset_right) :
      Sends (x.back * _) _ _)
  | succ b ih =>
    have k : Sends ((γ.h false)⁻¹.1.map (· ^ 𝔗.p ^ 𝔗.e false) * (γ.Φ true).1) (τ.J false s ∩ (𝔗.C false)ᶜ) (τ.J false s) := fun i n j m => by
      refine .trans ?_ (congr($((γ.Φ true).inv_mul) i j).trans (sends_one inter_subset_left i n j m))
      rw [mul_apply, mul_apply]; refine sum_congr rfl fun a _ => ?_
      by_cases c : a ∈ 𝔗.C false
      · simp only [show γ.Φ true a j = 0 from (γ.link false).right a (by simpa) j (mem_inter.1 m).2, mul_zero]
      · exact congrArg (· * _) ((γ.link false).inv.eq i a (iff_of_false (n <| sub ·) c)).symm
    convert ((ih.map (iterateFrobenius K 𝔗.p (𝔗.e false))).mul k |>.map (iterateFrobenius K 𝔗.p (𝔗.e true))).mul back using 1
    simp only [show ∀ e, ⇑(iterateFrobenius K 𝔗.p e) = (· ^ 𝔗.p ^ e) from fun _ => rfl]
    rw [← mul_assoc, ← map_pow_mul, Units.mul_inv_cancel_right, map_pow_mul, mul_assoc, ← eq, ← mul_assoc, Point.turn, Function.iterate_succ_apply']; rfl

theorem below_of_near {G₀ G₁ H₀ H₁ Z₀ Z₁ : Matrix (Fin 𝔗.N) (Fin 𝔗.N) K}
    (a : G₁ * (x true).1 * proj K (𝔗.C true) = G₀.map (· ^ 𝔗.p ^ 𝔗.e false))
    (b : H₁ = (x true).1 * proj K (𝔗.C true) * H₀.map (· ^ 𝔗.p ^ 𝔗.e false))
    (c : G₀ * (x false).1 = G₁.map (· ^ 𝔗.p ^ 𝔗.e true) * proj K (𝔗.C true))
    (d : proj K (𝔗.C true) * (x false)⁻¹.1 * H₀ = H₁.map (· ^ 𝔗.p ^ 𝔗.e true))
    (u : H₀ * Z₀ = proj K (𝔗.C false)) (v : Z₁ * G₁ = proj K (𝔗.C false)) (r₀ : 𝔗.N - G₀.rank ≤ n) (r₁ : 𝔗.N - H₁.rank ≤ n) :
    Below (2 * (#(𝔗.C false) * n) + 1) x := by
  obtain ⟨y, ⟨γ⟩, τ, s⟩ := exists_splits x
  let 𝔞 (l : Bool) := (LinearMap.mulLeftRight K (bif l then (G₁, H₁) else (G₀, H₀))).ker
  have ne := 𝔗.prime.out.ne_zero
  have mem {l X} (m : X ∈ 𝔞 l) : X ∈ 𝔞 l ⊓ stab K (fun _ : Unit => 𝔗.C l) ↔ Sends X (𝔗.C l) (𝔗.C l) := by simp [m, mem_stab]
  refine ⟨y, ⟨γ⟩, τ, s, Nat.lt_succ_of_le ((s.length_le_cut γ (𝔞 := 𝔞) (𝔢 := fun l => 𝔞 l ⊓ stab K fun _ : Unit => 𝔗.C l)
    ⟨fun m => (mem m.1).1 m, ?_⟩).trans ?_)⟩
  · rintro (_ | _) X Y k ⟨m, -⟩
    · calc G₁ * ((x true).1 * Y * (x true)⁻¹.1) * H₁ = G₁ * (x true).1 * (Y * proj K (𝔗.C false)ᶜ) * H₀.map (· ^ 𝔗.p ^ 𝔗.e false) := by
            simp only [b, mul_assoc, Units.inv_mul_cancel_left, dual]
        _ = 0 := by rw [k.mul_proj, ← mul_assoc, ← dual, a, ← map_pow_mul, ← map_pow_mul, show G₀ * X * H₀ = 0 from m]; simp [ne]
    · calc G₀ * ((x false).1 * Y * (x false)⁻¹.1) * H₀ = G₁.map (· ^ 𝔗.p ^ 𝔗.e true) * (proj K (𝔗.C true) * Y) * (x false)⁻¹.1 * H₀ := by
            simp only [← mul_assoc, c]
        _ = (G₁ * X * H₁).map (· ^ 𝔗.p ^ 𝔗.e true) := by simp only [k.proj_mul, map_pow_mul, ← d, mul_assoc]
        _ = 0 := by rw [show G₁ * X * H₁ = 0 from m]; simp [ne]
  rw [Fintype.sum_bool, two_mul]
  refine add_le_add ((rel_le_kernel H₁ᵀ ⟨⟨fun X (i : 𝔗.C false) j => X i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun X m z => (mem m).2 fun i n j _ =>
    congr($z ⟨i, by simpa [dual] using n⟩ j))
    fun X m i => ?_).trans (by rw [rank_transpose]; gcongr)) ((rel_le_kernel G₀ ⟨⟨fun X (j : 𝔗.C false) i => X i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      (fun X m z => (mem m).2 fun i _ j k => congr($z ⟨j, k⟩ i)) fun X m i => ?_).trans (by gcongr))
  · have : proj K (𝔗.C false) * (X * H₁) = 0 := by rw [← v, mul_assoc, ← mul_assoc G₁, show G₁ * X * H₁ = 0 from m, mul_zero]
    rw [mulVec_transpose]; ext j; simpa [proj, i.2] using! congr($this i j)
  · have : G₀ * X * proj K (𝔗.C false) = 0 := by rw [← u, ← mul_assoc, show G₀ * X * H₀ = 0 from m, zero_mul]
    ext j; simpa [proj, i.2] using! congr($this j i)

end Shape

end ArthurParameters.Ambient.Zip
