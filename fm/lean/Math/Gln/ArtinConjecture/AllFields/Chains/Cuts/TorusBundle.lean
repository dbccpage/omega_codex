import Gln.ArtinConjecture.AllFields.Chains.Cuts.Torus
noncomputable section
open scoped Classical
open Function
open ArtinSoluble.Z.K hiding ExactAt
namespace ArtinAllFields.Ch.Cut
open Shuffle
open Fn (valid_res)
variable {G G' I J V M N : Type} [Group G] [Group G'] [AddCommGroup V] [AddCommGroup M] [AddCommGroup N] {𝔉 : Fib G I} {𝔊 : Fib G' J} {r : ℕ}

def cube : ∀ {n}, (Fin n → V) → (List V → M) → M
  | 0, _, c => c [0]
  | _ + 1, v, c => cube (fun i => v (Fin.succ i)) (prism id (v 0 + ·) c)

theorem map_cube {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (v : Fin r → V) (c) : f (cube v c) = cube v fun s => f (c s) := by
  induction r generalizing c <;> simp [cube, map_prism, *]

theorem prism_nat {f g k : I → I} (h : ∀ x, f (k x) = k (g x)) (c : List I → M) (s) :
    prism id f c (List.map k s) = prism id g (fun t => c (t.map k)) s := by induction s generalizing c <;> simp [prism, comp_def, *]

theorem cube_map (A : V →+ V) (v : Fin r → V) (c : List V → M) : (cube v fun s => c (s.map A)) = cube (fun i => A (v i)) c := by
  induction r generalizing c with
  | zero => simp [cube]
  | succ r ih => rw [cube, cube, ← ih]; exact congrArg _ (funext fun s => (prism_nat (by simp) c s).symm)

theorem cube_cob (v : Fin r → V) (c : List V → M) (n : c [] = 0) (h : ∀ u s, c (List.map (u + ·) s) = c s) : cube v (cob c) = 0 := by
  induction r generalizing c with
  | zero => simp [cube, cob_cons, n]
  | succ r ih =>
    rw [cube, ← ih (fun i => v i.succ) (fun s => -prism id (v 0 + ·) c s) (by simp [prism])
      fun u s => by rw [prism_nat (g := (v 0 + ·)) (k := (u + ·)) (add_left_comm _ _)]; simp only [h]]
    exact congrArg _ (funext fun s => by simp [cob_neg, cob_prism, h])

def wedge (f : V →+ ℤ) (c : List V → ℤ) : List V → ℤ | x :: y :: s => (f y - f x) * c (y :: s) | _ => 0

def vol : ∀ {n}, (Fin n → V →+ ℤ) → List V → ℤ
  | 0, _ => e1
  | _ + 1, f => wedge (f 0) (vol fun i => f (Fin.succ i))

theorem vol_nil (f : Fin r → V →+ ℤ) : vol f [] = 0 := by cases r <;> rfl

theorem vol_inv (f : Fin r → V →+ ℤ) (u s) : vol f (List.map (u + ·) s) = vol f s := by
  induction r generalizing s with
  | zero => simp [vol]
  | succ r ih => rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩; rfl; rfl; exact congrArg₂ (· * ·) (by simp) (ih _ (y :: s))

theorem cob_vol (f : Fin r → V →+ ℤ) (s) : cob (vol f) s = 0 := by
  induction r generalizing s with
  | zero => simpa [vol] using cob_e1 (s := s) (1 : ℤ)
  | succ r ih =>
    rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, s⟩⟩⟩; rfl; rfl; rfl
    have := ih (fun i => f i.succ) (y :: z :: s)
    simp only [vol, cob_cons, wedge, cob_mul] at this ⊢
    linear_combination (f 0 x - f 0 y) * this

theorem prism_wedge (g : V →+ ℤ) (f : Fin r → V →+ ℤ) (u s) :
    prism id (u + ·) (wedge g (vol f)) s = g u * vol f s - wedge g (prism id (u + ·) (vol f)) s := by
  have k (a : ℤ) (c : List V → ℤ) (s) : prism id (u + ·) (fun t => a * c t) s = a * prism id (u + ·) c s := (map_prism (AddMonoidHom.mulLeft a) _ _ c s).symm
  rw [← vol_inv f u s]
  rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩ <;> simp [prism, wedge, vol_nil, k, mul_sub]

theorem prism_vol (f : Fin (r + 1) → V →+ ℤ) (u s) : prism id (u + ·) (vol f) s = ∑ i, (-1) ^ i.1 * f i u * vol (fun j => f (i.succAbove j)) s := by
  induction r generalizing s with
  | zero =>
    have k (y s) : prism id (u + ·) e1 (y :: s) = 0 := prism_mem (S := (⊥ : AddSubgroup ℤ)) (by rintro (_ | ⟨x, _ | _⟩) - <;> simp)
    rw [vol, prism_wedge]; rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩ <;> simp [wedge, vol, k]
  | succ r ih =>
    rw [vol, prism_wedge, funext (ih _), Fin.sum_univ_succ, sub_eq_add_neg]; congr 1; simp
    rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩; simp [wedge, vol]; simp [wedge, vol]
    rw [wedge, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [vol, wedge]; ring

theorem cube_vol (f : Fin r → V →+ ℤ) (v : Fin r → V) : cube v (vol f) = (Matrix.of fun i j => f i (v j)).det := by
  induction r with
  | zero => simp [cube, vol]
  | succ r ih =>
    have k (a : Fin (r + 1) → ℤ) (c : List V → Fin (r + 1) → ℤ) (v : Fin r → V) : (cube v fun s => ∑ i, a i * c s i) = ∑ i, a i * cube v (c · i) :=
      (map_cube (AddMonoidHom.mk' (a ⬝ᵥ ·) (dotProduct_add a)) v c).symm.trans
        (congrArg (a ⬝ᵥ ·) (funext fun i => map_cube (Pi.evalAddMonoidHom (fun _ => ℤ) i) v c))
    rw [cube, funext (prism_vol f _), k, Matrix.det_succ_column_zero]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (ih _ _)

theorem Dual.exists_smul {D z x} (h : Dual 𝔉 D z) (m : x ∈ DifferentialGrading.X D) (cl : d x = 0) : ∃ (k : ℤ) (y : _), x = k • z + d y := by
  obtain ⟨k, f, y, rfl⟩ := h.surj x m cl
  obtain ⟨w, -, rfl⟩ := h.exists_rep
  exact ⟨k, y, by rw [f.tn, ← map_zsmul, smul_eq_mul, mul_one]⟩

theorem Twist.dual_torus [Nonempty J] {𝔊 : Fib (Multiplicative (Fin r → ℤ)) J} {𝔓 : Fib G' (I × J)} (W : Twist 𝔉 𝔊 𝔓) (F : Full 𝔊) {D z} (h₀ : Dual 𝔉 D z)
    (ori : ∀ γ, ∃ A : Matrix (Fin r) (Fin r) ℤ, 0 < A.det ∧ ∀ x, γ * W.ι (.ofAdd x) * γ⁻¹ = W.ι (.ofAdd (A.mulVec x))) : ∃ x, Dual 𝔓 (D + r) x := by
  obtain ⟨w, R, -⟩ := h₀.exists_rep
  obtain ⟨z, h⟩ := (dual_tor r).elim fun _ => full_tor.dual F (.refl _)
  obtain ⟨τ, K⟩ := W.exists_deck triv triv fun _ => rfl
  refine (K.dual R h (W.surj.forall.2 fun γ => ?_)).elim fun E ⟨x, k, _⟩ => ⟨_, k⟩
  obtain ⟨A, pos, hA⟩ := ori γ
  obtain ⟨j⟩ := id ‹Nonempty J›
  obtain ⟨φ, hφ⟩ : ∃ φ : J → Fin r → ℤ, ∀ u j, φ (𝔊.act u j) = u.toAdd + φ j := exists_eqv F.valid full_tor.valid (.refl _)
  let f := Pi.evalAddMonoidHom fun _ : Fin r => ℤ
  obtain ⟨Ω, p⟩ := IsInvariantCochain₄.exists (𝔉 := 𝔊) (ρ := triv) (η := fun s a => a * vol f (s.map φ)) ⟨by simp [vol_nil], by simp [add_mul], by simp [F.bd],
    fun s _ u a => by rw [← vol_inv f u.toAdd (s.map φ)]; simp [comp_def, hφ]⟩
  have Ωd : ∀ x, Ω (d x) = 0 := C.ind (by simp) (fun s a _ _ _ => by
    simp only [F.d_gen, map_cob, p _ (F.ok _), cob_mul]; rw [← cob_map, cob_vol, mul_zero]) (by simp +contextual)
  let c (s : List (Fin r → ℤ)) := gen 𝔊 triv (s.map fun x => 𝔊.act (.ofAdd x) j) 1
  have deg {n} (v : Fin n → Fin r → ℤ) (c : _ → C 𝔊 triv) (h : ∀ s, List.length s = n + 1 → c s ∈ DifferentialGrading.X r) : cube v c ∈ DifferentialGrading.X r := by
    induction n generalizing c with
    | zero => exact h _ rfl
    | succ n ih => exact ih _ _ fun s l => prism_mem fun t _ e => h t (by omega)
  obtain ⟨k, y, hk⟩ := h.exists_smul (deg (Pi.single · 1) c fun s l => gen_mem (by simp [l])) (by
    simp only [map_cube, c, F.d_gen, cob_map]
    exact cube_cob _ c gen_nil fun u s => .trans (by simp [c, comp_def, F.valid.act_mul]) (gen_act F.valid (.ofAdd u) _ _))
  have val (γ) (A : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ x, γ * W.ι (.ofAdd x) * γ⁻¹ = W.ι (.ofAdd (A.mulVec x))) : k * Ω (τ (W.q γ) z) = A.det := by
    have e (x) : W.mv γ (𝔊.act (.ofAdd x) j) = 𝔊.act (.ofAdd (A.mulVec x)) (W.mv γ j) := by simp [← W.mv_ι, ← W.mv_mul, ← hA]
    have e' (s) : Ω (τ (W.q γ) (c s)) = vol f (s.map A.mulVecLin.toAddMonoidHom) := by
      rw [← vol_inv f (φ (W.mv γ j))]; simp [c, K.act, p _ (F.ok _), comp_def, e, hφ, add_comm]
    have := congrArg (fun x => Ω (τ (W.q γ) x)) hk
    simp only [map_cube, e', cube_map, cube_vol, map_add, map_zsmul] at this
    rw [show τ (W.q γ) (d y) = _ from ((K.cx h).comm (W.q γ) y).symm, Ωd, add_zero] at this
    exact this.symm.trans (congrArg _ (by ext; simp [f]))
  choose e y he using fun g => h.exists_smul ((K.cx h).st _ g _ h.deg) (by rw [(K.cx h).comm g, h.cl, map_zero])
  have one : k * Ω z = 1 := by simpa using val 1 1 (by simp)
  have a : e (W.q γ) = A.det := by
    rw [← val γ A hA, he, map_add, Ωd, map_zsmul, smul_eq_mul]; linear_combination -e (W.q γ) * one
  have b : e (W.q γ) * e (W.q γ)⁻¹ = 1 := by
    have := congrArg (fun x => Ω (τ (W.q γ)⁻¹ x)) (he (W.q γ))
    have c (g x) : τ g (d x) = d (τ g x) := ((K.cx h).comm g x).symm
    simp only [Representation.inv_self_apply] at this
    simp only [map_add, map_zsmul, c, he, Ωd, smul_eq_mul] at this
    linear_combination (1 - e (W.q γ) * e (W.q γ)⁻¹) * one - k * this
  exact ⟨y (W.q γ), by simp [he, Int.eq_one_of_mul_eq_one_right (by omega) b]⟩

theorem Dual.ext {D z} (v : 𝔉.Valid) (h : Dual 𝔊 D z) (q : G →* G') (hq : Surjective q) (V : Set I) (π : I → J)
    (hπ : π '' V = .univ) (act : ∀ γ, ∀ i ∈ V, 𝔉.act γ i ∈ V ∧ π (𝔉.act γ i) = 𝔊.act (q γ) (π i))
    (ok : ∀ s, s ≠ [] → (𝔉.ok s ↔ (∀ i ∈ s, i ∈ V) ∧ 𝔊.ok (s.map π))) (bd : ∀ s, s ≠ [] → 𝔉.ok s → (𝔉.bd s ↔ 𝔊.bd (s.map π)))
    (ι : Multiplicative (Fin r → ℤ) →* G) (inj : Injective ι) (ex : ι.range = q.ker)
    (ori : ∀ γ, ∃ A : Matrix (Fin r) (Fin r) ℤ, 0 < A.det ∧ ∀ x, γ * ι (.ofAdd x) * γ⁻¹ = ι (.ofAdd (A.mulVec x))) : ∃ x, Dual 𝔉 (D + r) x := by
  have w := h.valid
  let 𝔘 : Fib (Multiplicative (Fin r → ℤ)) G := ⟨(ι · * ·), fun _ => True, fun _ => False⟩
  let 𝔓 : Fib G (J × G) := ⟨fun γ => Prod.map (𝔊.act (q γ)) (γ * ·), fun s => 𝔊.ok (s.map Prod.fst), fun s => 𝔊.bd (s.map Prod.fst)⟩
  have F : Full 𝔘 := ⟨by constructor <;> simp [𝔘, mul_assoc, map_eq_one_iff ι inj], fun _ => trivial, fun _ => id⟩
  obtain ⟨x, k⟩ := Twist.dual_torus (𝔓 := 𝔓) ⟨ι, q, (· * ·), w, F.valid, hq, fun γ => (SetLike.ext_iff.1 ex γ).symm, fun _ => rfl, mul_assoc,
    fun _ _ => .rfl, fun _ _ => id, fun _ => rfl, by simp [𝔓, 𝔘], by simp [𝔓, 𝔘]⟩ F h ori
  choose sec s1 s2 using Set.eq_univ_iff_forall.1 hπ
  obtain ⟨a, a1, a2, a3⟩ : ∃ a : J × G → I, (∀ x, a x ∈ V) ∧ (∀ x, π (a x) = x.1) ∧ ∀ γ x, a (𝔓.act γ x) = 𝔉.act γ (a x) :=
    ⟨fun x => 𝔉.act x.2 (sec (𝔊.act (q x.2)⁻¹ x.1)), fun x => (act _ _ (s1 _)).1, fun x => by simp [(act _ _ (s1 _)).2, s2, ← w.act_mul, w.act_one],
      by simp [𝔓, ← w.act_mul, v.act_mul]⟩
  obtain ⟨b, b1, b2⟩ := Fn.eqv_choice 𝔉.act 𝔓.act v.act_one v.act_mul k.valid.act_mul (fun i x => i ∈ V → x.1 = π i) (fun γ i x e m => by
    have m : i ∈ V := by simpa [← v.act_mul, v.act_one] using (act γ⁻¹ _ m).1
    rw [(act γ i m).2, ← e m]; rfl) fun i => ⟨(π i, 1), fun _ => rfl, fun γ e => by rw [v.free γ i e, k.valid.act_one]⟩
  have ok' {s t} (o : 𝔊.ok t) (n : s ≠ []) (l : ∀ i ∈ s, i ∈ V ∧ π i ∈ t) : 𝔉.ok s ∧ (𝔊.bd t → 𝔉.bd s) :=
    have l' : s.map π ⊆ t := List.forall_mem_map.2 fun i m => (l i m).2
    have o := (ok s n).2 ⟨fun i m => (l i m).1, w.admissibleAnti₂ l' o⟩
    ⟨o, fun b => (bd s n o).2 (w.bd_anti l' b)⟩
  have p1 (s) (n : s ≠ []) (o : 𝔓.ok s) := ok' (s := s.map a) o (by simpa) (List.forall_mem_map.2 fun x m => ⟨a1 x, a2 x ▸ List.mem_map_of_mem m⟩)
  have p2 (s) (n : s ≠ []) (o : 𝔉.ok s) : (List.map b s).map Prod.fst = s.map π := by simpa using fun i m => b1 i (((ok s n).1 o).1 i m)
  have p3 (s : List (J × G)) : (s.map id ++ s.map (b ∘ a)).map Prod.fst ⊆ s.map Prod.fst := by simp [comp_def, b1 _ (a1 _), a2]
  have p4 (s) (n : s ≠ []) (o : 𝔉.ok s) := ok' (s := s.map id ++ s.map (a ∘ b)) ((ok s n).1 o).2 (by simpa) (by
    have m := ((ok s n).1 o).1
    exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i k => ⟨m i k, List.mem_map_of_mem k⟩,
      List.forall_mem_map.2 fun i k => ⟨a1 _, by rw [comp_apply, a2, b1 i (m i k)]; exact List.mem_map_of_mem k⟩⟩)
  exact ⟨_, k.map (π := a) (π' := b) v (.refl _) ⟨a3, fun s n o => (p1 s n o).1, fun s n o => (p1 s n o).2⟩
    ⟨b2, fun s n o => (congrArg 𝔊.ok (p2 s n o)).mpr ((ok s n).1 o).2, fun s n o b => (congrArg 𝔊.bd (p2 s n o)).mpr ((bd s n o).1 b)⟩
    ⟨fun _ _ => rfl, by simp [a3, b2], fun s _ => w.admissibleAnti₂ (p3 s), fun s _ _ => w.bd_anti (p3 s)⟩
    ⟨fun _ _ => rfl, by simp [a3, b2], fun s n o => (p4 s n o).1, fun s n o b => (p4 s n o).2 ((bd s n o).1 b)⟩⟩

end ArtinAllFields.Ch.Cut
