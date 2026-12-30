import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.PeriodicResolution
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open scoped Classical
open Function ArtinSoluble.Z.K
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
variable {p n ℓ : ℕ} {V V' X Z M M' : Type} [AddCommGroup M] [AddCommGroup M']

theorem map_alt {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M'] (φ : F) (x : ℕ → M) : φ (alt p n x) = alt p n fun j => φ (x j) := by
  unfold alt; split <;> simp

theorem alt_apply (x : ℕ → Z → M) (z) : alt p n x z = alt p n (x · z) := map_alt (Pi.evalAddMonoidHom _ z) x

@[simp] theorem alt_zero : alt p n (fun _ => (0 : M)) = 0 := by simp [alt]

theorem alt_const {a : M} (h : p • a = 0) : alt p n (fun _ => a) = 0 := by simp [alt, h]

theorem alt_add (x y : ℕ → M) : alt p n (fun j => x j + y j) = alt p n x + alt p n y := by
  unfold alt; split; exact add_sub_add_comm ..; exact Finset.sum_add_distrib

theorem alt_smul {S : Type} [DistribSMul S M] (a : S) (x : ℕ → M) : alt p n (fun j => a • x j) = a • alt p n x :=
  (map_alt (DistribSMul.toAddMonoidHom M a) x).symm

theorem alt_mem {σ : Type} [SetLike σ M] [AddSubgroupClass σ M] {S : σ} {x : ℕ → M} (h : ∀ j, x j ∈ S) : alt p n x ∈ S := by
  unfold alt; split; exact sub_mem (h _) (h _); exact sum_mem fun _ _ => h _

theorem alt_mod {m : ℕ} (h : n % 2 = m % 2) (x : ℕ → M) : alt p n x = alt p m x := by simp only [alt, Nat.even_iff, h]

theorem alt_alt (x : ℕ → M) (h : x p = x 0) : alt p n (fun j => alt p (n + 1) fun k => x (k + j)) = 0 := by
  have := Finset.sum_range_sub x p
  by_cases e : Even n <;> simpa [alt, Nat.even_add_one, e, h, add_comm 1] using this

def prim (n : ℕ) (a : ZMod p) (x : ℕ → M) : M := if Even n then if a = 0 then x 0 else 0 else -∑ j ∈ Finset.range (p - a.val), x j

@[simp] theorem prim_zero (a : ZMod p) : prim n a (fun _ => (0 : M)) = 0 := by simp [prim]

theorem prim_apply (a : ZMod p) (x : ℕ → Z → M) (z) : prim n a x z = prim n a (x · z) := by unfold prim; split_ifs <;> simp

theorem prim_mem {σ : Type} [SetLike σ M] [AddSubgroupClass σ M] {S : σ} {a : ZMod p} {x : ℕ → M} (h : ∀ j, x j ∈ S) : prim n a x ∈ S := by
  unfold prim; split_ifs; exacts [h _, zero_mem _, neg_mem (sum_mem fun _ _ => h _)]

theorem alt_prim [NeZero p] (a : ZMod p) (x : ℕ → M) (h : ∀ k, alt p n (fun j => x (j + k)) = 0) :
    alt p (n + 1) (fun k => prim n (a + k : ZMod p) fun j => x (j + k)) = x 0 := by
  by_cases e : Even n <;> simp only [alt, prim, Nat.even_add_one, e, not_true, not_false_iff, if_true, if_false] at h ⊢
  · have c (k) : x k = x 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [add_comm, sub_eq_zero.1 (h k), zero_add, ih]
    rw [Finset.sum_eq_single_of_mem (-a).val (by simpa using ZMod.val_lt _), if_pos (by simp), c]
    exact fun k l ne => if_neg fun z => ne (by rw [neg_eq_of_add_eq_zero_right z, ZMod.val_cast_of_lt (by simpa using l)])
  · have l := a.val_lt
    have v : (a + (1 : ℕ)).val = (a.val + 1) % p := by rw [← ZMod.val_natCast]; simp
    rw [v, Nat.cast_zero, add_zero, show p - a.val = p - (a.val + 1) + 1 by omega, Finset.sum_range_succ']
    by_cases t : a.val + 1 = p
    · simp [t, h]
    · simp [Nat.mod_eq_of_lt (show a.val + 1 < p by omega)]

theorem exists_idx [Fact p.Prime] {F : X → X} (hF : F^[p] = id) : ∃ idx : X → ZMod p, ∀ x, F x ≠ x → ∀ k : ℕ, idx (F^[k] x) = idx x + k := by
  have back (x k) : F^[(p - 1) * k] (F^[k] x) = x := by
    rw [← iterate_add_apply, ← add_one_mul, Nat.sub_add_cancel NeZero.one_le, iterate_mul, hF]; simp
  let r : Setoid X := ⟨fun x y => ∃ k, F^[k] x = y, fun _ => ⟨0, rfl⟩, by rintro x _ ⟨k, rfl⟩; exact ⟨_, back x k⟩,
    by rintro x _ _ ⟨k, rfl⟩ ⟨l, rfl⟩; exact ⟨_, iterate_add_apply ..⟩⟩
  choose m hm using fun x => (Quotient.mk_out (s := r) x : ∃ k, _)
  refine ⟨(m ·), fun x ne k => ?_⟩
  have a := hm x
  have b := hm (F^[k] x)
  rw [← Quotient.sound (s := r) (a := x) ⟨k, rfl⟩] at b
  generalize (Quotient.mk r x).out = o at a b
  have per : minimalPeriod F o = p := minimalPeriod_eq_prime (congrFun hF o) fun z => ne (by rw [← a, z.iterate _, z])
  beta_reduce
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ← per]
  have pos : 0 < minimalPeriod F o := per ▸ NeZero.pos p
  refine iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) ?_
  simp only [iterate_mod_minimalPeriod_eq]
  rw [b, add_comm, iterate_add_apply, a]

theorem prism_pre (u v : V → X) (w : V' → V) (c : List X → M) (s) : prism u v c (List.map w s) = prism (u ∘ w) (v ∘ w) c s := by
  induction s generalizing c <;> simp [prism, *]

theorem prism_post (u v : V' → V) (w : V → X) (c : List X → M) (s) : prism u v (fun t => c (t.map w)) s = prism (w ∘ u) (w ∘ v) c s := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih => simp [prism, ← ih]

theorem prism_eq {u v : V' → V} {c c' : List V → M} {s : List V'} (h : ∀ t, t.length = s.length + 1 → c t = c' t) : prism u v c s = prism u v c' s := by
  rw [← sub_eq_zero, ← prism_sub]; exact prism_mem (S := (⊥ : AddSubgroup M)) fun t _ l => sub_eq_zero.2 (h t l)

theorem prism_null {u v : V' → V} {c : List V → M} {s : List V'}
    (h : ∀ t : List V, (∀ i ∈ t, ∃ x ∈ s, i = u x ∨ i = v x) → t.length = s.length + 1 → c t = 0) : prism u v c s = 0 :=
  prism_mem (S := (⊥ : AddSubgroup M)) h

def tot (p : ℕ) (f : V → V) (g : Z → Z) (n : ℕ) (ε : ℤˣ) : (List V → Z → M) →+ List V → Z → M :=
  .mk' (fun x s U => cob (x · U) s + ε • alt p (s.length + n) fun j => x (s.map f^[j]) (g^[j] U)) fun x y => by
    ext s U; simp only [Pi.add_apply, cob_add, alt_add, smul_add]; abel

variable {f : V → V} {g : Z → Z} {ε : ℤˣ} {x : List V → Z → M} {s : List V} {U : Z}

theorem tot_apply : tot p f g n ε x s U = cob (x · U) s + ε • alt p (s.length + n) fun j => x (s.map f^[j]) (g^[j] U) := rfl

theorem tot_tot (hf : f^[p] = id) (hg : g^[p] = id) (x : List V → Z → M) : tot p f g n ε (tot p f g (n + 1) (-ε) x) = 0 := by
  ext s U
  have a := alt_alt (p := p) (n := s.length + n) (fun j => x (s.map f^[j]) (g^[j] U)) (by simp [hf, hg])
  have b : cob (fun t => alt p (t.length + n + 1) fun j => x (t.map f^[j]) (g^[j] U)) s =
      alt p (s.length + n) fun j => cob (x · (g^[j] U)) (s.map f^[j]) := by
    refine (cob_congr fun t _ l => alt_mod (m := s.length + n) (by omega) _).trans ?_
    simp only [cob_map, alt]; split; exacts [cob_sub, cob_sum _ _]
  simp only [iterate_add, comp_apply] at a
  simp only [tot_apply, cob_add, cob_smul, alt_add, alt_smul, List.length_map, List.map_map, ← add_assoc, a, b]
  simp

theorem tot_map {f' : V' → V'} {u : V' → V} (h : Semiconj u f' f) (x : List V → Z → M) (s) :
    tot p f' g n ε (fun s => x (s.map u)) s = tot p f g n ε x (s.map u) := by
  ext U; simp [tot_apply, cob_map, (h.iterate_right _).comp_eq]

theorem tot_low (h : ∀ t ⊆ s, t.length + 1 = s.length → x t = 0) :
    tot p f g n ε x s U = ε • alt p (s.length + n) fun j => x (s.map f^[j]) (g^[j] U) := by
  rw [tot_apply, cob_congr (c' := fun _ => 0) fun t a b => congrFun (h t a b) U]; simp

theorem tot_null (h : ∀ t ⊆ s, t.length + 1 = s.length → x t = 0) (k : ∀ j, x (s.map f^[j]) = 0) : tot p f g n ε x s = 0 := by
  ext U; simp [tot_low h, k]

theorem tot_high (h : ∀ t, ℓ ≤ t.length → x t = 0) (l : ℓ < s.length) : tot p f g n ε x s = 0 :=
  tot_null (fun t _ _ => h t (by omega)) fun _ => h _ (by simpa using l.le)

structure IsClass (f : V → V) (g : Z → Z) (𝒦 : AddSubgroup (List V → Z → M)) : Prop where
  hf : f^[p] = id
  hg : g^[p] = id
  cob : ∀ x ∈ 𝒦, cob x ∈ 𝒦
  act : ∀ x ∈ 𝒦, (fun s U => x (s.map f) (g U)) ∈ 𝒦
  len : ∀ x : ℕ → List V → Z → M, (∀ n, x n ∈ 𝒦) → (fun s => x s.length s) ∈ 𝒦

namespace IsClass
variable {𝒦 : AddSubgroup (List V → Z → M)} (c : IsClass (p := p) f g 𝒦) (hx : x ∈ 𝒦)
include c hx

theorem iter (j) : (fun s U => x (s.map f^[j]) (g^[j] U)) ∈ 𝒦 := by
  induction j with
  | zero => simpa
  | succ j ih => simpa using c.act _ ih

theorem tot_mem : tot p f g n ε x ∈ 𝒦 := by
  convert add_mem (c.cob x hx) (zsmul_mem (c.len _ fun m => alt_mem (p := p) (n := m + n) (c.iter hx)) ε) using 1
  ext s U; simp [tot_apply, cob_apply, alt_apply, Units.smul_def]

theorem cut (P : ℕ → Prop) : ∃ y ∈ 𝒦, (∀ s, P s.length → y s = x s) ∧ ∀ s, ¬ P s.length → y s = 0 :=
  ⟨_, c.len (fun n => if P n then x else 0) fun n => by split; exacts [hx, zero_mem _], by simp +contextual, by simp +contextual⟩

theorem kill [Fact p.Prime] (q : List V → X) {F : X → X} (hF : F^[p] = id) (hq : Semiconj q (List.map f) F)
    (piece : ∀ x : X → List V → Z → M, (∀ a, x a ∈ 𝒦) → (fun s => x (q s) s) ∈ 𝒦) (face : ∀ s, ∀ t ⊆ s, F (q s) = q s → F (q t) = q t)
    (z : ∀ s, s.length < ℓ → tot p f g n ε x s = 0 ∧ (F (q s) = q s → x s = 0)) :
    ∃ h ∈ 𝒦, (∀ s, ℓ ≤ s.length → h s = 0) ∧ (∀ s, F (q s) = q s → tot p f g (n + 1) (-ε) h s = 0) ∧
      ∀ s, s.length < ℓ → tot p f g (n + 1) (-ε) h s = x s := by
  obtain ⟨idx, hi⟩ := exists_idx hF
  have qj (j s) : q (List.map f^[j] s) = F^[j] (q s) := by
    induction j generalizing s with
    | zero => simp
    | succ j ih => rw [iterate_succ, ← List.map_map, ih, hq]; rfl
  have fj (j s) (e : F (q s) = q s) : F (q (s.map f^[j])) = q (s.map f^[j]) := by rw [qj, iterate_fixed e, e]
  induction ℓ with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ ℓ ih =>
    obtain ⟨h, hm, hl, h0, he⟩ := ih fun s l => z s (by omega)
    obtain ⟨y, hy⟩ : ∃ y, y = x - tot p f g (n + 1) (-ε) h := ⟨_, rfl⟩
    have ym : y ∈ 𝒦 := hy ▸ sub_mem hx (c.tot_mem hm)
    have y0 (s : List V) (l : s.length < ℓ) : y s = 0 := by simp [hy, he s l]
    have yf (s : List V) (l : s.length = ℓ) (e : F (q s) = q s) : y s = 0 := by simp [hy, h0 s e, (z s (by omega)).2 e]
    have yt (s : List V) (l : s.length = ℓ) (U) : alt p (ℓ + n) (fun j => y (s.map f^[j]) (g^[j] U)) = 0 := by
      rw [← smul_eq_zero_iff_eq ε, ← l, ← tot_low fun t _ _ => y0 t (by omega), hy, map_sub, tot_tot c.hf c.hg, sub_zero, (z s (by omega)).1]; rfl
    obtain ⟨k, km, k1, k0⟩ := c.cut (zsmul_mem (piece _ fun a => prim_mem (n := ℓ + n) (a := idx a) (c.iter ym)) (-ε : ℤˣ)) (· = ℓ)
    simp only [← Units.smul_def] at k1
    have kf (s) (e : F (q s) = q s) : k s = 0 := by
      by_cases l : s.length = ℓ
      · ext U; simp [k1 s l, prim_apply, fun j => yf _ (by simpa) (fj j s e)]
      · exact k0 s l
    refine ⟨h + k, add_mem hm km, fun s l => by simp [hl s (by omega), k0 s (by omega)], fun s e => ?_, fun s l => ?_⟩ <;> rw [map_add, Pi.add_apply]
    · rw [h0 s e, tot_null (fun t a _ => kf t (face s t a e)) fun j => kf _ (fj j s e), add_zero]
    suffices tot p f g (n + 1) (-ε) k s = y s by simp [this, hy]
    by_cases e : s.length = ℓ
    · ext U
      have := alt_prim (n := ℓ + n) (idx (q s)) (fun j => y (s.map f^[j]) (g^[j] U)) fun k => by
        simpa [iterate_add] using yt (s.map f^[k]) (by simpa) (g^[k] U)
      rw [tot_low fun t _ _ => k0 t (by omega), e]
      by_cases o : F (q s) = q s
      · simp [yf s e o, kf _ (fj _ s o)]
      · simp only [fun j => k1 (s.map f^[j]) (by simpa), Pi.smul_apply, alt_smul, smul_smul, Int.units_mul_self]
        simpa [prim_apply, qj, hi _ o, iterate_add, add_assoc] using this
    · rw [y0 s (by omega)]; exact tot_null (fun t _ _ => k0 t (by omega)) fun j => k0 _ (by simpa)

theorem strict {r : V → V} (rr : r ∘ r = r) (rf : ∀ j, r ∘ f^[j] ∘ r = r ∘ f^[j]) (pr : ∀ x ∈ 𝒦, (fun s U => prism id r (x · U) s) ∈ 𝒦)
    (cl : tot p f g n ε x = 0) (z : ∀ s, ℓ < s.length → x (List.map r s) = x s) :
    ∃ h ∈ 𝒦, (∀ s, ℓ ≤ s.length → h s = 0) ∧ ∀ s, (x + tot p f g (n + 1) (-ε) h) (List.map r s) = (x + tot p f g (n + 1) (-ε) h) s := by
  induction ℓ generalizing x with
  | zero => exact ⟨0, zero_mem _, by simp, fun s => by rw [map_zero, add_zero]; cases s; rfl; exact z _ (by simp)⟩
  | succ ℓ ih =>
    obtain ⟨k, km, k1, k0⟩ := c.cut (pr x hx) (· = ℓ)
    have key (s : List V) (l : s.length = ℓ + 1) (U) :
        (x + tot p f g (n + 1) (-ε) k) s U = x (s.map r) U - prism id id (ArtinSoluble.Z.K.cob (x · U)) (s.map r) := by
      have a : prism id r (ArtinSoluble.Z.K.cob (x · U)) s = prism id r (fun t => ArtinSoluble.Z.K.cob (x · U) (t.map r)) s := prism_eq fun t m => by
        have e (t) := eq_neg_of_add_eq_zero_left (tot_apply.symm.trans (congrFun₂ cl t U))
        rw [e, e, List.length_map]; congr 3; ext j
        rw [← z _ (by simp; omega), ← z (.map f^[j] (.map r t)) (by simp; omega)]; simp only [List.map_map, rf]
      simp only [Pi.add_apply, tot_apply, fun j => k0 (s.map f^[j]) (by simp; omega)]
      rw [cob_congr fun t _ m => congrFun (k1 t (by omega)) U, cob_prism, a, prism_post, prism_pre, rr]
      simp; abel
    obtain ⟨h, hm, hl, he⟩ := ih (x := x + tot p f g (n + 1) (-ε) k) (add_mem hx (c.tot_mem km)) (by rw [map_add, cl, tot_tot c.hf c.hg, add_zero])
      fun s l => by
        by_cases e : s.length = ℓ + 1
        · ext U; rw [key s e, key _ (by simpa), List.map_map, rr]
        · have o (t : List V) (l : ℓ + 1 ≤ t.length) := k0 t (by omega)
          rw [Pi.add_apply, Pi.add_apply, z s (by omega), tot_high o (by simp; omega), tot_high o (by omega)]
    exact ⟨k + h, add_mem km hm, fun s l => by simp [hl s (by omega), k0 s (by omega)], by rwa [map_add, ← add_assoc]⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.IsClass
