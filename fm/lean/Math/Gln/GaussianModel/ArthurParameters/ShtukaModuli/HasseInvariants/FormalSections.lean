import Gln.GaussianModel.ArthurParameters.ShtukaModuli.IsomorphismsAndDivisors

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety Finset

theorem IsSection.prod {τ : Type} {e : τ → Fin w.length → ℤ} {f : τ → Value 𝔖} (p : ∀ i, IsSection (e i) (f i)) (s : Finset τ) :
    IsSection (∑ i ∈ s, e i) fun _ _ _ _ x => ∏ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using IsSection.const (𝔖 := 𝔖) 1
  | cons i s _ ih => simpa only [sum_cons, Finset.prod_cons] using (p i).mul ih

theorem IsSection.sum {τ : Type} {e : Fin w.length → ℤ} {f : τ → Value 𝔖} (p : ∀ i, IsSection e (f i)) (s : Finset τ) :
    IsSection e fun _ _ _ _ x => ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => simpa only [sum_cons] using (p i).add ih

open Classical in
def Shtuka.stratum (x : Shtuka R 𝔖) : Finset (Fin w.length) := {j | x.moves j.1 ≠ 0}

@[simp] theorem Shtuka.mem_stratum {x : Shtuka R 𝔖} {j} : j ∈ x.stratum ↔ x.moves j ≠ 0 := by simp [stratum]

structure IsHasse {τ : Type} (s : τ → Value 𝔖) (t : τ → Fin (w.length + 1) → Value 𝔖) : Prop where
  free (z : Path 𝔊.k 𝔖) : ∃ i, s i z.family ≠ 0
  zero_iff {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsDomain R] [IsLocalRing R] (x : Family R 𝔖) {i} {m : Fin _} :
    s i x ≠ 0 → #x.stratum ≤ m → (t i m x = 0 ↔ #x.stratum < m)
  agree {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsDomain R] [IsLocalRing R] (x : Family R 𝔖) (i i') {m : Fin _} :
    #x.stratum ≤ m → s i' x * t i m x = s i x * t i' m x

variable (𝔖) in
def Matches (j : ℕ) (e e' : Fin w.length → ℤ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (A B : σ → Value 𝔖), (∀ i, IsSection e (A i)) ∧ (∀ i, IsSection e' (B i)) ∧
  (∀ z : Path 𝔊.k 𝔖, (∃ i, A i z.family ≠ 0) ∧ ∃ i, B i z.family ≠ 0) ∧
    ∀ (R : Type) [CommRing R] [Algebra 𝔊.k R] [IsDomain R] [IsLocalRing R] (x : Family R 𝔖) i i', x.moves j = 0 → A i x * B i' x = A i' x * B i x

theorem exists_isHasse (e : Fin (w.length + 1) → Fin w.length → ℤ) (b : Fin w.length → ℤ) (succ : ∀ l, e l.succ = e l.castSucc + Pi.single l (b l))
    (same : ∀ l : Fin w.length, Matches 𝔖 l (e l.castSucc) (e l.succ)) (H : Fin w.length → ℤ)
    (strata : ∀ J : Finset (Fin w.length), ∃ (u : Fin w.length → ℕ) (v : Fin w.length → ℤ), (∀ i, u i ≠ 0 ↔ i ∈ J) ∧ (∀ l ∈ J, v l = 0) ∧
      ∀ l, H l + ∑ i, u i * meet 𝔊 w i l = v l * b l) :
    ∃ (τ : Type) (_ : Fintype τ) (s : τ → Value 𝔖) (t : _) (K : ℕ), IsHasse s t ∧ (∀ i, IsSection (∑ l : Fin _, (K • e l.castSucc + K • e l.succ)) (s i)) ∧
      ∀ i m, IsSection (H + ∑ l : Fin _, (K • e l.castSucc + K • e l.succ)) (t i m) := by
  classical
  choose u v hu hv sum using strata
  choose σ _ A B hA hB free prop using same
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : _ × _ => (v p.1 p.2).natAbs
  choose α β eα eβ using fun J l => show ∃ α β : ℕ, α = K - v J l ∧ β = K + v J l from
    ⟨(K - v J l).toNat, (K + v J l).toNat, by have := hK (J, l); dsimp only at this; omega⟩
  let T (i : ∀ l, Finset (σ l)) (J) : Value 𝔖 := fun _ _ _ _ x => ∏ l, divisor 𝔖 l x ^ u J l * ((∑ c ∈ i l, A l c x) ^ α J l * (∑ c ∈ i l, B l c x) ^ β J l)
  have value {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsDomain R] (x : Family R 𝔖) (i) {m} (le : #x.stratum ≤ m) :
      ∑ J ∈ powersetCard m .univ, T i J x = if #x.stratum = m then T i x.stratum x else 0 := by
    rw [sum_congr rfl (g := fun J => if J = x.stratum then T i J x else 0) fun J c => left_eq_ite_iff.2 fun ne => ?_]
    · simp
    obtain ⟨l, p, q⟩ := not_subset.1 fun h => ne (eq_of_subset_of_card_le h (by simp at c; omega))
    exact prod_eq_zero (mem_univ l) (by simp at q; simp [divisor, q, (hu J l).2 p, (Nat.sub_pos_of_lt 𝔊.F₀.one_lt_q).ne'])
  refine ⟨∀ l, Finset (σ l), inferInstance, _, fun i m _ _ _ _ x => ∑ J ∈ powersetCard m .univ, T i J x, K, ⟨fun z => ?_, fun x i m ne le => ?_, fun x i i' m le => ?_⟩,
    fun i => .prod (fun l => ((IsSection.sum (hA l) (i l)).pow K).mul ((IsSection.sum (hB l) (i l)).pow K)) _, fun i m => .sum (fun J => ?_) _⟩
  · suffices ∀ l, ∃ i : Finset (σ l), ∑ c ∈ i, A l c z.family ≠ 0 ∧ ∑ c ∈ i, B l c z.family ≠ 0 by choose i p using this; exact ⟨i, by simp [prod_eq_zero_iff, p]⟩
    intro l
    obtain ⟨⟨a, p⟩, c, q⟩ := free l z
    by_contra! no
    have r : B l a z.family = 0 := by simpa [p] using no {a}
    have s : A l c z.family = 0 := by simpa [q] using no {c}
    simpa [show a ≠ c by rintro rfl; exact p s, p, q, r, s] using no {a, c}
  · rw [value x i le, le.lt_iff_ne, ite_eq_right_iff, imp_iff_not]
    refine prod_ne_zero_iff.2 fun l _ => ?_
    have ne := prod_ne_zero_iff.1 ne l (mem_univ _)
    have := hu x.stratum l; have := eα x.stratum l; have := eβ x.stratum l
    simp only [divisor, Shtuka.mem_stratum, ne_eq, mul_eq_zero, pow_eq_zero_iff', Units.ne_zero, or_false] at *
    grind only
  · simp only [value x _ le, mul_ite, mul_zero, T, ← prod_mul_distrib]
    congr 2; funext l
    have p := eα x.stratum l; have q := eβ x.stratum l
    generalize α x.stratum l = a at p ⊢; generalize β x.stratum l = c at q ⊢
    by_cases z : x.moves l = 0
    case neg => have := hv _ l (Shtuka.mem_stratum.2 z); rw [show a = K by omega, show c = K by omega]; ring
    have : (∑ c ∈ i l, A l c x) * ∑ c ∈ i' l, B l c x = (∑ c ∈ i' l, A l c x) * ∑ c ∈ i l, B l c x := by
      rw [sum_mul_sum, sum_mul_sum, sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => prop l _ x _ _ z
    generalize ∑ c ∈ i l, A l c x = P, ∑ c ∈ i l, B l c x = Q, ∑ c ∈ i' l, A l c x = P', ∑ c ∈ i' l, B l c x = Q', divisor 𝔖 l x ^ _ = D at this ⊢
    obtain ⟨k, e | e⟩ := (v x.stratum l).eq_nat_or_neg
    · rw [show K = a + k by omega, show c = a + k + k by omega]
      linear_combination -D * (P * P') ^ a * (Q * Q') ^ (a + k) * congr($this ^ k)
    · rw [show K = c + k by omega, show a = c + k + k by omega]
      linear_combination D * (P * P') ^ (c + k) * (Q * Q') ^ c * congr($this ^ k)
  · convert IsSection.prod (fun l => ((isSection_divisor l).pow (u J l)).mul
      (((IsSection.sum (hA l) (i l)).pow (α J l)).mul ((IsSection.sum (hB l) (i l)).pow (β J l)))) .univ using 1
    have : H = ∑ l, (u J l • -meet 𝔊 w l + v J l • Pi.single l (b l)) := by ext l; simp [sum_add_distrib, Pi.single_apply, ← sum J l]
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by simp only [← natCast_zsmul, eα, eβ, succ]; module

theorem IsHasse.twist {τ σ : Type} {s : τ → Value 𝔖} {t} (h : IsHasse s t) (ρ : σ → Value 𝔖) (free : ∀ z : Path 𝔊.k 𝔖, ∃ c, ρ c z.family ≠ 0) {k} (pos : k ≠ 0) :
    IsHasse (fun (i : τ × σ) _ _ _ _ x => (s i.1 x * ρ i.2 x) ^ k) fun i m _ _ _ _ x => (t i.1 m x * ρ i.2 x) ^ k where
  free z := have ⟨⟨i, p⟩, c, q⟩ := And.intro (h.free z) (free z); ⟨(i, c), by simp [p, q]⟩
  zero_iff x i m ne le := by simp [pos] at ne; simp [pos, ne, h.zero_iff x ne.1 le]
  agree x i i' m le := by rw [← mul_pow, ← mul_pow]; congr 1; linear_combination ρ i.2 x * ρ i'.2 x * h.agree x i.1 i'.1 le

namespace Embedding
variable (E : Embedding 𝔖)

abbrev insert (T : System 𝔖) : Embedding 𝔖 :=
  ⟨Option E.τ, (·.elim T E.sys), fun y z h => E.embeds.separates y z fun s => h (some s), fun z v h => E.embeds.immersion z v fun s => h (some s)⟩

def HasFlag : Prop := ∃ (H : E.τ → ℤ) (τ : Type) (s : τ → E.P.Form) (t : τ → Fin (w.length + 1) → E.P.Form), (∀ s, 0 < H s) ∧
  (∀ i m, (t i m).deg - (s i).deg = H) ∧ IsHasse (fun i _ _ _ _ x => E.eval x (s i).val) fun i m _ _ _ _ x => E.eval x (t i m).val

def monomial (c : ∀ s, (E.sys s).σ) (g : E.τ → ℕ) : E.P.Form :=
  ⟨fun s => g s, ∏ s, (E.form s (c s)).val ^ g s, by
    convert SetLike.prod_pow_mem_graded E.P.deg _ _ g (F := .univ) fun s _ => (E.form s (c s)).mem using 2
    change (fun s => (g s : ℤ)) = ∑ s, g s • (Pi.single s 1 : E.τ → ℤ)
    ext; simp [Pi.single_apply]⟩

theorem eval_monomial (x : Family R 𝔖) (c g) : E.eval x (E.monomial c g).val = ∏ s, (E.sys s).val (c s) x ^ g s := by simp [monomial]

theorem exists_hasFlag {τ : Type} [Fintype τ] {s : τ → Value 𝔖} {t} (h : IsHasse s t) {H : E.τ → ℕ} (pos : ∀ s, 0 < H s) {g : E.τ → ℤ}
    (hs : ∀ i, IsSection (E.weight g) (s i)) (ht : ∀ i m, IsSection (E.weight (fun s => H s) + E.weight g) (t i m)) : ∃ T, (E.insert T).HasFlag := by
  obtain ⟨k, hk⟩ := Finite.exists_le fun s => (g s).toNat
  choose r er using fun s => Int.le.dest (show g s ≤ k * H s by nlinarith [Int.toNat_le.1 (hk s), pos s])
  have sum : E.weight g + E.weight (fun s => r s) = k • E.weight fun s => H s := by rw [← map_add, ← map_nsmul]; exact congrArg _ (funext er)
  have free (z : Path 𝔊.k 𝔖) : ∃ c, ∀ g, E.eval z.family (E.monomial c g).val ≠ 0 := by
    choose c ne using fun s => (E.sys s).free z
    exact ⟨c, by simp [eval_monomial, prod_eq_zero_iff, ne]⟩
  let η (c g) : Value 𝔖 := fun _ _ _ _ x => E.eval x (E.monomial c g).val
  have hη (c g) : IsSection (E.weight fun s => (g s : ℕ)) (η c g) := E.isSection (E.monomial c g)
  let T : System 𝔖 :=
    { σ := (∀ s, (E.sys s).σ) × Option (τ × Option (Fin (w.length + 1)))
      weight := (k + 1) • E.weight fun s => H s
      val p _ _ _ _ x := p.2.elim (η p.1 H x ^ (k + 1)) fun i => i.2.elim (s i.1 x * (η p.1 r x * η p.1 H x)) fun m => t i.1 m x * η p.1 r x
      isSection := by
        rintro ⟨c, _ | ⟨i, _ | m⟩⟩
        · exact (hη c H).pow _
        · rw [succ_nsmul, ← sum, add_assoc]; exact (hs i).mul ((hη c r).mul (hη c H))
        · rw [succ_nsmul', ← sum, ← add_assoc]; exact (ht i m).mul (hη c r)
      free z := have ⟨c, ne⟩ := free z; ⟨(c, none), pow_ne_zero _ (ne H)⟩ }
  let M (c : ∀ s, (E.sys s).σ) (i) (a : ℕ) (g : E.τ → ℕ) := (E.insert T).monomial (fun | none => (c, i) | some s => c s) (·.elim a g)
  have eM {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] (x : Family R 𝔖) (c i a g) : (E.insert T).eval x (M c i a g).val = T.val (c, i) x ^ a * η c g x :=
    (eval_monomial ..).trans ((Fintype.prod_option _).trans (congrArg _ (E.eval_monomial x c g).symm))
  refine ⟨T, fun s => (s.elim 1 fun s => H s * (k + 1) : ℕ), τ × ∀ s, (E.sys s).σ, fun i => M i.2 (some (i.1, none)) ((k + 1) * 2) 0,
    fun i m => M i.2 none 1 (fun s => H s * (k + 1)) * M i.2 (some (i.1, some m)) ((k + 1) * 2) 0, ?_, fun i m => add_sub_cancel_right .., ?_⟩
  · rintro (_ | s); exacts [one_pos, Int.natCast_pos.2 (Nat.mul_pos (pos s) k.succ_pos)]
  convert h.twist (fun c _ _ _ _ x => η c r x * η c H x) (fun z => (free z).imp fun _ ne => mul_ne_zero (ne r) (ne H)) (k := (k + 1) * 2) (by omega) using 1
  · funext i _ _ _ _ x; rw [eM]; simp [T, η, eval_monomial]
  · funext i m _ _ _ _ x; rw [Form.val_mul, map_mul, eM, eM]
    simp only [T, η, eval_monomial, Option.elim, pow_mul, prod_pow, Pi.zero_apply, pow_zero, prod_const_one]; ring

end Embedding
end ArthurParameters.Carrier
