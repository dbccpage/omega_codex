import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketStrictness
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.ThreeStages
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingClassDigitStatements

namespace PadicSections
namespace B
namespace NormalFormDeepening
variable {E : Type}

theorem prj_apply (d : ℕ) (f : WordCombination₃ E) (l : List E) :
    prj d f l = if l.length = d then f l else 0 := by
  simp [prj, Finsupp.filter_apply]

theorem prj_add (d : ℕ) (f g : WordCombination₃ E) : prj d (f + g) = prj d f + prj d g := by
  ext l; simp only [prj_apply, Finsupp.add_apply]; split_ifs <;> simp

theorem prj_zero (d : ℕ) : prj d (0 : WordCombination₃ E) = 0 := by
  ext l; simp [prj_apply]

theorem prj_sub (d : ℕ) (f g : WordCombination₃ E) : prj d (f - g) = prj d f - prj d g := by
  ext l; simp only [prj_apply, Finsupp.sub_apply]; split_ifs <;> simp

theorem prj_smul (d : ℕ) (c : ℤ) (f : WordCombination₃ E) : prj d (c • f) = c • prj d f := by
  ext l; simp only [prj_apply, Finsupp.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem prj_homog {e : ℕ} (d : ℕ) {g : WordCombination₃ E} (h : Homog e g) :
    prj d g = if e = d then g else 0 := by
  ext l
  rw [prj_apply]
  by_cases hl : l ∈ g.support
  · have := h l hl
    split_ifs <;> simp_all
  · rw [Finsupp.notMem_support_iff] at hl
    split_ifs <;> simp [hl]

theorem homog_single (l : List E) (c : ℤ) : Homog l.length (Finsupp.single l c) := by
  intro l' hl'
  have := Finsupp.support_single_subset hl'
  simp at this; rw [this]

theorem prj_comm (φ : WordCombination₃ E →+ WordCombination₃ E) (s : ℕ)
    (hφ : ∀ l c, Homog (l.length + s) (φ (Finsupp.single l c))) (d : ℕ) (f : WordCombination₃ E) :
    prj (d + s) (φ f) = φ (prj d f) := by
  refine Finsupp.induction f ?_ ?_
  · simp [prj_zero]
  · intro l c f _ _ ih
    rw [map_add, prj_add, ih, prj_add, map_add, prj_homog _ (hφ l c),
      prj_homog _ (homog_single l c)]
    congr 1
    by_cases h : l.length = d
    · simp [h]
    · rw [if_neg (by omega), if_neg h, map_zero]

theorem fil_mono {p : ℕ} {wt : E → ℕ} {n n' : ℕ} (h : n ≤ n') {f : WordCombination₃ E}
    (hf : f ∈ Fil p wt n') : f ∈ Fil p wt n := by
  intro l
  exact (pow_dvd_pow _ (by omega)).trans (hf l)

theorem prj_fil {p : ℕ} {wt : E → ℕ} {n : ℕ} (d : ℕ) {f : WordCombination₃ E} (hf : f ∈ Fil p wt n) :
    prj d f ∈ Fil p wt n := by
  intro l
  rw [prj_apply]
  split_ifs
  · exact hf l
  · exact dvd_zero _

theorem fil_of_prj {p : ℕ} {wt : E → ℕ} {n : ℕ} {f : WordCombination₃ E}
    (h : ∀ d, prj d f ∈ Fil p wt n) : f ∈ Fil p wt n := by
  intro l
  have := h l.length l
  rwa [prj_apply, if_pos rfl] at this

theorem fil_letter {p : ℕ} {wt : E → ℕ} {n : ℕ} {f : WordCombination₃ E} (hf : f ∈ Fil p wt n) (e : E) :
    (p : ℤ) ^ (n - wt e) ∣ f [e] := by
  have := hf [e]
  simpa [wordWeight] using this

end NormalFormDeepening
end B
end PadicSections

namespace PadicSections
namespace B
namespace NormalFormDeepening
variable {E : Type}

noncomputable def adH [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) : WordCombination₃ E →+ WordCombination₃ E where
  toFun := wordBracket₂ x u
  map_zero' := by ext l; simp [BracketStrictness.adWord_apply]
  map_add' f g := by
    ext l
    simp only [BracketStrictness.adWord_apply, Finsupp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring

theorem adH_apply_eq_adWord [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (f : WordCombination₃ E) :
    adH x u f = wordBracket₂ x u f := rfl

theorem adWord_homog [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (l : List E) (c : ℤ) :
    Homog (l.length + 1) (adH x u (Finsupp.single l c)) := by
  intro l' hl'
  rw [Finsupp.mem_support_iff, adH_apply_eq_adWord] at hl'
  by_contra hne
  apply hl'
  rw [BracketStrictness.adWord_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : (if l'.head? = some (x k) then (Finsupp.single l c) l'.tail else 0) = 0 := by
    split_ifs with h
    · rw [Finsupp.single_apply, if_neg]
      intro h'; apply hne; rw [h']; exact (BracketStrictness.wordWeight_eq_add_tail (fun _ => 0) h).2
    · rfl
  have h2 : (if l'.getLast? = some (x k) then (Finsupp.single l c) l'.dropLast else 0) = 0 := by
    split_ifs with h
    · rw [Finsupp.single_apply, if_neg]
      intro h'; apply hne; rw [h']; exact (BracketStrictness.wordWeight_eq_dropLast_add (fun _ => 0) h).2
    · rfl
  rw [h1, h2]; simp

theorem prj_adWord [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (d : ℕ) (f : WordCombination₃ E) :
    prj (d + 1) (wordBracket₂ x u f) = wordBracket₂ x u (prj d f) :=
  prj_comm (adH x u) 1 (adWord_homog x u) d f

theorem adWord_smul [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (c : ℤ) (f : WordCombination₃ E) :
    wordBracket₂ x u (c • f) = c • wordBracket₂ x u f := map_zsmul (adH x u) c f

theorem adWord_sub [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (f g : WordCombination₃ E) :
    wordBracket₂ x u (f - g) = wordBracket₂ x u f - wordBracket₂ x u g := map_sub (adH x u) f g

theorem adWord_add [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) (f g : WordCombination₃ E) :
    wordBracket₂ x u (f + g) = wordBracket₂ x u f + wordBracket₂ x u g := map_add (adH x u) f g

theorem adWord_vec [DecidableEq E] (x : Fin 3 → E) (u : Fin 3 → ℤ) : wordBracket₂ x u (vec x u) = 0 := by
  simp only [wordBracket₂, vec, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    Finset.smul_sum, smul_sub, Finsupp.smul_single, Finset.sum_sub_distrib, smul_eq_mul]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp [mul_comm]

theorem vec_homog (x : Fin 3 → E) (u : Fin 3 → ℤ) : Homog 1 (vec x u) := by
  classical
  intro l hl
  have := Finsupp.support_finsetSum hl
  simp only [Finset.mem_biUnion] at this
  obtain ⟨k, _, hk⟩ := this
  have := Finsupp.support_single_subset hk
  simp at this; rw [this]; rfl

theorem vec_apply_x (x : Fin 3 → E) (hx : Function.Injective x) (u : Fin 3 → ℤ) (k : Fin 3) :
    vec x u [x k] = u k := by
  classical
  simp only [vec, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; rw [Finsupp.single_apply, if_neg]; intro h; simp at h; exact hb (hx h)
  · simp

end NormalFormDeepening
end B
end PadicSections

namespace PadicSections
namespace B
namespace NormalFormDeepening

section D
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r)

theorem prj_der (k : Fin 2) (d : ℕ) (f : WordCombination₃ Λ.E) : prj d (δ.der k f) = δ.der k (prj d f) := by
  have := prj_comm (δ.der k) 0 (fun l c => by
    simpa using δ.der_hom k l.length _ (homog_single l c)) d f
  simpa using this

theorem D_add (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (f g : WordCombination₃ Λ.E) :
    δ.D v j u a (f + g) = δ.D v j u a f + δ.D v j u a g := by
  simp only [WordDerivationPair.D, map_add, adWord_add, smul_add]; abel

theorem D_sub (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (f g : WordCombination₃ Λ.E) :
    δ.D v j u a (f - g) = δ.D v j u a f - δ.D v j u a g := by
  exact eq_sub_of_add_eq (by rw [← D_add, sub_add_cancel])

theorem D_vec (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (ν : ℤ) :
    δ.D v j u a (ν • vec Λ.x u) =
      ((p : ℤ) ^ v * ν) • (a 0 • δ.der 0 (vec Λ.x u) + a 1 • δ.der 1 (vec Λ.x u)) := by
  simp only [WordDerivationPair.D, map_zsmul, adWord_smul, adWord_vec, smul_zero, add_zero, mul_smul, smul_add]
  rw [smul_comm ν (a 0), smul_comm ν (a 1)]

theorem prj_D (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (d : ℕ) (f : WordCombination₃ Λ.E) :
    prj (d + 1) (δ.D v j u a f) = (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1) f) +
      a 1 • δ.der 1 (prj (d + 1) f)) + (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj d f) := by
  simp only [WordDerivationPair.D, prj_add, prj_smul, prj_der, prj_adWord]

theorem der_comb_fil (a : Fin 2 → ℤ) (n : ℕ) (f : WordCombination₃ Λ.E) (hf : f ∈ Fil p Λ.wt n) :
    a 0 • δ.der 0 f + a 1 • δ.der 1 f ∈ Fil p Λ.wt n :=
  add_mem (zsmul_mem_fil _ _ _ _ _ (δ.der_fil 0 n f hf)) (zsmul_mem_fil _ _ _ _ _ (δ.der_fil 1 n f hf))

theorem D_fil [Fact p.Prime] (v j : ℕ) (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ)
    (n : ℕ) (f : WordCombination₃ Λ.E) (hf : f ∈ Fil p Λ.wt n) : δ.D v j u a f ∈ Fil p Λ.wt (n + v) := by
  refine add_mem ((weightOfMultiple_holds p Λ.wt n v _).2 (der_comb_fil δ a n f hf)) ?_
  have h1 := weightOfBracket_holds p w₁ Λ u n f hf
  have h2 := (weightOfMultiple_holds p Λ.wt (n + w₁) j _).2 h1
  rwa [show n + w₁ + j = n + v by omega] at h2

theorem der_vec (k : Fin 2) (u : Fin 3 → ℤ) (e : Λ.E) :
    δ.der k (vec Λ.x u) [e] = LetterImage Λ.x (δ.A k) u e := by
  classical
  have h : vec Λ.x u = ∑ l, u l • Finsupp.single [Λ.x l] (1 : ℤ) := by
    simp [vec]
  rw [h, map_sum]
  simp only [map_zsmul, δ.der_T, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, List.cons.injEq, and_true, LetterImage]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq']; simp

end D

end NormalFormDeepening
end B
end PadicSections

namespace PadicSections
namespace B
namespace NormalFormDeepening

theorem smul_vec_fil {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (u : Fin 3 → ℤ) (n : ℕ) (μ : ℤ)
    (hμ : (p : ℤ) ^ (n - w₁) ∣ μ) : μ • vec Λ.x u ∈ Fil p Λ.wt n := by
  classical
  simp only [vec, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  refine AddSubgroup.sum_mem _ fun k _ => ?_
  intro l
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h; simp only [wordWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Λ.x_wt]
    exact dvd_mul_of_dvd_left hμ _
  · exact dvd_zero _

theorem vec_P {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (u : Fin 3 → ℤ) : vec Λ.x u ∈ Λ.P :=
  AddSubgroup.sum_mem _ fun k _ => Λ.P_T (Λ.x k) (u k)

theorem deg1_step {p w₁ r : ℕ} [Fact p.Prime] (Λ : WeightedWordData p w₁) (δ : WordDerivationPair Λ r) (v j : ℕ)
    (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (k : Fin 3) (hk : ¬ (p : ℤ) ∣ u k)
    (n : ℕ) (y : WordCombination₃ Λ.E) (hyP : y ∈ Λ.P) (hy : y ∈ Fil p Λ.wt n)
    (hyk : (p : ℤ) ^ (n + 1 - w₁) ∣ y [Λ.x k])
    (hD : ∀ d, 2 ≤ d → prj d (δ.D v j u a y) ∈ Fil p Λ.wt (n + v + 1)) :
    y ∈ Fil p Λ.wt (n + 1) := by
  set L := y.support.sup List.length
  have hz : ∀ d, L < d → prj d y = 0 := by
    intro d hd; ext l; rw [prj_apply]
    split_ifs with h
    · by_contra hne
      have hl : l ∈ y.support := Finsupp.mem_support_iff.2 (by simpa using hne)
      have := Finset.le_sup (f := List.length) hl
      omega
    · rfl
  have key : ∀ m d, L < d + m → 1 ≤ d → prj d y ∈ Fil p Λ.wt (n + 1) := by
    intro m
    induction m with
    | zero => intro d hd _; rw [hz d (by omega)]; exact zero_mem _
    | succ m ih =>
      intro d hd h1
      have h2 := ih (d + 1) (by omega) (by omega)
      refine bracketStrictness_holds p w₁ Λ u k hk n (prj d y) (Λ.P_deg y hyP d) ?_ (prj_fil d hy) ?_
      · rw [prj_apply]; split_ifs
        · exact hyk
        · exact dvd_zero _
      · have e1 := prj_D δ v j u a d y
        have h3 : (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj d y) ∈ Fil p Λ.wt (n + w₁ + 1 + j) := by
          have e2 : (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj d y) = prj (d + 1) (δ.D v j u a y) -
              (p : ℤ) ^ v • (a 0 • δ.der 0 (prj (d + 1) y) + a 1 • δ.der 1 (prj (d + 1) y)) := by
            rw [e1]; abel
          rw [e2, show n + w₁ + 1 + j = n + v + 1 by omega]
          refine sub_mem (hD (d + 1) (by omega)) ?_
          have := (weightOfMultiple_holds p Λ.wt (n + 1) v _).2 (der_comb_fil δ a _ _ h2)
          rwa [show n + 1 + v = n + v + 1 by omega] at this
        exact (weightOfMultiple_holds p Λ.wt (n + w₁ + 1) j _).1 h3
  refine fil_of_prj fun d => ?_
  by_cases hd : d = 0
  · subst hd
    intro l; rw [prj_apply]
    split_ifs with h
    · rw [List.length_eq_zero_iff.1 h, Λ.P_nil y hyP]; exact dvd_zero _
    · exact dvd_zero _
  · exact key (L + 1) d (by omega) (by omega)

end NormalFormDeepening
end B
end PadicSections

namespace PadicSections
namespace B
namespace NormalFormDeepening

theorem cl3_deg1 : DegreeOneTestSymbol := by
  intro p _ w₁ r v j i i₁ wmax Λ hn hw F _ Φ δ hδ G _ α s c hc N hN hF g hg
  obtain ⟨hS, hT, hH⟩ := hF
  obtain ⟨μ, f, hf, hμ, hmem⟩ := hT g hg
  obtain ⟨k, hk⟩ := hg.1
  have hv := hn.hv
  have hi := hn.hi
  have hw0 := hw (Λ.x 0)
  rw [Λ.x_wt] at hw0
  have hNv : w₁ ≤ N - v := by omega
  have hsgf := Φ.auxElement_mem _ hNv f hf
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  obtain ⟨b0, b, hb⟩ : IsCoprime ((p : ℤ) ^ (N - v + r)) (s.u g k) :=
    ((hpz.irreducible.coprime_iff_not_dvd).2 hk).pow_left
  set ψ := Φ.sg (N - v) f + μ • vec Λ.x (s.u g) with hψ
  have hψP : ψ ∈ Λ.P := add_mem (Φ.symbol_mem_P _ hNv f hf) (zsmul_mem (vec_P Λ _) μ)
  have hψk : (p : ℤ) ^ (N - v - w₁ - i) ∣ ψ [Λ.x k] := by
    rw [hψ, Finsupp.add_apply, Finsupp.smul_apply, vec_apply_x _ Λ.x_inj, smul_eq_mul]
    refine dvd_add ?_ (dvd_mul_of_dvd_left hμ _)
    have := fil_letter hsgf (Λ.x k)
    rw [Λ.x_wt] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  set ν := b * ψ [Λ.x k] with hν
  have hνd : (p : ℤ) ^ (N - v - w₁ - i) ∣ ν := dvd_mul_of_dvd_right hψk _
  set y := ψ - ν • vec Λ.x (s.u g) with hy
  have hyP : y ∈ Λ.P := sub_mem hψP (zsmul_mem (vec_P Λ _) ν)
  have hyk : (p : ℤ) ^ (N - v + r) ∣ y [Λ.x k] := by
    have e : y [Λ.x k] = b0 * (p : ℤ) ^ (N - v + r) * ψ [Λ.x k] := by
      rw [hy, Finsupp.sub_apply, Finsupp.smul_apply, vec_apply_x _ Λ.x_inj, smul_eq_mul, hν]
      linear_combination (-(ψ [Λ.x k])) * hb
    rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hDy : ∀ d, 2 ≤ d → prj d (δ.D v j (s.u g) (s.a g) y) ∈ Fil p Λ.wt (N + (r - i)) := by
    intro d hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [hy, D_sub, prj_sub, D_vec, prj_smul, prj_add, prj_smul, prj_smul, prj_der, prj_der,
      prj_homog _ (vec_homog _ _), if_neg (by omega)]
    simp only [map_zero, smul_zero, add_zero, sub_zero]
    have h1 := prj_fil (d' + 1) hmem
    rw [prj_sub] at h1
    have h2 := hH g (d' + 1) hd
    have := sub_mem h2 h1
    simpa using this
  have hbase : y ∈ Fil p Λ.wt (N - v - i) := by
    have e : N - v - i - w₁ = N - v - w₁ - i := by omega
    refine sub_mem (add_mem (fil_mono (by omega) hsgf) (smul_vec_fil Λ _ _ μ (by rw [e]; exact hμ)))
      (smul_vec_fil Λ _ _ ν (by rw [e]; exact hνd))
  have key : ∀ t, t ≤ r → y ∈ Fil p Λ.wt (N - v - i + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hbase
    | succ t ih =>
      intro ht
      exact deg1_step Λ δ v j hv (s.u g) (s.a g) k hk (N - v - i + t) y hyP (ih (by omega))
        ((pow_dvd_pow _ (by omega)).trans hyk) (fun d hd => fil_mono (by omega) (hDy d hd))
  refine ⟨ν, hνd, ?_⟩
  have hDy' := D_fil δ v j hv (s.u g) (s.a g) _ y (key r le_rfl)
  have e2 : Φ.sg N (c g) - δ.D v j (s.u g) (s.a g) (ν • vec Λ.x (s.u g)) =
      (Φ.sg N (c g) - δ.D v j (s.u g) (s.a g) ψ) + δ.D v j (s.u g) (s.a g) y := by
    rw [hy, D_sub]; abel
  rw [e2]
  exact add_mem hmem (fil_mono (by omega) hDy')

end NormalFormDeepening
end B
end PadicSections
