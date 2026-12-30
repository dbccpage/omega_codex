import Gln.GaussianModel.Cohomology.Spreading.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity

namespace GaussianCohomology.Spread

open Finset RamanujanBound Variety Koszul

variable {σ : Type} [LinearOrder σ] [Fintype σ] {D : Finset σ}

section

variable {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] {m : S} {t : σ → S} {c c' : Finset σ → M}

omit [Fintype σ] in
theorem d_congr (e : ∀ T, Disjoint T D → c T = c' T) {T : Finset σ} (h : Disjoint T D) : d t c T = d t c' T :=
  sum_congr rfl fun i _ => by rw [e _ (h.mono_left (erase_subset ..))]

theorem Depth.exists_d (h : Depth M m t) (z : d t c = 0) (top : c univ ∈ multiples M t univ) : ∃ (n : ℕ) (b : _), d t b = m ^ n • c := by
  let φ := LocalizedModule.mkLinearMap (.powers m) M
  have onto (y) : y ∈ sat m φ.range :=
    have ⟨⟨x, _, n, e⟩, q⟩ := IsLocalizedModule.surj (.powers m) φ y
    ⟨n, x, by subst e; exact q.symm⟩
  have ker {x} (e : φ x = 0) : x ∈ sat m (⊥ : Submodule S M) := by
    obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers m) φ).1 e
    exact ⟨n, e⟩
  obtain ⟨b, e⟩ : ∃ b, d t b = φ ∘ c := by
    refine exists_d_eq_of_regular t (fun a y hy => ?_) (by rw [d_comp, z]; ext; simp) (by simpa [multiples] using map_multiples φ top)
    rw [← (Set.toFinite (Set.Iio a)).coe_toFinset] at hy ⊢
    obtain ⟨n, x, e⟩ := onto y
    obtain ⟨w, hw⟩ := mem_multiples.1 (Submodule.smul_mem _ (m ^ n) hy)
    obtain ⟨r, v, hv⟩ := exists_denominator onto w
    obtain ⟨s, hs⟩ := ker (x := m ^ r • t a • x - ∑ i ∈ (Set.toFinite (Set.Iio a)).toFinset, t i • v i) <| by
      simp only [map_sub, map_sum, map_smul, show ∀ i, φ (v i) = m ^ r • w i from congrFun hv, smul_comm (t _) (m ^ _), ← smul_sum, hw, e, sub_self]
    obtain ⟨q, hq⟩ := h (Set.toFinite (Set.Iio a)).toFinset a (by simp) (m ^ (s + r) • x) <| by
      rw [smul_comm, pow_add, mul_smul, sub_eq_zero.1 ((smul_sub ..).symm.trans hs)]
      exact Submodule.smul_mem _ _ (mem_multiples.2 ⟨v, rfl⟩)
    obtain ⟨g, hg⟩ := (IsLocalizedModule.map_units φ (⟨_, q + (s + r) + n, rfl⟩ : Submonoid.powers m)).exists_left_inv
    refine Set.mem_of_eq_of_mem ?_ (map_multiples g (map_multiples φ hq))
    exact congr($hg y).symm.trans (congrArg g (show m ^ (q + (s + r) + n) • y = _ by simp only [map_smul, e, pow_add, mul_smul]))
  obtain ⟨n, b, hb⟩ := exists_denominator onto b
  obtain ⟨r, hr⟩ : d t b - m ^ n • c ∈ sat m (⊥ : Submodule S (Finset σ → M)) := by
    rw [← univ_sum_single (d t b - m ^ n • c)]
    refine sum_mem fun T _ => Exists.imp (fun r e => ?_) (ker (x := (d t b - m ^ n • c) T) ?_)
    · rw [← Pi.single_smul, (Submodule.mem_bot S).1 e, Pi.single_zero]; rfl
    · simpa [hb, e, sub_eq_zero] using congr($(d_comp t φ b) T).symm
  exact ⟨r + n, m ^ r • b, by simpa [smul_sub, sub_eq_zero, pow_add, mul_smul] using hr⟩

theorem Depth.exists_d_on (h : Depth M m fun i : {i // i ∉ D} => t i) (z : ∀ T, Disjoint T D → d t c T = 0) (top : c Dᶜ ∈ multiples M t Dᶜ) :
    ∃ (n : ℕ) (b : _), ∀ T, Disjoint T D → d t b T = m ^ n • c T := by
  let e := Function.Embedding.subtype (· ∉ D)
  have key (c : Finset σ → M) (T) : d (fun i : {i // i ∉ D} => t i) (fun U => c (U.map e)) T = d t c (T.map e) := by
    simp [d_apply, Koszul.sign, e, map_erase]
  have all : univ.map e = Dᶜ := by ext; simp [e]
  obtain ⟨n, b, hb⟩ := h.exists_d (c := fun U => c (U.map e)) (funext fun T => (key c T).trans (z _ (by simp +contextual [disjoint_left, e]))) <| by
    obtain ⟨y, q⟩ := mem_multiples.1 top
    rw [← all, sum_map] at q
    exact mem_multiples.2 ⟨_, q⟩
  refine ⟨n, fun T => b (T.subtype _), fun T hT => ?_⟩
  rw [← subtype_map_of_mem (p := (· ∉ D)) (s := T) (disjoint_left.1 hT), ← key]
  convert congr($hb (T.subtype _)) using 4
  ext i; simp [e, i.2]

end

variable {k : Type} [CommRing k] {X : Variety k} {M N : X.Mod} {m : X.Form} {t : σ → X.A} {τ g : X.G} (ht : ∀ i, t i ∈ X.deg τ)

variable (M m t τ D g) in
def Solved : Prop := ∀ c : Finset σ → M, (∀ T, c T ∈ M.deg (g + #T • τ)) → (∀ T, Disjoint T D → d t c T = 0) →
  ∃ (n : ℕ) (b : _), ∀ T, Disjoint T D → d t b T = m.val ^ n • c T

omit [Fintype σ] in
theorem Solved.prod (h : Solved D M m t τ g) (h' : Solved D N m t τ g) : Solved D (M.prod N) m t τ g := fun c hc z => by
  have e (c : Finset σ → M × N) (T) : d t c T = (d t (fun U => (c U).1) T, d t (fun U => (c U).2) T) := by
    ext <;> simp [d_apply, Prod.fst_sum, Prod.snd_sum]
  obtain ⟨n, a, p⟩ := h (fun U => (c U).1) (fun T => (hc T).1) fun T h => congr(($((e c T).symm.trans (z T h))).1)
  obtain ⟨r, b, q⟩ := h' (fun U => (c U).2) (fun T => (hc T).2) fun T h => congr(($((e c T).symm.trans (z T h))).2)
  refine ⟨n + r, fun U => ((m.val ^ r • a) U, (m.val ^ n • b) U), fun T h => (e _ T).trans (Prod.ext ?_ ?_)⟩
  · change d t (m.val ^ r • a) T = m.val ^ (n + r) • (c T).1
    rw [map_smul, Pi.smul_apply, p T h]; module
  · change d t (m.val ^ n • b) T = m.val ^ (n + r) • (c T).2
    rw [map_smul, Pi.smul_apply, q T h]; module

include ht

omit [Fintype σ] in
theorem Solved.graded (h : Solved D M m t τ g) {c : Finset σ → M} (hc : ∀ T, c T ∈ M.deg (g + #T • τ)) (z : ∀ T, Disjoint T D → d t c T = 0) :
    ∃ (n : ℕ) (b : Finset σ → M), (∀ T, b T ∈ M.deg (g + n • m.deg + #T • τ)) ∧ ∀ T, Disjoint T D → d t b T = m.val ^ n • c T := by
  obtain ⟨n, b, e⟩ := h c hc z
  refine ⟨n, fun T => M.proj _ (b T), fun T => M.proj_mem .., fun T h => ?_⟩
  rw [← M.proj_of_mem (g := g + n • m.deg + #T • τ) (M.smul_mem' (X.pow_mem m.mem n) (hc T)), ← e T h, d_apply, d_apply, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_zsmul, M.proj_smul (ht i), ← card_erase_add_one hi, succ_nsmul, ← add_assoc, add_sub_cancel_right]

theorem Solved.ker {f : M ⟶ N} (onto : ∀ y, y ∈ sat m.val f.hom.range) (h : Solved D M m t τ g) (h' : ∀ n : ℕ, Solved D N m t τ (g + n • m.deg)) :
    Solved D (Mod.ker f) m t τ g := fun c hc z => by
  have val (c : Finset σ → f.hom.ker) (T) : d t (fun U => (c U).1) T = (d t c T).1 := congr($(d_comp t f.hom.ker.subtype c) T)
  obtain ⟨n, b, hb, e⟩ := h.graded ht (c := fun U => (c U).1) hc fun T h => (val c T).trans congr(($(z T h)).1)
  obtain ⟨r, a, q⟩ := h' n (f.hom ∘ b) (fun T => f.map_mem (hb T)) fun T h => by simp [d_comp, e T h]
  obtain ⟨s, a, p⟩ := exists_denominator onto a
  let b' := m.val ^ s • m.val ^ r • b - d t a
  have mem (T) (h : Disjoint T D) : f (b' T) = 0 := by simpa [p, q T h, b', sub_eq_zero] using congr($(d_comp t f.hom a) T)
  refine ⟨s + r + n, fun T => if h : Disjoint T D then ⟨b' T, mem T h⟩ else 0, fun T h => Subtype.ext ?_⟩
  rw [← val, d_congr (c' := b') (fun T h => by simp [h]) h]
  simp [b', e T h, pow_add, mul_smul]

theorem Solved.mem_sat (h : Solved D M m t τ (g - #Dᶜ • τ)) {U : Submodule X.A M} (low : ∀ n : ℕ, ∀ y ∈ M.deg (g + n • m.deg - τ), y ∈ sat m.val U)
    {y : M} (hy : y ∈ M.deg g) : y ∈ sat m.val U := by
  obtain ⟨n, b, hb, e⟩ := h.graded ht (c := Pi.single Dᶜ y) (fun T => by obtain rfl | n := eq_or_ne T Dᶜ <;> simp [*]) fun T h =>
    sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_compl.2 (disjoint_left.1 h hi)) (notMem_erase i T)).symm]; simp
  refine mem_sat_of_pow (n := n) ?_
  rw [← show d t b Dᶜ = m.val ^ n • y by simpa using e Dᶜ disjoint_compl_left]
  exact sum_mem fun i hi => zsmul_mem (Submodule.smul_mem _ _ (low n _ (M.mem_of_eq (hb _) (by rw [← card_erase_add_one hi]; module)))) _

theorem Solved.insert {l : σ} (hl : l ∉ D) (dep : m.val * t l ∈ Ideal.span (t '' ↑(insert l D)ᶜ)) (h : Solved D M m t τ (g + m.deg)) :
    Solved (insert l D) M m t τ g := fun c hc z => by
  obtain ⟨r, hr, e⟩ : ∃ r : σ → X.A, (∀ i, r i ∈ X.deg m.deg) ∧ ∑ i ∈ (Insert.insert l D)ᶜ, r i * t i = m.val * t l := by
    obtain ⟨r, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' X.A).1 dep
    refine ⟨fun i => X.O.proj m.deg (r i), fun i => X.O.proj_mem .., ?_⟩
    rw [← X.O.proj_of_mem (X.mul_mem m.mem (ht l) rfl), ← e, map_sum]
    exact sum_congr rfl fun i _ => by rw [X.O.proj_smul_right (ht i), add_sub_cancel_right]; rfl
  let y := ∑ i ∈ (Insert.insert l D)ᶜ, r i • contract i c
  have dy (T) (h : Disjoint T (Insert.insert l D)) : d t y T = t l • m.val • c T := by
    rw [smul_comm, smul_smul, ← e, sum_smul, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_smul, ← d_contract]
    simp [contract, z _ (disjoint_insert_left.2 ⟨mem_compl.1 hi, h⟩)]
  let c' T := if l ∈ T then Koszul.sign l (T.erase l) • y (T.erase l) else m.val • c T
  obtain ⟨n, b, q⟩ := h c' (fun T => by
    unfold c'
    split_ifs with mem
    swap; exact M.smul_mem' m.mem (hc T)
    refine zsmul_mem ?_ _
    simp only [y, Finset.sum_apply]
    refine sum_mem fun i _ => M.smul_mem' (hr i) (h := g + #T • τ) ?_
    unfold contract
    split_ifs with hi
    · exact zero_mem _
    exact zsmul_mem (M.mem_of_eq (hc _) (by rw [card_insert_of_notMem hi, card_erase_add_one mem])) _) fun T hT => by
    by_cases mem : l ∈ T
    · have dis : Disjoint (T.erase l) (Insert.insert l D) := disjoint_insert_right.2 ⟨by simp, hT.mono_left (erase_subset ..)⟩
      have := d_contract t l c' (T.erase l)
      rw [d_congr (c' := y) (fun U h => by simp [contract, c', (disjoint_insert_right.1 h).1, smul_smul, Koszul.sign_mul_self]) dis, dy _ dis] at this
      have : Koszul.sign l (T.erase l) • d t c' T = 0 := by simpa [contract, insert_erase mem, c'] using this
      simpa [smul_smul, Koszul.sign_mul_self] using congr(Koszul.sign l (T.erase l) • $this)
    · have dis := disjoint_insert_right.2 ⟨mem, hT⟩
      rw [d_congr (c' := m.val • c) (fun U h => by simp [c', (disjoint_insert_right.1 h).1]) dis]
      simp [z T dis]
  refine ⟨n + 1, b, fun T h => ?_⟩
  rw [disjoint_insert_right] at h
  simp [q T h.2, c', h.1, pow_succ, mul_smul]

theorem solved_of_empty (dep : ∀ l, m.val * t l ∈ Ideal.span (t '' ↑Dᶜ)) (h : Solved ∅ M m t τ (g + #D • m.deg)) : Solved D M m t τ g := by
  induction D using Finset.induction_on generalizing g with
  | empty => simpa using h
  | insert l D hl ih =>
    refine .insert ht hl (dep l) (ih (fun i => Ideal.span_mono (Set.image_mono (by simp)) (dep i)) ?_)
    rwa [card_insert_of_notMem hl, succ_nsmul', ← add_assoc] at h

theorem exists_d_of_good (irr : X.irr ≤ (Ideal.span (.range t)).radical) (good : ∀ n ≤ Fintype.card σ, M.Good (g + n • τ)) {c : Finset σ → M}
    (hc : ∀ T, c T ∈ M.deg (g + #T • τ)) (z : d t c = 0) : c ∈ (d t).range := by
  rw [show c = ∑ p ∈ range (Fintype.card σ + 1), fun T => if #T = p then c T else 0 by ext T; simp [card_le_univ]]
  refine sum_mem fun p _ => Mod.koszulExact_of_good (s := fun i => ⟨τ, t i, ht i⟩) (p := p) (g := g) irr
    (fun T _ => by simpa using good _ (card_le_univ T)) _ ⟨fun T => by split_ifs <;> simp [hc], by simp +contextual⟩ (funext fun T => ?_)
  by_cases e : #T = p + 1
  · exact (sum_congr rfl fun i hi => by simp [hi, e]).trans congr($z T)
  · exact sum_eq_zero fun i hi => by simp [show #(T.erase i) ≠ p by have := card_erase_add_one hi; omega]

end GaussianCohomology.Spread
