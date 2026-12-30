import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.DimensionInequality
section

open Finset Subgroup

namespace LarsenPinkRootElements.Uni
open Classical
variable {G : Type} [Group G] [Fintype G]

theorem arith (M h r S a : ℕ) (hh : 0 < h) (hM : 0 < M) (e : M * S = h * a) (hr : r ≤ h)
    (h1 : (M + 2) * (h - r) ≤ h) (h2 : r ≤ S) (h3 : (M + 2) * (S - r) ≤ S) : S = h := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  simp only [Nat.add_sub_cancel_left] at h1 h3
  have a1 : (M + 1) * c ≤ r := by nlinarith
  have a2 : (M + 1) * d ≤ r := by nlinarith
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · have : c = 0 := by nlinarith
      omega
    · exact h
  have : a = M := by
    rcases lt_trichotomy a M with h | h | h
    · exfalso
      have : (r + c) * (a + 1) ≤ (r + c) * M := Nat.mul_le_mul_left _ h
      obtain rfl : c = 0 := by nlinarith [Nat.zero_le (M * d)]
      nlinarith [Nat.zero_le (M * d)]
    · exact h
    · exfalso
      have : (r + c) * (M + 1) ≤ (r + c) * a := Nat.mul_le_mul_left _ h
      obtain rfl : d = 0 := by nlinarith [Nat.zero_le (M * c)]
      nlinarith [Nat.zero_le (M * c)]
  subst this
  exact Nat.eq_of_mul_eq_mul_left hM (by rw [e, mul_comm])

theorem sum_tori {rs : G → Prop} {b : ℕ} (h0 : ∀ a x, rs x → rs (a * x * a⁻¹))
    (h1 : ∀ x, rs x → ∀ y ∈ centralizer {x}, ∀ z ∈ centralizer {x}, y * z = z * y)
    (h2 : ∀ x, rs x → (fs (centralizer {x}) (IsConj x)).card ≤ b)
    (h3 : ∀ x, rs x → (b.factorial + 2) * (fs (centralizer {x}) fun g => ¬ rs g).card ≤
      Nat.card (centralizer ({x} : Set G)))
    {H : Subgroup G} (hH : ∀ T ∈ tori rs H, T ≤ H)
    (h4 : (b.factorial + 2) * (fs H fun g => ¬ rs g).card ≤ Nat.card H) :
    ∑ T ∈ tori rs H, Nat.card T = Nat.card H := by
  obtain ⟨a, ha⟩ := dvd_tori h0 h2 hH
  rw [← mul_sum] at ha
  have e1 := card_split H rs
  have e2 : ∑ T ∈ tori rs H, Nat.card T =
      (fs H rs).card + ∑ T ∈ tori rs H, (fs T fun g => ¬ rs g).card := by
    rw [card_regularSemisimple_eq_sum_tori h1 hH, ← sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => (card_split T rs).symm
  refine arith _ _ (fs H rs).card _ a Nat.card_pos b.factorial_pos ha (by omega) ?_ (by omega) ?_
  · rwa [← e1, Nat.add_sub_cancel_left, e1]
  · conv_lhs => rw [e2, Nat.add_sub_cancel_left, mul_sum]
    refine sum_le_sum fun T hT => ?_
    obtain ⟨x, -, hr, rfl⟩ := mem_tori.1 hT
    exact h3 x hr

theorem jordan {p n : ℕ} (hc : p.Coprime n) (hG : ∀ g : G, g ^ (p * n) = 1) (H : Subgroup G) :
    Nat.card H = ∑ s ∈ fs H (fun s => s ^ n = 1),
      (fs (H ⊓ centralizer {s}) fun u => u ^ p = 1).card := by
  obtain ⟨f, hf1, hf2⟩ := Nat.chineseRemainder hc 0 1
  have k1 : ∀ u : G, u ^ p = 1 → u ^ f = 1 := fun u hu => by
    obtain ⟨c, hc⟩ := (Nat.modEq_zero_iff_dvd.1 hf1)
    rw [hc, pow_mul, hu, one_pow]
  have k2 : ∀ s : G, s ^ n = 1 → s ^ f = s := fun s hs => by
    rw [pow_eq_pow_of_modEq hf2 hs, pow_one]
  have k3 : ∀ g : G, (g ^ f) ^ n = 1 := fun g => by
    rw [← pow_mul, mul_comm, pow_mul]
    exact k1 _ (by rw [← pow_mul, mul_comm, hG])
  rw [← card_fs, Finset.card_eq_sum_card_fiberwise (f := fun g => g ^ f)
    (t := fs H (fun s => s ^ n = 1))]
  · refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hsH, hs⟩ := mem_fs.1 hs
    refine Finset.card_bij' (fun g _ => s⁻¹ * g) (fun u _ => s * u) ?_ ?_ (by simp) (by simp)
    · intro g hg
      simp only [mem_filter, mem_fs, and_true, Subgroup.mem_inf,
        mem_centralizer_singleton_iff] at hg ⊢
      have c : Commute s g := by rw [← hg.2]; exact Commute.pow_self g f
      refine ⟨⟨H.mul_mem (H.inv_mem hsH) hg.1, ?_⟩, ?_⟩
      · rw [mul_assoc, ← c.eq]; group
      · rw [c.inv_left.mul_pow, ← hg.2, inv_pow, ← pow_mul, mul_comm f, pow_mul,
          k2 _ (by rw [← pow_mul, hG]), inv_mul_cancel]
    · intro u hu
      simp only [mem_filter, mem_fs, and_true, Subgroup.mem_inf,
        mem_centralizer_singleton_iff] at hu ⊢
      have c : Commute s u := hu.1.2.symm
      exact ⟨H.mul_mem hsH hu.1.1, by rw [c.mul_pow, k2 s hs, k1 u hu.2, mul_one]⟩
  · intro g hg
    exact mem_fs.2 ⟨H.pow_mem (mem_fs.1 hg).1 f, k3 g⟩

theorem sum_tori_swap {rs : G → Prop} {n : ℕ}
    (h5 : ∀ x, rs x → ∀ y ∈ centralizer {x}, y ^ n = 1)
    {H : Subgroup G} (hH : ∀ T ∈ tori rs H, T ≤ H) :
    ∑ T ∈ tori rs H, Nat.card T =
      ∑ s ∈ fs H (fun s => s ^ n = 1), (tori rs (H ⊓ centralizer {s})).card := by
  have e1 : ∀ T ∈ tori rs H, Nat.card T =
      ∑ s ∈ fs H (fun s => s ^ n = 1), if s ∈ T then 1 else 0 := by
    intro T hT
    rw [← card_filter, ← card_fs]
    congr 1; ext s
    simp only [mem_fs, mem_filter, and_true]
    refine ⟨fun h => ⟨⟨hH T hT h, ?_⟩, h⟩, fun h => h.2⟩
    obtain ⟨x, -, hr, rfl⟩ := mem_tori.1 hT
    exact h5 x hr s h
  rw [Finset.sum_congr rfl e1, sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← card_filter]
  congr 1; ext T
  simp only [mem_filter, mem_tori, Subgroup.mem_inf, mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx, hr, rfl⟩, h⟩
    exact ⟨x, ⟨hx, (mem_centralizer_singleton_iff.1 h).symm⟩, hr, rfl⟩
  · rintro ⟨x, hx, hr, rfl⟩
    exact ⟨⟨x, hx.1, hr, rfl⟩, mem_centralizer_singleton_iff.2 hx.2.symm⟩

def Fam (n : ℕ) (Λ : Set G) : Prop := (∀ s ∈ Λ, s ^ n = 1) ∧ ∀ s ∈ Λ, ∀ t ∈ Λ, s * t = t * s

theorem card_unipotent_eq_card_tori {rs : G → Prop} {b p n : ℕ} (hc : p.Coprime n) (hG : ∀ g : G, g ^ (p * n) = 1)
    (h0 : ∀ a x, rs x → rs (a * x * a⁻¹))
    (h1 : ∀ x, rs x → ∀ y ∈ centralizer {x}, ∀ z ∈ centralizer {x}, y * z = z * y)
    (h2 : ∀ x, rs x → (fs (centralizer {x}) (IsConj x)).card ≤ b)
    (h5 : ∀ x, rs x → ∀ y ∈ centralizer {x}, y ^ n = 1)
    (h3 : ∀ Λ : Set G, Fam n Λ → (b.factorial + 2) * (fs (centralizer Λ) fun g => ¬ rs g).card ≤
      Nat.card (centralizer Λ)) (N : ℕ) :
    ∀ Λ : Set G, Fam n Λ → Nat.card (centralizer Λ) = N →
      ∑ T ∈ tori rs (centralizer Λ), Nat.card T = Nat.card (centralizer Λ) ∧
      (fs (centralizer Λ) fun u => u ^ p = 1).card = (tori rs (centralizer Λ)).card := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Λ hΛ hN
  have hH : ∀ T ∈ tori rs (centralizer Λ), T ≤ centralizer Λ := by
    intro T hT y hy s hs
    obtain ⟨x, hx, hr, rfl⟩ := mem_tori.1 hT
    exact h1 x hr s (mem_centralizer_singleton_iff.2 (hx s hs)) y hy
  have e := sum_tori h0 h1 h2 (fun x hx => h3 {x} ⟨by
    rintro _ rfl; exact h5 _ hx _ (mem_centralizer_singleton_iff.2 rfl), by
    rintro _ rfl _ rfl; rfl⟩) hH (h3 Λ hΛ)
  refine ⟨e, ?_⟩
  rw [sum_tori_swap h5 hH, jordan hc hG] at e
  have key : ∀ s ∈ fs (centralizer Λ) (fun s => s ^ n = 1),
      centralizer Λ ⊓ centralizer {s} = centralizer Λ ∨
      (fs (centralizer Λ ⊓ centralizer {s}) fun u => u ^ p = 1).card =
        (tori rs (centralizer Λ ⊓ centralizer {s})).card := by
    intro s hs
    obtain ⟨hs, hsn⟩ := mem_fs.1 hs
    rw [or_iff_not_imp_left]
    intro hne
    have e' : centralizer Λ ⊓ centralizer {s} = centralizer (insert s Λ) := by
      ext y; simp [mem_centralizer_iff, and_comm]
    rw [e'] at hne ⊢
    refine (ih _ ?_ _ ⟨?_, ?_⟩ rfl).2
    · rw [← hN]
      have hle : centralizer (insert s Λ) ≤ centralizer Λ := e' ▸ inf_le_left
      exact lt_of_le_of_ne (Subgroup.card_le_of_le hle)
        fun h => hne (Subgroup.eq_of_le_of_card_ge hle h.ge)
    · rintro t (rfl | ht)
      exacts [hsn, hΛ.1 t ht]
    · rintro t (rfl | ht) u (rfl | hu)
      exacts [rfl, (hs u hu).symm, hs t ht, hΛ.2 t ht u hu]
  have one : (1 : G) ∈ fs (centralizer Λ) (fun s => s ^ n = 1) :=
    mem_fs.2 ⟨Subgroup.one_mem _, one_pow _⟩
  have e1 : centralizer Λ ⊓ centralizer {1} = centralizer Λ :=
    inf_eq_left.2 fun y _ => by simp [mem_centralizer_iff]
  rcases lt_trichotomy (fs (centralizer Λ) fun u => u ^ p = 1).card
    (tori rs (centralizer Λ)).card with h | h | h
  · refine absurd e (ne_of_gt (sum_lt_sum (fun s hs => ?_) ⟨1, one, by rwa [e1]⟩))
    rcases key s hs with k | k
    · rw [k]; exact h.le
    · exact k.le
  · exact h
  · refine absurd e (ne_of_lt (sum_lt_sum (fun s hs => ?_) ⟨1, one, by rwa [e1]⟩))
    rcases key s hs with k | k
    · rw [k]; exact h.le
    · exact k.ge

theorem card_le_card_pow_eq_one_mul_centralizer_bound {rs : G → Prop} {b p n : ℕ} (hc : p.Coprime n) (hG : ∀ g : G, g ^ (p * n) = 1)
    (h0 : ∀ a x, rs x → rs (a * x * a⁻¹))
    (h1 : ∀ x, rs x → ∀ y ∈ centralizer {x}, ∀ z ∈ centralizer {x}, y * z = z * y)
    (h2 : ∀ x, rs x → (fs (centralizer {x}) (IsConj x)).card ≤ b)
    (h5 : ∀ x, rs x → ∀ y ∈ centralizer {x}, y ^ n = 1)
    (h3 : ∀ Λ : Set G, Fam n Λ → (b.factorial + 2) * (fs (centralizer Λ) fun g => ¬ rs g).card ≤
      Nat.card (centralizer Λ)) {B : ℝ}
    (h6 : ∀ x, rs x → (Nat.card (centralizer ({x} : Set G)) : ℝ) ≤ B) :
    (Nat.card G : ℝ) ≤ (fs ⊤ fun u : G => u ^ p = 1).card * B := by
  obtain ⟨e1, e2⟩ := card_unipotent_eq_card_tori hc hG h0 h1 h2 h5 h3 _ ∅ ⟨by simp, by simp⟩ rfl
  have e : centralizer (∅ : Set G) = ⊤ := by ext; simp [mem_centralizer_iff]
  rw [e] at e1 e2
  rw [e2, ← Subgroup.card_top, ← e1, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => ?_
  obtain ⟨x, -, hr, rfl⟩ := mem_tori.1 hT
  exact h6 x hr

end LarsenPinkRootElements.Uni
end
section

open scoped MatrixGroups Matrix
open Module

namespace LarsenPinkRootElements.Uni
variable {m : ℕ} {k : Type} [Field k]

def cj (g : GL (Fin m) k) : Mat m k →ₐ[k] Mat m k where
  toFun y := g.val * y * g⁻¹.val
  map_one' := by simp
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' a := by simp [Algebra.algebraMap_eq_smul_one]

theorem conj_apply_eq_mul_mul_inv (g : GL (Fin m) k) (y : Mat m k) : cj g y = g.val * y * g⁻¹.val := rfl

theorem matrixConj_matrixConj (g h : GL (Fin m) k) (y : Mat m k) : cj g (cj h y) = cj (g * h) y := by
  simp only [conj_apply_eq_mul_mul_inv, mul_inv_rev, Units.val_mul, mul_assoc]

theorem matrixConj_one (y : Mat m k) : cj 1 y = y := by simp [conj_apply_eq_mul_mul_inv]

theorem matrixConj_injective (g : GL (Fin m) k) : Function.Injective (cj g) := fun x y h => by
  have := congrArg (cj g⁻¹) h
  rwa [matrixConj_matrixConj, matrixConj_matrixConj, inv_mul_cancel, matrixConj_one, matrixConj_one] at this

theorem matrixConj_matrixConj_inv (g : GL (Fin m) k) (y : Mat m k) : cj g (cj g⁻¹ y) = y := by
  rw [matrixConj_matrixConj, mul_inv_cancel, matrixConj_one]

theorem trace_matrixConj₂ (g : GL (Fin m) k) (y : Mat m k) : (cj g y).trace = y.trace := by
  rw [conj_apply_eq_mul_mul_inv, Matrix.trace_mul_comm, Units.inv_mul_cancel_left]

def dg (g : GL (Fin m) k) : (Fin m → k) →ₐ[k] Mat m k := (cj g).comp (Matrix.diagonalAlgHom k)

theorem conjDiagonal_apply₂ (g : GL (Fin m) k) (d : Fin m → k) : dg g d = cj g (Matrix.diagonal d) := rfl

theorem dg_injective (g : GL (Fin m) k) : Function.Injective (dg g) := fun _ _ h =>
  Matrix.diagonal_injective (matrixConj_injective g h)

def RS (y : Mat m k) : Prop := ∃ g d, Function.Injective d ∧ y = dg g d

theorem RS.conj {y : Mat m k} (h : RS y) (a : GL (Fin m) k) : RS (cj a y) := by
  obtain ⟨g, d, hd, rfl⟩ := h
  exact ⟨a * g, d, hd, by rw [conjDiagonal_apply₂, conjDiagonal_apply₂, matrixConj_matrixConj]⟩

theorem exists_eq_dg_of_commute_dg {g : GL (Fin m) k} {d : Fin m → k} (hd : Function.Injective d) {y : Mat m k}
    (h : y * dg g d = dg g d * y) : ∃ e, y = dg g e := by
  rw [← matrixConj_matrixConj_inv g y, conjDiagonal_apply₂, ← map_mul, ← map_mul] at h
  have h := matrixConj_injective g h
  refine ⟨fun i => cj g⁻¹ y i i, ?_⟩
  conv_lhs => rw [← matrixConj_matrixConj_inv g y]
  rw [conjDiagonal_apply₂]; congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at this
    rw [Matrix.diagonal_apply_ne _ hij]
    by_contra hne
    exact hij (hd (mul_right_cancel₀ hne this)).symm

theorem exists_entry_eq_of_conj_conjDiagonal {g a : GL (Fin m) k} {d e : Fin m → k} (h : cj a (dg g d) = dg g e) (i : Fin m) :
    ∃ j, e i = d j := by
  have h := congrArg (cj g⁻¹) h
  rw [conjDiagonal_apply₂, conjDiagonal_apply₂, matrixConj_matrixConj, matrixConj_matrixConj, matrixConj_matrixConj, inv_mul_cancel, matrixConj_one, conj_apply_eq_mul_mul_inv] at h
  set b := g⁻¹ * a * g
  have h2 : b.val * Matrix.diagonal d = Matrix.diagonal e * b.val := by
    rw [← h, Units.inv_mul_cancel_right]
  by_contra hn
  push Not at hn
  have h3 : ∀ j, b.val i j = 0 := fun j => by
    have := congrFun (congrFun h2 i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at this
    by_contra hne
    exact hn j (mul_right_cancel₀ hne this).symm
  have h4 := congrFun (congrFun b.mul_inv i) i
  simp [Matrix.mul_apply, h3] at h4

theorem gl_of_set {s : Set (Fin m → k)} (h1 : LinearIndepOn k id s) (h2 : ⊤ ≤ Submodule.span k s) :
    ∃ g : GL (Fin m) k, Set.range g.val.col = s := by
  let b : Basis s k (Fin m → k) := Basis.mk h1 (by simpa using h2)
  let e := b.indexEquiv (Pi.basisFun k (Fin m))
  have hu : IsUnit (Matrix.of fun i j => (e.symm j).1 i : Mat m k) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact LinearIndependent.comp h1 e.symm e.symm.injective
  refine ⟨hu.unit, ?_⟩
  ext v
  constructor
  · rintro ⟨j, rfl⟩; exact (e.symm j).2
  · intro hv
    refine ⟨e ⟨v, hv⟩, ?_⟩
    ext i; simp [Matrix.col]

theorem eq_dg_of_mulVec_col_eq_smul {g : GL (Fin m) k} {y : Mat m k} {d : Fin m → k}
    (h : ∀ j, y *ᵥ g.val.col j = d j • g.val.col j) : y = dg g d := by
  have : y * g.val = g.val * Matrix.diagonal d := by
    ext i j
    have := congrFun (h j) i
    rw [Matrix.mul_diagonal, mul_comm]
    exact this
  rw [conjDiagonal_apply₂, conj_apply_eq_mul_mul_inv, ← this, Units.mul_inv_cancel_right]

theorem simul_diag [IsAlgClosed k] {n : ℕ} (hn : (n : k) ≠ 0) (Λ : Set (Mat m k))
    (h1 : ∀ s ∈ Λ, s ^ n = 1) (h2 : ∀ s ∈ Λ, ∀ t ∈ Λ, s * t = t * s) :
    ∃ g : GL (Fin m) k, ∀ s ∈ Λ, ∃ e, s = dg g e := by
  let f : Λ → End k (Fin m → k) := fun s => Matrix.toLinAlgEquiv' s.1
  have hs : ∀ s, (f s).IsFinitelySemisimple := fun s => by
    refine (End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.X_pow_sub_one_separable_iff.2 hn).squarefree ?_).isFinitelySemisimple
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, map_one]
    rw [← map_pow, h1 _ s.2, map_one, sub_self]
  have ht := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
    (fun s t _ => by
      change f s * f t = f t * f s
      simp only [f, ← map_mul, h2 _ s.2 _ t.2]) (fun s => End.iSup_maxGenEigenspace_eq_top _)
  simp only [(hs _).maxGenEigenspace_eq_eigenspace] at ht
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent k
    {v : Fin m → k | ∀ s ∈ Λ, ∃ c : k, s *ᵥ v = c • v}
  obtain ⟨g, hg⟩ := gl_of_set (s := b) hli (by
    rw [hsp, ← ht]
    refine iSup_le fun χ v hv => Submodule.subset_span fun s hs => ⟨χ ⟨s, hs⟩, ?_⟩
    have := End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv ⟨s, hs⟩)
    simpa [f] using this)
  refine ⟨g, fun s hs => ?_⟩
  have : ∀ j, ∃ c : k, s *ᵥ g.val.col j = c • g.val.col j := fun j =>
    hb (hg ▸ Set.mem_range_self j) s hs
  choose e he using this
  exact ⟨e, eq_dg_of_mulVec_col_eq_smul he⟩

theorem conjDiagonal_eq_one_of_pow_char_eq_one {l a : ℕ} [CharP k l] (hl : l.Prime) {g : GL (Fin m) k} {e : Fin m → k}
    (h : dg g e ^ l ^ a = 1) : dg g e = 1 := by
  have := Fact.mk hl
  rw [← map_pow, ← map_one (dg g)] at h
  have h := dg_injective g h
  rw [← map_one (dg g)]; congr 1
  ext i
  have h := congrFun h i
  simp only [Pi.pow_apply, Pi.one_apply] at h ⊢
  have : (e i - 1) ^ l ^ a = 0 := by rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hl.ne_zero) |>.1 this)

end LarsenPinkRootElements.Uni
end
section

open scoped MatrixGroups Matrix
open Module

namespace LarsenPinkRootElements.Uni
variable {m : ℕ} {k : Type} [Field k]

def gram {A : Type} [CommRing A] (y : Mat m A) : Mat m A :=
  Matrix.of fun i j => (y ^ (i.val + j.val)).trace

noncomputable def gen (m : ℕ) (k : Type) [Field k] : Mat m (MvPolynomial (Fin m × Fin m) k) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

noncomputable def disc (m : ℕ) (k : Type) [Field k] : MvPolynomial (Fin m × Fin m) k :=
  (gram (gen m k)).det

theorem ev_disc (y : Mat m k) : LarsenPink.ev y (disc m k) = (gram y).det := by
  set φ : MvPolynomial (Fin m × Fin m) k →ₐ[k] k := MvPolynomial.aeval fun ij => y ij.1 ij.2
  have e : φ.toRingHom.mapMatrix (gen m k) = y := by
    ext i j; simp [gen, φ]
  change φ.toRingHom _ = _
  rw [disc, RingHom.map_det]
  congr 1
  ext i j
  rw [← e]
  simp only [gram, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← RingHom.mapMatrix_apply, ← map_pow]
  simp [Matrix.trace]

theorem gen_pow (n : ℕ) : ∀ i j, ((gen m k ^ n) i j).IsHomogeneous n := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_zero _ _ _]
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ =>
      (ih i a).mul (MvPolynomial.isHomogeneous_X _ _)

theorem disc_hom : ∃ n ≤ 4 * m ^ 2, (disc m k).IsHomogeneous n := by
  refine ⟨(∑ i : Fin m, i.val) + ∑ i : Fin m, i.val, ?_, ?_⟩
  · have : ∑ i : Fin m, i.val ≤ m ^ 2 := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun i : Fin m => i.val) m fun i _ => i.2.le
      simpa [sq] using this
    omega
  · rw [disc, Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have h : (∏ i, gram (gen m k) (σ i) i).IsHomogeneous (∑ i : Fin m, ((σ i).val + i.val)) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => by
        simp only [gram, Matrix.of_apply, Matrix.trace, Matrix.diag]
        exact MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => gen_pow _ a a
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => i.val)] at h
    rcases Int.units_eq_one_or σ.sign with e | e <;> rw [e]
    · rwa [one_smul]
    · rw [Units.neg_smul, one_smul]; exact h.neg

theorem disc_ne {y : Mat m k} (h : RS y) : LarsenPink.ev y (disc m k) ≠ 0 := by
  obtain ⟨g, d, hd, rfl⟩ := h
  have : gram (dg g d) = (Matrix.vandermonde d)ᵀ * Matrix.vandermonde d := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, gram, Matrix.of_apply, ← map_pow, conjDiagonal_apply₂,
      trace_matrixConj₂, Matrix.trace_diagonal]
    rfl
  rw [ev_disc, this, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hd)

open Polynomial in
theorem card_roots [IsAlgClosed k] {y : Mat m k} (h : LarsenPink.ev y (disc m k) ≠ 0) :
    m ≤ (open Classical in y.charpoly.roots.toFinset.card) := by
  classical
  by_contra hlt
  push Not at hlt
  set p : k[X] := ∏ a ∈ y.charpoly.roots.toFinset, (X - C a) with hp
  have hmon : p.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hdeg : p.natDegree < m := by
    rw [hp, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a]
    simpa using hlt
  have hdvd : y.charpoly ∣ p ^ y.charpoly.roots.card := by
    conv_lhs => rw [(IsAlgClosed.splits y.charpoly).eq_prod_roots_of_monic y.charpoly_monic]
    rw [← Multiset.prod_replicate, ← Multiset.map_const']
    exact Multiset.prod_dvd_prod_of_dvd _ _ fun a ha =>
      Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.2 ha)
  have hnil : IsNilpotent (aeval y p) := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨_, by rw [← map_pow, hc, map_mul, Matrix.aeval_self_charpoly, zero_mul]⟩
  rw [ev_disc] at h
  have hz : (fun i : Fin m => p.coeff i) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero h (funext fun j => ?_)
    have c : Commute (aeval y p) (y ^ j.val) := by
      rw [← aeval_X_pow (R := k), Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    have := (Matrix.isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_right hnil)).eq_zero
    rw [aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • y ^ i),
      Finset.sum_mul, Matrix.trace_sum] at this
    simp only [smul_mul_assoc, ← pow_add, Matrix.trace_smul, smul_eq_mul] at this
    simpa [Matrix.vecMul, dotProduct, gram] using this
  have := congrFun hz ⟨_, hdeg⟩
  simp [hmon.coeff_natDegree] at this

theorem RS_of_ev_disc_ne_zero [IsAlgClosed k] {y : Mat m k} (h : LarsenPink.ev y (disc m k) ≠ 0) : RS y := by
  classical
  have h := card_roots h
  obtain ⟨d, hd, hr⟩ : ∃ d : Fin m → k, Function.Injective d ∧ ∀ i, y.charpoly.IsRoot (d i) := by
    let e := y.charpoly.roots.toFinset.equivFin.symm
    refine ⟨fun i => (e (Fin.castLE (by convert h) i)).1, fun i j hij => ?_, fun i => ?_⟩
    · exact Fin.castLE_injective _ (e.injective (Subtype.ext hij))
    · exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 (e _).2)
  have : ∀ i, ∃ v, End.HasEigenvector (Matrix.toLin' y) (d i) v := fun i => by
    apply End.HasEigenvalue.exists_hasEigenvector
    rw [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hr i
  choose v hv using this
  have hu : IsUnit (Matrix.of fun i j => v j i : Mat m k) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact End.eigenvectors_linearIndependent' _ d hd v hv
  refine ⟨hu.unit, d, hd, eq_dg_of_mulVec_col_eq_smul fun j => ?_⟩
  exact (hv j).apply_eq_smul

end LarsenPinkRootElements.Uni
end
section

open scoped MatrixGroups Matrix
open Module

namespace LarsenPinkRootElements.Uni
variable {m : ℕ} {k : Type} [Field k]

def pat (k : Type) [Field k] (S : Fin m → Fin m → Prop) : Submodule k (Mat m k) where
  carrier := {w | ∀ i j, ¬ S i j → w i j = 0}
  add_mem' ha hb i j h := by rw [Matrix.add_apply, ha i j h, hb i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha i j h := by rw [Matrix.smul_apply, ha i j h, smul_zero]

open Classical in
theorem finrank_pat_eq_card_filter (S : Fin m → Fin m → Prop) :
    finrank k (pat k S) = (Finset.univ.filter fun p : Fin m × Fin m => S p.1 p.2).card := by
  let e : pat k S ≃ₗ[k] ({p : Fin m × Fin m // S p.1 p.2} → k) :=
    { toFun := fun w p => w.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨Matrix.of fun i j => if h : S i j then f ⟨(i, j), h⟩ else 0,
        fun i j h => dif_neg h⟩
      left_inv := fun w => by
        ext i j
        by_cases h : S i j
        · simp [h]
        · simp [h, w.2 i j h]
      right_inv := fun f => by ext p; simp [p.2] }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_subtype]

theorem mul_mem_pat_of_mem_pat {S T U : Fin m → Fin m → Prop} (h : ∀ i a j, S i a → T a j → U i j)
    {x y : Mat m k} (hx : x ∈ pat k S) (hy : y ∈ pat k T) : x * y ∈ pat k U := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h1 : S i a
  · rw [hy a j fun h2 => hij (h i a j h1 h2), mul_zero]
  · rw [hx i a h1, zero_mul]

def par (k : Type) [Field k] (lev : Fin m → Fin m) : Subalgebra k (Mat m k) :=
  (pat k fun i j => lev i ≤ lev j).toSubalgebra
    (fun i j h => Matrix.one_apply_ne (by rintro rfl; exact h le_rfl))
    (fun _ _ hx hy => mul_mem_pat_of_mem_pat (S := fun i j => lev i ≤ lev j) (T := fun i j => lev i ≤ lev j)
      (U := fun i j => lev i ≤ lev j) (fun _ _ _ => le_trans) hx hy)

theorem inv_mem (B : Subalgebra k (Mat m k)) (b : GL (Fin m) k) (hb : b.val ∈ B) :
    b⁻¹.val ∈ B := by
  let f : B →ₗ[k] B := LinearMap.mulLeft k ⟨b.val, hb⟩
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext (b.isUnit.mul_left_cancel (congrArg Subtype.val h))
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective hi 1
  have : b.val * c.1 = 1 := congrArg Subtype.val hc
  rw [← Units.eq_inv_of_mul_eq_one_left this]; exact c.2

theorem nrm_par (lev : Fin m → Fin m) :
    Nrm (par k lev) 1 (pat k fun i j => lev i < lev j) := by
  intro b hb w hw
  rw [mul_add, add_mul, mul_one, Units.mul_inv, add_sub_cancel_left]
  exact mul_mem_pat_of_mem_pat (S := fun i j => lev i < lev j) (T := fun i j => lev i ≤ lev j)
    (U := fun i j => lev i < lev j) (fun _ _ _ => lt_of_lt_of_le)
    (mul_mem_pat_of_mem_pat (S := fun i j => lev i ≤ lev j) (T := fun i j => lev i < lev j)
      (U := fun i j => lev i < lev j) (fun _ _ _ => lt_of_le_of_lt) hb hw) (inv_mem _ b hb)

theorem finrank_par {lev : Fin m → Fin m} (h : ¬ Function.Injective lev) :
    finrank k (pat k fun i j => lev i < lev j) + (m + 1) ≤ finrank k (par k lev) := by
  classical
  change _ ≤ finrank k (pat k fun i j => lev i ≤ lev j)
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 h
  rw [finrank_pat_eq_card_filter, finrank_pat_eq_card_filter]
  have c : (insert (a, b) (Finset.univ.image fun i : Fin m => (i, i))).card = m + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa using hne),
      Finset.card_image_of_injective _ fun i j h => congrArg Prod.fst h]
    simp
  rw [← c, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image] at hp ⊢
    rcases hp with hp | rfl | ⟨i, rfl⟩
    exacts [hp.le, hab.le, le_rfl]
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image] at hp hq
    rcases hq with rfl | ⟨i, rfl⟩
    exacts [hp.ne hab, hp.ne rfl]

theorem flag_set {V : Type} [AddCommGroup V] [Module k V] (K : ℕ → Submodule k V)
    (h0 : K 0 = ⊥) (hK : ∀ r, K r ≤ K (r + 1)) (n : ℕ) :
    ∃ s : Set V, s ⊆ K n ∧ LinearIndepOn k id s ∧ ∀ r ≤ n, K r ≤ Submodule.span k (s ∩ K r) := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp, fun r hr => by simp [Nat.le_zero.1 hr, h0]⟩
  | succ n ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih
    obtain ⟨b, k1, k2, k3, k4⟩ := exists_linearIndepOn_id_extension h2 (h1.trans (hK n))
    refine ⟨b, k1, k4, fun r hr => ?_⟩
    rcases hr.lt_or_eq with h | rfl
    · exact (h3 r (by omega)).trans (Submodule.span_mono (Set.inter_subset_inter_left _ k2))
    · rw [Set.inter_eq_left.2 k1]; exact k3

theorem unip_sweep (hm : 0 < m) {N : Mat m k} (h : N ^ (m - 1) = 0) :
    ∃ lev : Fin m → Fin m, ¬ Function.Injective lev ∧
      1 + N ∈ sweep ⊤ 1 (pat k fun i j => lev i < lev j) := by
  classical
  let K : ℕ → Submodule k (Fin m → k) := fun r => LinearMap.ker (Matrix.toLin' (N ^ r))
  have mK : ∀ r v, v ∈ K r ↔ (N ^ r) *ᵥ v = 0 := fun r v => by
    simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply]
  have hK : ∀ r, K r ≤ K (r + 1) := fun r v hv => by
    rw [mK] at hv ⊢
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have top : ∀ v, v ∈ K (m - 1) := fun v => by rw [mK, h, Matrix.zero_mulVec]
  have h0 : K 0 = ⊥ := by ext v; rw [mK]; simp
  obtain ⟨s, -, h2, h3⟩ := flag_set K h0 hK (m - 1)
  obtain ⟨g, hg⟩ := gl_of_set h2 fun v _ =>
    Submodule.span_mono Set.inter_subset_left (h3 _ le_rfl (top v))
  have ex : ∀ j, ∃ r, g.val.col j ∈ K r := fun j => ⟨_, top _⟩
  have l1 : ∀ j, Nat.find (ex j) ≤ m - 1 := fun j => Nat.find_min' _ (top _)
  have l2 : ∀ j, Nat.find (ex j) ≠ 0 := fun j e => by
    have := Nat.find_spec (ex j)
    rw [e, h0, Submodule.mem_bot] at this
    exact h2.ne_zero (hg ▸ Set.mem_range_self j) this
  refine ⟨fun j => ⟨Nat.find (ex j), by have := l1 j; omega⟩, fun hi => ?_,
    g, trivial, cj g⁻¹ N, fun i j hij => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 hi ⟨0, hm⟩
    exact l2 j (congrArg Fin.val hj)
  · have e : cj g⁻¹ N i j = (g⁻¹.val *ᵥ (N *ᵥ g.val.col j)) i := by
      rw [Matrix.mulVec_mulVec, conj_apply_eq_mul_mul_inv, inv_inv]; rfl
    have hv : N *ᵥ g.val.col j ∈ K (Nat.find (ex j) - 1) := by
      have := Nat.find_spec (ex j)
      rw [mK] at this ⊢
      rwa [Matrix.mulVec_mulVec, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (l2 j))]
    rw [e]
    have hv := h3 _ (by have := l1 j; omega) hv
    generalize N *ᵥ g.val.col j = v at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ : x ∈ Set.range g.val.col := hg ▸ hx.1
      have : (g⁻¹.val *ᵥ g.val.col a) i = (g⁻¹.val * g.val) i a := rfl
      rw [this, Units.inv_mul, Matrix.one_apply_ne]
      rintro rfl
      have := Nat.find_min' (ex i) hx.2
      have := l2 j
      exact hij (Fin.mk_lt_mk.2 (by omega))
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, Pi.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]
  · rw [← conj_apply_eq_mul_mul_inv, map_add, map_one, matrixConj_matrixConj_inv]

end LarsenPinkRootElements.Uni
end
section

open scoped MatrixGroups Matrix
open Module Subgroup

namespace LarsenPinkRootElements.Uni
open Classical
variable {m : ℕ} {k : Type} [Field k] {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ}

theorem card_le_cnt [Finite Γ] (F : Finset Γ) (S : Set (Mat m k)) (h : ∀ g ∈ F, g.1.val ∈ S) :
    (F.card : ℝ) ≤ cnt Γ S := by
  rw [cnt, Nat.cast_le, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_ ((Set.toFinite (Γ : Set (GL (Fin m) k))).subset fun g hg => hg.1)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g.2, h g hg⟩

def centraliserAlgebra (Λ : Set Γ) : Subalgebra k (Mat m k) :=
  Subalgebra.centralizer k ((fun g : Γ => g.1.val) '' Λ)

theorem mem_cal_iff_forall_commute {Λ : Set Γ} {y : Mat m k} : y ∈ centraliserAlgebra Λ ↔ ∀ s ∈ Λ, s.1.val * y = y * s.1.val := by
  simp only [centraliserAlgebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_image]

theorem comm_iff (x y : Γ) : x * y = y * x ↔ x.1.val * y.1.val = y.1.val * x.1.val := by
  rw [Subtype.ext_iff, Units.ext_iff]; rfl

theorem mem_centralizer_iff_mem_centraliserAlgebra {Λ : Set Γ} {g : Γ} : g ∈ centralizer Λ ↔ g.1.val ∈ centraliserAlgebra Λ := by
  simp only [mem_cal_iff_forall_commute, mem_centralizer_iff, comm_iff]

theorem finrank_mat : finrank k (Mat m k) = m ^ 2 := by
  simp [Module.finrank_matrix, sq]

theorem finrank_top' : finrank k (⊤ : Subalgebra k (Mat m k)) = m ^ 2 := by
  rw [Subalgebra.topEquiv.toLinearEquiv.finrank_eq, finrank_mat]

theorem finrank_le' (B : Subalgebra k (Mat m k)) : finrank k B ≤ m ^ 2 := by
  rw [← finrank_mat (k := k)]; exact Submodule.finrank_le B.toSubmodule

theorem lower (hm : 0 < m) (h : Big Γ q E) (Λ : Set Γ) :
    q ^ finrank k (centraliserAlgebra Λ) ≤ q * Nat.card (centralizer Λ) * E ^ (m ^ 2 - finrank k (centraliserAlgebra Λ)) := by
  have := h.fin
  have := Fintype.ofFinite Γ
  have hq : 0 < q := lt_of_lt_of_le one_pos h.q1
  have hE : 1 ≤ E := le_trans one_le_two h.E2
  induction Λ, Set.toFinite Λ using Set.Finite.induction_on with
  | empty =>
    have e : centralizer (∅ : Set Γ) = ⊤ := by ext; simp [mem_centralizer_iff]
    have e' : centraliserAlgebra (∅ : Set Γ) = ⊤ := by ext; simp [mem_cal_iff_forall_commute]
    rw [e, e', finrank_top', Subgroup.card_top, ← h.card, ← pow_succ', Nat.sub_self,
      Nat.sub_add_cancel (Nat.pow_pos hm), pow_zero, mul_one]
  | @insert s Λ _ _ ih =>
    have hle : centraliserAlgebra (insert s Λ) ≤ centraliserAlgebra Λ := fun y hy =>
      mem_cal_iff_forall_commute.2 fun t ht => mem_cal_iff_forall_commute.1 hy t (Set.mem_insert_of_mem _ ht)
    rcases (Submodule.finrank_mono (s := (centraliserAlgebra (insert s Λ)).toSubmodule)
      (t := (centraliserAlgebra Λ).toSubmodule) hle).lt_or_eq with hlt | heq
    swap
    · have e := Subalgebra.eq_of_le_of_finrank_eq hle heq
      have e' : centralizer (insert s Λ) = centralizer Λ := by ext; rw [mem_centralizer_iff_mem_centraliserAlgebra, mem_centralizer_iff_mem_centraliserAlgebra, e]
      rwa [e, e']
    change finrank k (centraliserAlgebra (insert s Λ)) < finrank k (centraliserAlgebra Λ) at hlt
    have e' : centralizer Λ ⊓ centralizer {s} = centralizer (insert s Λ) := by
      ext y; simp [mem_centralizer_iff, and_comm]
    obtain ⟨F, h1, hF⟩ : ∃ F : Finset Γ, Nat.card (centralizer Λ) =
        F.card * Nat.card ↥(centralizer Λ ⊓ centralizer {s}) ∧
        ∀ g ∈ F, ∃ a ∈ centralizer Λ, a * s * a⁻¹ = g :=
      ⟨_, orb_stab (centralizer Λ) s, fun g hg => by simpa [mem_fs] using hg⟩
    rw [e'] at h1
    have h2 := h.swp _ _ s.1.val ⊥ hle fun b hb w hw => by
      rw [(Submodule.mem_bot k).1 hw, add_zero, ← mem_cal_iff_forall_commute.1 hb s (Set.mem_insert _ _),
        Units.mul_inv_cancel_right, sub_self]
      exact Submodule.zero_mem _
    have h3 := card_le_cnt F
      (sweep (centraliserAlgebra Λ) s.1.val ⊥) fun g hg => by
        obtain ⟨a, ha, rfl⟩ := hF g hg
        exact ⟨a.1, mem_centralizer_iff_mem_centraliserAlgebra.1 ha, 0, Submodule.zero_mem _, by rw [add_zero]; rfl⟩
    rw [finrank_bot, add_zero] at h2
    rw [h1, Nat.cast_mul] at ih
    have h4 := finrank_le' (centraliserAlgebra Λ)
    have h5 : E * E ^ (m ^ 2 - finrank k (centraliserAlgebra Λ)) ≤ E ^ (m ^ 2 - finrank k (centraliserAlgebra (insert s Λ))) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hE (by omega)
    generalize (F.card : ℝ) = o at *
    generalize finrank k (centraliserAlgebra Λ) = a at *
    generalize finrank k (centraliserAlgebra (insert s Λ)) = b at *
    have hc : (0 : ℝ) ≤ Nat.card (centralizer (insert s Λ)) := Nat.cast_nonneg _
    generalize (Nat.card (centralizer (insert s Λ)) : ℝ) = c at *
    have h6 : o * q ^ b ≤ E * q ^ a := le_trans (by gcongr) h2
    refine le_of_mul_le_mul_left ?_ (pow_pos hq a)
    calc q ^ a * q ^ b ≤ q * (o * c) * E ^ (m ^ 2 - a) * q ^ b := by gcongr
      _ = q * c * E ^ (m ^ 2 - a) * (o * q ^ b) := by ring
      _ ≤ q * c * E ^ (m ^ 2 - a) * (E * q ^ a) := by gcongr
      _ = q ^ a * (q * c * (E * E ^ (m ^ 2 - a))) := by ring
      _ ≤ _ := by gcongr

theorem card_non_regularSemisimple_le [IsAlgClosed k] [Fintype Γ] (hm : 0 < m) (h : Big Γ q E) {n : ℕ} (hn : (n : k) ≠ 0)
    (Λ : Set Γ) (hΛ : Fam n Λ) :
    (fs (centralizer Λ) fun g => ¬ RS g.1.val).card * q ≤
      E ^ (m ^ 2 + 1) * Nat.card (centralizer Λ) := by
  have hq : 0 < q := lt_of_lt_of_le one_pos h.q1
  have hE : 1 ≤ E := le_trans one_le_two h.E2
  obtain ⟨g, hg⟩ := simul_diag hn ((fun g : Γ => g.1.val) '' Λ)
    (by rintro _ ⟨s, hs, rfl⟩; exact congrArg (fun g : Γ => g.1.val) (hΛ.1 s hs))
    (by rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact (comm_iff _ _).1 (hΛ.2 s hs t ht))
  obtain ⟨N, hN, hom⟩ := disc_hom (m := m) (k := k)
  let d : Fin m → k := fun i => Infinite.natEmbedding k i
  have hd : Function.Injective d := (Infinite.natEmbedding k).injective.comp Fin.val_injective
  have h1 := h.hyp (centraliserAlgebra Λ).toSubmodule _ N hN hom ⟨dg g d, mem_cal_iff_forall_commute.2 fun s hs => by
    obtain ⟨e, he⟩ := hg _ ⟨s, hs, rfl⟩
    simp only at he
    rw [he, ← map_mul, ← map_mul, mul_comm], disc_ne ⟨g, d, hd, rfl⟩⟩
  have h2 := card_le_cnt (fs (centralizer Λ) fun g => ¬ RS g.1.val)
    {c | c ∈ (centraliserAlgebra Λ).toSubmodule ∧ LarsenPink.ev c (disc m k) = 0} fun g hg =>
      ⟨mem_centralizer_iff_mem_centraliserAlgebra.1 (mem_fs.1 hg).1, by_contra fun hh => (mem_fs.1 hg).2 (RS_of_ev_disc_ne_zero hh)⟩
  have h3 := lower hm h Λ
  rw [Subalgebra.finrank_toSubmodule] at h1
  have h5 : E ^ (m ^ 2 - finrank k (centraliserAlgebra Λ)) ≤ E ^ (m ^ 2) := pow_le_pow_right₀ hE (by omega)
  refine le_of_mul_le_mul_left ?_ hq
  calc _ = (fs (centralizer Λ) fun g => ¬ RS g.1.val).card * q ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
    _ ≤ E * (q * Nat.card (centralizer Λ) * E ^ (m ^ 2)) := by
      gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

theorem torus_card (h : Big Γ q E) (x : Γ) (hx : RS x.1.val) :
    (Nat.card (centralizer ({x} : Set Γ)) : ℝ) ≤ E * q ^ m / q := by
  have := h.fin
  have := Fintype.ofFinite Γ
  have hq : 0 < q := lt_of_lt_of_le one_pos h.q1
  have hE : 0 ≤ E := le_trans zero_le_two h.E2
  obtain ⟨g, d, hd, e⟩ := hx
  have h1 := h.sub (LinearMap.range (dg g).toLinearMap)
  have h2 := card_le_cnt (fs (centralizer {x}) fun _ => True)
    (LinearMap.range (dg g).toLinearMap) fun y hy => by
      have := (comm_iff _ _).1 (mem_centralizer_singleton_iff.1 (mem_fs.1 hy).1)
      rw [e] at this
      obtain ⟨c, hc⟩ := exists_eq_dg_of_commute_dg hd this
      exact ⟨c, hc.symm⟩
  have h3 : finrank k (LinearMap.range (dg g).toLinearMap) ≤ m := by
    simpa using LinearMap.finrank_range_le (dg g).toLinearMap
  rw [card_fs] at h2
  rw [le_div_iff₀ hq]
  calc _ ≤ _ := (mul_le_mul_of_nonneg_right h2 hq.le).trans h1
    _ ≤ _ := by gcongr; exact h.q1

end LarsenPinkRootElements.Uni
end
section

open scoped MatrixGroups Matrix
open Module Subgroup

namespace LarsenPinkRootElements.Uni
open Classical
variable {m : ℕ} {k : Type} [Field k] {Γ : Subgroup (GL (Fin m) k)} {q E : ℝ}

theorem exists_eq_dg_of_mem_centralizer {x y : Γ} {g : GL (Fin m) k} {d : Fin m → k} (hd : Function.Injective d)
    (e : x.1.val = dg g d) (hy : y ∈ centralizer {x}) : ∃ c, y.1.val = dg g c := by
  have := (comm_iff _ _).1 (mem_centralizer_singleton_iff.1 hy)
  rw [e] at this
  exact exists_eq_dg_of_commute_dg hd this

theorem conj_card [Fintype Γ] (x : Γ) (hx : RS x.1.val) :
    (fs (centralizer {x}) (IsConj x)).card ≤ m ^ m := by
  obtain ⟨g, d, hd, e⟩ := hx
  refine le_trans (Finset.card_le_card_of_injOn (fun y : Γ => y.1.val)
    (t := Finset.univ.image fun σ : Fin m → Fin m => dg g (d ∘ σ)) (fun y hy => ?_)
    fun y _ z _ h => Subtype.ext (Units.ext h)) (Finset.card_image_le.trans (by simp))
  obtain ⟨h1, h2⟩ := mem_fs.1 hy
  obtain ⟨c, hc⟩ := exists_eq_dg_of_mem_centralizer hd e h1
  obtain ⟨a, rfl⟩ := isConj_iff.1 h2
  have : cj a.1 (dg g d) = dg g c := by rw [← e, ← hc]; rfl
  choose σ hσ using exists_entry_eq_of_conj_conjDiagonal this
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨σ, Finset.mem_univ _, by
    simp only; rw [hc]; congr 1; exact (funext hσ).symm⟩)

theorem nil_pow {N : Mat m k} (h : IsNilpotent N) : N ^ m = 0 := by
  have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have h2 := Matrix.aeval_self_charpoly N
  rw [sub_eq_zero.1 this] at h2
  simpa using h2

theorem unip_card [Fintype Γ] {l a : ℕ} [CharP k l] (hl : l.Prime) (hm : 0 < m) (h : Big Γ q E)
    (hno : ∀ u ∈ Γ, ¬ IsRegularUnipotent u) :
    (fs ⊤ fun u : Γ => u ^ l ^ a = 1).card * q ^ (m + 1) ≤ (m ^ m : ℕ) * (E * q ^ m ^ 2) := by
  have := Fact.mk hl
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hq : 0 < q := lt_of_lt_of_le one_pos h.q1
  have hE : 0 ≤ E := le_trans zero_le_two h.E2
  let F : (Fin m → Fin m) → Finset Γ := fun lev => fs ⊤ fun u => ¬ Function.Injective lev ∧
    u.1.val ∈ sweep ⊤ 1 (pat k fun i j => lev i < lev j)
  have h1 : (fs ⊤ fun u : Γ => u ^ l ^ a = 1) ⊆ Finset.univ.biUnion F := by
    intro u hu
    have hu : u.1.val ^ l ^ a = 1 := congrArg (fun g : Γ => g.1.val) (mem_fs.1 hu).2
    have hn : IsNilpotent (u.1.val - 1) := ⟨l ^ a, by
      rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), hu, one_pow, sub_self]⟩
    have h2 : (u.1.val - 1) ^ (m - 1) = 0 := by_contra fun hh => hno u.1 u.2 ⟨nil_pow hn, hh⟩
    obtain ⟨lev, k1, k2⟩ := unip_sweep hm h2
    rw [add_sub_cancel] at k2
    exact Finset.mem_biUnion.2 ⟨lev, Finset.mem_univ _, mem_fs.2 ⟨trivial, k1, k2⟩⟩
  have h2 : ∀ lev, (F lev).card * q ^ (m + 1) ≤ E * q ^ m ^ 2 := by
    intro lev
    by_cases hi : Function.Injective lev
    · have : F lev = ∅ := by ext; simp [F, mem_fs, hi]
      rw [this]; simp; positivity
    have k1 := h.swp _ ⊤ 1 _ le_top (nrm_par lev)
    have k2 := card_le_cnt (F lev) _ fun g hg => (mem_fs.1 hg).2.2
    have k3 := pow_le_pow_right₀ h.q1 (finrank_par (k := k) hi)
    rw [finrank_top'] at k1
    refine le_of_mul_le_mul_right ?_ (pow_pos hq (finrank k (pat k fun i j => lev i < lev j)))
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_comm (m + 1)]
    exact (mul_le_mul k2 k3 (by positivity) ((Nat.cast_nonneg _).trans k2)).trans k1
  calc _ ≤ ((∑ lev, (F lev).card : ℕ) : ℝ) * q ^ (m + 1) := by
        gcongr; exact (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ = ∑ lev, (F lev).card * q ^ (m + 1) := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := by
        have := Finset.sum_le_card_nsmul Finset.univ _ _ fun lev _ => h2 lev
        simpa using this

theorem lt_pow_E (hE : 2 ≤ E) (n : ℕ) : (n : ℝ) < E ^ n :=
  lt_of_lt_of_le (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two hE n)

end LarsenPinkRootElements.Uni

namespace LarsenPinkRootElements
open Uni

theorem uni : Uni := by
  intro m hm
  refine ⟨m ^ 2 + 2 + ((m ^ m).factorial + 2), fun l k _ _ _ Γ q E hl h hc => ?_⟩
  by_contra hno
  push Not at hno
  have := h.fin
  have := Fintype.ofFinite Γ
  have hq : 0 < q := lt_of_lt_of_le one_pos h.q1
  have hE : 1 ≤ E := le_trans one_le_two h.E2
  have hm0 : 0 < m := by omega
  obtain ⟨a, n, hn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := Γ)).ne' l hl.ne_one
  have hnk : (n : k) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff k l]
  have hG : ∀ g : Γ, g ^ (l ^ a * n) = 1 := fun g => by rw [← e, pow_card_eq_one']
  have hK := lt_pow_E h.E2 ((m ^ m).factorial + 2)
  have key := card_le_card_pow_eq_one_mul_centralizer_bound (G := Γ) (rs := fun x => RS x.1.val) (b := m ^ m)
    (((Nat.Prime.coprime_iff_not_dvd hl).2 hn).pow_left a) hG (fun a x hx => hx.conj a.1)
    (fun x ⟨g, d, hd, e⟩ y hy z hz => by
      obtain ⟨c, hc⟩ := exists_eq_dg_of_mem_centralizer hd e hy
      obtain ⟨c', hc'⟩ := exists_eq_dg_of_mem_centralizer hd e hz
      rw [comm_iff, hc, hc', ← map_mul, ← map_mul, mul_comm])
    conj_card
    (fun x ⟨g, d, hd, e⟩ y hy => by
      obtain ⟨c, hc⟩ := exists_eq_dg_of_mem_centralizer hd e (Subgroup.pow_mem _ hy n)
      have : (y ^ n).1.val ^ l ^ a = 1 := congrArg (fun g : Γ => g.1.val)
        (show (y ^ n) ^ l ^ a = 1 by rw [← pow_mul, mul_comm, hG])
      rw [hc] at this
      exact Subtype.ext (Units.ext (hc.trans (conjDiagonal_eq_one_of_pow_char_eq_one hl this))))
    (fun Λ hΛ => by
      have h1 := card_non_regularSemisimple_le hm0 h hnk Λ hΛ
      rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
      refine le_of_mul_le_mul_left (le_trans ?_ h1) (by positivity)
      rw [← mul_assoc, mul_comm]
      gcongr
      refine le_trans ?_ hc
      rw [pow_add E (m ^ 2 + 2)]
      exact mul_le_mul (pow_le_pow_right₀ hE (by omega)) hK.le (by positivity) (by positivity))
    (torus_card h)
  have k2 := unip_card (a := a) hl hm0 h hno
  rw [← h.card, ← mul_div_assoc, le_div_iff₀ hq, ← pow_succ,
    Nat.sub_add_cancel (Nat.pow_pos hm0)] at key
  generalize (Finset.card _ : ℝ) = u at key k2
  have k3 : q ≤ (m ^ m : ℕ) * E ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos hq (m ^ 2)) (pow_pos hq m))
    calc _ = q ^ m ^ 2 * q ^ (m + 1) := by ring
      _ ≤ u * (E * q ^ m) * q ^ (m + 1) := by gcongr
      _ = u * q ^ (m + 1) * (E * q ^ m) := by ring
      _ ≤ (m ^ m : ℕ) * (E * q ^ m ^ 2) * (E * q ^ m) := by gcongr
      _ = _ := by ring
  have k4 : ((m ^ m : ℕ) : ℝ) < E ^ ((m ^ m).factorial + 2) :=
    lt_of_le_of_lt (by exact_mod_cast (Nat.self_le_factorial _).trans (Nat.le_add_right _ 2)) hK
  refine absurd (hc.trans k3) (not_le.2 ?_)
  rw [pow_add E (m ^ 2 + 2), mul_comm]
  exact mul_lt_mul' (pow_le_pow_right₀ hE (by omega)) k4 (by positivity) (by positivity)

end LarsenPinkRootElements
end
