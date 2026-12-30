import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.ZariskiClosure
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts
variable {F P ι κ : Type} [Field F] {c : P → P}

def adj (c : P → P) : Matrix P P F →ₗ[F] Matrix P P F where
  toFun M := (M.submatrix c c)ᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem adj_apply (M : Matrix P P F) (a b) : adj c M a b = M (c b) (c a) := rfl
theorem skew_iff {M : Matrix P P F} : IsSkew c M ↔ adj c M = -M := Matrix.ext_iff (M := adj c M) (N := -M)

theorem ring_core {R : Type} [Ring R] {E t T N U V G S : R} (EE : E * E = E) (tt : t * t = E) (Et : E * t = t) (tE : t * E = t)
    (ET : E * T = T) (NT : N * T = E) (EN : E * N = N) (NE : N * E = N) (EU : E * U = 0) (UE : U * E = U)
    (EV : E * V = V) (VE : V * E = 0) (hS : (1 + T * G) * S = 1) :
    ∃ Z, (1 + t * ((1 - U) * (G + N) * (1 - V) - t)) * Z = 1 ∧
      (1 - E) * (((1 - U) * (G + N) * (1 - V) - t) * Z) * (1 - E) = (1 - E) * (G * S) * (1 - E) := by
  have as : ∀ {a b c : R}, a * b = c → ∀ x, x * a * b = x * c := fun h x => by rw [mul_assoc, h]
  have tU : t * U = 0 := by rw [← tE, as EU, mul_zero]
  have VV : (1 - V) * (1 + V) = 1 := by linear_combination (norm := noncomm_ring) V * EV - VE * V
  have h1 : 1 + t * ((1 - U) * (G + N) * (1 - V) - t) = (1 - E + t * N) * (1 + T * G) * (1 - V) := by
    linear_combination (norm := noncomm_ring) -tt - tU * ((G + N) * (1 - V)) - EV + (ET - t * NT - tE) * (G * (1 - V))
  have h2 : (1 - E) * ((1 - U) * (G + N) * (1 - V) - t) = ((1 - E) * G - U * N * (1 + T * G)) * (1 - V) := by
    linear_combination (norm := noncomm_ring) Et + (EU * (G + N) - EN + (U * NT + UE) * G) * (1 - V)
  have h3 : (1 - E + T * t) * (1 - E) = 1 - E := by linear_combination (norm := noncomm_ring) EE - T * tE
  refine ⟨(1 + V) * S * (1 - E + T * t), ?_, ?_⟩
  · rw [h1]; simp only [← mul_assoc, as VV, as hS, mul_one]
    linear_combination (norm := noncomm_ring) EE - ET * t - t * NE + (t * NT + tE) * t + tt
  · simp only [← mul_assoc]; rw [h2, as VV, as h3]
    linear_combination (norm := noncomm_ring) -(U * N * hS * (1 - E)) + U * NE

variable [Fintype P] [DecidableEq P] {Lim : Set P → Pair P F → Prop} {X Y : Set P}

theorem adj_mul (hc : Function.Involutive c) (A B : Matrix P P F) : adj c (A * B) = adj c B * adj c A := by
  ext a b; simp only [adj_apply, mul_apply]; rw [← hc.bijective.sum_comp]; simp [mul_comm]

theorem adj_diag (hc : Function.Involutive c) (t : P → F) : adj c (diagonal t) = diagonal fun a => t (c a) := by
  ext a b; simp only [adj_apply, diagonal_apply, hc.injective.eq_iff]; grind

theorem adj_one (hc : Function.Involutive c) : adj c (1 : Matrix P P F) = 1 := adj_diag hc 1
theorem adj_adj (hc : Function.Involutive c) (A : Matrix P P F) : adj c (adj c A) = A := by ext; simp [adj_apply, hc _]

open Classical in
def proj (F : Type) [Field F] (Y : Set P) : Matrix P P F := diagonal fun a => if a ∈ Y then 1 else 0

open Classical in
theorem proj_mul (M : Matrix P P F) (a b) : (proj F Y * M) a b = if a ∈ Y then M a b else 0 := by simp [proj]
open Classical in
theorem mul_proj (M : Matrix P P F) (a b) : (M * proj F Y) a b = if b ∈ Y then M a b else 0 := by simp [proj]
theorem proj_proj : proj F Y * proj F Y = proj F Y := by simp +contextual [proj]
theorem adj_proj (hc : Function.Involutive c) (hY : ∀ a, c a ∈ Y ↔ a ∈ Y) : adj c (proj F Y) = proj F Y := by
  simp only [proj, adj_diag hc, diagonal_eq_diagonal_iff]; grind

variable [Infinite F] (S : IsLim c Lim) (hc : Function.Involutive c)
include S hc

theorem IsLim.core (hY : ∀ a, c a ∈ Y ↔ a ∈ Y) (sp : ∀ a ∈ Y, c a ≠ a) (dj : ∀ a ∈ X, a ∉ Y) {U T : Matrix P P F} {G G' : Pair P F}
    (EU : proj F Y * U = 0) (UE : U * proj F Y = U) (hT : adj c T = -T) (ET : proj F Y * T = T)
    (h : ∀ N t, adj c N = -N → adj c t = -t → proj F Y * N = N → proj F Y * t = t →
      Lim (X ∪ Y) fun e => (1 - U) * (G e + N) * (1 - adj c U) - t)
    (hs : ∀ e, SatisfiesResolventIdentity (G e) T (G' e)) : Lim X G' := by
  classical
  obtain ⟨τ, τ1, τ2, τ3⟩ : ∃ τ : P → F, (∀ a, τ (c a) = -τ a) ∧ (∀ a ∉ Y, τ a = 0) ∧ ∀ a ∈ Y, τ a * τ a = 1 := by
    obtain ⟨n, hn⟩ := exists_injective_nat P
    refine ⟨fun a => if a ∈ Y then if n a < n (c a) then 1 else -1 else 0, fun a => ?_, by grind, by grind⟩
    have := fun h => hn.ne (sp a h)
    simp only [hY, hc a]; grind
  have ht : adj c (diagonal τ) = -diagonal τ := by simp [adj_diag hc, τ1]
  have Et : proj F Y * diagonal τ = diagonal τ := by simp +contextual [proj, τ2]
  have tt : diagonal τ * diagonal τ = proj F Y := by
    simp only [proj, diagonal_mul_diagonal, diagonal_eq_diagonal_iff]; intro a; split_ifs with h <;> simp [τ2, τ3, h]
  have EE := proj_proj (F := F) (Y := Y)
  have hE := adj_proj (F := F) hc hY
  have fin : ∀ {H H' H'' : Pair P F}, Lim (X ∪ Y) H → (∀ e, SatisfiesResolventIdentity (H e) (diagonal τ) (H' e)) →
      (∀ e, (1 - proj F Y) * H' e * (1 - proj F Y) = (1 - proj F Y) * H'' e * (1 - proj F Y)) → Lim X H'' := fun h1 h2 h3 =>
    S.congr (S.slope τ h1 Set.subset_union_left τ1 (fun a ha => τ2 a fun h => ha (.inr h)) (fun a ha => τ2 a (dj a ha)) h2)
      fun e a ha b hb => by simpa [sub_mul, mul_sub, mul_proj, proj_mul, dj a ha, dj b hb] using congrFun₂ (h3 e) a b
  generalize proj F Y = E at *
  generalize diagonal τ = t at *
  have right : ∀ {T}, adj c T = -T → E * T = T → T * E = T := fun h1 h2 => by simpa [adj_mul hc, h1, hE] using congrArg (adj c) h2
  have tE := right ht Et
  have TE := right hT ET
  have inv : ∀ T N, adj c T = -T → E * T = T → N * T = E → N * E = N → (∀ e, (1 + T * G e).det ≠ 0) →
      Lim X fun e => G e * (1 + T * G e)⁻¹ := fun T N hT ET NT NE hd => by
    have h1 := congrArg (adj c) NT
    have h2 := congrArg (adj c) NE
    simp only [adj_mul hc, hT, hE] at h1 h2
    have hN : adj c N = -N := by linear_combination (norm := noncomm_ring) -h2 - NT * adj c N - N * h1 - NE
    have EN : E * N = N := by simpa [hN] using h2
    choose Z Z1 Z2 using fun e => ring_core (V := adj c U) EE tt Et tE ET NT EN NE EU UE
      (by simpa [adj_mul hc, hE] using congrArg (adj c) UE) (by simpa [adj_mul hc, hE] using congrArg (adj c) EU)
      (mul_nonsing_inv _ (hd e).isUnit)
    exact fin (h N t hN ht EN Et) (fun e => sl_iff.2 ⟨det_ne_zero_of_right_inverse (Z1 e), by rw [inv_eq_right_inv (Z1 e)]⟩) Z2
  have r1 := fun e => ((HasRegularEntries.const (x := (0 : Unit → F)) 1).add (((HasRegularEntries.const T).add ((HasRegularEntries.const t).smul (reg_apply ()))).mul
    (.const (G e)))).inv (by simpa using (sl_iff.1 (hs e)).1)
  obtain rfl : (fun e => G e * (1 + (T + (0 : F) • t) * G e)⁻¹) = G' := funext fun e => by simpa using (sl_iff.1 (hs e)).2
  refine S.closed ((cl_line (-(T * t)).finite_spectrum 0).map (fun y => ents fun e => G e * (1 + (T + y () • t) * G e)⁻¹)
    (fun s => (HasRegularEntries.const _).mul (r1 _).1 _ _) ?_)
  filter_upwards [Filter.eventually_all.2 fun e => (r1 e).2] with y hy hsp
  obtain ⟨A, hA⟩ := (spectrum.notMem_iff.1 hsp).exists_left_inv
  have E' : E * (T + y () • t) = T + y () • t := by simp [mul_add, ET, Et]
  refine inv (T + y () • t) (t * A * E) (by simp [hT, ht, add_comm]) E' ?_ (by rw [mul_assoc, EE]) hy
  rw [mul_assoc, E', show T + y () • t = (algebraMap F _ (y ()) - -(T * t)) * t by
    rw [sub_neg_eq_add, add_mul, mul_assoc, tt, TE, ← Algebra.smul_def, add_comm], mul_assoc, ← mul_assoc A, hA, one_mul, tt]

def All (c : P → P) (Lim : Set P → Pair P F → Prop) (X : Set P) (D : Matrix P P F) : Prop :=
  ∀ C, IsSkew c C → Lim X fun e => C + cond e 0 D

theorem IsLim.all_of_kernel (hX : ∀ a, c a ∈ X ↔ a ∈ X) (hY : ∀ a, c a ∈ Y ↔ a ∈ Y) (sp : ∀ a ∈ Y, c a ≠ a) (dj : ∀ a ∈ X, a ∉ Y)
    {G : Pair P F} (hG : ∀ e, IsSkew c (G e)) (K : Matrix P P F) (K0 : ∀ a ∉ Y, ∀ b, K a b = 0)
    (K1 : ∀ a ∈ X ∪ Y, ∀ b, (diff G * K) a b = 0) (K2 : ∀ a ∈ X, ∀ b, (G false * K) a b = (1 : Matrix P P F) a b)
    (h : ∀ N, IsSkew c N → (∀ a ∉ Y, ∀ b, N a b = 0) → Lim (X ∪ Y) fun e => G e + N) : All c Lim X (diff G) := by
  intro C hC
  have K1' : ∀ e, ∀ a ∈ X ∪ Y, ∀ b, (G e * K) a b = (G false * K) a b := fun e a ha b => by
    cases e; rfl; symm; simpa [diff, sub_mul, sub_eq_zero] using K1 a ha b
  have EK : proj F Y * K = K := by ext a b; simp +contextual [proj_mul, K0]
  have EG : ∀ e, proj F Y * (G e * K) = proj F Y * (G false * K) := fun e => by
    ext a b; simp only [proj_mul]; split_ifs with h; exacts [K1' e a (.inr h) b, rfl]
  have XG : ∀ e, proj F X * (G e * K) = proj F X * 1 := fun e => by
    ext a b; simp only [proj_mul]; split_ifs with h; exacts [(K1' e a (.inl h) b).trans (K2 a h b), rfl]
  have XE : proj F X * proj F Y = 0 := by ext a b; rw [proj_mul]; simp +contextual [proj, diagonal_apply, dj]
  have EE := proj_proj (F := F) (Y := Y)
  have hE := adj_proj (F := F) hc hY
  simp only [skew_iff] at hG hC h
  obtain ⟨H, hH⟩ : ∃ H : Pair P F, ∀ e, H e = G e - proj F Y * G false * proj F Y := ⟨_, fun _ => rfl⟩
  have sH : ∀ e, adj c (H e) = -H e := fun e => by simp only [hH, map_sub, adj_mul hc, hE, hG]; noncomm_ring
  have KE := congrArg (adj c) EK
  rw [adj_mul hc, hE] at KE
  have iso : ∀ e, adj c K * H e * K = 0 := fun e => by
    rw [← KE, hH]
    linear_combination (norm := noncomm_ring) adj c K * (EG e - EE * (G false * proj F Y * K) - proj F Y * G false * EK)
  refine S.congr (S.core hc hY sp dj (U := 0) (T := K * (C - G true) * adj c K) (G := H)
    (G' := fun e => H e - H e * (K * (C - G true) * adj c K) * H e) (by simp) (by simp) ?_ (by simp only [← mul_assoc, EK])
    (fun N t hN ht EN Et => ?_) fun e => ?_) fun e a ha b hb => ?_
  · simp only [adj_mul hc, adj_adj hc, map_sub, hC, hG]; noncomm_ring
  · convert h (N - t - proj F Y * G false * proj F Y) ?_ (fun a ha b => ?_) using 2
    · rw [hH, map_zero]; noncomm_ring
    · simp only [map_sub, adj_mul hc, hE, hG, hN, ht]; noncomm_ring
    · rw [← EN, ← Et]; simp [proj_mul, mul_proj, ha]
  · unfold SatisfiesResolventIdentity
    linear_combination (norm := noncomm_ring) -(H e * K * (C - G true) * iso e * ((C - G true) * adj c K * H e))
  · have h1 : proj F X * (H e * K) = proj F X := by
      rw [hH]; linear_combination (norm := noncomm_ring) XG e - XE * (G false * proj F Y * K)
    have h2 := congrArg (adj c) h1
    simp only [adj_mul hc, sH, adj_proj hc hX] at h2
    have : proj F X * (H e * (K * (C - G true) * adj c K) * H e) * proj F X = proj F X * (G true - C) * proj F X := by
      linear_combination (norm := noncomm_ring) h1 * ((C - G true) * adj c K * H e * proj F X) - proj F X * (C - G true) * h2
    have := congrFun₂ this a b
    simp only [mul_proj, proj_mul, if_pos ha, if_pos hb] at this
    simp only [Matrix.sub_apply, this]
    cases e <;> simp [hH, mul_proj, dj b hb, diff]; ring

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {D : Matrix P P F}

theorem IsLim.gram (h : All c Lim X D) {f : ι → P} {g : κ → P} (hf : Function.Injective f) (le : Set.range f ∪ Set.range g ⊆ X)
    (hg : ∀ k, c (g k) ∈ Set.range g) (sp : ∀ k, c (g k) ≠ g k) (dj : ∀ i k, f i ≠ g k) (U : Matrix ι κ F) :
    ∃ D', All c Lim (Set.range f) D' ∧ D'.submatrix f (c ∘ f) =
      fromCols (1 : Matrix ι ι F) U * D.submatrix (Sum.elim f g) (c ∘ Sum.elim f g) * (fromCols (1 : Matrix ι ι F) U)ᵀ := by
  obtain ⟨V, EV, VE, hV⟩ : ∃ V : Matrix P P F, proj F (Set.range g) * V = 0 ∧ V * proj F (Set.range g) = V ∧
      ∀ i (x : P → F), ∑ b, (1 + V) (f i) b * x b = ∑ k, fromCols (1 : Matrix ι ι F) U i k * x (Sum.elim f g k) := by
    refine ⟨of fun a b => ∑ i, if f i = a then ∑ k, if g k = b then U i k else 0 else 0, ?_, ?_, fun i x => ?_⟩
    · ext a b; rw [proj_mul]; split_ifs with h
      · obtain ⟨k, rfl⟩ := h; simp [dj]
      · rfl
    · ext a b; simp +contextual [mul_proj]
    · simp [hf.eq_iff, add_mul, Finset.sum_add_distrib, one_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; simp
  have VV : (1 - V) * (1 + V) = 1 := by linear_combination (norm := noncomm_ring) VE * V - V * EV
  have VV' := congrArg (adj c) VV
  rw [adj_mul hc, map_sub, adj_one hc] at VV'
  refine ⟨(1 + V) * D * adj c (1 + V), fun C hC => ?_, ?_⟩
  · refine S.core hc (Y := Set.range g) (fun a => ⟨fun ⟨k, e⟩ => by simpa only [e, hc a] using hg k, fun ⟨k, e⟩ => e ▸ hg k⟩)
      (by simpa using sp) (by simpa [eq_comm] using dj) EV VE (T := 0) (G := fun e => C + cond e 0 ((1 + V) * D * adj c (1 + V)))
      (by simp) (by simp) (fun N t hN ht _ _ => ?_) (by simp [SatisfiesResolventIdentity])
    refine S.mono ?_ le
    convert h ((1 - V) * (C + N) * (1 - adj c V) - t) (skew_iff.2 ?_) using 2 with e
    · cases e <;> simp only [cond_true, cond_false, add_zero]
      linear_combination (norm := noncomm_ring) VV * (D * adj c (1 + V) * (1 - adj c V)) + D * VV'
    · simp only [map_sub, map_add, adj_mul hc, adj_one hc, adj_adj hc, hN, ht, skew_iff.1 hC]; noncomm_ring
  · ext i j
    rw [submatrix_apply, mul_apply, ← hc.bijective.sum_comp]
    simp only [adj_apply, Function.comp, hc _, mul_comm _ ((1 + V) (f j) _), mul_apply, hV, submatrix_apply, transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def Attains (c : P → P) (Lim : Set P → Pair P F → Prop) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → P) (D : Matrix P P F), Function.Injective f ∧ (∀ i, c (f i) = f i) ∧
    IsSkew id (D.submatrix f f) ∧ n ≤ (D.submatrix f f).rank ∧ Lim (Set.range f) fun e => cond e 0 D

theorem IsLim.attains (h2 : (2 : F) ≠ 0) (h : All c Lim X D) (hD : IsSkew c D) (hX : ∀ a ∈ X, c a ∈ X) {n : ℕ} (hn : Even n)
    (hI : n ≤ Nat.card {a // a ∈ X ∧ c a = a}) {a b : κ → P} (ha : ∀ k, a k ∈ X) (hb : ∀ k, b k ∈ X)
    (hr : n ≤ (D.submatrix a b).rank + 1) : Attains c Lim n := by
  classical
  let f : {a // a ∈ X ∧ c a = a} → P := Subtype.val
  let g : {a // a ∈ X ∧ c a ≠ a} → P := Subtype.val
  have hM : IsSkew id (D.submatrix (Sum.elim f g) (c ∘ Sum.elim f g)) := fun i j => by
    simpa [hc _] using hD (Sum.elim f g i) (c (Sum.elim f g j))
  have hs : ∀ a ∈ X, ∃ k, Sum.elim f g k = a := fun a ha => (em (c a = a)).elim (fun h => ⟨.inl ⟨a, ha, h⟩, rfl⟩) fun h => ⟨.inr ⟨a, ha, h⟩, rfl⟩
  obtain ⟨U, hU⟩ := exists_gram_rank h2 hM hn (by rwa [← Nat.card_eq_fintype_card]) (by
    obtain ⟨m, -, -, hm, -⟩ := exists_wedges h2 (fun _ => rfl) hM
    choose a' ha' using fun k => hs _ (ha k)
    choose b' hb' using fun k => hs _ (hX _ (hb k))
    have := rank_submatrix_le (D.submatrix (Sum.elim f g) (c ∘ Sum.elim f g)) a' b'
    rw [show (D.submatrix (Sum.elim f g) (c ∘ Sum.elim f g)).submatrix a' b' = D.submatrix a b by ext; simp [ha', hb', hc _]] at this
    obtain ⟨k, rfl⟩ := hn; omega)
  obtain ⟨D', h3, h4⟩ := S.gram hc h (f := f) (g := g) Subtype.val_injective (by rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact k.2.1)
    (fun k => ⟨⟨_, hX _ k.2.1, hc.injective.ne k.2.2⟩, rfl⟩) (fun k => k.2.2) (fun i k e => k.2.2 (by rw [← show i.1 = k.1 from e, i.2.2])) U
  rw [show c ∘ f = f from funext fun i => i.2.2] at h4
  refine ⟨_, inferInstance, f, D', Subtype.val_injective, fun i => i.2.2, ?_, h4 ▸ hU, by simpa using h3 0 (by simp [IsSkew])⟩
  have e : ∀ {α : Type} (M : Matrix α α F), IsSkew id M ↔ Mᵀ = -M := fun M => skew_iff
  rw [e, h4, transpose_mul, transpose_mul, (e _).1 hM, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

end ArtinSoluble.G.LayerInduction
