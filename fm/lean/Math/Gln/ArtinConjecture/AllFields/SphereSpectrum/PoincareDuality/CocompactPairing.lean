import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Basic
noncomputable section
open scoped Classical
open Function Filter Topology
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn
variable {Γ I J Y 𝒜 k B B' : Type} [Group Γ] [MulAction Γ 𝒜] [Field k] [TopologicalSpace Y] (𝔉 : Fib Γ I)

theorem map_cob_on {M N : Type} [AddCommGroup M] [AddCommGroup N] {A : AddSubgroup M} (F : M → N)
    (h : ∀ a ∈ A, ∀ b ∈ A, F (a - b) = F a - F b) {c : List I → M} (m : ∀ t, c t ∈ A) (s) : F (cob c s) = cob (fun t => F (c t)) s := by
  induction s generalizing c with
  | nil => simpa using h 0 A.zero_mem 0 A.zero_mem
  | cons x s ih => rw [cob_cons, cob_cons, h _ (m _) _ (cob_mem fun _ _ _ => m _), ih fun _ => m _]

theorem cob_eq_zero {M : Type} [AddCommGroup M] {c : List I → M} {s} (h : ∀ t, t ⊆ s → t.length + 1 = s.length → c t = 0) : cob c s = 0 :=
  (cob_congr h).trans cob_zero

theorem cob_ne {M : Type} [AddCommGroup M] {c : List I → M} {s} (h : cob c s ≠ 0) : ∃ t, t ⊆ s ∧ t.length + 1 = s.length ∧ c t ≠ 0 := by
  contrapose! h; exact cob_eq_zero h

theorem finite_faces (u : List I) : {t : List I | t ⊆ u ∧ t.length + 1 = u.length}.Finite := by
  have this (n) : {t : List I | t ⊆ u ∧ t.length = n}.Finite := by
    induction n with
    | zero => exact (Set.finite_singleton []).subset (by simp)
    | succ n ih =>
      refine (u.finite_toSet.image2 List.cons ih).subset ?_
      rintro (_ | ⟨x, t⟩) h <;> simp_all
  exact (this (u.length - 1)).subset fun t h => ⟨h.1, by have := h.2; omega⟩

theorem lc_cob {M : Type} [AddCommGroup M] {c : List I → Y → M} (h : ∀ t, IsLocallyConstant (c t)) (s) :
    IsLocallyConstant fun y => cob (c · y) s := by
  induction s generalizing c with
  | nil => exact .const 0
  | cons x s ih => exact (h _).sub (ih fun _ => h _)

def Tame (T : Set (List I × 𝒜)) (a : 𝒜) (σ : List I) : Prop := ∃ x ∈ T, ∃ γ, x.1.map (𝔉.act γ) = σ ∧ γ • x.2 = a

def tame (a : 𝒜) : AddSubgroup (List I → k) where
  carrier := {c | ∃ T, Set.Finite T ∧ ∀ σ, c σ ≠ 0 → Tame 𝔉 T a σ}
  zero_mem' := ⟨∅, by simp, by simp⟩
  neg_mem' := by simp
  add_mem' := by
    rintro c c' ⟨T, f, h⟩ ⟨T', f', h'⟩
    refine ⟨_, f.union f', fun σ e => ?_⟩
    by_cases z : c σ = 0
    · exact (h' σ (by simpa [z] using e)).imp fun _ => .imp_left .inr
    · exact (h σ z).imp fun _ => .imp_left .inl

variable (𝒜) in
def thin : AddSubgroup (List I → k) where
  carrier := {η | ∀ (σ : List I) (a a' : 𝒜), {γ | η (σ.map (𝔉.act γ)) ≠ 0 ∧ γ • a = a'}.Finite}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h h' σ a a' := ((h σ a a').union (h' σ a a')).subset fun γ => by simp; grind

def pair (η c : List I → k) : k := ∑ᶠ σ, η σ * c σ

@[simp] theorem pair_zero (η : List I → k) : pair η (fun _ => 0) = 0 := by simp [pair]
@[simp] theorem zero_pair (η : List I → k) : pair (fun _ => 0) η = 0 := by simp [pair]
theorem pair_mul (η c : List I → k) (r : k) : pair η (fun σ => r * c σ) = r * pair η c := by simp [pair, mul_finsum, mul_left_comm]

def face (t u : List I) : k := cob (fun r => if r = t then 1 else 0) u

variable {𝔉} {T T' : Set (List I × 𝒜)} {a : 𝒜} {σ : List I} {η η' c c' : List I → k}

theorem Tame.mono (h : Tame 𝔉 T a σ) (l : T ⊆ T') : Tame 𝔉 T' a σ := h.imp fun _ => .imp_left (@l _)

theorem Tame.mv (v : 𝔉.Valid) (h : Tame 𝔉 T a σ) (γ) : Tame 𝔉 T (γ • a) (σ.map (𝔉.act γ)) := by
  obtain ⟨x, m, δ, rfl, rfl⟩ := h
  exact ⟨x, m, γ * δ, (mv_mv v ..).symm, mul_smul ..⟩

theorem Tame.of_mv (v : 𝔉.Valid) {γ} (h : Tame 𝔉 T (γ • a) (σ.map (𝔉.act γ))) : Tame 𝔉 T a σ := by
  simpa only [inv_mv v, inv_smul_smul] using h.mv v γ⁻¹

theorem Tame.of_mem (v : 𝔉.Valid) (h : (σ, a) ∈ T) : Tame 𝔉 T a σ := ⟨_, h, 1, mv_one v _, one_smul ..⟩

theorem thin_finite (h : η ∈ thin 𝒜 𝔉) (f : T.Finite) (a) : {σ | η σ ≠ 0 ∧ Tame 𝔉 T a σ}.Finite := by
  refine (f.biUnion fun x _ => (h x.1 x.2 a).image fun γ => x.1.map (𝔉.act γ)).subset ?_
  rintro _ ⟨e, x, m, γ, rfl, l⟩
  exact Set.mem_biUnion m ⟨γ, ⟨e, l⟩, rfl⟩

theorem pair_finite (h : η ∈ thin 𝒜 𝔉) (m : c ∈ tame 𝔉 a) : (support fun σ => η σ * c σ).Finite := by
  obtain ⟨T, f, m⟩ := m
  exact (thin_finite h f a).subset fun σ e => ⟨left_ne_zero_of_mul e, m _ (right_ne_zero_of_mul e)⟩

theorem pair_sub (h : η ∈ thin 𝒜 𝔉) (m : c ∈ tame 𝔉 a) (m' : c' ∈ tame 𝔉 a) : pair η (fun σ => c σ - c' σ) = pair η c - pair η c' := by
  simp only [pair, mul_sub]; exact finsum_sub_distrib (pair_finite h m) (pair_finite h m')

theorem sub_pair (h : η ∈ thin 𝒜 𝔉) (h' : η' ∈ thin 𝒜 𝔉) (m : c ∈ tame 𝔉 a) : pair (fun σ => η σ - η' σ) c = pair η c - pair η' c := by
  simp only [pair, sub_mul]; exact finsum_sub_distrib (pair_finite h m) (pair_finite h' m)

theorem pair_cob {c : List J → List I → k} (h : η ∈ thin 𝒜 𝔉) (m : ∀ t, c t ∈ tame 𝔉 a) (s) :
    pair η (fun σ => cob (c · σ) s) = cob (fun t => pair η (c t)) s := by
  rw [← map_cob_on (pair η) (fun _ m _ m' => pair_sub h m m') m]; simp [pair, cob_apply]

theorem cob_pair {η : List J → List I → k} (h : ∀ t, η t ∈ thin 𝒜 𝔉) (m : c ∈ tame 𝔉 a) (s) :
    pair (fun σ => cob (η · σ) s) c = cob (fun t => pair (η t) c) s := by
  rw [← map_cob_on (pair · c) (fun _ h _ h' => sub_pair h h' m) h]; simp [pair, cob_apply]

theorem pair_mv (v : 𝔉.Valid) (γ) : pair (fun σ => η (σ.map (𝔉.act γ))) (fun σ => c (σ.map (𝔉.act γ))) = pair η c :=
  finsum_comp_equiv ⟨List.map (𝔉.act γ), List.map (𝔉.act γ⁻¹), inv_mv v γ, mv_inv v γ⟩ (f := fun σ => η σ * c σ)

theorem face_ne {t u : List I} (h : (face t u : k) ≠ 0) : t ⊆ u ∧ t.length + 1 = u.length := by
  obtain ⟨r, a, b, e⟩ := cob_ne h
  simp_all

theorem del_eq_pair (c : List I → k) (t) : del 𝔉 c t = if t ≠ [] ∧ ¬ 𝔉.bd t then pair (face t) c else 0 := by
  have this (u) : (inc t u : k) = face t u := (map_cob (Int.castAddHom k) _ _).trans (by simp [face])
  simp [del, bdry_def, pair, this]

theorem face_thin (v : 𝔉.Valid) {t} (ne : t ≠ []) : (face t : _ → k) ∈ thin 𝒜 𝔉 := fun σ _ _ =>
  (finite_mv v ne σ).inv.subset fun γ h => by
    have := List.map_subset (𝔉.act γ⁻¹) (face_ne h.1).1
    rwa [inv_mv v] at this

theorem exists_faces (v : 𝔉.Valid) (f : T.Finite) : ∃ T', Set.Finite T' ∧
    ∀ a t u, Tame 𝔉 T a u → t ⊆ u → t.length + 1 = u.length → Tame 𝔉 T' a t := by
  refine ⟨_, f.biUnion fun x _ => (finite_faces x.1).image (·, x.2), ?_⟩
  rintro _ t _ ⟨x, m, γ, rfl, rfl⟩ s l
  refine ⟨(t.map (𝔉.act γ⁻¹), x.2), Set.mem_biUnion m ⟨_, ⟨?_, by simpa using l⟩, rfl⟩, γ, mv_inv v .., rfl⟩
  simpa only [inv_mv v] using List.map_subset (𝔉.act γ⁻¹) s

theorem pair_del (v : 𝔉.Valid) (h : η ∈ thin 𝒜 𝔉) (cell : ∀ t, η t ≠ 0 → t ≠ [] ∧ ¬ 𝔉.bd t) (m : c ∈ tame 𝔉 a) :
    pair η (del 𝔉 c) = pair (cob η) c := by
  obtain ⟨T, f, hT⟩ := id m
  obtain ⟨T', f', hT'⟩ := exists_faces v f
  obtain ⟨F, hF⟩ := (thin_finite h f' a).exists_finset
  calc _ = ∑ t ∈ F, η t * del 𝔉 c t := finsum_eq_sum_of_support_subset _ fun t e => (hF t).2 ⟨left_ne_zero_of_mul e, by
          have l := cell t (left_ne_zero_of_mul e)
          by_contra n
          exact right_ne_zero_of_mul e ((del_eq l.1 l.2).trans (bdry_eq_zero fun u s l => by_contra fun e => n (hT' _ _ _ (hT u e) s l)))⟩
    _ = ∑ t ∈ F, ∑ᶠ u, η t * (face t u * c u) := Finset.sum_congr rfl fun t e => by
          rw [del_eq_pair, if_pos (cell t ((hF t).1 e).1), pair, mul_finsum]
    _ = ∑ᶠ u, ∑ t ∈ F, η t * (face t u * c u) := sum_finsum_comm _ _ fun t e =>
          (pair_finite (face_thin v (cell t ((hF t).1 e).1).1) m).subset (support_mul_subset_right _ _)
    _ = _ := finsum_congr fun u => by
          by_cases e : c u = 0
          · simp [e]
          simp only [← mul_assoc, ← Finset.sum_mul, face, ← cob_mul, ← cob_sum]
          congr 1
          refine cob_congr fun t s l => ?_
          simp +contextual [hF, hT' _ _ _ (hT u e) s l]

theorem del_del (v : 𝔉.Valid) (m : c ∈ tame 𝔉 a) (t) : del 𝔉 (del 𝔉 c) t = 0 := by
  rw [del_eq_pair]; split_ifs with h
  · rw [pair_del v (face_thin v h.1) (fun u e => ⟨by rintro rfl; simpa using (face_ne e).2, fun b => h.2 (v.bd_anti (face_ne e).1 b)⟩) m]
    have this (u) : cob (face t : _ → k) u = 0 := cob_cob
    simp [pair, this]
  · rfl

theorem del_sub (v : 𝔉.Valid) (m : c ∈ tame 𝔉 a) (m' : c' ∈ tame 𝔉 a) (t) : del 𝔉 (fun σ => c σ - c' σ) t = del 𝔉 c t - del 𝔉 c' t := by
  simp only [del_eq_pair]; split_ifs with h
  · exact pair_sub (face_thin v h.1) m m'
  · simp

theorem del_mul (r : k) (t) : del 𝔉 (fun σ => r * c σ) t = r * del 𝔉 c t := by simp [del_eq_pair, pair_mul]

theorem del_cob {c : List J → List I → k} (v : 𝔉.Valid) (m : ∀ t, c t ∈ tame 𝔉 a) (s u) :
    del 𝔉 (fun σ => cob (c · σ) s) u = cob (fun t => del 𝔉 (c t) u) s := by
  simp only [del_eq_pair]; split_ifs with h
  · exact pair_cob (face_thin v h.1) m s
  · simp

theorem del_ne {t} (h : del 𝔉 c t ≠ 0) : t ≠ [] ∧ ¬ 𝔉.bd t ∧ ∃ u, t ⊆ u ∧ t.length + 1 = u.length ∧ c u ≠ 0 := by
  contrapose! h
  unfold del; split_ifs with e
  exacts [bdry_eq_zero (h e.1 e.2), rfl]

variable (𝔉) in
structure Tm (ℓ : Y → 𝒜) (n : ℤ) (z : B → Y → List I → k) : Prop where
  supp : ∀ b y σ, z b y σ ≠ 0 → σ ≠ [] ∧ ¬ 𝔉.bd σ ∧ σ.length = n
  lc : ∀ b σ, IsLocallyConstant (z b · σ)
  fin : ∃ T, Set.Finite T ∧ ∀ b y σ, z b y σ ≠ 0 → Tame 𝔉 T (ℓ y) σ

namespace Tm
variable {ℓ : Y → 𝒜} {n : ℤ} {z z' : B → Y → List I → k}

theorem zero : Tm 𝔉 ℓ n fun (_ : B) _ _ => (0 : k) := ⟨by simp, fun _ _ => .const 0, ∅, by simp, by simp⟩

theorem mem (h : Tm 𝔉 ℓ n z) (b y) : z b y ∈ tame 𝔉 (ℓ y) := h.fin.imp fun _ h => ⟨h.1, h.2 b y⟩

theorem mono {w : B' → Y → List I → k} (h : Tm 𝔉 ℓ n z) (lc : ∀ b σ, IsLocallyConstant (w b · σ)) (l : ∀ b y σ, w b y σ ≠ 0 → ∃ b, z b y σ ≠ 0) :
    Tm 𝔉 ℓ n w :=
  ⟨fun b y σ e => h.supp _ _ _ (l b y σ e).choose_spec, lc, h.fin.imp fun _ h => ⟨h.1, fun b y σ e => h.2 _ _ _ (l b y σ e).choose_spec⟩⟩

theorem sub (h : Tm 𝔉 ℓ n z) (h' : Tm 𝔉 ℓ n z') : Tm 𝔉 ℓ n fun b y σ => z b y σ - z' b y σ := by
  obtain ⟨T, f, m⟩ := h.fin
  obtain ⟨T', f', m'⟩ := h'.fin
  have this {a b : k} (e : a - b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by grind
  exact ⟨fun b y σ e => (this e).elim (h.supp _ _ _) (h'.supp _ _ _), fun b σ => (h.lc b σ).sub (h'.lc b σ), _, f.union f',
    fun b y σ e => (this e).elim (fun e => (m _ _ _ e).mono (by simp)) fun e => (m' _ _ _ e).mono (by simp)⟩

protected theorem cob {z : List B → Y → List I → k} (h : Tm 𝔉 ℓ n z) : Tm 𝔉 ℓ n fun s y σ => cob (z · y σ) s :=
  h.mono (fun s σ => lc_cob (h.lc · σ) s) fun _ _ _ e => (cob_ne e).imp fun _ h => h.2.2

theorem lc_pair (h : Tm 𝔉 ℓ n z) (l : IsLocallyConstant ℓ) (t : η ∈ thin 𝒜 𝔉) (b) : IsLocallyConstant fun y => pair η (z b y) := by
  obtain ⟨T, f, m⟩ := h.fin
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  filter_upwards [l.eventually_eq y, (thin_finite t f (ℓ y)).eventually_all.2 fun σ _ => (h.lc b σ).eventually_eq y] with y' e q
  refine finsum_congr fun σ => ?_
  rw [mul_eq_mul_left_iff]
  have := m b y σ; have := m b y' σ; have := q σ
  grind

protected theorem del (h : Tm 𝔉 ℓ (n + 1) z) (v : 𝔉.Valid) (l : IsLocallyConstant ℓ) : Tm 𝔉 ℓ n fun b y => del 𝔉 (z b y) := by
  obtain ⟨T, f, m⟩ := h.fin
  obtain ⟨T', f', m'⟩ := exists_faces v f
  refine ⟨fun b y σ e => ?_, fun b σ => ?_, T', f', fun b y σ e => ?_⟩
  · obtain ⟨a, c, u, s, l, e⟩ := del_ne e
    exact ⟨a, c, by have := (h.supp _ _ _ e).2.2; omega⟩
  · simp only [del_eq_pair]; split_ifs with e
    exacts [h.lc_pair l (face_thin v e.1) b, .const 0]
  · obtain ⟨a, c, u, s, l, e⟩ := del_ne e
    exact m' _ _ _ (m _ _ _ e) s l

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.Tm
