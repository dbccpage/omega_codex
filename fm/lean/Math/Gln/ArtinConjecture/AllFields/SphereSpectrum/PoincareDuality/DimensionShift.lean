import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.CocompactPairing
noncomputable section
open scoped Classical
open Function Filter Topology MulAction
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn
variable {Γ I J Y 𝒜 k B : Type} [Group Γ] [MulAction Γ 𝒜] [Field k] [TopologicalSpace Y] [MulAction Γ Y] [MulAction Γ J]
  (𝔉 : Fib Γ I) (D : ℕ) (ℓ : Y → 𝒜) (Z : J → Set Y) (θ : List J → List I → k)

structure Detects (Δ : Subgroup Γ) (η : List I → k) : Prop where
  bounds : ∀ (M : Type) [AddCommGroup M] [Module k M] n (z : List I → M), Sup 𝔉 Δ (n + 1) z → (∀ t, del 𝔉 z t = 0) → ∑ᶠ s, η s • z s = 0 →
    ∃ w, Sup 𝔉 Δ (n + 2) w ∧ ∀ t, z t = del 𝔉 w t
  cycle : ∃ c, Sup 𝔉 Δ (D + 1) c ∧ (∀ t, del 𝔉 c t = 0) ∧ pair η c = 1

structure Over : Prop where
  valid : 𝔉.Valid
  ok : ∀ σ, 𝔉.ok σ
  cocpt : ∃ A : Set 𝒜, A.Finite ∧ ∀ a, ∃ r ∈ A, ∃ γ : Γ, γ • r = a
  lc : IsLocallyConstant ℓ
  ℓ_smul : ∀ (γ : Γ) y, ℓ (γ • y) = γ • ℓ y
  cont : ∀ γ : Γ, Continuous fun y : Y => γ • y

structure Hyp : Prop extends Over 𝔉 ℓ where
  Z_smul : ∀ (γ : Γ) j, ∀ y ∈ Z j, γ • y ∈ Z (γ • j)
  cover : ∀ a, ∃ j, ∀ y, ℓ y = a → y ∈ Z j
  free : ∀ (γ : Γ) (j : J), γ • j = j → γ = 1
  θ_smul : ∀ γ τ σ, θ (List.map (γ • ·) τ) (List.map (𝔉.act γ) σ) = θ τ σ
  supp : ∀ τ σ, θ τ σ ≠ 0 → τ ≠ [] ∧ σ ≠ [] ∧ ¬ 𝔉.bd σ ∧ τ.length + σ.length = D + 2
  closed : ∀ τ σ, cob (θ · σ) τ = cob (θ τ) σ
  thin : ∀ τ, θ τ ∈ thin 𝒜 𝔉
  detects : ∀ a : 𝒜, ∃ j, Detects 𝔉 D (stabilizer Γ a) (θ [j])

structure Lc (f : B → Y → List J → k) : Prop where
  nil : ∀ b y, f b y [] = 0
  lc : ∀ b τ, IsLocallyConstant (f b · τ)

structure Rel (n : ℤ) (w : B → Y → List I → k) (g : B → Y → List J → k) (z : B → Y → List I → k) (f : B → Y → List J → k) : Prop where
  tm : Tm 𝔉 ℓ n w
  lc : Lc g
  left : ∀ b y σ, del 𝔉 (w b y) σ = z b y σ
  right : ∀ b y τ, (∀ j ∈ τ, y ∈ Z j) → n + τ.length = D + 2 → pair (θ τ) (w b y) - cob (g b y) τ = f b y τ

def Inv (act : Γ → I → I) (z : List Γ → Y → List I → k) : Prop := ∀ γ s y σ, z (s.map (γ * ·)) (γ • y) (σ.map (act γ)) = z s y σ

def spread (act : Γ → I → I) (z : List Γ → Y → List I → k) : List Γ → Y → List I → k
  | [] => fun _ _ => 0
  | γ :: s => fun y σ => z ((γ :: s).map (γ⁻¹ * ·)) (γ⁻¹ • y) (σ.map (act γ⁻¹))

theorem inv_spread {act : Γ → I → I} (m : ∀ γ δ i, act (γ * δ) i = act γ (act δ i)) (z : List Γ → Y → List I → k) : Inv act (spread act z) := by
  rintro γ (_ | ⟨δ, s⟩) y σ <;> simp [spread, comp_def, ← m, mul_assoc, mul_smul]

theorem exists_frame {act : Γ → I → I} (o : ∀ i, act 1 i = i) (m : ∀ γ δ i, act (γ * δ) i = act γ (act δ i)) (f : ∀ γ i, act γ i = i → γ = 1) :
    ∃ fr : List I → Γ, ∀ γ s, s ≠ [] → fr (s.map (act γ)) = γ * fr s := by
  obtain ⟨c, -, h⟩ := eqv_choice act (fun γ δ : Γ => γ * δ) o m mul_assoc (fun _ _ => True) (by simp) fun i => ⟨1, trivial, fun γ e => by simp [f γ i e]⟩
  exact ⟨fun s => s.head?.elim 1 c, by rintro γ (_ | _) <;> simp [h]⟩

theorem Inv.cob {act : Γ → I → I} {z : List Γ → Y → List I → k} (h : Inv act z) : Inv act fun s y σ => cob (z · y σ) s := fun γ s y σ => by
  simp only [cob_map, h γ]

theorem Inv.cone {act : Γ → I → I} {z : List Γ → Y → List I → k} (h : Inv act z) (nil : ∀ s y, z s y [] = 0) {fr : List I → Γ}
    (e : ∀ γ s, s ≠ [] → fr (s.map (act γ)) = γ * fr s) : Inv act fun s y σ => z (fr σ :: s) y σ := fun γ s y σ => by
  by_cases n : σ = []
  · simp [n, nil]
  · simpa [e γ σ n] using h γ (fr σ :: s) y σ

variable {𝔉 D ℓ Z θ} {n : ℤ}

theorem tame_orbits (v : 𝔉.Valid) {T : Set (List I × 𝒜)} (f : T.Finite) (a) :
    ∃ F : Finset (List I), ∀ σ, Tame 𝔉 T a σ → ∃ γ ∈ stabilizer Γ a, σ.map (𝔉.act γ) ∈ F := by
  choose! g hg using fun (r : 𝒜) (h : ∃ γ : Γ, γ • r = a) => h
  refine ⟨f.toFinset.image fun x => x.1.map (𝔉.act (g x.2)), ?_⟩
  rintro _ ⟨x, m, γ, rfl, rfl⟩
  exact ⟨g x.2 * γ⁻¹, by simpa [mul_smul] using hg _ ⟨γ, rfl⟩, Finset.mem_image.2 ⟨x, by simpa, by rw [mv_mv v]; simp⟩⟩

theorem sup_tame (v : 𝔉.Valid) {M : Type} [AddCommGroup M] {z : List I → M} {a : 𝒜} {n} (h : Sup 𝔉 (stabilizer Γ a) n z) :
    ∃ T, Set.Finite T ∧ ∀ σ, z σ ≠ 0 → Tame 𝔉 T a σ := by
  obtain ⟨F, h⟩ := h.fin
  refine ⟨_, F.finite_toSet.prod (Set.finite_singleton a), fun σ e => ?_⟩
  obtain ⟨γ, s, m⟩ := h σ e
  exact .of_mv v (γ := γ) (.of_mem v ⟨m, s⟩)

theorem Tm.nil {z : B → Y → List I → k} (h : Tm 𝔉 ℓ n z) (b y) : z b y [] = 0 := by_contra fun e => (h.supp _ _ _ e).1 rfl

theorem map_degree (v : 𝔉.Valid) {M : Type} [AddCommGroup M] [Module k M] {z : List I → M} {a : 𝒜} {n} (h : Sup 𝔉 (stabilizer Γ a) n z)
    {η : List I → k} (t : η ∈ thin 𝒜 𝔉) (e : M →ₗ[k] k) : e (∑ᶠ s, η s • z s) = pair η fun s => e (z s) := by
  obtain ⟨T, f, m⟩ := sup_tame v h
  rw [map_finsum]
  · simp [pair]
  · exact (thin_finite t f a).subset fun σ e => ⟨left_ne_zero_of_smul e, m _ (right_ne_zero_of_smul e)⟩

namespace Hyp
variable (h : Hyp 𝔉 D ℓ Z θ)
include h

theorem cob_slant {a : 𝒜} {c : List I → k} (m : c ∈ tame 𝔉 a) (τ) : cob (fun τ => pair (θ τ) c) τ = pair (θ τ) fun σ => del 𝔉 c σ := by
  rw [← cob_pair h.thin m, pair_del h.valid (h.thin τ) (fun t e => ⟨(h.supp _ _ e).2.1, (h.supp _ _ e).2.2.1⟩) m]
  simp only [h.closed]

theorem slant_nil (c) : pair (θ []) c = 0 := by
  have this (σ) : θ [] σ = 0 := by_contra fun e => (h.supp _ _ e).1 rfl
  simp [pair, this]

theorem slant_mv (γ τ) (c : List I → k) : pair (θ τ) (fun σ => c (σ.map (𝔉.act γ))) = pair (θ (τ.map (γ • ·))) c := by
  rw [← pair_mv h.valid γ (c := c)]; simp only [h.θ_smul]

theorem slant_deg {z : B → Y → List I → k} (t : Tm 𝔉 ℓ n z) (b y) {τ : List J} (l : n + τ.length ≠ D + 2) : pair (θ τ) (z b y) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun σ => by_contra fun e => by
    have := (h.supp _ _ (left_ne_zero_of_mul e)).2.2.2; have := (t.supp _ _ _ (right_ne_zero_of_mul e)).2.2; omega

theorem chain {z : B → Y → List I → k} (t : Tm 𝔉 ℓ n z) (cl : ∀ b y σ, del 𝔉 (z b y) σ = 0) (deg : ∀ b y j, pair (θ [j]) (z b y) = 0) :
    ∃ w, Tm 𝔉 ℓ (n + 1) w ∧ ∀ b y σ, del 𝔉 (w b y) σ = z b y σ := by
  have v := h.valid
  by_cases l : n ≤ 0
  · refine ⟨_, .zero, fun b y σ => del_zero.trans (.symm <| by_contra fun e => ?_)⟩
    obtain ⟨a, -, c⟩ := t.supp _ _ _ e
    have := List.length_pos_iff.2 a; omega
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
  let z' (a : 𝒜) (σ : List I) (b : B) (γ : Γ) : LocallyConstant Y k :=
    ⟨fun y => (if ℓ y = γ • a then 1 else 0) * z b y (σ.map (𝔉.act γ)), (h.lc.comp fun r => if r = γ • a then 1 else 0).mul (t.lc _ _)⟩
  let ev (b γ y) : (B → Γ → LocallyConstant Y k) →ₗ[k] k := ⟨⟨fun m => m b γ y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ne {a σ} (e : z' a σ ≠ 0) : ∃ b γ y, ℓ y = γ • a ∧ z b y (σ.map (𝔉.act γ)) ≠ 0 := by
    contrapose! e; ext b γ y; simpa [z'] using e b γ y
  obtain ⟨T, fT, hT⟩ := t.fin
  have sup (a) : Sup 𝔉 (stabilizer Γ a) (n + 1) (z' a) := by
    refine ⟨fun σ e => ?_, (tame_orbits v fT a).imp fun F hF σ e => hF σ ?_⟩ <;> obtain ⟨b, γ, y, l, e⟩ := ne e
    · obtain ⟨-, c, d⟩ := t.supp _ _ _ e
      exact ⟨by simp at d; omega, h.ok _, by rwa [bd_mv v] at c⟩
    · exact .of_mv v (l ▸ hT _ _ _ e)
  have ex (a) := (h.detects a).choose_spec.bounds _ n _ (sup a)
    (fun σ => by
      ext b γ y
      refine (((sup a).lf v).del_map (ev b γ y) σ).symm.trans ((del_mul _ _).trans ?_)
      simp [del_mv v, cl])
    (by
      ext b γ y
      refine (map_degree v (sup a) (h.thin _) (ev b γ y)).trans ((pair_mul _ _ _).trans ?_)
      simp [h.slant_mv, deg])
  choose w sw ew using ex
  choose U fU hU using fun a => sup_tame v (sw a)
  obtain ⟨A, fA, hA⟩ := h.cocpt
  choose r mr g hg using hA
  have ne' {m b γ y} (e : ev b γ y m ≠ 0) : m ≠ 0 := by rintro rfl; exact e rfl
  refine ⟨fun b y σ => ev b (g (ℓ y)) y (w (r (ℓ y)) (σ.map (𝔉.act (g (ℓ y))⁻¹))),
    ⟨fun b y σ e => ?_, fun b σ => ?_, _, fA.biUnion fun a _ => fU a, fun b y σ e => ?_⟩, fun b y σ => ?_⟩
  · obtain ⟨a, -, c⟩ := (sw _).supp _ (ne' e)
    exact ⟨by rintro rfl; simp at a, by rwa [bd_mv v] at c, by simp at a; omega⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    filter_upwards [h.lc.eventually_eq y, (w (r (ℓ y)) (σ.map (𝔉.act (g (ℓ y))⁻¹)) b (g (ℓ y))).2.eventually_eq y] with y' e q
    rw [e]; exact q
  · have := (hU _ _ (ne' e)).mv v (g (ℓ y))
    rw [hg, mv_inv v] at this
    exact this.mono (Set.subset_biUnion_of_mem (mr _))
  · refine (del_mv v _ (fun σ => ev b (g (ℓ y)) y (w (r (ℓ y)) σ)) σ).trans ?_
    rw [((sw _).lf v).del_map, ← ew]
    change (if ℓ y = g (ℓ y) • r (ℓ y) then 1 else 0) * z _ _ _ = _
    rw [hg, mv_inv v]; simp

theorem top (j : 𝒜 → J) (u : B → Y → k) (lc : ∀ b, IsLocallyConstant (u b)) :
    ∃ c, Tm 𝔉 ℓ (n + 1) c ∧ (∀ b y σ, del 𝔉 (c b y) σ = 0) ∧ (n = D → ∀ b y, pair (θ [j (ℓ y)]) (c b y) = u b y) := by
  obtain l | rfl := ne_or_eq n D
  · exact ⟨_, .zero, by simp, l.elim⟩
  have v := h.valid
  choose o ho using h.detects
  choose c sc cl one using fun a => (ho a).cycle
  choose U fU hU using fun a => sup_tame v (sc a)
  obtain ⟨A, fA, hA⟩ := h.cocpt
  choose r mr g hg using hA
  have one' (a i) : pair (θ [i]) (c a) = 1 := by
    simpa [cob_cons, cl, one, sub_eq_zero] using h.cob_slant (sup_tame v (sc a)) [o a, i]
  refine ⟨fun b y σ => u b y * c (r (ℓ y)) (σ.map (𝔉.act (g (ℓ y))⁻¹)),
    ⟨fun b y σ e => ?_, fun b σ => (lc b).mul (h.lc.comp fun a => c (r a) (σ.map (𝔉.act (g a)⁻¹))), _, fA.biUnion fun a _ => fU a, fun b y σ e => ?_⟩,
    by simp [del_mul, del_mv v, cl], by simp [pair_mul, h.slant_mv, one']⟩
  · obtain ⟨a, -, c⟩ := (sc _).supp _ (right_ne_zero_of_mul e)
    exact ⟨by rintro rfl; simp at a, by rwa [bd_mv v] at c, by simp at a; omega⟩
  · have := (hU _ _ (right_ne_zero_of_mul e)).mv v (g (ℓ y))
    rw [hg, mv_inv v] at this
    exact this.mono (Set.subset_biUnion_of_mem (mr _))

theorem plain {z : B → Y → List I → k} {f} (c : Rel 𝔉 D ℓ Z θ n z f (fun _ _ _ => 0) fun _ _ _ => 0) : ∃ w g, Rel 𝔉 D ℓ Z θ (n + 1) w g z f := by
  choose j hj using h.cover
  have glue {F : 𝒜 → Y → k} (l : ∀ a, IsLocallyConstant (F a)) : IsLocallyConstant fun y => F (ℓ y) y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
      filter_upwards [h.lc.eventually_eq y, (l (ℓ y)).eventually_eq y] with y' e q using e ▸ q
  obtain ⟨w, t, e, top⟩ : ∃ w, Tm 𝔉 ℓ (n + 1) w ∧ (∀ b y σ, del 𝔉 (w b y) σ = z b y σ) ∧
      (n = D → ∀ b y, pair (θ [j (ℓ y)]) (w b y) = f b y [j (ℓ y)]) := by
    obtain ⟨w, t, e⟩ := h.chain c.tm c.left fun b y i => by
      by_cases l : n + 1 = D + 2
      · have a := c.right b y [j (ℓ y)] (by simp [hj]) l
        have e := h.cob_slant (c.tm.mem b y) [j (ℓ y), i]
        simp [cob_cons, c.left, c.lc.nil] at a e
        simpa [a] using e
      · exact h.slant_deg c.tm b y l
    obtain ⟨x, t', cl, deg⟩ := h.top (n := n) j _ fun b => glue fun a => (t.lc_pair h.lc (h.thin [j a]) b).sub (c.lc.lc b [j a])
    refine ⟨_, t.sub t', fun b y σ => ?_, fun l b y => ?_⟩
    · simp [del_sub h.valid (t.mem b y) (t'.mem b y), e, cl]
    · simp [pair_sub (h.thin _) (t.mem b y) (t'.mem b y), deg l]
  refine ⟨w, fun b y τ => if τ = [] then 0 else pair (θ (j (ℓ y) :: τ)) (w b y) - f b y (j (ℓ y) :: τ), t, ⟨by simp, fun b τ => ?_⟩, e,
    fun b y τ m l => ?_⟩
  · split_ifs
    exacts [.const 0, glue fun a => (t.lc_pair h.lc (h.thin (j a :: τ)) b).sub (c.lc.lc b (j a :: τ))]
  · rw [cob_congr (c' := fun τ => pair (θ (j (ℓ y) :: τ)) (w b y) - f b y (j (ℓ y) :: τ)), cob_sub]
    · have a := c.right b y (j (ℓ y) :: τ) (by simpa [hj]) (by simp; omega)
      have s := h.cob_slant (t.mem b y) (j (ℓ y) :: τ)
      simp only [cob_cons, e] at a s
      linear_combination s + a
    · rintro (_ | _) - q
      · simp [top (by simp at q; omega)]
      · simp

variable {z : List Γ → Y → List I → k} {f : List Γ → Y → List J → k}

theorem induced (c : Rel 𝔉 D ℓ Z θ n z f (fun _ _ _ => 0) fun _ _ _ => 0) (iz : Inv 𝔉.act z) (jf : Inv (fun (γ : Γ) (j : J) => γ • j) f)
    (z0 : ∀ y σ, z [] y σ = 0) (f0 : ∀ y τ, f [] y τ = 0) :
    ∃ w g, Rel 𝔉 D ℓ Z θ (n + 1) w g z f ∧ Inv 𝔉.act w ∧ Inv (fun (γ : Γ) (j : J) => γ • j) g := by
  have v := h.valid
  obtain ⟨w, g, r⟩ := h.plain c
  obtain ⟨T, fT, hT⟩ := r.tm.fin
  refine ⟨_, _, ⟨⟨?_, ?_, T, fT, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, inv_spread v.act_mul w, inv_spread mul_smul g⟩ <;> rintro (_ | ⟨γ, s⟩) <;> simp only [spread]
  · simp
  · exact fun y σ e => by simpa [bd_mv v] using r.tm.supp _ _ _ e
  · exact fun _ => .const 0
  · exact fun _ => (r.tm.lc _ _).comp_continuous (h.cont _)
  · simp
  · exact fun y σ e => .of_mv v (h.ℓ_smul _ _ ▸ hT _ _ _ e)
  · simp
  · simp [r.lc.nil]
  · exact fun _ => .const 0
  · exact fun _ => (r.lc.lc _ _).comp_continuous (h.cont _)
  · simp [z0]
  · intro y σ; rw [del_mv v, r.left, iz]
  · simp [f0]
  · intro y τ m l
    rw [h.slant_mv, ← cob_map, r.right _ _ _ (List.forall_mem_map.2 fun j e => h.Z_smul _ _ _ (m j e)) (by simpa using l)]
    exact jf ..

theorem shift (high : ∀ n > (D + 1 : ℤ), ∀ z : List Γ → Y → List I → k, Tm 𝔉 ℓ n z → Inv 𝔉.act z → (∀ s y σ, del 𝔉 (z s y) σ = 0) →
      (∀ s y σ, cob (z · y σ) s = 0) →
      ∃ w, Tm 𝔉 ℓ (n + 1) w ∧ Inv 𝔉.act w ∧ (∀ s y σ, del 𝔉 (w s y) σ = z s y σ) ∧ ∀ s y σ, cob (w · y σ) s = 0)
    (c : Rel 𝔉 D ℓ Z θ n z f (fun _ _ _ => 0) fun _ _ _ => 0) (iz : Inv 𝔉.act z) (jf : Inv (fun (γ : Γ) (j : J) => γ • j) f)
    (cz : ∀ s y σ, cob (z · y σ) s = 0) (cf : ∀ s y τ, cob (f · y τ) s = 0) :
    ∃ w g, Rel 𝔉 D ℓ Z θ (n + 1) w g z f ∧ Inv 𝔉.act w ∧ Inv (fun (γ : Γ) (j : J) => γ • j) g ∧ (∀ s y σ, cob (w · y σ) s = 0) ∧
      ∀ s y τ, cob (g · y τ) s = 0 := by
  have v := h.valid
  obtain ⟨m, l⟩ : ∃ m : ℕ, D + 1 < n + m := ⟨(D + 2 - n).toNat, by omega⟩
  induction m generalizing n z f with
  | zero =>
    obtain ⟨w, t, i, e, cw⟩ := high n (by omega) z c.tm iz c.left cz
    exact ⟨w, fun _ _ _ => 0, ⟨t, ⟨by simp, fun _ _ => .const 0⟩, e, by omega⟩, i, fun _ _ _ _ => rfl, cw, by simp⟩
  | succ m ih =>
  obtain ⟨fr, hfr⟩ := exists_frame v.act_one v.act_mul v.free
  obtain ⟨fj, hfj⟩ := exists_frame (one_smul Γ) mul_smul h.free
  obtain ⟨w, g, r, iw, ig⟩ := h.induced c iz jf (fun y σ => by simpa [cob_cons] using cz [1] y σ) fun y σ => by simpa [cob_cons] using cf [1] y σ
  obtain ⟨x, e, q, ix, ie, cx, ce⟩ := ih (n := n + 1)
    ⟨r.tm.cob, ⟨by simp [r.lc.nil], fun s τ => lc_cob (r.lc.lc · τ) s⟩, fun s y σ => by simp only [del_cob v (r.tm.mem · y), r.left, cz],
      fun s y τ m l => by
        rw [pair_cob (h.thin _) (r.tm.mem · y), cob_comm (fun τ s => g s y τ), ← cob_sub]
        simp only [r.right _ _ _ m l, cf]⟩ iw.cob ig.cob (fun _ _ _ => cob_cob) (fun _ _ _ => cob_cob) (by omega)
  obtain ⟨u, tu, iu, cu⟩ : ∃ u, Tm 𝔉 ℓ (n + 1 + 1) u ∧ Inv 𝔉.act u ∧ ∀ s y σ, cob (u · y σ) s = x s y σ :=
    ⟨fun s y σ => x (fr σ :: s) y σ, q.tm.mono (fun _ _ => q.tm.lc _ _) fun _ _ _ e => ⟨_, e⟩, ix.cone q.tm.nil hfr,
      fun s y σ => (sub_eq_zero.1 (cx (fr σ :: s) y σ)).symm⟩
  obtain ⟨a, la, ia, ca⟩ : ∃ a, Lc a ∧ Inv (fun (γ : Γ) (j : J) => γ • j) a ∧ ∀ s y τ, cob (a · y τ) s = e s y τ :=
    ⟨fun s y τ => e (fj τ :: s) y τ, ⟨fun _ _ => q.lc.nil _ _, fun _ _ => q.lc.lc _ _⟩, ie.cone q.lc.nil hfj,
      fun s y τ => (sub_eq_zero.1 (ce (fj τ :: s) y τ)).symm⟩
  have td := tu.del v h.lc
  let g' (s y τ) := g s y τ - (pair (θ τ) (u s y) - cob (a s y) τ)
  have lg : Lc g' := ⟨by simp [g', r.lc.nil, h.slant_nil], fun s τ => (r.lc.lc s τ).sub ((tu.lc_pair h.lc (h.thin τ) s).sub (lc_cob (la.lc s) τ))⟩
  have ig' : Inv (fun (γ : Γ) (j : J) => γ • j) g' := fun γ s y τ => by simp only [g', ← h.slant_mv, cob_map, iu γ, ia γ, ig γ]
  refine ⟨_, _, ⟨r.tm.sub td, ⟨?_, ?_⟩, fun s y σ => ?_, fun s y τ m l => ?_⟩, fun γ s y σ => ?_, (ig'.cone lg.nil hfj).cob, fun s y σ => ?_,
    fun _ _ _ => cob_cob⟩
  · simp [lg.nil]
  · exact fun s τ => lc_cob (fun _ => lg.lc _ τ) s
  · rw [del_sub v (r.tm.mem s y) (td.mem s y), del_del v (tu.mem s y), r.left, sub_zero]
  · rw [cob_congr (c' := g' s y), pair_sub (h.thin τ) (r.tm.mem s y) (td.mem s y), ← r.right s y τ m l]
    · simp [g', cob_sub, h.cob_slant (tu.mem s y)]
    · intro t sub len
      refine (sub_eq_zero.1 (?_ : cob (g' · y t) (fj t :: s) = 0)).symm
      simp only [g', cob_sub, ← pair_cob (h.thin t) (tu.mem · y), cob_comm (a · y), cu, ca]
      rw [q.right _ y t (fun j e => m j (sub e)) (by omega), sub_self]
  · simp only [← del_mv v, iu γ, iw γ]
  · simp only [cob_sub, ← del_cob v (tu.mem · y), cu, q.left, sub_self]

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.Hyp
