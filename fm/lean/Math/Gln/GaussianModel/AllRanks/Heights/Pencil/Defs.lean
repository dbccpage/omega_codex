import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.AllRanks.ShtukaField.IndependentCopies
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Grand.Pencil
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Reduction Lin.Sub Filter Topology Finset

structure Line (k : Lin) [Sited k] (P : Type) where
  Ω : Lin
  [world : World Ω]
  emb : SitedFieldEmbedding k Ω
  neutral {ι : Type} [Finite ι] (X : k.Sub ι) : Neutral (emb X)
  div : P → Ω.Div
  div_nonneg (c) : 0 ≤ div c
  divisorDegree_div (c) : ddeg (div c) = 1
  disjoint : Pairwise fun c c' => div c ⊓ div c' = 0

namespace Line
attribute [instance] world
attribute [simp] divisorDegree_div
variable {k : Lin} [Tensor k] {P ι σ : Type} [Finite ι] [Fintype σ] (Λ : Line k P) {T T' : Set Site} {D D' h h' θ ε : ℝ}

theorem posDiv (c) (p : 0 < θ) : PosDiv (θ • Λ.div c) := PosDiv.smul ⟨Λ.div_nonneg c, by simp⟩ p

theorem disjoint_smul (p : 0 ≤ θ) : Pairwise fun c c' => θ • Λ.div c ⊓ θ • Λ.div c' = 0 := fun c c' n => Subtype.ext <| funext fun z => by
  have : min ((Λ.div c).1 z) ((Λ.div c').1 z) = 0 := congrArg (·.1 z) (Λ.disjoint n)
  exact (mul_min_of_nonneg _ _ p).symm.trans (by rw [this, mul_zero]; rfl)

structure Member (T : Set Site) (D h : ℝ) (Z : P → k.Sub ι) (Y : Λ.Ω.Sub ι) : Prop where
  on : On T Y
  on_value (c) : On T (Z c)
  bdl : Bdl Y
  ht_le : ht Y ≤ D
  nonneg : 0 ≤ h
  near (c) {θ : ℝ} : 0 < θ → distAt (θ • Λ.div c) Y (Λ.emb (Z c)) ≤ h * θ

theorem le_of_forall_mul {a b : ℝ} (l : ∀ θ > 0, a ≤ b + h * θ) : a ≤ b :=
  ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (f := fun θ => b + h * θ) (by fun_prop) 0 b (by simp)))
    (eventually_nhdsWithin_of_forall l)

namespace Member
variable {Λ} {Z : P → k.Sub ι} {Y : Λ.Ω.Sub ι} (m : Λ.Member T D h Z Y)

theorem const {X : k.Sub ι} (o : On T X) : Λ.Member T 0 0 (fun _ => X) (Λ.emb X) :=
  ⟨Λ.emb.on o, fun _ => o, (Λ.neutral X).1, (Λ.neutral X).2.le, le_rfl, fun c _ p => by simp [distAt_self (Λ.posDiv c p)]⟩

protected theorem member_directSumSub {D h : σ → ℝ} {Z : σ → P → k.Sub Unit} {Y : σ → Λ.Ω.Sub Unit} (m : ∀ s, Λ.Member T (D s) (h s) (Z s) (Y s)) :
    Λ.Member T (∑ s, D s) (∑ s, h s) (fun c => directSumSub₂ (Z · c)) (directSumSub₂ Y) := by
  refine ⟨Class.directSumSub_mem _ fun s => (m s).on, fun c => Class.directSumSub_mem _ fun s => (m s).on_value c, Class.directSumSub_mem _ fun s => (m s).bdl, ?_,
    sum_nonneg fun s _ => (m s).nonneg, fun c θ p => ?_⟩
  · rw [directSumSub₂, ht_reindex _ (Class.pi _ fun s => (m s).bdl), ht_pi fun s => (m s).bdl]; exact sum_le_sum fun s _ => (m s).ht_le
  · rw [distAt_eq (Λ.posDiv c p), map_directSumSub, map_directSumSub, map_directSumSub, dist_directSum₂, sum_mul]
    exact sum_le_sum fun s _ => (distAt_eq (Λ.posDiv c p) ..).ge.trans ((m s).near c p)

include m

theorem mono (s : T ⊆ T') (d : D ≤ D') (l : h ≤ h') : Λ.Member T' D' h' Z Y :=
  ⟨On.mono m.on s, fun c => On.mono (m.on_value c) s, m.bdl, m.ht_le.trans d, m.nonneg.trans l, fun c _ p => (m.near c p).trans (by gcongr)⟩

theorem dist_le (c) (p : 0 < θ) : dist (red (θ • Λ.div c) Y) (red _ (Λ.emb (Z c))) ≤ h * θ := distAt_eq (Λ.posDiv c p) Y _ ▸ m.near c p

theorem rk_eq (c) : rk Y = rk (Z c) := eq_of_abs_sub_nonpos <| le_of_forall_mul (h := h) fun θ p => by
  simpa using (abs_rk_sub_le _ _).trans (m.dist_le c p)

protected theorem perm (g : Equiv.Perm Site) : Λ.Member (g '' T) D h (fun c => perm g (Z c)) (perm g Y) :=
  ⟨On.image m.on g, fun c => On.image (m.on_value c) g, Invariant.bdl_perm g m.bdl, (Invariant.ht_perm g m.bdl).trans_le m.ht_le, m.nonneg,
    fun c _ p => by simpa [distAt_perm] using m.near c p⟩

theorem inf_pow {X : k.Sub Unit} (o : On T' X) (d : Disjoint T T') :
    Λ.Member (T ∪ T') (rk X * D) (rk X * h) (fun c => Z c ⊓ X.pow ι) (Y ⊓ (Λ.emb X).pow ι) := by
  have n := Λ.neutral X
  have a := m.on
  have b := Λ.emb.on o
  have i : Indep Y (Λ.emb X) := by sites
  refine ⟨by sites, fun c => by sites [m.on_value c], Bdl.inf m.bdl (Class.pow _ n.1), ?_, mul_nonneg (rk_nonneg _) m.nonneg, fun c θ p => ?_⟩
  · rw [ht_inf_pow m.bdl n.1 i, n.2]; simpa using mul_le_mul_of_nonneg_left m.ht_le (rk_nonneg X)
  · rw [Hom.map_inf, Lax.map_pow, distAt_inf_pow (Λ.posDiv c p) i (by sites [Λ.emb.on (m.on_value c)]), Emb.rk_eq, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (m.near c p) (rk_nonneg X)

protected theorem sup {Z' Y'} (m' : Λ.Member T D' h' Z' Y') (e : ∀ c, rk (Y ⊔ Y') ≤ rk (Z c ⊔ Z' c)) :
    Λ.Member T (D + D') (h + h') (fun c => Z c ⊔ Z' c) (Y ⊔ Y') := by
  refine ⟨Class.sup _ m.on m'.on, fun c => Class.sup _ (m.on_value c) (m'.on_value c), Class.sup _ m.bdl m'.bdl,
    (ht_sup_le m.bdl m'.bdl).trans (add_le_add m.ht_le m'.ht_le), add_nonneg m.nonneg m'.nonneg, fun c θ p => ?_⟩
  have key (A B : (Red (θ • Λ.div c)).Sub ι) : dist A B = 2 * exc B A + rk A - rk B := by rw [dist_eq_excess_add_excess, exc, exc, sup_comm]; ring
  have a := m.dist_le c p
  have b := m'.dist_le c p
  rw [distAt_eq (Λ.posDiv c p)]
  simp only [key, Spec.rk_eq, Emb.rk_eq, m.rk_eq c, m'.rk_eq c] at a b ⊢
  grw [Hom.map_sup, red_sup (Λ.neutral _) (Λ.neutral _), ← (red (θ • Λ.div c)).sup_le, excess_sup_sup]
  linarith [e c]

variable (C : k.Sub ι)

theorem abs_count_le (c) (p : 0 < θ) : |rk (Y ⊓ Λ.emb C) + (red (θ • Λ.div c)).loss Y (Λ.emb C) - rk (Z c ⊓ C)| ≤ h * θ := by
  have : rk (Z c ⊓ C) = rk (red (θ • Λ.div c) (Λ.emb (Z c)) ⊓ red _ (Λ.emb C)) := by
    rw [← red_inf (Λ.neutral _) (Λ.neutral _), ← Hom.map_inf, Spec.rk_eq, Emb.rk_eq]
  grw [this, Spec.loss, add_sub_cancel, abs_rk_sub_le, dist_inf_inf, m.dist_le c p, dist_self, add_zero]

theorem count_le (c) : rk (Y ⊓ Λ.emb C) ≤ rk (Z c ⊓ C) := le_of_forall_mul (h := h) fun θ p => by
  linarith [(abs_le.1 (m.abs_count_le C c p)).2, (red (θ • Λ.div c)).loss_nonneg Y (Λ.emb C)]

theorem card_le (p : 0 < ε) {s : Finset P} (l : ∀ c ∈ s, rk (Y ⊓ Λ.emb C) + ε ≤ rk (Z c ⊓ C)) : #s * ε ^ 2 ≤ 4 * D * h := by
  refine le_of_forall_mul (h := 4 * D) fun η q => ?_
  have z := m.nonneg
  obtain ⟨θ, t, rfl⟩ : ∃ θ > 0, ε = 2 * (h + η) * θ := ⟨ε / (2 * (h + η)), by positivity, by field_simp⟩
  have := sum_loss_le (S := s) (fun c _ => (Λ.posDiv c t).nonneg) ((Λ.disjoint_smul t.le).set_pairwise _) m.bdl (Λ.neutral C).1
  grw [(Λ.neutral C).2, m.ht_le, ← s.card_nsmul_le_sum _ (θ * ((h + η) * θ)) fun c n => ?_, nsmul_eq_mul] at this
  · linear_combination 4 * (h + η) * this
  · rw [map_smul, divisorDegree_div, smul_eq_mul, mul_one]
    gcongr
    linarith [(abs_le.1 (m.abs_count_le C c t)).1, l c n, mul_pos q t]

theorem card_le_of_point (p : 0 < ε) (c₀) {s : Finset P} (l : ∀ c ∈ s, rk (Z c₀ ⊓ C) + ε ≤ rk (Z c ⊓ C)) : #s * ε ^ 2 ≤ 4 * D * h :=
  m.card_le C p fun c n => by linarith [l c n, m.count_le C c₀]

end Member

theorem card_solCount_le {A : Type} [Countable A] (f : σ → A) (C : k.Sub σ) {K : σ → P → k.Sub Unit} (t : T.Countable)
    (m : ∀ s, ∃ Y, Λ.Member T D h (K s) Y) (p : 0 < ε) {s : Finset P} (l : ∀ c ∈ s, ∃ c₀, solCount f C (K · c₀) + ε ≤ solCount f C (K · c)) :
    #s * ε ^ 2 ≤ 4 * D * h * weightOf C ^ 2 := by
  choose Y m using m
  obtain ⟨S, c, o⟩ := exists_on C
  cases isEmpty_or_nonempty P
  · cases isEmpty_or_nonempty σ with
    | inl => simp [weightOf, s.eq_empty_of_isEmpty]
    | inr n =>
      have := (m n.some).nonneg
      have := (Degrees.ht_nonneg (m n.some).bdl).trans (m _).ht_le
      rw [s.eq_empty_of_isEmpty, card_empty, Nat.cast_zero, zero_mul]; positivity
  choose! c₀ l using l
  obtain ⟨g, r, e⟩ := ((eventually_isFresh (A := A) (c.union t)).and ((eventually_all_finset s).2 fun c _ =>
    (eventually_solCount f C (K · c)).and (eventually_solCount f C (K · (c₀ c))))).exists
  have M := Member.member_directSumSub fun s => (((m s).perm (g (f s))).inf_pow (X := slotOf C s) (Class.map _ o)
    ((r.disjoint (f s)).symm.mono (Set.image_mono Set.subset_union_right) Set.subset_union_left)).mono (Set.subset_univ _) le_rfl le_rfl
  have key (c) : (directSumSub₂ fun s => perm (g (f s)) (K s c) ⊓ (slotOf C s).pow Unit) ⊓ C = spread f (K · c) g ⊓ C := by
    simp only [pow_unit]; rw [directSumSub_inf₂, inf_assoc, inf_eq_right.2 (le_directSum_components C), spread]
  refine (M.card_le C p fun c n => ?_).trans_eq (by simp only [← sum_mul, weightOf]; ring)
  grw [M.count_le C (c₀ c), key, key, (e c n).1, (e c n).2, l c n]

end Line
end Grand.Pencil
