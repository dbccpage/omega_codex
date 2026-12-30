import Gln.GaussianModel.AllRanks.ShtukaField.FrameComparison
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section
namespace Grand.Tangent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Function

variable {k Ω : Lin} [Tensor k] [Tensor Ω] {Λ Λ' σ J : Type} [Fintype σ] [Fintype J] {ε ε' δ ρ : ℝ} {D G K K' : Λ → Ω.Sub Unit} {E' E F' F R : Ω.Sub Unit} {C : Ω.Sub σ}

abbrev count (C : Ω.Sub σ) (K : σ → Ω.Sub Unit) : ℝ := solCount (fun _ => ()) C K

theorem rk_le_weightOf (C : Ω.Sub σ) : rk C ≤ weightOf C := (rk_mono (le_directSum_components C)).trans_eq (rk_directSumSub _)
theorem count_le_weightOf (C : Ω.Sub σ) (K) : count C K ≤ weightOf C := (solCount_le_rk ..).trans (rk_le_weightOf C)
theorem directSumSub_const₂ (R : Ω.Sub Unit) : (directSumSub₂ fun _ : σ => R) = R.pow σ := by ext; simp

@[simp] theorem count_top (K : σ → Ω.Sub Unit) : count ⊤ K = ∑ s, rk (K s) := atFresh_eq (by simp [spread])

@[simp] theorem weightOf_top : weightOf (⊤ : Ω.Sub Unit) = 1 :=
  le_antisymm (by simpa [weightOf] using rk_le_one _) (by simpa using rk_le_weightOf (⊤ : Ω.Sub Unit))

theorem rankExcess_eq_sub_inf (X Y : Ω.Sub σ) : exc X Y = rk X - rk (X ⊓ Y) := by rw [exc, rk_sup_eq_dist, rk_inf_eq_dist]; ring

theorem abs_excess_sub_le₂ (E E' F F' : Ω.Sub Unit) : |exc E E' - exc F F'| ≤ dist E F + dist E' F' := by
  have (E E' F F' : Ω.Sub Unit) : exc E E' - exc F F' ≤ dist E F + dist E' F' := by
    linarith [excess_triangle₄ E F E', excess_triangle₄ F F' E', excess_le_dist₂ E F, excess_le_dist₂ F' E', dist_comm E' F']
  exact abs_sub_le_iff.2 ⟨this .., by simpa only [dist_comm] using this F F' E E'⟩

theorem count_inf {K : σ → Ω.Sub Unit} (i : ∀ s, Indep (K s) R) (C) : count C (K · ⊓ R) = rk R * count C K := by
  obtain ⟨S, c, r, o⟩ := Site.exists_large ((eventually_on R).and (eventually_all.2 fun s => eventually_on (K s)))
  obtain ⟨D, off, -, e⟩ := exists_coeff_off c C
  rw [count, count, e _ o, e _ fun s => Class.inf _ (o s) r, directSumSub_inf₂, inf_right_comm, directSumSub_const₂, mul_comm]
  exact rk_inf_pow (Indep.inf_left ((Apart R).directSumSub_mem i) (On.indep_compl r off).symm)

theorem _root_.Grand.Below.inter [Nonempty J] (h : Below ε K K') (f : Λ' → J → Λ) :
    Below (ε * Fintype.card J) (fun l => Lin.Sub.inter (K <| f l ·)) fun l => Lin.Sub.inter (K' <| f l ·) := fun σ _ l C => by
  have e (K : Λ → Ω.Sub Unit) : count C (fun s => Lin.Sub.inter (K <| f (l s) ·)) = count (C.map (.pull Prod.fst)) fun s : σ × J => K (f (l s.1) s.2) :=
    atFresh_eq <| (eventually_solCount ..).mono fun g e => Eq.trans (by
      rw [inf_comm _ (C.map _), ← map_inf_comap, rk_map_eq, inf_comm]
      · congr 2; ext; simp [spread]
      · intro x y e; ext s; simpa using congrFun e (s, Classical.arbitrary J)) e
  have w (s : σ × J) : slotOf (C.map (.pull Prod.fst)) s = slotOf C s.1 := by ext; simp [slotOf]
  refine (e K).trans_le ((h ..).trans_eq (congrArg₂ _ (e K').symm ?_))
  simp [weightOf, w, Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]

def HasNearCounts (ε : ℝ) (E' E : Ω.Sub Unit) (D K : Λ → Ω.Sub Unit) : Prop := ∀ (σ : Type) [Fintype σ] (l : σ → Λ) (C : Ω.Sub σ),
  |count C (fun s => D (l s) ⊓ E ⊔ E') - rk E' * rk C - exc E E' * count C fun s => K (l s)| ≤ ε * weightOf C

namespace HasNearCounts
variable (h : HasNearCounts ε E' E D K)
include h

theorem mono (o : ε ≤ ε') : HasNearCounts ε' E' E D K := fun σ _ l C => (h σ l C).trans (mul_le_mul_of_nonneg_right o (weightOf_nonneg C))
theorem comp (f : Λ' → Λ) : HasNearCounts ε E' E (D <| f ·) (K <| f ·) := fun σ _ _ => h σ _

theorem near (a : dist E' F' ≤ δ) (b : dist E F ≤ δ) (c : ∀ l, dist (D l) (G l) ≤ δ) : HasNearCounts (ε + 6 * δ) F' F G K := fun σ _ l C => by
  have z := dist_nonneg.trans a
  have k := Akin.of_dist (ε := δ + δ + δ) (K := (D · ⊓ E ⊔ E')) (K' := (G · ⊓ F ⊔ F')) fun l => by grw [dist_sup_sup, dist_inf_inf, a, b, c]
  have x : |(rk E' - rk F') * rk C| ≤ δ * weightOf C := by grw [abs_mul, abs_rk_sub_le, a, abs_of_nonneg (rk_nonneg C), rk_le_weightOf C]
  have y : |(exc E E' - exc F F') * count C fun s => K (l s)| ≤ (δ + δ) * weightOf C := by
    grw [abs_mul, abs_excess_sub_le₂, a, b, abs_of_nonneg (solCount_nonneg ..), solCount_le_rk, rk_le_weightOf C]
  have := h σ l C
  rw [abs_le] at *; constructor <;> linarith [k.le σ l C, k.ge σ l C]

theorem emb {Φ : Emb Ω Ω} (a : ∀ Z : Λ → Ω.Sub Unit, Alike (Φ <| Z ·) Z) : HasNearCounts ε (Φ E') (Φ E) (Φ <| D ·) K := fun σ _ l C => by
  have x := (a (D · ⊓ E ⊔ E')).le σ l C; have y := (a (D · ⊓ E ⊔ E')).ge σ l C
  simp only [zero_mul, add_zero, Hom.map_sup, Hom.map_inf] at x y
  rw [count, x.antisymm y, Φ.rk_eq, Φ.excess_hom_eq]; exact h σ l C

theorem akin (h' : HasNearCounts 0 E' E D K') (p : 0 < exc E E') (o : ε ≤ exc E E' * ε') : Akin ε' K' K := by
  constructor <;> intro σ _ l C <;> apply le_of_mul_le_mul_left _ p <;> linarith [abs_le.1 (h.mono o σ l C), abs_le.1 (h' σ l C)]

omit h in
protected theorem ulim {𝒰 : Ultrafilter ℕ} {E' E : ℕ → Ω.Sub Unit} {D K : ℕ → Λ → Ω.Sub Unit}
    (h : ∀ᶠ i in 𝒰, HasNearCounts (ε * exc (E i) (E' i)) (E' i) (E i) (D i) (K i)) :
    HasNearCounts (ε * exc (ulim 𝒰 E) (ulim 𝒰 E')) (ulim 𝒰 E') (ulim 𝒰 E) (fun l => ulim 𝒰 (D · l)) fun l => ulim 𝒰 (K · l) := fun σ _ l C => by
  obtain ⟨C, -, rfl⟩ := exists_ultralimit_eq C
  have e := tendsto_exc_ultralimit 𝒰 E E'
  simpa using le_of_tendsto_of_tendsto (((tendsto_solCount ..).sub ((tendsto_rk_ultralimit 𝒰 E').mul (tendsto_rk_ultralimit 𝒰 C))).sub (e.mul (tendsto_solCount ..))).abs
    ((e.const_mul ε).mul (tendsto_weightOf 𝒰 C)) (h.mono fun i h => h σ l (C i))

end HasNearCounts

theorem exists_emulated [Complete k] [IsRich k] (E' E : k.Sub Unit) [Finite Λ] (D : Λ → k.Sub Unit) : ∃ K : Λ → k.Sub Unit, 0 < exc E E' →
    ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding k Ω), HasNearCounts 0 (j E') (j E) (j <| D ·) (j <| K ·) := by
  by_cases p : 0 < exc E E'; swap; · exact ⟨D, (p · |>.elim)⟩
  obtain ⟨S, n, o', o, d⟩ := Site.exists_large ((eventually_on E').and ((eventually_on (E ⊔ E')).and (eventually_all.2 fun l => eventually_on (D l ⊓ E ⊔ E'))))
  obtain ⟨c, -⟩ := exists_cancel (lt_of_le_of_ne le_sup_right fun e => p.ne' (by rw [exc, ← e, sub_self])) n o' o Set.countable_empty
  refine ⟨fun l => c.down (D l ⊓ E ⊔ E'), fun _ Ω _ j σ _ l C => ?_⟩
  obtain ⟨C', off, -, e⟩ := exists_coeff_off (n.union c.countable) C
  have r : rk C = rk C' := by simpa [directSumSub_const₂, solCount_one (S := ∅)] using e (fun _ => ⊤) (by simp)
  let Z (s) := j (D (l s) ⊓ E ⊔ E')
  have lo : (j E').pow σ ≤ directSumSub₂ Z := (directSumSub_const₂ _).ge.trans (directSumSub_mono₂ (by simp [Z]))
  have hi : directSumSub₂ Z ≤ (j (E ⊔ E')).pow σ := (directSumSub_mono₂ fun _ => j.mono (sup_le_sup_right inf_le_right _)).trans (directSumSub_const₂ _).le
  have down : (directSumSub₂ fun s => j (c.down (D (l s) ⊓ E ⊔ E'))) = (c.map j).down (directSumSub₂ Z) := by
    ext; simp only [c.map_down, mem_directSumSub₂, Cancel.mem_down, sup_of_le_left lo]; simpa [Z] using forall_comm
  have a := e Z fun s => On.inl (j.on (d _))
  simp only [Z, Hom.map_sup, Hom.map_inf] at a
  rw [count, count, a, e _ fun s => j.on (c.on_down_of_subset (On.inl (d _)) (by simp) (by simp)), down, ← (c.map j).down_inf_off (by rwa [c.map_new]) lo,
    (c.map j).rk_down (Class.inf _ (Class.directSumSub_mem _ fun s => (c.map j).off_new (j.on (d _))) (On.mono off (by simp))), inf_of_le_left (inf_le_left.trans hi),
    rankExcess_eq_sub_inf (_ ⊓ C'), inf_right_comm, inf_of_le_right lo, inf_comm (Lin.Sub.pow ..), rk_inf_pow (On.indep_compl (On.inl (j.on o')) off).symm,
    j.excess_hom_eq, j.rk_eq, j.rk_eq, ← exc, mul_div_cancel₀ _ p.ne']
  simp [Z, r, mul_comm]

theorem exists_rel {R : Ω.Sub (Unit ⊕ Unit)} (i : Indep C R) {x} (m : x ∈ C) (h : ∀ s, ∃ y, R.Rel (fun _ => x s) y) :
    ∃ y ∈ C, ∀ s, R.Rel (fun _ => x s) fun _ => y s := by
  have : (fun p => x p.1) ∈ C.tens (R.map .fst) := mem_tens.2 ⟨fun _ => m, fun s => mem_map_fst.2 (h s)⟩
  rw [tens_map i] at this
  obtain ⟨z, k, e⟩ := Lin.Sub.mem_map.1 this
  refine ⟨_, (mem_tens.1 k).1 (.inr ()), fun s => ?_⟩
  rw [← show z (s, .inl ()) = x s by simpa using congrFun e (s, ())]; exact mem_iff_rel.1 ((mem_tens.1 k).2 s)

variable [DecidableEq J] {π : J → Ω.Map Unit Unit}

variable (π) in
def Between (X lo hi : Ω.Sub Unit) : Prop := ∀ j, (π j).image X ≤ hi ∧ lo ≤ (π j).image (X ⊓ Finset.inf {j}ᶜ fun i => (π i).ker)

theorem count_between {X lo hi : σ → Ω.Sub Unit} (e : E' = E ⊓ Finset.univ.inf fun j => (π j).ker) (l : ∀ s, X s ≤ E) (h : ∀ s, Between π (X s) (lo s) (hi s)) (C) :
    count C (X · ⊔ E') - rk E' * rk C ∈ Set.Icc (Fintype.card J * count C lo) (Fintype.card J * count C hi) := by
  let R (j : J) := ((π j).graph ⊓ (E ⊓ Finset.inf {j}ᶜ fun i => (π i).ker).comap .fst).relSymm
  obtain ⟨S, c, o, r, a⟩ := Site.exists_large ((eventually_on E').and ((eventually_all.2 fun j => (eventually_on (π j).graph).and (eventually_on (R j))).and
    (eventually_all.2 fun s => (eventually_on (X s ⊔ E')).and ((eventually_on (lo s)).and (eventually_on (hi s))))))
  obtain ⟨D, off, -, k⟩ := exists_coeff_off c C
  have n : rk C = rk D := by simpa [directSumSub_const₂, solCount_one (S := ∅)] using k (fun _ => ⊤) (by simp)
  obtain ⟨f, app⟩ : ∃ f : Ω.Map σ (J × σ), ∀ x, f x = fun p => π p.1 (fun _ => x p.2) () :=
    ⟨.tuple fun j => .comp (.ofMat (.pull (·, ()))) (((π j).right σ).comp (.ofMat (.pull Prod.fst))), by simp⟩
  have mem (x) : x ∈ E' ↔ x ∈ E ∧ ∀ j, π j x = 0 := by simp [e]
  have ker : directSumSub₂ (X · ⊔ E') ⊓ D ⊓ f.ker = D ⊓ E'.pow σ := by
    ext x; simp only [Lin.Sub.mem_inf, mem_directSumSub₂, mem_pow, show x ∈ f.ker ↔ ∀ s j, π j (fun _ => x s) = 0 by simpa [app, funext_iff, Unique.forall_iff] using forall_comm]
    exact ⟨fun h => ⟨h.1.2, fun s => (mem _).2 ⟨sup_le (l s) (e.trans_le inf_le_left) (h.1.1 s), h.2 s⟩⟩,
      fun h => ⟨⟨fun s => le_sup_right (a := X s) (h.2 s), h.1⟩, fun s => ((mem _).1 (h.2 s)).2⟩⟩
  have t := f.rk_exact (directSumSub₂ (X · ⊔ E') ⊓ D)
  rw [ker, rk_inf_pow (On.indep_compl o off).symm] at t
  rw [count, count, count, k _ (a · |>.1), k _ (a · |>.2.1), k _ (a · |>.2.2), n, ← t, mul_comm (rk D), add_sub_cancel_left, ← Nat.card_eq_fintype_card,
    ← rk_right, ← rk_right]
  refine ⟨rk_mono fun y m => ?_, rk_mono (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_right.2 fun j => ?_))⟩
  · have (j : J) : ∃ x ∈ directSumSub₂ (X · ⊔ E') ⊓ D, ∀ i s, π i (fun _ => x s) = if i = j then fun _ : Unit => y (j, s) else 0 := by
      choose z u v using fun s => Lin.Map.mem_image.1 ((h s j).2 (mem_directSumSub₂.1 (mem_right.1 m j).1 s))
      obtain ⟨x, d, b⟩ := exists_rel (On.indep_compl (r j).2 off).symm (mem_right.1 m j).2
        fun s => ⟨z s, rel_relSymm.2 (rel_inf.2 ⟨by simpa using v s, rel_comap_fst.2 ⟨l s (u s).1, (u s).2⟩⟩)⟩
      simp [R] at b u
      refine ⟨x, ⟨mem_directSumSub₂.2 fun s => Lin.Sub.mem_sup.2 ⟨_, (u s).1, _, (mem _).2 ⟨sub_mem (b s).2.1 (l s (u s).1), fun i => ?_⟩, add_sub_cancel ..⟩, d⟩,
        fun i s => by split; exacts [‹i = j› ▸ (b s).1, (b s).2.2 i ‹_›]⟩
      rw [map_sub, sub_eq_zero]
      obtain rfl | n := eq_or_ne i j
      exacts [(b s).1.trans (v s).symm, ((b s).2.2 i n).trans ((u s).2 i n).symm]
    choose x m e using this
    exact Lin.Map.mem_image.2 ⟨∑ j, x j, sum_mem fun j _ => m j, by rw [map_sum]; ext; simp [app, e, ite_apply]⟩
  obtain ⟨y, d, b⟩ := exists_rel (On.indep_compl (r j).1 off).symm m.2 (by simp)
  refine ⟨mem_directSumSub₂.2 fun s => ?_, by simp at b; simp only [app, b]; exact d⟩
  obtain ⟨u, p, v, q, e⟩ := Lin.Sub.mem_sup.1 (mem_directSumSub₂.1 m.1 s)
  exact (h s j).1 (Lin.Map.mem_image.2 ⟨u, p, by simp [app, ← e, ((mem v).1 q).2 j]⟩)

theorem hasNearCounts_of_between {lo hi T : Λ → Ω.Sub Unit} (e : E' = E ⊓ Finset.univ.inf fun j => (π j).ker) (h : ∀ l, Between π (D l ⊓ E) (lo l) (hi l))
    (a : ∀ l, exc (T l) (lo l) ≤ δ) (b : ∀ l, exc (hi l) (T l) ≤ δ) (c : ∀ (σ : Type) [Fintype σ] (l : σ → Λ) C, count C (T <| l ·) = ρ * count C (K <| l ·))
    (o : Λ) (d : E ≤ D o) (t : K o = ⊤) : HasNearCounts (2 * (Fintype.card J * δ)) E' E D K ∧ Fintype.card J * (ρ - δ) ≤ exc E E' := by
  have key (σ : Type) [Fintype σ] (l : σ → Λ) (C) :
      |count C (fun s => D (l s) ⊓ E ⊔ E') - rk E' * rk C - Fintype.card J * (ρ * count C (K <| l ·))| ≤ Fintype.card J * δ * weightOf C := by
    have := count_between e (fun _ => inf_le_right) (h <| l ·) C
    rw [← c, abs_le]; constructor <;> nlinarith [this.1, this.2, Below.of_excess_le a σ l C, Below.of_excess_le b σ l C, (Fintype.card J).cast_nonneg (α := ℝ)]
  have r : |exc E E' - Fintype.card J * ρ| ≤ Fintype.card J * δ := by simpa [exc, t, inf_of_le_right d] using key Unit (fun _ => o) ⊤
  refine ⟨fun σ _ l C => ?_, by linarith [abs_le.1 r]⟩
  have := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul r ((abs_of_nonneg (solCount_nonneg ..)).trans_le (count_le_weightOf C (K <| l ·))) (abs_nonneg _) ((abs_nonneg _).trans r)))
  rw [abs_le]; constructor <;> linarith [abs_le.1 (key σ l C)]

end Grand.Tangent
