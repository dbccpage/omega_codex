import Gln.GaussianModel.AllRanks.ShtukaField.Invariant
import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv Function

variable {k Ω Ω' : Lin} [Sited k] [Tensor Ω] [Tensor Ω'] {A B Λ Λ' ι σ α : Type} [Finite ι] [Fintype σ] [Fintype α] {ε ε' : ℝ} {K K' K'' : Λ → Ω.Sub Unit}

theorem solCount_one {S : Set Site} {C : Ω.Sub σ} {K : σ → Ω.Sub Unit} (o : ∀ s, On S (K s)) (c : On Sᶜ C) : solCount (fun _ => ()) C K = rk (directSumSub₂ K ⊓ C) :=
  Placed.solCount_eq ⟨by simpa using o, by simp⟩ c

theorem exists_coeff_off {S : Set Site} (c : S.Countable) (C : Ω.Sub σ) : ∃ C' : Ω.Sub σ, On Sᶜ C' ∧ weightOf C' = weightOf C ∧
    ∀ K : σ → Ω.Sub Unit, (∀ s, On S (K s)) → solCount (fun _ => ()) C K = rk (directSumSub₂ K ⊓ C') :=
  let ⟨g, o⟩ := exists_on_compl c C
  ⟨_, o, weightOf_map .., fun _ h => (solCount_perm_coeff ..).symm.trans (solCount_one h o)⟩

theorem eventually_indep_spread {A : Type*} (p : ι → A) (K : ι → Ω.Sub Unit) {κ : Type} [Finite κ] (X : Ω.Sub κ) : ∀ᶠ g in fresh A, Indep (spread p K g) X :=
  let ⟨_, c, o⟩ := exists_on X
  (eventually_placed c p K).mono fun _ h => (On.indep_compl o (Class.directSumSub_mem _ h.off)).symm

theorem solCount_one_mix (C : Ω.Sub σ) (Q : Partition Ω α) {K : α → σ → Ω.Sub Unit} (o : ∀ a s, Q.Off (K a s)) :
    solCount (fun _ => ()) C (fun s => Q.mix (K · s)) = ∑ a, rk (Q a) * solCount (fun _ => ()) C (K a) := by
  obtain ⟨S, c, q, h⟩ := Site.exists_large ((eventually_all.2 fun a => eventually_on (Q a)).and
    (eventually_all.2 fun a => eventually_all.2 fun s => eventually_on (K a s)))
  obtain ⟨C, off, -, e⟩ := exists_coeff_off c C
  simp only [e _ (h _), e _ fun s => Partition.In.mix q (h · s)]
  rw [← Q.rk_mix_inf (fun a => Class.directSumSub_mem _ (o a)) (Partition.In.off q off)]
  simp only [directSumSub₂, Q.mix_reindex, Q.mix_pi]

def Below (ε : ℝ) (K K' : Λ → Ω.Sub Unit) : Prop := ∀ (σ : Type) [Fintype σ] (l : σ → Λ) (C : Ω.Sub σ),
  solCount (fun _ => ()) C (fun s => K (l s)) ≤ solCount (fun _ => ()) C (fun s => K' (l s)) + ε * weightOf C

structure Alike (K K' : Λ → Ω.Sub Unit) : Prop where
  le : Below 0 K K'
  ge : Below 0 K' K

namespace Below

protected theorem refl (K : Λ → Ω.Sub Unit) : Below 0 K K := fun _ _ _ _ => by simp
protected theorem trans (h : Below ε K K') (h' : Below ε' K' K'') : Below (ε + ε') K K'' := fun σ _ l C => by linarith [h σ l C, h' σ l C]
theorem mono (h : Below ε K K') (o : ε ≤ ε') : Below ε' K K' := fun σ _ l C => by nlinarith [h σ l C, weightOf_nonneg C]
theorem comp (h : Below ε K K') (f : Λ' → Λ) : Below ε (fun l => K (f l)) fun l => K' (f l) := fun σ _ _ => h σ _

theorem of_excess_le (h : ∀ l, exc (K l) (K' l) ≤ ε) : Below ε K K' := fun σ _ l C => by
  obtain ⟨S, c, o⟩ := Site.exists_large (eventually_all.2 fun s => (eventually_on (K (l s))).and (eventually_on (K' (l s))))
  obtain ⟨D, off, w, e⟩ := exists_coeff_off c C
  have cut (K : σ → Ω.Sub Unit) : directSumSub₂ K ⊓ D = (directSumSub₂ fun s => K s ⊓ slotOf D s) ⊓ D := by rw [directSumSub_inf₂, inf_assoc, inf_of_le_right (le_directSum_components D)]
  rw [e _ (o · |>.1), e _ (o · |>.2), cut, cut fun s => K' (l s), ← w, weightOf, Finset.mul_sum]
  refine (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_inf_right_le ..).trans ((excess_directSumSub ..).trans_le (Finset.sum_le_sum fun s _ => ?_))))
  have d : On Sᶜ (slotOf D s) := Class.map _ off
  simpa using (excess_inf_pow₃ (On.indep_compl (o s).1 d) (On.indep_compl (o s).2 d)).trans_le (mul_le_mul_of_nonneg_right (h _) (rk_nonneg _))

theorem of_dist (h : ∀ l, dist (K l) (K' l) ≤ ε) : Below ε K K' := of_excess_le fun l => (excess_le_dist₂ ..).trans (h l)

theorem mix_left (Q : Partition Ω α) {K : α → Λ → Ω.Sub Unit} (o : ∀ a l, Q.Off (K a l)) (h : ∀ a, Below ε (K a) K') :
    Below ε (fun l => Q.mix (K · l)) K' := fun σ _ l C => (solCount_one_mix C Q fun a s => o a (l s)).trans_le (Q.mean_le fun a _ => h a σ l C)

theorem mix_right (Q : Partition Ω α) {K' : α → Λ → Ω.Sub Unit} (o : ∀ a l, Q.Off (K' a l)) (h : ∀ a, Below ε K (K' a)) :
    Below ε K fun l => Q.mix (K' · l) := fun σ _ l C =>
  sub_le_iff_le_add.1 ((Q.le_mean fun a _ => sub_le_iff_le_add.2 (h a σ l C)).trans (solCount_one_mix C Q fun a s => o a (l s)).ge)

theorem nonneg (h : Below ε K K') (l : Λ) : 0 ≤ ε := by
  by_contra! n
  obtain ⟨m, b⟩ := exists_nat_gt (1 / -ε)
  rw [div_lt_iff₀ (neg_pos.2 n)] at b
  set C : Ω.Sub (Fin m) := .map (.pull fun _ => ()) ⊤
  have (s : Fin m) : slotOf C s = ⊤ := by ext x; simp [slotOf, C]
  have w : weightOf C = m := by simp [weightOf, this]
  have := h (Fin m) (fun _ => l) C
  grw [← solCount_nonneg (K := fun _ => K l), solCount_le_rk, w, show rk C ≤ 1 from (rk_map_le ..).trans (rk_le_one _)] at this
  linarith

theorem of_finset (h : ∀ s : Finset Λ, ∀ δ > 0, Below (ε + δ) (fun l : s => K l) (K' ·)) : Below ε K K' := fun σ _ l C => by
  classical
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ ?_))
    (eventually_mem_nhdsWithin.mono fun δ p => h (.image l .univ) δ p σ (fun s => ⟨l s, by simp⟩) C)
  exacts [by fun_prop, by simp]

end Below

namespace Alike

protected theorem refl (K : Λ → Ω.Sub Unit) : Alike K K := ⟨.refl K, .refl K⟩
protected theorem symm (h : Alike K K') : Alike K' K := ⟨h.ge, h.le⟩
protected theorem trans (h : Alike K K') (h' : Alike K' K'') : Alike K K'' := ⟨by simpa using h.le.trans h'.le, by simpa using h'.ge.trans h.ge⟩
theorem comp (h : Alike K K') (f : Λ' → Λ) : Alike (fun l => K (f l)) fun l => K' (f l) := ⟨h.le.comp f, h.ge.comp f⟩

theorem of_eq (h : ∀ (σ : Type) [Fintype σ] (l : σ → Λ) (C : Ω.Sub σ),
    solCount (fun _ => ()) C (fun s => K (l s)) = solCount (fun _ => ()) C fun s => K' (l s)) : Alike K K' := by
  constructor <;> intro σ _ l C <;> simp [h]

protected theorem perm (g : Perm Site) (K : Λ → Ω.Sub Unit) : Alike (fun l => perm g (K l)) K := of_eq fun _ _ _ _ => solCount_perm _ _ _ fun _ => g

protected theorem turn {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (K : Λ → Ω.Sub Unit) : Alike (fun l => turn Θ (K l)) K := of_eq fun σ _ l C => by
  obtain ⟨S, c, t, o⟩ := Site.exists_large ((eventually_on Θ).and (eventually_all.2 fun s => (eventually_on (K (l s))).and (eventually_on (turn Θ (K (l s))))))
  obtain ⟨D, off, -, e⟩ := exists_coeff_off c C
  rw [e _ (o · |>.1), e _ (o · |>.2), ← (turnEmb p).rk_eq ((directSumSub₂ fun s => K (l s)) ⊓ D), Hom.map_inf, turnEmb_of_indep p (On.indep_compl t off).symm, map_directSumSub]
  simp only [turnEmb_apply]

theorem image {θ : Ω.Map Unit Unit} (b : Bijective θ) (K : Λ → Ω.Sub Unit) : Alike (fun l => θ.image (K l)) K := by
  have p : IsPacking θ.graph := by
    refine ⟨⟨⊤, by simp⟩, top_unique fun y _ => mem_map_snd.2 (by simpa using b.2 y), ?_, ?_⟩ <;> refine bot_unique fun x m => ?_
    all_goals
      have a : θ (fun i => x (.inl i)) = fun i => x (.inr i) := by simpa using mem_iff_rel.1 m.1
      have z := (Lin.Sub.mem_inf.1 m).2
      simp only [Lin.Sub.mem_comap, Mat.pull_app, Lin.Sub.mem_bot] at z ⊢
    exacts [funext (Sum.rec (congrFun z) (congrFun (a.symm.trans (by rw [z]; exact map_zero θ)))),
      funext (Sum.rec (congrFun (b.1 (a.trans (z.trans (map_zero θ).symm)))) (congrFun z))]
  convert Alike.turn p K with l
  ext y; rw [mem_turn, Lin.Map.mem_image]
  exact exists_congr fun x => and_congr_right' (Iff.trans (b := θ.graph.Rel x y) (by simp) ⟨fun h _ => h, fun h => h ()⟩)

theorem of_near (h : ∀ s : Finset Λ, ∀ ε > 0, ∃ K₁ K₂ : s → Ω.Sub Unit, Alike K₁ (K ·) ∧ Alike K₂ (K' ·) ∧ ∀ l, dist (K₁ l) (K₂ l) ≤ ε) : Alike K K' := by
  constructor <;> refine .of_finset fun s ε p => ?_ <;> obtain ⟨K₁, K₂, a, b, d⟩ := h s ε p
  · simpa using (a.ge.trans (.of_dist d)).trans b.le
  · simpa using (b.ge.trans (.of_dist fun l => (dist_comm ..).trans_le (d l))).trans a.le

theorem mix (Q : Partition Ω α) {K : α → Λ → Ω.Sub Unit} (o : ∀ a l, Q.Off (K a l)) (h : ∀ a, Alike (K a) K') : Alike (fun l => Q.mix (K · l)) K' :=
  ⟨.mix_left Q o (h · |>.le), .mix_right Q o (h · |>.ge)⟩

end Alike

structure Akin (ε : ℝ) (K K' : Λ → Ω.Sub Unit) : Prop where
  le : Below ε K K'
  ge : Below ε K' K

namespace Akin

protected theorem symm (h : Akin ε K K') : Akin ε K' K := ⟨h.ge, h.le⟩
protected theorem trans (h : Akin ε K K') (h' : Akin ε' K' K'') : Akin (ε + ε') K K'' := ⟨h.le.trans h'.le, add_comm ε' ε ▸ h'.ge.trans h.ge⟩
theorem mono (h : Akin ε K K') (o : ε ≤ ε') : Akin ε' K K' := ⟨h.le.mono o, h.ge.mono o⟩
theorem comp (h : Akin ε K K') (f : Λ' → Λ) : Akin ε (fun l => K (f l)) fun l => K' (f l) := ⟨h.le.comp f, h.ge.comp f⟩
theorem of_dist (h : ∀ l, dist (K l) (K' l) ≤ ε) : Akin ε K K' := ⟨.of_dist h, .of_dist fun l => (dist_comm ..).trans_le (h l)⟩
theorem _root_.Grand.Alike.akin (h : Alike K K') : Akin 0 K K' := ⟨h.le, h.ge⟩
theorem trans_alike (h : Akin ε K K') (h' : Alike K' K'') : Akin ε K K'' := by simpa using h.trans h'.akin
theorem _root_.Grand.Alike.trans_akin (h : Alike K K') (h' : Akin ε K' K'') : Akin ε K K'' := by simpa using h.akin.trans h'

end Akin

theorem exists_one_frame [Finite A] [DecidableEq A] (p : σ → A) (C : Ω.Sub σ) (K : σ → Ω.Sub Unit) (a : A) : ∃ (D : Ω.Sub {s // p s = a}) (c : ℝ),
    (∀ s, slotOf D s ≤ slotOf C s) ∧ ∀ K' : σ → Ω.Sub Unit, (∀ s, p s ≠ a → K' s = K s) → solCount p C K' = c + solCount (fun _ => ()) D (K' ·) := by
  obtain ⟨S, c, o⟩ := exists_on C
  obtain ⟨g, h⟩ := (eventually_placed c p K).exists
  obtain ⟨R, r, l, u⟩ := Site.exists_large ((Site.eventually_subset c).and (eventually_all.2 fun s => eventually_on (perm (g (p s)) (K s))))
  let D := C ⊓ directSumSub₂ fun s => if p s = a then ⊤ else perm (g (p s)) (K s)
  let f : Mat σ {s // p s = a} := .pull (↑)
  have d : On R D := Class.inf _ (On.mono o l) (Class.directSumSub_mem _ fun s => by split; exacts [Class.top _, u s])
  refine ⟨D.map f, rk (D ⊓ ker f), fun s => ?_, fun K' e => ?_⟩
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨x, m.1, by simp [f]⟩
  obtain ⟨π, off, -⟩ := (eventually_placed r (fun _ => ()) K').exists
  have q : Placed S p fun s => perm (update g a (π ()) (p s)) (K' s) := by
    refine ⟨fun s => ?_, fun {s t} n => ?_⟩ <;> by_cases x : p s = a
    · simpa [x] using On.mono (off s) (Set.compl_subset_compl.2 l)
    · simpa [x, e s x] using h.off s
    · have y : p t ≠ a := x ▸ n.symm
      simpa [x, y, e t y] using (On.indep_compl (u t) (off s)).symm
    by_cases y : p t = a
    · simpa [x, y, e s x] using On.indep_compl (u s) (off t)
    · simpa [x, y, e s x, e t y] using h.indep n
  rw [← solCount_perm _ _ _ (update g a (π ())), q.solCount_eq o, ← solCount_perm _ _ _ π,
    solCount_one (fun s : {s // p s = a} => off s) (by simpa using Class.map _ d), inf_comm _ (D.map f), ← map_inf_comap, ← rk_exact f]
  have : (directSumSub₂ fun s => perm (update g a (π ()) (p s)) (K' s)) ⊓ C = D ⊓ (directSumSub₂ fun s : {s // p s = a} => perm (π ()) (K' s)).comap f := by
    ext x; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, mem_directSumSub₂, D, f, Mat.pull_app, Subtype.forall, and_assoc, ← forall_and]
    refine and_comm.trans (and_congr_right' (forall_congr' fun s => ?_))
    by_cases x : p s = a <;> simp [x, e]
  rw [this, inf_assoc, inf_of_le_right (Lin.Sub.comap_mono f bot_le)]

theorem solCount_le_of_below [Finite A] (p : σ → A) (C : Ω.Sub σ) {K K' : σ → Ω.Sub Unit}
    (h : ∀ a, Below ε (fun s : {s // p s = a} => K s) (K' ·)) : solCount p C K ≤ solCount p C K' + ε * weightOf C := by
  classical
  have (F : Finset A) : solCount p C K ≤ solCount p C (fun s => if p s ∈ F then K' s else K s) + ∑ a ∈ F, ∑ s : {s // p s = a}, ε * rk (slotOf C s) := by
    induction F using Finset.induction with
    | empty => simp
    | insert a F n ih =>
      obtain ⟨D, c, l, e⟩ := exists_one_frame p C (fun s => if p s ∈ F then K' s else K s) a
      have x (s : {s // p s = a}) : p s = a := s.2
      have b := h a _ id D
      have : ε * weightOf D ≤ ∑ s : {s // p s = a}, ε * rk (slotOf C s) := by
        rw [weightOf, Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (rk_mono (l s)) ((h a).nonneg s)
      rw [e _ fun _ _ => rfl] at ih
      rw [e (fun s => if p s ∈ insert a F then K' s else K s) fun s x => by simp [x], Finset.sum_insert n]
      simp only [x, n, Finset.mem_insert_self, ite_true, ite_false, id] at ih b ⊢; linarith
  cases nonempty_fintype A
  simpa [Fintype.sum_fiberwise p fun s => ε * rk (slotOf C s), weightOf, Finset.mul_sum] using this .univ

open Classical in
theorem solCount_mix [Fintype A] (p : σ → A) (C : Ω.Sub σ) (Q : Partition Ω α) {K : α → σ → Ω.Sub Unit} (o : ∀ a s, Q.Off (K a s)) :
    solCount p C (fun s => Q.mix (K · s)) = ∑ c : A → α, (∏ a, rk (Q (c a))) * solCount p C fun s => K (c (p s)) s := by
  let Φ (F : Finset A) (c : A → α) := solCount p C fun s => if p s ∈ F then Q.mix (K · s) else K (c (p s)) s
  have (F : Finset A) : ∑ c : A → α, (∏ a, rk (Q (c a))) * Φ F c = ∑ c : A → α, (∏ a, rk (Q (c a))) * Φ ∅ c := by
    induction F using Finset.induction with
    | empty => rfl
    | insert a F n ih =>
      have (c : A → α) : Φ (insert a F) c = ∑ i, rk (Q i) * Φ F (update c a i) := by
        obtain ⟨D, r, -, e⟩ := exists_one_frame p C (fun s => if p s ∈ F then Q.mix (K · s) else K (c (p s)) s) a
        have x (s : {s // p s = a}) : p s = a := s.2
        have b (i) : Φ F (update c a i) = r + solCount (fun _ => ()) D (K i ·) := (e _ fun s x => by simp [x]).trans (by simp [x, n])
        refine (e _ fun s x => by simp [x]).trans ?_
        simp [x, b, mul_add, Finset.sum_add_distrib, solCount_one_mix D Q fun i s => o i s]
      simp only [← ih, this, Finset.mul_sum]
      conv_rhs => enter [2, c]; rw [← Q.mean_const (_ * _)]
      simp only [← Fintype.sum_prod_type']
      refine Fintype.sum_bijective (fun q => (update q.1 a q.2, q.1 a)) (Involutive.bijective fun _ => by simp) _ _ fun q => ?_
      have : ∏ b ∈ {a}ᶜ, rk (Q (update q.1 a q.2 b)) = ∏ b ∈ {a}ᶜ, rk (Q (q.1 b)) := Finset.prod_congr rfl (by simp +contextual)
      simp only [Fintype.prod_eq_mul_prod_compl a, this, update_self]; ring
  simpa [Φ, ← Finset.sum_mul, ← Fintype.prod_sum fun (_ : A) i => rk (Q i)] using this .univ

variable (j : SitedFieldEmbedding k Ω) {T T' : B → Λ → Ω.Sub Unit}

theorem RankTest.value_le_of_below (t : RankTest k B Λ) (h : ∀ a, Below ε (fun s => T (t.kind a) (t.label s)) fun s => T' (t.kind a) (t.label s)) :
    t.value j T ≤ t.value j T' + ε * t.weight := by
  rw [weight, ← weightOf_map j.toEmb]
  refine solCount_le_of_below _ _ fun a => ?_
  have x (s : {s // t.frame s = a}) : t.frame s = a := s.2
  simpa only [Layout.kernels, x] using (h a).comp Subtype.val

theorem RankTest.abs_value_sub_le (t : RankTest k B Λ) (h : ∀ a, Akin ε (fun s => T (t.kind a) (t.label s)) fun s => T' (t.kind a) (t.label s)) :
    |t.value j T - t.value j T'| ≤ ε * t.weight :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (t.value_le_of_below j (h · |>.le)), sub_le_iff_le_add'.2 (t.value_le_of_below j (h · |>.ge))⟩

theorem SameCounts.of_alike (h : ∀ b, Alike (T b) (T' b)) : SameCounts j T j T' := fun t =>
  le_antisymm (by simpa using t.value_le_of_below j fun _ => (h _).ge.comp _) (by simpa using t.value_le_of_below j fun _ => (h _).le.comp _)

theorem Formula.gap_const_eq_apart (e : Formula k B Λ ι) (T : B → Λ → Ω.Sub Unit) (C : k.Sub ι) : e.gap j T (j C) = (const C).apart e j T :=
  le_antisymm (by simpa using (const C).gap_le_apart e j T (j C)) (by simpa using (const C).apart_le_gap e j T (j C))

@[reducible] def Formula.push (e : Formula k B Λ ι) : Formula Ω B Λ ι := ⟨e.toLayout, j e.rel⟩

theorem Formula.gap_eq_apart (e : Formula k B Λ ι) (T : B → Λ → Ω.Sub Unit) (X : Ω.Sub ι) : e.gap j T X = (const X).apart (e.push j) (.id Ω) T :=
  (e.push j).gap_const_eq_apart (.id Ω) T X

theorem Formula.gap_eq_of_alike (e : Formula k B Λ ι) (h : ∀ b, Alike (T b) (T' b)) (X : Ω.Sub ι) : e.gap j T X = e.gap j T' X := by
  rw [gap_eq_apart, gap_eq_apart, (SameCounts.of_alike _ h).apart]

theorem Formula.abs_gap_sub_le (e : Formula k B Λ ι) (z : 0 ≤ ε) (h : ∀ a, Akin ε (fun s => T (e.kind a) (e.label s)) fun s => T' (e.kind a) (e.label s))
    (X : Ω.Sub ι) : |e.gap j T X - e.gap j T' X| ≤ 6 * ε * e.weight := by
  let f (R : Ω.Sub (e.Slots ⊕ ι)) : Formula Ω B Λ ι := ⟨e.toLayout, R⟩
  have gap (T) : e.gap j T X = rk X + (f (j e.rel)).rank (.id Ω) T - 2 * (f (j e.rel ⊓ X.comap .snd)).rank (.id Ω) T := by
    obtain ⟨g, a, b, c⟩ := ((e.eventually_gap j T X).and (((f (j e.rel)).eventually_rank (.id Ω) T).and
      ((f (j e.rel ⊓ X.comap .snd)).eventually_rank (.id Ω) T))).exists
    have : (f (j e.rel ⊓ X.comap .snd)).eval (.id Ω) T g = X ⊓ e.eval j T g := by ext; simp [eval, f]; grind
    rw [← a, ← b, ← c, this, rk_inf_eq_dist, show (f (j e.rel)).eval (.id Ω) T g = e.eval j T g from rfl]; ring
  have count (C : Ω.Sub e.Slots) (l : C ≤ (j e.rel).map .fst) := ((⟨e.toLayout, C⟩ : RankTest Ω B Λ).abs_value_sub_le (.id Ω) h).trans
    (mul_le_mul_of_nonneg_left ((weightOf_mono l).trans_eq (show _ = e.weight by rw [← Hom.map_map, weightOf_map]; rfl)) z)
  have rank (R) (l : R ≤ j e.rel) : |(f R).rank (.id Ω) T - (f R).rank (.id Ω) T'| ≤ 2 * (ε * e.weight) := by
    have a := count _ (Lin.Sub.map_mono _ l)
    have b := count (R.comap .inl) (by rw [← relPreimage_bot, ← relPreimage_top]; exact relPreimage_mono l bot_le)
    rw [abs_le] at a b ⊢; simp only [Formula.rank, f]; constructor <;> linarith
  have a := rank _ le_rfl
  have b := rank (_ ⊓ X.comap .snd) inf_le_left
  rw [abs_le] at a b ⊢; rw [gap, gap]; constructor <;> linarith

theorem invariants_eq_of_alike (h : ∀ b, Alike (T b) (T' b)) : invariants j T = invariants j T' := by
  ext; simp only [invariants_iff, Formula.gap_eq_of_alike j _ h]

theorem invariants_of_closed {A : Type*} {S : Set Site} (c : S.Countable) (kind : A → B) (g : A → Perm Site) {X : Ω.Sub ι} (x : On S X)
    (off : ∀ a l, On Sᶜ (perm (g a) (T (kind a) l))) (indep : ∀ a b l m, a ≠ b → Indep (perm (g a) (T (kind a) l)) (perm (g b) (T (kind b) m)))
    (h : ∀ P : Class Ω, P.Closed → (∀ {ι : Type} [Finite ι] (C : k.Sub ι), On S C → P (j C)) → (∀ a l, P (perm (g a) (T (kind a) l))) → P X) :
    invariants j T X := fun ε p => by
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 (h (((On S).image j.toHom).span fun q : A × Λ => perm (g q.1) (T (kind q.1) q.2)) (Class.closed_span _ _)
    (fun C o => Class.le_span _ _ ⟨C, o, rfl⟩) fun a l => Class.span_self _ (fun q : A × Λ => perm (g q.1) (T (kind q.1) q.2)) (a, l)) ε p
  obtain ⟨m, f, _, ⟨R, r, rfl⟩, rfl⟩ := Class.adjoin_iff_pi.1 y
  let u := Setoid.kerLift fun i => (f i).1
  have := Fintype.ofFinite (Quotient (Setoid.ker fun i => (f i).1))
  let e : Formula k B Λ ι := ⟨⟨Fin m × Unit, _, fun s => ⟦s.1⟧, fun a => kind (u a), fun s => (f s.1).2⟩, R⟩
  refine ⟨e, (Formula.gap_eq_of_placed (g := fun a => g (u a)) ⟨fun _ => off .., fun n => indep _ _ _ _ ((Setoid.kerLift_injective _).ne n)⟩ c x r).trans_lt ?_⟩
  have : e.input T (fun a => g (u a)) = .pi fun i => perm (g (f i).1) (T (kind (f i).1) (f i).2) :=
    Lin.Sub.ext fun z => mem_directSumSub₂.trans (Iff.trans ⟨fun h a => h (a, ()), fun h s => h s.1⟩ mem_pi.symm)
  rwa [Formula.eval, this]

theorem swaps_invariants [Complete k] [IsRich k] (T : B → Λ → Ω.Sub Unit) : j.range.Swaps (invariants j T) := by
  intro π R c f ι _ X x ε p
  obtain ⟨e, a⟩ := x (ε / 3) (by positivity)
  obtain ⟨Θ, -, o, q, d⟩ := IsRich.out.swaps π R c f (X := e.rel) trivial (ε / 3) (by positivity)
  have q' : IsPacking (j Θ) := q.hom j.toHom
  obtain ⟨g, i, b, b'⟩ := ((eventually_indep_spread e.frame (e.kernels T) (j Θ)).and
    ((e.eventually_gap j T X).and ((e.move π).eventually_gap j T (perm π X)))).exists
  rw [← (turnEmb q').dist_eq, Formula.eval, Hom.map_relImage, turnEmb_of_indep q' i, turnEmb_apply, turnEmb_apply, ← map_turn j.toHom] at b
  rw [e.gap_move, dist_comm] at b'
  refine ⟨j Θ, j.range_self _, j.on o, q', (dist_triangle4 _ _ _ _).trans_lt ((add_le_add_three b.le (dist_relImage ..) b'.le).trans_lt ?_)⟩
  simp only [Emb.dist_eq, dist_self]; linarith

section Point
variable {j} {j' : SitedFieldEmbedding k Ω'} {y : Point Ω Ω'} (o : y.Over j j')
include o

theorem RankTest.value_le_point (t : RankTest k B Λ) (T : B → Λ → Ω.Sub Unit) : t.value j T ≤ t.value j' fun b l => y (T b l) := by
  obtain ⟨g, a, b⟩ := ((t.eventually_value j T).and (t.eventually_value j' fun b l => y (T b l))).exists
  rw [← a, ← b, ← y.rk_eq]
  exact rk_mono ((y.inf_le ..).trans (by simp [spread, o.eq]))

theorem SameCounts.point_eval (h : SameCounts j T j' fun b l => y (T b l)) (e : Formula k B Λ ι) :
    ∀ᶠ g in fresh e.Frames, y (e.eval j T g) = e.eval j' (fun b l => y (T b l)) g := by
  filter_upwards [e.domain.eventually_value j T, e.domain.eventually_value j' fun b l => y (T b l), e.eventually_rank j T,
    e.eventually_rank j' fun b l => y (T b l)] with g a b c d
  have s : y (e.input T g ⊓ j (e.rel.map .fst)) = e.input (fun b l => y (T b l)) g ⊓ j' (e.rel.map .fst) :=
    eq_of_le_of_rk_le ((y.inf_le ..).trans (by rw [o.eq]; simp [spread])) (by rw [y.rk_eq]; exact (b.trans ((h _).trans a.symm)).le)
  have r {Ω : Lin} (R : Ω.Sub (e.Slots ⊕ ι)) (Z) : R.relImage (Z ⊓ R.map .fst) = R.relImage Z := by
    ext; simp only [mem_relImage, Lin.Sub.mem_inf, mem_map_fst]; grind
  have := Reduction.Keeps.relImage_le (φ := y.toSpec) (R := j e.rel) (X := e.input T g ⊓ j (e.rel.map .fst))
    (by rw [Reduction.Keeps, o.eq, ← Hom.map_map, ← Hom.map_map, Emb.rk_eq, Emb.rk_eq]) (by simp)
  rw [s, o.eq, Hom.map_map, Hom.map_map, r, r] at this
  exact (eq_of_le_of_rk_le this (by rw [y.rk_eq]; exact (d.trans ((h.rank e).trans c.symm)).ge)).symm

theorem SameCounts.gap_point (h : SameCounts j T j' fun b l => y (T b l)) (e : Formula k B Λ ι) (X : Ω.Sub ι) :
    e.gap j' (fun b l => y (T b l)) (y X) ≤ e.gap j T X := by
  obtain ⟨g, a, b, c⟩ := ((e.eventually_gap j T X).and ((e.eventually_gap j' (fun b l => y (T b l)) (y X)).and (h.point_eval o e))).exists
  rw [← a, ← b, ← c]; exact y.dist_le ..

end Point

section Ultra
variable {I : Type} [Countable I] (𝒰 : Ultrafilter I) {E : I → Lin} [∀ i, Tensor (E i)] (j : ∀ i, SitedFieldEmbedding k (E i)) (T : ∀ i, B → Λ → (E i).Sub Unit)

theorem RankTest.tendsto_value (t : RankTest k B Λ) :
    Tendsto (fun i => t.value (j i) (T i)) 𝒰 (𝓝 (t.value (.ulim 𝒰 j) fun b l => ulim 𝒰 (T · b l))) := by
  obtain ⟨g, a, b⟩ := ((eventually_countable_forall.2 fun i => t.eventually_value (j i) (T i)).and
    (t.eventually_value (.ulim 𝒰 j) fun b l => ulim 𝒰 (T · b l))).exists
  simpa [← a, ← b, spread, directSumSub₂, Layout.input] using tendsto_rk_ultralimit 𝒰 fun i => t.input (T i) g ⊓ j i t.coeff

theorem Formula.ultralimit_eval (e : Formula k B Λ ι) (g) :
    ulim 𝒰 (fun i => e.eval (j i) (T i) g) = e.eval (.ulim 𝒰 j) (fun b l => ulim 𝒰 (T · b l)) g := by
  simp [eval, spread, directSumSub₂, Layout.input, relImage]

theorem Formula.tendsto_gap (e : Formula k B Λ ι) (X : ∀ i, (E i).Sub ι) :
    Tendsto (fun i => e.gap (j i) (T i) (X i)) 𝒰 (𝓝 (e.gap (.ulim 𝒰 j) (fun b l => ulim 𝒰 (T · b l)) (ulim 𝒰 X))) := by
  obtain ⟨g, a, b⟩ := ((eventually_countable_forall.2 fun i => e.eventually_gap (j i) (T i) (X i)).and
    (e.eventually_gap (.ulim 𝒰 j) (fun b l => ulim 𝒰 (T · b l)) (ulim 𝒰 X))).exists
  simpa only [← a, ← b, ultralimit_eval] using tendsto_dist_ultralimit 𝒰 X fun i => e.eval (j i) (T i) g

theorem tendsto_solCount [Countable A] (p : σ → A) (C : ∀ i, (E i).Sub σ) (K : ∀ i, σ → (E i).Sub Unit) :
    Tendsto (fun i => solCount p (C i) (K i)) 𝒰 (𝓝 (solCount p (ulim 𝒰 C) fun s => ulim 𝒰 (K · s))) := by
  obtain ⟨g, a, b⟩ := ((eventually_countable_forall.2 fun i => eventually_solCount p (C i) (K i)).and (eventually_solCount p (ulim 𝒰 C) fun s => ulim 𝒰 (K · s))).exists
  simpa [← a, ← b, spread, directSumSub₂] using tendsto_rk_ultralimit 𝒰 fun i => spread p (K i) g ⊓ C i

theorem tendsto_weightOf (C : ∀ i, (E i).Sub σ) : Tendsto (fun i => weightOf (C i)) 𝒰 (𝓝 (weightOf (ulim 𝒰 C))) :=
  tendsto_finsetSum _ fun s _ => by simpa [slotOf] using tendsto_rk_ultralimit 𝒰 fun i => slotOf (C i) s

variable {𝒰} {K K' : ∀ i, Λ → (E i).Sub Unit}

protected theorem Below.ulim (h : ∀ᶠ i in 𝒰, Below ε (K i) (K' i)) : Below ε (fun l => ulim 𝒰 (K · l)) fun l => ulim 𝒰 (K' · l) := fun σ _ l C => by
  obtain ⟨C, -, rfl⟩ := exists_ultralimit_eq C
  exact le_of_tendsto_of_tendsto (tendsto_solCount ..) ((tendsto_solCount ..).add ((tendsto_weightOf 𝒰 C).const_mul ε)) (h.mono fun i h => h σ l (C i))

protected theorem Akin.ulim (h : ∀ᶠ i in 𝒰, Akin ε (K i) (K' i)) : Akin ε (fun l => ulim 𝒰 (K · l)) fun l => ulim 𝒰 (K' · l) :=
  ⟨.ulim (h.mono fun _ => le), .ulim (h.mono fun _ => ge)⟩

protected theorem Alike.ulim (h : ∀ᶠ i in 𝒰, Alike (K i) (K' i)) : Alike (fun l => ulim 𝒰 (K · l)) fun l => ulim 𝒰 (K' · l) :=
  ⟨.ulim (h.mono fun _ => le), .ulim (h.mono fun _ => ge)⟩

end Ultra

end Grand
