import Gln.GaussianModel.AllRanks.CountingFunctions.StableHullConsequences
import Gln.GaussianModel.AllRanks.CountingFunctions.Entropy
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω}

structure RawMeter (k : SubField Ω) (μ : ℝ → Ω.Sub Unit → Ω.Sub Unit → ℝ) : Prop where
  mem {Λ N} (A) : 0 ≤ Λ → k N → μ Λ N A ∈ Set.Icc 0 (Λ * exc N A)
  le {Λ N N'} (A A') : 0 ≤ Λ → k N → k N' → μ Λ N A ≤ μ Λ N' A' + Λ * exc N N' + Λ * exc (N ⊓ A') A
  submodular {Λ N N'} (A) : 0 ≤ Λ → k N → k N' → μ Λ (N ⊔ N') A + μ Λ (N ⊓ N') A ≤ μ Λ N A + μ Λ N' A
  petridis {a b : ℝ} {N A B Y : Ω.Sub Unit} {U U' : Set Site} : 0 < a → 0 ≤ b → k N → k Y → U.Countable → U'.Countable → Disjoint U U' →
    On U N → On U A → On U' B → exc N A * μ b ⊤ B ≤ b * exc (Y ⊓ N) (A ⊔ B) + μ a N A - μ a (Y ⊓ N) A + b * exc ⊤ B * (μ a N A / a)

variable [Complete Ω]

theorem raw_mul_le_add_rankExcess_source {S : Sys Ω} {N N' : Ω.Sub Unit} {Λ : ℝ} (r : k.Rich) (n : k N) (n' : k N') (s : k S.source) (l : 0 ≤ Λ) (A : Ω.Sub Unit) :
    (sys N A * S).raw k Λ ≤ (sys N' A * S).raw k Λ + Λ * (exc N N' * S.rank) := by
  obtain ⟨C, c, i⟩ := r.exists_isCompl (le_baseConstants_of_swaps r.swaps (k.inf n n'))
  have e : N ⊓ N' ⊔ C ⊓ N = N := by rw [← sup_inf_assoc_of_le _ inf_le_left, i.sup_eq_top, top_inf_eq]
  have small : exc (C ⊓ N) A ≤ exc N N' := by
    have := rk_sup_add_inf (N ⊓ N') (C ⊓ N)
    rw [e, (i.disjoint.mono_right inf_le_left).eq_bot, rk_bot] at this
    linarith [excess_le_rk₂ (C ⊓ N) A, excess_eq_rank_sub_rank_inf₂ N N']
  refine (Sys.unnormalizedHull_mul_mono l (e.ge.trans (sup_le_sup_right inf_le_right _)) le_rfl S).trans ?_
  obtain ⟨P, B, U, o, oc, a, -, p, b, rfl⟩ := S.exists_apart₄ N' (C ⊓ N) A A
  rw [sys_mul ((On U).sup o oc) a p b, sys_mul o a p b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, sup_inf_of_on o oc p]
  have := exc_nonneg P B
  grw [unnormalisedHull_sup_le l, unnormalisedHull_le_mul (k.inf (k.inf c n) (Sys.source_mem_sys.1 s)) l, excess_inf_sup_of_on_compl₂ oc a p b, small]

theorem RawMeter.single {S : Sys Ω} {κ : ℝ} (r : k.Rich) (s : S.Over k ⊤) (p : 0 < κ) :
    RawMeter k fun Λ N A => (sys N A * S).raw k (Λ * κ) / S.rank / κ := by
  have := s.pos
  refine ⟨fun {Λ N} A l n => ?_, fun {Λ N N'} A A' l n n' => ?_, fun {Λ N N'} A l n n' => ?_, fun {a b N A B Y U U'} a0 b0 n y c c' d on oa ob => ?_⟩
  · have z := mul_nonneg l p.le
    have := Sys.unnormalised_nonneg (X := sys N A * S) (k := k) z
    have h := Sys.raw_le_mul_rank (Sys.source_mem_mul (X := sys N A) (Sys.source_mem_sys.2 n) s.source) z
    rw [Sys.rank_mul, Sys.rank_sys] at h
    exact ⟨by positivity, by rw [div_div, div_le_iff₀ (by positivity)]; linarith⟩
  · have z := mul_nonneg l p.le
    field_simp
    linear_combination Sys.mul_le_add_inf n s.source z A A' + raw_mul_le_add_rankExcess_source r n n' s.source z A'
  · simp only [← add_div]; gcongr ?_ / _ / _
    obtain ⟨P, D, U, o, o', a, -, op, od, rfl⟩ := S.exists_apart₄ N N' A A
    rw [sys_mul ((On U).sup o o') a op od, sys_mul ((On U).inf o o') a op od, sys_mul o a op od, sys_mul o' a op od, sup_inf_of_on o o' op, inf_inf_distrib_right]
    simpa only [Sys.raw_sys_eq_unnormalisedHull, sup_idem, inf_idem] using unnormalisedHull_submodular (k := k) (mul_nonneg l p.le) (N ⊓ P) (A ⊔ D) (N' ⊓ P) (A ⊔ D)
  have za := (mul_pos a0 p).le
  have zb := mul_nonneg b0 p.le
  have h₁ := Sys.unnormalizedHull_le_mul (X := sys ⊤ B * S) (Y := sys N A) r (Sys.source_mem_mul (Sys.source_mem_sys.2 k.top) s.source) (Sys.source_mem_sys.2 n) zb
  rw [mul_comm _ (sys N A), ← mul_assoc, sys_mul_of_disjoint d on oa (On U').top ob, inf_top_eq, Sys.rank_sys] at h₁
  suffices (sys N (A ⊔ B) * S).raw k (b * κ) ≤ b * κ * exc (Y ⊓ N) (A ⊔ B) * S.rank + (sys N A * S).raw k (a * κ) - (sys (Y ⊓ N) A * S).raw k (a * κ) +
      b * κ * exc ⊤ B * ((sys N A * S).raw k (a * κ) / (a * κ)) by
    rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (exc N A)]
    refine (h₁.trans this).trans_eq ?_
    generalize (sys N A * S).raw k (a * κ) = x, (sys (Y ⊓ N) A * S).raw k (a * κ) = x'
    field_simp
  obtain ⟨V, cv, oy, -⟩ := Sys.exists_sites (Y ⊓ N) N
  obtain ⟨P, D, T, -, dt, op, od, rfl⟩ := S.exists_off ((c.union c').union cv)
  have oab : On (U ∪ U' ∪ V) (A ⊔ B) := On.inl (Class.sup _ (On.inl oa) (On.inr ob))
  have kp := (Sys.over_sys.1 s).1
  rw [sys_mul_of_disjoint dt (On.inl (On.inl on)) oab op od, sys_mul_of_disjoint dt (On.inl (On.inl on)) (On.inl (On.inl oa)) op od,
    sys_mul_of_disjoint dt (On.inr oy) (On.inl (On.inl oa)) op od]
  simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys]
  have ok : On (U ∪ T) (A ⊔ D) := Class.sup _ (On.inl oa) (On.inr od)
  obtain ⟨R, i, o⟩ : ∃ R, IsMinimiser k (a * κ) (N ⊓ P) (A ⊔ D) R ∧ On (U ∪ T) R :=
    ⟨_, isMinimiser (k.inf n kp) za _, on_minimiser za (Class.inf _ (On.inl on) (On.inr op)) ok⟩
  have e₁ := excess_inf_sup_of_on_compl₂ (On.inr oy) oab (On.mono op dt.subset_compl_left) (On.mono od dt.subset_compl_left)
  have e₂ := excess_inf_sup_of_on_compl₂ o ok (Class.top _) (On.mono ob (d.union_left (dt.symm.mono_right (Set.subset_union_right.trans Set.subset_union_left))).subset_compl_left)
  rw [inf_top_eq, sup_right_comm] at e₂
  have := exc_nonneg ⊤ B
  linear_combination rawHull_le (N := N ⊓ P) (A := A ⊔ B ⊔ D) zb (k.sup i.mem (k.inf (k.inf y n) kp)) +
    exc_sup_eq_sub_of_le (inf_le_inf_right P (inf_le_right (a := Y) (b := N))) R + b * κ * (excess_sup_le₂ R (Y ⊓ N ⊓ P) (A ⊔ B ⊔ D) + e₁ + e₂) - i.eq +
    rawHull_le (N := Y ⊓ N ⊓ P) (A := A ⊔ D) za i.mem + b * κ * exc ⊤ B * (le_div_iff₀' (mul_pos a0 p)).2 i.mul_share_le

theorem RawMeter.isMeter {m : Sys Ω → ℝ → ℝ} (h : RawMeter k fun Λ N A => exc N A * m (sys N A) Λ) (r : k.Rich) : IsMeter k m := by
  refine ⟨fun {X V u Λ t} x v u0 l t0 => ?_⟩
  have za := (mul_pos t0 u0).le
  have zb := (mul_pos t0 l).le
  obtain ⟨B, pb, le, e⟩ : ∃ B, 0 < exc ⊤ B ∧ m V (t * Λ) ≤ m (sys ⊤ B) (t * Λ) ∧ (X * V).hull k Λ = (X * sys ⊤ B).hull k Λ := by
    obtain ⟨M, B, rfl⟩ := V.exists_rep
    obtain ⟨n, -, p⟩ := Sys.over_sys.1 v
    obtain ⟨f, -, i, e⟩ := exists_source_top r n
    refine ⟨f B, (e B).1 ▸ p, le_of_mul_le_mul_left ?_ p, by simp only [mul_comm X, (e B).2 X x Λ l.le]⟩
    simpa [i, (e B).1, excess_eq_zero₂.2 (le_top (a := M)), excess_eq_zero₂.2 (inf_le_right (a := M) (b := B))] using h.le B (f B) zb n k.top
  grw [le, e]
  obtain ⟨U', c', ob, -⟩ := Sys.exists_sites B B
  obtain ⟨N, A, U, c, d, on, oa, rfl⟩ := X.exists_off c'
  obtain ⟨n, -, pa⟩ := Sys.over_sys.1 x
  have cont : ContinuousOn (fun K => exc K A * m (sys K A) (t * u)) {K | k K ∧ K ≤ N} := (LipschitzOnWith.of_le_add_mul' (t * u) fun K i K' i' => by
    have le := h.le A A za i.1 i'.1
    rw [excess_eq_zero₂.2 inf_le_right, mul_zero, add_zero] at le
    exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (excess_le_dist₂ K K') za))).continuousOn
  have sup : Supermodular (fun K => k K ∧ K ≤ N) fun K => -(exc K A * m (sys K A) (t * u) + t * exc N K) := by
    refine ⟨⟨N, n, le_rfl⟩, fun i j => ⟨k.sup i.1 j.1, sup_le i.2 j.2⟩, fun i j => ⟨k.inf i.1 j.1, inf_le_left.trans i.2⟩, fun {K K'} i j => ?_,
      fun y => (cont.add (by fun_prop)).neg.preimage_isClosed_of_isClosed ((k.closed Unit).inter isClosed_Iic) isClosed_Ici,
      0, fun K i => neg_nonpos.2 (add_nonneg (h.mem A za i.1).1 (mul_nonneg t0.le (by simp)))⟩
    have := excess_submodular₄ N K N K'
    rw [sup_idem, inf_idem] at this
    linear_combination h.submodular A za i.1 j.1 + t * this
  have ok := sup.on_greatestMax c fun g fix K i => by
    have e₁ : perm g N = N := have ⟨_, s, _, e⟩ := on; e g fun x m => fix x (s m)
    have e₂ : perm g A = A := have ⟨_, s, _, e⟩ := oa; e g fun x m => fix x (s m)
    refine ⟨⟨k.perm_mem g i.1, ((perm g).le_iff.2 i.2).trans_eq e₁⟩, le_of_eq ?_⟩
    conv_rhs => rw [← e₁, ← e₂]
    simp
  obtain ⟨K, ok, max⟩ : ∃ K : Ω.Sub Unit, On U K ∧ IsMaximiser _ _ K := ⟨_, ok, sup.greatest⟩
  obtain ⟨Y, i⟩ : ∃ Y, IsMinimiser k Λ N (A ⊔ B) Y := ⟨_, isMinimiser n l.le _⟩
  have h₁ := h.petridis (mul_pos t0 u0) zb max.mem.1 i.mem c c' d.symm ok oa ob
  have h₂ := max.le (Y := Y ⊓ K) ⟨k.inf i.mem max.mem.1, inf_le_right.trans max.mem.2⟩
  have h₃ := max.le ⟨n, le_rfl⟩
  have h₄ : exc N A * exc ⊤ B * (sys N A * sys ⊤ B).hull k Λ = exc N Y + Λ * exc Y (A ⊔ B) := by
    have := Sys.rank_mul_hull (Sys.source_mem_mul (Y := sys ⊤ B) x.source (Sys.source_mem_sys.2 k.top)) l.le
    conv_rhs at this => rw [sys_mul_of_disjoint d.symm on oa (On U').top ob]
    simpa [i.eq] using this
  have h₅ : exc N A * (sys N A).hull k u ≤ exc N K + u * exc K A := by rw [Sys.hull_sys, mul_div_cancel₀ _ pa.ne']; exact rawHull_le u0.le max.mem.1
  have h₆ : m (sys ⊤ B) (t * Λ) ≤ t * Λ := le_of_mul_le_mul_left ((h.mem B zb k.top).2.trans_eq (mul_comm ..)) pb
  have h₇ := sub_nonneg.2 (excess_mono₃ max.mem.2 (le_refl A))
  obtain ⟨w, hw⟩ : ∃ w, exc K A * m (sys K A) (t * u) = w * (t * u) := ⟨_, (div_mul_cancel₀ _ (mul_pos t0 u0).ne').symm⟩
  simp only [hw, excess_self₃, mul_div_cancel_right₀ w (mul_pos t0 u0).ne'] at h₁ h₂ h₃
  have key : exc K A * m (sys ⊤ B) (t * Λ) ≤ t * exc N A * (sys N A * sys ⊤ B).hull k Λ + t * Λ * w := le_of_mul_le_mul_left
    (by linear_combination h₁ + h₂ + t * excess_inf_le₂ N Y K + t * Λ * excess_mono₃ (inf_le_left (a := Y) (b := K)) (le_refl (A ⊔ B)) - t * h₄) pb
  field_simp
  exact le_of_mul_le_mul_left (by linear_combination u * key + u * (exc N A - exc K A) * h₆ + t * Λ * h₅ + Λ * h₃) pa

theorem isMeter_of_ultraproduct {J : Type} [Countable J] {𝒰 : Ultrafilter J} {Φ : J → Lin} [∀ n, Tensor (Φ n)] [∀ n, Complete (Φ n)]
    {k' : ∀ n, SubField (Φ n)} {S : ∀ n, Sys (Φ n)} {κ : J → ℝ} {m : Sys Ω → ℝ → ℝ} (j : SitedFieldEmbedding Ω (FieldUltraproduct 𝒰 Φ)) (r : k.Rich) (r' : ∀ n, (k' n).Rich)
    (into : ∀ N : Ω.Sub Unit, k N → SubField.uprod 𝒰 k' (j N)) (pos : ∀ n, 0 < κ n)
    (s : ∀ᶠ n in 𝒰, (S n).Over (k' n) ⊤)
    (lim : ∀ N A Λ (N' A' : ∀ n, (Φ n).Sub Unit), (sys N A).Over k ⊤ → 0 ≤ Λ → (∀ n, k' n (N' n)) → ulim 𝒰 N' = j N → ulim 𝒰 A' = j A →
      Tendsto (fun n => (S n * sys (N' n) (A' n)).hull (k' n) (Λ * κ n) / κ n) 𝒰 (𝓝 (m (sys N A) Λ))) : IsMeter k m := by
  have raw := s.mono fun n s => RawMeter.single (r' n) s (pos n)
  have ex {N A : Ω.Sub Unit} {N' A'} (e : ulim 𝒰 N' = j N) (f : ulim 𝒰 A' = j A) : Tendsto (fun n => exc (N' n) (A' n)) 𝒰 (𝓝 (exc N A)) := by
    simpa [e, f, j.toEmb.excess_hom_eq] using tendsto_exc_ultralimit 𝒰 N' A'
  have inf {N A : Ω.Sub Unit} {N' A'} (e : ulim 𝒰 N' = j N) (f : ulim 𝒰 A' = j A) : ulim 𝒰 (fun n => N' n ⊓ A' n) = j (N ⊓ A) := by simp [e, f]
  have sup {N A : Ω.Sub Unit} {N' A'} (e : ulim 𝒰 N' = j N) (f : ulim 𝒰 A' = j A) : ulim 𝒰 (fun n => N' n ⊔ A' n) = j (N ⊔ A) := by simp [e, f]
  have top : ulim 𝒰 (fun n => (⊤ : (Φ n).Sub Unit)) = j ⊤ := by simp
  have μ {N A : Ω.Sub Unit} {N' A' Λ} (l : 0 ≤ Λ) (n : k N) (n' : ∀ n, k' n (N' n)) (e : ulim 𝒰 N' = j N) (f : ulim 𝒰 A' = j A) :
      Tendsto (fun n => (sys (N' n) (A' n) * S n).raw (k' n) (Λ * κ n) / (S n).rank / κ n) 𝒰 (𝓝 (exc N A * m (sys N A) Λ)) := by
    obtain z | p := (exc_nonneg N A).eq_or_lt
    · rw [← z, zero_mul]
      exact squeeze_zero' (raw.mono fun n h => (h.mem _ l (n' n)).1) (raw.mono fun n h => (h.mem _ l (n' n)).2) (by simpa only [← z, mul_zero] using (ex e f).const_mul Λ)
    refine ((ex e f).mul (lim N A Λ N' A' (Sys.over_sys.2 ⟨n, trivial, p⟩) l n' e f)).congr' (s.mono fun n s => ?_)
    dsimp only; rw [← Sys.excess_mul_hull_mul (n' n) s (mul_nonneg l (pos n).le), mul_comm (S n), mul_div_assoc]
  refine RawMeter.isMeter ⟨fun {Λ N} A l n => ?_, fun {Λ N M} A B l n o => ?_, fun {Λ N M} A l n o => ?_,
    fun {a b N A B M U U'} a0 b0 n o c c' d on oa ob => ?_⟩ r
  · obtain ⟨N', -, n', e⟩ := SubField.uprod_apply.1 (into N n)
    obtain ⟨A', -, f⟩ := exists_ultralimit_eq (j A)
    exact ⟨ge_of_tendsto (μ l n n' e f) (raw.mono fun n h => (h.mem _ l (n' n)).1),
      le_of_tendsto_of_tendsto (μ l n n' e f) ((ex e f).const_mul Λ) (raw.mono fun n h => (h.mem _ l (n' n)).2)⟩
  all_goals obtain ⟨M', -, o', e'⟩ := SubField.uprod_apply.1 (into M o)
  · obtain ⟨N', -, n', e⟩ := SubField.uprod_apply.1 (into N n)
    obtain ⟨A', -, f⟩ := exists_ultralimit_eq (j A)
    obtain ⟨B', -, f'⟩ := exists_ultralimit_eq (j B)
    exact le_of_tendsto_of_tendsto (μ l n n' e f) (((μ l o o' e' f').add ((ex e e').const_mul Λ)).add ((ex (inf e f') f).const_mul Λ))
      (raw.mono fun n h => h.le _ _ l (n' n) (o' n))
  · obtain ⟨N', -, n', e⟩ := SubField.uprod_apply.1 (into N n)
    obtain ⟨A', -, f⟩ := exists_ultralimit_eq (j A)
    exact le_of_tendsto_of_tendsto ((μ l (k.sup n o) (fun n => (k' n).sup (n' n) (o' n)) (sup e e') f).add
      (μ l (k.inf n o) (fun n => (k' n).inf (n' n) (o' n)) (inf e e') f)) ((μ l n n' e f).add (μ l o o' e' f))
      (raw.mono fun n h => h.submodular _ l (n' n) (o' n))
  · obtain ⟨N', -, n', on', e⟩ := exists_ultralimit_mem_on (into N n) (j.on on)
    obtain ⟨A', -, oa', f⟩ := exists_ultralimit_on (j.on oa)
    obtain ⟨B', -, ob', f'⟩ := exists_ultralimit_on (j.on ob)
    exact le_of_tendsto_of_tendsto ((ex e f).mul (μ b0 k.top (fun n => (k' n).top) top f'))
      (((((ex (inf e' e) (sup f f')).const_mul b).add (μ a0.le n n' e f)).sub (μ a0.le (k.inf o n) (fun n => (k' n).inf (o' n) (n' n)) (inf e' e) f)).add
        (((ex top f').const_mul b).mul ((μ a0.le n n' e f).div_const a)))
      (raw.mono fun n h => h.petridis a0 b0 (n' n) (o' n) c c' d (on' n) (oa' n) (ob' n))

end Grand.Count
