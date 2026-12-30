import Gln.GaussianModel.AllRanks.CountingFunctions.Defs

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k : SubField Ω} {X Y V K B : Sys Ω} {R Λ Λ' s t : ℝ}

theorem hull_div_anti (p : 0 < Λ) (l : Λ ≤ Λ') : X.hull k Λ' / Λ' ≤ X.hull k Λ / Λ := by
  have p' := p.trans_le l
  have := X.hull_mul_le (k := k) p.le ((one_le_div p).2 l)
  rw [div_mul_cancel₀ _ p.ne'] at this
  rw [div_le_iff₀ p']; exact this.trans_eq (by ring)

theorem le_hull_of_le (h : Λ' ≤ X.hull k Λ') (p : 0 < Λ) (l : Λ ≤ Λ') : Λ ≤ X.hull k Λ :=
  (one_le_div p).1 (((one_le_div (p.trans_le l)).2 h).trans (hull_div_anti p l))

theorem size_nonneg (X : Sys Ω) : 0 ≤ X.size := X.rank_nonneg.trans X.rank_le_size

section
variable [Complete Ω]

theorem exists_minimiser (x : X.Over k ⊤) (l : 0 ≤ Λ) : ∃ (K : Sys Ω) (σ : ℝ), K.IsSub k X ∧ σ ∈ Set.Icc 0 1 ∧ K.rank = σ * X.rank ∧
    X.size - K.size = (X.hull k Λ - Λ * σ) * X.rank ∧ (0 < σ → K.Over k ⊤ ∧ Λ ≤ K.hull k Λ) ∧ ∀ t ≥ 0, X.hull k t ≤ X.hull k Λ + (t - Λ) * σ := by
  obtain ⟨K, s, e, f, g⟩ := Sys.exists_minimiser x.source l
  have p := x.pos
  obtain ⟨σ, q⟩ : ∃ σ, K.rank = σ * X.rank := ⟨K.rank / X.rank, by field_simp⟩
  simp only [x.raw_eq_rank_mul_hull, q] at e g
  refine ⟨K, σ, s, ⟨?_, ?_⟩, q, by linarith, fun z => ?_, fun t z => le_of_mul_le_mul_left (by linarith [g t z]) p⟩
  · exact nonneg_of_mul_nonneg_left (q ▸ K.rank_nonneg) p
  · exact (mul_le_iff_le_one_left p).1 (q ▸ s.rank_le)
  · have o := s.over x (by rw [q]; positivity)
    exact ⟨o, by rw [Sys.hull_eq_div, f Λ l le_rfl, mul_div_cancel_right₀ _ o.pos.ne']⟩

theorem hull_mul_le_of_size (_ : k.Rich) (x : X.Over k ⊤) (v : V.Over k ⊤) (le : V.size ≤ R * V.rank) (l : 0 ≤ Λ) :
    (X * V).hull k (R * Λ) ≤ R * X.hull k Λ := by
  obtain ⟨K, s, e, -⟩ := Sys.exists_minimiser x.source l
  have : 0 ≤ R := nonneg_of_mul_nonneg_left ((size_nonneg V).trans le) v.pos
  have c := (s.mul_right v.source).cost_raw_le_size_sub_add_mul_rank (Λ := R * Λ) (by positivity)
  simp only [(x.mul v).raw_eq_rank_mul_hull, x.raw_eq_rank_mul_hull, Sys.rank_mul, Sys.size_mul] at c e
  have := mul_le_mul_of_nonneg_left le (sub_nonneg.2 s.size_le)
  exact le_of_mul_le_mul_left (by linear_combination c + this - R * V.rank * e) (mul_pos x.pos v.pos)

theorem hull_le_mul_left (r : k.Rich) (x : X.Over k ⊤) (y : Y.Over k ⊤) (l : 0 ≤ Λ) : X.hull k Λ ≤ (Y * X).hull k Λ :=
  mul_comm X Y ▸ Sys.hull_le_mul r x.source y l

theorem ent_le_mul (r : k.Rich) (x : X.Over k ⊤) (y : Y.Over k ⊤) : ent k X ≤ ent k (X * Y) :=
  Varieties.Printed.Counting.lemma_14_3_mul r x.source y Varieties.Printed.Counting.gain_log

theorem ent_congr {k' : SubField Ω'} [Complete Ω'] {Y : Sys Ω'} (x : X.Over k ⊤) (y : Y.Over k' ⊤) (h : ∀ Λ ≥ 0, X.hull k Λ = Y.hull k' Λ) :
    ent k X = ent k' Y := by
  rw [(Varieties.Printed.Counting.eq_14_3 x).2, (Varieties.Printed.Counting.eq_14_3 y).2]; congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun Λ (m : 1 < Λ) => by simp only [h Λ (by linarith)]

end

section
variable (σ : SitedFieldEmbedding Ω Ω')

@[simp] theorem rank_sysMap (X : Sys Ω) : (sysMap σ X).rank = X.rank := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [σ.toEmb.excess_hom_eq]

@[simp] theorem size_sysMap (X : Sys Ω) : (sysMap σ X).size = X.size := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [σ.rk_eq]

variable {σ : SitedFieldEmbedding Ω Ω} (c : ∀ A : Ω.Sub Unit, k A → σ A = A)
include c

theorem over_sysMap (x : X.Over k ⊤) : (sysMap σ X).Over k ⊤ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have n := (Sys.over_sys.1 x).1
  exact ⟨by simpa [c N n], trivial, by rw [rank_sysMap]; exact x.pos⟩

theorem hull_sysMap (X : Sys Ω) (Λ : ℝ) : (sysMap σ X).hull k Λ = X.hull k Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [sysMap_sys, Sys.hull_sys, rawHull]
  congr 1
  · exact iInf_congr fun K => by rw [← σ.toEmb.excess_hom_eq N, ← σ.toEmb.excess_hom_eq _ A]; simp only [c _ K.2]
  · exact σ.toEmb.excess_hom_eq ..

theorem isSub_sysMap (s : K.IsSub k X) : (sysMap σ K).IsSub k (sysMap σ X) := by
  obtain ⟨C, N, A, m, l, rfl, rfl⟩ := s
  simp only [sysMap_sys]
  exact Sys.isSub_sys (by rwa [c C m]) (σ.toLax.mono l) _

end

namespace Scaling
variable (φ : Scaling k) {a b c : ℤ} {d : ℕ}

@[simp] theorem flow_sys (t : ℝ) (N A : Ω.Sub Unit) : φ.flow t (sys N A) = sys (φ.emb t N) (φ.emb t A) := sysMap_sys ..

@[simp] theorem flow_one (X : Sys Ω) : φ.flow 1 X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [φ.emb_one]

theorem flow_flow (p : 0 < s) (q : 0 < t) (X : Sys Ω) : φ.flow s (φ.flow t X) = φ.flow (s * t) X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [φ.emb_mul p q]

@[simp] theorem rank_flow (t : ℝ) (X : Sys Ω) : (φ.flow t X).rank = X.rank := rank_sysMap ..

@[simp] theorem size_flow (t : ℝ) (X : Sys Ω) : (φ.flow t X).size = X.size := size_sysMap ..

theorem over_flow (t : ℝ) (x : X.Over k ⊤) : (φ.flow t X).Over k ⊤ := over_sysMap (fun _ => φ.emb_const t) x

@[simp] theorem hull_flow (t : ℝ) (X : Sys Ω) (Λ : ℝ) : (φ.flow t X).hull k Λ = X.hull k Λ := hull_sysMap (fun _ => φ.emb_const t) ..

theorem isSub_flow (t : ℝ) (s : K.IsSub k X) : (φ.flow t K).IsSub k (φ.flow t X) := isSub_sysMap (fun _ => φ.emb_const t) s

theorem ent_flow [Complete Ω] (t : ℝ) (x : X.Over k ⊤) : ent k (φ.flow t X) = ent k X := ent_congr (φ.over_flow t x) x fun _ _ => φ.hull_flow ..

@[simp] theorem box_self (B : Sys Ω) (a : ℤ) : φ.box B a a = 1 := by simp [box]

theorem box_mul_box (B : Sys Ω) (l : a ≤ b) (l' : b ≤ c) : φ.box B a b * φ.box B b c = φ.box B a c := by
  rw [box, box, box, ← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive ..), Finset.Ico_union_Ico_eq_Ico l l']

theorem box_succ (B : Sys Ω) (l : a ≤ b) : φ.box B a (b + 1) = φ.box B a b * φ.flow (2 ^ b) B := by
  rw [← φ.box_mul_box B l (le_add_of_nonneg_right zero_le_one), box, box, show Finset.Ico b (b + 1) = {b} by ext; simp; omega, Finset.prod_singleton]

theorem flow_box (B : Sys Ω) (a b c : ℤ) : φ.flow (2 ^ c) (φ.box B a b) = φ.box B (c + a) (c + b) := by
  rw [box, box, map_prod, ← Finset.prod_Ico_add' _ a b c |>.trans (by rw [add_comm a, add_comm b]) |> fun h => (h : _ = ∏ l ∈ Finset.Ico (c + a) (c + b), φ.flow (2 ^ l) B)]
  exact Finset.prod_congr rfl fun l _ => by rw [φ.flow_flow (by positivity) (by positivity), zpow_add₀ two_ne_zero, mul_comm]

theorem over_box (x : B.Over k ⊤) (a b : ℤ) : (φ.box B a b).Over k ⊤ := .prod fun _ _ => φ.over_flow _ x

theorem size_box (h : B.size ≤ 2 ^ d * B.rank) (l : a ≤ b) : (φ.box B a b).size ≤ (2 ^ b / 2 ^ a) ^ d * (φ.box B a b).rank := by
  induction b, l using Int.leInduction with
  | base => rw [div_self (by positivity)]; simp
  | succ b l ih =>
    rw [φ.box_succ B l, Sys.size_mul, Sys.rank_mul, size_flow, rank_flow, zpow_add_one₀ two_ne_zero]
    refine (mul_le_mul ih h (size_nonneg _) ((size_nonneg _).trans ih)).trans_eq ?_
    simp only [div_pow, mul_pow]; ring

end Scaling
end Grand.Count
