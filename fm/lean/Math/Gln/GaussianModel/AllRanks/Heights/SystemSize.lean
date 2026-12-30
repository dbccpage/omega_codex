import Gln.GaussianModel.AllRanks.Heights.Size
import Gln.GaussianModel.AllRanks.Heights.BoundedFamilies
import Gln.GaussianModel.MaassForms.Variety.Degree.Block

noncomputable section

namespace Maass.Height
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Grand

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X Y K : Sys Ω} {N A A' C : Ω.Sub Unit} {s t δ ε Λ : ℝ}

structure Size (h : Height k F) (X : Sys Ω) (s δ : ℝ) : Prop where
  «over» : X.Over k F
  out : HasSize (h.emb (X.source ⊓ X.kernel)) (s * X.rank) (δ * X.rank)

theorem size_sys : h.Size (sys N A) s δ ↔ (k N ∧ F A ∧ 0 < exc N A) ∧ HasSize (h.emb N ⊓ h.emb A) (s * exc N A) (δ * exc N A) := by
  rw [show h.Size (sys N A) s δ ↔ _ ∧ _ from ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩⟩, Sys.over_sys]
  refine and_congr_right fun ⟨n, a, _⟩ => ?_
  obtain ⟨g, e, f⟩ := Sys.exists_perm N A
  rw [e, f, ← Hom.map_inf, h.emb.map_perm g (F.inf (h.le n) a), hasSize_perm, h.emb.map_inf (h.le n) a, Sys.rank_sys]

theorem exists_size (h : Height k F) (x : X.Over k F) (p : 0 < δ) : ∃ s, h.Size X s δ :=
  have ⟨s, e⟩ := exists_hasSize (h.emb (X.source ⊓ X.kernel)) (mul_pos p x.pos)
  ⟨s / X.rank, x, by rwa [div_mul_cancel₀ _ x.pos.ne']⟩

theorem size_of_tilt (x : X.Over k F) (p : 0 < Λ) (e : h.tilt X Λ ≤ s) : h.Size X s (s / Λ) :=
  ⟨x, div_mul_eq_mul_div s Λ _ ▸ hasSize_tiltHt p ((div_le_iff₀ x.pos).1 e)⟩

namespace Size

theorem size_nonneg (x : h.Size X s δ) : 0 ≤ s := nonneg_of_mul_nonneg_left x.out.size_nonneg x.over.pos

theorem error_nonneg (x : h.Size X s δ) : 0 ≤ δ := nonneg_of_mul_nonneg_left x.out.error_nonneg x.over.pos

theorem mono (x : h.Size X s δ) (l : s ≤ t) (l' : δ ≤ ε) : h.Size X t ε := have := x.over.pos; ⟨x.over, x.out.mono (by gcongr) (by gcongr)⟩

theorem tilt_le (x : h.Size X s δ) (l : 0 ≤ Λ) : h.tilt X Λ ≤ s + Λ * δ := (div_le_iff₀ x.over.pos).2 (by linarith [x.out.tiltHt_le l])

theorem const (n : k N) (a : k A) (p : 0 < exc N A) : h.Size (sys N A) 0 0 :=
  size_sys.2 ⟨⟨n, h.le a, p⟩, by simpa using HasSize.of_neutral (Neutral.inf (h.neutral n) (h.neutral a))⟩

protected theorem one : h.Size 1 0 0 := const k.top k.bot (by simp)

theorem exists_off {S : Set Site} (x : h.Size X s δ) (c : S.Countable) : ∃ N A B, sys N A = X ∧ On Sᶜ N ∧ On Sᶜ A ∧ On Sᶜ B ∧
    Bdl B ∧ B ≤ h.emb N ∧ ht B ≤ s * exc N A ∧ dist B (h.emb N ⊓ h.emb A) ≤ δ * exc N A := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨⟨n, a, -⟩, B, b, l, d⟩ := size_sys.1 x
  obtain ⟨T, t, on, oa, ob⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on (B ⊓ h.emb N))))
  obtain ⟨g, j⟩ := Site.exists_disjoint t c
  have b' := Bdl.inf b (h.neutral n).1
  refine ⟨_, _, _, sys_perm g .., On.compl (On.image on g) j, On.compl (On.image oa g) j, On.compl (On.image ob g) j, ?_⟩
  rw [h.emb.map_perm g (h.le n), h.emb.map_perm g a, ← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq, Emb.le_iff, subbundle_perm_iff, ht_perm g b']
  exact ⟨b', inf_le_right, (ht_inf_neutral b (h.neutral n)).trans l, le_trans (by simpa using Degree.dist_inf_le B (h.emb N ⊓ h.emb A) (h.emb N)) d⟩

protected theorem mul (x : h.Size X s δ) (y : h.Size Y t ε) : h.Size (X * Y) (s * (1 + ε) + t * (1 + δ)) (δ + ε + δ * ε) := by
  obtain ⟨N, A, B, rfl, -, -, -, b, l, u, d⟩ := x.exists_off Set.countable_empty
  obtain ⟨S, c, on, oa, ob⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on B)))
  obtain ⟨N', A', B', rfl, on', oa', ob', b', l', u', d'⟩ := y.exists_off c
  have ⟨n, a, p⟩ := Sys.over_sys.1 x.over
  have ⟨n', a', p'⟩ := Sys.over_sys.1 y.over
  have o := x.over.mul y.over
  have f := h.le n
  have f' := h.le n'
  rw [sys_mul on oa on' oa'] at o ⊢
  have z := h.neutral n
  have z' := h.neutral n'
  refine size_sys.2 ⟨Sys.over_sys.1 o, B ⊓ h.emb N' ⊔ h.emb N ⊓ B', Bdl.sup (Bdl.inf b z'.1) (Bdl.inf z.1 b'), ?_, ?_⟩
  · have m := ht_sup_add_inf (Bdl.inf b z'.1) (Bdl.inf z.1 b')
    rw [show B ⊓ h.emb N' ⊓ (h.emb N ⊓ B') = B ⊓ B' by order, Indep.ht_inf ⟨S, ob, ob'⟩ b b', Indep.ht_inf ⟨S, ob, h.on f' on'⟩ b z'.1,
      Indep.ht_inf ⟨S, h.on f on, ob'⟩ z.1 b', z.2, z'.2] at m
    have e : rk (h.emb N) - rk B ≤ (1 + δ) * exc N A := by
      linarith [excess_eq_rank_sub_rank_inf₂ (h.emb N) (h.emb A), h.emb.exc_apply_apply f a, (abs_le.1 (abs_rk_sub_le B (h.emb N ⊓ h.emb A))).1]
    have e' : rk (h.emb N') - rk B' ≤ (1 + ε) * exc N' A' := by
      linarith [excess_eq_rank_sub_rank_inf₂ (h.emb N') (h.emb A'), h.emb.exc_apply_apply f' a', (abs_le.1 (abs_rk_sub_le B' (h.emb N' ⊓ h.emb A'))).1]
    rw [excess_inf_sup_of_on_compl₂ on oa on' oa']
    linarith [mul_le_mul u e' (sub_nonneg.2 (rk_mono l')) ((ht_nonneg b).trans u), mul_le_mul u' e (sub_nonneg.2 (rk_mono l)) ((ht_nonneg b').trans u')]
  · rw [← h.emb.exc_apply_apply (F.inf f f') (F.sup a a'), h.emb.map_inf f f', h.emb.map_sup a a']
    exact Degree.dist_mul (h.on f on) (h.on a oa) ob (h.on f' on') (h.on a' oa') ob' l l' (by rwa [h.emb.exc_apply_apply f a]) (by rwa [h.emb.exc_apply_apply f' a'])

theorem sub {σ : ℝ} (x : h.Size X s δ) (m : K.IsSub k X) (p : 0 < σ) (l : σ * X.rank ≤ K.rank) : h.Size K (s / σ) (δ / σ) := by
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := m
  have ⟨⟨n, a, q⟩, e⟩ := size_sys.1 x
  rw [Sys.rank_sys, Sys.rank_sys] at l
  have key {u : ℝ} (z : 0 ≤ u) : u * exc N A ≤ u / σ * exc C A := by rw [div_mul_eq_mul_div, le_div_iff₀ p]; nlinarith
  have le := h.emb.mono (h.le c) (h.le n) le
  refine size_sys.2 ⟨⟨c, a, (mul_pos p q).trans_le l⟩, ?_⟩
  rw [show h.emb C ⊓ h.emb A = h.emb N ⊓ h.emb A ⊓ h.emb C by order]
  exact (e.inf_neutral (h.neutral c)).mono (key x.size_nonneg) (key x.error_nonneg)

theorem move (x : h.Size (sys N A) s δ) (a' : F A') (e : exc N A' = exc N A) (d : dist (N ⊓ A) (N ⊓ A') ≤ ε * exc N A) : h.Size (sys N A') s (δ + ε) := by
  have ⟨⟨n, a, q⟩, z⟩ := size_sys.1 x
  have f := h.le n
  rw [size_sys, e, add_mul]
  exact ⟨⟨n, a', q⟩, z.move (by rwa [← h.emb.map_inf f a, ← h.emb.map_inf f a', h.emb.dist_eq (F.inf f a) (F.inf f a')])⟩

end Size

def sizes (h : Height k F) : Sizes (Sys Ω) := ⟨h.Size, Size.size_nonneg, Size.error_nonneg, Size.mono, .one, Size.mul⟩

@[simp] theorem sizes_apply : h.sizes X s δ ↔ h.Size X s δ := .rfl

end Maass.Height
