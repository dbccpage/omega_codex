import Gln.GaussianModel.AllRanks.Weight.FatPoints.LongWordFatPoint
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.Theorems

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Filter Topology

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G} {z : Laurent.Frame}

structure Division (X : (lin E).Sub Unit) (e π : 𝒪 E) : Prop where
  along : ProjAlong X π
  left : e * π = π
  right : π * e = e

theorem exists_projection {X : (lin E).Sub Unit} {e : 𝒪 E} (i : e * e = e) (r : ‖(e : E)‖ = 1 - rk X) (l : 1 - rk X ≤ rksQuot 0 X e) : ∃ π, Division X e π := by
  obtain ⟨p, h⟩ := exists_projAlong X
  obtain ⟨b, s⟩ := exists_splits 0 (p * e)
  rw [h.rksQuot, ← s.rank_left] at l
  have k : p * e * b * p = p := (ran_le_idem s.idem_left).1
    (eq_of_le_of_rk_le ((ran_mul_le ..).trans (ran_mul_le ..)) (by simpa [h.rank] using l)).ge
  simp only [mul_assoc] at k
  have j : e * (b * p) * (e * (b * p)) = e * (b * p) := by simp only [mul_assoc, k]
  have P : ProjAlong _ (e * (b * p)) := ⟨v_mul_nonneg e.v_nonneg (v_mul_nonneg (by simpa using s.inv) h.int), j, rfl⟩
  have x : ran (1 - e * (b * p)) = X := (h.ran_le.2 (by simp [mul_sub, k])).antisymm (h.ker ▸ P.ran_le.2 (by simp [mul_sub, mul_assoc, h.idem]))
  rw [x] at P
  exact ⟨.mk _ P.int, P, 𝒪.ext (by simp [← mul_assoc, ← 𝒪.coe_mul e e, i]),
    𝒪.ext ((ran_le_idem (a := (e : E)) j).1 (eq_of_le_of_rk_le (ran_mul_le ..) (by rw [rk_ran, rk_ran, P.rank]; exact r.le)).ge)⟩

def Exact {φ : E →ᵥ E'} (Φ : F.FatPoint φ z) : Prop := ∀ B, F.var.Subbundle₃ B → B ⫫ z → rk (Φ.ker B) = rk B ∧ ∃ e π, e ⫫ z ∧ Division (Φ.ker B) e π

theorem exists_limit {ι : Type} {U : Ultrafilter ι} [Unbounded (U : Filter ι)] (Ψ : ι → F.FatPoint (.id E) z) (near : ∀ ε > 0, ∀ᶠ i in U, (Ψ i).Near 1 ε)
    (stable : ∀ B, F.var.Subbundle₃ B → B ⫫ z → ∃ ε : ι → ℝ, Tendsto ε U (𝓝 0) ∧ ∀ᶠ i in U, (Ψ i).Stable B (ε i)) :
    ∃ (E' : Type) (_ : VField E') (φ : E →ᵥ E') (Φ : F.FatPoint φ z), Exact Φ ∧ ∀ X, Tendsto (fun i => (Ψ i).vol X) U (𝓝 (Φ.vol X)) := by
  obtain ⟨E', Λ, -, -⟩ := nonempty_ultraproduct U fun _ => E
  have ex B (o : B ⫫ z) : ∃ p : ι → E, Tight U p ∧ ∀ i, ProjAlong ((Ψ i).ker B) (p i) := by
    choose p h using fun i => exists_projAlong ((Ψ i).ker B)
    obtain ⟨g, e, l⟩ := Family.exists_common p (z, B)
    simp only [Prod.smul_mk, Prod.mk.injEq] at e
    exact ⟨_, .of_v (s := 0) (fun i => ((h i).smul (g i)).int) l, fun i => by simpa only [← (Ψ i).map_smul (e i).1 o, e] using (h i).smul (g i)⟩
  choose! p t h using ex
  have P {B} (o : B ⫫ z) : ProjAlong _ (Λ (p B)) :=
    ⟨Λ.le_v (.of_forall fun i => (h B o i).int), by simp only [← Λ.map_mul (t B o) (t B o), (h B o _).idem], rfl⟩
  have mem {A B} (o : A ⫫ z) (o' : B ⫫ z) (c : E) (g : 𝔖) (l : ∀ i, ran (c * g • (1 - p A i)) ≤ (Ψ i).ker B) :
      ran (Λ.emb (fun _ => .id E) c * g • (1 - Λ (p A))) ≤ ran (1 - Λ (p B)) := by
    have k := (Tight.one.sub (t A o)).smul g
    rw [(P o').ran_le, ← Λ.map_one, ← Λ.map_sub .one (t A o), ← Λ.map_smul, Λ.emb_apply, ← Λ.map_mul (.const _) k, ← Λ.map_mul (t B o') (.mul (.const _) k)]
    simp only [ValuedFieldHom.id_apply, (h B o' _).ran_le.1 (l _), Λ.map_zero]
  have copy {g : 𝔖} {B} (e : g • z = z) (o : B ⫫ z) : g • ran (1 - Λ (p B)) ≤ ran (1 - Λ (p (g • B))) := by
    simpa using mem o (e ▸ o.smul g) 1 g fun i => by rw [one_mul, ← smul_ran, (h B o i).ker, (Ψ i).map_smul e o]
  let Φ : F.FatPoint (Λ.emb fun _ => .id E) z := ⟨fun B => ran (1 - Λ (p B)), fun {g B} e o => le_antisymm (by
      have := copy (B := g • B) (inv_smul_eq_iff.2 e.symm) (e ▸ o.smul g)
      simpa [Converse.perm_eq] using (perm g).mono this) (copy e o), fun {c A B a} x y w k l => by
      obtain ⟨a, rfl⟩ := ran_le_ran.1 l
      rw [← mul_assoc]
      exact (ran_mul_le ..).trans (by simpa using mem y w c 1 fun i => (Ψ i).map_le x y w k (by simp [(h A y i).ker])), by
      have : p ⊤ = fun _ => 0 := funext fun i => by simpa [FatPoint.map_top] using (h ⊤ top_apart i).rank
      simp [this]⟩
  have rank {B} (o : B ⫫ z) : Tendsto (fun i => 1 - rk ((Ψ i).ker B)) U (𝓝 (1 - rk (Φ.ker B))) := by
    simpa only [(h B o _).rank, (P o).rank] using (Λ.lawTo (t B o)).tendsto_rank_idem (.of_forall fun i => (h B o i).idem)
  refine ⟨E', _, _, Φ, fun B b o => ?_, fun X => ?_⟩
  · have r : rk (Φ.ker B) = rk B := sub_right_inj.1 <| tendsto_nhds_unique (rank o) <| Metric.tendsto_nhds.2 fun ε p => by
      obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p (1 + F.var.ht B)
      filter_upwards [near δ d] with i n using lt_of_le_of_lt (by simpa only [Real.dist_eq, one_mul, mul_one, mul_comm δ] using n B b o) l
    obtain ⟨ε, l, s⟩ := stable B b o
    obtain ⟨e, s⟩ := s.choice
    obtain ⟨e, k, s⟩ : ∃ e : ι → E, e ⫫ z ∧ ∀ᶠ i in U, 0 ≤ v (e i) ∧ e i * e i = e i ∧ ‖e i‖ = 1 - rk B ∧
        (1 - ε i) * (1 - rk ((Ψ i).ker B)) ≤ rks 0 (p B i * e i) := by
      classical
      obtain ⟨g, f, S, -, c, l⟩ := Family.exists_common (fun i => if e i ⫫ z then e i else 0) (z, B)
      simp only [Prod.smul_mk, Prod.mk.injEq] at f
      have k i : g i • (if e i ⫫ z then e i else 0) ⫫ z := by
        simpa only [f] using Apart.smul (g i) (show (if e i ⫫ z then e i else 0) ⫫ z by split <;> simp [*])
      refine ⟨fun i => g i • if e i ⫫ z then e i else 0, apart_frame_iff.2 ((Family.lies_of_countable (c.mono Set.inter_subset_left) fun i =>
        (Family.lies_apply ((lies_iff c).2 l) i).inter (apart_frame_iff.1 (k i))).mono Set.inter_subset_right), s.mono fun i ⟨a, b, c, d, u⟩ => ?_⟩
      rw [← rksQuot_smul (g i), ← (Ψ i).map_smul (f i).1 o, (f i).2, (h B o i).rksQuot] at u
      simpa [d, a, ← smul_mul', b, c]
    have T : Tight U e := .of_eventually (s := 0) (s.mono fun _ => (·.1)) ((apart_frame_iff.1 k).mono (Set.subset_univ _))
    refine ⟨r, .mk _ (Λ.le_v (s.mono fun _ => (·.1))), (exists_projection (𝒪.ext ?_) ?_ ?_).imp fun _ => .intro (𝒪.coe_apart_iff.1 (Λ.apart k))⟩
    · exact (Λ.map_mul T T).symm.trans (Λ.congr (s.mono fun _ => (·.2.1)) (T.mul T).lies T.lies)
    · rw [r]; exact tendsto_nhds_unique_of_eventuallyEq ((Λ.lawTo T).tendsto_rank_idem (s.mono fun _ => (·.2.1))) tendsto_const_nhds (s.mono fun _ => (·.2.2.1))
    rw [(P o).rksQuot, 𝒪.coe_mk, ← Λ.map_mul (t B o) T]
    refine le_of_forall_lt_imp_le_of_dense fun c d => (Λ.lawTo ((t B o).mul T)).le_rks ?_
    filter_upwards [s, ((l.const_sub 1).mul (rank o)).eventually_const_le (u := c) (by simpa using d)] with i a b using b.trans a.2.2.2
  obtain ⟨M, rfl, k⟩ := X.exists_apart z
  obtain ⟨r, w⟩ := M.within
  have o := Letter.B_apart k
  simp only [FatPoint.vol_word _ k, colen_eq ((ValuedFieldHom.within_map _).2 w) w.le_bound, (h _ o _).lenQuot w.le_bound]
  rw [(P o).lenQuot w.le_bound, Λ.emb_apply, ← Λ.map_mul (t _ o) (.const _)]
  exact (((rank o).const_mul r).sub (((Λ.lawTo ((t _ o).mul (.const _))).tendsto_lenTo r).const_sub r)).div_const _

end Grand.Weight
