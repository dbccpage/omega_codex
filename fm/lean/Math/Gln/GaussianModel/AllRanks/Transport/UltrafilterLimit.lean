import Gln.GaussianModel.AllRanks.Transport.SystemProduct
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
import Gln.GaussianModel.QuaternionForms.Length.Rank.Theorems

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Filter Topology QuaternionForms
open scoped ENNReal

variable {I Ω R ι κ : Type} [OpField Ω] [OpField R] [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter I} {ε : ℝ}

theorem op_apply (q : Op (lin Ω)) (x : Ω) : q x = ofOp Ω q * x := by rw [← toOp_apply, toOp_ofOp]

theorem exists_line (X : (lin Ω).Sub Unit) : ∃ e : Ω, (fun _ => e) ∈ X ∧ ‖e‖ = rk X ∧ ∀ x ∈ X, e * x () = x () := by
  obtain ⟨e, i, rfl, -⟩ := Op.exists_proj (exists_isCompl X).choose_spec
  exact ⟨ofOp Ω e, Op.mem_range.2 ⟨1, (op_apply ..).trans (mul_one _)⟩, (ofOp Ω).rank_map e, fun x m => (op_apply ..).symm.trans ((Op.mem_range_idem i).1 m)⟩

theorem exists_errors (X Y : (lin Ω).Sub ι) : ∃ e : ι → Ω, (∀ i, ‖e i‖ ≤ exc X Y) ∧ ∀ x ∈ X, ∃ y ∈ Y, ∀ i, e i * (x i - y i) = x i - y i := by
  obtain ⟨C, c⟩ := exists_isCompl Y
  choose e _ r h using fun i => exists_line (((X ⊔ Y) ⊓ C).map (.pull fun _ => i))
  refine ⟨e, fun i => (r i).trans_le ((rk_map_le ..).trans ?_), fun x m => ?_⟩
  · have := rk_sup_add_inf Y ((X ⊔ Y) ⊓ C)
    rw [(c.disjoint.mono_right inf_le_right).eq_bot, rk_bot] at this
    rw [exc]; linarith [rk_mono (sup_le le_sup_right inf_le_left : Y ⊔ (X ⊔ Y) ⊓ C ≤ X ⊔ Y)]
  obtain ⟨y, p, z, q, e⟩ := Lin.Sub.mem_sup.1 (c.sup_eq_top ▸ Lin.Sub.mem_top : x ∈ Y ⊔ C)
  exact ⟨y, p, fun i => h i (fun _ => x i - y i) (Lin.Sub.mem_map.2
    ⟨x - y, mem_inf.2 ⟨sub_mem (le_sup_left (b := Y) m) (le_sup_right (a := X) p), by simpa [← e]⟩, by simp⟩)⟩

theorem exists_columns (X : (lin Ω).Sub ι) : ∃ w : ι → ι → Ω, (∀ j, w j ∈ X) ∧ ∀ x ∈ X, ∀ i, ∑ j, w j i * x j = x i := by
  classical
  have c := (exists_isCompl X).choose_spec
  obtain ⟨A, h⟩ := Op.exists_matrix (Γ := (projAlong c).graph) (by simp) (by simp [eq_comm])
  have e x i : ∑ j, ofOp Ω (A i j) * x j = projAlong c x i := 
    (Finset.sum_congr rfl fun _ _ => (op_apply ..).symm).trans ((h x _).1 (Lin.Map.rel_graph.2 rfl) i)
  exact ⟨fun j i => ofOp Ω (A i j), fun j => Set.mem_of_eq_of_mem (funext fun i => by simp [← e, Pi.single_apply]) (projAlong_mem c (Pi.single j 1)),
    fun x m i => by rw [e, (projAlong_eq_self c).2 m]⟩

variable (𝒰 Ω R) in
structure Limit extends (I → Ω) →+* R where
  tendsto (x : I → Ω) : Tendsto (‖x ·‖) 𝒰 (𝓝 ‖toRingHom x‖)

variable (𝒰 Ω) in
theorem exists_limit [Algebra ℚ Ω] : ∃ (R : Type) (_ : OpField R), Nonempty (Limit Ω R 𝒰) := by
  have s : Site := Classical.arbitrary _
  obtain ⟨Q, _, _, -, m, o⟩ := RamanujanBound.exists_compress ℚ Ω s
  have : IsRich (lin Q) := ⟨Products.out.rich⟩
  have lim (x : I → Ω) : HasLim fun i => (toOp _ (m (x i))).graph := .of_on (Set.countable_singleton s) fun i => Op.lies_iff.1 ((toOp _).lies_iff.2 (o _))
  obtain ⟨ψ, e⟩ : ∃ ψ : (I → Ω) →+* Op (FieldUltraproduct 𝒰 fun _ => lin Q), ∀ x, (ψ x).graph = ulim 𝒰 fun i => (toOp _ (m (x i))).graph :=
    RamanujanBound.exists_action_lim (FieldUltraproduct.ultra 𝒰 _) (fun i => ((toOp _).toRingHom.comp m.toRingHom).comp (Pi.evalRingHom _ i)) fun x => (lim x).out
  obtain ⟨L, _, _, _, ⟨τ⟩⟩ := exists_products (IsRich.out (k := FieldUltraproduct 𝒰 fun _ => lin Q))
  refine ⟨Op L, inferInstance, ⟨(Op.mapHom τ.toHom).comp ψ, fun x => ?_⟩⟩
  convert tendsto_rk_ultralimit 𝒰 fun i => (toOp _ (m (x i))).graph.map .snd using 2 with i
  · exact (((toOp _).rank_map _).trans (RamanujanBound.norm_ringHom m.toRingHom _)).symm
  rw [ultralimit_map₂, ← e, ← τ.rk_eq]; exact congrArg rk (Op.range_map _)

namespace Limit
variable (ψ : Limit Ω R 𝒰) {X Y : I → (lin Ω).Sub ι} {x y : I → Ω}

theorem eq_of_tendsto (h : Tendsto (fun n => ‖x n - y n‖) 𝒰 (𝓝 0)) : ψ.toRingHom x = ψ.toRingHom y := by
  simpa [sub_eq_zero] using tendsto_nhds_unique (ψ.tendsto (x - y)) h

theorem congr (h : ∀ᶠ n in 𝒰, x n = y n) : ψ.toRingHom x = ψ.toRingHom y := ψ.eq_of_tendsto (tendsto_const_nhds.congr' (h.mono fun _ e => by simp [e]))

def sub (X : I → (lin Ω).Sub ι) : Submodule Rᵐᵒᵖ (ι → R) := .span _ ((fun (x : I → ι → Ω) i => ψ.toRingHom (x · i)) '' {x | ∀ n, x n ∈ X n})

theorem sub_le {N} : ψ.sub X ≤ N ↔ ∀ x : I → ι → Ω, (∀ n, x n ∈ X n) → (fun i => ψ.toRingHom (x · i)) ∈ N := Submodule.span_le.trans Set.image_subset_iff

theorem mem_sub {x : I → ι → Ω} (h : ∀ n, x n ∈ X n) : (fun i => ψ.toRingHom (x · i)) ∈ ψ.sub X := ψ.sub_le.1 le_rfl x h

theorem map_sub (f : κ → ι) : (ψ.sub X).map (.funLeft _ _ f) = ψ.sub fun n => (X n).map (.pull f) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (ψ.sub_le.2 fun x m => ψ.mem_sub (x := fun n k => x n (f k)) fun n => Lin.Sub.mem_map.2 ⟨_, m n, by simp⟩))
    (ψ.sub_le.2 fun x m => ?_)
  choose y m e using fun n => Lin.Sub.mem_map.1 (m n)
  exact ⟨_, ψ.mem_sub m, funext fun k => by simp [← e]⟩

theorem exists_errors (X Y : I → (lin Ω).Sub ι) :
    ∃ e : ι → R, ψ.sub X ≤ .pi .univ (fun i => img (e i)) ⊔ ψ.sub Y ∧ ∀ ε, (∀ᶠ n in 𝒰, exc (X n) (Y n) ≤ ε) → ∀ i, ‖e i‖ ≤ ε := by
  choose e r h using fun n => Transport.exists_errors (X n) (Y n)
  refine ⟨fun i => ψ.toRingHom (e · i), ψ.sub_le.2 fun x m => ?_, fun ε h i => le_of_tendsto (ψ.tendsto _) (h.mono fun n => (r n i).trans)⟩
  choose y m h using fun n => h n _ (m n)
  refine Submodule.mem_sup.2 ⟨fun i => ψ.toRingHom ((x · i) - (y · i)), fun i _ => mem_img.2 (map_dvd _ ⟨(x · i) - (y · i), funext fun n => (h n i).symm⟩), _, ψ.mem_sub m, ?_⟩
  ext; simp

theorem Rk_sub (h : ∀ᶠ n in 𝒰, exc (X n) (Y n) ≤ ε) : Rk (ψ.sub X) (ψ.sub Y) ≤ .ofReal (Fintype.card ι * ε) := by
  obtain ⟨e, l, r⟩ := ψ.exists_errors X Y
  refine (Rk.mono_left l).trans ?_
  rw [Gauge.sup_self, ENNReal.ofReal_mul (by positivity)]
  refine (Rk.anti_right (Y' := .pi .univ fun _ => ⊥) (by simp)).trans ?_
  rw [Gauge.pi]
  exact (Finset.sum_le_sum fun i _ => (Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (r ε h i))).trans (by simp)

@[simp] theorem sub_bot : ψ.sub (ι := ι) (fun _ => ⊥) = ⊥ :=
  bot_unique (ψ.sub_le.2 fun x m => funext fun i => (congrArg _ (funext fun n => congrFun (Lin.Sub.mem_bot.1 (m n)) i)).trans ψ.map_zero)

theorem sub_eq {w : I → ι → ι → Ω} (m : ∀ n j, w n j ∈ X n) (h : ∀ n, ∀ x ∈ X n, ∀ i, ∑ j, w n j i * x j = x i) :
    ψ.sub X = .span _ (.range fun j i => ψ.toRingHom (w · j i)) := by
  refine le_antisymm (ψ.sub_le.2 fun x k => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => .op (ψ.toRingHom (x · j)), funext fun i => ?_⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ψ.mem_sub (m · j)))
  simp only [Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul, ← map_mul, ← map_sum]
  exact congrArg _ (funext fun n => (Finset.sum_apply ..).trans (h n _ (k n) i))

theorem fg_sub : (ψ.sub X).FG := by
  choose w m h using fun n => exists_columns (X n)
  exact ψ.sub_eq m h ▸ Submodule.fg_span (Set.finite_range _)

theorem sub_const (X : (lin Ω).Sub ι) : ψ.sub (fun _ => X) = Mx.push (ψ.comp (Pi.constRingHom I Ω)) (Converse.mod X) :=
  let ⟨_, m, h⟩ := exists_columns X
  le_antisymm ((ψ.sub_eq (fun _ => m) fun _ => h).trans_le (Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨_, m j, rfl⟩)))
    (Mx.push_le.2 fun _ m => ψ.mem_sub fun _ => m)

theorem inf_ker_le (f : κ → ι) : ψ.sub X ⊓ (LinearMap.funLeft Rᵐᵒᵖ R f).ker ≤ ψ.sub fun n => X n ⊓ ker (.pull f) := fun ξ p => by
  choose w m h using fun n => exists_columns ((X n).map (.pull f))
  choose y k e using fun n j => Lin.Sub.mem_map.1 (m n j)
  suffices ψ.sub X ≤ (ψ.sub fun n => X n ⊓ ker (.pull f)).comap (.id - Mx.lin (.of fun i j => ψ.toRingHom (y · j i)) ∘ₗ .funLeft Rᵐᵒᵖ R f) by
    simpa [LinearMap.mem_ker.1 p.2] using this p.1
  refine ψ.sub_le.2 fun x q => Submodule.mem_comap.2 <| Eq.subst (motive := (· ∈ ψ.sub _)) (Eq.symm (funext fun i => ?_))
    (ψ.mem_sub (x := fun n => x n - ∑ j, fun i => y n j i * x n (f j)) fun n => mem_inf.2 ⟨sub_mem (q n) (sum_mem fun j _ => Converse.mul_mem (k n j) _), ?_⟩)
  · simp [Matrix.mulVec, dotProduct, ← map_mul, ← map_sum, Finset.sum_fn]; exact (ψ.toRingHom.map_sub ..).symm
  · simpa [funext_iff, sub_eq_zero, ← e, eq_comm] using h n _ (Lin.Sub.mem_map.2 ⟨_, q n, rfl⟩)

theorem mul_mem {u : I → ι → Op (lin Ω)} (h : ∀ ε > 0, ∀ᶠ n in 𝒰, exc ((diag (u n)).image (X n)) (Y n) ≤ ε) {ξ} (m : ξ ∈ ψ.sub X) :
    (fun i => ψ.toRingHom (fun n => ofOp Ω (u n i)) * ξ i) ∈ ψ.sub Y := by
  obtain ⟨e, l, r⟩ := ψ.exists_errors (fun n => (diag (u n)).image (X n)) Y
  obtain rfl : e = 0 := funext fun i => norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => r ε (h ε p) i)
  refine ψ.sub_le (N := (ψ.sub Y).comap (LinearMap.mulLeft Rᵐᵒᵖ fun i => ψ.toRingHom fun n => ofOp Ω (u n i))).2 (fun x m => ?_) m
  have := l (ψ.mem_sub (x := fun n i => ((ofOp Ω <| u · i) * (x · i)) n) fun n => Lin.Map.mem_image.2 ⟨_, m n, funext fun _ => op_apply ..⟩)
  simp only [map_mul] at this
  simpa [Pi.mul_def] using this

end Limit
end Grand.Transport
