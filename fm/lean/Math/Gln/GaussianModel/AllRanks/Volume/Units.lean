import Gln.GaussianModel.AllRanks.Volume.StableMultiplicities
import Gln.GaussianModel.AllRanks.Volume.SectionModule
import Gln.GaussianModel.AllRanks.Heights.Embeddings

noncomputable section

namespace Grand.Volume

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Variety MulOpposite _root_.Grand.Count Filter Topology Toric
open Lower (pairSys)
open Submodule (span subset_span)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I E : Type} [AddCommGroup E] [Module ℚ E]

structure IsUnits (φ : Scaling k) (H : Count.Sizes k) (𝒰 : Ultrafilter I) (u : E → I → InvertibleMatrixClass Ω) : Prop where
  bounded {h : Height k ⊤} : h ∈ H → ∀ ψ, h.matrixSizes.Bounded 𝒰 (u ψ)
  add {h : Height k ⊤} : h ∈ H → ∀ ψ χ, h.matrixSizes.Agree 𝒰 (u (ψ + χ)) fun n => u ψ n * u χ n
  flow {h : Height k ⊤} : h ∈ H → ∀ ψ (t : ℚ), 0 < t → h.matrixSizes.Agree 𝒰 (u (t • ψ)) fun n => InvertibleMatrixClass.emb (φ.emb t) (u ψ n)

variable {φ : Scaling k} {H : Count.Sizes k} {𝒰 : Ultrafilter I} {u : E → I → InvertibleMatrixClass Ω} {h : Height k ⊤} {ψ χ : E} {a b : I → Auto Ω} {s t δ T : ℝ} {d : ℕ}

def IsUnits.Agrees (_ : IsUnits φ H 𝒰 u) (ψ : E) (a : I → Auto Ω) : Prop := ∀ h ∈ H, h.matrixSizes.Agree 𝒰 (fun n => matrixClass (a n)) (u ψ)

namespace IsUnits

variable (U : IsUnits φ H 𝒰 u)

theorem agrees_rep (ψ : E) : U.Agrees ψ fun n => (u ψ n).rep := fun _ m => by simpa using (U.add m ψ 0).trans (U.add m ψ 0).symm

theorem agrees_one : U.Agrees 0 1 := fun h m => by
  have a : h.matrixSizes.Agree 𝒰 (fun n => u 0 n / u 0 n) fun _ => 1 := by simpa [Grand.Sizes.Agree] using U.agrees_rep 0 h m
  exact a.symm.trans (by simpa [Grand.Sizes.Agree, div_div] using U.add m 0 0)

variable {U}

theorem Agrees.mul (p : U.Agrees ψ a) (q : U.Agrees χ b) : U.Agrees (ψ + χ) (a * b) := fun h m => by
  have e {X Y : I → InvertibleMatrixClass Ω} := h.agree_matrixSizes (l := 𝒰) (X := X) (Y := Y) (by simp) (by simp)
  have t := (e.1 (p h m)).add (e.1 (q h m))
  rw [add_zero] at t
  refine (e.2 (squeeze_zero (by simp) (fun n => ?_) t)).trans (U.add m ψ χ).symm
  rw [InvertibleMatrixClass.map_mul _ InvertibleMatrixClass.over_top InvertibleMatrixClass.over_top, InvertibleMatrixClass.map_matrixClass _ trivial, InvertibleMatrixClass.map_matrixClass _ trivial, InvertibleMatrixClass.map_matrixClass _ trivial, Pi.mul_apply, Auto.map_mul _ trivial trivial]
  exact disc_comp ..

theorem Agrees.inv (p : U.Agrees ψ a) : U.Agrees (-ψ) a⁻¹ := fun h m => by
  have e := (U.add m (-ψ) ψ).symm
  rw [neg_add_cancel] at e
  replace e : h.matrixSizes.Agree 𝒰 (u (-ψ)) fun n => (u ψ n)⁻¹ := by simpa [Grand.Sizes.Agree] using e.trans (U.agrees_one h m).symm
  simpa using (p h m).inv.trans e.symm

end IsUnits

variable [Complete Ω]

theorem tiltedCostHeight_eq (z : 0 ≤ T) {β : Type} [Finite β] (A : Ω.Sub β) : Lower.tiltedCostHeight h T rfl A = tiltHt T (h.emb A) := by simp [abs_of_nonneg z]

variable [Exact k]

theorem size_flow (e : φ.Scales h) (p : 0 < t) {x : InvertibleMatrixClass Ω} (l : h.matrixSizes x s δ) : h.matrixSizes (InvertibleMatrixClass.emb (φ.emb t) x) (t * s) δ := by
  obtain ⟨a, rfl⟩ := x.exists_rep
  rw [InvertibleMatrixClass.emb_matrixClass, h.matrixSizes_matrixClass_iff, Auto.graph_hom]
  refine ⟨trivial, (hasSize_of_scale p fun Λ z => ?_).2 (h.matrixSizes_matrixClass_iff.1 l).2⟩
  generalize a.1.graph = A
  obtain ⟨Φ, q, c⟩ := Exact.packings (k := k) (Unit ⊕ Unit)
  obtain ⟨S, n, o⟩ := Site.exists_large (eventually_on A)
  obtain ⟨g, o'⟩ := exists_on_compl n Φ
  have key {A : Ω.Sub (Unit ⊕ Unit)} (o : On S A) {Λ} (z : 0 ≤ Λ) : tiltHt Λ (h.emb (pack (perm g Φ) A)) = tiltHt Λ (h.emb A) / 2 := by
    let σ := h.emb.total
    have := tiltHt_pack (X := σ A) z ((q.perm g).hom σ.toHom) (h.neutral (k.perm_mem g c)) ⟨S, σ.on o, σ.on o'⟩
    rw [← Hom.map_pack] at this
    exact this.trans (by norm_num; rfl)
  have := e (pack (perm g Φ) A) p z
  rw [Hom.map_pack, φ.emb_const t (k.perm_mem g c), key o z, key ((φ.emb t).on o) (by positivity)] at this
  linarith

theorem within_flow (e : φ.Scales h) (p : 0 < t) {x : I → InvertibleMatrixClass Ω} (l : h.matrixSizes.Within 𝒰 x s) : h.matrixSizes.Within 𝒰 (fun n => InvertibleMatrixClass.emb (φ.emb t) (x n)) (t * s) :=
  fun ε q => (l.eventually (lt_add_of_pos_right s (div_pos q p)) q).mono fun _ l => by simpa [mul_add, mul_div_cancel₀ _ p.ne'] using size_flow e p l

theorem tilt_pairSys (x : InvertibleMatrixClass Ω) (z : 0 ≤ T) : h.tilt (pairSys k x) T = tiltHt T (h.emb x.graph) := by
  rw [← Lower.sys_tiltedCostHeight h z rfl, Lower.cost_sys_pairSys_eq_graph (Exact.rich k), tiltedCostHeight_eq z]

theorem tilt_le_of_spans {β : Type} [Fintype β] {g : β → Ω.Map Unit Unit} {X : Sys Ω} (r : Lower.Spans k X g) {o} (i : IsUnit (g o)) (z : 0 ≤ T) :
    H.tilt X T ≤ ∑ b, ∑ h ∈ H, tiltHt T (h.emb (g b).graph) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun h _ => ?_
  simp only [← Lower.sys_tiltedCostHeight h z rfl, ← tiltedCostHeight_eq z, (r.cost_over_top_and_sys_eq_rels (Exact.rich k) i).2]
  generalize Lower.tiltedCostHeight h T rfl = c
  have := c.rels_comp (g := fun _ : Unit => 1) (fun _ => ()) g
  rw [c.const (A := Lower.rels fun _ : Unit => 1) (by simp [Lower.rels_unit])] at this
  simpa only [one_mul, zero_add] using this

theorem eventually_tiltHt_le {x : I → InvertibleMatrixClass Ω} (l : ∀ h ∈ H, h.matrixSizes.Within 𝒰 x s) (z : 0 ≤ T) (lt : H.card * s < t) :
    ∀ᶠ n in 𝒰, ∑ h ∈ H, tiltHt T (h.emb (x n).graph) ≤ t := by
  obtain ⟨ε, e, le⟩ := (ContinuousAt.eventually_lt (f := fun ε => H.card * (s + ε + T * ε)) (g := fun _ => t) (x₀ := 0) (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  filter_upwards [H.eventually_all.2 fun h m => l h m ε e] with n l
  grw [← le, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun h m => (h.matrixSizes_matrixClass_iff.1 ((x n).matrixClass_rep.symm ▸ l h m)).2.tiltHt_le z

theorem within_pairSys {x : I → InvertibleMatrixClass Ω} (l : ∀ h ∈ H, h.matrixSizes.Within 𝒰 x s) (z : 0 ≤ T) (lt : H.card * s < t) : H.Within 𝒰 (fun n => pairSys k (x n)) T t :=
  (eventually_tiltHt_le l z lt).mono fun _ l => ⟨Lower.over_pairSys (Exact.rich k) _, by simpa only [Count.Sizes.tilt, tilt_pairSys _ z]⟩

variable [Products Ω] {X : Sys Ω} {S : Finset (Op Ω)}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

theorem ofMap_copy (g) (a : Auto Ω) : ofMap (Auto.copy g a).1 = g • ofMap a.1 := Op.graph_inj.1 (by simp only [graph_ofMap, Op.graph_smul, Auto.graph_copy])

theorem ofMap_hom (σ : SitedFieldEmbedding Ω Ω) (a : Auto Ω) : ofMap (Auto.hom σ.toHom a).1 = OpHom.ofFEmb σ (ofMap a.1) :=
  Op.graph_inj.1 (by simp only [graph_ofMap, graph_ofFEmb, Auto.graph_hom])

variable (k) in
theorem rep_pairSys (a : Auto Ω) : Rep k (pairSys k (matrixClass a)) (1 ∪ {ofMap a.1}) := by
  obtain ⟨g, e⟩ := matrixClass_eq_iff.1 (matrixClass a).matrixClass_rep
  replace e : g • ofMap (matrixClass a).rep.1 = ofMap a.1 := Op.graph_inj.1 (by simpa only [graph_ofMap, Op.graph_smul])
  convert (Rep.of_spans (Lower.spans_pairSys (Exact.rich k) (matrixClass a))).copy g
  ext; simp [Finset.mem_smul_finset, e, eq_comm, or_comm]

theorem Rep.map (r : Rep k X S) (σ : SitedFieldEmbedding Ω Ω) (c : ∀ A : Ω.Sub (Unit ⊕ Unit), k A → σ A = A) : Rep k (sysMap σ X) (S.image (OpHom.ofFEmb σ)) := by
  have e a : OpHom.ofFEmb σ (ι a) = ι a := Op.graph_inj.1 ((graph_ofFEmb ..).trans (c _ ((const_iff k).2 ⟨a, rfl⟩)))
  let f : Op Ω →ₗ[(K)ᵐᵒᵖ] Op Ω := ⟨⟨OpHom.ofFEmb σ, by simp⟩, by simp [e]⟩
  have t (S : Finset (Op Ω)) : (sp K S).map f = sp K (S.image (OpHom.ofFEmb σ)) := by rw [Submodule.map_span, sp, Finset.coe_image]; rfl
  obtain ⟨z, p, n, ⟨x, c, rfl, ker⟩, a, s⟩ := r
  refine ⟨OpHom.ofFEmb σ z, p, n, ⟨OpHom.ofFEmb σ x, c, ?_, ?_⟩, Finset.forall_mem_image.2 fun s m t n => OpHom.apart _ (a s m t n), ?_⟩
  · rw [sysMap_sys, ← range_ofFEmb, e]; exact congrArg _ (Op.ker_map _).symm
  · rw [← e c, ← map_mul]; exact (Op.ker_map _).trans (ker ▸ (Op.ker_map _).symm)
  · simpa only [t, Finset.image_mul, Finset.image_singleton, e] using congrArg (Submodule.map f) s

namespace IsUnits

variable (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d)

include 𝓢 in
variable {U} in
theorem Agrees.flow (p : U.Agrees ψ a) {t : ℚ} (z : 0 < t) : U.Agrees (t • ψ) fun n => Auto.hom (φ.emb t).toHom (a n) := fun h m => by
  have w := within_flow (t := t) (𝓢.scales h m) (mod_cast z) (Grand.Sizes.within_zero.2 (p h m))
  have i (x : InvertibleMatrixClass Ω) : InvertibleMatrixClass.emb (φ.emb t) x⁻¹ = (InvertibleMatrixClass.emb (φ.emb t) x)⁻¹ := by
    obtain ⟨a, rfl⟩ := x.exists_rep; rw [← matrixClass_inv, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, map_inv, matrixClass_inv]
  refine Grand.Sizes.Agree.trans ?_ (U.flow m ψ t z).symm
  simpa only [Grand.Sizes.Agree, div_eq_mul_inv, map_mul, i, InvertibleMatrixClass.emb_matrixClass, mul_zero, Grand.Sizes.within_zero] using w

include U 𝓢 in
theorem exists_size {P : Val E → ℝ} (p : IsPolytope P) : ∃ s, ∀ ψ ∈ points P, ∀ t : ℚ, 0 ≤ t → ∀ h ∈ H, h.matrixSizes.Within 𝒰 (u (t • ψ)) (t * s) := by
  obtain ⟨V, a, b⟩ := isPolytope_iff.1 p
  obtain ⟨s, l⟩ := (V.eventually_all.2 fun ψ _ => H.eventually_all.2 fun h m => let ⟨s, w⟩ := U.bounded m ψ; (eventually_ge_atTop s).mono fun _ => w.mono).exists
  refine ⟨s, points_eq a b ▸ convexHull_min (t := {ψ | ∀ t : ℚ, 0 ≤ t → ∀ h ∈ H, h.matrixSizes.Within 𝒰 (u (t • ψ)) (t * s)}) (fun ψ v t z h m => ?_) ?_⟩
  · obtain rfl | z := z.eq_or_lt
    · simpa using (U.agrees_one h m).symm.within (.const h.matrixSizes.one)
    · exact (U.flow m ψ t z).within (within_flow (𝓢.scales h m) (mod_cast z) (l ψ v h m))
  · intro ψ p χ q a b a0 b0 e t z h m
    convert (U.add m _ _).within ((p _ (mul_nonneg z a0) h m).mul (q _ (mul_nonneg z b0) h m)) using 1
    · congr 1; module
    · rw [← add_mul, ← Rat.cast_add, ← mul_add, e, mul_one]

def monos [Unbounded (𝒰 : Filter I)] : Monos E (counter 𝓢) where
  Mono ψ x := ∃ a, U.Agrees ψ a ∧ (fun n => ofMap (a n).1) = x
  exists_mono ψ := ⟨_, _, U.agrees_rep ψ, rfl⟩
  mul := by rintro _ _ _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩; exact ⟨_, p.mul q, rfl⟩
  inv := by rintro _ _ ⟨a, p, rfl⟩; exact ⟨_, ⟨_, p.inv, rfl⟩, by simp [funext_iff, ← map_mul]⟩
  copy := by rintro _ _ ⟨a, p, rfl⟩ g; exact ⟨fun n => Auto.copy (g n) (a n), by simpa [Agrees] using p, funext fun _ => ofMap_copy ..⟩
  zero := by
    rintro _ ⟨a, p, rfl⟩
    exact .of_small <| (tendsto_small 𝓢 (l := pure ()) (Z := fun _ n => 1 ∪ {ofMap (a n).1}) (fun _ n => rep_pairSys k (a n)) (fun _ _ => Finset.subset_union_left) fun δ z =>
      within_pairSys (fun h m => ((p h m).trans (U.agrees_one h m).symm).within (.const h.matrixSizes.one)) zero_le_one (by simpa)).frequently <|
        .of_forall fun _ => ⟨1, .one, .of_le fun n => by simp⟩

end IsUnits

end Grand.Volume
