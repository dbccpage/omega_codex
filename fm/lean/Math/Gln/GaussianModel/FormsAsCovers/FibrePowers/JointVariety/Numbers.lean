import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Volumes
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.Negligible
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Op OpHom Products graph_ofFEmb)
open Grand.Variety (late)
open Grand.Volume (Exact ofMap)
open Grand.Toric (points)
open Grand.Chow (of)
open scoped Pointwise Grand.Volume

theorem exists_smul_of_ratio {E : Type} [AddCommGroup E] [Module ℚ E] {d : ℕ} (Y Z : Numbers E d) (pos : 0 < d) {A} (a : IsPolytope A) (a0 : 0 ≤ A) (big : 0 < Volume.vol Z A)
    (h : ∀ P Q, IsPolytope P → IsPolytope Q → 0 ≤ P → 0 ≤ Q → 0 < Volume.vol Z P → Volume.vol Y Q ≤ Volume.vol Y P / Volume.vol Z P * Volume.vol Z (P + Q)) :
    ∃ c : ℝ, Y.num = c • Z.num := by
  have key {P Q} (p : IsPolytope P) (q : IsPolytope Q) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (big : 0 < Volume.vol Z P) : Volume.vol Y Q ≤ Volume.vol Y P / Volume.vol Z P * Volume.vol Z Q := by
    have : Continuous fun s : ℝ => Z.num ((s • of P + of Q) ^ d) / d.factorial := by simp only [add_pow, smul_pow, smul_mul_assoc, map_sum, map_smul]; fun_prop
    refine ge_of_tendsto (((this.tendsto' 0 (Volume.vol Z Q) (by simp [Volume.vol])).comp tendsto_cast_zero).const_mul _) (eventually_mem_nhdsWithin.mono fun s (s0 : 0 < s) => ?_)
    have e (Y : Numbers E d) : Volume.vol Y ((s : ℝ) • P) = s ^ d * Volume.vol Y P := by simp [Volume.vol, Chow.of_ratCast_smul p.toric, smul_pow, mul_div_assoc]
    have := h _ Q (p.ratCast_smul s0.le) q (smul_nonneg (by positivity) p0) q0 (by rw [e]; positivity)
    rwa [e, e, mul_div_mul_left _ _ (by positivity), Volume.vol.eq_1 Z (_ + _), Chow.of_add (p.toric.ratCast_smul s) q.toric, Chow.of_ratCast_smul p.toric] at this
  refine ⟨Volume.vol Y A / Volume.vol Z A, Numbers.eq_smul fun P p => ?_⟩
  obtain ⟨Q, q, q0, e⟩ := exists_nonneg_polytope p
  have nonneg (Y : Numbers E d) : 0 ≤ Volume.vol Y Q := div_nonneg (by simpa using num_pow_mul_pow_nonneg Y q q (j := 0) pos) (by simp)
  rw [e, ← div_left_inj' (show (d.factorial : ℝ) ≠ 0 by positivity), mul_div_assoc]
  refine (key a q a0 q0 big).antisymm ?_
  obtain z | l := (nonneg Z).eq_or_lt
  · rw [← z, mul_zero]; exact nonneg Y
  · grw [key q a q0 a0 l]; exact le_of_eq (by field_simp)

structure Factor.Maps (𝓕 𝓕' : Factor) (γ : SitedFieldEmbedding 𝓕.F 𝓕'.F) (f : 𝓕.E → 𝓕'.E) : Prop where
  negligible {Z : ℕ → Sys 𝓕.F} : 𝓕.H.Negligible late Z → 𝓕'.H.Negligible late fun n => sysMap γ (Z n)
  agrees {ψ : 𝓕.E} {a : ℕ → Auto 𝓕.F} : 𝓕.isUnits.Agrees ψ a → 𝓕'.isUnits.Agrees (f ψ) fun n => Auto.hom γ.toHom (a n)

namespace Compositum
variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₀ : SubField F} {k : SubField Ω} [Exact k₀] [Exact k] {σ : SitedFieldEmbedding F Ω}
  {J₀ J : Type} [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J] {𝓕₀ : J₀ → Factor} {𝓕 : J → Factor} {φ₀ : Flow k₀} {φ : Flow k} {𝓚₀ : Compositum 𝓕₀ φ₀}
  {𝓚 : Compositum 𝓕 φ} {R₀ : ∀ j, (𝓕₀ j).Ruler} {R : ∀ j, (𝓕 j).Ruler} (𝓢₀ : 𝓚₀.smallness.Stable late (𝓚₀.ruler R₀)) (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R))
  {f : (∀ j, (𝓕₀ j).E) →+ ∀ j, (𝓕 j).E} {d : ℕ}

variable (𝓚₀ 𝓚 σ f) in
structure Maps : Prop where
  const {ι : Type} [Finite ι] {A : F.Sub ι} : k₀ A → k (σ A)
  flow {ι : Type} [Finite ι] {t : ℝ} : 0 < t → ∀ A : F.Sub ι, σ (φ₀.emb t A) = φ.emb t (σ A)
  factor (i : J₀) : ∃ j γ g, (𝓕₀ i).Maps (𝓕 j) γ g ∧ (∀ {ι : Type} [Finite ι] (A : (𝓕₀ i).F.Sub ι), σ (𝓚₀.emb i A) = 𝓚.emb j (γ A)) ∧
    ∀ ψ, f (Pi.single i ψ) = Pi.single j (g ψ)

namespace Maps
variable (h : Maps σ 𝓚₀ 𝓚 f)
include h

theorem negligible {Z} (z : 𝓚₀.smallness.Negligible late Z) : 𝓚.smallness.Negligible late (famMap σ Z) := by
  let 𝓚₁ : Compositum 𝓕₀ φ := ⟨fun j => σ.comp (𝓚₀.emb j), fun j _ _ _ m => h.const (𝓚₀.const j m), fun j _ _ _ p X => (congrArg (σ ·) (𝓚₀.flow j p X)).trans (h.flow p _)⟩
  replace z := negligible_map (𝓚 := 𝓚₁) h.const (fun _ _ => rfl) z
  obtain ⟨X, x, under⟩ := 𝓚₁.exists_under z
  refine Smallness.Negligible.under ?_ z.systems under
  rw [← prod_image]
  refine .prod fun i _ δ p => ?_
  obtain ⟨j, γ, _, m, e, -⟩ := h.factor i
  convert 𝓚.small_emb j (m.negligible (x i) δ p) with n
  rw [image_apply, ← (X i n).sys_source]; simp only [sysMap_sys, ← e]; rfl

theorem mono {ψ : ∀ j, (𝓕₀ j).E} {a} (m : ∀ j, (𝓕₀ j).monos.Mono (ψ j) (a j)) : (𝓚.monos 𝓢).Mono (f ψ) (OpHom.ofFEmb σ ∘ 𝓚₀.word a) := by
  rw [← Finset.univ_sum_single ψ, ← Finset.sum_map_toList, word]
  induction (Finset.univ : Finset J₀).toList with
  | nil => convert (𝓚.monos 𝓢).one <;> simp
  | cons i l ih =>
    obtain ⟨j, γ, g, maps, e, eq⟩ := h.factor i
    obtain ⟨b, agree, same⟩ := m i
    convert (𝓚.monos 𝓢).mul (𝓚.mono_op 𝓢 (j := j) ⟨_, maps.agrees agree, rfl⟩) ih using 1
    · simp [eq]
    · ext1 n
      simp only [List.map_cons, List.prod_cons, Function.comp, Pi.mul_apply, map_mul, ← same]
      exact congrArg (· * _) (Op.graph_inj.1 (by
        rw [show ofMap (Auto.hom γ.toHom (b n)).1 = OpHom.ofFEmb γ (ofMap (b n).1) from
          Op.graph_inj.1 (by simp only [Volume.graph_ofMap, graph_ofFEmb, Auto.graph_hom])]
        simp only [op, graph_ofFEmb, e]))

theorem exists_holds {P} (p : IsPolytope P) (z : 0 ≤ P) :
    ∃ X, Vol.Holds (𝓚₀.monos 𝓢₀) X (points P) ∧ Vol.Holds (𝓚.monos 𝓢) (famMap σ X) (points fun G => P (G.comp f)) := by
  obtain ⟨s, o, digits⟩ := Volume.exists_digits p z
  have (ψ : s) (j) : ∃ a, (𝓕₀ j).isUnits.Agrees (ψ.1 j) a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0; exacts [⟨1, e ▸ (𝓕₀ j).isUnits.agrees_one, by simp⟩, ⟨_, (𝓕₀ j).isUnits.agrees_rep _, by simp [e]⟩]
  choose a agree one using this
  let w (ψ : s) := 𝓚₀.word fun j n => ofMap (a ψ j n).1
  have unit : w ⟨0, o⟩ = 1 := List.prod_eq_one (List.forall_mem_map.2 fun j _ => funext fun n => by simp [one ⟨0, o⟩ j rfl])
  have flows {t : ℚ} (t0 : 0 < t) (ψ : s) : ∃ b, (∀ j, (𝓕₀ j).monos.Mono ((t • ψ.1) j) (b j)) ∧ OpHom.ofFEmb (φ₀.emb t) ∘ w ψ = 𝓚₀.word b :=
    ⟨_, fun j => ⟨_, (agree ψ j).flow (𝓕₀ j).stable t0, funext fun n => by simp only [Function.comp, Volume.ofMap_hom]⟩, 𝓚₀.flow_word (Rat.cast_pos.2 t0) _⟩
  choose X rep using fun n => Volume.exists_sys k₀ (Finset.univ.image (w · n))
  have first := Vol.fills_row (𝓜 := 𝓚₀.monos 𝓢₀) (ψ := ((↑) : s → _)) (fun t t0 ψ => have ⟨_, m, e⟩ := flows t0 ψ; e ▸ 𝓚₀.mono_word 𝓢₀ m) unit rep
  have second := Vol.fills_row (𝓜 := 𝓚.monos 𝓢) (X := famMap σ X) (ψ := fun ψ : s => f ψ) (a := fun ψ => OpHom.ofFEmb σ ∘ w ψ) (o := ⟨0, o⟩) (fun t t0 ψ => by
    obtain ⟨_, m, e⟩ := flows t0 ψ
    convert h.mono 𝓢 m using 1
    · exact (map_rat_smul f ..).symm
    · rw [← e]; exact funext fun n => Op.graph_inj.1 (by simp [h.flow (Rat.cast_pos.2 t0)])) (by simp [unit])
    fun n => by simpa only [Finset.image_image] using! rep_emb h.const (rep n)
  obtain ⟨l, x, y⟩ := (((𝓚₀.sized 𝓢₀ (𝓚₀.isRow R₀)).holds_box first p z (by simpa using digits)).and
    ((𝓚.sized 𝓢 (𝓚.isRow R)).holds_box second (p.comp f) (fun _ => z _) (by
      rw [Vol.points_comp p, ← Set.image_smul_comm f (2 : ℚ) _ (map_rat_smul f 2), ← digits, Set.image_add, Set.image_eq_range f s]; rfl))).exists
  refine ⟨_, x, ?_⟩
  convert y with n
  ext1 n
  simp only [famMap_apply, Vol.box, map_prod, Flow.along_apply]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← (X n).sys_source]; simp only [sysMap_sys, Flow.flow_sys, h.flow (show (0 : ℝ) < ((2 ^ (i + 1))⁻¹ : ℚ) by positivity)]

end Maps

theorem exists_num_map (h : Maps σ 𝓚₀ 𝓚 f) (e₀ : 𝓢₀.D = d) (e : 𝓢.D = d) (pos : 0 < d) : ∃ c : ℝ, ((𝓚.numbers 𝓢 e).comap f).num = c • (𝓚₀.numbers 𝓢₀ e₀).num := by
  refine exists_smul_of_ratio _ _ pos (.sum fun j _ => isPolytope_lift (R₀ j).polytope) (Finset.sum_nonneg fun j _ _ => (R₀ j).nonneg _)
    (one_pos.trans_eq (𝓚₀.vol_ruler 𝓢₀ e₀).symm) fun P Q p q p0 q0 big => ?_
  obtain ⟨X, x, x'⟩ := h.exists_holds 𝓢₀ 𝓢 p p0
  obtain ⟨V, y, y'⟩ := h.exists_holds 𝓢₀ 𝓢 q q0
  have o {X A} : Vol.Holds (𝓚₀.monos 𝓢₀) X A → Systems k₀ late X := fun ⟨_, r, o, _⟩ => .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))
  have map {N} (x : Systems k₀ late N) : Systems k late (famMap σ N) := x.mono fun _ => over_emb h.const
  have comap {P} (p : IsPolytope P) : Volume.vol ((𝓚.numbers 𝓢 e).comap f) P = Volume.vol (𝓚.numbers 𝓢 e) fun G => P (G.comp f) := by
    simp [Volume.vol, Chow.map_of f p.toric]
  have v0 := big.trans_le (Volume.vol_mono _ p (p.add q) (le_add_of_nonneg_right q0))
  obtain ⟨Z, κ, first, second⟩ := 𝓢₀.exists_base₂ (o x) ((o x).mul (o y))
  have neg := h.negligible first.negligible
  obtain ⟨S, μ, a, c⟩ := 𝓢.exists_base₂ (neg.systems.mul (map (o x))) (map (o y))
  have both {Λ} (l : 0 < Λ) := (second.eq l.le).trans (𝓚₀.hull_holds 𝓢₀ e₀ (p.add q) l (Toric.points_add p q ▸ x.mul y))
  obtain ⟨Λ, l, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (Volume.vol ((𝓚.numbers 𝓢 e).comap f) Q))).exists
  rw [← min_eq_left le, comap q, comap p, ← 𝓚.hull_holds 𝓢 e (q.comp f) l y', ← c.eq l.le, mul_comm S]
  refine HasFewFunctionsInMean.foreign h.const 𝓢₀.rich 𝓢.rich (X := Z * X) (fun L (z : 0 ≤ L) => ?_) a.negligible.systems (first.negligible.systems.mul (o x)) (o y) first.pos a.pos big v0.le
    (by simp [first.eq big.le, 𝓚₀.hull_holds 𝓢₀ e₀ p big x]) (fun L (z : 0 ≤ L) => ?_) Λ l.le
  · change hullIn k late (famMap σ (Z * X) * _) μ L ≤ _
    have l : 0 < L + 1 := by positivity
    grw [mul_comm, map_mul, hullIn_mono (a.negligible.systems.mul a.over) a.pos z (le_add_of_nonneg_right zero_le_one), a.eq l.le,
      𝓢.negligible_mul_le neg (map (o x)) l.le, 𝓚.hull_holds 𝓢 e (p.comp f) l x', min_le_left]
  · rw [mul_assoc, both v0, min_self]
    obtain rfl | z := z.eq_or_lt
    exacts [by simpa using v0.le, (both z).trans_le (min_le_left ..)]

end Compositum
end FormsAsCovers.Powers
