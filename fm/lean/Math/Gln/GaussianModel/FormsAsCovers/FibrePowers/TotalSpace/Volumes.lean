import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Negligible
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late)
open Grand.Volume (Exact ofMap)
open Grand.Toric (points)
open Grand.Chow (of)
open scoped Pointwise Grand.Volume

theorem exists_product_formula {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {e d : ℕ} {B : Numbers E' e} {X : Numbers E (e + d)} {Y : Numbers E d} {f : E' →+ E}
    (base : IsRuzsa X B f) (fibre : IsRuzsa Y X (.id E)) (e0 : 0 < e) (d0 : 0 < d) {A H} (a : IsPolytope A) (a0 : 0 ≤ A) (big : 0 < B.num (of A ^ e)) (h : IsPolytope H)
    (h0 : 0 ≤ H) (pos : 0 < Y.num (of H ^ d)) (lead : 0 < X.num (Chow.map f (of A ^ e) * of H ^ d))
    (null : ∀ D Q, IsPolytope D → IsPolytope Q → 0 ≤ D → 0 ≤ Q → Y.num ((Chow.map f (of D) + of Q) ^ d) = Y.num (of Q ^ d)) :
    ∃ c > 0, ∀ D Q, IsPolytope D → IsPolytope Q →
      Tendsto (fun t : ℕ => X.num (((t : ℝ) • Chow.map f (of D) + of Q) ^ (e + d)) / t ^ e) atTop (𝓝 (c * Y.num (of Q ^ d) * B.num (of D ^ e))) := by
  have lim {Q R} := base.tendsto (Q := Q) (R := R) e0 a a0 big
  have c0 : (0 : ℝ) < (e + d).choose e := mod_cast Nat.choose_pos (by simp)
  obtain ⟨T, eq⟩ : ∃ T : Chow E →ₗ[ℝ] ℝ, ∀ x, X.num (Chow.map f (of A ^ e) * x) = T x := ⟨X.num ∘ₗ .mulLeft ℝ _, fun _ => rfl⟩
  have le {P Q} (p : IsPolytope P) (q : IsPolytope Q) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (z : 0 < T (of P ^ d)) : Y.num (of Q ^ d) ≤ Y.num (of P ^ d) / T (of P ^ d) * T ((of P + of Q) ^ d) := by
    have u := lim a p a0 p0
    have v := lim a (p.add q) a0 (add_nonneg p0 q0)
    rw [eq] at u v
    refine (ge_of_tendsto (((tendsto_const_nhds (x := Y.num (of P ^ d))).div u (by positivity)).mul v) ?_).trans_eq (by rw [Chow.of_add p.toric q.toric]; field_simp)
    filter_upwards [u.eventually_const_lt (mul_pos c0 z), eventually_gt_atTop 0] with t l t0
    have sum : of ((fun G => (t • A) (G.comp f)) + P) = Chow.map f (of (t • A)) + of P := by rw [Chow.of_add ((a.nsmul t).comp f).toric p.toric, Chow.map_of f (a.nsmul t).toric]
    have := fibre _ Q 0 (((a.nsmul t).comp f).add p) q .zero (add_nonneg (fun _ => nsmul_nonneg a0 t _) p0) q0 le_rfl
      (sum ▸ (div_pos_iff_of_pos_right (by positivity)).1 l)
    simp only [sum, Chow.map_id, AlgHom.id_apply, Chow.of_zero, add_zero, null _ P (a.nsmul t) p (nsmul_nonneg a0 t) p0] at this
    exact this.trans_eq (by simp only [Pi.div_apply, Chow.of_add p.toric q.toric, add_assoc]; field_simp)
  replace le {P Q} (p : IsPolytope P) (q : IsPolytope Q) (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (z : 0 < T (of P ^ d)) : Y.num (of Q ^ d) * T (of P ^ d) ≤ Y.num (of P ^ d) * T (of Q ^ d) := by
    have : Continuous fun s : ℝ => T ((s • of P + of Q) ^ d) := by simp only [add_pow, smul_pow, smul_mul_assoc, map_sum, map_smul]; fun_prop
    refine ge_of_tendsto (((this.tendsto' 0 (T (of Q ^ d)) (by simp)).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul _) ((eventually_gt_atTop 0).mono fun t t0 => ?_)
    have := le p (q.nsmul t) p0 (nsmul_nonneg q0 t) z
    rw [of_nsmul_real q, show of P + (t : ℝ) • of Q = (t : ℝ) • ((t : ℝ)⁻¹ • of P + of Q) by rw [smul_add, smul_inv_smul₀ (by positivity)]] at this
    simp only [smul_pow, map_smul, smul_eq_mul, Function.comp] at this ⊢
    generalize T ((_ + _) ^ d) = w at this ⊢
    field_simp at this; exact this
  rw [eq] at lead
  refine ⟨(e + d).choose e * T (of H ^ d) / (Y.num (of H ^ d) * B.num (of A ^ e)), by positivity, fun D Q p q => ?_⟩
  obtain ⟨D, p, p0, u⟩ := exists_nonneg_polytope p
  obtain ⟨Q, q, q0, v⟩ := exists_nonneg_polytope q
  have same : Y.num (of Q ^ d) * T (of H ^ d) = Y.num (of H ^ d) * T (of Q ^ d) := (le h q h0 q0 lead).antisymm <| by
    obtain l | l := le_or_gt (T (of Q ^ d)) 0
    · exact (mul_nonpos_of_nonneg_of_nonpos pos.le l).trans (mul_nonneg (by simpa using num_pow_mul_pow_nonneg Y q q (j := 0) d0) lead.le)
    · exact le q h q0 h0 l
  obtain ⟨c, proj⟩ := exists_projection X B f e0 a a0 big base (R := fun _ => Q) fun _ => q
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at proj
  rw [u, v]
  convert lim p q p0 q0 using 2
  · rw [of_nsmul_real p, map_smul]
  · rw [← eq (of Q ^ d), proj] at same
    rw [proj]; field_simp; linear_combination B.num (of D ^ e) * same

variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₀ : SubField F} {k : SubField Ω} [Exact k₀] [Exact k]
  {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {φ₀ : Flow k₀} {φ : Flow k} {g : J' → J}
  {𝓑 : Compositum (fun b => 𝓕 (g b)) φ₀} {𝓚 : Compositum 𝓕 φ} {R₀ : ∀ b, (𝓕 (g b)).Ruler} {R : ∀ j, (𝓕 j).Ruler}

variable (𝓕 g) in
def expMap : (∀ b, (𝓕 (g b)).E) →+ ∀ j, (𝓕 j).E := .mk' (fun ψ => ∑ b, Pi.single (g b) (ψ b)) (by simp [Pi.single_add, Finset.sum_add_distrib])

theorem Compositum.flow_word (𝓚 : Compositum 𝓕 φ) {t : ℝ} (p : 0 < t) (a : ∀ j, ℕ → Op (𝓕 j).F) :
    OpHom.ofFEmb (φ.emb t) ∘ 𝓚.word a = 𝓚.word fun j => OpHom.ofFEmb ((𝓕 j).φ.emb t) ∘ a j := by
  refine (map_list_prod ((OpHom.ofFEmb (φ.emb t)).toRingHom.compLeft ℕ) _).trans (congrArg _ ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => funext fun n => Op.graph_inj.1 <| show (OpHom.ofFEmb _ _).graph = _ by simp only [Function.comp, Laurent.graph_ofFEmb, 𝓚.flow j p]

theorem Vol.Holds.systems {W X A} {𝓢 : 𝓚.smallness.Stable late W} : Vol.Holds (𝓚.monos 𝓢) X A → Systems k late X
  | ⟨_, r, o, _⟩ => .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))

theorem Smallness.IsBase.hasFewFunctionsInMean_of_isBase {h P κ N v} (b : 𝓚.smallness.IsBase late h P κ N) (le : ∀ Λ, 0 < Λ → h N Λ ≤ v) : HasFewFunctionsInMean k late (P * N) κ v := fun Λ (z : 0 ≤ Λ) => by
  grw [hullIn_mono (b.negligible.systems.mul b.over) b.pos z (le_add_of_nonneg_right zero_le_one), b.eq (by positivity), le _ (by positivity)]

namespace Link
variable (L : Link g 𝓑 𝓚) (𝓢₀ : 𝓑.smallness.Stable late (𝓑.ruler R₀)) (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d₀ d : ℕ}

variable (𝓚 g) in
def restrict : Compositum (fun b => 𝓕 (g b)) φ := ⟨fun b => 𝓚.emb (g b), fun b => 𝓚.const (g b), fun b => 𝓚.flow (g b)⟩

theorem map_word (a) : OpHom.ofFEmb L.σ ∘ 𝓑.word a = (restrict g 𝓚).word a := by
  refine (map_list_prod ((OpHom.ofFEmb L.σ).toRingHom.compLeft ℕ) _).trans (congrArg _ ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => funext fun n => Op.graph_inj.1 <| show (OpHom.ofFEmb _ _).graph = _ by simp only [Function.comp, Laurent.graph_ofFEmb, L.same, restrict]

theorem mono_word {ψ : ∀ b, (𝓕 (g b)).E} {a} (h : ∀ b, (𝓕 (g b)).monos.Mono (ψ b) (a b)) : (𝓚.monos 𝓢).Mono (expMap 𝓕 g ψ) ((restrict g 𝓚).word a) := by
  rw [expMap, AddMonoidHom.mk'_apply, ← Finset.sum_map_toList, Compositum.word]
  induction (Finset.univ : Finset J').toList with
  | nil => exact (𝓚.monos 𝓢).one
  | cons b _ ih => exact (𝓚.monos 𝓢).mul (𝓚.mono_op 𝓢 (h b)) ih

theorem mono_unit (ψ) : (𝓚.monos 𝓢).Mono (expMap 𝓕 g ψ) (OpHom.ofFEmb L.σ ∘ 𝓑.unit ψ) :=
  (L.map_word _).symm ▸ mono_word 𝓢 fun b => ⟨_, (𝓕 (g b)).isUnits.agrees_rep _, rfl⟩

theorem negligible {P} (h : 𝓑.smallness.Negligible late P) : 𝓚.smallness.Negligible late (famMap L.σ P) := by
  have := Compositum.negligible_map (𝓚 := restrict g 𝓚) L.const (fun b => L.same b) h
  obtain ⟨X, x, under⟩ := (restrict g 𝓚).exists_under this
  rw [← Compositum.prod_image] at under
  exact (Smallness.Negligible.prod fun b _ δ d => 𝓚.small_emb (g b) (x b δ d)).under this.systems under

variable (flow : ∀ t > 0, ∀ A : F.Sub Unit, L.σ (φ₀.emb t A) = φ.emb t (L.σ A))
include flow

theorem exists_holds {P} (p : IsPolytope P) (z : 0 ≤ P) :
    ∃ X, Vol.Holds (𝓑.monos 𝓢₀) X (points P) ∧ Vol.Holds (𝓚.monos 𝓢) (famMap L.σ X) (points fun G => P (G.comp (expMap 𝓕 g))) := by
  obtain ⟨s, o, e⟩ := Volume.exists_digits p z
  have (ψ : s) j : ∃ a, (𝓕 (g j)).isUnits.Agrees (ψ.1 j) a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0; exacts [⟨1, e ▸ (𝓕 (g j)).isUnits.agrees_one, by simp⟩, ⟨_, (𝓕 (g j)).isUnits.agrees_rep _, by simp [e]⟩]
  choose a agree one using this
  let w b j n := ofMap (a b j n).1
  have mono {t : ℚ} (p : 0 < t) (b : s) j : (𝓕 (g j)).monos.Mono ((t • b.1) j) (OpHom.ofFEmb ((𝓕 (g j)).φ.emb t) ∘ w b j) :=
    ⟨_, (agree b j).flow (𝓕 (g j)).stable p, funext fun n => by simp only [Function.comp, Volume.ofMap_hom, w]⟩
  choose X r using fun n => Volume.exists_sys k₀ (.image (fun b => 𝓑.word (w b) n) .univ)
  have unit : 𝓑.word (w ⟨0, o⟩) = 1 := List.prod_eq_one (List.forall_mem_map.2 fun _ _ => by ext1; simp [w, one])
  have first := Vol.fills_row (𝓜 := 𝓑.monos 𝓢₀) (a := fun b => 𝓑.word (w b)) (ψ := fun b : s => b.1) (o := ⟨0, o⟩)
    (fun t p b => (𝓑.flow_word (Rat.cast_pos.2 p) _).symm ▸ 𝓑.mono_word 𝓢₀ (mono p b)) unit r
  have second := Vol.fills_row (𝓜 := 𝓚.monos 𝓢) (X := famMap L.σ X) (ψ := fun b : s => expMap 𝓕 g b.1) (a := fun b => (restrict g 𝓚).word (w b)) (o := ⟨0, o⟩)
    (fun t p b => by rw [Compositum.flow_word _ (Rat.cast_pos.2 p), ← map_rat_smul]; exact mono_word 𝓢 (mono p b))
    (by rw [← L.map_word, unit]; ext1; simp) fun n => by simpa only [Finset.image_image, ← L.map_word] using! rep_emb L.const (r n)
  obtain ⟨l, x, y⟩ := (((𝓑.sized 𝓢₀ (𝓑.isRow R₀)).fills_box first p z (by simpa using e)).and <| (𝓚.sized 𝓢 (𝓚.isRow R)).fills_box second (p.comp _) (fun _ => z _) <| by
    rw [Vol.points_comp p (expMap 𝓕 g), ← Set.image_smul_comm _ _ _ (map_rat_smul _ _), ← e, Set.image_add]; congr 1; ext; simp).exists
  refine ⟨Vol.box φ₀ X l, by simpa using x 1 one_pos, ?_⟩
  convert y 1 one_pos using 1
  · ext1 n
    rw [φ.along_one]
    simp only [famMap_apply, Vol.box, map_prod, Flow.along_apply]
    exact Finset.prod_congr rfl fun i _ => by rw [← (X n).sys_source]; simp (disch := positivity) only [sysMap_sys, Flow.flow_sys, flow]
  · simp

theorem isRuzsa (e₀ : 𝓢₀.D = d₀) (e : 𝓢.D = d) : IsRuzsa (𝓚.numbers 𝓢 e) (𝓑.numbers 𝓢₀ e₀) (expMap 𝓕 g) := fun P Q T p q t p0 q0 t0 big => by
  obtain ⟨X, x, x'⟩ := L.exists_holds 𝓢₀ 𝓢 flow p p0
  obtain ⟨V, y, y'⟩ := L.exists_holds 𝓢₀ 𝓢 flow q q0
  obtain ⟨M, f⟩ := (𝓚.sized 𝓢 (𝓚.isRow R)).exists_fills t t0
  replace f : Vol.Holds (𝓚.monos 𝓢) M (points T) := by simpa using f 1 one_pos
  replace big : 0 < Volume.vol (𝓑.numbers 𝓢₀ e₀) P := div_pos big (by positivity)
  have v0 := big.trans_le (Volume.vol_mono _ p (p.add q) (le_add_of_nonneg_right q0))
  have both := Toric.points_add p q ▸ x.mul y
  replace x' := Toric.points_add (p.comp _) t ▸ x'.mul f
  replace y' := Toric.points_add (q.comp _) t ▸ y'.mul f
  obtain ⟨Z, κ, first, second⟩ := 𝓢₀.exists_base₂ x.systems both.systems
  have neg := L.negligible first.negligible
  obtain ⟨S, μ, a, c⟩ := 𝓢.exists_base₂ (neg.systems.mul x'.systems) y'.systems
  obtain ⟨Λ, l, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (Volume.vol (𝓚.numbers 𝓢 e) ((fun G => Q (G.comp (expMap 𝓕 g))) + T)))).exists
  have := HasFewFunctionsInMean.foreign L.const 𝓢₀.rich 𝓢.rich (X := Z * X) (b := Volume.vol (𝓚.numbers 𝓢 e) ((fun G => P (G.comp (expMap 𝓕 g))) + T)) (μ := μ) (by
      change HasFewFunctionsInMean k late (famMap L.σ (Z * X) * (S * M)) _ _
      rw [mul_left_comm, map_mul, mul_assoc]
      exact a.hasFewFunctionsInMean_of_isBase fun Λ l => by grw [𝓢.negligible_mul_le neg x'.systems l.le, 𝓚.hull_holds 𝓢 e ((p.comp _).add t) l x', min_le_left])
    (a.negligible.systems.mul f.systems) (first.negligible.systems.mul x.systems) y.systems first.pos a.pos big v0.le
    (by simp [first.eq big.le, 𝓑.hull_holds 𝓢₀ e₀ p big x]) (by
      rw [mul_assoc]
      exact second.hasFewFunctionsInMean_of_isBase fun Λ l => by simp [second.eq v0.le, 𝓑.hull_holds 𝓢₀ e₀ (p.add q) l both, 𝓑.hull_holds 𝓢₀ e₀ (p.add q) v0 both]) Λ l.le
  change hullIn k late (famMap L.σ V * _) _ _ ≤ _ at this
  rw [mul_left_comm, c.eq l.le, 𝓚.hull_holds 𝓢 e ((q.comp _).add t) l y', min_eq_left le] at this
  simp only [Volume.vol, Chow.of_add (p.comp _).toric t.toric, Chow.of_add (q.comp _).toric t.toric, Chow.of_add p.toric q.toric] at this
  rw [Chow.map_of _ p.toric, Chow.map_of _ q.toric]
  exact ((div_le_iff₀ (by positivity)).1 this).trans_eq (by field_simp)

theorem num_add_eq (e : 𝓢.D = d) (inside : ∀ A : F.Sub Unit, k (L.σ A)) {P T} (p : IsPolytope P) (t : IsPolytope T) (p0 : 0 ≤ P) (t0 : 0 ≤ T) :
    (𝓚.numbers 𝓢 e).num ((Chow.map (expMap 𝓕 g) (of P) + of T) ^ d) = (𝓚.numbers 𝓢 e).num (of T ^ d) := by
  obtain ⟨X, -, x⟩ := L.exists_holds (R₀ := fun b => R (g b)) (Classical.arbitrary _) 𝓢 flow p p0
  obtain ⟨M, f⟩ := (𝓚.sized 𝓢 (𝓚.isRow R)).exists_fills t t0
  replace f : Vol.Holds (𝓚.monos 𝓢) M (points T) := by simpa using f 1 one_pos
  have both := Toric.points_add (p.comp _) t ▸ x.mul f
  obtain ⟨Λ, l, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (Volume.vol (𝓚.numbers 𝓢 e) ((fun G => P (G.comp (expMap 𝓕 g))) + T)))).exists
  have := 𝓢.le_of_under (.of_zero ((x.systems.and f.systems).mono fun n o C c Λ l => by
    rw [Pi.mul_apply, mul_rotate, Sys.hull_mul_const 𝓢.rich (o.2.mul c).source ⟨o.1.source, by simpa [famMap_apply, sysMap] using inside _, o.1.pos⟩ l]; simp)) both.systems f.systems l.le
  grw [𝓚.hull_holds 𝓢 e ((p.comp _).add t) l both, 𝓚.hull_holds 𝓢 e t l f, min_eq_left le, min_le_left] at this
  rw [Chow.map_of _ p.toric, ← Chow.of_add (p.comp _).toric t.toric]
  exact (div_left_inj' (by positivity)).1 (this.antisymm (Volume.vol_mono _ t ((p.comp _).add t) (le_add_of_nonneg_left fun _ => p0 _)))

end Link
end FormsAsCovers.Powers
