import Gln.GaussianModel.FiniteCovers.Algebraicity.LangTheorem.Flow
import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.VectorDimensionBound
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Lang
open Shtuka₂ Shtuka₂.Count FiniteCoverTheory.Flags DivisibilityMarkings.Packing DivisibilityMarkings.Fibre Filter
open scoped Pointwise

variable {I : Index} {φ ψ : Fibre I} {A B : FinAb I}

def IsSmallFiniteAbelian (A : FinAb I) : Prop := ∃ r : I → ℕ, (I.Tame fun i => r i) ∧ ∀ i, FewRoots (A i) (r i)

theorem IsSmallFiniteAbelian.prod : IsSmallFiniteAbelian A → IsSmallFiniteAbelian B → IsSmallFiniteAbelian (A.prod B) := fun ⟨r, s, h⟩ ⟨r', t, k⟩ =>
  ⟨r + r', by simpa using s.add t, fun i c p => by
    refine le_of_eq_of_le ?_ ((Nat.mul_le_mul (h i c p) (k i c p)).trans (pow_add ..).ge)
    rw [← Set.ncard_prod]
    exact congrArg _ (Set.ext fun _ => Prod.ext_iff)⟩

theorem IsSmallFiniteAbelian.pow (n : I.N) : IsSmallFiniteAbelian A → IsSmallFiniteAbelian (A.pow n) := fun ⟨r, s, h⟩ =>
  ⟨r * n.out, by simpa using s.mul n.is_out.tame, fun i c p => by
    have k : {x : Fin (n.out i) → A i | c • x = 0} ≃ (Fin (n.out i) → {z : A i | c • z = 0}) :=
      (Equiv.subtypeEquivRight fun _ => funext_iff).trans (.subtypePiEquivPi (p := fun _ z => c • z = 0))
    rw [← Nat.card_coe_set_eq, Nat.card_congr k, Nat.card_fun, Nat.card_fin, Pi.mul_apply, pow_mul]
    exact Nat.pow_le_pow_left (h i c p) _⟩

theorem exists_sheared_bar {S : System} (hS : S.Exact) {X κ : Type} [AddCommGroup X] [Finite X] [Fintype κ] [Nonempty κ]
    (f : X → X) (y z : κ → S.Flag X) : ∃ j, S.sheared f (bar y) (bar z) ≤ S.sheared f (y j) (z j) := by
  obtain ⟨j, h⟩ := Finite.exists_max fun j => S.sheared f (y j) (z j)
  have m := Isometry.of_dist_eq (S.dist_move (gate f))
  have c : Continuous fun p : S.Flag X × S.Flag X => S.oplus p.1 p.2 :=
    ((((S.embed_inl X X).continuous_map).comp continuous_fst).cadd
      (((S.embed_inr X X).continuous_map).comp continuous_snd)).congr fun p => (S.oplus_eq_map p.1 p.2).symm
  refine ⟨j, bar_rel (fun a b => S.sheared f a b ≤ _) (isClosed_le ((m.continuous.comp c).dist c) continuous_const)
    (fun _ _ a _ _ b t => ?_) h⟩
  rw [System.sheared, oplus_chord hS, m.map_chord]
  exact (dist_chord_le ..).trans ((add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.2 t.2.2))
    (mul_le_mul_of_nonneg_left b t.2.1)).trans_eq (by ring))

theorem bar_le_bar {m : I → ℕ} {y z : ∀ i, Fin (m i + 1) → (φ.S i).Flag (A i)} {Y Z : φ.State A} (hY : Y.RepresentsState fun i => bar (y i))
    (hZ : Z.RepresentsState fun i => bar (z i))
    (h : ∀ j : ∀ i, Fin (m i + 1), ∃ Y Z : φ.State A, (Y.RepresentsState fun i => y i (j i)) ∧ (Z.RepresentsState fun i => z i (j i)) ∧ Y ≤ Z) : Y ≤ Z := by
  choose j le using fun i => exists_sheared_bar (φ.exact i) (fun x => x) (y i) (z i)
  obtain ⟨_, _, a, b, k⟩ := h j
  refine State.le_iff_mor.2 <| (Flag.RepresentsFlag.mor_iff hY hZ).2 <| ((Flag.RepresentsFlag.mor_iff a b).1 (State.le_iff_mor.1 k)).of_le <| .of_forall fun i => ?_
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [dist_nonneg, le i]

theorem log_le_log_nat {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
  obtain rfl | p := m.eq_zero_or_pos
  · simpa using Real.log_natCast_nonneg _
  exact Real.log_le_log (mod_cast p) (mod_cast h)

theorem exists_size (Ξ : ∀ i, Finset (A i)) : ∃ c, I.IsTameRepresentative (fun i => Real.log (Ξ i).card / I.U i) c :=
  ⟨_, Index.Tame.is <| A.tame.of_le <| .of_forall fun i => by
    have := I.U_pos i
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (log_le_log_nat ((Set.ncard_coe_finset _).ge.trans (Set.ncard_le_card _))) this.le⟩

theorem count {z : ∀ i, ℝ → (φ.S i).Flag (A i)} {Z : (I → ℝ) → φ.State A} {r : I → ℕ} {ρ b t t' n} {Y : φ.State A} (slim : IsSmallFiniteAbelian A)
    (tame : I.Tame fun i => r i) (hρ : I.IsTameRepresentative ρ b) (f : ∀ i, (ψ.S i).Hom (φ.S i)) (flow : ∀ᶠ i in I.𝒰, Flows (ψ.S i) (r i) (ρ i) (z i))
    (hZ : ∀ ξ, (Z ξ).RepresentsState fun i => z i (ξ i)) (noise : Y.IsSelfPairedStateNoise) (le : ∀ ξ, t • Y ≤ Z ξ) (t0 : 0 ≤ t') (lt : t' < t) (tb : t ≤ b)
    (hn : n < Y.dim) : ∃ ζ > 0, ∃ (Ξ : ∀ i, Finset (A i)) (c : _), (∀ i, (Ξ i).Nonempty) ∧
      I.IsTameRepresentative (fun i => Real.log (Ξ i).card / I.U i) c ∧ n < c ∧
      ∀ x, (∀ᶠ i in I.𝒰, x i ∈ Ξ i) → ∀ Q, (∀ ξ, Z ξ ≤ Q) → t' • φ.ray x ζ ≤ Q := by
  have b0 : 0 < b := by linarith
  have some (i) : ∃ (μ : Cell (A i) (r i) → ℝ) (Λ : ℝ → Rule (ψ.S i) (φ.S i) _), IsFlow μ Λ ∧ (Flows (ψ.S i) (r i) (ρ i) (z i) ∧ 0 < ρ i →
      ∀ s, (Λ s (A i) fun q => cellFlag _ q.1) = (((ρ i)⁻¹ : ℝ) • z i (Real.log s))) := by
    by_cases k : Flows (ψ.S i) (r i) (ρ i) (z i) ∧ 0 < ρ i
    · exact (k.1.exists_isFlow k.2).imp fun _ => .imp fun _ => .imp_right fun h _ => h
    · exact ((Flows.cell (A := A i) (ψ.exact i) (f i) (isCell_bot.mono (r i).zero_le) zero_le_one).exists_isFlow one_pos).imp
        fun _ => .imp fun _ => .imp_right fun _ h => (k h).elim
  choose μ Λ isFlow e using some
  obtain ⟨R, hR⟩ : ∃ R, I.IsTameRepresentative (fun i => r i) R := ⟨_, tame.is⟩
  obtain ⟨u, tu, ut⟩ := exists_between lt
  have gap : 0 < b⁻¹ * u - b⁻¹ * t' := sub_pos.2 (by gcongr)
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt (mul_pos gap (sub_pos.2 hn)) (2 * R)
  obtain ⟨r', few, roots⟩ := slim
  obtain ⟨m, s, V, -, hV, -, vec⟩ := exists_vectors (q := fun _ (q : Cell _ _) => q.1) isFlow (fun _ q => q.2) hR ζ0 le_rfl
    fun N c _ ⟨Ξ, _, hc, k⟩ => (State.size_le_dim (Ξ := fun i => Ξ i) few roots ζ0 (fun x m => State.one_smul.ge.trans (k x m))
      (by simpa using hc)).trans (add_zero _).ge
  replace hV : V.RepresentsState fun i => bar fun j => (((ρ i)⁻¹ : ℝ) • z i (Real.log (s i j))) :=
    Flag.RepresentsFlag.congr hV ((flow.and (hρ.eventually_pos b0)).mono fun i k => by simp only [blend, e i k])
  have const (Q : φ.State A) : Q.RepresentsState fun i => bar fun _ : Fin (m i + 1) => Q.flag.out i := by simpa using Q.flag.is_out
  have term (j : ∀ i, Fin (m i + 1)) : (b⁻¹ • Z _).RepresentsState _ := Flag.RepresentsFlag.smul (hρ.inv b0.ne') (hZ fun i => Real.log (s i (j i)))
  have low : b⁻¹ • t • Y ≤ V := bar_le_bar (const _) hV fun j => ⟨_, _, Flag.is_out _, term j, State.smul_le_smul le_rfl (le _)⟩
  rw [State.smul_smul (inv_pos.2 b0).le] at low
  obtain ⟨N, layer⟩ := V.exists_layer (mul_pos (inv_pos.2 b0) (t0.trans_lt tu))
  obtain ⟨c, ⟨Ξ, ne, hc, k⟩, big⟩ := vec (b⁻¹ * t') _ N (by positivity) (sub_pos.1 gap).le (inv_mul_le_one_of_le₀ (by linarith) b0.le) layer
  have dim := State.dim_mono (layer.le_of_smul_le noise low (by gcongr))
  refine ⟨ζ, ζ0, Ξ, c, ne, hc, ?_, fun x m Q le => ?_⟩
  · linarith [lt_of_mul_lt_mul_left ((big.trans_eq (zero_add _)).trans_lt small) gap.le]
  rw [← State.smul_le_smul_iff (inv_pos.2 b0), State.smul_smul (inv_pos.2 b0).le]
  exact (k x m).trans (bar_le_bar hV (const _) fun j => ⟨_, _, term j, Flag.is_out _, State.smul_le_smul le_rfl (le _)⟩)

theorem ray_sub_le {x y : ∀ i, A i} {ζ} : φ.ray (x - y) ζ ≤ φ.ray x ζ ⊔ φ.ray y ζ := by
  rw [sub_eq_add_neg]
  refine ray_add_le.trans (sup_le_sup_left ((map_ray (α := y) (-FinAb.Hom.id A)).ge.trans (State.map_le_iff.2 fun z h => ?_)) _)
  simpa using h

theorem exists_common {Ξ : ∀ i, Finset (B i)} {P bad : ∀ i, Finset (A i)} {D : φ.State B} {c p n ζ} (f : A.Hom B) (slim : IsSmallFiniteAbelian B)
    (ne : ∀ i, (Ξ i).Nonempty) (ne' : ∀ i, (P i).Nonempty) (hc : I.IsTameRepresentative (fun i => Real.log (Ξ i).card / I.U i) c)
    (hp : I.IsTameRepresentative (fun i => Real.log (P i).card / I.U i) p) (hn : I.IsTameRepresentative (fun i => Real.log (bad i).card / I.U i) n) (ζ0 : 0 < ζ)
    (h : ∀ x, (∀ᶠ i in I.𝒰, x i ∈ Ξ i) → φ.ray x ζ ≤ D) (k : ∀ y, (∀ᶠ i in I.𝒰, y i ∈ P i) → (φ.ray y ζ).map f ≤ D)
    (lt : n + D.dim < c + p) :
    ∀ᶠ i in I.𝒰, ∃ x ∈ Ξ i, ∃ x' ∈ Ξ i, ∃ y ∈ P i, ∃ y' ∈ P i, x - x' = f i (y - y') ∧ y - y' ∉ bad i := by
  classical
  let g (i) (z : B i × A i) := z.1 + f i z.2
  obtain ⟨d, hd⟩ := exists_size fun i => (Ξ i ×ˢ P i).image (g i)
  obtain ⟨r, few, roots⟩ := slim
  have le : d ≤ D.dim := State.size_le_dim (Ξ := fun i => ((Ξ i ×ˢ P i).image (g i) : Finset _)) few roots ζ0 (fun x m => by
    obtain ⟨z, m⟩ := Index.eventually_exists.1 (m.mono fun _ m => Finset.mem_image.1 (Finset.mem_coe.1 m))
    simp only [Finset.mem_product, eventually_and] at m
    rw [← ray_congr m.2]
    exact ray_add_le.trans (sup_le (h _ m.1.1) ((map_ray f).ge.trans (k _ m.1.2)))) (by simpa only [Set.ncard_coe_finset] using hd)
  filter_upwards [(hn.add hd).eventually_lt (hc.add hp) (by linarith)] with i lt
  contrapose! lt
  have card := Finset.card_le_mul_card_image (f := g i) (Ξ i ×ˢ P i) (bad i).card <| Finset.forall_mem_image.2 fun z m => by
    refine Finset.card_le_card_of_injOn (z.2 - ·.2) (fun w k => ?_) fun w k w' k' e => ?_
    · simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at k m
      exact lt _ k.1.1 _ m.1 _ m.2 _ k.1.2 (by rw [map_sub, sub_eq_sub_iff_add_eq_add]; exact k.2.trans (add_comm _ _))
    · have e := sub_right_injective e
      exact Prod.ext (by simpa [g, e] using (Finset.mem_filter.1 k).2.trans (Finset.mem_filter.1 k').2.symm) e
  have pos := Nat.mul_pos (ne i).card_pos (ne' i).card_pos
  rw [Finset.card_product] at card
  have a := Nat.mul_ne_zero_iff.1 pos.ne'
  have b := Nat.mul_ne_zero_iff.1 (pos.trans_le card).ne'
  rw [← add_div, ← add_div, ← Real.log_mul (mod_cast a.1) (mod_cast a.2), ← Real.log_mul (mod_cast b.1) (mod_cast b.2)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (mod_cast pos) (mod_cast card)) (I.U_pos i).le

end FiniteCoverTheory.DivisibilityMarkings.Lang
