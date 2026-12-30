import Gln.AnabelianGeometry.PadicSection.RationalPoint.NoNodeCentraliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.NoNode
open Multiplicative
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups GraphFlag)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.CuspidalExtension (ProPSurfaceGroup)

variable {p : ℕ} [Fact p.Prime] {g k n : ℕ} {F Δ : Type} [Group F] [Group Δ] [TopologicalSpace Δ]

theorem exists_cup_eq [Pf Δ] (S : ProPSurfaceGroup p g 0 Δ) {h : ℕ} (hh : h ≤ g) (a b : Fin h → Δ)
    (hab : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) :
    ∃ u : ℤ_[p], ∀ l m : Δ →ₜ* Multiplicative ℤ_[p],
      ∑ i, ((l (a i)).toAdd * (m (b i)).toAdd - (l (b i)).toAdd * (m (a i)).toAdd) =
        u * S.om l m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨σ, ⟨ha, hb, -⟩, -⟩ := ProPGrothendieck.CuspidalExtension.surfaceUniversalProperty_holds p _ _ Δ S Δ S.pro (Fin.append a 1) (Fin.append b 1) 1
    (by simpa [ProPGrothendieck.CuspidalExtension.rel, List.ofFn_add] using hab)
  obtain ⟨u, hu⟩ := ProPGrothendieck.CuspidalExtension.surfaceGroups_EO_holds p _ _ _ Δ Δ S S σ
  refine ⟨u, fun l m => ?_⟩
  rw [← (hu (·.elim0)).1 l m (·.elim0) (·.elim0)]
  simp [ProPSurfaceGroup.om, ha, hb, Fin.sum_univ_add]

def reduce (l : Δ →ₜ* Multiplicative ℤ_[p]) : Δ →* Multiplicative (ZMod p) :=
  (AddMonoidHom.toMultiplicative PadicInt.toZMod.toAddMonoidHom).comp l.toMonoidHom

theorem reduce_apply (l : Δ →ₜ* Multiplicative ℤ_[p]) (d : Δ) :
    reduce l d = ofAdd (l d).toAdd.toZMod := rfl

theorem isLocallyConstant_reduce (l : Δ →ₜ* Multiplicative ℤ_[p]) : IsLocallyConstant (reduce l) := by
  have h : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    filter_upwards [Metric.ball_mem_nhds a one_pos] with b hb
    rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZMod]
    exact PadicInt.mem_nonunits.2 (mem_ball_iff_norm.1 hb)
  exact (h.comp_continuous (continuous_toAdd.comp l.continuous)).comp ofAdd

theorem sum_valence (G : CuspidalGraphOfGroups F k n) : ∑ v, G.nv v = 2 * k + n := by
  simpa [mul_comm] using
    Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))

variable [TopologicalSpace F] [IsTopologicalGroup F] {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}

theorem map_cusp [Pf Δ] (hG : G.Good p x g) {φ : F →* Δ} (hφ : Continuous φ)
    (hy : ∀ b, φ (G.y b) = 1) (v : Fin (G.r + 1)) (j : Fin (G.nv v)) : φ (G.z v j) = 1 := by
  obtain ⟨d, -, hd⟩ := (hG.1.1 v).2.2 j
  exact eq_one_of_mem_cyc (map_mem_cyc φ hφ (hd.le (mem_cyc_self _))) (by simp [hy])

def values (G : CuspidalGraphOfGroups F k n) {C : Type} [Group C] (ψ : F →* C) (q : Fin G.r → C) :
    (∀ v, Fin (G.gv v) → C × C) × (Fin k → C) :=
  (fun v i => (ψ (G.α v i), ψ (G.β v i)),
    fun e => (Matrix.vecCons 1 q (G.vt e))⁻¹ * ψ (G.t e) * Matrix.vecCons 1 q (G.vo e))

theorem eq_of_values_eq (hG : G.Good p x g) {ψ ψ' : F →* Multiplicative (ZMod p)}
    {q q' : Fin G.r → Multiplicative (ZMod p)} (hψ : IsLocallyConstant ψ)
    (hψ' : IsLocallyConstant ψ') (hy : ∀ b, ψ (G.y b) = 1) (hz : ∀ v j, ψ (G.z v j) = 1)
    (hz' : ∀ v j, ψ' (G.z v j) = 1) (h : values G ψ q = values G ψ' q') : ψ = ψ' ∧ q = q' := by
  have hC : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have hab (v i) := Prod.ext_iff.1 (congrFun₂ (congrArg Prod.fst h) v i).symm
  have hD (v) : ψ.comp (G.D v).subtype = ψ'.comp (G.D v).subtype :=
    ((hG.1.1 v).2.1.2.2.2 _ hC (fun i => ψ (G.α v i)) (fun i => ψ (G.β v i)) (fun _ => 1)
      (by simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel])).unique
      ⟨hψ.comp_continuous continuous_subtype_val, fun _ => rfl, fun _ => rfl, hz v⟩
      ⟨hψ'.comp_continuous continuous_subtype_val, fun i => (hab v i).1, fun i => (hab v i).2, hz' v⟩
  have hover (ψ : F →* Multiplicative (ZMod p)) (q) :
      G.Over (fun v => ψ.comp (G.D v).subtype) (values G ψ q).2 ψ (Matrix.vecCons 1 q) :=
    ⟨fun v d => by simp, fun e => by simp [values, mul_assoc]⟩
  simpa using (hG.2.2.2.2.1 _ hC (fun v => ψ.comp (G.D v).subtype) (values G ψ q).2
    (fun _ => hψ.comp_continuous continuous_subtype_val) fun e => by simp [CuspidalGraphOfGroups.yD, hy]).unique
    (y₁ := (ψ, Matrix.vecCons 1 q)) (y₂ := (ψ', Matrix.vecCons 1 q')) ⟨hψ, rfl, hover ψ q⟩
    ⟨hψ', rfl, by simpa only [hD, h] using hover ψ' q'⟩

theorem le_edges (hG : G.Good p x g) : G.r ≤ k := by
  have h : Function.Injective fun q => (values G (1 : F →* Multiplicative (ZMod p)) q).2 :=
    fun q q' h => (eq_of_values_eq (ψ := 1) (ψ' := 1) (q := q) (q' := q') hG (.const 1) (.const 1)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (Prod.ext rfl h)).2
  simpa [Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] using Fintype.card_le_of_injective _ h

variable [Pf Δ] (S : ProPSurfaceGroup p g 0 Δ) {φ : F →* Δ} (hφ : Continuous φ) (hs : Function.Surjective φ)
include S hφ hs

theorem handles_independent (hG : G.Good p x g) (hy : ∀ b, φ (G.y b) = 1) :
    G.r = k ∧ ∀ a b : Fin (G.r + 1) → ℕ → ZMod p, ∃ l : Δ →ₜ* Multiplicative ℤ_[p], ∀ v i,
      (l (φ (G.α v i))).toAdd.toZMod = a v i ∧ (l (φ (G.β v i))).toAdd.toZMod = b v i := by
  choose L ha hb _ using fun w : Fin g → ZMod p × ZMod p =>
    ProPGrothendieck.CuspidalExtension.exists_padic_character_trivial_on_cusps S (fun i => (w i).1.val) fun i => (w i).2.val
  let Φ (w : (Fin g → ZMod p × ZMod p) × (Fin G.r → Multiplicative (ZMod p))) :=
    values G ((reduce (L w.1)).comp φ) w.2
  have hconst (w) : IsLocallyConstant ((reduce (L w)).comp φ) :=
    (isLocallyConstant_reduce (L w)).comp_continuous hφ
  have hcusp (w v j) : (reduce (L w)).comp φ (G.z v j) = 1 := by
    rw [MonoidHom.comp_apply, map_cusp hG hφ hy, map_one]
  have hΦ : Function.Injective Φ := fun w w' h => by
    obtain ⟨h₁, h₂⟩ := eq_of_values_eq (q := w.2) (q' := w'.2) hG (hconst w.1) (hconst w'.1)
      (fun b => by simp [hy]) (hcusp w.1) (hcusp w'.1) h
    have h₃ := DFunLike.congr_fun ((MonoidHom.cancel_right hs).1 h₁)
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_) h₂
    · simpa [reduce_apply, ha, -ZMod.natCast_val, ZMod.natCast_zmod_val] using h₃ (S.a i)
    · simpa [reduce_apply, hb, -ZMod.natCast_val, ZMod.natCast_zmod_val] using h₃ (S.b i)
  have hle : 2 * g + G.r ≤ 2 * ∑ v, G.gv v + k := by
    rw [← Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt, pow_add, pow_add, pow_mul, pow_mul, sq]
    simpa [Finset.prod_pow_eq_pow_sum] using Fintype.card_le_of_injective _ hΦ
  have hcount : ∑ v, G.gv v + k = g + G.r := hG.2.2.2.1
  have hr := le_edges hG
  have hk : G.r = k := by omega
  have hg : ∑ v, G.gv v = g := by omega
  refine ⟨hk, fun a b => ?_⟩
  obtain ⟨w, hw⟩ := ((Fintype.bijective_iff_injective_and_card Φ).2
    ⟨hΦ, by simp [Finset.prod_pow_eq_pow_sum, hg, hk]⟩).2
    (fun v i => (ofAdd (a v i), ofAdd (b v i)), 1)
  exact ⟨L w.1, fun v i => Prod.ext_iff.1 (congrFun₂ (congrArg Prod.fst hw) v i)⟩

theorem eq_of_genus_ne_zero (hG : G.Good p x g) (hy : ∀ b, φ (G.y b) = 1) {v v' : Fin (G.r + 1)}
    (hv : G.gv v ≠ 0) (hv' : G.gv v' ≠ 0) : v = v' := by
  obtain ⟨hk, hL⟩ := handles_independent S hφ hs hG hy
  have hle (v) : G.gv v ≤ g := by
    have hcount : ∑ v, G.gv v + k = g + G.r := hG.2.2.2.1
    have := Finset.single_le_sum (f := G.gv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  choose u hu using fun v => exists_cup_eq S (hle v) (fun i => φ (G.α v i)) (fun i => φ (G.β v i))
    (by simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_list_prod, Function.comp_def, map_cusp hG hφ hy] using
      congrArg (φ.comp (G.D v).subtype) (hG.1.1 v).2.1.2.2.1)
  have key (v₀) : ∃ c, ∀ v, G.gv v ≠ 0 → (u v).toZMod * c = if v = v₀ then 1 else 0 := by
    obtain ⟨l, hl⟩ := hL (fun v _ => if v = v₀ then 1 else 0) 0
    obtain ⟨m, hm⟩ := hL 0 fun _ i => if i = 0 then 1 else 0
    refine ⟨(S.om l m).toZMod, fun v hv => ?_⟩
    have : NeZero (G.gv v) := ⟨hv⟩
    rw [← map_mul, ← hu]
    simp [hl, hm]
  obtain ⟨c, hc⟩ := key v
  obtain ⟨c', hc'⟩ := key v'
  by_contra hne
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one ((hc v hv).trans (if_pos rfl)))
    (right_ne_zero_of_mul_eq_one ((hc' v' hv').trans (if_pos rfl))) ((hc' v hv).trans (if_neg hne))

theorem edges_eq_zero {G : CuspidalGraphOfGroups F k 1} {x : Fin 1 → F} (hG : G.Good p x g) (hy : ∀ b, φ (G.y b) = 1) :
    k = 0 := by
  obtain ⟨v₀, -, hv₀⟩ := Finset.univ.exists_max_image G.gv Finset.univ_nonempty
  have hthree (i : Fin G.r) : 3 ≤ G.nv (v₀.succAbove i) := by
    have hstable := (hG.1.1 (v₀.succAbove i)).2.1.2.1
    have hmax := hv₀ (v₀.succAbove i) (Finset.mem_univ _)
    by_contra h
    exact v₀.succAbove_ne i (eq_of_genus_ne_zero S hφ hs hG hy (by omega) (by omega))
  have hsum : G.r * 3 ≤ ∑ i, G.nv (v₀.succAbove i) := by
    simpa using Finset.univ.sum_le_sum fun i _ => hthree i
  have hflags := (Fin.sum_univ_succAbove G.nv v₀).symm.trans (sum_valence G)
  have hone := (hG.1.1 v₀).2.1.1
  have hk := (handles_independent S hφ hs hG hy).1
  omega

end MainClauses.AnabelianReciprocity.PadicSection.Point.NoNode
