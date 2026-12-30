import Gln.GaussianModel.AllRanks.ModeratePlaces.TruncatedPoleLengths
import Gln.GaussianModel.QuaternionForms.Specialisation.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Main

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Set Filter Topology QuaternionForms.Special.Ultra

variable {L E : Type} [CField L] [VField E] {a b : L}

theorem exists_resolvent (a : L) : ∃ (r : Entire L) (γ : Const L), (a - γ) * r = 1 :=
  let ⟨γ, m, r, n, e⟩ := resolves_entire L a; ⟨.mk r n, .mk γ m, e⟩

def resolvent (a : L) : Entire L := (exists_resolvent a).choose

theorem resolvent_spec (a : L) : ∃ γ : Const L, (a - γ) * resolvent a = 1 := (exists_resolvent a).choose_spec

variable (L E) in
structure PartialHom where
  dom : CSubring L
  hom : dom.Ty →ᵣ E
  const (c) : 0 ≤ v (hom (dom.ofConst c))

namespace PartialHom

variable (x : PartialHom L E)

open Classical in
def toFun (b : L) : E := if h : b ∈ x.dom then x.hom (.mk b h) else 0

instance : CoeFun (PartialHom L E) fun _ => L → E := ⟨toFun⟩

theorem apply_coe (b : x.dom.Ty) : x b = x.hom b := dite_eq_left b.mem

theorem int (c : Const L) : 0 ≤ v (x c) := x.apply_coe (x.dom.ofConst c) ▸ x.const c

@[simp] protected theorem map_smul (g : 𝔖) (b : L) : x (g • b) = g • x b := by
  by_cases h : b ∈ x.dom
  · lift b to x.dom.Ty using h; rw [← CSubring.Ty.coe_smul, apply_coe, apply_coe, map_smul]
  · simp [toFun, h]

protected theorem map_one : x 1 = 1 := (x.apply_coe 1).trans (map_one _)

protected theorem map_add (h : a ∈ x.dom) (k : b ∈ x.dom) : x (a + b) = x a + x b := by
  lift a to x.dom.Ty using h; lift b to x.dom.Ty using k; simp only [← CSubring.Ty.coe_add, apply_coe, map_add]

protected theorem map_mul (h : a ∈ x.dom) (k : b ∈ x.dom) : x (a * b) = x a * x b := by
  lift a to x.dom.Ty using h; lift b to x.dom.Ty using k; simp only [← CSubring.Ty.coe_mul, apply_coe, map_mul]

theorem generic {γ : Const L} (g : IsGeneric (Const.incl L).toNHom {a, b} γ) (h : a ∈ x.dom) (k : b ∈ x.dom) :
    ∃ y, 0 ≤ v y ∧ x b = y * (x a + x γ * x b) := by
  lift a to x.dom.Ty using h; lift b to x.dom.Ty using k
  have g' : IsGeneric x.dom.ofConst {a, b} γ := .of_map (φ := x.dom.incl) (fun _ _ => CSubring.Ty.ext) (by rwa [image_pair])
  obtain ⟨-, y, -, i, -, e⟩ := IsGeneric.column_int (a := x.hom a) (b := x.hom b) <|
    g'.transport (SubAux.toInt (x.hom.comp x.dom.ofConst) x.const) x.hom (fun _ => rfl) (image_pair ..).ge
  exact ⟨y, i, by rwa [apply_coe, apply_coe, show x γ = _ from x.apply_coe (x.dom.ofConst γ)]⟩

end PartialHom

def Fractions (P : L → Prop) : Prop := ∀ a : L, ∀ ε > 0, ∃ β σ, P β ∧ P σ ∧ IsUnit σ ∧ ‖a * σ - β‖ ≤ ε

theorem Fractions.mono {P P' : L → Prop} (h : Fractions P) (l : ∀ b, P b → P' b) : Fractions P' := fun a ε p =>
  let ⟨β, σ, m, n, k⟩ := h a ε p; ⟨β, σ, l _ m, l _ n, k⟩

theorem rank_sub_fraction {σ : L} (u : IsUnit σ) : ‖a - b * Ring.inverse σ‖ = ‖a * σ - b‖ := by
  rw [← rank_mul_unit u, sub_mul, Ring.inverse_mul_cancel_right _ _ u]

theorem Fractions.exists_tendsto {P : L → Prop} (h : Fractions P) (a : L) :
    ∃ β σ : ℕ → L, (∀ n, P (β n) ∧ P (σ n) ∧ IsUnit (σ n)) ∧ Tendsto (fun n => β n * Ring.inverse (σ n)) atTop (𝓝 a) := by
  choose β σ p q u d using fun n : ℕ => h a (1 / (n + 1)) (by positivity)
  exact ⟨β, σ, fun n => ⟨p n, q n, u n⟩, tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (by simp) (fun n => by rw [norm_sub_rev, rank_sub_fraction (u n)]; exact d n) tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem exists_entire_point {R : CSubring L} (h : R.Resolves) (ψ : R.Ty →ᵣ 𝒪 E) :
    ∃ y : Pt (Entire L), ∀ (a) (γ : Const L) (r : R.Ty) n, (a - γ : L) * r = 1 → y.lenTo n (resolvent a) = lenTo n (ψ r : E) := by
  let z := Special.extend h ((𝒪.incl E).comp ψ)
  have f (r : R.Ty) : (r : L) ∈ z.finite := Special.le_extend h _ r.mem
  have e (r : R.Ty) : z r = ψ r := Special.extend_coe ..
  have int (a : Entire L) : 0 ≤ v (z a) := by
    obtain ⟨_, q, p, u, k, -⟩ : (a : L) ∈ Special.Place.fractions (red.comp ψ) h := by
      with_unfolding_all exact (Special.extend h (red.comp ψ)).coe_entire_mem a
    obtain ⟨w, i⟩ := (isUnit_red.1 u).exists_right_inv
    have := congrArg (z · * (w : E)) k
    simp only [z.map_mul (z.coe_entire_mem a) (f q), e, mul_assoc, ← 𝒪.coe_mul] at this
    rw [show ψ q * w = 1 from i, 𝒪.coe_one, mul_one] at this
    exact this ▸ 𝒪.v_nonneg _
  have d {a r r' : L} {γ γ' : Const L} (p : (a - γ) * r = 1) (q : (a - γ') * r' = 1) (m : r ∈ z.finite) (m' : r' ∈ z.finite) (i : 0 ≤ v (z r')) :
      z r ∣ᵥ z r' := ⟨1 + ψ (R.ofConst (γ' - γ)) * z r', le_v_add (by simp) (v_mul_nonneg (𝒪.v_nonneg _) i), by
    rw [← e, ← z.map_mul (f _) m', mul_one_add, ← z.map_mul m (mul_mem (f _) m'), ← z.map_add m (mul_mem m (mul_mem (f _) m'))]
    congr 1
    rw [CSubring.coe_ofConst, Const.coe_sub]
    linear_combination (norm := noncomm_ring) r * q - mul_eq_one_symm p * r'⟩
  refine ⟨(SubAux.toInt z.hom int).pt, fun a γ r n p => ?_⟩
  obtain ⟨γ', q⟩ := resolvent_spec a
  exact e r ▸ le_antisymm ((d q p (by simp) (f r) (by simp [e])).lenTo_le n) ((d p q (f r) (by simp) (int _)).lenTo_le n)

variable {J : Type} (𝒲 : Ultrafilter J) {E : J → Type} [∀ j, VField (E j)]

local instance pairAction {A B : Type} [Ring A] [Ring B] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] : MulSemiringAction 𝔖 (A × B) :=
  { smul_one := smul_one, smul_mul := smul_mul' }

theorem exists_graph {F : Type} [OpField F] (π : families E →ᵣ F) (h : ∀ a, Tendsto (fun j => ‖a.1 j‖) 𝒲 (𝓝 ‖π a‖)) :
    ∃ (E' : Type) (_ : VField E') (G : NSubring (F × E')), IsClosed {a | ∃ b, (a, b) ∈ G} ∧ (∀ c : families E, (∀ j, 0 ≤ v (c.1 j)) → ∃ b, (π c, b) ∈ G) ∧
      ∀ p ∈ G, ‖p.2‖ ≤ ‖p.1‖ ∧ 0 ≤ v p.2 ∧ ∀ a n, 0 ≤ n → π a * p.1 = 1 → Tendsto (fun j => poleTo n (a.1 j)) 𝒲 (𝓝 (lenTo n p.2)) := by
  obtain ⟨E', _, Λ, -⟩ := exists_lim 𝒲 E
  have t {c : families E} (i : ∀ j, 0 ≤ v (c.1 j)) : Tight 𝒲 c.1 := .of_v (s := 0) i c.2
  let G : Subring (F × E') := {
    carrier := {p | ∃ c : families E, (∀ j, 0 ≤ v (c.1 j)) ∧ (π c, Λ c.1) = p}
    zero_mem' := ⟨0, by simp, Prod.ext (map_zero π) Λ.map_zero⟩
    one_mem' := ⟨1, by simp, Prod.ext (map_one π) Λ.map_one⟩
    neg_mem' := fun ⟨c, i, e⟩ => ⟨-c, by simpa, e ▸ Prod.ext (map_neg π c) (Λ.map_neg _)⟩
    add_mem' := fun ⟨c, i, e⟩ ⟨d, k, f⟩ => ⟨c + d, fun j => le_v_add (i j) (k j), e ▸ f ▸ Prod.ext (map_add π c d) (Λ.map_add (t i) (t k))⟩
    mul_mem' := fun ⟨c, i, e⟩ ⟨d, k, f⟩ => ⟨c * d, fun j => v_mul_nonneg (i j) (k j), e ▸ f ▸ Prod.ext (map_mul π c d) (Λ.map_mul (t i) (t k))⟩ }
  have ind {P : F × E' → Prop} (c : IsClosed {p | P p}) (k : ∀ c : families E, (∀ j, 0 ≤ v (c.1 j)) → P (π c, Λ c.1)) : ∀ p ∈ G.topologicalClosure, P p :=
    closure_minimal (fun _ ⟨c, i, e⟩ => e ▸ k c i) c
  have rank := ind (P := fun p => ‖p.2‖ ≤ ‖p.1‖) (isClosed_le (by fun_prop) (by fun_prop)) fun c _ =>
    le_of_forall_gt_imp_ge_of_dense fun _ l => Λ.rank_le ((h c).eventually_le_const l)
  refine ⟨E', _, ⟨G.topologicalClosure, fun g _ m => map_mem_closure (continuous_const_smul g) m fun _ ⟨c, i, e⟩ =>
    ⟨g • c, by simpa, e ▸ Prod.ext (map_smul π g c) (Λ.map_smul g _)⟩⟩, ?_, fun c i => ⟨_, subset_closure ⟨c, i, rfl⟩⟩,
    fun p m => ⟨rank p m, ind ((isClosed_le_v 0).preimage continuous_snd) (fun c i => Λ.le_v (.of_forall i)) p m, fun a n o e => ?_⟩⟩
  · have : CompleteSpace G.topologicalClosure := isClosed_closure.completeSpace_coe
    convert (Isometry.of_dist_eq (f := fun p : G.topologicalClosure => p.1.1) fun p q =>
      (max_eq_left (by simpa [dist_eq_norm] using rank _ (p - q).2)).symm).isClosedEmbedding.isClosed_range
    exact Set.ext fun a => ⟨fun ⟨b, m⟩ => ⟨⟨(a, b), m⟩, rfl⟩, fun ⟨p, e⟩ => ⟨p.1.2, e ▸ p.2⟩⟩
  obtain ⟨l, -, k⟩ := (isCompact_Icc (a := 0) (b := n)).ultrafilter_le_nhds (𝒲.map fun j => poleTo n (a.1 j))
    (le_principal_iff.2 (Eventually.of_forall (f := (𝒲 : Filter J)) fun j => ⟨(poleTo_spec o _).1, (poleTo_spec o _).2.1⟩))
  replace k : Tendsto (fun j => poleTo n (a.1 j)) 𝒲 (𝓝 l) := k
  have := ind (P := fun p => |l - lenTo n p.2| ≤ ‖π a * p.1 - 1‖ * n) (isClosed_le (by fun_prop) (by fun_prop)) (fun c i => by
    simpa using le_of_tendsto_of_tendsto' (k.sub ((Λ.lawTo (t i)).tendsto_lenTo n)).abs ((h (a * c - 1)).mul_const n) fun j => abs_poleTo_sub_le o ..) p m
  rwa [← show l = lenTo n p.2 by simpa [e, sub_eq_zero] using this]

theorem exists_limit_point (x : ∀ j, PartialHom L (E j)) (rank : ∀ b, ∀ᶠ j in 𝒲, b ∈ (x j).dom → ‖x j b‖ = ‖b‖)
    (dense : Fractions fun b => ∀ᶠ j in 𝒲, b ∈ (x j).dom) :
    ∃ y : Pt (Entire L), ∀ β σ n, (∀ᶠ j in 𝒲, β ∈ (x j).dom) → (∀ᶠ j in 𝒲, σ ∈ (x j).dom) → IsUnit σ → 0 ≤ n →
      Tendsto (fun j => poleTo n (x j β * Ring.inverse (x j σ))) 𝒲 (𝓝 (y.lenTo n (resolvent (β * Ring.inverse σ)))) := by
  let B : CSubring L := {
    carrier := {b | ∀ᶠ j in 𝒲, b ∈ (x j).dom}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by simp
    smul_mem' := by simp
    add_mem' h k := (Eventually.and h k).mono fun _ h => add_mem h.1 h.2
    mul_mem' h k := (Eventually.and h k).mono fun _ h => mul_mem h.1 h.2
    const_le _ h := Eventually.of_forall fun _ => CSubring.const_mem _ h }
  obtain ⟨F, _, π, hπ⟩ : ∃ (F : Type) (_ : OpField F) (π : families E →ᵣ F), ∀ a : families E, Tendsto (fun j => ‖a.1 j‖) 𝒲 (𝓝 ‖π a‖) :=
    ⟨_, _, ⟨_, (preField 𝒲 E).of_smul⟩, fun a => (tendsto 𝒲 a).trans_eq (congrArg 𝓝 ((preField 𝒲 E).rank_of a).symm)⟩ 
  have same {a b : families E} (e : ∀ᶠ j in 𝒲, a.1 j = b.1 j) : π a = π b := by
    simpa [sub_eq_zero] using tendsto_nhds_unique (hπ (a - b)) (tendsto_nhds_of_eventually_eq (x := 0) (e.mono fun j e => by simp [e]))
  let X (b : L) : families E := ⟨(x · b), (Nominal.lies b).of fun g e => funext fun j => by simpa using congrArg (x j) e⟩
  obtain ⟨φ, hφ⟩ := ConstSubfield.exists_extend (x := B.incl) (fun c m => ⟨B.ofConst (.mk c m), rfl⟩)
    (top_unique fun a _ => let ⟨β, σ, m, t⟩ := dense.exists_tendsto a; (ConstSubfield.isClosed _).mem_of_tendsto t <| .of_forall fun n =>
      mul_mem (ConstSubfield.subset_adjoin ⟨.mk _ (m n).1, rfl⟩) (ConstSubfield.inverse_mem _ (ConstSubfield.subset_adjoin ⟨.mk _ (m n).2.1, rfl⟩)))
    (E := F) ⟨.mk' ⟨⟨fun b => π (X b), (same (.of_forall fun j => (x j).map_one)).trans (map_one π)⟩,
      fun a b => (same ((Eventually.and a.mem b.mem).mono fun j m => (x j).map_mul m.1 m.2)).trans (map_mul π (X a) (X b))⟩
      fun a b => (same ((Eventually.and a.mem b.mem).mono fun j m => (x j).map_add m.1 m.2)).trans (map_add π (X a) (X b)),
      fun g b => (same (.of_forall fun j => (x j).map_smul g b)).trans (map_smul π g (X b))⟩
    fun b => tendsto_nhds_unique (hπ (X b)) (tendsto_nhds_of_eventually_eq (Eventually.mp b.mem (rank b)))
  replace hφ {b} (m : b ∈ B) : φ b = π (X b) := hφ (.mk b m)
  obtain ⟨E', _, G, closed, int, hG⟩ := exists_graph 𝒲 π hπ
  let R : CSubring L := {
    carrier := {a | ∃ b, (φ a, b) ∈ G}
    zero_mem' := ⟨0, map_zero φ ▸ zero_mem G⟩
    one_mem' := ⟨1, map_one φ ▸ one_mem G⟩
    neg_mem' := fun ⟨p, h⟩ => ⟨-p, by rw [map_neg]; exact neg_mem h⟩
    add_mem' := fun ⟨p, h⟩ ⟨q, k⟩ => ⟨p + q, by rw [map_add]; exact add_mem h k⟩
    mul_mem' := fun ⟨p, h⟩ ⟨q, k⟩ => ⟨p * q, by rw [map_mul]; exact mul_mem h k⟩
    smul_mem' g a := fun ⟨p, h⟩ => ⟨g • p, by rw [map_smul]; exact G.smul_mem' g h⟩
    const_le c m := show ∃ b, (φ c, b) ∈ G from hφ (B.const_mem m) ▸ int (X c) fun j => (x j).int (.mk c m) }
  have res : R.Resolves := fun a => by
    obtain ⟨β, σ, m, t⟩ := dense.exists_tendsto a
    obtain ⟨γ, g⟩ := (CField.serves L).exists_generic (((countable_range β).union (countable_range σ)).insert a)
    obtain ⟨r, -, e⟩ := (g.mono (B := {a}) (by simp)).resolvent
    refine ⟨γ, γ.mem, r, closed.closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_), e⟩
    obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 t ε p).exists
    obtain ⟨mβ, mσ, u⟩ := m n
    obtain ⟨S, c, l⟩ := exists_lies (β n, σ n, ((-γ : Const L) : L))
    obtain ⟨y, k⟩ := choice (P := fun j y => 0 ≤ v y ∧ (β n ∈ (x j).dom → σ n ∈ (x j).dom → x j (σ n) = y * (x j (β n) + x j ↑(-γ) * x j (σ n)))) c
      (fun j => (em (β n ∈ (x j).dom ∧ σ n ∈ (x j).dom)).elim
        (fun h => ((x j).generic (g.neg.mono (by simp [insert_subset_iff])) h.1 h.2).imp fun _ k => ⟨k.1, fun _ _ => k.2⟩)
        fun h => ⟨0, by simp, fun p q => (h ⟨p, q⟩).elim⟩)
      fun g f j y k => ⟨by simpa using k.1, fun p q => by
        have e := l.fixed f
        simp only [Prod.smul_mk, Prod.mk.injEq] at e
        simpa only [smul_mul', smul_add, ← PartialHom.map_smul, e] using congrArg (g • ·) (k.2 p q)⟩
    have w : π (X (σ n)) = π (y * (X (β n) + X ↑(-γ) * X (σ n))) := same (by filter_upwards [mβ, mσ] with j using (k j).2)
    rw [map_mul, map_add, map_mul, ← hφ mβ, ← hφ mσ, ← hφ (B.coe_const_mem _)] at w
    refine ⟨π y, int y fun j => (k j).1, lt_of_le_of_lt ?_ d⟩
    rw [dist_eq_norm, dist_eq_norm, ← φ.rank_map (_ - a)]
    refine le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_mid (π y) _ (φ r))
    have i := map_mul_eq_one φ (Ring.mul_inverse_cancel _ u)
    have j := map_mul_eq_one φ e
    simp only [map_sub, map_mul, Const.coe_neg, map_neg] at j w ⊢
    linear_combination (norm := noncomm_ring) w * (φ (Ring.inverse (σ n)) * φ r) - (1 + π y * φ γ) * i * φ r + π y * j
  choose f hf using fun a : R.Ty => a.mem
  have uniq {a : R.Ty} {b} (m : (φ a, b) ∈ G) : f a = b := by simpa [sub_eq_zero] using (hG _ (sub_mem (hf a) m)).1
  obtain ⟨y, hy⟩ := exists_entire_point res <| SubAux.toInt ⟨.mk' ⟨⟨f, uniq (by rw [CSubring.Ty.coe_one, map_one]; exact one_mem G)⟩,
    fun a b => uniq (by simpa using mul_mem (hf a) (hf b))⟩ fun a b => uniq (by simpa using add_mem (hf a) (hf b)),
    fun g a => uniq (b := g • f a) (by simpa using G.smul_mem' g (hf a))⟩ fun a => (hG _ (hf a)).2.1
  refine ⟨y, fun β σ n mβ mσ u p => ?_⟩
  obtain ⟨γ, c, r, m, e⟩ := res (β * Ring.inverse σ)
  let s : families E := ⟨fun j => Ring.inverse (x j σ), (Nominal.lies σ).of fun g e => funext fun j => by simpa using congrArg (Ring.inverse <| x j ·) e⟩
  have i : π s = φ (Ring.inverse σ) := by
    rw [SubAux.map_inverse, hφ mσ]
    refine (Special.Place.inverse_eq ((map_mul π ..).symm.trans ((same ?_).trans (map_one π)))).symm
    filter_upwards [mσ, rank σ] with j m r using Ring.mul_inverse_cancel _ (isUnit_iff_rank.2 ((r m).trans (isUnit_iff_rank.1 u)))
  rw [hy _ (.mk γ c) (.mk r m) n e]
  refine ((hG _ (hf (.mk r m))).2.2 (X β * s + -X γ) n p ?_).congr fun j => poleTo_add_int ((v_neg _).ge.trans' ((x j).int (.mk γ c)))
  simpa [i, ← hφ mβ, ← hφ (B.const_mem c), sub_eq_add_neg] using map_mul_eq_one φ e

end Grand.Place
