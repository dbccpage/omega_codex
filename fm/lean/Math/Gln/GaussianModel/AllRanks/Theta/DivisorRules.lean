import Gln.GaussianModel.AllRanks.Theta.Divisor
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Theta
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G G' : HaarGroup} {P P' : Type} [MulAction G P] [Points G P]
  [MulAction G' P'] [Points G' P'] {C : Curve Ω G P} {C' : Curve Ω' G' P'} {v : C.Var} {x₀ : P} {x₁ : P'} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
  {ψ ψ' φ φ' : Profile G} {σ σ' : G → ℝ} {R R' B : Ω.Sub (ι ⊕ κ)} {S : Ω.Sub (κ ⊕ μ)} {s t δ ε : ℝ} {a b : Auto Ω}

theorem Theta.add_eq_of_sub_eq (e : ⇑φ - ⇑φ' = ⇑ψ - ⇑ψ') : φ + ψ' = ψ + φ' := DFunLike.coe_injective (sub_eq_sub_iff_add_eq_add.1 e)

theorem HasDiv.mass_eq (h : HasDiv v x₀ (⇑ψ - ⇑ψ') R s δ) : ψ.mass = ψ'.mass := by
  obtain ⟨-, φ, φ', e, m, -⟩ := h
  have := congrArg Divisor.mass (add_eq_of_sub_eq e)
  simp only [Divisor.mass_add] at this; linarith

theorem HasDiv.exists_profiles (h : HasDiv v x₀ σ R s δ) : ∃ ψ ψ' : Profile G, ⇑ψ - ⇑ψ' = σ ∧ ψ.mass = ψ'.mass :=
  have ⟨_, ψ, ψ', e, m, _⟩ := h; ⟨ψ, ψ', e, m⟩

namespace Theta.Bridge
variable (W : Bridge v x₀)

theorem divisorDegree_sub (e : ψ.mass = ψ'.mass) : ddeg (W.div ψ - W.div ψ') = 0 := by simp [W.divisorDegree_div, e]

theorem hasDiv_iff (e : ψ.mass = ψ'.mass) :
    HasDiv v x₀ (⇑ψ - ⇑ψ') R s δ ↔ ∃ B, Bdl B ∧ twistHt (W.div ψ - W.div ψ') B ≤ s ∧ dist (W.j B) R ≤ δ := by
  refine ⟨fun ⟨_, φ, φ', f, m, B, b, h, d⟩ => ?_, fun ⟨B, b, h, d⟩ => ⟨W.rational, ψ, ψ', rfl, e, _, W.bdl_iff.2 b, W.divHt_eq e b ▸ h, d⟩⟩
  obtain ⟨B, rfl⟩ := W.field_iff.1 b.1
  rw [W.bdl_iff] at b
  rw [W.divHt_eq m b, show W.div φ - W.div φ' = W.div ψ - W.div ψ' by
    rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, add_eq_of_sub_eq f]] at h
  exact ⟨B, b, h, d⟩

end Theta.Bridge

namespace HasDiv

theorem error_nonneg : HasDiv v x₀ σ R s δ → 0 ≤ δ := fun ⟨_, _, _, _, _, _, _, _, d⟩ => dist_nonneg.trans d

theorem mono (h : HasDiv v x₀ σ R s δ) (l : s ≤ t) (l' : δ ≤ ε) : HasDiv v x₀ σ R t ε :=
  have ⟨r, ψ, ψ', e, m, B, b, h, d⟩ := h; ⟨r, ψ, ψ', e, m, B, b, h.trans l, d.trans l'⟩

theorem move (h : HasDiv v x₀ σ R s δ) (l : dist R R' ≤ ε) : HasDiv v x₀ σ R' s (δ + ε) :=
  have ⟨r, ψ, ψ', e, m, B, b, h, d⟩ := h; ⟨r, ψ, ψ', e, m, B, b, h, (dist_triangle B R R').trans (add_le_add d l)⟩

variable [IsRich Ω] [IsRich Ω']

theorem exists_bundle_divisorHeight_le (h : HasDiv v x₀ (⇑ψ - ⇑ψ') R s δ) : ∃ B, v.Subbundle₃ B ∧ divHt v x₀ ψ ψ' B ≤ s ∧ dist B R ≤ δ :=
  have ⟨W⟩ := nonempty_bridge h.1
  have ⟨_, b, k, d⟩ := (W.hasDiv_iff h.mass_eq).1 h
  ⟨_, W.bdl_iff.2 b, W.divHt_eq h.mass_eq b ▸ k, d⟩

theorem size_nonneg (h : HasDiv v x₀ σ R s δ) : 0 ≤ s := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  obtain ⟨B, b, k, -⟩ := (W.hasDiv_iff e).1 h
  exact (twistHt_nonneg (W.divisorDegree_sub e) b).trans k

theorem _root_.Grand.hasDiv_zero (r₀ : v.Rational x₀) : HasDiv v x₀ 0 R s δ ↔ ∃ B, v.Subbundle₃ B ∧ v.ht B ≤ s ∧ dist B R ≤ δ := by
  have e {B : Ω.Sub (ι ⊕ κ)} (b : v.Subbundle₃ B) : divHt v x₀ 0 0 B = v.ht B := by simp [divHt, marking, Slopes.markedHeight_twist_zero b]
  exact ⟨fun h => have ⟨B, b, h⟩ := (sub_self ⇑(0 : Profile G) ▸ h : HasDiv v x₀ (⇑(0 : Profile G) - ⇑(0 : Profile G)) R s δ).exists_bundle_divisorHeight_le; ⟨B, b, e b ▸ h⟩,
    fun ⟨B, b, h⟩ => ⟨r₀, 0, 0, sub_self _, rfl, B, b, (e b).symm ▸ h⟩⟩

theorem of_const (r₀ : v.Rational x₀) (c : v.const R) : HasDiv v x₀ 0 R 0 0 :=
  (hasDiv_zero r₀).2 ⟨R, (v.const_iff.1 c).1, (v.const_iff.1 c).2.le, by simp⟩

protected theorem perm (h : HasDiv v x₀ σ R s δ) (g) : HasDiv v x₀ σ (perm g R) s δ := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  obtain ⟨B, b, k, d⟩ := (W.hasDiv_iff e).1 h
  exact (W.hasDiv_iff e).2 ⟨perm g B, by simpa, by rwa [twistHt_perm g b], by simpa⟩

@[simp] theorem _root_.Grand.hasDiv_perm (g) : HasDiv v x₀ σ (perm g R) s δ ↔ HasDiv v x₀ σ R s δ := ⟨fun h => by simpa using h.perm g⁻¹, (·.perm g)⟩

theorem _root_.Grand.hasDiv_mtx_graph_iff : HasDiv v x₀ σ (matrixClass a).graph s δ ↔ HasDiv v x₀ σ a.1.graph s δ := by
  obtain ⟨g, e⟩ := InvertibleMatrixClass.exists_perm a; rw [← e, hasDiv_perm]

protected theorem relSymm (h : HasDiv v x₀ σ R s δ) : HasDiv v x₀ (-σ) R.relSymm s δ := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  obtain ⟨B, b, k, d⟩ := (W.hasDiv_iff e).1 h
  rw [neg_sub, W.hasDiv_iff e.symm]
  exact ⟨B.relSymm, Bdl.relSymm b, by rwa [← neg_sub, twistHt_relSymm (W.divisorDegree_sub e) b], by rw [Hom.map_relSymm]; exact (dist_comap_le ..).trans d⟩

protected theorem relComp (h' : HasDiv v x₀ σ' S t ε) (h : HasDiv v x₀ σ R s δ) : HasDiv v x₀ (σ' + σ) (S.relComp R) (t + s) (ε + δ) := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  obtain ⟨φ, φ', rfl, f⟩ := h'.exists_profiles
  obtain ⟨B, b, k, d⟩ := (W.hasDiv_iff e).1 h
  obtain ⟨B', b', k', d'⟩ := (W.hasDiv_iff f).1 h'
  rw [← add_sub_add_comm]
  refine (W.hasDiv_iff (ψ := φ + ψ) (ψ' := φ' + ψ') (by simp [e, f])).2 ⟨B'.relComp B, Bdl.relComp b' b, ?_, ?_⟩
  · rw [map_add, map_add, add_sub_add_comm]; exact (twistHt_relComp (W.divisorDegree_sub e) b b').trans (add_le_add k' k)
  · rw [Hom.map_relComp]; exact (dist_relComp ..).trans (add_le_add d' d)

protected theorem inf (h : HasDiv v x₀ σ R s δ) (h' : HasDiv v x₀ σ R' t ε) : HasDiv v x₀ σ (R ⊓ R') (s + t) (δ + ε) := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  rw [W.hasDiv_iff e] at h h' ⊢
  obtain ⟨B, b, k, d⟩ := h
  obtain ⟨B', b', k', d'⟩ := h'
  exact ⟨B ⊓ B', Bdl.inf b b', (twistHt_inf_le (W.divisorDegree_sub e) b b').trans (add_le_add k k'),
    by rw [Hom.map_inf]; exact (dist_inf_inf ..).trans (add_le_add d d')⟩

protected theorem top (r₀ : v.Rational x₀) (e : ψ.mass = ψ'.mass) : HasDiv v x₀ (⇑ψ - ⇑ψ') (⊤ : Ω.Sub (ι ⊕ κ)) 0 0 :=
  have ⟨W⟩ := nonempty_bridge r₀
  (W.hasDiv_iff e).2 ⟨⊤, Bdl.top, (twistHt_top (W.divisorDegree_sub e)).le, by simp⟩

theorem inf_pow {Q : Ω.Sub Unit} (h : HasDiv v x₀ σ R s δ) (c : v.const Q) (i : Indep R Q) : HasDiv v x₀ σ (R ⊓ Q.pow _) (rk Q * s) (rk Q * δ) := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  rw [W.hasDiv_iff e] at h ⊢
  obtain ⟨B, b, k, d⟩ := h
  obtain ⟨U, V, cu, cv, dis, r, q⟩ := i.exists_countable
  obtain ⟨g, f, o⟩ := exists_perm_off cv (On.mono r dis.subset_compl_right) (W.j B)
  rw [← W.j.map_perm, W.j.on_iff] at o
  obtain ⟨Q, rfl⟩ := W.field_iff.1 (v.const_le c)
  have n : Neutral Q := by rw [v.const_iff, W.bdl_iff, W.ht_eq] at c; exact c
  have b' : Bdl (perm g B) := by simpa
  refine ⟨perm g B ⊓ Q.pow _, Bdl.inf b' (Bdl.pow n.1), ?_, ?_⟩
  · rw [twistHt_inf_pow b' n (Indep.symm ⟨V, W.j.on_iff.1 q, o⟩), twistHt_perm g b, Emb.rk_eq]; gcongr; simp
  · rw [Hom.map_inf, Lax.map_pow, dist_inf_pow (Indep.symm ⟨V, q, W.j.on o⟩) i, ← f, W.j.map_perm, Emb.dist_eq, mul_comm]
    gcongr; simp

theorem down {U : Set Site} {E : Ω.Sub Unit} {R : Ω.Sub (Unit ⊕ Unit)} (h : HasDiv v x₀ σ R s δ) (c : Cancel U ⊥ E) (m : c.In v.const.toClass)
    (o : On c.newᶜ R) : HasDiv v x₀ σ (c.down R) (s / rk E) (δ / rk E) := by
  let f (a : Fin c.n) : Ω.Map Unit Unit := .comp (.ofMat (.pull fun _ => a)) c.ψ
  let X (a) := (f a).graph.relSymm.relComp ((R ⊓ c.Q.pow _).relComp (f a).graph)
  have x (a) : HasDiv v x₀ σ (X a) (rk c.Q * s) (rk c.Q * δ) := by
    have k : v.const (f a).graph := Class.HasMap.comp (.ofMat _) m.1
    simpa using (of_const h.1 (v.const.relSymm k)).relComp ((h.inf_pow m.2 (Indep.symm ⟨_, c.on_Q, o⟩)).relComp (of_const h.1 k))
  have e : c.down R = Finset.univ.inf X := by
    have q (y a) : (fun _ : Unit => c.ψ y a) ∈ c.Q := by
      have := c.range.le (le_sup_left (a := c.ψ.range) (Lin.Map.mem_image.2 ⟨y, mem_top, rfl⟩))
      rw [bot_sup_eq] at this; exact (mem_pow.1 this a).2
    refine rel_ext fun y z => ?_
    refine c.mem_down.trans (.trans (forall_congr' fun a => ?_) (mem_finsetInf.trans (forall_congr' fun _ => forall_prop_of_true (by simp))).symm)
    change _ ↔ (X a).Rel y z
    simp only [X, rel_relComp, Lin.Map.rel_graph, rel_relSymm, exists_eq_left', exists_eq_right', rel_inf]
    rw [and_iff_left (by simp [Lin.Sub.Rel, f, q]), show (⊥ : Ω.Sub Unit).pow (Unit ⊕ Unit) = ⊥ by simp, sup_bot_eq, Lin.Sub.Rel]
    congr! 1; ext (i | i) <;> simp [f]
  have k (A : Finset (Fin c.n)) : HasDiv v x₀ σ (A.inf X) (∑ _ ∈ A, rk c.Q * s) (∑ _ ∈ A, rk c.Q * δ) := by
    induction A using Finset.cons_induction with
    | empty => obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles; exact .top h.1 e
    | cons a A _ ih => rw [Finset.inf_cons, Finset.sum_cons, Finset.sum_cons]; exact (x a).inf ih
  have r : (rk E)⁻¹ = c.n * rk c.Q := inv_eq_of_mul_eq_one_left (by simpa [rk_bot] using c.scale)
  simpa [e, div_eq_inv_mul, r, mul_assoc] using k .univ

theorem change (h : HasDiv v x₀ σ R s δ) (e : ψ.mass = ψ'.mass) :
    HasDiv v x₀ (⇑ψ - ⇑ψ') R (s + Nat.card κ * ∫ g, |σ g - (ψ g - ψ' g)|) δ := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨φ, φ', rfl, f⟩ := h.exists_profiles
  obtain ⟨B, b, k, d⟩ := (W.hasDiv_iff f).1 h
  refine (W.hasDiv_iff e).2 ⟨B, b, (twistHt_le_add (W.div φ - W.div φ') _ B).trans ?_, d⟩
  gcongr
  have key (A B : Profile G) : ddeg |W.div A - W.div B| ≤ ∫ g, |A g - B g| := by
    have l (A B : Profile G) : W.div A - W.div B ≤ W.div (A - B + (B - A)) := by
      obtain ⟨X, x⟩ := exists_add_of_le (le_tsub_add (b := A) (a := B) |>.trans (add_le_add_left (le_self_add (b := B - A)) B))
      rw [sub_le_iff_le_add, ← map_add, x, map_add]; exact le_add_of_nonneg_right (W.div_nonneg X)
    refine (divisor_degree_mono (abs_le'.2 ⟨l A B, by rw [neg_sub, add_comm]; exact l B A⟩)).trans_eq ?_
    rw [W.divisorDegree_div, Divisor.mass_eq_integral]
    congr 1; ext g; simp [← max_zero_add_max_neg_zero_eq_abs_self]
  convert key (φ + ψ') (ψ + φ') using 3
  · simp only [map_add]; abel
  · simp only [Pi.sub_apply, Divisor.add_apply]; ring_nf

protected theorem hom {v' : C'.Var} {l : G.Level G'} {ρ : v.Hom v' l} (h : HasDiv v x₀ (⇑ψ - ⇑ψ') R s δ) (k : ρ.Takes x₀ x₁) (r : v.field R) :
    HasDiv v' x₁ (⇑(l.profile ψ) - ⇑(l.profile ψ')) (ρ.emb R) (l.scale * s) δ := by
  obtain ⟨B, b, le, d⟩ := h.exists_bundle_divisorHeight_le
  exact ⟨k.rational, _, _, rfl, by simp [h.mass_eq], _, (ρ.subbundle_emb_iff b.1).2 b, divHt_hom h.1 k b ▸ mul_le_mul_of_nonneg_left le l.scale_pos.le,
    by rwa [ρ.emb.dist_eq b.1 r]⟩

theorem hom_refl {Q : Type} [MulAction G Q] [Points G Q] {C' : Curve Ω' G Q} {x₁ : Q} {v' : C'.Var} {ρ : v.Hom v' (.refl G)} (h : HasDiv v x₀ σ R s δ)
    (k : ρ.Takes x₀ x₁) (r : v.field R) : HasDiv v' x₁ σ (ρ.emb R) s δ := by
  obtain ⟨ψ, ψ', rfl, -⟩ := h.exists_profiles; simpa using h.hom k r

protected theorem tr (h : HasDiv v x₀ σ R s δ) (g : G) (r : v.field R) : HasDiv v x₀ (fun u => σ (g * u)) (v.tr g R) s δ := by
  obtain ⟨r₀, ψ, ψ', rfl, e, B, b, h, d⟩ := h
  refine ⟨r₀, g⁻¹ • ψ, g⁻¹ • ψ', by ext; simp, by simpa, _, v.subbundle_translate g b, le_of_eq_of_le ?_ h, by rwa [(v.tr g).dist_eq b.1 r]⟩
  suffices ∀ w, v.h0m (marking x₀ (g⁻¹ • ψ) (g⁻¹ • ψ')) (v.tr g B) w = v.h0m (marking x₀ ψ ψ') B w by
    simp only [divHt, Curve.Var.htm, this, Divisor.mass_translate, (v.tr g).rk_eq b.1]
  intro w
  obtain ⟨T, m, rfl, x, y⟩ := Slopes.exists_dom b (v.subbundle_translate g b) w
  refine mul_left_cancel₀ T.unit_pos.ne' ((rk_marking r₀ (Curve.Ground.translate_mem m g) y).symm.trans (.trans ?_ (rk_marking r₀ m x)))
  simp [v.Γ_translate g m x, Divisor.translate_about]

protected theorem one (r₀ : v.Rational x₀) : HasDiv v x₀ 0 (1 : Auto Ω).1.graph 0 0 := of_const r₀ (Auto.one_mem _)

protected theorem mul (h : HasDiv v x₀ σ a.1.graph s δ) (k : HasDiv v x₀ σ' b.1.graph t ε) : HasDiv v x₀ (σ + σ') (a * b).1.graph (s + t) (δ + ε) :=
  Auto.graph_mul a b ▸ h.relComp k

protected theorem inv (h : HasDiv v x₀ σ a.1.graph s δ) : HasDiv v x₀ (-σ) a⁻¹.1.graph s δ := Auto.graph_inv a ▸ h.relSymm

protected theorem pow (h : HasDiv v x₀ σ a.1.graph s δ) : ∀ m : ℕ, HasDiv v x₀ ((m : ℝ) • σ) (a ^ m).1.graph (m * s) (m * δ)
  | 0 => by simpa only [Nat.cast_zero, zero_smul, zero_mul, pow_zero] using HasDiv.one h.1
  | m + 1 => by simpa only [Nat.cast_succ, add_smul, one_smul, add_one_mul, pow_succ] using (h.pow m).mul h

theorem tensor {X Y : InvertibleMatrixClass Ω} (h : HasDiv v x₀ σ X.graph s δ) (k : HasDiv v x₀ σ' Y.graph t ε) : HasDiv v x₀ (σ + σ') (X * Y).graph (s + t) (δ + ε) := by
  obtain ⟨a, b, i, rfl, rfl⟩ := InvertibleMatrixClass.exists_pair X Y
  rw [← matrixClass_mul_of_indep i]; rw [hasDiv_mtx_graph_iff] at *; exact h.mul k

end HasDiv

namespace HasDivisor
variable {I J : Type*} {l : Filter I} {F F' : I → Auto Ω}

theorem field (h : HasDivisor v x₀ σ l F) : ∀ᶠ i in l, v.field (F i).1.graph := (h 1 one_pos).mono fun _ => And.left

theorem eventually (h : HasDivisor v x₀ σ l F) (p : 0 < s) (q : 0 < δ) : ∀ᶠ i in l, HasDiv v x₀ σ (F i).1.graph s δ :=
  (h _ (lt_min p q)).mono fun _ h => h.2.mono (min_le_left ..) (min_le_right ..)

theorem comp {l' : Filter J} {f : J → I} (h : HasDivisor v x₀ σ l F) (t : Tendsto f l' l) : HasDivisor v x₀ σ l' fun j => F (f j) :=
  fun ε p => t.eventually (h ε p)

variable [IsRich Ω] [IsRich Ω']

protected theorem one (r₀ : v.Rational x₀) : HasDivisor v x₀ 0 l fun _ => 1 := fun _ p =>
  .of_forall fun _ => ⟨Auto.one_mem _, (HasDiv.one r₀).mono p.le p.le⟩

protected theorem mul (h : HasDivisor v x₀ σ l F) (k : HasDivisor v x₀ σ' l F') : HasDivisor v x₀ (σ + σ') l fun i => F i * F' i := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i h k using ⟨Auto.mul_mem h.1 k.1, add_halves ε ▸ h.2.mul k.2⟩

protected theorem inv (h : HasDivisor v x₀ σ l F) : HasDivisor v x₀ (-σ) l fun i => (F i)⁻¹ := fun ε p =>
  (h ε p).mono fun _ h => ⟨Auto.inv_mem h.1, h.2.inv⟩

protected theorem pow (h : HasDivisor v x₀ σ l F) : ∀ m : ℕ, HasDivisor v x₀ ((m : ℝ) • σ) l fun i => F i ^ m
  | 0 => fun ε p => (h ε p).mono fun _ h => ⟨Auto.one_mem _, (h.2.pow 0).mono (by simp [p.le]) (by simp [p.le])⟩
  | m + 1 => by simpa only [Nat.cast_succ, add_smul, one_smul, pow_succ] using (h.pow m).mul h

protected theorem hom {v' : C'.Var} {e : G.Level G'} {ρ : v.Hom v' e} (h : HasDivisor v x₀ (⇑ψ - ⇑ψ') l F) (k : ρ.Takes x₀ x₁) :
    HasDivisor v' x₁ (⇑(e.profile ψ) - ⇑(e.profile ψ')) l fun i => Auto.map ρ.emb.toPHom (F i) := fun ε p => by
  filter_upwards [h.field, h.eventually (div_pos p e.scale_pos) p] with i f h
  rw [Auto.graph_map _ f]
  exact ⟨ρ.field f, mul_div_cancel₀ ε e.scale_pos.ne' |>.le |> (h.hom k f).mono <| le_rfl⟩

end HasDivisor
end Grand
