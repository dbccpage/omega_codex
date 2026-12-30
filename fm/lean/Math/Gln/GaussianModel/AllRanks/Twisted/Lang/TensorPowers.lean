import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.AllRanks.Theta.DivisorRules
import Gln.GaussianModel.AllRanks.Twisted.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.Mixture

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass MeasureTheory Theta Finset
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {x₀ : P}
  {ι κ I : Type} [Finite ι] [Finite κ] {ψ ψ' : Profile G} {σ σ' b m : G → ℝ} {s t δ ε : ℝ} {l : ℕ}

protected theorem HasDiv.sup {R R' : Ω.Sub (ι ⊕ κ)} (h : HasDiv v x₀ σ R s δ) (h' : HasDiv v x₀ σ R' t ε) : HasDiv v x₀ σ (R ⊔ R') (s + t) (δ + ε) := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  rw [W.hasDiv_iff e] at h h' ⊢
  obtain ⟨B, b, k, d⟩ := h
  obtain ⟨B', b', k', d'⟩ := h'
  refine ⟨B ⊔ B', Bdl.sup b b', ?_, by rw [Hom.map_sup]; exact (dist_sup_sup ..).trans (add_le_add d d')⟩
  have := twistHt_nonneg (W.divisorDegree_sub e) (Bdl.inf b b')
  unfold twistHt at *
  linarith [deg_sup_add_inf (Sum.elim (fun _ => 0) fun _ => -(W.div ψ - W.div ψ')) b b']

protected theorem HasDiv.finsetSup {A : Finset I} (n : A.Nonempty) {R : I → Ω.Sub (ι ⊕ κ)} {s δ : I → ℝ} (h : ∀ i, HasDiv v x₀ σ (R i) (s i) (δ i)) :
    HasDiv v x₀ σ (A.sup R) (∑ i ∈ A, s i) (∑ i ∈ A, δ i) := by
  induction n using Nonempty.cons_induction with
  | singleton i => simpa using h i
  | cons i A _ _ k => simpa only [sup_cons, sum_cons] using (h i).sup k

protected theorem HasDiv.mix [Fintype I] {Q : Partition Ω I} {R : I → Ω.Sub (ι ⊕ κ)} (c : Q.In v.const.toClass) (o : ∀ i, Q.Off (R i))
    (h : ∀ i, HasDiv v x₀ σ (R i) s δ) : HasDiv v x₀ σ (Q.mix R) s δ := by
  simpa only [Q.mean_const, Partition.mix] using HasDiv.finsetSup (Q.exists_ne_bot.imp fun i _ => mem_univ i) fun i => (h i).inf_pow (c i) (o i i)

namespace Twisted

variable {𝒜 ℬ : Set (Auto Ω)} {a : Auto Ω}

variable (v) in
def HasPow (𝒜 : Set (Auto Ω)) (l : ℕ) (σ : G → ℝ) (s δ : ℝ) : Prop := ∀ X ∈ (matrixClass '' 𝒜) ^ l, HasDiv v v.base σ X.graph s δ

theorem HasPow.mono (h : HasPow v 𝒜 l σ s δ) (a : s ≤ t) (b : δ ≤ ε) : HasPow v 𝒜 l σ t ε := fun X m => (h X m).mono a b

protected theorem HasPow.inv (h : HasPow v 𝒜 l σ s δ) : HasPow v 𝒜⁻¹ l (-σ) s δ := fun X m => by
  obtain ⟨a, rfl⟩ := X.exists_rep
  have : matrixClass '' 𝒜⁻¹ = (matrixClass '' 𝒜)⁻¹ := by simp only [← Set.image_inv_eq_inv, Set.image_image, matrixClass_inv]
  rw [this, inv_pow, Set.mem_inv, ← matrixClass_inv] at m
  simpa only [inv_inv, hasDiv_mtx_graph_iff] using (hasDiv_mtx_graph_iff.1 (h _ m)).inv

protected theorem HasPow.mul (h : HasPow v 𝒜 l σ s δ) (k : HasPow v ℬ l σ' t ε) : HasPow v (𝒜 * ℬ) l (σ + σ') (s + t) (δ + ε) := fun X m => by
  obtain ⟨a, b, x, y, rfl⟩ : ∃ a b, matrixClass a ∈ (matrixClass '' 𝒜) ^ l ∧ matrixClass b ∈ (matrixClass '' ℬ) ^ l ∧ X = matrixClass (a * b) := by
    clear h k
    induction l generalizing X with
    | zero => exact ⟨1, 1, by simpa using m⟩
    | succ l ih =>
      obtain ⟨X, m, _, ⟨_, ⟨c, x', d, y', rfl⟩, rfl⟩, rfl⟩ := m
      obtain ⟨a, b, x, y, rfl⟩ := ih X m
      obtain ⟨S, cS, oa, ob⟩ := Site.exists_large ((eventually_on a.1.graph).and (eventually_on b.1.graph))
      obtain ⟨T, cT, oc, od⟩ := Site.exists_large ((eventually_on c.1.graph).and (eventually_on d.1.graph))
      obtain ⟨g, -, j⟩ := exists_perm_disjoint Set.countable_empty cT cS (by simp)
      have e {a c : Auto Ω} (o : On S a.1.graph) (o' : On T c.1.graph) : matrixClass a * matrixClass c = matrixClass (a * Auto.copy g c) := by
        rw [matrixClass_mul_of_indep (Auto.graph_copy g c ▸ On.indep o (On.image o' g) j), matrixClass_copy]
      refine ⟨a * Auto.copy g c, b * Auto.copy g d, ⟨_, x, _, ⟨c, x', rfl⟩, e oa oc⟩, ⟨_, y, _, ⟨d, y', rfl⟩, e ob od⟩,
        (e (Auto.mul_mem oa ob) (Auto.mul_mem oc od)).trans ?_⟩
      rw [map_mul, (Auto.commute (Auto.graph_copy g c ▸ On.indep ob (On.image oc g) j)).mul_mul_mul_comm]
  exact hasDiv_mtx_graph_iff.2 ((hasDiv_mtx_graph_iff.1 (h _ x)).mul (hasDiv_mtx_graph_iff.1 (k _ y)))

variable (v) in
def small (s δ : ℝ) : Set (Auto Ω) := {a | HasDiv v v.base 0 a.1.graph s δ}

theorem hasPow_small : ∀ l : ℕ, HasPow v (small v s δ) l 0 (l * s) (l * δ)
  | 0, _, (m : _ = matrixClass 1) => m ▸ hasDiv_mtx_graph_iff.2 (by simpa using HasDiv.one v.rational_base)
  | l + 1, _, ⟨X, m, _, ⟨a, h, rfl⟩, rfl⟩ => by simpa [add_one_mul] using (hasPow_small l X m).tensor (hasDiv_mtx_graph_iff.2 h)

theorem finsetSup_relComp (A : Finset I) (R : I → Ω.Sub (Unit ⊕ Unit)) (a : Auto Ω) : (A.sup R).relComp a.1.graph = A.sup fun i => (R i).relComp a.1.graph := by
  have (R : Ω.Sub (Unit ⊕ Unit)) (a : Auto Ω) (x y) : (R.relComp a.1.graph).Rel x y ↔ R.Rel (a • x) y := by simp [Auto.apply_eq]
  have g : GaloisConnection (fun R : Ω.Sub (Unit ⊕ Unit) => R.relComp a.1.graph) (·.relComp a⁻¹.1.graph) := fun R S => by
    simp only [rel_le_iff, this]; exact (MulAction.toPerm a).forall_congr (by simp)
  exact apply_sup_eq_sup_comp (fun R : Ω.Sub (Unit ⊕ Unit) => R.relComp a.1.graph) (fun _ _ => g.l_sup) g.l_bot

protected theorem HasPow.mix [Fintype I] {Q : Partition Ω I} {b : I → Auto Ω} (h : HasPow v 𝒜 l σ s δ) (c : Q.In v.const.toClass) (o : ∀ i, Q.Off (b i).1.graph)
    (m : ∀ i, b i ∈ 𝒜) (e : a.1.graph = Q.mix fun i => (b i).1.graph) : HasDiv v v.base σ (matrixClass a ^ l).graph s δ := by
  suffices ∀ l (X : InvertibleMatrixClass Ω), (∀ Y ∈ (matrixClass '' 𝒜) ^ l, HasDiv v v.base σ (Y * X).graph s δ) → HasDiv v v.base σ (matrixClass a ^ l * X).graph s δ by
    simpa using this l 1 fun Y m => by simpa using h Y m
  refine Nat.rec (by simp) fun l ih X k => ?_
  rw [pow_succ, mul_assoc]
  refine ih _ fun Y y => ?_
  replace k i := k _ ⟨Y, y, _, ⟨_, m i, rfl⟩, rfl⟩
  obtain ⟨S, cS, oQ⟩ := Site.exists_large (Filter.eventually_all.2 fun i => (eventually_on (Q i)).and (eventually_on (b i).1.graph))
  obtain ⟨d, od, f⟩ := (Y * X).exists_off cS
  have i i := On.indep_compl (oQ i).2 od
  have j i := (On.indep_compl (oQ i).1 od).symm
  simp only [mul_comm Y (matrixClass _), mul_assoc, ← f, ← matrixClass_mul_of_indep (i _), hasDiv_mtx_graph_iff] at k
  rw [mul_left_comm, ← f, ← matrixClass_mul_of_indep (e ▸ On.indep_compl (Partition.In.mix (fun i => (oQ i).1) fun i => (oQ i).2) od), hasDiv_mtx_graph_iff]
  convert HasDiv.mix c (fun i => Auto.mul_mem (o i) j) k
  rw [Auto.graph_mul, e, Partition.mix, finsetSup_relComp]
  refine sup_congr rfl fun i _ => rel_ext fun x y => ?_
  have : d.1 x ∈ Q i ↔ x ∈ Q i := by conv_lhs => rw [← Auto.smul_of_indep (j i), Auto.mem_smul, Auto.apply_eq, inv_smul_smul]
  have p (x y) : ((Q i).pow (Unit ⊕ Unit)).Rel x y ↔ x ∈ Q i ∧ y ∈ Q i := by simp [Lin.Sub.Rel, Unique.forall_iff]
  simp [p, this]

variable (v) in
def IsSpread (b m : G → ℝ) (δ ε : ℝ) (R : Ω.Sub (Unit ⊕ Unit)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Y : I → Ω.Sub Unit) (σ : I → G → ℝ) (S : I → Ω.Sub (Unit ⊕ Unit)), ∑ i, rk (Y i) = 1 ∧
    (∀ i, v.const (Y i) ∧ S i ≤ (Y i).pow _ ∧ HasDiv v v.base (σ i) (S i) (rk (Y i) * δ) (rk (Y i) * δ) ∧ ∀ ξ, |σ i ξ| ≤ b ξ) ∧
      ∫ ξ, |∑ i, rk (Y i) * σ i ξ - m ξ| ≤ δ ∧ dist (univ.sup S) R ≤ ε

theorem mean_sqrt_le [Fintype I] {q x : I → ℝ} (p : ∀ i, 0 ≤ q i) (one : ∑ i, q i = 1) {b V : ℝ} (z : 0 ≤ V) (l : ∀ i, |x i| ≤ b) (y) :
    ∑ i, q i * √((y - x i) ^ 2 + V) ≤ √((y - ∑ i, q i * x i) ^ 2 + (V + b ^ 2)) := by
  refine (Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (fun i _ => p i) one fun i _ => show 0 ≤ (y - x i) ^ 2 + V by positivity).trans (Real.sqrt_le_sqrt ?_)
  calc _ ≤ ∑ i, (q i * (y ^ 2 + V + b ^ 2) - 2 * y * (q i * x i)) := sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (l i)).1 (abs_le.1 (l i)).2) (p i)
        rw [smul_eq_mul]; linarith
    _ ≤ _ := by rw [sum_sub_distrib, ← sum_mul, ← mul_sum, one]; linarith [sq_nonneg (∑ i, q i * x i)]

theorem hasPow_spread (ib : Integrable b) (im : Integrable m) (z : ∀ ξ, 0 ≤ b ξ) (e : ψ.mass = ψ'.mass) :
    HasPow v {a | IsSpread v b m δ ε a.1.graph} l (⇑ψ - ⇑ψ') (2 * l * δ + (∫ ξ, |l * m ξ - (ψ ξ - ψ' ξ)|) + √l * ∫ ξ, b ξ) (l * (δ + ε)) := fun X x => by
  have le (l : ℕ) (y ξ) : √(y ^ 2 + l * b ξ ^ 2) ≤ |y| + √l * b ξ := Real.sqrt_le_iff.2 ⟨by have := z ξ; positivity, by
    rw [add_sq, mul_pow, Real.sq_sqrt l.cast_nonneg, sq_abs]; have := z ξ; gcongr; exact le_add_of_nonneg_right (by positivity)⟩
  have int (l : ℕ) {f : G → ℝ} (i : Integrable f) : Integrable fun ξ => √(f ξ ^ 2 + l * b ξ ^ 2) :=
    (i.abs.add (ib.const_mul √l)).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable ((i.1.pow 2).add ((ib.1.pow 2).const_mul (l : ℝ))))
      (.of_forall fun ξ => by simpa [abs_of_nonneg] using le l _ ξ)
  have ip (ψ ψ' : Profile G) : Integrable (⇑ψ - ⇑ψ') := ψ.integrable.sub ψ'.integrable
  obtain ⟨M, iM, d, h⟩ : ∃ M : G → ℝ, Integrable M ∧ ∫ ξ, |M ξ - l * m ξ| ≤ l * δ ∧ ∀ ψ ψ' : Profile G, ψ.mass = ψ'.mass →
      HasDiv v v.base (⇑ψ - ⇑ψ') X.graph (l * δ + ∫ ξ, √((ψ ξ - ψ' ξ - M ξ) ^ 2 + l * b ξ ^ 2)) (l * (δ + ε)) := by
    clear e
    induction l generalizing X with
    | zero =>
      obtain rfl : X = matrixClass 1 := x
      exact ⟨0, by simp, by simp, fun ψ ψ' e => hasDiv_mtx_graph_iff.2 (by simpa [Real.sqrt_sq_eq_abs, abs_sub_comm] using (HasDiv.one v.rational_base).change e)⟩
    | succ l ih =>
    obtain ⟨X, x, _, ⟨a, ⟨I, _, Y, σ, S, one, k, mean, near⟩, rfl⟩, rfl⟩ := x
    obtain ⟨M, iM, d, h⟩ := ih X x
    choose cY lS k lb using k
    choose φ φ' eσ eφ using fun i => (k i).exists_profiles
    have iσ i : Integrable (σ i) := eσ i ▸ ip ..
    have iN := integrable_finsetSum univ fun i _ => (iσ i).const_mul (rk (Y i))
    refine ⟨_, iM.add iN, ?_, fun ψ ψ' e => ?_⟩
    · have i := (iM.sub (im.const_mul l)).abs
      refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.add (iN.sub im).abs) (.of_forall fun ξ => ?_)).trans
        ((integral_add i (iN.sub im).abs).trans_le ((add_le_add d mean).trans_eq (by push_cast; ring)))
      exact le_trans (le_of_eq (congrArg _ (by simp; ring))) (abs_add_le ..)
    obtain ⟨T, cT, oa, oY⟩ := Site.exists_large ((eventually_on a.1.graph).and (Filter.eventually_all.2 fun i => eventually_on (Y i)))
    obtain ⟨c, oc, rfl⟩ := X.exists_off cT
    have part i : HasDiv v v.base (⇑ψ - ⇑ψ') ((S i).relComp c.1.graph)
        (rk (Y i) * ((l + 1) * δ) + ∫ ξ, rk (Y i) * √((ψ ξ - ψ' ξ - M ξ - σ i ξ) ^ 2 + l * b ξ ^ 2)) (rk (Y i) * (δ + l * (δ + ε))) := by
      have j := (On.indep_compl (oY i) oc).symm
      convert (k i).relComp ((hasDiv_mtx_graph_iff.1 (h (ψ + φ' i) (ψ' + φ i) (by simp [e, eφ]))).inf_pow (cY i) j) using 1
      · ext; simp [← eσ]; ring
      · refine rel_ext fun x y => ?_
        have : c.1 x ∈ Y i ↔ x ∈ Y i := by conv_lhs => rw [← Auto.smul_of_indep j, Auto.mem_smul, Auto.apply_eq, inv_smul_smul]
        have p (x y) : ((Y i).pow (Unit ⊕ Unit)).Rel x y ↔ x ∈ Y i ∧ y ∈ Y i := by simp [Lin.Sub.Rel, Unique.forall_iff]
        have := rel_le_iff.1 (lS i) (c.1 x) y
        simp_all [and_assoc]
      · have this ξ : (ψ + φ' i) ξ - (ψ' + φ i) ξ - M ξ = ψ ξ - ψ' ξ - M ξ - σ i ξ := by simp [← eσ]; ring
        simp only [integral_const_mul, this]; ring
      · ring
    beta_reduce
    rw [mul_comm, ← matrixClass_mul_of_indep (On.indep_compl oa oc), hasDiv_mtx_graph_iff]
    refine ((HasDiv.finsetSup (nonempty_of_sum_ne_zero (one.trans_ne one_ne_zero)) part).move (ε := ε) ?_).mono ?_ (by rw [← sum_mul, one]; push_cast; linarith)
    · grw [← finsetSup_relComp, Auto.graph_mul, dist_relComp, dist_self, add_zero, near]
    have i i := (int l (((ip ψ ψ').sub iM).sub (iσ i))).const_mul (rk (Y i))
    rw [sum_add_distrib, ← sum_mul, one, one_mul, ← integral_finsetSum _ fun j _ => by exact i j]
    refine add_le_add (by simp) (integral_mono (integrable_finsetSum _ fun j _ => i j) (int _ ((ip ψ ψ').sub (iM.add iN))) fun ξ => ?_)
    simpa [add_one_mul, ← sub_sub] using mean_sqrt_le (V := l * b ξ ^ 2) (fun i => rk_nonneg (Y i)) one (by positivity) (lb · ξ) (ψ ξ - ψ' ξ - M ξ)
  refine (h ψ ψ' e).mono ?_ le_rfl
  have i : Integrable fun ξ => |M ξ - l * m ξ| := (iM.sub (im.const_mul l)).abs
  have j : Integrable fun ξ => |l * m ξ - (ψ ξ - ψ' ξ)| := ((im.const_mul l).sub (ip ψ ψ')).abs
  have := integral_mono (int l ((ip ψ ψ').sub iM)) ((i.add j).add (ib.const_mul √l)) fun ξ => (le ..).trans (by simp; grind)
  rw [integral_add' (i.add j) (ib.const_mul _), integral_add' i j, integral_const_mul] at this
  dsimp at this; linarith

end Twisted
end Grand
