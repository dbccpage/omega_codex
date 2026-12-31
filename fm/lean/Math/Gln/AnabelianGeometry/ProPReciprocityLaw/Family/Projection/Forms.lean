import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dimension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Projection
open Matrix MvPolynomial Module

variable {σ k : Type} [Field k]

def IsZariskiOpen (U : (σ → k) → Prop) : Prop :=
  ∀ x, U x → ∃ f : MvPolynomial σ k, eval x f ≠ 0 ∧ ∀ y, eval y f ≠ 0 → U y

theorem IsZariskiOpen.and {U V : (σ → k) → Prop} (hU : IsZariskiOpen U) (hV : IsZariskiOpen V) :
    IsZariskiOpen fun x => U x ∧ V x := by
  intro x hx
  obtain ⟨f, hf, hU⟩ := hU x hx.1
  obtain ⟨f', hf', hV⟩ := hV x hx.2
  refine ⟨f * f', ?_⟩
  simp only [map_mul, mul_ne_zero_iff]
  exact ⟨⟨hf, hf'⟩, fun y => And.imp (hU y) (hV y)⟩

theorem isZariskiOpen_forall {ι : Type} [Fintype ι] {U : ι → (σ → k) → Prop}
    (hU : ∀ i, IsZariskiOpen (U i)) : IsZariskiOpen fun x => ∀ i, U i x := by
  intro x hx
  choose f hf hU using fun i => hU i x (hx i)
  refine ⟨∏ i, f i, ?_⟩
  simp only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  exact ⟨hf, fun y hy i => hU i y (hy i)⟩

theorem eval_smul_of_isHomogeneous {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsHomogeneous d) (c : k)
    (x : σ → k) : eval (c • x) f = c ^ d * eval x f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hf.degree_eq_sum_deg_support hm]
  ring

variable [Fintype σ]

def linearForm (l : σ → k) : MvPolynomial σ k := ∑ a, C (l a) * X a

@[simp]
theorem eval_linearForm (l x : σ → k) : eval x (linearForm l) = l ⬝ᵥ x := by
  simp [linearForm, dotProduct]

@[simp]
theorem pderiv_linearForm (l : σ → k) (a : σ) : pderiv a (linearForm l) = C (l a) := by
  classical
  simp [linearForm, Pi.single_apply]

theorem isHomogeneous_linearForm (l : σ → k) : (linearForm l).IsHomogeneous 1 :=
  .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem exists_homogenisation (e : σ → k) (f : MvPolynomial σ k) :
    ∃ (h : MvPolynomial σ k) (d : ℕ), h.IsHomogeneous d ∧ ∀ x, e ⬝ᵥ x = 1 → eval x h = eval x f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, isHomogeneous_C _ _, fun _ _ => rfl⟩
  | add f f' hf hf' =>
    obtain ⟨h, d, hd, hf⟩ := hf
    obtain ⟨h', d', hd', hf'⟩ := hf'
    have he (n : ℕ) : (linearForm e ^ n).IsHomogeneous n := by
      simpa using (isHomogeneous_linearForm e).pow n
    exact ⟨_, _, (hd.mul (he d')).add ((he d).mul hd'), fun x hx => by simp [hx, hf x, hf' x]⟩
  | mul_X f a hf =>
    obtain ⟨h, d, hd, hf⟩ := hf
    exact ⟨_, _, hd.mul (isHomogeneous_X k a), fun x hx => by simp [hf x hx]⟩

theorem IsZariskiOpen.exists_isHomogeneous [Infinite k] {U : (σ → k) → Prop} (hU : IsZariskiOpen U)
    (hcone : ∀ x (c : k), c ≠ 0 → U x → U (c • x)) {T : Set (σ → k)} (hT : T.Finite) (e : σ → k)
    (hTU : ∀ x ∈ T, e ⬝ᵥ x ≠ 0 ∧ U x) : ∃ (h : MvPolynomial σ k) (d : ℕ), h.IsHomogeneous d ∧
      (∀ x ∈ T, eval x h ≠ 0) ∧ ∀ x, eval x h ≠ 0 → e ⬝ᵥ x ≠ 0 ∧ U x := by
  have := hT.to_subtype
  obtain ⟨f, hf, hfT⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists
    ((vanishingIdeal k {x | ¬U x}).restrictScalars k)
    (fun x : T => (aeval ((e ⬝ᵥ x.1)⁻¹ • x.1)).toLinearMap) fun x => by
      obtain ⟨f, hf, hfU⟩ := hU _ (hcone x _ (inv_ne_zero (hTU x x.2).1) (hTU x x.2).2)
      exact ⟨f, fun y hy => not_not.1 (mt (hfU y) hy), hf⟩
  obtain ⟨h, d, hd, hh⟩ := exists_homogenisation e f
  have key (x : σ → k) : eval x (linearForm e * h) ≠ 0 ↔
      e ⬝ᵥ x ≠ 0 ∧ eval ((e ⬝ᵥ x)⁻¹ • x) f ≠ 0 := by
    rw [map_mul, mul_ne_zero_iff, eval_linearForm]
    refine and_congr_right fun hx => ?_
    rw [← hh _ (by simp [hx]), eval_smul_of_isHomogeneous hd]
    simp [hx]
  refine ⟨_, _, (isHomogeneous_linearForm e).mul hd,
    fun x hx => (key x).2 ⟨(hTU x hx).1, hfT ⟨x, hx⟩⟩, fun x hx => ?_⟩
  obtain ⟨he, hx⟩ := (key x).1 hx
  exact ⟨he, by simpa [he] using hcone _ _ he (not_not.1 (mt (hf _) hx))⟩

def IsLinearFamily (f : (σ → k) → (σ → k) → k) : Prop :=
  ∃ m : σ → MvPolynomial σ k, ∀ x v, f x v = ∑ a, eval x (m a) * v a

theorem isLinearFamily_single {f : (σ → k) → (σ → k) → k} (P : MvPolynomial σ k) (a : σ)
    (h : ∀ x v, f x v = eval x P * v a) : IsLinearFamily f := by
  classical
  exact ⟨Pi.single a P, fun x v => by simp [h, Pi.single_apply, apply_ite (eval x)]⟩

theorem IsLinearFamily.add {f f' : (σ → k) → (σ → k) → k} (hf : IsLinearFamily f)
    (hf' : IsLinearFamily f') : IsLinearFamily fun x v => f x v + f' x v := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨m', hm'⟩ := hf'
  exact ⟨m + m', fun x v => by simp [hm, hm', add_mul, Finset.sum_add_distrib]⟩

theorem isLinearFamily_sum {ι : Type} [Fintype ι] {f : ι → (σ → k) → (σ → k) → k}
    (hf : ∀ i, IsLinearFamily (f i)) : IsLinearFamily fun x v => ∑ i, f i x v := by
  choose m hm using hf
  exact ⟨∑ i, m i, fun x v => by simpa [hm, Finset.sum_mul] using Finset.sum_comm⟩

def IsLinearSystem (L : (σ → k) → (σ → k) → Prop) : Prop :=
  ∃ M : Set (σ → MvPolynomial σ k), ∀ x v, L x v ↔ ∀ m ∈ M, ∑ a, eval x (m a) * v a = 0

variable {L L' : (σ → k) → (σ → k) → Prop}

theorem IsLinearFamily.eq {f f' : (σ → k) → (σ → k) → k} (hf : IsLinearFamily f)
    (hf' : IsLinearFamily f') : IsLinearSystem fun x v => f x v = f' x v := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨m', hm'⟩ := hf'
  exact ⟨{m - m'}, fun x v => by simp [hm, hm', sub_mul, sub_eq_zero]⟩

theorem isLinearSystem_dotProduct (l : σ → k) : IsLinearSystem fun _ v => l ⬝ᵥ v = 0 :=
  ⟨{C ∘ l}, by simp [dotProduct]⟩

theorem IsLinearSystem.and (hL : IsLinearSystem L) (hL' : IsLinearSystem L') :
    IsLinearSystem fun x v => L x v ∧ L' x v := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨M', hM'⟩ := hL'
  exact ⟨M ∪ M', fun x v => by simp [hM, hM', or_imp, forall_and]⟩

theorem isLinearSystem_forall {ι : Sort*} {L : ι → (σ → k) → (σ → k) → Prop}
    (hL : ∀ i, IsLinearSystem (L i)) : IsLinearSystem fun x v => ∀ i, L i x v := by
  choose M hM using hL
  exact ⟨⋃ i, M i, fun x v => by simpa [hM] using forall_comm⟩

def orthogonal (l : σ → k) : Submodule k (σ → k) := LinearMap.ker (dotProductBilin k k l)

@[simp]
theorem mem_orthogonal {l v : σ → k} : v ∈ orthogonal l ↔ l ⬝ᵥ v = 0 := Iff.rfl

theorem IsLinearSystem.of_mem_span (hL : IsLinearSystem L) {x v : σ → k}
    (hv : v ∈ Submodule.span k {v | L x v}) : L x v := by
  obtain ⟨M, hM⟩ := hL
  exact (hM x v).2 fun m hm =>
    (Submodule.span_le (p := orthogonal fun a => eval x (m a))).2 (fun w hw => (hM x w).1 hw m hm) hv

theorem exists_dotProduct_ne_zero {W : Submodule k (σ → k)} {v : σ → k} (hv : v ∉ W) :
    ∃ l, l ⬝ᵥ v ≠ 0 ∧ ∀ w ∈ W, w ⬝ᵥ l = 0 := by
  classical
  obtain ⟨f, hf, hW⟩ := W.exists_le_ker_of_notMem hv
  obtain ⟨l, rfl⟩ := (dotProductEquiv k σ).surjective f
  exact ⟨l, hf, fun w hw => (dotProduct_comm w l).trans (hW hw)⟩

theorem IsLinearSystem.isZariskiOpen (hL : IsLinearSystem L) :
    IsZariskiOpen fun x => ∀ v, L x v → v = 0 := by
  classical
  intro x hx
  obtain ⟨M, hM⟩ := hL
  let value (y : σ → k) : (σ → MvPolynomial σ k) →ₗ[k] σ → k := (aeval y).toLinearMap.compLeft σ
  have hsurj (w : σ → k) : w ∈ (Submodule.span k M).map (value x) := by
    by_contra hw
    obtain ⟨l, hl, hW⟩ := exists_dotProduct_ne_zero hw
    obtain rfl := hx l ((hM x l).2 fun m hm => hW (value x m) ⟨m, Submodule.subset_span hm, rfl⟩)
    simp at hl
  choose N hN hNx using fun i => hsurj ((1 : Matrix σ σ k) i)
  refine ⟨(Matrix.of N).det, ?_, fun y hy v hv => ?_⟩
  · rw [RingHom.map_det, show (eval x).mapMatrix (Matrix.of N) = 1 from _root_.funext hNx]
    simp
  · rw [RingHom.map_det] at hy
    refine eq_zero_of_mulVec_eq_zero hy (_root_.funext fun i => (dotProduct_comm _ _).trans ?_)
    exact (Submodule.span_le (p := (orthogonal v).comap (value y))).2
      (fun m hm => (dotProduct_comm v (value y m)).trans ((hM y v).1 hv m hm)) (hN i)

def Separates (L : (σ → k) → (σ → k) → Prop) (e : σ → k) {n : ℕ} (s : Fin n → σ → k) (x : σ → k) :
    Prop :=
  ∀ v, L x v → e ⬝ᵥ v = 0 → (∀ j, s j ⬝ᵥ v = 0) → v = 0

theorem IsLinearSystem.isZariskiOpen_separates (hL : IsLinearSystem L) (e : σ → k) {n : ℕ}
    (s : Fin n → σ → k) : IsZariskiOpen (Separates L e s) := by
  unfold Separates
  simpa only [and_imp] using (hL.and ((isLinearSystem_dotProduct e).and
    (isLinearSystem_forall fun j => isLinearSystem_dotProduct (s j)))).isZariskiOpen

theorem Separates.smul {e x : σ → k} {n : ℕ} {s : Fin n → σ → k} (h : Separates L e s x)
    (hL : ∀ (c : k) x v, L x v → L (c • x) (c • v)) {c : k} (hc : c ≠ 0) :
    Separates L e s (c • x) := by
  intro v hv he hs
  simpa [hc] using h (c⁻¹ • v) (by simpa [hc] using hL c⁻¹ _ _ hv) (by simp [he]) (by simp [hs])

theorem finrank_inf_orthogonal_lt {V : Submodule k (σ → k)} {l v : σ → k} (hv : v ∈ V)
    (hl : l ⬝ᵥ v ≠ 0) : finrank k ↥(V ⊓ orthogonal l) < finrank k V :=
  Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun h => hl (h hv))

variable [Infinite k] (P : Submodule k (σ → k))

theorem exists_forall_dotProduct_ne_zero {T : Set (σ → k)} (hT : T.Finite)
    (h : ∀ x ∈ T, ∃ l ∈ P, l ⬝ᵥ x ≠ 0) : ∃ l ∈ P, ∀ x ∈ T, l ⬝ᵥ x ≠ 0 := by
  have := hT.to_subtype
  obtain ⟨l, hl, hT⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists P
    (fun x : T => (dotProductBilin k k).flip x.1) fun x => h x x.2
  exact ⟨l, hl, fun x hx => hT ⟨x, hx⟩⟩

theorem exists_separating_forms {ι : Type} [Finite ι] (n : ℕ) (V : ι → Submodule k (σ → k))
    (hV : ∀ i, finrank k (V i) ≤ n) (h : ∀ i, ∀ v ∈ V i, (∀ l ∈ P, l ⬝ᵥ v = 0) → v = 0) :
    ∃ s : Fin n → σ → k, (∀ j, s j ∈ P) ∧ ∀ i, ∀ v ∈ V i, (∀ j, s j ⬝ᵥ v = 0) → v = 0 := by
  induction n generalizing V with
  | zero =>
    refine ⟨0, by simp, fun i v hv _ => ?_⟩
    simpa [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (hV i))] using hv
  | succ n ih =>
    choose v hv hv0 using fun i : {i // V i ≠ ⊥} => (Submodule.ne_bot_iff _).1 i.2
    obtain ⟨l, hl, hlv⟩ := exists_forall_dotProduct_ne_zero P (Set.finite_range v) <| by
      rintro _ ⟨i, rfl⟩
      by_contra! H
      exact hv0 i (h i _ (hv i) H)
    obtain ⟨s, hs, hsV⟩ := ih (fun i => V i ⊓ orthogonal l) (fun i => by
      by_cases hi : V i = ⊥
      · exact ((Submodule.finrank_mono inf_le_left).trans_eq
          (Submodule.finrank_eq_zero.2 hi)).trans n.zero_le
      · exact Nat.le_of_lt_succ
          ((finrank_inf_orthogonal_lt (hv ⟨i, hi⟩) (hlv _ ⟨_, rfl⟩)).trans_le (hV i)))
      fun i w hw => h i w hw.1
    exact ⟨Fin.cons l s, Fin.forall_fin_succ.2 ⟨hl, hs⟩,
      fun i w hw H => hsV i w ⟨hw, H 0⟩ fun j => H j.succ⟩

theorem IsLinearSystem.exists_separates (hL : IsLinearSystem L) {T : Set (σ → k)} (hT : T.Finite)
    {e : σ → k} (he : ∀ x ∈ T, e ⬝ᵥ x ≠ 0) (hself : ∀ x ∈ T, L x x) {n : ℕ}
    (hrank : ∀ x ∈ T, finrank k (Submodule.span k {v | L x v}) ≤ n + 1)
    (h : ∀ x ∈ T, ∀ v, L x v → (∀ l ∈ P, l ⬝ᵥ v = 0) → ∃ y ∈ T, ∃ c : k, c • y = v) :
    ∃ s : Fin n → σ → k, (∀ j, s j ∈ P) ∧ ∀ x ∈ T, Separates L e s x := by
  have := hT.to_subtype
  obtain ⟨s, hs, hsV⟩ := exists_separating_forms P n
    (fun x : T => Submodule.span k {v | L x v} ⊓ orthogonal e)
    (fun x => Nat.le_of_lt_succ ((finrank_inf_orthogonal_lt
      (Submodule.subset_span (s := {v | L x v}) (hself x x.2)) (he x x.2)).trans_le (hrank x x.2)))
    fun x v hv H => by
      obtain ⟨y, hy, c, rfl⟩ := h x x.2 v (hL.of_mem_span hv.1) H
      obtain rfl : c = 0 := by simpa [he y hy] using hv.2
      exact zero_smul _ _
  exact ⟨s, hs, fun x hx v hv hev => hsV ⟨x, hx⟩ v ⟨Submodule.subset_span hv, hev⟩⟩

theorem exists_forms_without_common_zero {n : ℕ} {S : Set (σ → k)} (hS : HasDimLE S n)
    (hcone : ∀ x ∈ S, ∀ c : k, c ≠ 0 → c • x ∈ S) (h : ∀ x ∈ S, ∃ l ∈ P, l ⬝ᵥ x ≠ 0) :
    ∃ s : Fin n → σ → k, (∀ j, s j ∈ P) ∧ ∀ x ∈ S, ¬∀ j, s j ⬝ᵥ x = 0 := by
  induction n generalizing S with
  | zero =>
    refine ⟨0, by simp, fun x hx _ => ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simpa using h 0 hx
    exact Set.infinite_of_injOn_mapsTo (smul_left_injective k hx0).injOn (s := {0}ᶜ) (hcone x hx)
      (Set.finite_singleton 0).infinite_compl hS.finite
  | succ n ih =>
    obtain ⟨T, hTS, hT, hcut⟩ := hS.exists_finite_cut
    obtain ⟨l, hl, hlT⟩ := exists_forall_dotProduct_ne_zero P hT fun x hx => h x (hTS hx)
    specialize hcut (linearForm l)
    simp only [eval_linearForm] at hcut
    obtain ⟨s, hs, hsS⟩ := ih (hcut hlT) (fun x hx c hc => ⟨hcone x hx.1 c hc, by simp [hx.2]⟩)
      fun x hx => h x hx.1
    exact ⟨Fin.cons l s, Fin.forall_fin_succ.2 ⟨hl, hs⟩,
      fun x hx H => hsS x ⟨hx, H 0⟩ fun j => H j.succ⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Projection
