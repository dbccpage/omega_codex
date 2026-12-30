import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReductionSpecialFibre
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.IntegralThetaNorm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.Congruences
noncomputable section
open Filter Topology
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.WittRigidity
open Good
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {f g : (J → ℂ) → ℂ} {a a' z : J → ℂ}
  {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {m m' : ℕ}

theorem mul_mem_NI (h : f ∈ IntegralNormalisedThetaSet L H ι) (k : g ∈ IntegralNormalisedThetaSet L H' ι) : f * g ∈ IntegralNormalisedThetaSet L (H + H') ι :=
  ⟨N_mul h.1 k.1, fun z hz => (complexPadicIntegers ι).mul_mem (h.2 z hz) (k.2 z hz)⟩

theorem pow_mem_NI (h : f ∈ IntegralNormalisedThetaSet L H ι) (m : ℕ) : f ^ m ∈ IntegralNormalisedThetaSet L (m • H) ι := ⟨N_pow h.1 m, fun z hz => (complexPadicIntegers ι).pow_mem (h.2 z hz) m⟩

theorem N_sc (h : f ∈ N L H) (m : ℕ) : (fun z => f (m • z)) ∈ N L (m ^ 2 • H) := by
  obtain ⟨θ, h, rfl⟩ := h
  exact ⟨Model.sc m θ, ⟨fun z => (h.1 _).comp ((m • ContinuousLinearMap.id ℂ (J → ℂ)).analyticAt z),
    fun a ha => by rw [Model.shift_sc, h.2 _ (nsmul_mem ha m)]⟩, funext fun _ => Model.normalizedValue_sc_eq_smul⟩

theorem comp_nsmul_mem_NI (h : f ∈ IntegralNormalisedThetaSet L H ι) (m : ℕ) : (fun z => f (m • z)) ∈ IntegralNormalisedThetaSet L (m ^ 2 • H) ι :=
  ⟨N_sc h.1 m, fun _ hz => h.2 _ (nsmul_mem hz m)⟩

theorem N_ext (h : IsPol L H) (hf : f ∈ N L H) (hg : g ∈ N L H) (e : ∀ x ∈ two L, f x = g x) : f = g := by
  obtain ⟨r, x, b, hx, -, k⟩ := N_basis h
  ext z; rw [k f hf, k g hg]; simp only [e _ (hx _)]

theorem N_norm (h : IsPol L H) (hf : f ∈ N L H) (hz : z ∈ tor L) (ha : a - z ∈ L) : ‖ι (f a)‖ = ‖ι (f z)‖ := by
  obtain ⟨θ, hθ, rfl⟩ := hf
  simpa using h.norm_normalizedValue_add_lattice (ι := ι) hθ hz ha

theorem N_div (h : IsPol L (H + H' + H'))
    (k : ∀ z, ∃ ψ ∈ N L H', ψ z ≠ 0 ∧ ∃ G ∈ N L (H + H'), ∀ x ∈ two L, G x = g x * ψ x) : ∃ f ∈ N L H, ∀ x ∈ two L, f x = g x := by
  have this (z) : ∃ ψ ∈ theta L H', ψ z ≠ 0 ∧ ∃ G ∈ theta L (H + H'), ∀ x ∈ two L, normalisedValue (H + H') G x = g x * normalisedValue H' ψ x := by
    obtain ⟨_, ⟨ψ, a, rfl⟩, b, _, ⟨G, c, rfl⟩, d⟩ := k z
    exact ⟨ψ, a, mt normalizedValue_eq_zero_iff_apply.2 b, G, c, d⟩
  choose ψ hψ ne G hG e using this
  let θ (z) := G z z / ψ z z
  have key (w) : θ * ψ w = G w := funext fun z => by
    have := normalisedValueMap_injective _ (N_ext h ⟨_, mul_mem_theta (hG z) (hψ w), rfl⟩ ⟨_, mul_mem_theta (hG w) (hψ z), rfl⟩ fun x hx => by
      simp only [normalisedValueMap_apply, normalisedValue_mul, e _ x hx]; ring)
    rw [Pi.mul_apply, div_mul_eq_mul_div, div_eq_iff (ne z)]; exact congrFun this z
  refine ⟨_, ⟨θ, ⟨fun z => ?_, fun a ha => funext fun z => ?_⟩, rfl⟩, fun x hx => ?_⟩
  · exact (((hG z).1 z).div ((hψ z).1 z) (ne z)).congr ((((hψ z).1 z).continuousAt.eventually_ne (ne z)).mono fun y hy =>
      div_eq_of_eq_mul hy (congrFun (key z) y).symm)
  · have := (hG z).2 a ha
    rw [← key, shift_mul, (hψ z).2 a ha] at this
    exact mul_right_cancel₀ (ne z) (congrFun this z)
  · have := e x x hx
    rw [← key, normalisedValue_mul] at this
    exact mul_right_cancel₀ (mt normalizedValue_eq_zero_iff_apply.1 (ne x)) this

variable (L H) in
def Twist (m : ℕ) (a : J → ℂ) (f : (J → ℂ) → ℂ) : Prop :=
  ∃ θ, (∀ z, AnalyticAt ℂ θ z) ∧ (∀ l ∈ L, shift (m • H) l θ = Th.heisenbergCommutator H l a • θ) ∧ ∀ z, normalisedValue (m • H) θ z = phase H z a * f z

theorem Twist.mul (h : Twist L H m a f) (k : Twist L H m' a' g) : Twist L H (m + m') (a + a') fun z => f z * g z := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  obtain ⟨η, k1, k2, k3⟩ := k
  refine ⟨θ * η, fun z => (h1 z).mul (k1 z), fun l hl => ?_, fun z => ?_⟩
  · rw [add_smul, shift_mul, h2 l hl, k2 l hl, Th.heisenbergCommutator_add_right, smul_mul_smul_comm]
  · rw [add_smul, normalisedValue_mul, h3, k3, mul_mul_mul_comm]
    simp only [phase, ← Complex.exp_add, herm_add_right, Complex.add_im]; congr 2; push_cast; ring

theorem tw_add (h : IsPol L H) (hm : m ≠ 0) (hf : f ∈ N L (m • H)) (a) : Twist L H m (m • a) fun z => f (z + a) := by
  obtain ⟨θ, hθ, rfl⟩ := hf
  have he := (h.nsmul hm).pos.1
  refine ⟨shift (m • H) a θ, Th.analytic_shift hθ.1, fun l hl => ?_, fun z => ?_⟩
  · rw [Th.shift_comm he, hθ.2 l hl, Th.heisenbergCommutator, Th.heisenbergCommutator, herm_nsmul, herm_nsmul_right]
  · rw [normalizedValue_shift he, phase, phase, herm_nsmul, herm_nsmul_right]; rfl

theorem Twist.mem (h : Twist L H m 0 f) : f ∈ N L (m • H) := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  exact ⟨θ, ⟨h1, fun l hl => (h2 l hl).trans (by simp [Th.heisenbergCommutator])⟩, funext fun z => (h3 z).trans (by simp [phase])⟩

theorem expand {Z I : Type} [Fintype I] (x : I → Z) (b : I → ℂ) (z : Z) (d : ℕ) (Θ : (Fin d → Z) → ℂ)
    (h : ∀ v i, Θ (Function.update v i z) = ∑ j, Θ (Function.update v i (x j)) * b j) :
    Θ (fun _ => z) = ∑ κ : Fin d → I, Θ (x ∘ κ) * ∏ i, b (κ i) := by
  induction d with
  | zero => simpa using congrArg Θ (Subsingleton.elim _ _)
  | succ d ih =>
    have := h (Fin.cons z fun _ => z) 0
    simp only [Fin.update_cons_zero] at this
    rw [show (fun _ => z) = (Fin.cons z fun _ => z : Fin (d + 1) → Z) from (Fin.cons_self_tail _).symm, this,
      ← (Fin.consEquiv fun _ => I).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih (fun v => Θ (Fin.cons (x j) v)) fun v i => by simpa only [Fin.cons_update] using h _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.comp_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

theorem sum_cyclic {I : Type} [Fintype I] (u : (Fin p → I) → ℂ_[p]) (h1 : ∀ κ, ‖u κ‖ ≤ 1) (h : ∀ κ a, u (fun i => κ (i + a)) = u κ) :
    ‖∑ κ, u κ - ∑ j, u fun _ => j‖ ≤ ‖(p : ℂ_[p])‖ := by
  classical
  let C : Finset (Fin p → I) := Finset.univ.map ⟨fun j _ => j, fun _ _ h => congrFun h 0⟩
  rw [← Finset.sum_compl_add_sum C, show ∑ κ ∈ C, u κ = ∑ j, u fun _ => j from Finset.sum_map _ _ _, add_sub_cancel_right,
    Finset.sum_comp (fun x => x) u]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (Finset.forall_mem_image.2 fun κ₀ _ => ?_)
  set S := Cᶜ.filter (u · = u κ₀)
  suffices p ∣ S.card by
    obtain ⟨c, e⟩ := this
    rw [e, nsmul_eq_mul, Nat.cast_mul]; exact nmul (nmul le_rfl (natCast_mem (PadicComplexIntegers₂ p) c)) (h1 _)
  have mem (κ) : κ ∈ S ↔ (∀ j, ¬ (fun _ => j) = κ) ∧ u κ = u κ₀ := by simp [S, C]; exact fun _ => Iff.rfl
  let : MulAction (Multiplicative (Fin p)) S :=
    { smul a κ := ⟨fun i => κ.1 (i + a.toAdd), (mem _).2 ⟨fun j e => ((mem _).1 κ.2).1 j (funext fun i => by
        simpa using congrFun e (i - a.toAdd)), (h _ _).trans ((mem _).1 κ.2).2⟩⟩
      one_smul κ := Subtype.ext (funext fun i => congrArg κ.1 (add_zero i))
      mul_smul a b κ := Subtype.ext (funext fun i => congrArg κ.1 (add_assoc i a.toAdd b.toAdd).symm) }
  by_contra nd
  obtain ⟨κ, e⟩ := (IsPGroup.of_card (G := Multiplicative (Fin p)) (p := p) (n := 1) (by simp)).nonempty_fixed_point_of_prime_not_dvd_card
    S (by simpa)
  exact ((mem _).1 κ.2).1 (κ.1 0) (funext fun i => (congrArg (·.1 0) (e (.ofAdd i))).symm.trans (congrArg κ.1 (zero_add i)))

theorem perf (h : IsPol L H) (hg : g ∈ IntegralNormalisedThetaSet L H ι) (g0 : g 0 = 1) (hf : f ∈ IntegralNormalisedThetaSet L (2 • H) ι) {I : Type} [Fintype I] {x : I → J → ℂ} {b : I → ℂ}
    (hx : ∀ i, x i ∈ tor L) (hb : ∀ i, ‖ι (b i)‖ ≤ 1) (e : ∀ F ∈ N L ((2 * p) • H), F z = ∑ i, F (x i) * b i) :
    ‖ι (f (p • z)) - ∑ i, ι (f (p • x i)) * ι (b i) ^ p‖ ≤ ‖(p : ℂ_[p])‖ := by
  let Θ (v : Fin p → J → ℂ) := f (∑ i, v i) * ∏ i, ∏ j, g (v i - v j)
  have dg (z) : Θ (fun _ => z) = f (p • z) := by simp only [Θ, sub_self, g0, Finset.prod_const_one, mul_one, Fin.sum_const]
  have tw {A : Type} (s : Finset A) (v : A → J → ℂ) (a) :
      Twist L H (2 * (s.card + 1)) (2 • (a - ∑ j ∈ s, v j)) fun z => f (z + a) * ∏ j ∈ s, (g (z - v j) * g (v j - z)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using tw_add h two_ne_zero hf.1 a
    | cons i s _ ih =>
      have g1 : g ∈ N L (1 • H) := by simpa using hg.1
      convert ih.mul ((tw_add h one_ne_zero g1 (-v i)).mul (tw_add h one_ne_zero (N_neg g1) (-v i))) using 1
      · rw [Finset.card_cons]; ring
      · rw [Finset.sum_cons]; module
      · ext z; rw [Finset.prod_cons, ← sub_eq_add_neg, neg_sub]; ring
  have ex := expand x b z p Θ fun v i => e (fun z => Θ (Function.update v i z)) (by
    have := tw .univ (fun j : {j // j ≠ i} => v j) (∑ j : {j // j ≠ i}, v j)
    rw [sub_self, smul_zero, show (Finset.univ : Finset {j // j ≠ i}).card + 1 = p by simp [Nat.sub_add_cancel hp.out.one_le]] at this
    convert Submodule.smul_mem _ (∏ j : {j // j ≠ i}, ∏ l : {j // j ≠ i}, g (v j - v l)) this.mem using 1
    ext z
    have up (j : {j // j ≠ i}) : Function.update v i z j = v j := Function.update_of_ne j.2 _ _
    simp only [Θ, Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne _ i, up, Function.update_self,
      sub_self, g0, Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul]
    ring)
  have := sum_cyclic (fun κ : Fin p → I => ι (Θ (x ∘ κ) * ∏ i, b (κ i))) (fun κ => (complexPadicIntegers ι).mul_mem
    ((complexPadicIntegers ι).mul_mem (hf.2 _ (sum_mem fun i _ => hx _)) (prod_mem fun i _ => prod_mem fun j _ => hg.2 _ (sub_mem (hx _) (hx _))))
    (prod_mem fun i _ => hb _)) fun κ a => congrArg ι (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg f (Equiv.sum_comp (.addRight a) (x ∘ κ)))
      (Fintype.prod_equiv (.addRight a) _ (fun i => ∏ j, g (x (κ i) - x (κ j))) fun i =>
        Equiv.prod_comp (.addRight a) fun j => g (x (κ (i + a)) - x (κ j))))
      (Equiv.prod_comp (.addRight a) (b ∘ κ)))
  rw [← map_sum, ← ex] at this
  simpa only [Function.comp_def, dg, Fin.prod_const, map_mul, map_pow] using this

theorem exists_eq_one (Y : Hyp L ι) (h : IsPol L H) (hz : z ∈ tor L) : ∃ f ∈ IntegralNormalisedThetaSet L (2 • H) ι, f z = 1 := by
  obtain ⟨f, hf, u⟩ := Y.unit_two h {z} (by simpa)
  have u := u z (by simp)
  exact ⟨(f z)⁻¹ • f, ⟨Submodule.smul_mem _ _ hf.1, fun y hy => by simpa [u] using hf.2 y hy⟩,
    inv_mul_cancel₀ fun h => by simp [h] at u⟩

theorem exists_torsion (h : IsPol L H) (hm : m ≠ 0) (χ : AddChar (J → ℂ) ℂ) (hχ : ∀ l ∈ L, χ l = 1) :
    ∃ a ∈ tor L, ∀ t, m • t ∈ L → Th.heisenbergCommutator (2 • H) (m • t) a = χ t := by
  have h2 := h.nsmul two_ne_zero
  have cn (l : J → ℂ) : m • (m : ℂ)⁻¹ • l = l := by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (by simpa)]
  obtain ⟨a, ha⟩ := Th.exists_heisenbergCommutator_eq_character h.lat h2.pos (fun l => χ ((m : ℂ)⁻¹ • l))
    (fun l hl => Complex.norm_eq_one_of_pow_eq_one (by rw [← χ.map_nsmul_eq_pow, cn, hχ l hl]) hm)
    fun _ _ _ _ => by rw [smul_add, χ.map_add_eq_mul]
  have ha (t) (ht : m • t ∈ L) : Th.heisenbergCommutator (2 • H) (m • t) a = χ t := by rw [ha _ ht, smul_comm, cn]
  have ta : a ∈ tor L := by
    have d : m • a ∈ Th.dual L (2 • H) := Th.mem_dual.2 fun b hb => by
      obtain ⟨j, e⟩ := Th.heisenbergCommutator_eq_one_iff.1 ((ha b (nsmul_mem hb m)).trans (hχ b hb))
      exact ⟨-j, by rw [Th.im_swap h2.pos.1, herm_nsmul_right, ← herm_nsmul_left, e, Int.cast_neg]⟩
    have := h2.finite
    refine ⟨_ * m, mul_ne_zero ?_ hm, (mul_smul _ m a).symm ▸ L.toAddSubgroup.nsmul_relIndex_mem (K := (Th.dual L (2 • H)).toAddSubgroup) d⟩
    rw [← Th.finrank_sq h2]; exact pow_ne_zero _ (mt Submodule.finrank_eq_zero.1 h2.ne_bot)
  exact ⟨a, ta, ha⟩

theorem exists_eigen (Y : Hyp L ι) (h : IsPol L H) (hm : m ≠ 0) (χ : AddChar (J → ℂ) ℂ) (hχ : ∀ l ∈ L, χ l = 1) (hz : z ∈ tor L) :
    ∃ f ∈ IntegralNormalisedThetaSet L (m ^ 2 • 2 • H) ι, ∃ g ∈ IntegralNormalisedThetaSet L (m ^ 2 • 2 • H) ι, f z = 1 ∧ g z = 1 ∧ ∀ t, m • t ∈ L → f (z + t) / g (z + t) = χ t := by
  have h2 := h.nsmul two_ne_zero
  obtain ⟨a, ta, ha⟩ := exists_torsion h hm χ hχ
  obtain ⟨_, ⟨⟨θ, hθ, rfl⟩, le⟩, u⟩ := exists_eq_one Y h (add_mem (nsmul_mem hz m) ta)
  obtain ⟨g, hg, v⟩ := exists_eq_one Y h (nsmul_mem hz m)
  let η := (phase (2 • H) (m • z) a)⁻¹ • shift (2 • H) a θ
  have eig (t) (ht : m • t ∈ L) : shift (2 • H) (m • t) η = χ t • η := by
    rw [map_smul, Th.shift_comm h2.pos.1, hθ.2 _ ht, ha t ht, smul_comm]
  have one : normalisedValue (2 • H) η (m • z) = 1 := by
    rw [normalisedValue_smul, normalizedValue_shift h2.pos.1, inv_mul_cancel_left₀ (a := phase _ _ _) (Complex.exp_ne_zero _)]; exact u
  refine ⟨fun y => normalisedValue (2 • H) η (m • y), ⟨⟨Model.sc m η, ⟨fun y => ?_, fun l hl => ?_⟩, funext fun _ => Model.normalizedValue_sc_eq_smul⟩, fun y hy => ?_⟩,
    _, comp_nsmul_mem_NI hg m, one, v, fun t ht => ?_⟩
  · exact AnalyticAt.comp (g := η) (analyticAt_const.mul (Th.analytic_shift hθ.1 _)) ((m • ContinuousLinearMap.id ℂ (J → ℂ)).analyticAt y)
  · rw [Model.shift_sc, eig l (nsmul_mem hl m), hχ l hl, one_smul]
  · simp only [η, normalisedValue_smul, normalizedValue_shift h2.pos.1, map_mul, map_inv₀, norm_mul, norm_inv, h2.norm_phase (ι := ι) (nsmul_mem hz m) ta,
      h2.norm_phase (ι := ι) (nsmul_mem hy m) ta, inv_one, one_mul]
    exact le _ (add_mem (nsmul_mem hy m) ta)
  · dsimp only
    rw [smul_add, ← mul_div_mul_left _ _ (c := phase (2 • H) (m • z) (m • t)) (Complex.exp_ne_zero _), ← N_period h2 hg.1 ht,
      ← normalizedValue_shift h2.pos.1, eig t ht, normalisedValue_smul, one, v, mul_one, div_one]

end ArtinSoluble.Z.K.WittRigidity
