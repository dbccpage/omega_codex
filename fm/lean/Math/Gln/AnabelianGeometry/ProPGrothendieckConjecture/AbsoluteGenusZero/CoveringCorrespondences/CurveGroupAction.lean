import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.FunctionsBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.Germ

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal TensorProduct
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
theorem v1_u (γ : GaloisGroupOverLine k u) : γ u = u := γ.commutes ⟨u, mem_adjoin_simple_self k u⟩
theorem v1_k (γ : GaloisGroupOverLine k u) (c : k) : γ (algebraMap k F c) = algebraMap k F c := γ.commutes (algebraMap k k⟮u⟯ c)
theorem v1_y (h : IsCyclicCoveringOfLine y π d m) (γ : GaloisGroupOverLine k u) : ∃ c : k, γ y = algebraMap k F c * y := by
  obtain ⟨-, -, -, -, -, y0, hy, ζ, z, -⟩ := h
  have : NeZero (p ^ (m + 1)) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  obtain ⟨j, -, e⟩ := (z.map_of_injective (algebraMap k F).injective).eq_pow_of_pow_eq_one (ξ := γ y / y) (by
    rw [div_pow, ← map_pow, show γ (y ^ _) = y ^ _ from γ.commutes ⟨_, hy⟩, div_self (pow_ne_zero _ y0)])
  exact ⟨ζ ^ j, by rw [map_pow, e, div_mul_cancel₀ _ y0]⟩
theorem v1_keep (h : IsCyclicCoveringOfLine y π d m) (γ : GaloisGroupOverLine k u) {z} (hz : z ∈ (Qb p)⟮u, y⟯) : γ z ∈ (Qb p)⟮u, y⟯ := by
  induction hz using adjoin_induction with
  | mem x o =>
    rcases o with rfl | rfl
    · rw [v1_u]; exact subset_adjoin _ _ (.inl rfl)
    · obtain ⟨c, e⟩ := v1_y h γ
      rw [e]
      exact mul_mem (_root_.algebraMap_mem _ c.1) (subset_adjoin _ _ (.inr rfl))
  | algebraMap c => rw [h.2.2.2.1]; exact _root_.algebraMap_mem _ _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | inv _ _ a => rw [map_inv₀]; exact inv_mem a
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
theorem v1_fix (h : IsCyclicCoveringOfLine y π d m) {γ : GaloisGroupOverLine k u} (e : π γ = 1) (f : γ y = y) {R : Type} [AddCommGroup R] {l : Ge (Qb p)⟮u, y⟯ → R} (a : ∀ x y, l (x * y) = l x + l y) : CarriesFunctionTo γ l l := by
  obtain ⟨w, o⟩ := ge_fix (C := (Qb p)⟮u, y⟯) γ.toRingEquiv fun z hz => show γ z = z by
    induction hz using adjoin_induction with
    | mem x o => rcases o with rfl | rfl; exacts [v1_u γ, f]
    | algebraMap c => rw [h.2.2.2.1, e]; rfl
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  intro s v q
  have : v * w = w * s := Subtype.ext (AlgEquiv.ext fun z => show v.1 (w.1 z) = w.1 (s.1 z) by rw [← o, ← o]; exact q z)
  have t := congrArg l this
  rwa [a, a, add_comm, add_left_cancel_iff] at t
theorem v1_r [IsAlgClosed F] (h : IsCyclicCoveringOfLine y π d m) : ∃ r : GaloisGroupOverLine k u → Ge (Qb p)⟮u, y⟯ → Ge (Qb p)⟮u, y⟯, (∀ γ δ, r (γ * δ) = r δ ∘ r γ) ∧
    (∀ γ, ∀ l ∈ PadicH1OfSubfield p (Qb p)⟮u, y⟯, l ∘ r γ ∈ PadicH1OfSubfield p (Qb p)⟮u, y⟯) ∧ ∀ (γ : GaloisGroupOverLine k u) (R : Type) (l l' : _ → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r γ := by
  choose r hr using fun γ : GaloisGroupOverLine k u => exists_conj_of_mapsTo (C := (Qb p)⟮u, y⟯) (C' := (Qb p)⟮u, y⟯) γ.toRingEquiv fun _ => v1_keep h γ
  replace hr : ∀ (γ : GaloisGroupOverLine k u) v z, v.1 (γ z) = γ ((r γ v).1 z) := hr
  have un : ∀ (γ : GaloisGroupOverLine k u) v s, (∀ z, v.1 (γ z) = γ (s.1 z)) → r γ v = s := fun γ v s e => Subtype.ext (AlgEquiv.ext fun z => γ.injective ((hr γ v z).symm.trans (e z)))
  have mv : ∀ (γ : GaloisGroupOverLine k u) (R : Type) (l l' : _ → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r γ := fun γ R l l' =>
    ⟨fun e => funext fun v => e _ v (hr γ v), fun e s v o => by rw [e, Function.comp, un γ v s o]⟩
  refine ⟨r, fun γ δ => funext fun v => un _ _ _ fun z => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr, hr]; rfl, fun γ l o => ?_, mv⟩
  obtain ⟨l', e⟩ := (ge_mv h.2.2.1 h.2.2.1 ⟨(γ.toRingEquiv, (π γ).toRingEquiv), h.2.2.2.1 γ⟩ (fun _ => v1_keep h γ) ⟨l, o⟩ (gof_groupMapGerm l)).1
  exact (mv γ _ _ _).1 e ▸ l'.2
theorem v1_of (rb : CompleteCurveMapsFreeValues) : V1 := by
  intro p _ F _ _ _ k u y π d m V _ _ ι g h ⟨ij, gm, rg⟩
  have pp : p.Prime := Fact.out
  have n0 : 0 < p ^ (m + 1) := pow_pos pp.pos _
  obtain ⟨r, rm, rq, mv⟩ := v1_r h
  obtain ⟨N, x, -, b, c⟩ := rb p (Qb p) F _ ⟨RingHom.id _⟩ h.2.2.1
  replace gm := fun γ v => (mv γ _ _ _).1 (gm γ v)
  have iq : ∀ v, ι v ∈ PadicH1OfSubfield p (Qb p)⟮u, y⟯ := fun v => let ⟨a, a', _, e⟩ := (rg _).1 ⟨v, rfl⟩; e ▸ sub_mem a'.2 a.2
  have fd : FiniteDimensional ℚ_[p] V := .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] x ∘ₗ ι) fun v w e => ij (congrArg Subtype.val (b.1 (a₁ := ⟨_, iq v⟩) (a₂ := ⟨_, iq w⟩) e))
  have fx : ∀ γ, π γ = 1 → γ y = y → ∀ l ∈ PadicH1OfSubfield p (Qb p)⟮u, y⟯, l ∘ r γ = l := fun γ e f l o => ((mv γ _ _ _).1 (v1_fix h e f (h1_mem.1 o).2.1)).symm
  have g1 : ∀ γ, π γ = 1 → γ y = y → g γ = 1 := fun γ e f => LinearMap.ext fun v => ij ((gm γ v).trans (fx γ e f _ (iq v)))
  have d1 := h.2.2.2.2.1
  obtain ⟨ζ, z, dy⟩ := h.2.2.2.2.2.2.2
  have dp : ∀ i : ℕ, (d ^ i) y = algebraMap k F (ζ ^ i) * y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, v1_k, dy, pow_succ, map_mul, mul_assoc]
  have e1 : π (d ^ p ^ (m + 1)) = 1 := by rw [map_pow, d1, one_pow]
  have e2 : (d ^ p ^ (m + 1)) y = y := by rw [dp, z.pow_eq_one, map_one, one_mul]
  have cy : ∑ i ∈ Finset.range p, (g d ^ p ^ m) ^ i = 0 := LinearMap.ext fun v => ij (by
    obtain ⟨a, a', o, e⟩ := (rg _).1 ⟨v, rfl⟩
    rw [mv] at o
    have t := Finset.sum_range_sub (fun i => a.1 ∘ r ((d ^ p ^ m) ^ i)) p
    rw [← pow_mul, ← pow_succ, pow_zero, fx _ e1 e2 _ a.2, fx 1 (map_one _) rfl _ a.2, sub_self] at t
    rw [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero, ← t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, ← map_pow, gm, e, o, pow_succ, rm]
    rfl)
  refine ⟨fd, by simpa [cyclotomic_prime_pow_eq_geom_sum pp] using cy, fun γ => ?_, fun θ t H P hH hP => ?_⟩
  · obtain ⟨a, e⟩ := v1_y h γ
    have := g1 ((d * γ)⁻¹ * (γ * d)) (by simp [d1]) ((d * γ).symm_apply_eq.2 (show γ (d y) = d (γ y) by
      simp only [dy, e, map_mul, v1_k]; ring))
    exact (map_mul g _ _).symm.trans (((congrArg g (mul_inv_cancel_left (d * γ) _)).symm.trans (by rw [map_mul, this, mul_one])).trans (map_mul g _ _))
  let J := functionsBaseChange ℂ_[p] ι
  have ji : Function.Injective J := functionsBaseChange_injective ι ij
  have jc := functionsBaseChange_baseChange_comp (L := ℂ_[p]) ι (gm d)
  have key : H = (End.eigenspace ((g d).baseChange ℂ_[p]) θ).map J := by
    ext w
    rw [hH, mv]
    refine ⟨fun ⟨o, e⟩ => ?_, ?_⟩
    · suffices w ∈ J.range by
        obtain ⟨s, rfl⟩ := this
        exact ⟨s, End.mem_eigenspace_iff.2 (ji (by rw [jc, ← e, map_smul])), rfl⟩
      have pw : ∀ i : ℕ, w ∘ r (d ^ i) = θ ^ i • w := fun i => by
        induction i with
        | zero => rw [pow_zero, pow_zero, one_smul, ← (mv 1 _ _ _).1 (v1_fix h (map_one _) rfl o.2.1)]
        | succ i ih => rw [pow_succ', rm, ← Function.comp_assoc, ih, Pi.smul_comp, ← e, smul_smul, pow_succ]
      choose l hl using fun j => b.2 (Pi.single j 1)
      have q : w = ∑ j, fun u => (l j).1 u • w (x j) := c.injOn o (hc_mem.1 (sum_mem fun j _ => j1_up (l j).2 _)) (funext fun i => by
        have : ∀ j, (l j).1 (x i) = (Pi.single j 1 : _ → ℚ_[p]) i := fun j => congrFun (hl j) i
        simp [this, Pi.single_apply, -Fintype.sum_sum_type])
      choose v hv using fun j => (rg _).2 ⟨l j, ⟨_, rq (d ^ p ^ m) _ (l j).2⟩, (mv _ _ _ _).2 rfl, rfl⟩
      have t1 : θ ^ p ^ m - 1 ≠ 0 := sub_ne_zero.2 (t.pow_ne_one_of_pos_of_lt (pow_pos pp.pos _).ne' (Nat.pow_lt_pow_right pp.one_lt m.lt_succ_self))
      rw [← Submodule.smul_mem_iff _ t1, sub_smul, one_smul, ← pw]
      refine ⟨∑ j, w (x j) ⊗ₜ v j, funext fun s => ?_⟩
      rw [Pi.sub_apply, Function.comp, congrFun q s, congrFun q (r _ s), map_sum]
      simp only [Finset.sum_apply, J, functionsBaseChange_tmul, hv, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Function.comp]
    · rintro ⟨s, o, rfl⟩
      refine ⟨hc_mem.1 ?_, by rw [← jc, End.mem_eigenspace_iff.1 o, map_smul]⟩
      clear o
      induction s with
      | zero => simp
      | tmul a v => exact (funext (functionsBaseChange_tmul ι a v) : J _ = _) ▸ j1_up (iq v) a
      | add _ _ a a' => rw [map_add]; exact add_mem a a'
  constructor
  · rw [key, v1_span n0 (by rw [← map_pow, g1 _ e1 e2]) t.pow_eq_one, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext v s
    simp only [Function.comp, map_sum, Finset.sum_apply, J, functionsBaseChange_tmul, hP, map_pow]
  · rw [key, ← (Submodule.equivMapOfInjective J ji _).finrank_eq, ← Nat.totient_prime_pow_succ pp]
    exact v1_rank n0 (s1_irr p m) (by simpa [cyclotomic_prime_pow_eq_geom_sum pp] using cy) t
end ProPGrothendieck.AbsoluteGenusZero.N
