import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctionExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Koszul

namespace ArtinSoluble.C.Zeta
open Z Filter Topology ArtinSoluble.C.Zeta.Dist
variable {p : ℕ} [Fact p.Prime] {B : Base p} (t : Typ B)

structure IsStep (G : Subgroup GQ) (S : Set QPlace) (N : ℕ) (f : GQ → ℂ_[p]) : Prop extends IsFn G S f where
  finite : (f '' G).Finite
  cond : ∀ v ∈ t.mixed, ∀ g ∈ G, ∀ i ∈ v.I ⊓ G, f (g * i ^ N) = f g

structure IsDist (G : Subgroup GQ) (S : Set QPlace) (C : ℕ → ℝ) (θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  val : ∀ χ, Z.IsChar G S χ → (χ '' G).Finite → Tendsto (t.valSeq G S χ) atTop (𝓝 (θ χ))
  bound : ∀ N > 0, ∀ f, IsStep t G S N f → ∀ r : ℝ, (∀ g ∈ G, ‖f g‖ ≤ r) → ‖θ f‖ ≤ C N * r

variable {t}

theorem HasCochains.exists_dist (H : HasCochains t) (h : t.Good) (n r : ℕ) : ∃ C : ℕ → ℝ,
    ∀ (F : IntermediateField ℚ Qb) [NumberField F] (σ : Fin (n + 1) → GQ), grp F ≤ t.k → t.IsEnum (grp F) σ →
    ∀ S, IsLev p (grp F) S → ∀ v : Fin (r + 1) → QPlace, (∀ i, v i ∈ S \ t.conn) →
      (∀ w ∈ S \ t.conn, ∃! i, w ∈ primeOf (grp F) (v i)) →
    ∃ (θ : _) (x : Fin (n + 1) ⊕ Fin r → Fˣ) (s : ℤˣ), IsDist t (grp F) S C θ ∧ IsUnitBasis (Set.range (pl F ∘ v)) x ∧
      ∀ (f ℓ : GQ → ℂ_[p]) (c : ℂ_[p]) (δ : ℝ), IsStep t (grp F) S 1 f → IsStep t (grp F) S 1 ℓ →
        (∀ a : Fin r → GQ, (∀ i, a i ∈ grp F) → ∀ b ∈ grp F, ‖diff f r a b - c * ∏ i, ℓ (a i)‖ ≤ δ) →
        ‖θ f - c * (s : ℤ) * (classNo (Set.range (pl F ∘ v)) * residue F t *
          (Matrix.of fun i => Sum.elim (logs F B σ (x i)) fun j => ℓ (art F (v j.succ) (x i))).det)‖ ≤ C 1 * δ := by
  obtain ⟨C, H⟩ := H n
  refine ⟨fun N => max |C N| (C N / ‖((n + 1 + r).factorial : ℂ_[p])‖ ^ 2), fun F _ σ le en S hS v hv uq => ?_⟩
  obtain ⟨E, Θ, u, s, hE, lim, bd, hu⟩ := H F σ le en
  have := h.isTotallyComplex F le
  have hT := finite_place_image F hS.finite
  have hC : pl F '' t.conn ⊆ pl F '' S := Set.image_mono fun v m => hS.above v (char_of_conn m)
  have hM : pl F '' t.mixed ⊆ pl F '' t.conn := Set.image_mono Set.inter_subset_left
  have rg : Set.range (pl F ∘ v) = pl F '' S \ pl F '' t.conn := by
    refine (Set.range_subset_iff.2 fun i => ?_).antisymm ?_
    · exact ⟨⟨_, (hv i).1, rfl⟩, (place_mem_image_iff (conn_fin h le)).not.2 (hv i).2⟩
    · rintro _ ⟨⟨w, m, rfl⟩, n⟩
      exact (uq w ⟨m, fun e => n ⟨w, e, rfl⟩⟩).exists.imp fun _ => (place_eq_iff_exists_smul F).2
  have ne := rg ▸ Set.range_nonempty (pl F ∘ v)
  obtain ⟨R, x, s', hR, hx, pole⟩ := hE.pole hT hC hM u hu (pl F ∘ v)
    (fun i j e => (uq _ (hv j)).unique ((place_eq_iff_exists_smul F).1 e) ((place_eq_iff_exists_smul F).1 rfl)) rg
  obtain ⟨θ, hθ⟩ : ∃ θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ {A : Type} [CommGroup A] {q : grp F →* A} {r : Ray (pl F '' S) A}, Match q r →
      ∀ {f : GQ → ℂ_[p]} (f' : A → ℂ_[p]), (∀ g, f' (q g) = f g) → θ f = ∑ a ∈ R, Θ (r.test _ f' a) := by
    choose T e using exists_test (p := p) hS.1 (hT.subset hC)
    exact ⟨∑ a ∈ R, Θ ∘ₗ T a, fun m f f' k => (LinearMap.sum_apply _ _ _).trans
      (Finset.sum_congr rfl fun a _ => congrArg Θ (e a m f' k))⟩
  have cond : ∀ {N f}, IsStep t (grp F) S N f → ∀ v ∈ t.mixed, ∀ g : grp F, ↑g ∈ v.I → g ^ N ∈ per (grp F) f :=
    fun k v m i hi g => k.cond v m g g.2 i ⟨hi, i.2⟩
  refine ⟨θ, x, s' * s, ⟨fun χ hχ fin => ?_, fun N pos f hf b hb => ?_⟩, rg ▸ hx, fun f ℓ c δ hf hℓ near => ?_⟩
  · obtain ⟨A, _, _, q, ray, sq, k, m⟩ := (isRay_per hχ.isFn fin).exists_ray hS.1
    obtain ⟨f, e⟩ := exists_complex B.ι hχ fin sq k.le
    obtain ⟨d, pos, pow⟩ := exists_pow hχ fin
    rw [hθ m (B.ι ∘ f) e]
    refine h.tendsto_valSeq F le en hS hχ (.of_finite F.fixingSubgroup_isOpen { hχ with unr := by simp } pos pow) ray f
      (fun w n => ?_) hR fun a _ => ?_
    · obtain ⟨x, hx⟩ := exists_unif (pl F w)
      exact ⟨_, (isArt F).frob w x hx, by rw [m.frob ((place_mem_image_iff hS.1).not.2 n) hx, e]; rfl⟩
    · rw [show ray.test (pl F '' t.conn) (B.ι ∘ f) a = B.ι ∘ ray.test _ f a from funext fun z => by
        simp only [Ray.test, Function.comp_apply, apply_dite B.ι, map_zero]]
      exact lim _ (ray.isTest hT hC (Set.empty_subset _) ne nofun f a) (fun _ => dif_neg fun e => e.1 rfl) (ray.pull_test hT hC f a)
  · obtain ⟨A, _, _, q, ray, sq, k, m⟩ := (isRay_per hf.1 hf.2).exists_ray hS.1
    obtain ⟨f', e⟩ := exists_factor k.le
    have b0 := (norm_nonneg _).trans (hb 1 (one_mem _))
    have b1 : ∀ a, ‖f' a‖ ≤ b := sq.forall.2 fun g => e g ▸ hb g g.2
    rw [hθ m f' e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ =>
      ((bd N pos (ray.test _ f' a) (fun _ => dif_neg fun e => e.1 rfl) (ray.pull_test hT hC f' a)
        (ray.isTest hT hC hM ne (m.cond (k ▸ cond hf)) f' a)).2 b fun z => ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_abs_self _)) b0)
    rw [Ray.test]; split_ifs
    exacts [b1 _, by rwa [norm_zero]]
  · obtain ⟨A, _, _, q, ray, sq, k, m⟩ := ((isRay_per hf.1 hf.2).inf (isRay_per hℓ.1 hℓ.2)).exists_ray hS.1
    obtain ⟨f', e⟩ := exists_factor (k.le.trans inf_le_left)
    obtain ⟨ℓ', e'⟩ := exists_factor (k.le.trans inf_le_right)
    have := pole A ray (by simpa only [pow_one] using m.cond (t := t) (N := 1) fun v a g b => k.ge ⟨cond hf v a g b, cond hℓ v a g b⟩)
      f' ℓ' c δ (sq.comp_left.forall.2 fun a => sq.forall.2 fun b => by
        simpa only [diff_eq e, Function.comp_apply, e'] using near (a ·) (fun i => (a i).2) b b.2)
    simp only [Function.comp_apply, m _ _, e', artinMapElement, mul_div_right_comm _ δ] at this
    refine le_trans (congrArg norm ?_).le (this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((norm_nonneg _).trans (near 1 (fun _ => one_mem _) 1 (one_mem _)))))
    have one (a) := (bd 1 one_pos (ray.test _ f' a) (fun _ => dif_neg fun e => e.1 rfl) (ray.pull_test hT hC f' a)
      (ray.isTest hT hC hM ne (m.cond (t := t) (N := 1) fun v a g b => k.ge ⟨cond hf v a g b, cond hℓ v a g b⟩) f' a)).1 rfl
    rw [hθ m f' e, funext one, rg, Units.val_mul, Int.cast_mul]; ring

theorem Dist.exists_list {G : Subgroup GQ} (hG : IsOpen (G : Set GQ)) {S : Set QPlace} (fin : (QPlace.char '' S).Finite) (ne : S.Nonempty) :
    ∃ (r : ℕ) (v : Fin (r + 1) → QPlace), (∀ i, v i ∈ S) ∧ ∀ w ∈ S, ∃! i, w ∈ primeOf G (v i) := by
  obtain ⟨F, _, rfl⟩ := exists_field hG
  have := (finite_place_image F fin).to_subtype
  obtain ⟨_ | r, ⟨e⟩⟩ := Finite.exists_equiv_fin (pl F '' S)
  · exact (e (ne.image _).to_subtype.some).elim0
  choose v m hv using fun i => (e.symm i).2
  exact ⟨r, v, m, fun w hw => by
    simpa only [Subtype.ext_iff, ← hv, place_eq_iff_exists_smul, primeOf, Set.mem_setOf_eq] using e.symm.bijective.existsUnique ⟨_, w, hw, rfl⟩⟩

theorem HasCochains.tendsto_val₀ (H : HasCochains t) (h : t.Good) {G : Subgroup GQ} (hG : IsOpen (G : Set GQ)) (le : G ≤ t.k)
    {S : Set QPlace} (hS : IsLev p G S) (et : ¬ S ⊆ t.conn) {χ : GQ → ℂ_[p]} (hχ : Z.IsChar G S χ) (fin : (χ '' G).Finite) :
    Tendsto (t.valSeq G S χ) atTop (𝓝 (t.val₀ G S χ)) := by
  obtain ⟨n, σ, -, en⟩ := h.exists_enum le hG
  obtain ⟨r, v, m, uq⟩ := exists_list hG (hS.finite.subset (Set.image_mono Set.diff_subset)) (Set.diff_nonempty.2 et)
  obtain ⟨F, _, rfl⟩ := exists_field hG
  obtain ⟨θ, _, _, d, -⟩ := (H.exists_dist h n r).choose_spec F σ le en S hS v m uq
  exact tendsto_nhds_limUnder ⟨_, d.val χ hχ fin⟩

theorem val₀_katz (z : OneFormMeasureTheorem B) (star : Bool) {π : Form} (le : π.G ≤ B.E) (a : π.IsPadicAvatar B.ι 1) {S : Set QPlace}
    (hS : IsLev p π.G S) {χ : GQ → ℂ_[p]} (hχ : Z.IsChar π.G S χ) (fin : (χ '' π.G).Finite) :
    (Typ.katz B star).val₀ π.G S χ = B.katz star π S χ := by
  have h := Typ.good_katz B star
  have o : IsOpen (π.G : Set GQ) := π.K.fixingSubgroup_isOpen
  have sub : ∀ s, B.P s ⊆ S := fun s v m => hS.above v (char_of_conn (t := .katz B s) m)
  have K : B.IsKatz _ _ _ _ (B.katz star π S) := z.isKatz star π S _ le ⟨hS.1, conn_fin h le, le_rfl, sub _, fun v m => ⟨sub _ m, fun n =>
    (Typ.mixed_katz B star).le ⟨n, m.imp fun g e => ⟨by cases star <;> simpa [Typ.katz, Base.type] using e.1, e.2⟩⟩⟩⟩
  obtain ⟨d, pos, pow⟩ := exists_pow hχ fin
  have e := h.isEta.char
  have ch : ∀ n : ℕ, Z.IsChar π.G S (χ * (Typ.katz B star).eta ^ n) := fun n => hχ.mul' ⟨(e.cont.mono le).pow n, by simp [e.one],
    fun a x b y => by simp [e.mul a (le x) b (le y), mul_pow], fun v m i x y => by simp [e.unr v (m ∘ hS.above v) i (le x) y]⟩
  have val : ∀ j, (Typ.katz B star).valSeq π.G S χ j = B.katz star π S (χ * (Typ.katz B star).eta ^ j.factorial) := fun j => by
    obtain ⟨π', eq, av, wt⟩ := (IsAlg.of_finite o { hχ with unr := by simp } pos pow).mul ((h.isEta.alg.res le o).zpow j.factorial)
    rw [zpow_natCast] at av
    rw [(K.val _ π' (ch _) ⟨eq, ⟨π', eq, av⟩, ?_⟩ fun g => ?_).2, Typ.valSeq, ← eq, Typ.val_eq av]
    · rfl
    · filter_upwards [a.frob, av.frob] with v x y φ fr
      simp [x φ fr, y φ (eq ▸ fr)]
    · by_cases m : g ∈ B.type star <;> simp [wt, Typ.katz, m, Nat.one_le_iff_ne_zero, j.factorial_ne_zero]
  refine Tendsto.limUnder_eq (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_)
  filter_upwards [eventually_pow B.E.isOpen e hε] with j hj
  rw [mem_closedBall_iff_norm, val, ← map_sub]
  refine K.bound _ ((ch _).isFn.comp₂ hχ.isFn (· - ·) continuous_sub) _ fun g hg => ?_
  rw [Pi.mul_apply, ← mul_sub_one, norm_mul, (isOfFinOrder_iff_pow_eq_one.2 ⟨d, pos, pow g hg⟩).norm_eq_one, one_mul]
  exact (hj g (le hg)).le

end ArtinSoluble.C.Zeta
