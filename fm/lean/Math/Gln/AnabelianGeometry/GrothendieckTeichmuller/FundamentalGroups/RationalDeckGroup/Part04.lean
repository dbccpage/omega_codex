import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part03
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem lattice_one_intVector (q : Fin 2 → ℤ) : Lat 1 (rv q) := fun k => ⟨q k, by simp [rv]⟩

theorem Lat_one_of_pole {v : V} (h : Pole v) : Lat 1 v := fun k => by
  obtain ⟨m, hm⟩ := h k
  fin_cases k
  · exact ⟨2 * m, by simp at hm ⊢; linarith⟩
  · exact ⟨2 * m + 1, by simp at hm ⊢; linarith⟩

theorem pillowcase_even_at_intVector {W} (p : PillowcaseCoordinate W) (τ : ℍ) (q : Fin 2 → ℤ) (h : V) (hh : ¬ Lat 1 (rv q + h)) :
    W τ (rv q + -h) = W τ (rv q + h) := by
  refine (p.eq_iff _ _ _ (fun c => hh fun k => ?_) fun c => hh (Lat_one_of_pole c)).2
    (.inr fun k => ⟨q k, by simp [rv]; ring⟩)
  obtain ⟨m, hm⟩ := Lat_one_of_pole c k
  exact ⟨2 * q k - m, by simp [rv] at hm ⊢; linarith⟩

theorem exists_isLatticeClassLabel (K : Type) (q : Fin 2 → ℤ) : ∃ w : Option (Fin 3 ⊕ K), IsLatticeClassLabel (rv q) w := by
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' (q 0) <;> obtain ⟨b, hb | hb⟩ := Int.even_or_odd' (q 1)
  · exact ⟨_, .inr ⟨0, rfl, Fin.forall_fin_two.2 ⟨⟨a, by simp [rv, ep, ha]⟩, b, by simp [rv, ep, hb]⟩⟩⟩
  · exact ⟨_, .inl ⟨rfl, Fin.forall_fin_two.2 ⟨⟨a, by simp [rv, ha]⟩, b, by simp [rv, hb]⟩⟩⟩
  · exact ⟨_, .inr ⟨1, rfl, Fin.forall_fin_two.2 ⟨⟨a, by simp [rv, ep, ha]⟩, b, by simp [rv, ep, hb]⟩⟩⟩
  · exact ⟨_, .inr ⟨2, rfl, Fin.forall_fin_two.2 ⟨⟨a, by simp [rv, ep, ha]⟩, b, by simp [rv, ep, hb]⟩⟩⟩

theorem rot_zero_apply (h : V) : rot 0 h = h := by
  funext k; fin_cases k <;> simp [rot]

theorem rot_add_pi (θ : ℝ) (h : V) : rot (θ + Real.pi) h = -rot θ h := by
  funext k; fin_cases k <;> simp [rot] <;> ring

theorem exists_rotation_family {K : Type} (A : K → V) (u : K) (q h : V) (h0 : h ≠ 0)
    (hd : ∀ v, v ≠ q → ‖zz Complex.I (v - q)‖ ≤ ‖zz Complex.I h‖ → IsAdmissibleTuple (Function.update A u v)) :
    ∃ Φ : C(ℍ × Set.Ioc (0 : ℝ) 1 × ℝ, X K), ∀ z, (Φ z).1.1 = z.1 ∧
      (Φ z).1.2 = Function.update A u (q + z.2.1.1 • rot z.2.2 h) := by
  have hz : zz Complex.I h ≠ 0 := fun c => h0 (eq_zero_of_periodCoord_I_eq_zero c)
  have hn : ∀ (r : Set.Ioc (0 : ℝ) 1) θ, ‖zz Complex.I (q + r.1 • rot θ h - q)‖ =
      r.1 * ‖zz Complex.I h‖ := fun r θ => by
    rw [add_sub_cancel_left, zz_I_smul, zz_rot_eq_exp_mul]
    simp [abs_of_pos r.2.1]
  refine ⟨⟨fun z => ⟨(z.1, Function.update A u (q + z.2.1.1 • rot z.2.2 h)), hd _ (fun c => ?_) ?_⟩,
    ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  · have := hn z.2.1 z.2.2
    rw [c, sub_self] at this
    exact (mul_pos z.2.1.2.1 (norm_pos_iff.2 hz)).ne (by simpa [zz] using this)
  · rw [hn]; exact mul_le_of_le_one_left (norm_nonneg _) z.2.1.2.2
  · refine Continuous.subtype_mk (continuous_fst.prodMk (continuous_const.update u ?_)) _
    unfold rot
    fun_prop

def ValueConfiguration (e : El) (K : Type) : C(X K, PlaneConfiguration (Fin 3 ⊕ K)) :=
  ⟨fun x => ⟨tup e.W x, tup_injective _ e.pillowcaseCoordinate₂ x⟩, (continuous_tup _ e.pillowcaseCoordinate₂ K).subtype_mk _⟩

theorem Wm_eq_mk_valueConfiguration (e : El) {K : Type} [Finite K] (x : X K) : e.Wm K x = mk (ValueConfiguration e K x) := by
  obtain ⟨a, ha, h⟩ := e.cov.rep K x
  rw [h]; congr 1; exact Subtype.ext ha

theorem valueConfiguration_update (e : El) {K : Type} (x y : X K) (u : K) (v : V) (h1 : y.1.1 = x.1.1)
    (h2 : y.1.2 = Function.update x.1.2 u v) :
    (ValueConfiguration e K y).1 = Function.update (tup e.W x) (.inr u) (e.W x.1.1 v) := by
  funext i
  change tup e.W y i = _
  rcases i with k | i
  · simp [tup, h1]
  · by_cases h : i = u
    · simp [tup, h1, h2, h]
    · simp [tup, h1, h2, h]

theorem valueConfiguration_reflect (e : El) {K : Type} (A : K → V) (x y : X K) (u : K) (q : Fin 2 → ℤ) (h : V)
    (h1 : y.1.1 = x.1.1) (hx : x.1.2 = Function.update A u (rv q + h))
    (hy : y.1.2 = Function.update A u (rv q + -h)) : ValueConfiguration e K y = ValueConfiguration e K x := by
  apply Subtype.ext
  rw [valueConfiguration_update e x y u (rv q + -h) h1 (by rw [hy, hx]; simp),
    valueConfiguration_update e x x u (rv q + h) rfl (by rw [hx]; simp), pillowcase_even_at_intVector e.pillowcaseCoordinate₂]
  simpa [hx] using x.2.1 u

theorem isPairTwist_small_loop (L : BaseFacts) (e : El) {K : Type} [Finite K] (x : X K) (hx : x.1.1 = I) (u : K)
    (q : Fin 2 → ℤ) (w : Option (Fin 3 ⊕ K)) (hw : IsLatticeClassLabel (rv q) w) :
    ∃ ε > 0, ∀ (z : ℂ) (a : PlaneConfiguration (Fin 3 ⊕ K)) (γ : Path a a), z ≠ 0 → ‖z‖ < ε →
      (∀ s, (γ s).1 = Function.update (tup e.W x) (.inr u)
        (e.W I (rv q + SqrtInPlane (z * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))))) →
      IsPairTwist (.inr u) w (mk a) (profinitePathMap mk (cls γ)) := by
  have hi := tup_injective _ e.pillowcaseCoordinate₂ x
  have hid : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  suffices h : ∃ n : ℤ, _ ∧ _ by
    obtain ⟨n, h1, h2⟩ := h
    obtain ⟨ε, h0, h⟩ := isClusterTwist_small_circle L (w.elim {Sum.inr u}ᶜ fun w => {.inr u, w}) n (tup e.W x) (.inr u)
      (fun z => e.W I (rv q + SqrtInPlane z)) h1 h2
    exact ⟨ε, h0, fun z a γ a1 a2 a3 => h z a γ a1 a2 fun s => by convert a3 s⟩
  rcases hw with ⟨rfl, hp⟩ | ⟨k, rfl, hk⟩
  · refine ⟨-1, fun i j a b c => ⟨hi.ne c, by simp [a, b]⟩, fun j hj => ?_⟩
    obtain ⟨l, h0, hl⟩ := exists_tendsto_div_zpow_of_even_order (-1) (e.pillowcaseCoordinate₂.loc3 _ hp)
    refine ⟨l, h0, ?_⟩
    have := hl.sub (hid.const_mul (tup e.W x j))
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun z => ?_
    simp
    ring
  · have np : ¬ Pole (rv q) := fun c => twoTorsionPoint_not_pole k fun n => by
      obtain ⟨a, ha⟩ := c n
      obtain ⟨b, hb⟩ := hk n
      refine ⟨a - b, ?_⟩
      simp only [Pi.sub_apply] at ha hb ⊢
      push_cast at ha hb ⊢
      linarith
    have hc : e.W I (rv q) = tup e.W x (.inl k) := by
      simpa [tup, hx] using (e.pillowcaseCoordinate₂.eq_iff _ _ _ np (twoTorsionPoint_not_pole k)).2 (.inl hk)
    obtain ⟨l, h0, hl⟩ := exists_tendsto_div_zpow_of_even_order 1 (e.pillowcaseCoordinate₂.loc2 _ (lattice_one_intVector q) np)
    rw [hc] at hl
    refine ⟨0, fun i j a b c => ⟨hi.ne c, ?_⟩, fun j hj => ?_⟩
    · simp only [Option.elim, Set.mem_insert_iff, a, b, false_or, Set.mem_singleton_iff, zero_add,
        ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact (c rfl).elim
    by_cases h : j = .inl k
    · subst h
      exact ⟨l, h0, by simpa using hl⟩
    · refine ⟨tup e.W x (.inl k) - tup e.W x j, sub_ne_zero.2 (hi.ne (Ne.symm h)), ?_⟩
      have := (hl.mul hid).add_const (tup e.W x (.inl k) - tup e.W x j)
      simp only [mul_zero, zero_add] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : z ≠ 0 := hz
      simp [h, hj, hz]

end PadicSections.GrothendieckTeichmullerTheory.R
