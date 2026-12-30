import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime]
theorem hasOrbitRank_of_map {X Y : Fr p} (f : Y.Q →* X.Q) (cf : Continuous f) (H : ∀ u ∈ X.G, ∃ a ∈ Y.G, ∀ (n : ℕ) y, f (Y.κ (a ^ n) y) = X.κ (u ^ n) (f y)) {y c j} (h : HasOrbitRank₂ (f y) c j) : HasOrbitRank₂ y c j := by
  obtain ⟨u, g, a, b⟩ := h
  choose w hw e using fun i => H _ (u i).2
  refine ⟨fun i => ⟨w i, hw i⟩, fun i => g i ∘ f, fun i => ⟨Pl_comap_comp f cf (a i).1, fun y z => by simp [(a i).2 (f y)]⟩, ?_⟩
  simpa only [ActionLogarithm₂, Function.comp, e] using b
variable {X : Fr p} (M : FramedMarkedGroup X)
theorem exists_hasOrbitRank_of_character_ne_one (l1 : L1) (ca : CappedFrameExists) (hg : 1 ≤ M.N.g) {l} (hl : l ∈ ClosedSurfaceCharacters p M.N.x) {y} (hy : l y ≠ 1) (j : ℕ) : ∃ c, HasOrbitRank₂ y c j := by
  obtain ⟨X₁, L, ψ, k, -, ck, eG, kk, kz, ka⟩ := ca p X M hg
  obtain ⟨m, hm⟩ : ∃ m, PadicInt.toZModPow m (l y).toAdd ≠ 0 := by
    by_contra! h
    exact hy (PadicInt.ext_of_toZModPow.1 fun m => (h m).trans (map_zero _).symm)
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let π : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ m)) := (PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative
  have lc : IsLocallyConstant π := show IsLocallyConstant (PadicInt.toZModPow (p := p) m) from (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (a := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).pos) (-m : ℤ))] with z hz
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact mem_closedBall_iff_norm.1 hz
  have ex : ∀ x : Multiplicative (ZMod (p ^ m)), x ^ p ^ m = 1 := fun x => by
    rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have pg : IsPGroup p (Multiplicative (ZMod (p ^ m))) := fun x => ⟨m, ex x⟩
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := X₁.fr _ pg fun i => π (l (M.B.z (M.N.e (.inl (L.e.symm i)))))
  have e : t.comp k = π.comp l := (M.B.fr _ pg _).unique ⟨t1.comp_continuous ck, funext fun i => by
    obtain ⟨i | c, rfl⟩ := M.N.e.surjective i
    · simpa [kz] using congrFun t2 (L.e i)
    · have : k (M.N.x c.succ) = 1 := (kk ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨_, c.succ_ne_zero, rfl⟩) : _ ∈ k.ker)
      simp [← M.N.gen, this, hl.2 c.succ]⟩ ⟨lc.comp_continuous hl.1, rfl⟩
  have u1 : t (L.u (ofAdd 1)) = 1 := by
    rw [L.lop.2.1]
    simp [rel, map_list_prod, List.map_ofFn, List.prod_ofFn]
  have u : ∀ s, t (L.u (ofAdd s)) = 1 := fun s => by
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m s)
    have : ofAdd s = ofAdd (1 : ℤ_[p]) ^ s.appr m * ofAdd v ^ p ^ m := by
      rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
      congr 1
      simp only [nsmul_eq_mul, Nat.cast_pow]
      linear_combination hv
    simp only [this, map_mul, map_pow, u1, ex, one_pow, one_mul]
  refine ((l1 p X₁ _ L).2.2.2.2 ⟨⟨t.ker, t1 {1}⟩, t.normal_ker⟩ (k y) (fun z c ⟨s, hs⟩ h => hm ?_) j).imp fun _ => hasOrbitRank_of_map k ck fun a ha => ?_
  · have h : t _ = 1 := h
    rw [← hs, map_mul, map_inv, show t (L.u s) = 1 from u s, inv_one, one_mul, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h
    exact (DFunLike.congr_fun e y).symm.trans h
  · obtain ⟨b, rfl⟩ := ψ.surjective a
    have hb : b ∈ X.G := by rw [eG]; exact ha
    rw [M.auxiliaryFullCondition.2.2.1] at hb
    exact ⟨M.φ b, hb, fun n y => by rw [← map_pow, ka, map_pow]⟩
theorem exists_hasOrbitRank_of_avoidsConjugacyClasses (gd : GoodForCommutatorWords) (lg : ScalarCommutantFamilyDerivation) (hg : 1 ≤ M.N.g) (O : OpenNormalSubgroup M.B.Q) {y} (hy : AvoidsConjugacyClasses M.N.S O.toSubgroup y) (hl : ∀ l ∈ ClosedSurfaceCharacters p M.N.x, l y = 1) (j : ℕ) : ∃ c, HasOrbitRank₂ y c j := by
  have rp := unipotent_rp_holds
  obtain ⟨g1, g2, g3, -⟩ := M.gen
  have cf := M.con.2.1
  obtain h | ⟨i, h⟩ := genusZero_GK_holds p X (M.f y)
  · exact (h j).imp fun _ => hasOrbitRank_of_map M.f cf fun a ha => ⟨M.φ a, by rwa [M.auxiliaryFullCondition.2.2.1] at ha, fun n y => by rw [← map_pow, M.auxiliaryFullCondition.1]⟩
  obtain ⟨d, k, r, D, fa, sc, de, U, tr⟩ := genusZero_GW_holds p M.B _ _ _ _ _ O y M.N.ms fun z c m => hy z c (Set.iUnion_mono (fun c =>
    Subgroup.topologicalClosure_minimal _ (t := (M.N.v c).range) (Subgroup.zpowers_le_of_mem ⟨_, rfl⟩) (isCompact_range (M.N.con c)).isClosed) m)
  choose U hU using U
  have ki := (kf_in fa (U 0)).1
  have de' : IsFamilyDerivation r fun q => D q - (U 0 * r q - r q * U 0) := ⟨fun k l I => (de.1 k l I).sub (ki.1 k l I), fun x y => by simp only [de.2, map_mul]; noncomm_ring⟩
  obtain ⟨ρ, ⟨f, g⟩, -⟩ := rp.1 p X _ _ (fun i => r ((M.e.symm i).elim M.B.z 1)) fun i k l I => (fa k l I).2 _
  obtain ⟨E, ⟨f', g'⟩, -⟩ := (rp.2 p X _ _ ρ f).2.2.2.2.1 fun i => (M.e.symm i).elim ((fun q => D q - (U 0 * r q - r q * U 0)) ∘ M.B.z) fun c => U c.succ - U 0
  have g0 : ∀ i, M.f (M.B.z i) = X.z (M.e (.inl i)) := congrFun g1
  obtain rfl : ρ.comp M.f = r := (rp.1 p M.B _ _ (r ∘ M.B.z) fun i k l I => (fa k l I).2 _).unique
    ⟨fun k l I => ⟨(f k l I).1.comp cf, fun _ => (f k l I).2 _⟩, funext fun i => by simpa [g0] using congrFun g (M.e (.inl i))⟩ ⟨fa, rfl⟩
  have e := ((rp.2 p M.B _ _ _ fa).2.2.2.2.1 _).unique (y₁ := E ∘ M.f) ⟨⟨fun k l I => (f'.1 k l I).comp cf, fun x y => by simp [f'.2]⟩, funext fun i => by
      simpa [g0] using congrFun g' (M.e (.inl i))⟩ ⟨de', rfl⟩
  have z : ∀ c, E (M.x c) = 0 := fun c => by
    have a : ρ (M.ζ c) = 1 ∧ E (M.ζ c) = U c - U 0 := by
      rw [g2]
      induction c using Fin.cases with
      | zero => simpa using f'.2 1 1
      | succ c => exact ⟨by simpa using congrFun g (M.e (.inr c)), by simpa using congrFun g' (M.e (.inr c))⟩
    have u := g3 c (ofAdd 1)
    have v := congrArg ρ u
    have w := congrArg E u
    have t : E (M.f _) = D _ - _ := congrFun e (M.N.x c)
    rw [show D (M.N.x c) = _ from hU c] at t
    simp only [map_mul, f'.2, a.1, a.2, one_mul, mul_one] at v w
    rw [v, t] at w
    rw [eq_sub_of_add_eq' w]
    simp only [MonoidHom.comp_apply]
    noncomm_ring
  obtain ⟨ρ', tk⟩ := (genusZero_GZ_holds p X _ _ ρ f).1
  obtain ⟨s, E', s0, a, b, zr⟩ := lg p X _ _ ρ f M ρ' E tk sc f' z
  obtain ⟨s', s1, u⟩ := (gd p X _ _ ρ f M ρ' hg (by simp) tk).2 i E' a b
  have v : ((s' • E') (M.f y)).trace = 0 := by
    refine Submodule.span_induction (p := fun F _ => (F (M.f y)).trace = 0) ?_ (by simp) (fun _ _ _ _ x x' => by simp [x, x']) (fun _ _ _ x => by simp [x]) u
    rintro _ (⟨w, m, rfl⟩ | ⟨l, m, -, rfl⟩)
    · exact h _ _ ρ' w tk.1 m
    · have : l (M.f y) = 1 := hl (l.comp M.f) ⟨m.1.comp cf, fun c => by
        have := congrArg l (g3 c (ofAdd 1))
        rw [map_mul, map_mul, m.2 c, mul_one, right_eq_mul] at this
        exact this⟩
      simp [this]
  rw [Pi.smul_apply, trace_smul, smul_eq_mul, mul_eq_zero_iff_left s1] at v
  have w : (s • E (M.f y)).trace = 0 := MvPowerSeries.ext fun I => (map_sum (MvPowerSeries.coeff I) (fun k => (s • E (M.f y)) k k) .univ).trans ((Finset.sum_congr rfl fun k _ => zr (M.f y) k k I).trans
    ((map_sum (MvPowerSeries.coeff _) _ _).symm.trans ((congrArg (MvPowerSeries.coeff (I.mapDomain .inl)) v).trans rfl)))
  rw [trace_smul, smul_eq_mul, mul_eq_zero_iff_left s0, show E (M.f y) = _ from congrFun e y, trace_sub, trace_sub, trace_mul_comm, sub_self, sub_zero] at w
  exact (tr w).elim
end
theorem marksLargeOrbits_of_framedMarkedGroupExists (fb : FramedMarkedGroupExists) (l1 : L1) (ca : CappedFrameExists) (gd : GoodForCommutatorWords) (lg : ScalarCommutantFamilyDerivation) (z0 : Z0) : MarksLargeOrbits := by
  intro p _ B N
  obtain ⟨X, M, e⟩ := fb p B N
  cases e
  obtain hg | hg := Nat.eq_zero_or_pos M.N.g
  · obtain ⟨Z, e⟩ := z0 p X M hg
    exact (congrArg (fun x : Σ B : Fr _, (B.Q →* X.Q) × (B.Q →* B.J) × Set B.Q => Go' x.2.2.2) e).mp (genusZero_OZ_holds p X Z)
  intro O y hy j
  by_cases h : ∀ l ∈ ClosedSurfaceCharacters p M.N.x, l y = 1
  · exact exists_hasOrbitRank_of_avoidsConjugacyClasses M gd lg hg O hy h j
  · push Not at h
    obtain ⟨l, hl, h⟩ := h
    exact exists_hasOrbitRank_of_character_ne_one M l1 ca hg hl h j
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
