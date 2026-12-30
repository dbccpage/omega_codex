import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Main.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Form
open Filter IntermediateField ProPGrothendieck.MotivicMarkedExtensions.T1

theorem exists_invariant_root {F C G : Type} [Field F] [Field C] [Group G] (ρ : G →* RingAut F)
    (Γ : Set (RingAut F)) (ψ : G →* C) {d : G} {ζ : F} {q : ℕ} (hq : q ≠ 0)
    (hd : IsPrimitiveRoot (ψ d) q) (hζ : IsPrimitiveRoot ζ q) (hρζ : ∀ u, ρ u ζ = ζ)
    (hΓζ : ∀ γ ∈ Γ, γ ζ = ζ) (hΓ : ∀ γ ∈ Γ, ∀ u, ∃ u', ψ u' = ψ u ∧ γ * ρ u = ρ u' * γ)
    (hfaithful : ∀ u, (∀ a, (∀ s, ψ s = 1 → ρ s a = a) → (∀ γ ∈ Γ, γ a = a) → ρ u a = a) → ψ u = 1) :
    ∃ y ≠ 0, (∀ γ ∈ Γ, γ y = y) ∧ ∀ u (i : ℕ), ψ d ^ i = ψ u → ρ u y = ζ ^ i * y := by
  obtain ⟨M, hM⟩ : ∃ M : Subfield F, ∀ a, a ∈ M ↔ (∀ s, ψ s = 1 → ρ s a = a) ∧ ∀ γ ∈ Γ, γ a = a :=
    ⟨B.lfF (ρ '' {s | ψ s = 1}) ⊓ B.lfF Γ, fun _ => and_congr_left' Set.forall_mem_image⟩
  have hiff (u u' : G) : ψ u = ψ u' ↔ ∀ a ∈ M, ρ u a = ρ u' a := by
    have hcancel (a : F) : ρ u a = ρ u' a ↔ ρ (u'⁻¹ * u) a = a := by
      rw [map_mul, map_inv]
      exact (ρ u').symm_apply_eq.symm
    simp only [ψ.eq_iff, hcancel, hM]
    exact ⟨fun h a ha => ha.1 _ h, fun h => hfaithful _ fun a ha ha' => h a ⟨ha, ha'⟩⟩
  have hstable (u) {a} (ha : a ∈ M) : ρ u a ∈ M := by
    refine (hM _).2 ⟨fun s hs => ?_, fun γ hγ => ?_⟩
    · rw [← RingAut.mul_apply, ← map_mul]
      exact (hiff _ _).1 (by rw [map_mul, hs, one_mul]) a ha
    · obtain ⟨u', hu', hcomm⟩ := hΓ γ hγ u
      rw [← RingAut.mul_apply, hcomm, RingAut.mul_apply, ((hM a).1 ha).2 γ hγ]
      exact (hiff _ _).1 hu' a ha
  obtain ⟨a, ha, hy⟩ := B.exists_resolvent_ne_zero M (ρ d) hq ζ⁻¹ fun i hi j hj hne => by
    contrapose! hne
    refine hd.pow_inj hi hj ?_
    rwa [← map_pow, ← map_pow, hiff, map_pow, map_pow]
  have hdy := B.map_lagrangeResolvent_eq_mul (ρ d) (hζ.ne_zero hq) hζ.pow_eq_one (hρζ d) (a := a)
    (map_pow ρ d q ▸ ((hM a).1 ha).1 _ (by rw [map_pow, hd.pow_eq_one]))
  have hyM : ∑ i ∈ Finset.range q, ζ⁻¹ ^ i * (ρ d ^ i) a ∈ M := sum_mem fun i _ =>
    mul_mem (pow_mem (inv_mem ((hM ζ).2 ⟨fun s _ => hρζ s, hΓζ⟩)) i) (map_pow ρ d i ▸ hstable _ ha)
  refine ⟨_, hy, ((hM _).1 hyM).2, fun u i hi => ?_⟩
  rw [← (hiff (d ^ i) u).1 (by rwa [map_pow]) _ hyM, map_pow]
  clear hi
  induction i with
  | zero => rw [pow_zero, pow_zero, one_mul, RingAut.one_apply]
  | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, hρζ, hdy, pow_succ, mul_assoc]

variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {O : OpenSubgroup X.P}
  {ψ : O.toSubgroup →* ℂ_[p]}

theorem exists_finite_subfield (hN : X.IsModelOverPadicField N) {M : Subfield X.T.KK} (hNM : N ≤ M)
    (hM : ∀ u, u ∈ O ↔ ∀ a ∈ M, X.T.af u a = a) {x y : X.T.KK} (hx : x ∈ M) (hy : y ∈ M) :
    ∃ L ≤ M, N ≤ L ∧ (∃ B, L = padicSubfield p B) ∧ x ∈ L ∧ y ∈ L ∧
      ∀ u, u ∈ O ↔ ∀ a ∈ L, X.T.af u a = a := by
  classical
  obtain ⟨t, htM, ht⟩ := B.exists_finset_fixing_mem_openSubgroup₂ M O fun u => (hM u).2
  obtain ⟨s, rfl⟩ := hN.2.1
  have hmem {a} (ha : a ∈ s ∪ t ∪ {x, y}) : a ∈ padicSubfield p (s ∪ t ∪ {x, y}) :=
    Subfield.subset_closure (.inl ha)
  have hle : padicSubfield p (s ∪ t ∪ {x, y}) ≤ M := Subfield.closure_le.2 <| by
    rintro a (ha | ha)
    · simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
      obtain (ha | ha) | rfl | rfl := ha
      exacts [hNM (Subfield.subset_closure (.inl ha)), htM a ha, hx, hy]
    · exact hNM (Subfield.subset_closure (.inr ha))
  exact ⟨_, hle, Subfield.closure_mono (Set.union_subset_union_left _ fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ha)), ⟨_, rfl⟩, hmem (by simp), hmem (by simp),
    fun u => ⟨fun hu a ha => (hM u).1 hu a (hle ha),
      fun hu => ht u fun a ha => hu a (hmem (by simp [ha]))⟩⟩

theorem curve_eq_fixedField (hN : X.IsModelOverPadicField N) {k : ℕ} (F : KummerForm X N ψ k) :
    F.curve = ProPGrothendieck.fx (PadicAlgCl p) X.T.af (ψ.ker.map O.toSubgroup.subtype) := by
  refine le_antisymm (adjoin_le_iff.2 fun a ha => (ProPGrothendieck.tower_mem_fixedField_iff X.T _ _).2 ?_)
    (B.fixedField_le_of_fixingSubgroup_le _ _ (hN.2.2.1.ge.trans (adjoin.mono _ _ _ fun a ha => .inr (F.le ha))) fun u hu => ?_)
  · rintro _ ⟨u, hu, rfl⟩
    obtain rfl | ha := ha
    exacts [(F.eq_one_iff u).1 hu, (F.mem_iff u).1 u.2 a ha]
  · exact ⟨⟨u, (F.mem_iff u).2 fun a ha => hu a (subset_adjoin _ _ (.inr ha))⟩,
      (F.eq_one_iff _).2 (hu _ (subset_adjoin _ _ (.inl rfl))), rfl⟩

variable {Φ : RingAut X.T.KK} {c : MulAut X.P}

theorem exists_kummerForm (hΦ : B.IsTameInertialTrivialOnProP X N Φ c) (U : OpenSubgroup X.P)
    {A : IntermediateField ℚ_[p] (PadicAlgCl p)} {o J m : ℕ} {b : PadicAlgCl p}
    (hA : B.lfH X N Φ c (B.ProPQuotientKernel p U.toSubgroup) A o J b) (hO : B.ProPQuotientKernel p U.toSubgroup ≤ O)
    (hψ : IsLocallyConstant ψ) (hc : ∀ u : O.toSubgroup, ∃ u' : O.toSubgroup, u'.1 = c u ∧ ψ u' = ψ u)
    {d : O.toSubgroup} (hd : IsPrimitiveRoot (ψ d) (p ^ m)) (hpow : ψ ^ p ^ m = 1) :
    ∃ F : KummerForm X N ψ (p ^ m), F.d = d ∧
      ∀ γ ∈ insert Φ (B.InertialCentralizingMaps X N (B.ProPQuotientKernel p U.toSubgroup) A), ∀ a ∈ F.L, γ a = a := by
  set Γ := insert Φ (B.InertialCentralizingMaps X N (B.ProPQuotientKernel p U.toSubgroup) A)
  have hker {k} (hk : k ∈ B.ProPQuotientKernel p U.toSubgroup) : ψ ⟨k, hO hk⟩ = 1 :=
    B.lf_kp Top.r_b_st U O hO ψ hψ hpow _ hk
  obtain ⟨ζ, hζ, hPζ, hΓζ⟩ :
      ∃ ζ, IsPrimitiveRoot ζ (p ^ m) ∧ (∀ u, X.T.af u ζ = ζ) ∧ ∀ γ ∈ Γ, γ ζ = ζ := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m)
    exact ⟨_, hζ.map_of_injective (algebraMap _ X.T.KK).injective, fun u => X.T.lin.1 u _,
      Set.forall_mem_insert.2 ⟨B.ph_fixes_root_of_unity Top.r_b_st hΦ hζ.pow_eq_one,
        fun σ hσ => B.inertialCentralizingMap_fixes_pPowerRootOfUnity Top.r_b_st hA.md U hσ hζ.pow_eq_one⟩⟩
  have hnormalise : ∀ γ ∈ Γ, ∀ u : O.toSubgroup, ∃ u', ψ u' = ψ u ∧ γ * X.T.af u = X.T.af u' * γ := by
    rintro γ (rfl | hγ) u
    · obtain ⟨u', hu', hψu⟩ := hc u
      exact ⟨u', hψu, hu' ▸ hA.ac.2.2.1 u⟩
    · obtain ⟨k, hk, hcomm⟩ := hγ.2.2 u
      exact ⟨u * ⟨k, hO hk⟩, by rw [map_mul, hker hk, mul_one], hcomm⟩
  obtain ⟨y, hy, hΓy, hact⟩ := exists_invariant_root (X.T.af.comp O.toSubgroup.subtype) Γ ψ
    (NeZero.ne _) hd hζ (fun u => hPζ u) hΓζ hnormalise fun u hu => by
      refine (Subgroup.mem_map_iff_mem (K := ψ.ker) O.toSubgroup.subtype_injective).1
        (B.mem_of_fixes_common_fixed_elements_via_galois hA (ψ.ker.map O.toSubgroup.subtype)
          (O.isClosed.isClosedMap_subtype_val _ (hψ.isClosed_fiber 1))
          (fun k hk => ⟨_, hker hk, rfl⟩) ?_ _ fun a ha hZ hΦa =>
            hu a (fun s hs => ha s ⟨s, hs, rfl⟩) (Set.forall_mem_insert.2 ⟨hΦa, hZ⟩))
      rintro _ ⟨s, hs, rfl⟩
      exact (hc s).imp fun _ h => ⟨h.2.trans hs, h.1⟩
  have hcyclic (u : O.toSubgroup) : ∃ i : ℕ, ψ d ^ i = ψ u ∧ X.T.af u y = ζ ^ i * y :=
    (hd.eq_pow_of_pow_eq_one (DFunLike.congr_fun hpow u)).imp fun i h => ⟨h.2, hact u i h.2⟩
  obtain ⟨M, hM⟩ : ∃ M : Subfield X.T.KK, ∀ a, a ∈ M ↔ (∀ u ∈ O, X.T.af u a = a) ∧ ∀ γ ∈ Γ, γ a = a :=
    ⟨B.lfF (X.T.af '' O) ⊓ B.lfF Γ, fun _ => and_congr_left' Set.forall_mem_image⟩
  have hNM : N ≤ M := fun a ha => (hM a).2
    ⟨fun u _ => (ProPGrothendieck.tower_mem_fixedField_top_iff X.T a).1 (hA.md.2.2.1.le (subset_adjoin _ _ ha)) u,
      Set.forall_mem_insert.2 ⟨hA.ac.1 a ha, fun σ hσ => hσ.1 a ha⟩⟩
  have hOM (u) : u ∈ O ↔ ∀ a ∈ M, X.T.af u a = a :=
    ⟨fun hu a ha => ((hM a).1 ha).1 u hu, fun hu => B.mem_of_fixes_common_fixed_elements_via_galois hA O.toSubgroup O.isClosed hO
      (fun s hs => (hc ⟨s, hs⟩).elim fun s' h => h.1 ▸ s'.2) u fun a ha hZ hΦa =>
        hu a ((hM a).2 ⟨ha, Set.forall_mem_insert.2 ⟨hΦa, hZ⟩⟩)⟩
  have hyM : y ^ p ^ m ∈ M := by
    refine (hM _).2 ⟨fun u hu => ?_, fun γ hγ => by rw [map_pow, hΓy γ hγ]⟩
    obtain ⟨i, -, hi⟩ := hcyclic ⟨u, hu⟩
    rw [map_pow, hi, mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul]
  obtain ⟨L, hLM, hNL, hfinite, hyL, hζL, hOL⟩ :=
    exists_finite_subfield hA.md hNM hOM hyM ((hM ζ).2 ⟨fun u _ => hPζ u, hΓζ⟩)
  refine ⟨⟨L, y, ζ, d, hNL, hfinite, hOL, hy, hyL, hζL, hζ, by simpa using hact d 1 (pow_one _), hd,
    fun u => ?_⟩, rfl, fun γ hγ a ha => ((hM a).1 (hLM ha)).2 γ hγ⟩
  obtain ⟨i, hψi, hi⟩ := hcyclic u
  rw [hi, ← hψi, mul_eq_right₀ hy, hd.pow_eq_one_iff_dvd, hζ.pow_eq_one_iff_dvd]

variable (X N) in
def HasWildClass : Prop :=
  ∃ (O : OpenSubgroup X.P) (μ : X.P → ℤ_[p]), ContinuousOn μ O ∧
    (∀ x ∈ O, ∀ y ∈ O, μ (x * y) = μ x + μ y) ∧
    ∀ᶠ m in atTop, ∃ (ζ : ℂ_[p]) (ψ : O.toSubgroup →* ℂ_[p]), IsPrimitiveRoot ζ (p ^ m) ∧
      (∀ x, ψ x = ζ ^ (μ x).appr m) ∧ HasWildTails X N ψ

theorem hasWildClass_of_circle (hball : BallOfCircle) {ζ : ℕ → PadicAlgCl p}
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (hΦ : B.IsTameInertialTrivialOnProP X N Φ c)
    (hturn : ∀ n ≠ 0, ¬ p ∣ n → ∃ b, B.RotatesByRootOfOrder X Φ b n) {H : OpenSubgroup X.P} {M u : ℕ}
    (hM : 2 * X.g - 2 = M * p ^ u) (hcircle : B.Mb' X ζ N Φ c H M) : HasWildClass X N := by
  have hH : ∀ d ∈ H, c d ∈ H := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      hcircle
    exact fun d hd => (h.2 d hd).1
  obtain ⟨H₀, hH₀, h⟩ := hball p X ζ N Φ c H hζ hΦ hH M u hM hcircle
  obtain ⟨A, o, J, b, hfinite, hA⟩ := B.exists_finiteDimensional_lfH Top.r_b_st hΦ H₀ hH₀ hturn
  obtain ⟨O, hO, μ, k, hμ, h⟩ := h A hfinite hA.nB
  refine ⟨O, μ, hμ.1, fun x hx => (hμ.2 x hx).2.2, ?_⟩
  filter_upwards [h 0 ⟨continuousOn_const, fun x hx => ⟨(hμ.2 x hx).1, by simp⟩⟩]
  rintro m ⟨θ, ψ, hθ, hψ, d, r, hd, hpow, htails⟩
  simp only [Pi.zero_apply, mul_zero, add_zero] at hψ
  have hconstant : IsLocallyConstant ψ := by
    rw [funext fun x =>
      (hψ x).trans (congrArg (θ ^ ·) (ZMod.val_cast_of_lt (PadicInt.appr_lt ..)).symm)]
    exact ((ProPGrothendieck.MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous hμ.1.domRestrict).comp (θ ^ ZMod.val ·)
  have : H₀.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨F, rfl, hF⟩ := exists_kummerForm hΦ
    ⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H₀.toSubgroup.normalCore_isClosed H₀.isClosed)⟩
    hA hO hconstant (fun x => ⟨⟨_, (hμ.2 _ x.2).1⟩, rfl, by rw [hψ, hψ, (hμ.2 _ x.2).2.1]⟩) hd hpow
  refine ⟨θ, ψ, hθ, hψ, r, F, curve_eq_fixedField hA.md F ▸ B.tc_mono ?_ htails⟩
  rintro _ ⟨σ, hσ, i, rfl⟩
  have hL (a : ℚ_[p]) : algebraMap (PadicAlgCl p) _ (algebraMap _ _ a) ∈ F.L :=
    F.finite.elim fun B hB => hB ▸ padic_mem_padicSubfield B a
  exact (inertialGroup hL).mul_mem
    (mem_inertialOver_of_teichmuller hL (hF σ (.inr hσ)) fun a ha => hσ.2.1 a (.inr ha))
    (Subgroup.pow_mem _ (mem_inertialOver_of_teichmuller hL (hF Φ (.inl rfl)) hΦ.2.2.1) i)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Form
