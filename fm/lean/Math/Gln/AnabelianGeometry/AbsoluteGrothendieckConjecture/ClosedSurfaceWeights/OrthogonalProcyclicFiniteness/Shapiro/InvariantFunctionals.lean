import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Shapiro.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_zmod_phase_of_fixedPointFree {Y : Type} (σ : Y → Y) (b : ℕ) (Z : Set Y) (hZ : ∀ y ∈ Z, σ y ∈ Z)
    (hper : ∀ y ∈ Z, σ^[p ^ b] y = y) (hfree : ∀ y ∈ Z, σ y ≠ y) :
    ∃ φ : Y → ZMod p, ∀ y ∈ Z, φ (σ y) = φ y + 1 := by
  classical
  have key : ∀ y ∈ Z, ∀ m, σ^[m] y = y → p ∣ m := by
    intro y hy m hm
    by_contra h
    have hc : Nat.Coprime m (p ^ b) :=
      Nat.Coprime.pow_right b ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm
    have h1 : Function.IsPeriodicPt σ (m.gcd (p ^ b)) y :=
      Function.IsPeriodicPt.gcd (f := σ) hm (hper y hy)
    rw [Nat.Coprime.gcd_eq_one hc] at h1
    exact hfree y hy (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using h1)
  let S : Y → Set Y := fun y => {z | z ∈ Z ∧ ∃ n, σ^[n] z = y}
  have hS : ∀ y ∈ Z, S (σ y) = S y := by
    intro y hy; ext z; constructor
    · rintro ⟨hz, n, hn⟩
      refine ⟨hz, (p ^ b - 1) + n, ?_⟩
      rw [Function.iterate_add_apply, hn, ← Function.iterate_succ_apply,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_pos hp.out.pos b).ne'),
        hper y hy]
    · rintro ⟨hz, n, hn⟩; exact ⟨hz, n + 1, by rw [Function.iterate_succ_apply', hn]⟩
  let rep : Y → Y := fun y => if h : (S y).Nonempty then h.some else y
  have hrepS : ∀ y ∈ Z, rep y ∈ S y := by
    intro y hy
    have hne : (S y).Nonempty := ⟨y, hy, 0, rfl⟩
    simp only [rep, dif_pos hne]; exact hne.some_mem
  have hsome : ∀ (s t : Set Y) (h : s.Nonempty) (h' : t.Nonempty), s = t → h.some = h'.some := by
    rintro s t h h' rfl; rfl
  have hrepσ : ∀ y ∈ Z, rep (σ y) = rep y := by
    intro y hy
    have hne : (S y).Nonempty := ⟨y, hy, 0, rfl⟩
    have hne' : (S (σ y)).Nonempty := hS y hy ▸ hne
    simp only [rep, dif_pos hne, dif_pos hne']
    exact hsome _ _ _ _ (hS y hy)
  let φ : Y → ZMod p := fun y =>
    if h : ∃ n, σ^[n] (rep y) = y then ((Classical.choose h : ℕ) : ZMod p) else 0
  have hwd : ∀ y ∈ Z, ∀ n, σ^[n] (rep y) = y → φ y = n := by
    intro y hy n hn
    have h : ∃ n, σ^[n] (rep y) = y := ⟨n, hn⟩
    have hn₀ : σ^[Classical.choose h] (rep y) = y := Classical.choose_spec h
    have e : φ y = ((Classical.choose h : ℕ) : ZMod p) := by simp only [φ, dif_pos h]
    rw [e]
    have gen : ∀ a c, a ≤ c → σ^[a] (rep y) = y → σ^[c] (rep y) = y → (a : ZMod p) = c := by
      intro a c hac ha hc
      have hcy : σ^[c - a] y = y := by
        calc σ^[c - a] y = σ^[c - a] (σ^[a] (rep y)) := by rw [ha]
          _ = σ^[c] (rep y) := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hac]
          _ = y := hc
      have hd := key y hy _ hcy
      have : (c : ZMod p) = a + ((c - a : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hac]; ring
      rw [this, (ZMod.natCast_eq_zero_iff _ _).2 hd, add_zero]
    rcases le_total (Classical.choose h) n with h1 | h1
    · exact gen _ _ h1 hn₀ hn
    · exact (gen _ _ h1 hn hn₀).symm
  refine ⟨φ, fun y hy => ?_⟩
  obtain ⟨-, n, hn⟩ := hrepS y hy
  rw [hwd y hy n hn, hwd (σ y) (hZ y hy) (n + 1) ?_]
  · push_cast; ring
  · rw [hrepσ y hy, Function.iterate_succ_apply', hn]

theorem exists_locallyConstant_invariant_pow_prime_pow {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MulAction F X] [ContinuousSMul F X] {Y : Type} (g : X → Y) (hg : IsLocallyConstant g) (c : F) :
    ∃ b : ℕ, ∀ k : ℕ, ∀ x, g ((c ^ k) ^ (p ^ b) • x) = g x := by
  let W : Set (F × X) := {q | g (q.1 • q.2) = g q.2}
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨h, x⟩ hq
    have h1 : ∀ᶠ q in 𝓝 (h, x), g (q.1 • q.2) = g (h • x) :=
      (continuous_smul.tendsto (h, x)).eventually ((IsLocallyConstant.iff_eventually_eq g).1 hg _)
    have h2 : ∀ᶠ q in 𝓝 (h, x), g q.2 = g x :=
      (continuous_snd.tendsto (h, x)).eventually ((IsLocallyConstant.iff_eventually_eq g).1 hg _)
    filter_upwards [h1, h2] with q hq1 hq2
    show g (q.1 • q.2) = g q.2
    rw [hq1, hq2]; exact hq
  obtain ⟨u, v, hu, -, h1u, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : F)))
    (isCompact_univ (X := X)) hW (by
      rintro ⟨h, x⟩ ⟨hh, -⟩
      simp only [Set.mem_singleton_iff] at hh
      subst hh
      show g ((1 : F) • x) = g x
      rw [one_smul])
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hu (h1u rfl)
  have : (H : Subgroup F).Normal := H.isNormal'
  obtain ⟨n, hn⟩ := hP (H : Subgroup F) H.isOpen' H.isNormal'
  refine ⟨n, fun k x => ?_⟩
  have hmem : (c ^ k) ^ (p ^ n) ∈ (H : Subgroup F) := by
    rw [← pow_mul, mul_comm, pow_mul, ← hn]
    exact Subgroup.pow_mem _ (Subgroup.pow_index_mem _ c) k
  have hmem' : (c ^ k) ^ (p ^ n) ∈ (H : Set F) := hmem
  have hw := huv (Set.mk_mem_prod (hH hmem') (hv (Set.mem_univ x)))
  exact hw

theorem invariantFunctional_vanishing_holds : invariantFunctionalLemma p := by
  intro F _ _ _ _ _ _ hP X _ _ _ _ _ _ c X₀ hfree μ hμ f hf0
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hμn : ∀ n : ℕ, ∀ f f' : LocallyConstant X (ZMod p),
      (∀ x, f' x = f ((c ^ n) • x)) → μ f' = μ f := by
    intro n; induction n with
    | zero => intro f f' h; congr 1; ext x; simpa using h x
    | succ n ih =>
      intro f f' h
      let f'' : LocallyConstant X (ZMod p) :=
        f.comap ⟨fun x => c ^ n • x, continuous_const_smul _⟩
      have e1 : μ f' = μ f'' := hμ f'' f' (fun x => by
        rw [h x, pow_succ, mul_smul]; rfl)
      rw [e1]; exact ih f f'' (fun x => rfl)
  have hfl : IsLocallyConstant (f : X → ZMod p) := f.isLocallyConstant
  obtain ⟨b1, hb1⟩ := exists_locallyConstant_invariant_pow_prime_pow (p := p) hP (f : X → ZMod p) hfl c
  obtain ⟨d, hd⟩ : ∃ d : F, d = c ^ (p ^ b1) := ⟨_, rfl⟩
  have hdf : ∀ x, f (d • x) = f x := fun x => by
    have := hb1 1 x; rwa [pow_one, ← hd] at this
  have hdfree : ∀ x, f x ≠ 0 → d • x ≠ x := fun x hx => by
    rw [hd]; exact hfree x (fun h => hx (hf0 x h)) _ (pow_pos hp.out.pos _)
  have hV : ∀ x, ∃ V : Set X, IsClopen V ∧ (f x ≠ 0 → x ∈ V) ∧ ∀ y ∈ V, d • y ∉ V := by
    intro x
    by_cases hx : f x = 0
    · exact ⟨∅, isClopen_empty, fun h => absurd hx h, by simp⟩
    · obtain ⟨O, hO, hxO, hdO⟩ := exists_isClopen_of_totally_separated (hdfree x hx).symm
      refine ⟨O ∩ (fun y => d • y) ⁻¹' Oᶜ,
        hO.inter (hO.compl.preimage (continuous_const_smul d)), fun _ => ⟨hxO, hdO⟩, ?_⟩
      rintro y ⟨-, hdy⟩ ⟨hdyO, -⟩
      exact hdy hdyO
  choose V hVc hVx hVd using hV
  have hsupp : IsCompact {x | f x ≠ 0} := (hfl.isOpen_fiber 0).isClosed_compl.isCompact
  obtain ⟨t, ht⟩ := hsupp.elim_finite_subcover V (fun x => (hVc x).isOpen)
    (fun x hx => Set.mem_iUnion.2 ⟨x, hVx x hx⟩)
  let ℓ₀ : X → (t → Bool) := fun y i => decide (y ∈ V i)
  have hℓ₀ : IsLocallyConstant ℓ₀ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have : ∀ i : t, ∀ᶠ y in 𝓝 x, decide (y ∈ V i) = decide (x ∈ V i) := by
      intro i
      by_cases hxi : x ∈ V i
      · filter_upwards [(hVc i).isOpen.mem_nhds hxi] with y hy
        simp [hy, hxi]
      · filter_upwards [(hVc i).compl.isOpen.mem_nhds hxi] with y hy
        have hy' : y ∉ V i := hy
        simp [hy', hxi]
    filter_upwards [Filter.eventually_all.2 this] with y hy
    funext i; exact hy i
  obtain ⟨b2, hb2⟩ := exists_locallyConstant_invariant_pow_prime_pow (p := p) hP ℓ₀ hℓ₀ c
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = p ^ b2 := ⟨_, rfl⟩
  have hMpos : 0 < M := hM ▸ pow_pos hp.out.pos _
  have hdM : ∀ z, ℓ₀ (d ^ M • z) = ℓ₀ z := fun z => by
    rw [hd, hM]; exact hb2 (p ^ b1) z
  have hMk : ∀ k w, ℓ₀ (d ^ (M * k) • w) = ℓ₀ w := by
    intro k; induction k with
    | zero => intro w; simp
    | succ k ih => intro w; rw [Nat.mul_succ, pow_add, mul_smul, ih, hdM]
  have hper : ∀ a z, ℓ₀ (d ^ a • z) = ℓ₀ (d ^ (a % M) • z) := by
    intro a z
    have := hMk (a / M) (d ^ (a % M) • z)
    rw [← mul_smul, ← pow_add, Nat.div_add_mod] at this
    exact this
  let ℓ : X → (ℕ → t → Bool) := fun x j => ℓ₀ (d ^ (j % M) • x)
  let σ : (ℕ → t → Bool) → (ℕ → t → Bool) := fun v j => v (j + 1)
  have hσn : ∀ n v, σ^[n] v = fun j => v (j + n) := by
    intro n; induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v; rw [Function.iterate_succ_apply', ih]; funext j
      show v (j + 1 + n) = v (j + (n + 1))
      rw [Nat.add_assoc, Nat.add_comm 1 n]
  have hℓd : ∀ x, ℓ (d • x) = σ (ℓ x) := by
    intro x; funext j
    show ℓ₀ (d ^ (j % M) • d • x) = ℓ₀ (d ^ ((j + 1) % M) • x)
    have e : (j % M + 1) % M = (j + 1) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← mul_smul, ← pow_succ, hper (j % M + 1), e]
  let Z : Set (ℕ → t → Bool) := {v | ∃ x, f x ≠ 0 ∧ ℓ x = v}
  have hZ : ∀ v ∈ Z, σ v ∈ Z := by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨d • x, by rw [hdf]; exact hx, hℓd x⟩
  have hperZ : ∀ v ∈ Z, σ^[p ^ b2] v = v := by
    rintro v ⟨x, hx, rfl⟩
    rw [← hM, hσn]; funext j
    show ℓ₀ (d ^ ((j + M) % M) • x) = ℓ₀ (d ^ (j % M) • x)
    rw [Nat.add_mod_right]
  have hfreeZ : ∀ v ∈ Z, σ v ≠ v := by
    rintro v ⟨x, hx, rfl⟩ h
    rw [← hℓd] at h
    have h0 := congrFun h 0
    simp only [ℓ, Nat.zero_mod, pow_zero, one_smul] at h0
    obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
    have h1 := congrFun h0 ⟨i, hit⟩
    simp only [ℓ₀, decide_eq_decide] at h1
    exact hVd i x hxi (h1.2 hxi)
  obtain ⟨φ₀, hφ₀⟩ := exists_zmod_phase_of_fixedPointFree (p := p) σ b2 Z hZ hperZ hfreeZ
  let φ : X → ZMod p := fun x => φ₀ (ℓ x)
  have hℓ : IsLocallyConstant ℓ := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    have : ∀ r ∈ Finset.range M, ∀ᶠ y in 𝓝 x, ℓ₀ (d ^ r • y) = ℓ₀ (d ^ r • x) := fun r _ =>
      ((continuous_const_smul (d ^ r)).tendsto x).eventually
        ((IsLocallyConstant.iff_eventually_eq _).1 hℓ₀ _)
    filter_upwards [(Filter.eventually_all_finset _).2 this] with y hy
    funext j; exact hy (j % M) (Finset.mem_range.2 (Nat.mod_lt _ hMpos))
  have hφ : IsLocallyConstant φ := hℓ.comp φ₀
  let fi : ZMod p → LocallyConstant X (ZMod p) := fun i =>
    ⟨fun x => if φ x = i then f x else 0, by
      rw [IsLocallyConstant.iff_eventually_eq]; intro x
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hφ x,
        (IsLocallyConstant.iff_eventually_eq _).1 hfl x] with y h1 h2
      show (if φ y = i then f y else 0) = (if φ x = i then f x else 0)
      rw [h1, h2]⟩
  have hfi : ∀ i x, fi i x = if φ x = i then f x else 0 := fun _ _ => rfl
  have hsum : f = ∑ i : ZMod p, fi i := by
    ext x
    rw [show (⇑(∑ i, fi i) : X → ZMod p) = ∑ i, ⇑(fi i) from
      map_sum (LocallyConstant.coeFnAddMonoidHom (X := X) (Y := ZMod p)) fi Finset.univ,
      Finset.sum_apply]
    simp only [hfi]
    rw [Finset.sum_ite_eq]; simp
  have hinv : ∀ i : ZMod p, μ (fi i) = μ (fi (i + 1)) := by
    intro i
    apply hμn (p ^ b1) (fi (i + 1)) (fi i)
    intro x
    rw [← hd, hfi, hfi, hdf]
    by_cases hx : f x = 0
    · simp [hx]
    · have : φ (d • x) = φ x + 1 := by
        show φ₀ (ℓ (d • x)) = φ₀ (ℓ x) + 1
        rw [hℓd]; exact hφ₀ _ ⟨x, hx, rfl⟩
      rw [this]; simp only [add_left_inj]
  have hall : ∀ n : ℕ, μ (fi (n : ZMod p)) = μ (fi 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hinv, ih]
  have hconst : ∀ i : ZMod p, μ (fi i) = μ (fi 0) := by
    intro i; have := hall i.val; rwa [ZMod.natCast_zmod_val] at this
  have e : μ f = ∑ i, μ (fi i) := by rw [← map_sum]; exact congrArg μ hsum
  rw [e]
  simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

theorem procyclicInvariantFunctional_vanishing_holds : invariantFunctionalProcyclicLemma p := by
  intro F _ _ _ _ _ _ hP X _ _ _ _ _ _ c hc X₀ hX₀ μ hμ f hf
  refine invariantFunctional_vanishing_holds F hP X c X₀ (fun x hx n hn h => hc n hn (hX₀ x hx _ ?_ h)) μ hμ f hf
  exact Subgroup.le_topologicalClosure _ (Subgroup.npow_mem_zpowers c n)

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
