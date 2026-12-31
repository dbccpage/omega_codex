import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem st_val {R : Type} [CommMonoid R] (g : Fin L.d → L.O) (hg : ∀ k, L.l (g k) = ofAdd (Pi.single k 1)) (χ : L.O →* R) (n : ℕ)
    (h : ∀ x, (∀ i, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd i) → χ x = 1) (x : L.O) (a : Fin L.d → ℕ) (ha : ∀ k, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd k - a k) :
    χ x = ∏ k, χ (g k) ^ a k := by
  have e : ∀ {M F : Type} [CommMonoid M] [FunLike F L.O M] [MonoidHomClass F L.O M] (f : F), f (List.ofFn fun k => g k ^ a k).prod = ∏ k, f (g k) ^ a k := fun f => by
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn]; simp
  rw [← e, ← mul_inv_cancel_left (List.ofFn fun k => g k ^ a k).prod x, map_mul, h (_⁻¹ * x), mul_one]
  intro i
  convert ha i using 1
  simp [e, hg, toAdd_prod, Pi.single_apply]; ring
theorem st_appr (t : ℤ_[p]) (n : ℕ) : (p : ℤ_[p]) ^ n ∣ t - (t.appr n : ℕ) := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n t)
theorem st_lc {R : Type} [Monoid R] {χ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter χ) : IsLocallyConstant χ := by
  obtain ⟨n, h⟩ := h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ i, ∀ᶠ y in nhds x, (p : ℤ_[p]) ^ n ∣ (L.l (x⁻¹ * y)).toAdd i := fun i => by
    have c : Continuous fun y => ‖(L.l (x⁻¹ * y)).toAdd i‖ := ((continuous_apply i).comp (continuous_toAdd.comp (L.l.continuous.comp (continuous_const.mul continuous_id)))).norm
    have := (c.tendsto x).eventually (gt_mem_nhds (a := (p : ℝ) ^ (-n : ℤ)) (by simpa using pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n))
    exact this.mono fun y hy => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 hy.le)
  filter_upwards [eventually_all.2 this] with y hy
  rw [← mul_inv_cancel_left x y, map_mul, h _ hy, mul_one]
variable {L}
theorem character_eq_one_of_pow_dvd_coord {R : Type} [Monoid R] {L' : ProfiniteLayer W} {i : L'.O →ₜ* L.O} {n : ℕ} (h : L.IsKernelModPrimePow L' i n) {χ : L.O →* R} (c : ∀ x, χ (i x) = 1) (x : L.O)
    (hx : ∀ k, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd k) : χ x = 1 := by
  obtain ⟨y, rfl⟩ := (h.2 x).2 hx
  exact c y
theorem st_pow {R : Type} [Monoid R] {L' : ProfiniteLayer W} {i : L'.O →ₜ* L.O} {n : ℕ} (h : L.IsKernelModPrimePow L' i n) {χ : L.O →* R} (c : ∀ x, χ (i x) = 1) (x : L.O) : χ x ^ p ^ n = 1 := by
  rw [← map_pow]
  exact character_eq_one_of_pow_dvd_coord h c _ fun k => by simp
theorem st_ext {R : Type} [CommMonoid R] {L' : ProfiniteLayer W} {i : L'.O →ₜ* L.O} {n : ℕ} (h : L.IsKernelModPrimePow L' i n) {g : Fin L.d → L.O} (hg : ∀ k, L.l (g k) = ofAdd (Pi.single k 1))
    {χ χ' : L.O →* R} (c : ∀ x, χ (i x) = 1) (c' : ∀ x, χ' (i x) = 1) (e : ∀ k, χ (g k) = χ' (g k)) : χ = χ' := MonoidHom.ext fun x => by
  rw [st_val L g hg χ n (character_eq_one_of_pow_dvd_coord h c) x _ fun k => st_appr _ n, st_val L g hg χ' n (character_eq_one_of_pow_dvd_coord h c') x _ fun k => st_appr _ n]
  simp only [e]
theorem st_fin {R : Type} [CommRing R] [IsDomain R] {L' : ProfiniteLayer W} {i : L'.O →ₜ* L.O} {n : ℕ} (h : L.IsKernelModPrimePow L' i n) : {χ : L.O →* R | ∀ x, χ (i x) = 1}.Finite := by
  classical
  choose g hg using fun k => L.onto (ofAdd (Pi.single k 1))
  refine Set.Finite.of_injOn (f := fun χ k => χ (g k)) (t := Set.pi Set.univ fun _ => (Polynomial.nthRootsFinset (p ^ n) (1 : R) : Set R)) (fun χ c k _ => ?_)
    (fun χ c χ' c' e => st_ext h hg c c' (congrFun e)) (Set.Finite.pi fun _ => Finset.finite_toSet _)
  exact (Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos n) 1).2 (st_pow h c _)
theorem st_mono {N N' : Subgroup E} (h : N' ≤ N) (s : L.SpansForSomeCharacter N') : L.SpansForSomeCharacter N := by
  obtain ⟨ψ, a, b, s⟩ := s
  refine ⟨ψ, a, b, fun f u v => ?_⟩
  obtain ⟨c, hc⟩ := s f u v
  refine ⟨c.mapDomain (Subgroup.inclusion h), fun z m => ?_⟩
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  exact hc z m
end
theorem mem_cocycleSpan_id_iff₂ {O K : Type} [Group O] [TopologicalSpace O] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] (ψ : O →* K) (z : O → K) : z ∈ CocycleSpan ψ (RingHom.id K) ↔ IsContinuousCocycle₃ ψ z := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨z, h, rfl⟩⟩
  induction h using Submodule.span_induction with
  | mem w h => obtain ⟨z, h, rfl⟩ := h; exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add a b _ _ u v => exact ⟨u.1.add v.1, fun x y => by simp only [Pi.add_apply, u.2, v.2]; ring⟩
  | smul c a _ u => exact ⟨continuous_const.mul u.1, fun x y => by simp only [Pi.smul_apply, smul_eq_mul, u.2]; ring⟩
theorem st_vec {A K : Type} [CommRing A] [Field K] (φ : A →+* K) {g : ℕ} (x : Fin (g + 2) ⊕ Fin (g + 2) → A) (hx : ∀ s, φ (x s) = 0 → x s = 0) :
    ∃ v, mu x v = 0 ∧ ∀ t : K, ¬ ∀ s, φ (v s) = t * φ (x s) := by
  classical
  by_cases c : ∃ s, x (.inl s) = 0 ∧ x (.inr s) = 0
  · obtain ⟨s, a, b⟩ := c
    refine ⟨Pi.single (.inl s) 1, Finset.sum_eq_zero fun k _ => ?_, fun t e => by simpa [a] using e (.inl s)⟩
    by_cases k = s <;> simp [*]
  refine ⟨fun s => if Sum.elim id id s = 0 then x s else 0, Finset.sum_eq_zero fun k _ => ?_, fun t e => ?_⟩
  · by_cases k = 0 <;> simp [mul_comm, *]
  by_cases t0 : t = 0
  · exact c ⟨0, hx _ (by simpa [t0] using e (.inl 0)), hx _ (by simpa [t0] using e (.inr 0))⟩
  · exact c ⟨1, hx _ (by simpa [t0] using e (.inl 1)), hx _ (by simpa [t0] using e (.inr 1))⟩
theorem st_m (zv : CocyclesFromValues) {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (hp : p ≠ 2) (ax : W.Ax) (L : ProfiniteLayer W) {o : Subring (PadicAlgCl p)} (ho : IsIntegersOfFiniteExtension o)
    (χ : L.O →* o) (c : L.IsFiniteOrderMovingCharacter χ) : ∃ m, IsContinuousCocycle₃ χ m ∧ (↑) ∘ m ∉ CoboundarySpan (up χ) (RingHom.id _) := by
  have ct : Continuous (cs χ) := ((st_lc L c).comp C).continuous
  obtain ⟨v, a, b⟩ := st_vec (o.subtype.comp constantCoeff) (cs χ ∘ L.z - 1) fun s e => by
    have : χ (L.z s) - 1 = 0 := Subtype.ext (by simpa using e)
    simpa using congrArg (C (σ := Fin L.d)) this
  obtain ⟨z, hz, rfl⟩ := ((zv p E W hp ax L o _ (cs χ) (cs χ) ho ct ct).1 v).1 a
  refine ⟨constantCoeff ∘ z, ⟨(WithPiTopology.continuous_constantCoeff _).comp hz.1, fun x y => by simp [hz.2]⟩, fun h => ?_⟩
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 h
  exact b t fun s => by simpa using (congrFun e (L.z s)).symm
theorem st_p1 (fe : UniversalCharacterExists) (nl : NextLayerExists) (sh : RestrictionToNextLayer) {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (hp : p ≠ 2) (ax : W.Ax) {L L' : ProfiniteLayer W}
    {i : L'.O →ₜ* L.O} {n : ℕ} (h : L.IsKernelModPrimePow L' i n) (p4 : ∀ ψ, L.IsFiniteOrderMovingCharacter ψ → L.P1 ψ) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ n)) : L'.P1 1 := by
  intro x q z α hq _ hz nz e
  have ik := ((nl p E W hp ax L).2 L' i h.1).1
  have b0 : ∀ w, w ∈ CoboundarySpan (1 : L'.O →* PadicAlgCl p) (RingHom.id _) ↔ w = 0 := fun w => by
    simp [CoboundarySpan, ← Pi.zero_def]
  let D := (st_fin (R := PadicAlgCl p) h).toFinset
  have hD : ∀ χ, χ ∈ D ↔ ∀ x, χ (i x) = 1 := fun χ => Set.Finite.mem_toFinset _
  obtain ⟨s1, s2⟩ := sh p E W hp ax L L' i n _ _ 1 (RingHom.id (PadicAlgCl p)) D ζ h continuous_const (fun _ _ e => e) hζ hD
  simp only [MonoidHom.one_comp, mul_one, b0, mem_cocycleSpan_id_iff₂] at s1 s2
  rw [b0] at nz e
  obtain ⟨y, hy, e1⟩ := s1 z hz
  obtain ⟨k, k0, hk⟩ : ∃ k, 0 < k ∧ ∀ χ : D, χ.1 ∘ L.κ (x ^ k) = χ.1 := by
    obtain ⟨a, b, ab, e⟩ := (Set.finite_univ (α := D → D)).exists_lt_map_eq_of_forall_mem (hf := fun _ => Set.mem_univ _) (f := fun (k : ℕ) χ => ⟨χ.1.comp (L.κ (x ^ k)).toMonoidHom, (hD _).2 fun w => by
      simpa [← ik, -map_pow] using (hD _).1 χ.2 _⟩)
    refine ⟨b - a, by omega, fun χ => funext fun w => ?_⟩
    have := DFunLike.congr_fun (congrArg Subtype.val (congrFun e χ)) (L.κ (x ^ a)⁻¹ w)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, ← pow_sub _ ab.le] at this
    exact this.symm
  have zk : ∀ k w, z (L'.κ (x ^ k) w) = α ^ k * z w := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro w; rw [pow_succ, map_mul, MulAut.mul_apply, ih, show z (L'.κ x w) = α * z w from sub_eq_zero.1 (congrFun e w)]; ring
  have := s2 (fun χ => y χ ∘ L.κ (x ^ k) - α ^ k • y χ) (fun χ => (mem_cocycleSpan_id_iff₂ _ _).1 (sub_mem ((mem_cocycleSpan_id_iff₂ _ _).2 ⟨(hy χ).1.comp
    ((fe p E W hp ax L).1.comp (Continuous.prodMk_right (x ^ k))), fun u w => by
      simp only [Function.comp, map_mul, (hy χ).2, show χ.1 (L.κ (x ^ k) u) = χ.1 u from congrFun (hk χ) u]⟩) (Submodule.smul_mem _ _ ((mem_cocycleSpan_id_iff₂ _ _).2 (hy χ))))) (funext fun w => by
    have := zk k w
    rw [sub_eq_zero.1 e1] at this
    simpa [Finset.mul_sum, ik, sub_eq_zero, -map_pow] using this)
  obtain ⟨χ, c⟩ : ∃ χ, y χ ∉ CoboundarySpan χ.1 (RingHom.id _) := not_forall.1 fun c => nz (by
    rw [sub_eq_zero.1 e1]
    refine Finset.sum_eq_zero fun χ _ => funext fun w => ?_
    obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (c χ)
    simp [← e, (hD _).1 χ.2])
  obtain ⟨q1, -, -, qk⟩ := ax.2.2.2.2.2.2.2.2.1 x q hq
  have := p4 χ.1 ⟨n, character_eq_one_of_pow_dvd_coord h ((hD _).1 χ.2)⟩ _ _ _ _ (qk k k0) (hk χ) (hy χ) c (this χ)
  rw [map_pow, norm_pow, ← pow_mul, mul_comm, pow_mul] at this
  exact (pow_left_inj₀ (by positivity) (by linarith) k0.ne').1 this
theorem st_of (r0 : R0) (ev : SubstitutionsAndPoints) (dn : TorsionPointsDense) (fe : UniversalCharacterExists) (zv : CocyclesFromValues) (sg : SpansForUniversalCharacter) (hs : HS) (si : CommutatorSpansCohomology) (p4 : P4) (nl : NextLayerExists) (sh : RestrictionToNextLayer) (ns : ExtensionSplittingStatement) (s5 : S5) : ST := by
  intro p _ E _ _ _ W hp ax L T bg hi
  classical
  have pp : p.Prime := Fact.out
  have c1 : ∀ {R : Type} [CommMonoid R], L.IsFiniteOrderMovingCharacter (1 : L.O →* R) := ⟨0, fun _ _ => rfl⟩
  have sk := fun ψ (c : L.IsFiniteOrderMovingCharacter ψ) => (hs p E W hp ax L ψ (st_lc L c)).2.1 T bg
  obtain ⟨N, hN⟩ := bg.1
  obtain ⟨N₀, m0, -, f0⟩ := sk 1 c1 N hN
  obtain ⟨n0, m1, -⟩ := bg.2 N₀ m0
  have f1 : L.FixesCocycles (⁅N₀, N₀⁆ ⊔ Subgroup.closure ((· ^ p) '' N₀)).topologicalClosure 1 := fun u hu => f0 u (Subgroup.topologicalClosure_minimal _ (sup_le
    (Subgroup.commutator_le.2 fun a ha b hb => mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb))
    ((Subgroup.closure_le _).2 (by rintro _ ⟨a, ha, rfl⟩; exact pow_mem ha p))) n0.2.1 hu)
  obtain ⟨o₀, ho₀⟩ := r0.1 p
  obtain ⟨Φ₀⟩ := (fe p E W hp ax L).2 o₀ ho₀
  obtain ⟨-, f, fn, hf⟩ := sg p E W hp ax L o₀ Φ₀ _ 1 f1 (hi.2 _ m1 f1) c1
  obtain ⟨n, n1, -, gen⟩ := dn p o₀ _ ho₀ f fn
  obtain ⟨L', i, h⟩ := (nl p E W hp ax L).1 n
  obtain ⟨-, -, l3, l4⟩ := (nl p E W hp ax L).2 L' i h.1
  have : NeZero ((p ^ n : ℕ) : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 (pow_pos pp.pos n).ne'⟩
  have : NeZero (p ^ n) := ⟨(pow_pos pp.pos n).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
  refine ⟨n, n1, L', i, h, st_p1 fe nl sh hp ax h (p4 p E W hp ax L T bg hi) hζ, fun N hN fx => ?_⟩
  obtain ⟨o, -, ho, _, hz⟩ := (r0.2 p o₀ 0 ho₀).2.2.2.2 {ζ}
  have zo : ζ ∈ o := (hz ζ (Finset.mem_singleton_self _)).2 ((pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_pos pp.pos n).ne').1 (by rw [← norm_pow, hζ.pow_eq_one, norm_one]))
  obtain ⟨Φ⟩ := (fe p E W hp ax L).2 o ho
  have sh' : ∀ S : Finset (L.O →* o), (∀ χ ∈ S, L.IsFiniteOrderMovingCharacter (up χ)) → ∃ N' ∈ T, N' ≤ N ∧ ∀ χ ∈ S, L.FixesCocycles N' (up χ) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨N, hN, le_rfl, by simp⟩
    | insert χ S _ ih =>
      intro c
      obtain ⟨N', a, b, d⟩ := ih fun χ m => c χ (Finset.mem_insert_of_mem m)
      obtain ⟨N'', a', b', d'⟩ := sk _ (c χ (Finset.mem_insert_self _ _)) N' a
      exact ⟨N'', a', b'.trans b, fun χ' m => (Finset.mem_insert.1 m).elim (fun e => e ▸ d') fun m u hu => d χ' m u (b' hu)⟩
  let D := ((st_fin (R := o) h).subset (t := {χ | (∀ x, χ (i x) = 1) ∧ χ ≠ 1 ∧ L.OpenPartsSpanAt N₀ (up χ)}) fun _ m => m.1).toFinset
  have hD : ∀ χ, χ ∈ D ↔ (∀ x, χ (i x) = 1) ∧ χ ≠ 1 ∧ L.OpenPartsSpanAt N₀ (up χ) := fun χ => Set.Finite.mem_toFinset _
  have ui : ∀ χ ∈ D, ∀ x, up χ (i x) = 1 := fun χ m x => by simp [((hD χ).1 m).1]
  obtain ⟨N', hN', le, fx'⟩ := sh' D fun χ m => ⟨n, character_eq_one_of_pow_dvd_coord h (ui χ m)⟩
  have fx1 : L'.FixesCocycles N' 1 := fun u hu => fx u (le hu)
  have ok : L.StandingHypotheses₄ N' := ⟨hi.1, (bg.2 N' hN').1, l3 _ fx1, hi.2 _ hN' (l3 _ fx1)⟩
  choose! m hm using st_m zv hp ax L ho
  refine st_mono le (s5 p E W hp ax L o Φ L' i n N' ⟨ζ, zo⟩ D m h ok fx1 (IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ) (fun χ mχ => ?_) fun χ c => ?_)
  · obtain ⟨a, b, d⟩ := (hD χ).1 mχ
    have c : L.IsFiniteOrderMovingCharacter χ := ⟨n, character_eq_one_of_pow_dvd_coord h a⟩
    refine ⟨a, b, fx' χ mχ, (hm χ c).1, fun x hx => Subtype.ext ?_, fun χ' c' s => (hm χ c).2 (ns p E W hp ax L o Φ N' N₀ χ χ' _ ok (fx' χ mχ) n0 f0 c c' b d (hm χ c).1 s)⟩
    exact l4 N₀ (up χ) n0.1 f0 ⟨n, character_eq_one_of_pow_dvd_coord h (ui χ mχ)⟩ (fun e => b (MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun e x))) d (ui χ mχ) (Subtype.val ∘ m χ)
      ⟨continuous_subtype_val.comp (hm χ c).1.1, fun x y => congrArg Subtype.val ((hm χ c).1.2 x y)⟩ x hx
  choose g hg using fun k => L.onto (ofAdd (Pi.single k 1))
  suffices ∃ χ' ∈ Submonoid.closure (D : Set (L.O →* o)), (∀ x, χ' (i x) = 1) ∧ (fun k => (χ' (g k)).1) = fun k => (χ (g k)).1 by
    obtain ⟨χ', a, b, e⟩ := this
    exact st_ext h hg b c (fun k => Subtype.ext (congrFun e k)) ▸ a
  have := gen (fun k => (χ (g k)).1) (funext fun k => congrArg Subtype.val (st_pow h c (g k)))
  generalize (fun k => (χ (g k)).1) = ξ at this
  induction this using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, fun _ => rfl, rfl⟩
  | mul _ _ _ _ u v =>
    obtain ⟨χ₁, a, b, rfl⟩ := u
    obtain ⟨χ₂, a', b', rfl⟩ := v
    exact ⟨χ₁ * χ₂, mul_mem a a', fun x => by simp [b, b'], rfl⟩
  | mem ξ hξ =>
    obtain ⟨e, a, ta, af, e'⟩ := hξ
    obtain ⟨⟨n', c⟩, b, s⟩ := hf a ta af _ rfl
    generalize hψ : a.toMonoidHom.comp (cs 1 * Φ₀.θ) = ψ at c b s
    have gv : ∀ k, ψ (g k) = ξ k := fun k => by simp [← hψ, ← e', (Φ₀.val _).2 k (hg k)]
    have ti : ∀ x, ψ (i x) = 1 := fun x => by
      choose t ht using (h.2 (i x)).1 ⟨x, rfl⟩
      rw [st_val L g hg ψ n' c _ (fun k => p ^ n * (t k).appr n') fun k => by
        rw [ht, Nat.cast_mul, Nat.cast_pow, ← mul_sub]; exact (st_appr _ _).mul_left _]
      exact Finset.prod_eq_one fun k _ => by rw [pow_mul, gv, show ξ k ^ p ^ n = 1 from congrFun e k, one_pow]
    let χ' : L.O →* o := ψ.codRestrict o fun x => by
      obtain ⟨k, -, e⟩ := hζ.eq_pow_of_pow_eq_one (st_pow h ti x)
      exact e ▸ pow_mem zo k
    have t' : ∀ x, χ' (i x) = 1 := fun x => Subtype.ext (ti x)
    exact ⟨χ', Submonoid.subset_closure ((hD χ').2 ⟨t', fun e => b (MonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun e x)),
      si p E W hp ax L N₀ ψ n0 f0 ⟨n', c⟩ s⟩), t', funext gv⟩
end ProPGrothendieck.MarkedExtensions₂.B
