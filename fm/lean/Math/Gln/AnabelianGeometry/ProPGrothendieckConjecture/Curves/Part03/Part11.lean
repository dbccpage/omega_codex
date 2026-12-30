import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open scoped Classical
private theorem exists_additive_transfer_of_normal {R G : Type} [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (o : (N : Set G) ∈ nhds 1) {φ : G → R} (a : ∀ x ∈ N, ∀ y ∈ N, φ (x * y) = φ x + φ y) (c : Tendsto φ (nhds 1) (nhds 0)) :
    ∃ m : G → R, Continuous m ∧ (∀ x y, m (x * y) = m x + m y) ∧ ∀ u ∈ N, m u = ∑ q : G ⧸ N, φ (q.out⁻¹ * u * q.out) := by
  let m : G → R := fun g => ∑ q : G ⧸ N, φ (((g : G ⧸ N) * q).out⁻¹ * g * q.out)
  have k : ∀ (g : G) (q : G ⧸ N), ((g : G ⧸ N) * q).out⁻¹ * g * q.out ∈ N := fun g q => by
    rw [mul_assoc, ← QuotientGroup.eq]; simp
  have ad : ∀ x y, m (x * y) = m x + m y := fun x y => by
    simp only [m]
    rw [← Equiv.sum_comp (Equiv.mulLeft (y : G ⧸ N)) fun q => φ (((x : G ⧸ N) * q).out⁻¹ * x * q.out), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Equiv.coe_mulLeft, ← a _ (k _ _) _ (k _ _)]
    simp [mul_assoc]
  have e : ∀ u ∈ N, m u = ∑ q : G ⧸ N, φ (q.out⁻¹ * u * q.out) := fun u h => by
    simp only [m, (QuotientGroup.eq_one_iff u).2 h, one_mul]
  refine ⟨m, ?_, ad, e⟩
  let ψ : G →* Multiplicative R := .mk' (fun x => .ofAdd (m x)) ad
  refine continuous_toAdd.comp (continuous_of_tendsto_nhds_one ψ ?_)
  show Tendsto m (nhds 1) (nhds 0)
  refine Tendsto.congr' (mem_of_superset o fun u h => (e u h).symm) ?_
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (G ⧸ N)))]
  refine tendsto_finsetSum _ fun q _ => c.comp ?_
  exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
private theorem continuous_and_map_mul_of_cocycle {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {c} (h : c ∈ ContinuousTwistedCocycles ψ) :
    Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add a b _ _ ha hb => exact ⟨ha.1.add hb.1, fun u v => by simp only [Pi.add_apply, ha.2, hb.2]; ring⟩
  | smul r a _ ha => exact ⟨continuous_const.mul ha.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, ha.2]; ring⟩
private theorem l2_near {A Q : Type} [Group A] [TopologicalSpace A] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (ρ : A →* MulAut Q)
    (c : Continuous fun z : A × Q => ρ z.1 z.2) {W : Subgroup Q} (o : IsOpen (W : Set Q)) : ∀ᶠ a in 𝓝 1, ∀ y, y⁻¹ * ρ a y ∈ W := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : A)) (P := fun a y => y⁻¹ * ρ a y ∈ W) fun y _ =>
    (o.preimage (continuous_snd.inv.mul c)).mem_nhds (by simp)
  exact this.mono fun a h y => h y trivial
private theorem l2_ker {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {t : Y.Q →* Y.Q} (h : IsRetractionOfRank Y.g t) : ∃ x, t x = 1 ∧ x ≠ 1 := by
  by_contra! n
  obtain ⟨-, r, z, e⟩ := h
  have i : Function.Injective t := (injective_iff_map_eq_one t).2 n
  have d : ∀ y, y ∈ closure (Subgroup.closure (Set.range z) : Set Y.Q) := fun y => e ▸ ⟨y, i (r y)⟩
  have pg : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have rl : ∀ α β : Fin Y.g → Multiplicative (ZMod p), rel α β = 1 := fun α β => by simp [rel]
  choose f f1 f2 using fun w : (Fin Y.g → Multiplicative (ZMod p)) × (Fin Y.g → Multiplicative (ZMod p)) => (Y.sf.2.2 _ pg w.1 w.2 (rl _ _)).exists
  have j : Function.Injective fun w => f w ∘ z := fun w w' q => by
    have : f w = f w' := MonoidHom.ext fun y => by
      have cl : IsClosed {y | f w y = f w' y} := ⟨((f1 w).prodMk (f1 w')) {u | u.1 ≠ u.2}⟩
      refine closure_minimal (fun u hu => ?_) cl (d y)
      exact MonoidHom.eqOn_closure (s := Set.range z) (by rintro _ ⟨i, rfl⟩; exact congrFun q i) hu
    exact Prod.ext (by rw [← (f2 w).1, ← (f2 w').1, this]) (by rw [← (f2 w).2, ← (f2 w').2, this])
  have := Fintype.card_le_of_injective _ j
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card, Fintype.card_fin] at this
  have g := Y.sf.1
  have := Nat.one_lt_pow (n := Y.g) (by omega) (Fact.out : p.Prime).one_lt
  nlinarith
private theorem l2_core {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (O S W : Subgroup Q) [nO : O.Normal] [nW : W.Normal] [W.FiniteIndex]
    (o : IsOpen (O : Set Q)) (wS : W ≤ S) (wO : W ≤ O) (ψ : O →* ℂ_[p]) (hS : ∀ y : O, y.1 ∈ S → ψ y = 1) (x : O) (x1 : ψ x ≠ 1)
    (hx : ∀ s ∈ S, s ∉ O → ψ (MulAut.conjNormal s x) = 1) (k k' : MulAut Q) (hk : ∀ y, y⁻¹ * k y ∈ W) (hk' : ∀ y, y⁻¹ * k' y ∈ W)
    (E : ActAlikeAlong (p := p) S 1 k k') : ActAlikeAlong O ψ k k' := by
  intro c hc
  obtain ⟨cc, cm⟩ := continuous_and_map_mul_of_cocycle hc
  have c1 : c 1 = 0 := by simpa using cm 1 1
  have cj : ∀ u w : O, ψ w = 1 → c (u * w * u⁻¹) = ψ u * c w := fun u w h => by
    have := cm u u⁻¹
    rw [mul_inv_cancel, c1] at this
    rw [cm, cm, map_mul, h]; linear_combination -this
  let φ : S → ℂ_[p] := fun y => if h : y.1 ∈ O then c ⟨y, h⟩ else 0
  have fe : ∀ (y : S) (z : O), y.1 = z → φ y = c z := fun y z h => by
    have m : y.1 ∈ O := h ▸ z.2
    simp only [φ, dif_pos m]; congr 1; exact Subtype.ext h
  have : O.FiniteIndex := Subgroup.finiteIndex_of_le wO
  let N := O.subgroupOf S
  have : Fintype (S ⧸ N) := Fintype.ofFinite _
  have oN : IsOpen (N : Set S) := o.preimage continuous_subtype_val
  obtain ⟨m, mc, ma, me⟩ := exists_additive_transfer_of_normal N (oN.mem_nhds N.one_mem) (φ := φ) (fun a ha b hb => by
      rw [fe _ (⟨a, ha⟩ * ⟨b, hb⟩) rfl, fe a ⟨a, ha⟩ rfl, fe b ⟨b, hb⟩ rfl, cm, hS _ a.2, one_mul]) (by
      rw [← c1, ← fe 1 1 rfl]
      refine (ContinuousOn.continuousAt ?_ (oN.mem_nhds N.one_mem)).tendsto
      rw [continuousOn_iff_continuous_domRestrict]
      refine (cc.comp (f := fun y : (N : Set S) => (⟨y.1.1, y.2⟩ : O)) (by fun_prop)).congr fun y => (fe _ _ rfl).symm)
  have key : ∀ e w : O, (x⁻¹ * e).1 ∈ W → w.1 ∈ W → ∀ a b : S, a.1 = e * w * e.1⁻¹ → b.1 = w → m a - m b = (ψ x - 1) * c w := fun e w he hw a b ea eb => by
    have s1 : ∀ (s : Q) (u : O), u.1 ∈ W → ψ (MulAut.conjNormal s u) = 1 := fun s u h => hS _ (wS (nW.conj_mem _ h s))
    rw [me a (show a.1 ∈ O from ea ▸ (e * w * e⁻¹).2), me b (show b.1 ∈ O from eb ▸ w.2), ← Finset.sum_sub_distrib]
    have s2 : ∀ s : S, φ (s⁻¹ * a * s) - φ (s⁻¹ * b * s) = (ψ (MulAut.conjNormal s.1⁻¹ x) - 1) * c (MulAut.conjNormal s.1⁻¹ w) := fun s => by
      rw [fe _ (MulAut.conjNormal s.1⁻¹ (e * w * e⁻¹)) (by simp [ea, mul_assoc]), fe _ (MulAut.conjNormal s.1⁻¹ w) (by simp [eb]), map_mul, map_mul, map_inv _ e, cj _ _ (s1 _ _ hw),
        show e = x * (x⁻¹ * e) by simp, map_mul, map_mul, s1 _ _ he]
      ring
    simp only [s2]
    rw [Finset.sum_eq_single 1]
    · have h1 : ((1 : S ⧸ N).out.1)⁻¹ ∈ O := inv_mem (show (1 : S ⧸ N).out ∈ N by rw [← QuotientGroup.eq_one_iff]; simp)
      have h2 : ∀ u : O, MulAut.conjNormal ((1 : S ⧸ N).out.1)⁻¹ u = ⟨_, h1⟩ * u * ⟨_, h1⟩⁻¹ := fun u => rfl
      have h3 : ψ ⟨_, h1⟩ = 1 := hS _ (inv_mem (1 : S ⧸ N).out.2)
      rw [h2, h2, cj _ _ (hS _ (wS hw)), h3, map_mul, map_mul, h3, hS ⟨_, h1⟩⁻¹ (inv_mem (inv_mem (1 : S ⧸ N).out.2))]
      ring
    · intro q _ n
      rw [hx _ (inv_mem q.out.2), sub_self, zero_mul]
      intro h
      exact n (by rw [← q.out_eq, QuotientGroup.eq_one_iff]; exact inv_mem_iff.1 h)
    · simp
  have kW : ∀ k : MulAut Q, (∀ y, y⁻¹ * k y ∈ W) → ∀ T : Subgroup Q, W ≤ T → ∀ y ∈ T, k y ∈ T := fun k h T l y m => by simpa using mul_mem m (l (h y))
  have mz : m ∈ ContinuousTwistedCocycles (1 : S →* ℂ_[p]) := Submodule.subset_span ⟨mc, by simpa using ma⟩
  have e1 : ∀ y (h : y ∈ W), m ⟨k y, kW k hk S wS y (wS h)⟩ = m ⟨k' y, kW k' hk' S wS y (wS h)⟩ := fun y h => E m mz ⟨y, wS h⟩ _ _ rfl rfl rfl
  have e2 : ∀ y ∈ W, ∀ z z' : O, z = k y → z' = k' y → c z = c z' := fun y h z z' a a' => by
    have b := key ⟨k x, kW k hk O wO _ x.2⟩ z (hk x) (a ▸ kW k hk W le_rfl y h) ⟨_, kW k hk S wS _ (wS (nW.conj_mem y h x))⟩ ⟨_, kW k hk S wS y (wS h)⟩ (by simp [a]) a.symm
    have b' := key ⟨k' x, kW k' hk' O wO _ x.2⟩ z' (hk' x) (a' ▸ kW k' hk' W le_rfl y h) ⟨_, kW k' hk' S wS _ (wS (nW.conj_mem y h x))⟩ ⟨_, kW k' hk' S wS y (wS h)⟩ (by simp [a']) a'.symm
    rw [e1 _ h, e1 _ (nW.conj_mem y h x), b'] at b
    exact (mul_left_cancel₀ (sub_ne_zero.2 x1) b).symm
  have pw : ∀ z : O, ψ z = 1 → ∀ n : ℕ, c (z ^ n) = n * c z := fun z h n => by
    induction n with
    | zero => simp [c1]
    | succ n ih => rw [pow_succ', cm, ih, h]; push_cast; ring
  intro y z z' a a' z1
  have z2 : ψ z' = 1 := by
    have : ψ (z⁻¹ * z') = 1 := hS _ (wS (by simpa [a, a', mul_assoc] using mul_mem (inv_mem (hk y)) (hk' y)))
    rw [show z' = z * (z⁻¹ * z') by simp, map_mul, z1, this, one_mul]
  have := e2 _ (W.pow_index_mem y.1) (z ^ W.index) (z' ^ W.index) (by simp [a]) (by simp [a'])
  rw [pw _ z1, pw _ z2] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) this
private theorem l2_psi {p : ℕ} [Fact p.Prime] {V : Type} [Group V] (l : V →* Multiplicative ℤ_[p]) (m : ℕ) :
    ∃ (θ : ℂ_[p]) (ψ : V →* ℂ_[p]), IsPrimitiveRoot θ (p ^ m) ∧ (∀ y, ψ y = θ ^ (l y).toAdd.appr m) ∧ ∀ y, ψ y = 1 ↔ (p : ℤ_[p]) ^ m ∣ (l y).toAdd := by
  have pp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ pp.ne_zero⟩
  have : NeZero ((p ^ m : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨θ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
  have v : ∀ t : ℤ_[p], t.appr m = (PadicInt.toZModPow m t).val := fun t => (ZMod.val_natCast_of_lt (t.appr_lt m)).symm
  refine ⟨θ, ⟨⟨fun y => θ ^ (l y).toAdd.appr m, by simp [v]⟩, fun a b => ?_⟩, h, fun _ => rfl, fun y => ?_⟩
  · simp only [v, map_mul, toAdd_mul, map_add]
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h.pow_eq_one, pow_add]
  · show θ ^ _ = 1 ↔ _
    rw [h.pow_eq_one_iff_dvd, v, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
theorem l2_of : R1 → R2 → L2 := by
  intro r1 r2 p _ Y A D _ _ _ _ _ _ _ ρ ρ' i c c' _ _ _ t ht H U
  obtain ⟨x₀, t0, n0⟩ := l2_ker Y ht
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Y.Q) (U.isOpen.inter (isOpen_compl_singleton (x := x₀))) ⟨U.one_mem, n0.symm⟩
  let O : OpenNormalSubgroup Y.Q := ⟨N.toOpenSubgroup ⊓ N.toOpenSubgroup.comap t ht.1, Subgroup.normal_inf_normal N.toSubgroup (N.toSubgroup.comap t)⟩
  have nO : O.toSubgroup.Normal := O.isNormal'
  have nW : ∀ W : OpenNormalSubgroup Y.Q, W.toSubgroup.Normal := fun W => W.isNormal'
  have s1 : ∀ y ∈ O, t y ∈ O := fun y h => ⟨h.2, show t (t y) ∈ N by rw [ht.2.1 y]; exact h.2⟩
  have s2 : ¬ t.ker ≤ O := fun h => (hN (h t0).1).2 rfl
  obtain ⟨l₀, ⟨x, x0, hx⟩, c0⟩ := r1 p Y t O ht s1 s2
  refine ⟨O.toOpenSubgroup, fun y h => (hN h.1).1, l₀, 1, c0, fun l cl e => (eventually_ge_atTop 1).mono fun m m1 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hl : ∀ f ∈ t.range, (p : ℤ_[p]) ∣ (l (MulAut.conjNormal f x)).toAdd ↔ f ∉ O.toSubgroup := fun f h => by
    rw [← hx f h]; exact dvd_iff_dvd_of_dvd_sub (by simpa using e _)
  obtain ⟨S, S1, S2, S3⟩ := r2 p Y t O ht s1 s2 l (n + 1) ⟨x, x0, hl⟩ cl
  obtain ⟨θ, ψ, h1, h2, h3⟩ := l2_psi l (n + 1)
  refine ⟨θ, ψ, h1, h2, ?_⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Y.Q) (S.isOpen.inter O.isOpen) ⟨S.one_mem, O.one_mem⟩
  have : W.toSubgroup.FiniteIndex := W.toSubgroup.finiteIndex_of_finite_quotient
  have q : ∀ f ∈ t.range, ψ (MulAut.conjNormal f (x ^ p ^ n)) = 1 ↔ f ∉ O.toSubgroup := fun f h => by
    rw [h3, ← hl f h, map_pow, map_pow, toAdd_pow, nsmul_eq_mul, pow_succ, Nat.cast_pow, mul_dvd_mul_iff_left (pow_ne_zero _ (NeZero.ne _))]
  filter_upwards [H S S1, l2_near ρ c W.isOpen, l2_near ρ' c' W.isOpen] with a E k k'
  refine l2_core O.toSubgroup S.toSubgroup W.toSubgroup O.isOpen (fun y h => (hW h).1) (fun y h => (hW h).2) ψ (fun y h => (h3 y).2 (S3 y h)) (x ^ p ^ n)
    (fun h => (q 1 (one_mem _)).1 (by simpa using h) (one_mem _)) (fun s hs ns => ?_) _ _ k k' E
  have := S2 hs
  rw [← SetLike.mem_coe, Subgroup.normal_mul] at this
  obtain ⟨u, hu, f, hf, rfl⟩ := this
  have b := (q f hf).2 fun h => ns (mul_mem hu h)
  have : MulAut.conjNormal (u * f) (x ^ p ^ n) = ⟨u, hu⟩ * MulAut.conjNormal f (x ^ p ^ n) * ⟨u, hu⟩⁻¹ := by rw [map_mul]; rfl
  show ψ (MulAut.conjNormal (u * f) _) = 1
  rw [this, map_mul, map_mul, b, mul_one, ← map_mul]; simp
end ProPGrothendieck.CurveTowers
