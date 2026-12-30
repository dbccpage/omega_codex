import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.TwoCusps.Part01

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Classical
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F Y : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)
theorem leading_term_eq_leftNormedBracket (h2 : Λ.J2) (K : Subgroup P) (c : A.c 1 ∈ K) (w : Y → P) (hw : ∀ y, w y ∈ K) (j : ℕ) (t : Fin (j + 1) → Y) : ∃ f ∈ Λ.H (j + 1) ⊓ K,
    ∀ k (Φ : List Y → ℤ_[p]) (φ : LocallyConstant _ (ZMod (p ^ k))), (∀ s, φ (A.φ ∘ w ∘ s) = PadicInt.toZModPow k (Φ (List.ofFn s))) → Λ.pr (j + 1) f k φ = PadicInt.toZModPow k (wordLinearForm Φ (leftNormedBracketTuple t)) := by
  have T : ∀ {i k} (x : F) (φ : LocallyConstant (Fin i → F) (ZMod (p ^ k))), IsScaledPullback 1 (x • ·) φ (gsT 1 _ (continuous_const_smul x) φ) := fun _ _ _ => rfl
  have cj : ∀ {a b}, a ∈ K → b ∈ K → a * b * a⁻¹ ∈ K := fun a b => mul_mem (mul_mem a b) (inv_mem a)
  induction j with
  | zero =>
    have c1 : A.c 1 ∈ Λ.H 1 := Λ.one.ge (map_lastCusp_eq_one A 1)
    refine ⟨_, ⟨(Λ.no _).conj_mem _ c1 (w (t 0)), cj (hw _) c⟩, fun k Φ φ h => ?_⟩
    rw [filtration_pr_conj₂ Λ _ _ _ _ _ _ c1 (T _ _), Λ.pt, scaledTestFunction_apply, show A.φ (w (t 0)) • 1 = A.φ ∘ w ∘ t from funext fun i => by simp [Fin.eq_zero i], h, ← wordLinearForm_prod_map Φ]
    simp [leftNormedBracketTuple]
  | succ j ih =>
    obtain ⟨f, hf, h1⟩ := ih (Fin.init t)
    have qK := hw (t (Fin.last _))
    generalize hq : w (t (Fin.last _)) = q at qK
    have m1 := (Λ.no _).conj_mem _ hf.1 q⁻¹
    have m2 : q⁻¹ * f * q⁻¹⁻¹ * A.c 1 * (q⁻¹ * f * q⁻¹⁻¹)⁻¹ * (A.c 1)⁻¹ ∈ Λ.H (j + 2) := by
      have := inv_mem (Λ.comm _ _ (map_lastCusp_eq_one A 1) _ m1)
      simpa [mul_assoc] using this
    refine ⟨_, ⟨(Λ.no _).conj_mem _ m2 q, cj qK (mul_mem (cj (cj (inv_mem qK) hf.2) c) (inv_mem c))⟩, fun k Φ φ h => ?_⟩
    let φ' := gsT 1 _ (continuous_const_smul (A.φ q)) φ
    rw [filtration_pr_conj₂ Λ _ _ _ _ _ _ m2 (T _ _), h2 j _ m1 1 k φ' (φ'.comap ⟨fun t => Fin.snoc t 1, by fun_prop⟩ - φ'.comap ⟨fun t => Fin.cons 1 t, by fun_prop⟩) fun _ => rfl,
      filtration_pr_conj₂ Λ _ _ _ _ _ _ hf.1 (T _ _), map_one, one_mul, leftNormedBracketTuple_succ, wordLinearForm_commutator_generator]
    refine h1 _ _ _ fun s => ?_
    change _ * (_ * φ _ - _ * φ _) = _
    simp only [map_one, one_mul, map_sub]
    refine congrArg₂ (· - ·) ((congrArg φ (funext fun i => ?_)).trans ((h (Fin.snoc s (t (Fin.last _)))).trans ?_)) ((congrArg φ (funext fun i => ?_)).trans ((h (Fin.cons (t (Fin.last _)) s)).trans ?_))
    · exact Fin.lastCases (by simp [hq]) (fun i => by simp) i
    · rw [List.ofFn_succ_last]; simp
    · exact Fin.cases (by simp [hq]) (fun i => by simp) i
    · rw [List.ofFn_succ]; simp
theorem exists_mem_filtration_limit (re : ShuffleVanishingIsLieForm) (K : Subgroup P) (cl : IsClosed (K : Set P)) {i j : ℕ} (m : TestFunctionFunctional p (Fin (i + 1) → F)) (hm : IsPadicMeasure₂ m) (hp : KillsShuffles m)
    (R : ∀ k, LocallyConstant (Fin (i + 1) → F) (ZMod (p ^ k)) → LocallyConstant (Fin j → F) (ZMod (p ^ k)) → Prop)
    (H : ∀ (Y : Type) (π : F → Y), Function.Surjective π → ∀ t : Fin (i + 1) → Y, ∃ f ∈ Λ.H j ⊓ K, ∀ k (Φ : List Y → ℤ_[p]) φ ψ, R k φ ψ →
      (∀ s, φ s = PadicInt.toZModPow k (Φ (List.ofFn (π ∘ s)))) → Λ.pr j f k ψ = PadicInt.toZModPow k (wordLinearForm Φ (leftNormedBracketTuple t))) :
    ∃ f ∈ Λ.H j ⊓ K, ∀ k φ ψ, R k φ ψ → Λ.pr j f k ψ = m k φ := by
  by_contra! c
  obtain ⟨⟨N, Q⟩, hQ⟩ := ((Λ.cl j).inter cl).isCompact.elim_directed_cover (fun a : ℕ × DiscreteQuotient F => {f | ∃ k ≤ a.1, ∃ φ ψ, R k φ ψ ∧
      (∀ s t, a.2.proj ∘ s = a.2.proj ∘ t → φ s = φ t) ∧ Λ.pr j f k ψ ≠ m k φ})
    (fun a => isOpen_iff_mem_nhds.2 fun f ⟨k, hk, φ, ψ, a1, a2, a3⟩ => ((Λ.lc j k ψ).eventually_eq f).mono fun f' e => ⟨k, hk, φ, ψ, a1, a2, e ▸ a3⟩)
    (fun f hf => by
      obtain ⟨k, φ, ψ, a1, a2⟩ := c f hf
      obtain ⟨Q, hQ⟩ := gr_dir (K := {y : (Fin (i + 1) → F) × (Fin (i + 1) → F) | φ y.1 = φ y.2}ᶜ)
        (((φ.2.comp_continuous continuous_fst).prodMk (φ.2.comp_continuous continuous_snd)) {y | y.1 = y.2}).isClosed_compl.isCompact
        (fun Q : DiscreteQuotient F => {y | Q.proj ∘ y.1 ≠ Q.proj ∘ y.2}) (fun Q => isOpen_ne_fun (by have := Q.proj_continuous; fun_prop) (by have := Q.proj_continuous; fun_prop))
        (fun Q Q' l z hz e => hz (congrArg (DiscreteQuotient.ofLE l ∘ ·) e)) fun z hz => by
          by_contra! o
          exact hz (congrArg φ (funext fun i => DiscreteQuotient.eq_of_forall_proj_eq fun Q => congrFun (not_not.1 (o Q)) i))
      exact Set.mem_iUnion.2 ⟨(k, Q), k, le_rfl, φ, ψ, a1, fun s t e => not_not.1 fun o => hQ (a := (s, t)) o e, a2⟩)
    fun a b => ⟨(a.1 + b.1, a.2 ⊓ b.2), fun f ⟨k, hk, φ, ψ, a1, a2, a3⟩ => ⟨k, hk.trans (Nat.le_add_right _ _), φ, ψ, a1,
      fun s t e => a2 s t (congrArg (DiscreteQuotient.ofLE inf_le_left ∘ ·) e), a3⟩, fun f ⟨k, hk, φ, ψ, a1, a2, a3⟩ =>
      ⟨k, hk.trans (Nat.le_add_left _ _), φ, ψ, a1, fun s t e => a2 s t (congrArg (DiscreteQuotient.ofLE inf_le_right ∘ ·) e), a3⟩⟩
  have := Fintype.ofFinite Q
  have pc : ∀ Φ : (Fin (i + 1) → Q) → ℤ_[p], Continuous fun s : Fin (i + 1) → F => Φ (Q.proj ∘ s) := fun Φ =>
    continuous_of_discreteTopology.comp (by have := Q.proj_continuous; fun_prop)
  choose μ hμ using fun y => w0_int m hm _ (pc (Pi.single y 1))
  have ev : ∀ k Φ, m k (w0_red _ (pc Φ) k) = PadicInt.toZModPow k (∑ y, μ y * Φ y) := fun k Φ => by
    simp only [map_sum, map_mul, hμ]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun y _ => hm.2 k k (AddMonoidHom.mulRight (PadicInt.toZModPow k (Φ y))) (w0_red _ (pc (Pi.single y 1)) k)
      (w0_red _ (pc fun s => (Pi.single y 1 : _ → ℤ_[p]) s * Φ y) k) fun t => map_mul (PadicInt.toZModPow k) _ _)
    rw [← Mz_map_sum hm]
    congr 1
    ext t
    refine Eq.trans ?_ (map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) t) _ _).symm
    change PadicInt.toZModPow k _ = ∑ y, PadicInt.toZModPow k _
    simp [← map_sum, Pi.single_apply]
  have key := Submodule.span_induction (p := fun a _ => ∃ f ∈ Λ.H j ⊓ K, ∀ k ≤ N, ∀ (Φ : List Q → ℤ_[p]) φ ψ, R k φ ψ →
      (∀ s, φ s = PadicInt.toZModPow k (Φ (List.ofFn (Q.proj ∘ s)))) → Λ.pr j f k ψ = PadicInt.toZModPow k (wordLinearForm Φ a))
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨f, hf, h⟩ := H Q _ Q.proj_surjective t
      exact ⟨f, hf, fun k _ => h k⟩)
    ⟨1, one_mem _, fun k _ Φ φ ψ _ _ => by rw [(Λ.ker j 1 (one_mem _)).1 (one_mem _), map_zero, map_zero]⟩
    (fun a b _ _ ⟨f, hf, h⟩ ⟨f', hf', h'⟩ => ⟨f * f', mul_mem hf hf', fun k hk Φ φ ψ a1 a2 => by
      rw [Λ.mul _ _ _ _ hf.1 _ hf'.1, h k hk Φ φ ψ a1 a2, h' k hk Φ φ ψ a1 a2, map_add, map_add]⟩)
    (fun r a _ ⟨f, hf, h⟩ => ⟨f ^ (PadicInt.toZModPow N r).val, pow_mem hf _, fun k hk Φ φ ψ a1 a2 => by
      have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      rw [map_smul, smul_eq_mul, map_mul, ← h k hk Φ φ ψ a1 a2, ← PadicInt.cast_toZModPow _ _ hk, ← ZMod.natCast_val]
      induction (PadicInt.toZModPow N r).val with
      | zero => rw [pow_zero f, (Λ.ker j 1 (one_mem _)).1 (one_mem _)]; simp
      | succ l ih => rw [pow_succ, Λ.mul _ _ _ _ (pow_mem hf.1 _) _ hf.1, ih]; push_cast; ring⟩)
    (re p Q i μ fun a a1 a2 Φ => padicInt_eq_zero_of_toZModPow _ fun k => (ev k _).symm.trans (hp a a1 a2 k (w0_red _ (pc Φ) k) _ fun t => map_sum (PadicInt.toZModPow k) _ _))
  obtain ⟨f, hf, h⟩ := key
  obtain ⟨k, hk, φ, ψ, a1, a2, a3⟩ := hQ hf
  choose s hs using Q.proj_surjective
  choose L hL using ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k)
  let Φ : List Q → ℤ_[p] := Function.extend List.ofFn (fun y => L (φ (s ∘ y))) 0
  have e : ∀ t, φ t = PadicInt.toZModPow k (Φ (List.ofFn (Q.proj ∘ t))) := fun t => by
    rw [show Φ _ = _ from List.ofFn_injective.extend_apply _ _ _, hL]
    exact a2 _ _ (funext fun i => (hs _).symm)
  refine a3 ((h k hk Φ φ ψ a1 e).trans ?_)
  rw [show φ = w0_red _ (pc fun y => Φ (List.ofFn y)) k from LocallyConstant.ext e, ev k fun y => Φ (List.ofFn y), map_sum (wordLinearForm Φ)]
  simp only [map_smul, smul_eq_mul, ← wordLinearForm_prod_map Φ, List.map_ofFn, Function.comp_def]
theorem twoCuspStatement_of_retraction (rt : CuspRetraction) : SU := by
  intro p _ g n P F _ _ _ _ _ _ A Λ x j1 j2 ij _ j f h a
  obtain ⟨r, r1, r2⟩ := rt p F _ (A.φ.comp x).continuous ij
  obtain ⟨t, ⟨b, c⟩, d⟩ := exists_mem_filtration_limit Λ RE_of (TwoCuspSubgroup A x) (Subgroup.isClosed_topologicalClosure _) _ (Λ.ms _ _ h) ((j1 j _ (Λ.ms _ _ h)).2 ⟨_, h, rfl⟩) (fun _ φ ψ => ∀ s, φ s = ψ (A.φ ∘ x ∘ r ∘ s)) fun Y π u t =>
    (leading_term_eq_leftNormedBracket Λ j2 _ (twoCuspsPower_x A x (ofAdd 1)).2 (x ∘ r ∘ Function.surjInv u) (fun _ => (twoCuspsPower_x A x _).1) j t).imp fun f o => ⟨o.1, fun k Φ φ ψ v w => o.2 k Φ ψ fun s =>
      ((v _).symm.trans (w (Function.surjInv u ∘ s))).trans (by rw [show π ∘ Function.surjInv u ∘ s = s from funext fun i => Function.surjInv_eq u _])⟩
  refine ⟨t, c, (Λ.ker _ _ (mul_mem (inv_mem b) h)).2 fun k ψ => ?_⟩
  rw [Λ.mul _ _ _ _ (inv_mem b) _ h, filtration_pr_inv₂ Λ _ _ _ _ b, d k (ψ.comap ⟨_, continuous_comp_left_tuple _ ((A.φ.comp x).continuous.comp r1)⟩) ψ fun _ => rfl, neg_add_eq_sub, ← Mz_map_sub (Λ.ms _ _ h)]
  exact a k _ fun s => sub_eq_zero.2 (congrArg ψ (funext fun i => congrArg (A.φ ∘ x) (r2 _).symm))
open scoped commutatorElement in
theorem mk_n (n : ℕ) : ∀ (G : Type) [Group G] (a b c : G), Subgroup.closure {a, b} = ⊤ → (⊤ : Subgroup G).lowerCentralSeries (n + 1) = ⊥ → c * (a * b)⁻¹ ∈ commutator G → ∃ u v, c = u * a * u⁻¹ * (v * b * v⁻¹) := by
  induction n with
  | zero => exact fun G _ a b c _ h m => ⟨1, 1, by simpa [mul_inv_eq_one, -mul_inv_rev] using h.le m⟩
  | succ n ih =>
    intro G _ a b c e h m
    let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (n + 1))
    have s : (⊤ : Subgroup G).map π = ⊤ := Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
    obtain ⟨⟨u⟩, ⟨v⟩, w⟩ := ih _ (π a) (π b) (π c) (by rw [← Set.image_pair, ← MonoidHom.map_closure, e, s]) (by rw [← s, ← Subgroup.map_lowerCentralSeries, QuotientGroup.map_mk'_self])
      (by rw [commutator, ← s, ← Subgroup.map_commutator]; exact ⟨_, m, rfl⟩)
    have z : ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries n, ∀ x y, Commute ⁅g, x⁆ y := fun g o x y => commutatorElement_eq_one_iff_commute.1 (h.le (Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator o trivial) trivial))
    have l : ∀ g ∈ (⊤ : Subgroup G).lowerCentralSeries n, ∀ g' x, ⁅g' * g, x⁆ = ⁅g, x⁆ * ⁅g', x⁆ := fun g o g' x => by
      rw [← (z g o x g').symm.mul_inv_cancel]; simp only [commutatorElement_def]; group
    let S : Subgroup G := ⟨⟨⟨{c | ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries n, ∃ k ∈ (⊤ : Subgroup G).lowerCentralSeries n, ⁅g, a⁆ * ⁅k, b⁆ = c}, by
      rintro _ _ ⟨g, o, k, q, rfl⟩ ⟨g', o', k', q', rfl⟩; exact ⟨_, mul_mem o' o, _, mul_mem q' q, by rw [l g o, l k q, (z g' o' _ _).mul_mul_mul_comm]⟩⟩, 1, one_mem _, 1, one_mem _, by simp⟩, by
      rintro _ ⟨g, o, k, q, rfl⟩; exact ⟨_, inv_mem o, _, inv_mem q, eq_inv_of_mul_eq_one_right (by rw [(z k q _ _).mul_mul_mul_comm, ← l g o, ← l k q]; simp)⟩⟩
    obtain ⟨g, o, k, q, y⟩ : (u * a * u⁻¹ * (v * b * v⁻¹))⁻¹ * c ∈ S := Subgroup.commutator_le.2 (fun g o x _ => Subgroup.closure_induction (p := fun x _ => ⁅g, x⁆ ∈ S)
      (by rintro _ (rfl | rfl); exacts [⟨g, o, 1, one_mem _, by simp⟩, ⟨1, one_mem _, g, o, by simp⟩]) (by simp)
      (fun x y _ _ i j => by convert mul_mem i ((z g o y x).symm.mul_inv_cancel ▸ j) using 1; simp only [commutatorElement_def]; group)
      (fun x _ i => by convert inv_mem ((z g o x x⁻¹).symm.mul_inv_cancel ▸ i) using 1; simp only [commutatorElement_def]; group) (e.ge trivial)) (QuotientGroup.eq.1 w.symm)
    refine ⟨u * g, v * k, ?_⟩
    rw [← eq_inv_mul_iff_mul_eq.1 y, (z g o a _).symm.mul_mul_mul_comm, ← (z g o a _).eq, ← (z k q b _).eq, ← (z g o a u).symm.mul_inv_cancel, ← (z k q b v).symm.mul_inv_cancel]
    simp only [commutatorElement_def]; group
theorem mk_holds : ThirdCuspExists := by
  intro p _ T _ _ _ B S z e1 e2
  obtain ⟨⟨u, v⟩, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (hι := ⟨⟨⊤, Subgroup.normal_top⟩⟩) (fun V : OpenNormalSubgroup T => {w : T × T | w.1 * B.x (ofAdd 1) * w.1⁻¹ * (w.2 * B.y (ofAdd 1) * w.2⁻¹) * z (ofAdd 1) ∈ V})
    (fun a b => ⟨a ⊓ b, fun _ => And.left, fun _ => And.right⟩) (fun V => by
      have := finite_quotient_openNormalSubgroup V
      obtain ⟨n, o⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 (isPGroup_quotient_of_Pp B.free.1 V).isNilpotent
      let π := QuotientGroup.mk' V.toSubgroup
      let α := Abelianization.of.comp π
      have q := DFunLike.congr_fun (locallyConstant_hom_ext_of_dense_closure B.gen α (α.comp (B.x.comp B.ex).toMonoidHom * α.comp (B.y.comp B.ey).toMonoidHom) ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp _) ((((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp _).comp_continuous (B.x.comp B.ex).continuous).mul
        (((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp _).comp_continuous (B.y.comp B.ey).continuous)) (by rintro _ (rfl | rfl) <;> simp [B.xx, B.xy, B.yx, B.yy])) (z (ofAdd 1))
      obtain ⟨⟨u⟩, ⟨v⟩, w⟩ := mk_n n _ (π (B.x (ofAdd 1))) (π (B.y (ofAdd 1))) (π (z (ofAdd 1)))⁻¹ (subgroup_eq_top_of_characters_zmod_trivial (isPGroup_quotient_of_Pp B.free.1 V) _ fun l a => QuotientGroup.monoidHom_ext _ (locallyConstant_hom_ext_of_dense_closure B.gen _ _ ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp l) (.const _) (by
        rintro _ (rfl | rfl); exacts [a _ (Subgroup.subset_closure (.inl rfl)), a _ (Subgroup.subset_closure (.inr rfl))]))) (eq_bot_mono (Subgroup.lowerCentralSeries_antitone _ n.le_succ) o) ((QuotientGroup.eq_one_iff _).1
        (show (α _)⁻¹ * (α _ * α _)⁻¹ = 1 by rw [q]; simp [e1, e2, mul_assoc]))
      exact ⟨(u, v), (QuotientGroup.eq_one_iff _).1 (eq_inv_iff_mul_eq_one.1 w.symm)⟩) (fun V => (V.isClosed.preimage (by fun_prop)).isCompact) fun V => V.isClosed.preimage (by fun_prop)
  obtain ⟨S', -, -, e⟩ := surfaceGroupBasicProperties_holds.2.2.2.2.2.1 p 0 3 T S nofun nofun ![.comp ⟨(MulAut.conj u).toMonoidHom, continuous_mulAut_conj₂ u⟩ B.x, .comp ⟨(MulAut.conj v).toMonoidHom, continuous_mulAut_conj₂ v⟩ B.y, z]
    (eq_of_forall_openNormal_quotient_eq fun V => ((QuotientGroup.eq_one_iff _).2 (show 1 * (u * B.x _ * u⁻¹ * (v * B.y _ * v⁻¹ * (z _ * 1))) ∈ V by simpa only [Set.mem_ofPred_eq, one_mul, mul_one, ← mul_assoc _ _ (z _)] using Set.mem_iInter.1 h V)).trans (map_one _).symm)
    ((surfaceGroupBasicProperties_holds.2.2.2.1 p T B.free.1 _).1 fun l a b => locallyConstant_hom_ext_of_dense_closure B.gen _ _ a (.const _) (by
      rintro _ (rfl | rfl); exacts [by simpa using b (u * B.x _ * u⁻¹) (Subgroup.subset_closure (.inr ⟨0, rfl⟩)), by simpa using b (v * B.y _ * v⁻¹) (Subgroup.subset_closure (.inr ⟨1, rfl⟩))]))
  exact ⟨S', u, v, fun s => e ▸ ⟨rfl, rfl, rfl⟩⟩
end ProPGrothendieck.MarkedExtensions₂.T
