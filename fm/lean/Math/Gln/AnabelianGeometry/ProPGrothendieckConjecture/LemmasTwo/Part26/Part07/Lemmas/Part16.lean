import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM Multiplicative ProPGrothendieck.CurveTowers.X.E PadicInt
theorem finite_zmod_characters_ker_trivial_on_inertia {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (pro : CuspidalExtension.IsProPGroup₃ p Q)
    {g : ℕ} {A B : Fin g → Q} (sf : IsProPSurfaceGroup p A B) {τ : Q →* Multiplicative ℤ_[p]} (c : Continuous τ) {t : Q} (t1 : τ t = ofAdd 1) {I : Subgroup Q} (tI : t ∈ I)
    (H : ∀ e : ℕ → Q → ℤ_[p], (∀ k, IsHom p (LevelSubgroupAt τ k) (e k) ∧ ∀ d ∈ LevelSubgroupAt τ (k + 1), e k d = ∑ i ∈ Finset.range p, e (k + 1) ((t ^ (i * p ^ k))⁻¹ * d * t ^ (i * p ^ k))) →
      (∀ k, ∀ d ∈ I, τ d = 1 → (p : ℤ_[p]) ∣ e k d) → ∀ k d, τ d = 1 → (p : ℤ_[p]) ∣ e k d) : {f : τ.ker →* Multiplicative (ZMod p) | Continuous f ∧ ∀ d, d.1 ∈ I → f d = 1}.Finite := by
  obtain ⟨L, hL⟩ := exists_level_duality_sum_conj (fun N h _ => pro ⟨N, h⟩) sf c t1
  have : MeasureValuedCocycles.Pf Q := {}
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  obtain ⟨X, X1, -⟩ := (CuspidalExtension.padicPowersInProPGroups_holds p).2.2 Q pro t
  have X2 : ∀ x, τ (X x) = x := DFunLike.congr_fun (((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 _ (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 (ofAdd 1)).unique (y₁ := (⟨τ, c⟩ : Q →ₜ* _).comp X) (y₂ := .id _) ((congrArg τ X1).trans t1) rfl)
  have X3 : ∀ n : ℕ, X (ofAdd (n : ℤ_[p])) = t ^ n := fun n => by rw [← X1, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  have kl : ∀ k, τ.ker ≤ LevelSubgroupAt τ k := fun k d m => mem_level_iff_pow_dvd.2 (by simp [show τ d = 1 from m])
  have : CompactSpace τ.ker := isCompact_iff_compactSpace.1 (isClosed_eq c continuous_const).isCompact
  obtain ⟨cj, cj1⟩ : ∃ cj : Q → τ.ker → τ.ker, ∀ q d, (cj q d).1 = q⁻¹ * d * q := ⟨fun q d => ⟨_, τ.normal_ker.conj_mem' d d.2 q⟩, fun _ _ => rfl⟩
  have cj2 : Continuous fun z : Q × τ.ker => cj z.1 z.2 := continuous_induced_rng.2 (by simp only [Function.comp_def, cj1]; fun_prop)
  obtain ⟨T, hT⟩ : ∃ T : Module.End (ZMod p) (τ.ker → ZMod p), ∀ (n : ℕ) f d, (T ^ n) f d = f (cj (t ^ n) d) := ⟨.funLeft _ _ (cj t), fun n => n.rec (fun f d => congrArg f (Subtype.ext (by simp [cj1]))) fun n i f d => by
    rw [pow_succ, Module.End.mul_apply, i]
    exact congrArg f (Subtype.ext (by simp [cj1, pow_succ, mul_assoc]))⟩
  let u (k s) (d : τ.ker) := toZMod (L k s d)
  have u1 : ∀ k (s : τ.ker), u k s = ((T - 1) ^ (p ^ k * (p - 1))) (u (k + 1) s) := fun k s => funext fun d => by
    rw [← (sub_one_pow_char_pow_and_geom_sum T k).2, LinearMap.sum_apply, Finset.sum_apply]
    simp only [hT, u, cj1, (hL k).2.2.2 s (kl _ s.2) d (kl _ d.2), map_sum]
  have u2 : ∀ k, ∃ n, n + p = p ^ (k + 1) ∧ ∀ s : τ.ker, u 1 s = ((T - 1) ^ n) (u (k + 1) s) := fun k => k.rec ⟨0, by simp, fun _ => rfl⟩ fun k ⟨n, a, b⟩ =>
    ⟨n + p ^ (k + 1) * (p - 1), by rw [add_right_comm, a, ← mul_one_add, Nat.add_sub_cancel' hp.out.one_le, ← pow_succ], fun s => by rw [b, u1, pow_add (T - 1)]; rfl⟩
  let F (f : τ.ker → ZMod p) : Prop := (Continuous f ∧ ∀ x y, f (x * y) = f x + f y) ∧ ∀ d, d.1 ∈ I → f d = 0
  have T1 : ∀ f d, (T - 1) f d = f (cj t d) - f d := fun f d => congrArg (· - f d) (by simpa using hT 1 f d)
  have F0 : ∀ (n : ℕ) (f : τ.ker → ZMod p), (∀ d, d.1 ∈ I → f d = 0) → ∀ d, d.1 ∈ I → ((T - 1) ^ n) f d = 0 := fun n f o => n.rec o fun n i d m => by
    rw [pow_succ', Module.End.mul_apply, T1, i _ m, i _ (cj1 t d ▸ mul_mem (mul_mem (inv_mem tI) m) tI), sub_zero]
  have F1 : ∀ (n : ℕ) f, F f → F (((T - 1) ^ n) f) := fun n f o => ⟨n.rec o.1 fun n i => by
    rw [pow_succ', Module.End.mul_apply, funext (T1 _)]
    refine ⟨(i.1.comp (cj2.comp (.prodMk_right t))).sub i.1, fun x y => ?_⟩
    beta_reduce
    rw [show cj t (x * y) = cj t x * cj t y from Subtype.ext (by simp [cj1, mul_assoc]), i.2, i.2]; ring, F0 n f o.2⟩
  have sk : ∀ k (d : τ.ker), ∃ φ : LevelSubgroupAt τ k →* Multiplicative (ZMod p), Continuous φ ∧ ∀ s : τ.ker, u k s d = -toAdd (φ ⟨s, kl k s.2⟩) := fun k d =>
    (exists_zmod_character_eq_toZMod ((hL k).2.2.1 d (kl k d.2)).1).imp fun φ o => ⟨o.1, fun s => by rw [o.2, ← map_neg]; exact congrArg toZMod (((hL k).2.2.1 s (kl k s.2)).2 d (kl k d.2)).1⟩
  have lc : ∀ k (x : τ.ker), ∀ᶠ s : τ.ker in 𝓝 x, u k s = u k x := fun k x => ((eventually_all_finite (hL k).1).2 fun φ o =>
    ((IsLocallyConstant.iff_continuous _).2 (o.comp (continuous_inclusion (kl k)))).eventually_eq x).mono fun s o => funext fun d => by
      obtain ⟨φ, a, b⟩ := sk k d
      rw [b, b]; exact congrArg (-toAdd ·) (o φ a)
  obtain ⟨k, hk⟩ : ∃ k, ∀ s : τ.ker, (∀ d, d.1 ∈ I → u (k + 1) s d = 0) → u 1 s = 0 := by
    by_contra! h
    choose s s1 s2 using h
    obtain ⟨x, m⟩ := exists_clusterPt_of_compactSpace (atTop.map s)
    have m := fun k => mapClusterPt_iff_frequently.1 m _ (lc k x)
    obtain ⟨n, e⟩ := (m 1).exists
    refine s2 n (e.trans (funext fun d => (FreeQuotientUniqueCurveFinGen.a2_z _).2 (H (L · x) (fun k => ⟨((hL k).2.2.1 x (kl k x.2)).1, (hL k).2.2.2 x (kl _ x.2)⟩) (fun k y a b => (FreeQuotientUniqueCurveFinGen.a2_z _).1 ?_) 1 d d.2)))
    obtain ⟨j, e, l⟩ := ((m k).and_eventually (eventually_ge_atTop k)).exists
    exact (congrFun e ⟨y, b⟩).symm.trans (Nat.decreasingInduction (motive := fun k _ => ∀ d, d.1 ∈ I → u k (s j) d = 0) (fun i _ o => u1 i _ ▸ F0 _ _ o) (s1 j) (l.trans j.le_succ) _ a)
  obtain ⟨n, n1, n2⟩ := u2 k
  have ex : ∀ f, F f → ((T - 1) ^ p ^ (k + 1)) f = 0 → ∃ φ : LevelSubgroupAt τ (k + 1) →* Multiplicative (ZMod p), Continuous φ ∧ ∀ d : τ.ker, toAdd (φ ⟨d, kl _ d.2⟩) = f d := fun f o z => by
    rw [(sub_one_pow_char_pow_and_geom_sum T _).1, LinearMap.sub_apply, sub_eq_zero] at z
    have iv : ∀ r d, f (cj (X (ofAdd (p ^ (k + 1) * r))) d) = f d := fun r d => denseRange_natCast.induction_on r (isClosed_eq (o.1.1.comp (cj2.comp
      ((X.continuous.comp (continuous_ofAdd.comp (continuous_const_mul _))).prodMk continuous_const))) continuous_const) fun j => by
        rw [← Nat.cast_pow, ← Nat.cast_mul, X3, ← hT _ f, pow_mul]
        exact j.rec rfl fun j i => by rw [pow_succ (T ^ _), Module.End.mul_apply, z]; exact i
    let ρ (d : Q) : τ.ker := ⟨(X (τ d))⁻¹ * d, by simp [X2]⟩
    refine ⟨.mk' (fun d => ofAdd (f (ρ d))) fun x y => congrArg ofAdd (show _ = f (ρ x) + f (ρ y) from ?_), o.1.1.comp (Continuous.subtype_mk (by fun_prop) _), fun d => congrArg f (Subtype.ext ?_)⟩
    · obtain ⟨r, e⟩ := mem_level_iff_pow_dvd.1 y.2
      rw [← iv r (ρ x), ← e, ← o.1.2]
      refine congrArg f (Subtype.ext ?_)
      simp [ρ, cj1, mul_assoc]
    simp [ρ, show τ d = 1 from d.2]
  have dn : ∀ f, F f → ((T - 1) ^ p ^ (k + 1)) f = 0 → ((T - 1) ^ (n + 1)) f = 0 := fun f o z => by
    obtain ⟨φ, a, b⟩ := ex f o z
    obtain ⟨s, m, e⟩ := (hL _).2.1 φ a
    have m' := (Subgroup.normal_comap τ).conj_mem s m t
    have : (T - 1) f = u (k + 1) (⟨t * s * t⁻¹ * s⁻¹, by simp⟩ : τ.ker) := funext fun d => by
      have h := (hL (k + 1)).2.2.1
      have i := kl (k + 1) d.2
      rw [T1, ← b, ← b, e, e, ← map_sub, cj1, ← ((h s m).2 d i).2, ((h _ m').2 d i).1, ((h s m).2 d i).1]
      refine congrArg _ (Eq.symm (((h _ (mul_mem m' (inv_mem m))).2 d i).1.trans ?_))
      rw [(h d i).1.2 _ m' _ (inv_mem m), isHom_map_inv₃ p (h d i).1 m]; ring
    rw [pow_succ, Module.End.mul_apply, this, ← n2]
    exact hk _ (by simpa only [← this, pow_one] using F0 1 f o.2)
  refine ((hL (k + 1)).1.image (·.comp (Subgroup.inclusion (kl _)))).subset fun f o => ?_
  have o' : F (toAdd ∘ f) := ⟨⟨o.1, map_mul f⟩, o.2⟩
  refine (ex _ o' ?_).imp fun φ a => ⟨a.1, MonoidHom.ext a.2⟩
  have mo : ∀ {i j : ℕ}, i ≤ j → ((T - 1) ^ i) (toAdd ∘ f) = 0 → ((T - 1) ^ j) (toAdd ∘ f) = 0 := fun l z => by rw [← Nat.sub_add_cancel l, pow_add, Module.End.mul_apply, z, map_zero]
  obtain ⟨m, hm⟩ := (((X.continuous.comp continuous_ofAdd).tendsto' 0 1 (map_one X)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_lt_one_iff_dvd _ |>.2 dvd_rfl)) |>.eventually
    (isCompact_univ.eventually_forall_of_forall_eventually (P := fun q d => f (cj q d) = f d) fun d _ => (isOpen_discrete {z : _ × _ | z.1 = z.2}).preimage ((o.1.comp cj2).prodMk (o.1.comp continuous_snd)) |>.mem_nhds
      (congrArg f (Subtype.ext (by simp [cj1]))))).exists
  refine Nat.decreasingInduction (motive := fun j _ => ((T - 1) ^ (p ^ (k + 1) + j)) (toAdd ∘ f) = 0) (fun j _ z => mo (i := n + 1 + (j + 1)) (by have := hp.out.two_le; omega) ?_) (mo le_add_self ?_) (Nat.zero_le (p ^ m))
  · rw [pow_add] at z ⊢
    exact dn _ (F1 _ _ o') z
  rw [(sub_one_pow_char_pow_and_geom_sum T _).1, LinearMap.sub_apply, sub_eq_zero]
  refine funext fun d => (hT _ _ d).trans ?_
  rw [← X3, Nat.cast_pow]
  exact hm d trivial
theorem fewClassesVanishOnInertia_of (st : B.ST) : FewClassesVanishOnInertia := by
  intro p _ X O τ t I c t1 tI H
  obtain ⟨Y, -, r, -, r1, r2, r3, -, -, -, -, a, b, sf⟩ := (st p X O).1
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have kn : ∀ d ∈ r.ker, d.1 ∈ B.ProPQuotientKernel p O.toSubgroup := fun d m => r3.le ⟨d, m, rfl⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : Y.Q →* _, σ.comp r = τ := ⟨_, r.liftOfRightInverse_comp _ (Function.rightInverse_surjInv r2) ⟨τ, fun d m => B.continuous_hom_eq_one_on_kn O.isOpen τ c d (kn d m)⟩⟩
  let ρ : (σ.comp r).ker →* σ.ker := (r.comp (Subgroup.subtype _)).codRestrict _ fun d => d.2
  have ρ2 : Function.Surjective ρ := fun d => (r2 d).elim fun x e => ⟨⟨x, (congrArg σ e).trans d.2⟩, Subtype.ext e⟩
  have : CompactSpace (σ.comp r).ker := isCompact_iff_compactSpace.1 (isClosed_eq c continuous_const).isCompact
  refine ((finite_zmod_characters_ker_trivial_on_inertia Y.pro sf ((IsQuotientMap.of_surjective_continuous r2 r1).continuous_iff.2 c) t1 (I.mem_map_of_mem r tI) fun e h z k d m => by_contra fun n => ?_).image (·.comp ρ)).subset fun f o => ?_
  · obtain ⟨d, rfl⟩ := r2 d
    obtain ⟨j, y, u, v, w⟩ := H (fun k d => e k (r d)) ⟨t1, fun k => ⟨(h k).1.1.comp r1.continuousOn fun _ o => o, fun x u y v => (congrArg _ (map_mul r x y)).trans ((h k).1.2 _ u _ v), fun x u => by
      simpa only [map_mul r, map_inv r, map_pow r] using (h k).2 _ u⟩⟩ ⟨k, d, m, n⟩
    exact w (z j _ (I.mem_map_of_mem r u) v)
  obtain ⟨N, n1, n2⟩ := exists_normal_prime_pow_index_apply_eq_one c f o.1
  obtain ⟨φ, rfl⟩ : ∃ φ : σ.ker →* _, φ.comp ρ = f := ⟨_, ρ.liftOfRightInverse_comp _ (Function.rightInverse_surjInv ρ2) ⟨f, fun d m => n2 d ((kn d (congrArg Subtype.val m)).elim fun x u =>
    (show x = d.1 from Subtype.ext u.2) ▸ Subgroup.mem_sInf.1 u.1 N n1)⟩⟩
  refine ⟨φ, ⟨(IsQuotientMap.of_surjective_continuous ρ2 ((r1.comp continuous_subtype_val).subtype_mk _)).continuous_iff.2 o.1, ?_⟩, rfl⟩
  rintro ⟨_, m⟩ ⟨x, u, rfl⟩
  exact o.2 ⟨x, m⟩ u
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
