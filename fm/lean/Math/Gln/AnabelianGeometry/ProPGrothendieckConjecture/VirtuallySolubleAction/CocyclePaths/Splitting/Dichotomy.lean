import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Splitting.Blocks

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {U O P I K T : Type} [Group U] [TopologicalSpace U] [Group O] [TopologicalSpace O] [Group P] [TopologicalSpace P] [CommGroup I] [Fintype I] [Group K] [Fintype T]
theorem g8_core (x8 : X8) {jO : O →* U} {jP : P →* U} (cO : Continuous jO) (cP : Continuous jP) (nO : jO.range.Normal) [jO.range.FiniteIndex] [jP.range.FiniteIndex] (M : Subgroup K) [M.Normal]
    {σ : K → U →* U} {σO : K → O → O} {σP : M → P → P} (σ1 : ∀ y, σ 1 y = y) (σm : ∀ k k' y, σ (k * k') y = σ k' (σ k y)) (cσ : ∀ k, Continuous (σ k) ∧ ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (σ k y) = ψ y)
    (eO : ∀ k y, jO (σO k y) = σ k (jO y)) (eP : ∀ k y, jP (σP k y) = σ k (jP y)) (fP : ∀ k, ∀ u ∈ ContinuousTwistedCocycles (1 : Pt p P), u ∘ σP k = u) {e : I →* Pt p U} (ei : Function.Injective e) (ec : ∀ η, Continuous (e η) ∧ (e η).comp jP = 1)
    (pI : IsPGroup p I) {χ : Pt p U} (cχ : Continuous χ) {θ : I → Pt p U} (hθ : ∀ η, θ η = χ * e η) (pw : ∀ η η', η ^ p = η' ^ p ↔ (e η).comp jO = (e η').comp jO) (oO : ∀ η, (θ η).comp jO ≠ 1)
    (fd : ∀ ψ : Pt p U, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)) (ex : ∀ ψ θ : Pt p U, Continuous ψ → Continuous θ → ψ * θ ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles θ, ∃ b, IsCupProductPrimitive₂ ψ θ v c b) {ω : Pt p P} (hω : ω = χ.comp jP) (ω1 : ω ≠ 1)
    (sh : ∀ c ∈ ContinuousTwistedCocycles ω, ∃ b : I → U → ℂ_[p], (∀ η, b η ∈ ContinuousTwistedCocycles (θ η)) ∧ ∃ a, ∀ y, c y = ∑ η, b η (jP y) + a * (ω y - 1)) {τ : T → I} {v : T → U → ℂ_[p]} {A : T → Submodule ℂ_[p] (U → ℂ_[p])} {N : Set (U → U)}
    (hN : N = Set.range fun k => ⇑(σ k)) (hA : ∀ i, IsLeast {W | IsStableCocycleSubmodule N (e (τ i)) W ∧ v i ∈ W} (A i)) (n1 : ∀ i, g8n N (e (τ i))) (d1 : ∀ i j, j ≠ i → OnlyTrivialCommonConstituent N (e (τ i)) (e (τ j))) (n2 : ∀ η, g8n N (θ η))
    (d2 : ∀ i η η', η' ^ p = (τ i * η) ^ p → OnlyTrivialCommonConstituent N (θ η) (θ η')) (le : LiesInSpanOnPointSum N (Set.range fun k : M => ⇑(σ k)) θ)
    (ct : ∀ L : Fa p O, (∀ η, IsStableCocycleSubmodule (Set.range σO) ((θ η).comp jO) (L ((θ η).comp jO)) ∧ ∀ i, HasInvariantPrimitives (Set.range σO) ((e (τ i)).comp jO) ((θ η).comp jO) ((A i).map (LinearMap.funLeft _ _ jO)) (TwistedCoboundaries ((θ η).comp jO)) (L ((θ η).comp jO))
      (L ((e (τ i)).comp jO * (θ η).comp jO))) → (∀ η, L ((θ η).comp jO) = TwistedCoboundaries ((θ η).comp jO)) ∨ ∀ η, L ((θ η).comp jO) = ContinuousTwistedCocycles ((θ η).comp jO)) :
    (∑ i, v i ∘ jP) ∈ ContinuousTwistedCocycles (1 : Pt p P) ∧ ∀ W, IsStableCocycleSubmodule (Set.range σP) ω W → (∀ b ∈ an (Set.range σP) (TwistedCoboundaries ω) (ContinuousTwistedCocycles ω), ∀ c ∈ W, ∀ s (a : ℂ_[p]), IsCupProductPrimitive₂ 1 ω (∑ i, v i ∘ jP) c s →
      (b.sum fun k t => t • c ∘ k) = a • (⇑ω - 1) → (b.sum fun k t => t • s ∘ k) - a • ((∑ i, v i ∘ jP) * ω) ∈ W) → W = TwistedCoboundaries ω ∨ W = ContinuousTwistedCocycles ω := by
  subst hN
  have e1 : ∀ η y, e η (jP y) = 1 := fun η => DFunLike.congr_fun (ec η).2
  have az : ∀ i, A i ≤ ContinuousTwistedCocycles (e (τ i)) := fun i => (hA i).1.1.2.1
  refine ⟨sum_mem fun i _ => comp_mem_cocycles₂ jP cP (e1 _) (az i (hA i).1.2), fun W st h => by_contra fun n => ?_⟩
  push Not at n
  have cθ : ∀ η, Continuous (θ η) := fun η => hθ η ▸ cχ.mul (ec η).1
  have θP : ∀ η, (θ η).comp jP = ω := fun η => MonoidHom.ext fun y => by simp [hθ, hω, e1]
  have θ1 : ∀ η, θ η ≠ 1 := fun η o => oO η (o ▸ rfl)
  have cn : ∀ {η η'} y, θ η y = θ η' y ↔ e η y = e η' y := fun y => by rw [hθ, hθ]; exact ((Group.isUnit y).map χ).mul_right_inj
  have θi : θ.Injective := fun _ _ o => ei (MonoidHom.ext fun y => (cn y).1 (DFunLike.congr_fun o y))
  replace pw : ∀ η η', η ^ p = η' ^ p ↔ (θ η).comp jO = (θ η').comp jO := fun η η' => by
    rw [pw, DFunLike.ext_iff, DFunLike.ext_iff]; exact forall_congr' fun y => (cn (jO y)).symm
  have hτ : ∀ i η, e (τ i) * θ η = θ (τ i * η) := fun i η => by rw [hθ, hθ, map_mul, mul_left_comm]
  let a' : K →* End ℂ_[p] (U → ℂ_[p]) := ⟨⟨fun k => LinearMap.funLeft _ _ (σ k), LinearMap.ext fun c => funext fun y => congrArg c (σ1 y)⟩, fun k k' => LinearMap.ext fun c => funext fun y => congrArg c (σm k k' y)⟩
  let a : K →* End ℂ_[p] (I → U → ℂ_[p]) := ⟨⟨fun k => (a' k).compLeft I, by rw [map_one]; rfl⟩, fun k k' => congrArg (LinearMap.compLeft · I) (map_mul a' k k')⟩
  have ha' : ∀ k c, a' k c = c ∘ (fun k => ⇑(σ k)) k := fun _ _ => rfl
  have ha : ∀ k z η, a k z η = z η ∘ σ k := fun _ _ _ => rfl
  have bk : ∀ {ψ : Pt p U}, Continuous ψ → ∀ k, ∀ c ∈ TwistedCoboundaries ψ, c ∘ σ k = c := fun c k u m => (mem_coboundaries_iff_exists_smul.1 m).elim fun s o => o ▸ funext fun y => by simp [(cσ k).2 _ c]
  have zk : ∀ {ψ : Pt p U}, Continuous ψ → ∀ k, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ σ k ∈ ContinuousTwistedCocycles ψ := fun c k u m => comp_mem_cocycles₂ _ (cσ k).1 ((cσ k).2 _ c) m
  have sz : ∀ {ψ : Pt p U}, Continuous ψ → IsStableCocycleSubmodule (Set.range fun k => ⇑(σ k)) ψ (ContinuousTwistedCocycles ψ) ∧ IsStableCocycleSubmodule (Set.range fun k => ⇑(σ k)) ψ (TwistedCoboundaries ψ) := fun c =>
    ⟨⟨coboundaries_le_cocycles_of_continuous₃ c, le_rfl, by rintro _ ⟨k, rfl⟩; exact zk c k⟩, le_rfl, coboundaries_le_cocycles_of_continuous₃ c, by rintro _ ⟨k, rfl⟩ u m; exact (bk c k u m).symm ▸ m⟩
  have aZ : ∀ k, ∀ z ∈ blockCocycles θ, a k z ∈ blockCocycles θ := fun k z m => mem_blockCocycles_iff.2 fun η => zk (cθ η) k _ (mem_blockCocycles_iff.1 m η)
  have aB : ∀ k, ∀ z ∈ blockCoboundaries θ, a k z ∈ blockCoboundaries θ := fun k z m => mem_blockCoboundaries_iff.2 fun η => (ha k z η).symm ▸ (bk (cθ η) k _ (mem_blockCoboundaries_iff.1 m η)).symm ▸ mem_blockCoboundaries_iff.1 m η
  have bz : blockCoboundaries θ ≤ blockCocycles θ := fun z m => mem_blockCocycles_iff.2 fun η => coboundaries_le_cocycles_of_continuous₃ (cθ η) (mem_blockCoboundaries_iff.1 m η)
  have sg : ∀ {F : Fa p U} η, ∀ c ∈ F (θ η), ∀ η', (Pi.single η c : I → U → ℂ_[p]) η' ∈ F (θ η') := fun η c m η' => by
    by_cases o : η' = η
    · subst o; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne o]; exact zero_mem _
  have sur : ∀ c ∈ ContinuousTwistedCocycles ω, ∃ z ∈ blockCocycles θ, blockSumOnSubgroup θ jP ω z = c := fun c m => by
    obtain ⟨b, b1, s, b2⟩ := sh c m
    refine ⟨b + Pi.single 1 (s • (⇑(θ 1) - 1)), add_mem (mem_blockCocycles_iff.2 b1) (bz (mem_blockCoboundaries_iff.2 (sg (F := TwistedCoboundaries) 1 _ (smul_mem _ _ (sub_one_mem_coboundaries _))))), funext fun y => ?_⟩
    rw [map_add, blockSumOnSubgroup_single (θP 1), blockSumOnSubgroup_eq_sum_ite, b2]
    simp [θP, show θ 1 (jP y) = ω y from DFunLike.congr_fun (θP 1) y]
  have w3 : ¬ blockCocycles θ ⊓ W.comap (blockSumOnSubgroup θ jP ω) ≤ blockCoboundaries θ := fun o => n.1 (le_antisymm (fun c m => (sur c (st.2.1 m)).elim fun z u => u.2 ▸ blockSumOnSubgroup_mem_coboundaries (o ⟨u.1, mem_comap.2 (u.2.symm ▸ m)⟩)) st.1)
  have sep := fun i η η' o => exists_separating_of_onlyTrivialCommonConstituent ha' (sz (cθ η)) (sz (cθ η')) (n2 η) (d2 i η η' o)
  have τ1 : ∀ i, (e (τ i)).comp jO ≠ 1 := fun i o => w3 fun z m => mem_blockCoboundaries_iff.2 fun η => by
    obtain ⟨b, -, b1, b2⟩ := sep i η η ((pw _ _).2 (by rw [← hτ, MonoidHom.mul_comp, o, one_mul]))
    simpa using sub_mem (b1 _ (mem_blockCocycles_iff.1 m.1 η)) (b2 _ (mem_blockCocycles_iff.1 m.1 η))
  have τ2 : ∀ i, e (τ i) ≠ 1 := fun i o => τ1 i (o ▸ rfl)
  choose S₀ p0 p1 p2 using fun i η => exists_normalised_cupProductPrimitive (ec (τ i)).1 (cθ η) (τ2 i) (θ1 η) (ex _ _ (ec _).1 (cθ η) (hτ i η ▸ θ1 _))
  obtain ⟨S, hS⟩ : ∃ S : T → (U → ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (I → U → ℂ_[p]), ∀ i u z η, S i u z (τ i * η) = S₀ i η u (z η) :=
    ⟨fun i => LinearMap.mk₂ _ (fun u z η => S₀ i ((τ i)⁻¹ * η) u (z ((τ i)⁻¹ * η))) (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => by simp)
      fun _ _ _ => funext fun _ => by simp, fun i u z η => by simp⟩
  let D : T → K → (U → ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (I → U → ℂ_[p]) := fun i k => LinearMap.mulLeft _ (a k) ∘ₗ S i - LinearMap.mulRight _ (a k) ∘ₗ S i ∘ₗ a' k
  have hD : ∀ i k u z, D i k u z = a k (S i u z) - S i (u ∘ σ k) (a k z) := fun _ _ _ _ => rfl
  have hD' : ∀ i k u z η, D i k u z (τ i * η) = S₀ i η u (z η) ∘ σ k - S₀ i η (u ∘ σ k) (z η ∘ σ k) := fun i k u z η => by rw [hD, Pi.sub_apply, ha, hS, hS, ha]
  have fa : ∀ i {R : I → Prop}, (∀ η, R (τ i * η)) → ∀ η, R η := fun i _ => (Equiv.mulLeft (τ i)).surjective.forall.2
  have db : ∀ i k u, ∀ z ∈ blockCoboundaries θ, D i k u z = 0 := fun i k u z m => funext (fa i fun η => by
    obtain ⟨s, o⟩ := mem_coboundaries_iff_exists_smul.1 (mem_blockCoboundaries_iff.1 m η)
    rw [hD', bk (cθ η) k _ (mem_blockCoboundaries_iff.1 m η), ← o, map_smul, map_smul, p2, p2]
    exact funext fun y => by simp [(cσ k).2 _ (cθ η)])
  have dz : ∀ i k, ∀ u ∈ A i, ∀ z ∈ blockCocycles θ, D i k u z ∈ blockCocycles θ := fun i k u o z m => mem_blockCocycles_iff.2 (fa i fun η => by
    have := pr_sub₂ (isCupProductPrimitive_comp₃ _ (cσ k).1 ((cσ k).2 _ (ec _).1) ((cσ k).2 _ (cθ η)) (p0 i η u (az i o) _ (mem_blockCocycles_iff.1 m η))) (p0 i η _ (zk (ec _).1 k u (az i o)) _ (zk (cθ η) k _ (mem_blockCocycles_iff.1 m η)))
    rwa [sub_self, pr_zero_iff_mem_cocycles, hτ, ← hD'] at this)
  have : NeZero ((Monoid.exponent I : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have cd := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity I ℂ_[p]
  have : Finite (I →* ℂ_[p]ˣ) := Nat.finite_of_card_ne_zero (cd ▸ Nat.card_pos.ne')
  have du : ∀ η η' : I, (∀ g : I →* ℂ_[p]ˣ, ((g ^ p) η : ℂ_[p]) = (g ^ p) η') → η ^ p = η' ^ p := fun η η' o => by_contra fun u =>
    (CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity I ℂ_[p] (div_ne_one.2 u)).elim fun g w => w (by rw [map_div, div_eq_one, map_pow, map_pow]; exact Units.ext (o g))
  let t : (I →* ℂ_[p]ˣ) →* End ℂ_[p] (I → U → ℂ_[p]) := ⟨⟨fun g => LinearMap.pi fun η => (g η : ℂ_[p]) • LinearMap.proj η, by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩
  have ht : ∀ g z η, t g z η = (g η : ℂ_[p]) • z η := fun _ _ _ => rfl
  have : FiniteDimensional ℂ_[p] (blockCocycles θ) := Module.Finite.iff_fg.2 (fg_pi fun η => Module.Finite.iff_fg.1 (fd _))
  have : ∀ i, FiniteDimensional ℂ_[p] (A i) := fun i => finiteDimensional_of_le (az i)
  have mt : ∀ i, ∀ m ∈ M, ∀ u ∈ A i, u ∘ σ m - u ∈ TwistedCoboundaries (e (τ i)) := fun i m o u w => mem_coboundaries_of_comp_eq_zero_of_finiteIndex jP _ (sub_mem (zk (ec _).1 m u (az i w)) (az i w))
    (funext fun y => sub_eq_zero.2 ((congrArg u (eP ⟨m, o⟩ y).symm).trans (congrFun (fP ⟨m, o⟩ _ (comp_mem_cocycles₂ jP cP (e1 _) (az i w))) y)))
  have rk : ∀ (k : M) z, blockSumOnSubgroup θ jP ω (a k z) = blockSumOnSubgroup θ jP ω z ∘ σP k := fun k z => blockSumOnSubgroup_comp (eP k) z
  have lf : ∀ (β : K →₀ ℂ_[p]) z η, (β.sum fun k c => c • a k) z η = (β.sum fun k c => c • a' k) (z η) := fun β z η => by simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]; rfl
  obtain ⟨X, x1, x2, x3, x4, x5, x6⟩ := g8_x8 x8 p M t a a' (fun i => (Units.coeHom _).comp (MonoidHom.eval (τ i))) S v (fun i => TwistedCoboundaries (e (τ i))) A
    ((IsPGroup.iff_card.1 pI).elim fun _ o => .of_card (cd.trans o)) bz (fun i => (hA i).1.1.1) (fun i => (hA i).1.2)
    (fun g => ⟨fun z m => mem_blockCocycles_iff.2 fun η => smul_mem _ _ (mem_blockCocycles_iff.1 m η), fun z m => mem_blockCoboundaries_iff.2 fun η => smul_mem _ _ (mem_blockCoboundaries_iff.1 m η)⟩) (fun k => ⟨aZ k, aB k⟩)
    (fun i k => ⟨(hA i).1.1.2.2 _ ⟨k, rfl⟩, (sz (ec _).1).2.2.2 _ ⟨k, rfl⟩⟩) (fun _ _ => rfl) (fun k => by
      obtain ⟨b, b1, b2⟩ := le _ ⟨k, rfl⟩
      choose f hf using fun x : b.support => b1 x.2
      refine ⟨∑ x : b.support, b x • a (f x), sum_mem fun x _ => smul_mem _ _ (subset_span ⟨_, (f x).2, rfl⟩), fun z m => mem_blockCoboundaries_iff.2 fun η => ?_⟩
      simpa only [Pi.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, ha, hf, Finsupp.sum, ← Finset.sum_coe_sort b.support] using b2 η _ (mem_blockCocycles_iff.1 m η)) mt
    (fun i X b c d f => (hA i).2 ⟨⟨b, c.trans (az i), by rintro _ ⟨k, rfl⟩; exact f k⟩, d⟩) D (fun _ _ _ => rfl)
    (fun i k u o => ⟨dz i k u o, fun z m => db i k u z m ▸ zero_mem _, fun w z m => mem_blockCoboundaries_iff.2 (fa i fun η => by
      obtain ⟨s, rfl⟩ := mem_coboundaries_iff_exists_smul.1 w
      have := smul_mem _ s (sub_mem (comp_mem_coboundaries (σ k) ((cσ k).2 _ ((ec _).1.mul (cθ η))) (p1 i η (z η))) (p1 i η (z η ∘ σ k)))
      rw [hD', bk (ec _).1 k _ w, ← hτ, map_smul]
      convert this using 1
      ext; simp; ring)⟩)
    (fun i u g => LinearMap.ext fun z => funext (fa i fun η => by simp [ht, hS, mul_smul])) (fun i => by
      obtain ⟨b, m, b1, b2⟩ := exists_separating_element_family (R := Algebra.adjoin _ (Set.range a')) (S' := fun o : Option T => o.elim ⊥ fun i => TwistedCoboundaries (e (τ i))) (S := fun o => o.elim (span _ {1}) fun i => ContinuousTwistedCocycles (e (τ i)))
        (by rintro (_ | i); exacts [fun _ _ x m => by rw [m, map_zero]; rfl, (isStableSubspace_adjoin_iff ha').2 (sz (ec _).1).2.2.2])
        (by rintro (_ | i); exacts [(isStableSubspace_adjoin_iff ha').2 fun k _ x m => (mem_span_singleton.1 m).elim fun s o => mem_span_singleton.2 ⟨s, o ▸ rfl⟩, (isStableSubspace_adjoin_iff ha').2 (sz (ec _).1).1.2.2]) {some i} (Finset.univ.erase (some i)) (by
          simp only [Finset.mem_singleton, forall_eq, Finset.mem_erase]
          rintro (_ | j) o
          exacts [exists_mem_adjoin_annihilating_constants ha' (sz (ec _).1) (n1 i), exists_separating_of_onlyTrivialCommonConstituent ha' (sz (ec _).1) (sz (ec _).1) (n1 i) (d1 i j fun u => o.1 (congrArg _ u))])
      obtain ⟨β, rfl⟩ := (mem_adjoin_range_iff_exists_finsupp a').1 m
      refine ⟨β, by simpa [Finsupp.sum, ha'] using congrFun (b1 none (by simp) 1 (subset_span rfl)) 1, fun j u o => ?_⟩
      split_ifs with w
      exacts [w ▸ b2 _ (Finset.mem_singleton_self _) u (w ▸ az j o), by rw [sub_zero]; exact b1 (some j) (by simpa using w) u (az j o)]) (fun i ζ => by
      obtain ⟨b, m, b1, b2⟩ := exists_separating_element_family (R := Algebra.adjoin _ (Set.range a')) (fun η => (isStableSubspace_adjoin_iff ha').2 (sz (cθ η)).2.2.2) (fun η => (isStableSubspace_adjoin_iff ha').2 (sz (cθ η)).1.2.2)
        (Finset.univ.filter fun η => ∀ g : I →* ℂ_[p]ˣ, ((g ^ p) η : ℂ_[p]) = ζ (g ^ p)) (Finset.univ.filter fun η => ∀ g : I →* ℂ_[p]ˣ, ((g ^ p) η : ℂ_[p]) = (g ^ p) (τ i) * ζ (g ^ p)) fun η u η' w =>
          sep i η η' (du _ _ fun g => by rw [(Finset.mem_filter.1 w).2, map_mul, Units.val_mul, (Finset.mem_filter.1 u).2])
      obtain ⟨β, rfl⟩ := (mem_adjoin_range_iff_exists_finsupp a').1 m
      have k : ∀ (ξ : (I →* ℂ_[p]ˣ) → ℂ_[p]) z, (∀ g, t (g ^ p) z - ξ g • z ∈ blockCoboundaries θ) → ∀ η, (∀ g : I →* ℂ_[p]ˣ, ((g ^ p) η : ℂ_[p]) = ξ g) ∨ z η ∈ TwistedCoboundaries (θ η) := fun ξ z o η => or_iff_not_imp_left.2 fun u => by
        obtain ⟨g, u⟩ := not_forall.1 u
        exact (smul_mem_iff _ (sub_ne_zero.2 u)).1 (sub_smul _ (ξ g) (z η) ▸ mem_blockCoboundaries_iff.1 (o g) η)
      have s := fun η => (isStableSubspace_adjoin_iff ha').2 (sz (cθ η)).2.2.2 _ m
      refine ⟨β.sum fun k c => c • a k, sum_mem fun k _ => smul_mem _ _ (subset_span ⟨k, rfl⟩), fun z m => ⟨fun o => mem_blockCoboundaries_iff.2 fun η => ?_, fun o => mem_blockCoboundaries_iff.2 fun η => ?_⟩⟩
      · rw [Pi.sub_apply, lf]
        exact (k _ z o η).elim (fun u => b2 η (Finset.mem_filter.2 ⟨Finset.mem_univ _, u⟩) _ (mem_blockCocycles_iff.1 m η)) fun u => sub_mem (s η _ u) u
      · rw [lf]
        exact (k _ z o η).elim (fun u => b1 η (Finset.mem_filter.2 ⟨Finset.mem_univ _, u⟩) _ (mem_blockCocycles_iff.1 m η)) (s η _))
    (blockCocycles θ ⊓ W.comap (blockSumOnSubgroup θ jP ω)) (le_inf bz fun z m => st.1 (blockSumOnSubgroup_mem_coboundaries m)) inf_le_left w3 (fun o => n.2 (le_antisymm st.2.1 fun c m => (sur c m).elim fun z u => u.2 ▸ (o u.1).2))
    (fun k o z m => ⟨aZ k z m.1, mem_comap.2 (rk ⟨k, o⟩ z ▸ st.2.2 _ ⟨_, rfl⟩ _ m.2)⟩) (fun b o z m => by
      refine ⟨sum_mem fun k _ => smul_mem _ _ (sum_mem fun i _ => dz i _ _ (hA i).1.2 z m.1), mem_comap.2 ?_⟩
      have md : ∀ c : P → ℂ_[p], ((b.mapDomain σP).sum fun k t => t • c ∘ k) = b.sum fun k t => t • c ∘ σP k := fun c => Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])
      have mr : ∀ z, ((b.mapDomain σP).sum fun k t => t • blockSumOnSubgroup θ jP ω z ∘ k) = blockSumOnSubgroup θ jP ω (b.sum fun k c => c • a k z) := fun z => by rw [md]; simp only [Finsupp.sum, map_sum, map_smul, rk]
      have q : ∀ i, (e (τ i)).comp jP * ω = ω := fun i => by rw [(ec _).2, one_mul]
      choose s s1 s2 using fun i => exists_blockSumOnSubgroup_eq_smul (hτ i) (hS i) (p2 i) (j := jP) (ω := ω) (o z m.1)
      simp only [q] at s2
      obtain ⟨s', s3⟩ := mem_coboundaries_iff_exists_smul.1 (blockSumOnSubgroup_mem_coboundaries (j := jP) (ω := ω) (o z m.1))
      have s4 : ∀ i, s i = s' := fun i => smul_left_injective _ (fun o => ω1 (DFunLike.ext' (sub_eq_zero.1 o))) ((s1 i).symm.trans s3.symm)
      have := h (b.mapDomain σP) ⟨fun k u => (Finset.mem_image.1 (Finsupp.mapDomain_support u)).elim fun k u => ⟨k, u.2⟩, fun c u => by obtain ⟨y, w, rfl⟩ := sur c u; rw [mr]; exact blockSumOnSubgroup_mem_coboundaries (o y w)⟩ _ m.2
        (blockSumOnSubgroup θ jP ω (∑ i, S i (v i) z)) s' (by
          rw [map_sum]
          refine isCupProductPrimitive_sum _ (v := fun i => v i ∘ jP) (c := fun _ => blockSumOnSubgroup θ jP ω z) (fun i _ => ?_) fun x y => by rw [Finset.sum_apply, Finset.sum_mul]
          have := isCupProductPrimitive_blockSumOnSubgroup (hτ i) (hS i) cP (ω := ω) fun η => p0 i η _ (az i (hA i).1.2) _ (mem_blockCocycles_iff.1 m.1 η)
          rwa [q, (ec _).2] at this) ((mr z).trans s3.symm)
      simp only [s4] at s2
      rw [mr, Finset.sum_mul, Finset.smul_sum, Finset.sum_congr rfl fun i _ => (s2 i (v i)).symm] at this
      choose κ hκ using fun (k : M) i => mem_coboundaries_iff_exists_smul.1 (mt i k k.2 _ (hA i).1.2)
      have u := sum_mem (S := W) (t := b.support) fun k _ => smul_mem _ (b k) (sum_mem (t := Finset.univ) fun i _ => smul_mem _ (κ k i) (show blockSumOnSubgroup θ jP ω (S i (⇑(e (τ i)) - 1) (a k z)) ∈ W from by
        have := blockSumOnSubgroup_primitive_add_mem_coboundaries (hτ i) (hS i) (p1 i) (j := jP) (ω := ω) (a k z)
        rw [q] at this
        exact (Submodule.add_mem_iff_left _ (rk k z ▸ st.2.2 _ ⟨_, rfl⟩ _ m.2)).1 (st.1 this)))
      convert sub_mem this u using 1
      simp only [hD, show ∀ (k : M) i, v i ∘ σ k = v i + κ k i • (⇑(e (τ i)) - 1) from fun k i => by rw [hκ, add_sub_cancel], Finsupp.sum, map_sum, map_smul, map_sub, map_add, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.sub_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add, Finset.smul_sum, sub_sub]
      rw [Finset.sum_comm (s := Finset.univ)])
  have gr : ∀ η, ∀ z ∈ X, blockProjection₂ θ jO ((θ η).comp jO) z ∈ X := fun η => submodule_le_of_eigenvectors_mem t p (W' := X.comap _) (fun g z m => (x5 z m).2 g) fun ζ z m o => mem_comap.2 (by
    by_cases u : blockProjection₂ θ jO ((θ η).comp jO) z = 0
    · rw [u]; exact zero_mem _
    obtain ⟨η₀, u⟩ := Function.ne_iff.1 u
    rw [blockProjection_apply] at u
    split_ifs at u with w
    · convert m
      funext η'
      rw [blockProjection_apply]
      split_ifs with w'
      · rfl
      · exact (by_contra fun y => w' (((pw _ _).1 (du _ _ fun g => (smul_left_injective _ y (congrFun (o g) η')).trans (smul_left_injective _ u (congrFun (o g) η₀)).symm)).trans w) : z η' = 0).symm
    · exact (u rfl).elim)
  have ri := fun η z => blockProjection_mem_blockCoboundaries θi nO (oO η) (z := z)
  refine (ct (fun ω => X.map (blockSumOnSubgroup θ jO ω)) fun η => ⟨⟨span_le.2 ?_, ?_, ?_⟩, fun i => ?_⟩).elim (fun o => x3 fun z m => mem_blockCoboundaries_iff.2 fun η => ?_) fun o => x4 fun z m => ?_
  · rintro _ rfl; exact ⟨_, x1 (mem_blockCoboundaries_iff.2 (sg (F := TwistedCoboundaries) η _ (sub_one_mem_coboundaries _))), blockSumOnSubgroup_single rfl _⟩
  · rintro _ ⟨z, m, rfl⟩; exact blockSumOnSubgroup_mem_cocycles cO (x2 m)
  · rintro _ ⟨k, rfl⟩ _ ⟨z, m, rfl⟩; exact ⟨_, (x5 z m).1 k, blockSumOnSubgroup_comp (eO k) z⟩
  · obtain ⟨S', o⟩ := x6 i
    exact splitting_on_subgroup_of_splitting_on_blocks (hτ i) (hS i) (p0 i) (p1 i) (p2 i) cO θi nO (oO η) (τ1 i) eO (hA i).1.1 ha x1 x2 (gr η) aZ aB (fun k u _ z m => hD i k u z ▸ db i k u z m ▸ zero_mem _) o
  · simpa [blockProjection_apply] using mem_blockCoboundaries_iff.1 (ri η z (x2 m) ((o η).le ⟨z, m, rfl⟩)) η
  · rw [← Finset.univ_sum_single z]
    refine sum_mem fun η _ => ?_
    have u := mem_blockCocycles_iff.2 (sg (F := ContinuousTwistedCocycles) η _ (mem_blockCocycles_iff.1 m η))
    obtain ⟨w, w1, w2⟩ := (o η).ge (blockSumOnSubgroup_mem_cocycles cO u)
    have := add_mem (x1 (ri η _ (sub_mem u (x2 w1)) (by rw [map_sub, w2, sub_self]; exact zero_mem _))) (gr η w w1)
    rwa [map_sub, sub_add_cancel, show blockProjection₂ θ jO _ (Pi.single η (z η)) = Pi.single η (z η) from funext fun η' => by
      rw [blockProjection_apply]; split_ifs with y; exacts [rfl, by rw [Pi.single_eq_of_ne fun c : η' = η => y (by rw [c])]]] at this
end ProPGrothendieck.VirtuallySolubleAction
