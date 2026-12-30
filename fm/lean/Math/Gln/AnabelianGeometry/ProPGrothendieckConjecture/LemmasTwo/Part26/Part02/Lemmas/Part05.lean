import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ LocalGaloisTower)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt NormsSupportedOn)
open ProPGrothendieck.CurveTowers.R (PadicElementCondition)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) (ζ : ℕ → Qb p) (N : Subfield X.T.KK) (Φ : RingAut X.T.KK) (c : MulAut X.P) (H : OpenSubgroup X.P) (M : ℕ)
def Mb2 : Prop := ∃ (w : _) (D : _) (ϱ : ℕ → Qb p) (S : _) (τ : X.P →* Multiplicative ℤ_[p]) (I : Subgroup X.P) (b c₀ c₁ : Qb p) (ν 𝓃 C : ℕ) (E : _) (ξ : _) (H₀ : OpenSubgroup X.P), I = X.TowerInertiaSet w ∧ ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ H ∧ (∀ d ∈ H₀, c d ∈ H₀) ∧ IsCircleWithCoordinate X w D N Φ H₀ S b (ν * M) ∧ Continuous τ ∧ ¬ p ∣ 𝓃 ∧
  ‖ϱ 0‖ < 1 ∧ (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ (p ^ 3 * (𝓃 + 1)) ∧ (∀ k, ϱ (k + 1) ^ p = ϱ k ∧ (∃ y, Km X.T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ w (y ^ p ^ k - 1 - ϱ 0 • S) < ‖ϱ 0‖) ∧
    (H.toSubgroup ⊓ LevelSubgroupAt τ k).index = ν * (H.toSubgroup ⊓ LevelSubgroupAt τ k).relIndex I) ∧ (∃ t ∈ I, ClassWithFormAndTowers₂ X w D ζ τ t ((c₁ * ϱ 0 ^ (𝓃 + 1)) • S ^ 𝓃) (‖ϱ 0‖ ^ (𝓃 + 1))) ∧ ‖c₁‖ = 1 ∧ FixedClassesDetectConjugation c τ I H ∧
  IsFixedClass c H E ∧ ‖c₀‖ ≤ 1 ∧ (p : ℝ)⁻¹ ≤ ‖c₀‖ ^ 8 ∧ RotatesByRootOfOrder X Φ (c₀ / b) 1 ∧ ClassHasFormWithBound X w D ζ H E (c₀ • ξ) ‖c₀‖ ∧ w (ξ ^ p ^ C - (S ^ (2 * X.g - 2) - 1) ^ p ^ C) < 1
end
def BR2 : Prop := ForallTowerAutomorphismLayerData fun p _ X ζ N Φ c H => ∀ M u, 2 * X.g - 2 = M * p ^ u → (∀ n ≠ 0, ¬ p ∣ n → ∃ b, RotatesByRootOfOrder X Φ b n) → Mb2 X ζ N Φ c H M → ∃ O ≤ H, IsBallOfFixedClasses X c O.toSubgroup (ClassWithTowersOverLayerForm X N · (O.toSubgroup.index * (2 * X.g - 2)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.B

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.X.E
open ProPGrothendieck.CurveTowers.T.B (exists_continuous_monoidHom_of_additiveOn additiveOn_of_continuous_monoidHom conj_action_pow_apply abv_sub_one_le_of_abv_pow_pow_sub_one_le)
open AbsoluteGrothendieck.L0 (Qb)
theorem abv_add_one_pow_prime_pow_sub_lt_one {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vp : v p < 1) {a : F} (h : v a ≤ 1) (u : ℕ) : v ((a + 1) ^ p ^ u - 1 - a ^ p ^ u) < 1 := by
  let O : Subring F := { carrier := {a | v a ≤ 1}, mul_mem' := fun a b => (map_mul v _ _).trans_le (mul_le_one₀ a (v.nonneg _) b), one_mem' := v.map_one.le
                         add_mem' := fun a b => (na _ _).trans (max_le a b), zero_mem' := v.map_zero.trans_le zero_le_one, neg_mem' := fun a => (v.map_neg _).trans_le a }
  obtain ⟨r, e⟩ : ∃ r : O, (⟨a, h⟩ + 1 : O) ^ p ^ u = ⟨a, h⟩ ^ p ^ u + 1 ^ p ^ u + p * r := (exists_add_pow_prime_pow_eq hp.out (⟨a, h⟩ : O) 1 u).elim fun r e => ⟨_, by simpa only [mul_assoc] using e⟩
  rw [show (a + 1) ^ p ^ u = a ^ p ^ u + 1 + p * r by simpa using congrArg Subtype.val e, show ∀ x y : F, x + 1 + y - 1 - x = y from fun _ _ => by ring, map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) r.2).trans_lt vp
open T.L in
theorem leadingTerms_cd' (d1 : L.D1) (cd : L.CircleCoreStatement) : ForAllCyclicTowers fun p _ Y T v D ζ ϱ τ T₀ m => ∀ S w 𝓃, m = D S → L.CircleCoordinateLeadingForm T v ζ ϱ τ T₀ S w 𝓃 (CurveTowers.X.L.Q0 T v D ζ ϱ τ S w 𝓃) → ∀ N (B : Set T.KK) n₁ (ω : Qb p) (W : ℕ → ResidueDisc₂ T.KK) c₀ (H : OpenSubgroup Y.Q) E φ (c : MulAut Y.Q) n u C
    (𝓖 : ℕ → AddSubgroup (Y.Q → ℤ_[p])), IsPrimitiveRoot ω n₁ → ¬ p ∣ n₁ → CircleFieldAndGroup T v N (W '' Set.Iio n₁) → (∀ j : ℕ, L.LeadingTermHasZeroOfOrder T v D ζ S c₀ (ω ^ j) n (u + C) C (H.toSubgroup.comap (c ^ j).toMonoidHom) (E ∘ ⇑(c ^ j)) ∧ S - algebraMap _ _ (ω ^ j) ∈ B ∧
      CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D (W j) (S - algebraMap _ _ (ω ^ j)) ∧ L.ActsOnGroupBy T v N (φ ^ j) (c ^ j) ∧ ⇑(φ ^ j) '' LocalDiscRegularFunctions T (W j) = LocalDiscRegularFunctions T (W 0) ∧ ∀ d, τ ((c ^ j) d) = τ d ∧ ∀ k, d ∈ CyclicTowerLevel₂ τ k → w k ((c ^ j) d) = w k d) → Monotone 𝓖 → E ∈ 𝓖 0 → (∀ k a, (cj T₀ ^ a) (w k) ∈ 𝓖 k) →
    (∀ γ ∉ H, τ γ = 1 → ∃ k, ∃ G ∈ 𝓖 k, ∃ a ∈ H.toSubgroup.normalCore, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ k) G ∧ τ a = 1 ∧ G (γ * a * γ⁻¹) ≠ G a) → ∃ b, ∃ G ∈ 𝓖 b, ∃ l : ↥(H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p], (∀ d, (l d).toAdd = G d) ∧
      ∀ n' ≤ n₁ * p ^ u * (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b).index, ∃ f : Fin n' → ℕ, L.OneOrbitOfSimpleZeros T v D ζ l N B (L.MapConjugates N (φ ^ f ·)) fun x y => ∃ G ∈ 𝓖 b, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) G ∧ G x ≠ G y := by
  intro p _ Y T v D x ζ O a1 a2 a3 a4 a5 a6 a7 ϱ τ T₀ m b1 b2 b3 b4 b5 b6 b7 S e w o c N B n₁ ω W c₀ H E φ 𝒹 n u' C 𝓖 f3 pm cz h mg e0 wg gc
  have : NeZero n₁ := ⟨fun o => pm (o ▸ dvd_zero _)⟩
  have := cd p Y T v D x ζ O a1 a2 a3 a4 a5 a6 a7 ϱ τ T₀ m b1 b2 b3 b4 b5 b6 b7 S e w o ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, d1 p Y T v D x ζ O a1 a2 a3 a4 a5 a6 a7 ϱ τ T₀ m b1 b2 b3 b4 b5 b6 b7 S e w o c⟩
    N B (Fin n₁) 0 (ω ^ ·.1) (W ·.1) c₀ (fun j => H.comap (𝒹 ^ j.1).toMonoidHom (h j).2.2.2.1.1) (fun j => E ∘ ⇑(𝒹 ^ j.1)) (φ ^ ·.1) (𝒹 ^ ·.1) n n₁ _ C 𝓖 (fun i j o => Fin.ext (f3.pow_inj i.2 j.2 o)) pm
    (by rwa [show (fun j : Fin _ => W j.1) = W ∘ Fin.val from rfl, Set.range_comp, Fin.range_val]) fun j => let ⟨a, b, c, d, e, f⟩ := h j
      ⟨by rw [pow_right_comm, f3.pow_eq_one, one_pow], a, b, c, d, e, fun x => ⟨(f x).1, .rfl, fun _ => rfl, (f x).2⟩⟩
  obtain ⟨b, G, g, l, u, z⟩ := this mg e0 wg gc
  exact ⟨b, G, g, l, u, fun n' k => (z n' (by rw [Nat.card_fin, pow_add, ← mul_assoc, mul_right_comm]; exact Nat.mul_le_mul_right _ k)).elim fun f y => ⟨fun i => f i, y⟩⟩
set_option maxHeartbeats 1600000 in
theorem t1_br2 (st : ST) (sM : H.InertiaFieldSmooth) (lt : LocalTowerFormsPass) (b1 : B1) (b3 : B3) (lf : LF) (d1 : L.D1) (cd : L.CircleCoreStatement) : BR2 := by
  rintro p hp 𝒳 ζ N Φ 𝒸 H hζ ph cH M μ hM tu ⟨v, D, ϱ, X, τ₀, I, b, c₀, a₁, ν, n, C, E₀, ξ, H₀, hI, KH, cH₀, mq, cτ, pn, r1, r6, r3, ⟨t₀, tI, E', ⟨t1, hk⟩, e', he', i₄⟩, i₁, g9, g₀, c1, c2, ⟨b₀, ω₀, u1, u2, u3⟩, ⟨e₁, h₀, ld₁⟩, lx⟩
  obtain ⟨B, B1, B2, lf⟩ := lf p 𝒳 ζ N Φ 𝒸 H₀ hζ ph cH₀ _ rfl tu
  obtain ⟨⟨c⟩, lt⟩ := lt p 𝒳 ζ N Φ 𝒸 H₀ hζ ph cH₀ v D X b _ I B mq hI B1 B2
  replace b1 := b1 p 𝒳 ζ N Φ 𝒸 H₀ hζ ph cH₀ v D X b _ I B mq hI B1 B2 c
  replace b3 := b3 p 𝒳 ζ N Φ 𝒸 H₀ hζ ph cH₀ v D X b _ I B mq hI B1 B2 c
  obtain ⟨gs, dx, pm, bN, ⟨b', ω', -, u4, u5⟩, wΦ, -⟩ := mq
  obtain ⟨md, ac, te, kn⟩ := ph
  obtain ⟨I', e, cI, -, kv, cj, -⟩ := sM p 𝒳 v X gs
  rw [← hI] at e kv
  rw [e] at cI
  obtain ⟨⟨na, vc⟩, vx⟩ := gs
  replace vx : v X = 1 := by simpa using vx 0
  have m0 : ν * M ≠ 0 := fun o => pm (o ▸ dvd_zero _)
  have b0 : b ≠ 0 := fun o => by simp [o, CurveTowers.R.r2_n1 m0 u4.pow_eq_one] at u5
  have p3 : 3 ≤ p := hp.out.two_le.lt_of_ne' 𝒳.odd
  have n2 : 1 ≤ n := Nat.pos_of_ne_zero fun o => pn (o ▸ dvd_zero _)
  have r2 := r6.trans (pow_le_pow_of_le_one (norm_nonneg _) r1.le ((Nat.pow_le_pow_right hp.out.pos (Nat.le_succ 2)).trans (Nat.le_mul_of_pos_right _ n.succ_pos)))
  obtain ⟨inn, fm, lt⟩ := lt c
  obtain ⟨q1, q2, q3, q4, -⟩ := c.ok
  let V : ℕ → OpenSubgroup 𝒳.P := fun k => ⟨LevelSubgroupAt τ₀ k, isOpen_level_of_continuous cτ⟩
  have l0 {k d} (o : τ₀ d = 1) : d ∈ LevelSubgroupAt τ₀ k := mem_level_iff_pow_dvd.2 (by simp [o])
  have KV (k) : ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ LevelSubgroupAt τ₀ k := fun d m => have : H₀.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    l0 (continuous_hom_eq_one_on_kn (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H₀.toSubgroup.normalCore_isClosed H₀.isClosed)) (τ₀.comp (Subgroup.subtype _)) (cτ.comp continuous_subtype_val) ⟨d, Subgroup.map_subtype_le _ m⟩ m)
  generalize ProPQuotientKernel p H₀.toSubgroup.normalCore = K at *
  have ct (d) : τ₀ (𝒸 d) = τ₀ d := by simpa [mul_inv_eq_one] using continuous_hom_eq_one_on_kn isOpen_univ (τ₀.comp (⊤ : Subgroup _).subtype) (cτ.comp continuous_subtype_val) ⟨_, trivial⟩ (kn d)
  have cL (k) : ∀ d ∈ H.toSubgroup ⊓ LevelSubgroupAt τ₀ k, 𝒸 d ∈ H.toSubgroup ⊓ LevelSubgroupAt τ₀ k := fun d m => ⟨cH d m.1, mem_level_iff_pow_dvd.2 (ct d ▸ mem_level_iff_pow_dvd.1 m.2)⟩
  have fL (k) (E : 𝒳.P → ℤ_[p]) (h : ContinuousOn E (LevelSubgroupAt τ₀ k) ∧ ∀ a ∈ LevelSubgroupAt τ₀ k, ∀ b ∈ LevelSubgroupAt τ₀ k, E (a * b) = E a + E b) : IsFixedClass 𝒸 (LevelSubgroupAt τ₀ k) E := ⟨h.1, fun a m => have o := mem_level_iff_pow_dvd.2 (ct a ▸ mem_level_iff_pow_dvd.1 m); ⟨o, (exists_continuous_monoidHom_of_additiveOn h).elim fun f u => by
    have := continuous_hom_eq_one_on_kn (isOpen_level_of_continuous cτ) f u.1 (⟨_, o⟩ * ⟨a, m⟩⁻¹) (((st p 𝒳 ⊤).2.1 (V k) le_top (isOpenNormalOfPrimePowerIndex_subgroupOf (O := LevelSubgroupAt τ₀ k) (isOpen_level_of_continuous cτ) fun u _ => ⟨k, mem_level_iff_pow_dvd.2 (by simp)⟩)).ge (kn a))
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    rw [← u.2 ⟨_, o⟩, this, u.2], h.2 a m⟩⟩
  have cm (d a) : 𝒳.T.af (𝒸 d) (Φ a) = Φ (𝒳.T.af d a) := (RingEquiv.congr_fun (ac.2.2.1 d) a).symm
  obtain ⟨g, g1, g2⟩ : ∃ g, τ₀ g = 1 ∧ ∀ a, v (𝒳.T.af g (Φ a)) = v a := by
    have f : ∀ a ∈ fx (Qb p) 𝒳.T.af ⊤, v (Φ.symm a) = v a := Φ.surjective.forall.2 fun a m => by
      rw [Φ.symm_apply_apply, wΦ a ((tower_mem_fixedField_iff _ _ _).2 fun d _ => Φ.injective ((cm d a).symm.trans ((tower_mem_fixedField_iff _ _ _).1 m _ trivial)))]
    obtain ⟨d, o⟩ := cj (v.comp (f := Φ.symm.toRingHom) Φ.symm.injective) f ⟨fun x y => (congrArg v (map_add Φ.symm x y)).trans_le (na _ _), fun a => (f _ (IntermediateField.algebraMap_mem _ a)).trans (vc a)⟩
    obtain ⟨i, m, u⟩ : (τ₀ d).toAdd ∈ (toAdd ∘ τ₀) '' I := PadicInt.denseRange_natCast.induction_on (p := (· ∈ (toAdd ∘ τ₀) '' I)) _ (cI.isCompact.image (continuous_toAdd.comp cτ)).isClosed fun k => ⟨t₀ ^ k, pow_mem tI k, by simp [show τ₀ t₀ = _ from t1]⟩
    exact ⟨i⁻¹ * d, by rw [map_mul, map_inv, toAdd.injective u, inv_mul_cancel], fun a => by rw [map_mul, RingAut.mul_apply, kv (inv_mem m), ← o]; exact congrArg v (Φ.symm_apply_apply a)⟩
  have gI (d : I) : g * 𝒸 d * g⁻¹ ∈ I := hI.ge ((𝒳.T.af g).surjective.forall.2 (Φ.surjective.forall.2 fun a m => by
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, RingAut.mul_apply, cm, ← map_sub, ← map_sub, g2]; exact hI.le d.2 a (g2 a ▸ m)))
  have mO (J : OpenSubgroup 𝒳.P) (k : K ≤ J) (d) : c.π d ∈ (J.toSubgroup.subgroupOf I).map c.π ↔ d.1 ∈ J := by
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self (f := c.π) (H := J.toSubgroup.subgroupOf I) fun d o => ?_]; rfl
    obtain ⟨x, m, e⟩ := exists_mem_closed_subgroup_eq_of_fixes 𝒳.T.lin.2 J.toSubgroup J.isClosed (𝒳.T.af d) fun z hz => by
      obtain ⟨a, rfl⟩ : ∃ a, c.ι a = z := q3.ge ((tower_mem_fixedField_iff _ _ _).2 fun d m => hz d (k m))
      rw [← (q4 a).1, o, map_one, RingAut.one_apply]
    exact show d.1 ∈ J.toSubgroup from 𝒳.T.inj e ▸ m
  have eO : ∀ (J : OpenSubgroup 𝒳.P) O, K ≤ J → (∀ d, c.π d ∈ O ↔ d.1 ∈ J) → O = (J.toSubgroup.subgroupOf I).map c.π := fun J O k h => SetLike.ext (q2.forall.2 fun d => (h d).trans (mO J k d).symm)
  have nr : ∀ {O : Subgroup c.Y.Q} {e' : O →* Multiplicative ℤ_[p]} {a ξ ρ}, (∃ ξ', v (c.ι ξ' - ξ) < ρ ∧ T.L.IsLocalLeadApproximation c.T c.v c.D' ζ e' ξ' ρ) → c.ι a = ξ → T.L.IsLocalLeadApproximation c.T c.v c.D' ζ e' a ρ := by
    rintro O e' a _ ρ ⟨ξ', h, k⟩ rfl
    refine ⟨k.1, k.2.mono fun m o y ky => ?_⟩
    rw [← sub_add_sub_cancel _ ξ', (q4 _).2.1, map_add]
    exact (na _ _).trans_lt (max_lt ((q4 _).2.1 ▸ o y ky) (by rwa [map_sub]))
  let dn : (𝒳.P → ℤ_[p]) → c.Y.Q → ℤ_[p] := fun E d => E (Function.surjInv q2 d).1
  have tr : ∀ (J : OpenSubgroup 𝒳.P) E O, K ≤ J → IsFixedClass 𝒸 J E → (∀ d, c.π d ∈ O ↔ d.1 ∈ J) → T.L.LocalSubgroupMapCondition O (dn E) ∧ (∀ d : I, d.1 ∈ J → dn E (c.π d) = E d) ∧
      ∀ (f : J.toSubgroup →* Multiplicative ℤ_[p]) ξ ρ, (∀ d, (f d).toAdd = E d) → IsLeadApproximation 𝒳.T v D ζ f ξ ρ → ∃ f' : O →* Multiplicative ℤ_[p], (∀ d, (f' d).toAdd = dn E d) ∧ ∃ ξ', v (c.ι ξ' - ξ) < ρ ∧ T.L.IsLocalLeadApproximation c.T c.v c.D' ζ f' ξ' ρ := fun J E O j gl h => by
    obtain ⟨f, cf, hf⟩ := exists_continuous_monoidHom_of_additiveOn ⟨gl.1, fun a m => (gl.2 a m).2.2⟩
    obtain ⟨-, -, -, f', cf', a, -, b⟩ := lt J f O j cf (eO _ O j h)
    have s := Function.surjInv_eq q2
    have k : ∀ d, (f' d).toAdd = dn E d := fun d => by rw [a _ d ⟨_, (h _).1 ((s d).symm ▸ d.2)⟩ (s d).symm rfl, hf]
    refine ⟨additiveOn_of_continuous_monoidHom cf' k, fun d m => ?_, fun f₁ ξ ρ o ld => ⟨f', k, b ξ ρ ((MonoidHom.ext fun d => toAdd.injective ((o d).trans (hf d).symm) : f₁ = f) ▸ ld)⟩⟩
    rw [← k ⟨_, (h d).2 m⟩, a d _ ⟨_, m⟩ rfl rfl, hf]
  clear_value dn
  have bx (d) : 𝒳.T.af d (b • X) = b • X := (tower_mem_fixedField_iff _ _ _).1 (md.2.2.1.le (subset_adjoin _ _ bN)) d trivial
  obtain ⟨X', xt, hX⟩ : X ∈ (fx (Qb p) c.T.af ⊤).map c.ι := fm ▸ inv_smul_smul₀ b0 X ▸ IntermediateField.smul_mem _ ((tower_mem_fixedField_iff _ _ _).2 fun d _ => bx d)
  replace hX : c.ι X' = X := hX
  obtain ⟨sm', φ, 𝒹, ω, Wd, f1, f2, f3, cz, ds⟩ := b1 X' g hX g2
  have dx' : c.D' X' = 1 := c.ι.injective (((q4 _).2.2.trans (hX ▸ dx)).trans (map_one c.ι).symm)
  obtain ⟨-, -, -, t', cτ', ht', kt', -⟩ := lt ⊤ (τ₀.comp (Subgroup.subtype _)) ⊤ le_top (cτ.comp continuous_subtype_val) (eO _ _ le_top fun d => iff_of_true trivial trivial)
  obtain ⟨τ, rfl⟩ : ∃ τ : c.Y.Q →* _, t' = τ.comp (⊤ : Subgroup _).subtype := ⟨t'.comp Subgroup.topEquiv.symm.toMonoidHom, MonoidHom.ext fun _ => rfl⟩
  have hτ : ∀ d : I, τ (c.π d) = τ₀ d := fun d => ht' d ⟨_, trivial⟩ ⟨_, trivial⟩ rfl rfl
  have ok : ∀ k (d : I), c.π d ∈ T.L.CyclicTowerLevel₂ τ k ↔ d.1 ∈ LevelSubgroupAt τ₀ k := fun k d => by rw [T.L.CyclicTowerLevel₂, Subgroup.mem_comap, hτ]; rfl
  let t : I := ⟨t₀, tI⟩
  let E (k) (d : 𝒳.P) := E' k ⟨d, trivial⟩
  have gw (k) : IsFixedClass 𝒸 (LevelSubgroupAt τ₀ k) (E k) := fL k _ ⟨(hk k).1.comp (continuous_id.subtype_mk _).continuousOn fun _ => id, fun a m b o => (hk k).2.1 ⟨a, trivial⟩ m ⟨b, trivial⟩ o⟩
  have trE := fun k => tr (V k) (E k) (T.L.CyclicTowerLevel₂ τ k) (KV k) (gw k) (ok k)
  have cv : ∀ k (a : ℕ) {d}, d ∈ LevelSubgroupAt τ₀ k → (t₀ ^ a)⁻¹ * d * t₀ ^ a ∈ LevelSubgroupAt τ₀ k := fun k a d m => Subgroup.Normal.conj_mem' inferInstance d m _
  have cp : ∀ (a : ℕ) F (d : I), (T.L.cj (c.π t) ^ a) F (c.π d) = F (c.π ((t ^ a)⁻¹ * d * t ^ a)) := fun a F d => by rw [conj_action_pow_apply, map_mul, map_mul, map_inv, map_pow]
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have pi : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans p1)
  have r0 : 0 < ‖ϱ 0‖ := norm_pos_iff.2 fun o => by rw [o, norm_zero, zero_pow (pow_ne_zero 2 hp.out.ne_zero)] at r2; exact r2.not_gt pi
  have r4 : (p : ℝ)⁻¹ < ‖ϱ 0‖ := r2.trans_lt (pow_lt_self_of_lt_one₀ r0 r1 (Nat.one_lt_pow two_ne_zero hp.out.one_lt))
  have r5 : ∀ k, ‖ϱ k‖ ^ p ^ k = ‖ϱ 0‖ := fun k => by
    induction k with
    | zero => simp
    | succ k i => rw [pow_succ', pow_mul, ← norm_pow, (r3 k).1, i]
  have ky : ∀ k, ∃ y, T.L.Km c.T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ c.v (y ^ p ^ k - 1 - ϱ 0 • X') < ‖ϱ 0‖ ∧ c.v (y - 1) ≤ ‖ϱ k‖ := fun k => by
    obtain ⟨y, a, b⟩ := (r3 k).2.1
    obtain ⟨y, rfl, a'⟩ := kt' k y a
    refine ⟨y, a', by rwa [(q4 _).2.1, map_sub c.ι, map_sub c.ι, map_pow c.ι, map_one c.ι, map_smul c.ι, hX], ?_⟩
    rw [(q4 _).2.1, map_sub, map_one]
    refine abv_sub_one_le_of_abv_pow_pow_sub_one_le (p := p) (k := k) na (norm_nonneg _) (r5 k ▸ r1.le) (by rw [r5, L.absoluteValue_p_eq_inv vc]; exact r4.le) ?_
    rw [r5, ← sub_add_cancel (_ - 1) (ϱ 0 • X)]
    exact (na _ _).trans (max_le b.le (by rw [Algebra.smul_def, map_mul, vc, vx, mul_one]))
  have c0 : 0 < ‖c₀‖ := norm_pos_iff.2 fun o => by rw [o, norm_zero, zero_pow (by norm_num)] at c2; exact c2.not_gt pi
  have oi := fun (J : OpenSubgroup 𝒳.P) k => (lt J 1 _ k continuous_const rfl).imp_right And.left
  let H' : OpenSubgroup c.Y.Q := ⟨_, (oi H KH).1⟩
  have mH : ∀ d, c.π d ∈ H'.toSubgroup ↔ d.1 ∈ H := mO _ KH
  clear_value H'
  have mb : ∀ b d, c.π d ∈ H'.toSubgroup ⊓ T.L.CyclicTowerLevel₂ τ b ↔ d.1 ∈ H ⊓ V b := fun b d => and_congr (mH d) (ok b d)
  let 𝓖 (k) : AddSubgroup (c.Y.Q → ℤ_[p]) := ⟨⟨⟨{F | ∃ E, IsFixedClass 𝒸 (H.toSubgroup ⊓ LevelSubgroupAt τ₀ k) E ∧ ∀ d : I, d.1 ∈ H.toSubgroup ⊓ LevelSubgroupAt τ₀ k → F (c.π d) = E d}, fun ⟨x, a, a'⟩ ⟨y, b, b'⟩ => ⟨x + y, ⟨a.1.add b.1, fun d m => ⟨cL k d m,
    congrArg₂ (· + ·) (a.2 d m).2.1 (b.2 d m).2.1, fun e o => (congrArg₂ (· + ·) ((a.2 d m).2.2 e o) ((b.2 d m).2.2 e o)).trans (add_add_add_comm ..)⟩⟩, fun d m => congrArg₂ (· + ·) (a' d m) (b' d m)⟩⟩, 0, ⟨continuousOn_const, fun d m => ⟨cL k d m, by simp⟩⟩, fun _ _ => rfl⟩,
    fun ⟨x, a, a'⟩ => ⟨-x, ⟨a.1.neg, fun d m => ⟨cL k d m, congrArg (-·) (a.2 d m).2.1, fun e o => (congrArg (-·) ((a.2 d m).2.2 e o)).trans (neg_add ..)⟩⟩, fun d m => congrArg (-·) (a' d m)⟩⟩
  obtain ⟨-, z₀, z₁⟩ := tr H E₀ _ KH g₀ mH
  obtain ⟨f₀, hf₀, ξ', x1, x2⟩ := z₁ e₁ _ _ h₀ ld₁
  have na' : IsNonarchimedean c.v := fun a b => by simp only [(q4 _).2.1, map_add]; exact na _ _
  have vc' (a : Qb p) : c.v (algebraMap _ _ a) = ‖a‖ := by rw [(q4 _).2.1, AlgHom.commutes, vc]
  have iso : ∀ d a, c.v (c.T.af d a) = c.v a := q2.forall.2 fun d a => by rw [(q4 _).2.1, (q4 _).2.1, (q4 a).1, kv d.2]
  replace lx : v (ξ ^ p ^ C - (X ^ M - 1) ^ p ^ (μ + C)) < 1 := by
    have a : v (X ^ M - 1) ≤ 1 := by rw [sub_eq_add_neg]; exact (na _ _).trans (by simp [vx])
    have := abv_add_one_pow_prime_pow_sub_lt_one na ((L.absoluteValue_p_eq_inv vc).trans_lt (r4.trans r1)) a μ
    rw [sub_add_cancel, ← pow_mul, ← hM] at this
    rw [← sub_add_sub_cancel, pow_add, pow_mul]
    exact (na _ _).trans_lt (max_lt lx (L.abv_pow_sub_pow_lt_one₂ na (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) a) this _))
  have hy : L.LeadingTermHasZeroOfOrder c.T c.v c.D' ζ X' c₀ 1 M (μ + C) C H' (dn E₀) := ⟨fun o => pm (o.mul_left _), c1, c2, c₀⁻¹ • ξ', ⟨f₀, hf₀, by rwa [smul_inv_smul₀ (norm_pos_iff.1 c0), dx', mul_one]⟩, by
    have a : v (c₀⁻¹ • c.ι ξ' - ξ) < 1 := by
      rwa [← inv_smul_smul₀ (norm_pos_iff.1 c0) ξ, ← smul_sub, Algebra.smul_def, map_mul, vc, norm_inv, inv_mul_lt_iff₀ c0, mul_one]
    simp only [inv_one, one_smul, (q4 _).2.1, map_sub c.ι, map_pow c.ι, map_one c.ι, map_smul c.ι, hX]
    rw [← sub_add_sub_cancel _ (ξ ^ p ^ C)]
    refine (na _ _).trans_lt (max_lt (L.abv_pow_sub_pow_lt_one₂ na ((pow_le_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero C hp.out.ne_zero)).1 ?_) a _) lx)
    rw [← map_pow, ← sub_add_cancel (ξ ^ p ^ C) _]
    exact (na _ _).trans (max_le lx.le (by rw [map_pow, sub_eq_add_neg]; exact pow_le_one₀ (v.nonneg _) ((na _ _).trans (by simp [vx]))))⟩
  have fc (a a') (o : Φ (algebraMap (Qb p) _ a) = algebraMap _ _ a') : φ (algebraMap _ _ a) = algebraMap (Qb p) _ a' := c.ι.injective ((f1 _).trans (by rw [AlgHom.commutes, o, 𝒳.T.lin.1]; exact (c.ι.commutes _).symm))
  have fp {a} (o : φ a = a) (j : ℕ) : (φ ^ j) a = a := pow_mem (show φ ∈ MulAction.stabilizer _ a from o) j
  have cb : 0 < ‖c₀ / b‖ := norm_pos_iff.2 (div_ne_zero (norm_pos_iff.1 c0) b0)
  have fv (j : ℕ) : c.v ((φ ^ j) (algebraMap _ _ (c₀ / b)) - algebraMap _ _ (c₀ / b)) < ‖c₀ / b‖ := j.rec (by simpa using cb) fun j o => by
    rw [← sub_add_sub_cancel _ ((φ ^ j) (algebraMap _ _ (c₀ / b))), pow_succ, RingAut.mul_apply, ← map_sub]
    refine (na' _ _).trans_lt (max_lt ?_ o)
    rwa [(ds j).1.2.2.1, fc _ _ u1, ← map_sub, vc', ← div_lt_one cb, ← norm_div, ← div_sub_one (norm_pos_iff.1 cb), ← IsPrimitiveRoot.one_right_iff.1 u2, IsPrimitiveRoot.one_right_iff.1 u2, ← congrArg (‖_ - ·‖) (IsPrimitiveRoot.one_right_iff.1 u2)]
  have iv (j : ℕ) : ∀ d, τ ((𝒹 ^ j) d) = τ d ∧ ∀ k, d ∈ T.L.CyclicTowerLevel₂ τ k → dn (E k) ((𝒹 ^ j) d) = dn (E k) d := j.rec (fun _ => ⟨rfl, fun _ _ => rfl⟩) fun j o => q2.forall.2 fun d => by
    rw [pow_succ, MulAut.mul_apply, ← f2 d ⟨_, gI d⟩ rfl]
    refine ⟨by simp [(o _).1, hτ, ct], fun k m => ?_⟩
    obtain ⟨a1, a2, a3⟩ := (gw k).2 _ ((ok k d).1 m)
    have u : g * 𝒸 d * g⁻¹ ∈ LevelSubgroupAt τ₀ k := Subgroup.Normal.conj_mem inferInstance _ a1 g
    rw [(o _).2 k ((ok k _).2 u), (trE k).2.1 _ u, (trE k).2.1 _ ((ok k d).1 m), ← a2]
    exact add_right_cancel ((((gw k).2 _ u).2.2 g (l0 g1)).symm.trans (by rw [inv_mul_cancel_right, ((gw k).2 g (l0 g1)).2.2 _ a1, add_comm]))
  have := leadingTerms_cd' d1 cd p c.Y c.T c.v c.D' X' ζ ⊤ na' vc' sm' dx' iso inn hζ ϱ τ (c.π t) _ r1.le r2 (fun k => ⟨(r3 k).1, (ky k).imp fun _ o => ⟨o.1, o.2.2⟩⟩) (dx' ▸ one_mem _) (dx' ▸ c.v.map_one)
    ((ky 1).elim fun y o => by rw [dx', ← Algebra.algebraMap_eq_smul_one]; exact L.leafData_of_abv_pow_sub_lt_norm na' vc' hζ sm' dx' iso inn cτ' r1 r4 o.1 o.2.1) ((hτ t).trans t1) X' (fun k => dn (E k)) n rfl
    ⟨r1, xt, by rw [(q4 _).2.1, hX, vx], fun k => (ky k).imp fun _ o => ⟨o.1, o.2.1⟩, fun k => ⟨(trE k).1, q2.forall.2 fun d m => by
        have m' := (ok _ d).1 m
        refine ((trE k).2.1 d (mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_level_iff_pow_dvd.1 m')))).trans (((hk k).2.2 ⟨d, trivial⟩ m').trans (Finset.sum_congr rfl fun i _ => ?_))
        exact ((cp ..).trans ((trE _).2.1 _ (cv _ _ m'))).symm⟩, ⟨n2, pn, r6.trans_lt (pow_lt_pow_right_of_lt_one₀ r0 r1 (by
        rw [pow_succ', mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (by nlinarith [Nat.le_mul_of_pos_left n (pow_pos hp.out.pos 2)]) hp.out.pos))⟩, by
        obtain ⟨f', a, b⟩ := (tr ⊤ (E 0) (T.L.CyclicTowerLevel₂ τ 0) le_top (isFixedClass_restrict_subgroup (gw 0) (fun d _ => mem_level_iff_pow_dvd.2 (by simp)) fun _ _ => trivial) fun d => iff_of_true (Ideal.mem_span_singleton.2 (by simp)) trivial).2.2 e' _ _ he' i₄
        exact ⟨a₁, i₁, f', a, nr b (by rw [dx', mul_one, map_smul, map_pow, hX])⟩⟩
    c.Γ (Qb p)⟮X'⟯ _ ω Wd c₀ H' (dn E₀) φ 𝒹 _ μ C 𝓖 f3 pm cz (fun j => have o : (ω ^ j) ^ (ν * M) = 1 := by rw [pow_right_comm, f3.pow_eq_one, one_pow]
      ⟨L.hy_comap_comp na' vc' hζ sm' dx' (ds j).1 b0 (fp (c.ι.injective ((f1 _).trans (by rw [map_smul, hX, ac.1 _ bN, bx, ← hX]; exact (map_smul c.ι b X').symm))) j) (fv j) (CurveTowers.R.r2_n1 m0 o) (fp (fc _ _ (te _ (CurveTowers.R.padicElementCondition_of_pow_eq_one pm o))) j) (ds j).2.2.2 hy,
        sub_mem (mem_adjoin_simple_self _ X') (IntermediateField.algebraMap_mem _ _), (ds j).2.1, (ds j).1, (ds j).2.2.1, iv j⟩)
    (fun i j h F ⟨E, o⟩ => have : H.toSubgroup ⊓ LevelSubgroupAt τ₀ j ≤ H.toSubgroup ⊓ LevelSubgroupAt τ₀ i := inf_le_inf_left _ fun d m => mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ h).trans (mem_level_iff_pow_dvd.1 m)); ⟨E, isFixedClass_restrict_subgroup o.1 this (cL j), fun d m => o.2 d (this m)⟩)
    ⟨E₀, isFixedClass_restrict_subgroup g₀ inf_le_left (cL 0), fun d m => z₀ d m.1⟩
    (fun k a => ⟨fun d => E k ((t₀ ^ a)⁻¹ * d * t₀ ^ a), isFixedClass_restrict_subgroup (fL k _ ⟨(gw k).1.comp (Continuous.continuousOn (by fun_prop)) fun d m => cv k a m, fun x m y o =>
      (congrArg (E k) (by group)).trans (((gw k).2 _ (cv k a m)).2.2 _ (cv k a o))⟩) inf_le_right (cL k), fun d m => (cp ..).trans ((trE k).2.1 _ (cv k a m.2))⟩)
    (q2.forall.2 fun γ m h => by
      obtain ⟨k, F, a, aI, gl, a1, nc, ne⟩ := g9 γ γ.2 ((hτ γ).symm.trans h) (mt (mH γ).2 m)
      obtain ⟨y1, y2, -⟩ := tr (H ⊓ V k) F _ (le_inf KH (KV k)) gl (mb k)
      refine ⟨k, dn F, ⟨F, gl, y2⟩, c.π ⟨_, aI⟩, q2.forall.2 fun d => ?_, y1, (hτ _).trans a1, ?_⟩
      · rw [← map_inv, ← map_mul, ← map_mul]
        exact (mH _).2 (nc d)
      · rwa [← map_inv, ← map_mul, ← map_mul, y2 _ ⟨nc γ, l0 (by simp [a1])⟩, y2 _ ⟨H.toSubgroup.normalCore_le nc, l0 a1⟩])
  obtain ⟨k, G, hG, l', hl, oz⟩ := this
  have KO : K ≤ (H ⊓ V k :) := le_inf KH (KV k)
  have eb := eO _ _ KO (mb k)
  obtain ⟨f, oz⟩ := oz ((H ⊓ V k).toSubgroup.index * (2 * 𝒳.g - 2)) (by
    refine le_of_eq (.trans ?_ (congrArg (_ * ·) ((congrArg Subgroup.index eb).trans (oi _ KO).2).symm))
    rw [show (H ⊓ V k).toSubgroup.index = ν * (H ⊓ V k).toSubgroup.relIndex I from (r3 k).2.2, hM]; ring)
  have mL : ∀ G ∈ 𝓖 k, ∀ f : ↥(H'.toSubgroup ⊓ T.L.CyclicTowerLevel₂ τ k) →* Multiplicative ℤ_[p], (∀ d, (f d).toAdd = G d) →
      ∃ E : 𝒳.P → ℤ_[p], IsFixedClass 𝒸 (H ⊓ V k : OpenSubgroup _) E ∧ ∀ (d : I) (d' : ↥(H'.toSubgroup ⊓ T.L.CyclicTowerLevel₂ τ k)), d' = c.π d → (f d').toAdd = E d := fun G m f h =>
    m.imp fun E o => ⟨o.1, fun d d' e => by rw [h, e, o.2 d ((mb k d).1 (e ▸ d'.2))]⟩
  have fj (j : ℕ) : ∃ x, ∀ a, c.ι ((φ ^ j) a) = 𝒳.T.af x ((Φ ^ j) (c.ι a)) := j.rec ⟨1, by simp⟩ fun j ⟨x, o⟩ => ⟨g * 𝒸 x, fun a => by rw [pow_succ', pow_succ', map_mul, RingAut.mul_apply, f1, o, ← cm]; rfl⟩
  obtain ⟨F, i, y1, y2⟩ := b3 X' (H ⊓ V k) _ _ _ _ hX sm' KO (by
      obtain ⟨_, _, o, -⟩ := 𝒳.sq.2 (H ⊓ V k) p hp.out
      rw [show 2 * 𝒳.g - 2 = (𝒳.g - 1) * 2 by omega, ← mul_assoc]; omega) eb (fun i => (fj (f i)).imp fun _ o => ⟨_, o⟩) (fun _ => Set.mem_ofPred) l' (mL G hG l' hl)
    (oz.imp_right fun ⟨W, s, z, o⟩ => ⟨W, s, z, fun i => ⟨(o i).1, fun j => ((o i).2 j).imp_right fun u ne => let ⟨σ, a, κ, b, G, m, d, e⟩ := u ne; let ⟨f, _, hf⟩ := exists_continuous_monoidHom_of_additiveOn d
      ⟨σ, a, κ, b, f, mL G m f hf, fun o => e (by rw [← hf, ← hf, o])⟩⟩⟩)
  refine ⟨H ⊓ V k, inf_le_left, F, i, y1, fun G u => (y2 G u).mono fun m ⟨θ, ψ, a, e, o⟩ => ⟨θ, ψ, a, e, lf _ ψ _ KO ?_ (fun y => ⟨⟨_, (u.2 _ y.2).1⟩, rfl, by simp only [e, (u.2 _ y.2).2.1, (y1.2 _ y.2).2.1]⟩) o⟩⟩
  refine (congrArg _ (funext fun y => ?_)).mpr (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous (y1.1.domRestrict.add (u.1.domRestrict.const_mul ((p : ℤ_[p]) ^ i)))).comp (θ ^ ZMod.val ·))
  exact (e y).trans (congrArg (θ ^ ·) (ZMod.val_cast_of_lt (PadicInt.appr_lt ..)).symm)
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
