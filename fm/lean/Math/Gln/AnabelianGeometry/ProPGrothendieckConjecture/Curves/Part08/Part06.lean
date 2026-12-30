import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.PullbackAlongGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open Module Function LinearMap ProPGrothendieck.AbsoluteGenusZero.N
open Polynomial (cyclotomic_prime_pow_eq_geom_sum aeval_X)
variable {p : ℕ} [Fact p.Prime] {G E X U W : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup X] [Module ℚ_[p] X] [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup W] [Module ℚ_[p] W]
theorem So_span_comp_of_finrank_le (s5 : S5) (C : Cy p G E) (ρ : G →* End ℚ_[p] X) (ι : U →ₗ[ℚ_[p]] X) (i1 : Injective ι) (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (id : IndependenceExtendsToPadics L) (lq : ∀ j ∈ L, ∀ i, C.q i ∘ₗ j ∈ L)
    (hH : ∀ γ ∈ C.H, ∃ g : End ℚ_[p] U, (∀ v, ι (g v) = ρ γ (ι v)) ∧ ∀ j ∈ L, j ∘ₗ g = C.t γ ∘ₗ j) (hI : ∀ γ ∈ C.I, ∃ g : End ℚ_[p] U, (∀ v, ι (g v) = ρ γ (ι v)) ∧ ∀ j ∈ L, C.t γ⁻¹ ∘ₗ j ∘ₗ g ∈ L)
    {S : Set G} {d : G} {m N : ℕ} (s1 : S ⊆ C.I) (s2 : d ∈ S) (td : ∀ n : ℤ, C.t (d ^ n) = 1) (dn : ρ (d ^ p ^ m) ^ p = 1) (dc : ∀ γ, Commute (ρ γ) (ρ d)) {j : U →ₗ[ℚ_[p]] E} (j1 : j ∈ L) (j0 : j ≠ 0)
    (j2 : ∀ v, ρ (d ^ p ^ m) (ι v) = ι v → j v = 0) (γ : Fin N → S) (tl : ∀ i i', i ≠ i' → ∃ σ ∈ S, ∃ a : Fin N → ℕ, ¬ a i ≡ a i' [MOD p ^ (m + 1)] ∧
      ∀ s δ, δ = d ^ a s * (γ s * σ * (γ s).1⁻¹) → δ ∈ C.I → ∀ v v', ι v' = ρ δ (ι v) → j v' = C.t δ (j v))
    [FiniteDimensional ℚ_[p] W] (i : W →ₗ[ℚ_[p]] U) (i2 : Injective i) (g : G → End ℚ_[p] W) (hg : ∀ γ, γ ∈ C.H ∨ γ ∈ C.I → ∀ v, ι (i (g γ v)) = ρ γ (ι (i v)))
    (hr : ∀ u, u ∈ i.range ↔ ι u ∈ (ρ (d ^ p ^ m) - 1).range) (rk : finrank ℚ_[p] W ≤ N * (p ^ m * (p - 1))) :
    DeckActionConditions C g (Submodule.span _ {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ i}) S d m N := by
  have ii := i1.comp i2
  have dI := s1 s2
  have g1 : g 1 = 1 := LinearMap.ext fun v => ii (by simp [hg 1 (.inr C.I.one_mem)])
  have gm : ∀ σ ∈ C.I, ∀ σ' ∈ C.I, g (σ * σ') = g σ * g σ' := fun σ a σ' b => LinearMap.ext fun v => ii (by simp [hg _ (.inr a), hg _ (.inr b), hg _ (.inr (mul_mem a b))])
  have gp : ∀ n, g (d ^ n) = g d ^ n := fun n => by
    induction n with
    | zero => simpa using g1
    | succ n k => rw [pow_succ, gm _ (pow_mem dI _) _ dI, k, pow_succ]
  have zI := pow_mem dI (p ^ m)
  have zi : Injective ⇑(g (d ^ p ^ m) - 1) := (injective_iff_map_eq_zero _).2 fun v e => ii ((lq_inj dn ((hr _).1 ⟨v, rfl⟩) (by rw [← hg _ (.inr zI), show g _ v = v from sub_eq_zero.1 e])).trans (by simp))
  obtain ⟨z, z1, z2⟩ := hI _ zI
  obtain ⟨e, he⟩ : ∃ e : U →ₗ[ℚ_[p]] W, ∀ u, i (e u) = z u - u := ⟨(LinearEquiv.ofInjective i i2).symm.toLinearMap ∘ₗ (z - 1).codRestrict i.range fun u => (hr _).2 ⟨ι u, by simp [z1]⟩,
    fun u => congrArg Subtype.val ((LinearEquiv.ofInjective i i2).apply_symm_apply _)⟩
  have es : ∀ w, ∃ v, e (i v) = w := fun w => let ⟨v, o⟩ := injective_iff_surjective.1 zi w; ⟨v, o ▸ ii (by simp [he, z1, hg _ (.inr zI)])⟩
  have cm : ∀ γ (f : End ℚ_[p] U), γ ∈ C.H ∨ γ ∈ C.I → (∀ v, ι (f v) = ρ γ (ι v)) → i ∘ₗ g γ = f ∘ₗ i := fun γ f a b => LinearMap.ext fun v => i1 ((hg γ a v).trans (b _).symm)
  have mem : ∀ x, x ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ i} ↔ ∃ j ∈ L, x = j ∘ₗ i := fun x => ⟨fun o => Submodule.span_induction (fun _ ⟨j, a, _, b⟩ => ⟨j, a, b⟩) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨c, f, rfl⟩; exact ⟨_, add_mem b f, rfl⟩) (by rintro c _ _ ⟨a, b, rfl⟩; exact ⟨_, L.smul_mem c b, rfl⟩) o, fun ⟨j, a, b⟩ => Submodule.subset_span ⟨j, a, 0, b⟩⟩
  refine ⟨⟨inferInstance, fun σ a => ?_, g1, gm⟩, ⟨s1, s2, by simpa using td 1, ?_, fun σ a => LinearMap.ext fun v => ii ?_⟩, rk, ⟨s5 p 1 E U W L (fun _ => i) (fun _ => e) id ?_ fun j a _ _ => ?_, fun x o σ a => ?_, fun x o => ?_⟩,
    j ∘ₗ i, (mem _).2 ⟨j, j1, rfl⟩, fun o => j0 (LinearMap.ext fun u => ?_), γ, fun k k' n => ?_⟩
  · have : Injective (g σ) := fun v w o => ii (((Group.isUnit σ).map ρ |> (End.isUnit_iff _).1).1 (by rw [Function.comp_apply, Function.comp_apply, ← hg _ (.inl a), ← hg _ (.inl a), o]))
    exact ⟨this, injective_iff_surjective.1 this⟩
  · refine LinearMap.ext fun v => zi ?_
    rw [cyclotomic_prime_pow_eq_geom_sum Fact.out, ← End.mul_apply]
    simp only [map_sum, map_pow, aeval_X, ← gp (p ^ m), mul_geom_sum, LinearMap.zero_apply, map_zero]
    rw [gp, ← pow_mul, ← gp]
    exact sub_eq_zero.2 (ii ((hg _ (.inr (pow_mem dI _)) v).trans (by rw [pow_mul, map_pow, dn]; rfl)))
  · simpa [hg _ (.inr a), hg _ (.inr dI)] using LinearMap.congr_fun (dc σ).eq _
  · exact eq_top_iff.2 fun w _ => let ⟨v, o⟩ := es w; Submodule.mem_iSup_of_mem 0 ⟨_, o⟩
  · have := sub_mem (z2 j a) a
    rw [← zpow_natCast, ← zpow_neg, td] at this
    convert this using 1
    exact LinearMap.ext fun u => by simp [he]
  · obtain ⟨j, b, rfl⟩ := (mem x).1 o
    obtain ⟨f, f1, f2⟩ := hH σ a
    rw [LinearMap.comp_assoc, cm σ f (.inl a) f1, ← LinearMap.comp_assoc, f2 j b, LinearMap.comp_assoc]
  · obtain ⟨j, b, rfl⟩ := (mem x).1 o
    refine ⟨fun k => (mem _).2 ⟨_, lq j b k, rfl⟩, fun σ a => ?_⟩
    obtain ⟨f, f1, f2⟩ := hI σ a
    exact (mem _).2 ⟨_, f2 j b, by rw [LinearMap.comp_assoc, cm σ f (.inr a) f1]; rfl⟩
  · obtain ⟨v, b⟩ := es (e u)
    have := j2 (u - i v) (by rw [← z1, ← sub_eq_zero, ← map_sub, ← he, map_sub, b]; simp)
    rwa [map_sub, show j (i v) = 0 from LinearMap.congr_fun o v, sub_zero] at this
  · obtain ⟨σ, a, c, f, h⟩ := tl k k' n
    refine ⟨σ, a, c, f, fun s δ o => LinearMap.ext fun v => ?_⟩
    have : δ ∈ C.I := o ▸ mul_mem (pow_mem dI _) (mul_mem (mul_mem (s1 (γ s).2) (s1 a)) (inv_mem (s1 (γ s).2)))
    exact h s δ o this _ _ (hg δ (.inr this) v)
theorem exists_pullback_with_inertia_action {A : Type} [Group A] (C : Cy p A E) (π : G →* A) (H I : Subgroup G) (h : ∀ σ ∈ C.H, ∃ γ ∈ H, π γ = σ) (w : G → End ℚ_[p] E)
    (hw : ∀ γ ∈ I, (γ ∈ H → w γ = C.t (π γ)) ∧ (∀ i, Commute (w γ) (C.q i)) ∧ ∀ γ' ∈ I, w (γ * γ') = w γ * w γ') :
    ∃ C' : Cy p G E, C'.H = H ∧ C'.I = I ∧ C'.q = C.q ∧ (∀ γ ∈ H, C'.t γ = C.t (π γ)) ∧ ∀ γ ∈ I, C'.t γ = w γ := by
  classical
  let t : G → End ℚ_[p] E := fun γ => if γ ∈ I then w γ else C.t (π γ)
  have a : ∀ γ ∈ I, t γ = w γ := fun γ m => if_pos m
  have b : ∀ γ ∈ H, t γ = C.t (π γ) := fun γ m => by
    by_cases o : γ ∈ I
    · exact (a γ o).trans ((hw γ o).1 m)
    · exact if_neg o
  exact ⟨⟨H, I, t, C.q, ⟨fun i => ⟨(C.anticommutingUnits.1 i).1, fun σ m => a σ m ▸ (hw σ m).2.1 i⟩, C.anticommutingUnits.2⟩, ⟨by rw [b 1 H.one_mem, map_one, C.mul.1], fun σ m σ' m' => by
    rw [a _ (mul_mem m m'), a _ m, a _ m', (hw σ m).2.2 _ m']⟩, fun M _ _ _ g n j o => (C.pb π H h).rb M g n j fun σ m => ⟨(o σ m).1, fun i => ((o σ m).2 i).trans (by rw [b σ m]; rfl)⟩⟩, rfl, rfl, rfl, b, a⟩
theorem norm_sub_lt_one_trans₃ {x y z : ℂ_[p]} (a : ‖x - y‖ < 1) (b : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  rw [← sub_add_sub_cancel x y z]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
theorem norm_pow_le_one_of_norm_le_one {x : ℂ_[p]} (a : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a
theorem norm_pow_pow_sub_lt_one_iff {x y : ℂ_[p]} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (k : ℕ) : ‖x ^ p ^ k - y ^ p ^ k‖ < 1 ↔ ‖x - y‖ < 1 := by
  refine ⟨fun h => ?_, (R.r1_pow a b _).trans_lt⟩
  have n : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have e := (R.r1_frob Fact.out k a b).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((R.r1_sub _ _).trans (max_le a b))).trans_lt n)
  have := norm_sub_lt_one_trans₃ ((norm_sub_rev _ _).trans_lt e) (z := 0) (by rwa [sub_zero])
  rwa [sub_zero, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
def hasWeilDegree (σ : ℂ_[p] ≃+* ℂ_[p]) (n : ℤ) : Prop := ∀ c, ‖c‖ ≤ 1 → ‖σ c ^ p ^ n.toNat - c ^ p ^ (-n).toNat‖ < 1
variable {σ σ' : ℂ_[p] ≃+* ℂ_[p]} {n n' : ℤ}
theorem hasWeilDegree_mul (i : ∀ z, ‖σ z‖ = ‖z‖) (i' : ∀ z, ‖σ' z‖ = ‖z‖) (h : hasWeilDegree σ n) (h' : hasWeilDegree σ' n') : hasWeilDegree (σ * σ') (n + n') := fun c m => by
  obtain ⟨k, e, e'⟩ : ∃ k, (n + n').toNat + k = n.toNat + n'.toNat ∧ (-(n + n')).toNat + k = (-n').toNat + (-n).toNat := ⟨n.toNat + n'.toNat - (n + n').toNat, by omega, by omega⟩
  have m' := (i' c).trans_le m
  have m'' := (i _).trans_le m'
  refine (norm_pow_pow_sub_lt_one_iff (norm_pow_le_one_of_norm_le_one m'' _) (norm_pow_le_one_of_norm_le_one m _) k).1 ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, e, e', pow_add, pow_add, pow_mul, pow_mul]
  refine norm_sub_lt_one_trans₃ ((norm_pow_pow_sub_lt_one_iff (norm_pow_le_one_of_norm_le_one m'' _) (norm_pow_le_one_of_norm_le_one m' _) _).2 (h _ m')) ?_
  rw [pow_right_comm]
  exact (norm_pow_pow_sub_lt_one_iff (norm_pow_le_one_of_norm_le_one m' _) (norm_pow_le_one_of_norm_le_one m _) _).2 (h' c m)
theorem hasWeilDegree_inv (i : ∀ z, ‖σ z‖ = ‖z‖) (h : hasWeilDegree σ n) : hasWeilDegree σ⁻¹ (-n) := fun c m => by
  obtain ⟨c, rfl⟩ := σ.surjective c
  rw [neg_neg, norm_sub_rev, show σ⁻¹ (σ c) = c from σ.symm_apply_apply c]
  exact h c (i c ▸ m)
theorem hasWeilDegree_zero_iff : hasWeilDegree σ 0 ↔ ∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1 := by simp [hasWeilDegree]
theorem norm_sub_lt_one_of_forall_isAlgebraic (i : ∀ z, ‖σ z‖ = ‖z‖) (h : ∀ c, IsAlgebraic ℚ_[p] c → ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) (c : ℂ_[p]) (m : ‖c‖ ≤ 1) : ‖σ c - c‖ < 1 := by
  obtain ⟨a, e⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt c one_pos
  rw [dist_eq_norm] at e
  have m' : ‖(a : ℂ_[p])‖ ≤ 1 := by
    rw [← sub_sub_cancel c a]
    exact (R.r1_sub _ _).trans (max_le m e.le)
  refine norm_sub_lt_one_trans₃ (by rwa [← map_sub, i]) (norm_sub_lt_one_trans₃ (h a ?_ m') ((norm_sub_rev _ _).trans_lt e))
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a).algebraMap (A := ℂ_[p])
end ProPGrothendieck.CurveTowers.N
