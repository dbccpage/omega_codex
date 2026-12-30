import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.ChangeOfRing

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset Matrix
variable {ι τ R : Type} [CommRing R]

def loc (S : Subring R) {M : Type} [CommMonoid M] (f : M →* R) (hf : ∀ m, f m ∈ S) (T : Submonoid M) : Subring R where
  carrier := {x | ∃ m ∈ T, f m * x ∈ S}
  mul_mem' := fun {x y} ⟨a, h1, h2⟩ ⟨b, h3, h4⟩ => ⟨a * b, mul_mem h1 h3, by
    rw [map_mul, mul_mul_mul_comm]; exact mul_mem h2 h4⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := fun {x y} ⟨a, h1, h2⟩ ⟨b, h3, h4⟩ => ⟨a * b, mul_mem h1 h3, by
    rw [map_mul, show f a * f b * (x + y) = f b * (f a * x) + f a * (f b * y) by ring]
    exact add_mem (mul_mem (hf b) h2) (mul_mem (hf a) h4)⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  neg_mem' := fun {x} ⟨a, h1, h2⟩ => ⟨a, h1, by rw [mul_neg]; exact neg_mem h2⟩
def subringLocalizationNat (S : Subring R) (T : Submonoid ℕ) : Subring R := loc S (Nat.castRingHom R).toMonoidHom (fun m => natCast_mem S m) T
lemma mem_subringLocalizationNat {S : Subring R} {T : Submonoid ℕ} {x : R} : x ∈ subringLocalizationNat S T ↔ ∃ m ∈ T, (m : R) * x ∈ S := Iff.rfl
lemma le_subringLocalizationNat (S : Subring R) (T : Submonoid ℕ) : S ≤ subringLocalizationNat S T := fun x h => mem_subringLocalizationNat.2 ⟨1, one_mem _, by simpa using h⟩
def invertibleNaturals (L : Subring R) : Submonoid ℕ where
  carrier := {m | m ≠ 0 ∧ ∃ u ∈ L, u * m = 1}
  mul_mem' := fun {a b} ⟨h1, u, h2, h3⟩ ⟨h4, v, h5, h6⟩ => ⟨mul_ne_zero h1 h4, u * v, mul_mem h2 h5, by
    rw [Nat.cast_mul, mul_mul_mul_comm, h3, h6, mul_one]⟩
  one_mem' := ⟨one_ne_zero, 1, one_mem _, by simp⟩
lemma comm {T : Type} [Finite T] (S : Submonoid ℕ) (Q : T → ℕ → Prop) (h1 : ∀ t m k, Q t m → Q t (k * m)) (h2 : ∀ t, ∃ m ∈ S, Q t m) :
    ∃ m ∈ S, ∀ t, Q t m := by
  classical
  haveI := Fintype.ofFinite T
  choose m a b using h2
  exact ⟨∏ t, m t, prod_mem fun t _ => a t, fun t => by rw [← prod_erase_mul _ _ (mem_univ t)]; exact h1 _ _ _ (b t)⟩

variable {L L' : Subring R} {T : Submonoid ℕ}
lemma chartRing_le_subringLocalizationNat (h : L' ≤ subringLocalizationNat L T) (u : ι → ι → R) (s : Set ι) : chB L' u s ≤ subringLocalizationNat (chB L u s) T :=
  Subring.closure_le.2 fun _ hy => hy.elim (fun k => let ⟨m, a, b⟩ := h k; ⟨m, a, le_chartRing _ _ _ b⟩)
    fun k => le_subringLocalizationNat _ _ (Subring.subset_closure (.inr k))
variable [Fintype ι] {x : ι → Rˣ}
lemma exists_nsmul_mem_chartSections (h : L' ≤ subringLocalizationNat L T) {s : Finset ι} {v : R} (hv : v ∈ ChartSubmodule L' x s) : ∃ m ∈ T, m • v ∈ ChartSubmodule L x s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, one_mem _, by rw [mem_chartSections_empty_iff.1 hv, smul_zero]; exact zero_mem _⟩
  · obtain ⟨m, a, b⟩ := chartRing_le_subringLocalizationNat h _ _ ((mem_chartSubmodule_iff hs).1 hv)
    exact ⟨m, a, (mem_chartSubmodule_iff hs).2 (by rw [nsmul_eq_mul]; exact b)⟩
lemma mem_chartSubmodule_of_le (h : L ≤ L') {s : Finset ι} {v : R} (hv : v ∈ ChartSubmodule L x s) : v ∈ ChartSubmodule L' x s := map_mem_chartRing (RingHom.id R) h hv
lemma exists_forall_nsmul_mem_chartSections (h : L' ≤ subringLocalizationNat L T) {r : ℕ} {F : Finset ι → R} (hF : ∀ s, s.card = r → F s ∈ ChartSubmodule L' x s) : ∃ m ∈ T, ∀ s, s.card = r → m • F s ∈ ChartSubmodule L x s :=
  comm T _ (fun s m k a c => by rw [mul_smul]; exact nsmul_mem (a c) _) fun s => by
    by_cases c : s.card = r
    · obtain ⟨m, a, b⟩ := exists_nsmul_mem_chartSections h (hF s c)
      exact ⟨m, a, fun _ => b⟩
    · exact ⟨1, one_mem _, fun k => (c k).elim⟩

theorem sat_B [IsNoetherianRing L] : ∃ m : ℕ, m ≠ 0 ∧ ∀ L' : Subring R, L ≤ L' → L' ≤ subringLocalizationNat L (invertibleNaturals L') → m ∈ invertibleNaturals L' → ∀ s : Set ι, s.Nonempty →
    ∀ y ∈ chB L' (uu x) Set.univ, ∀ q : ℕ, q ≠ 0 → q * y ∈ chB L' (uu x) s → y ∈ chB L' (uu x) s := by
  classical
  obtain ⟨m, h0, hm⟩ := comm (nonZeroDivisors ℕ) (fun (s : Set ι) (m : ℕ) => s.Nonempty → ∀ y ∈ chB L (uu x) Set.univ, ∀ q : ℕ, q ≠ 0 → q * y ∈ chB L (uu x) s →
      ∃ k : ℕ, ((m ^ k : ℕ) : R) * y ∈ chB L (uu x) s) (fun s m k a h y h1 q h2 h3 => by
    obtain ⟨j, e⟩ := a h y h1 q h2 h3
    exact ⟨j, by rw [mul_pow, Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) e⟩) fun s => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact ⟨1, one_mem _, fun h => (Set.not_nonempty_empty h).elim⟩
      haveI : IsNoetherianRing (chB L (uu x) s) := by
        have : (Algebra.adjoin L {y | ∃ i ∈ s, ∃ j, y = uu x i j}).toSubring = chB L (uu x) s := by
          rw [Algebra.adjoin_eq_ring_closure, chB, show Set.range (algebraMap L R) = L from Subtype.range_coe]
        rw [← this]
        have hf : {y | ∃ i ∈ s, ∃ j, y = uu x i j}.Finite := (Set.finite_range fun p : ι × ι => uu x p.1 p.2).subset
          fun _ ⟨i, _, j, e⟩ => ⟨(i, j), e.symm⟩
        exact isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, hf, rfl⟩)
      have hu : ∀ j, uu x i j ∈ chB L (uu x) s := fun j => Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩)
      let u : Rˣ := ∏ j, x j / x i
      have h1 : (u : R) ∈ chB L (uu x) s := by rw [Units.coe_prod]; exact prod_mem fun j _ => hu j
      obtain ⟨m, h2, h3⟩ := FinQ.tors (L := chB L (uu x) s) (Z := Submodule.span _ {(u⁻¹).1}) (E := Submodule.span _ {(1 : R)})
        ⟨_, Submodule.fg_span_singleton _, le_sup_left⟩
      refine ⟨m, mem_nonZeroDivisors_of_ne_zero h2, fun _ y hy q hq h4 => ?_⟩
      obtain ⟨k, -, hk⟩ := (Subring.closure_le (t := loc _ (powersHom R u) (fun _ => pow_mem h1 _) ⊤)).2 (by
        rintro y (h | ⟨a, -, b, rfl⟩)
        · exact ⟨1, trivial, by rw [map_one, one_mul]; exact le_chartRing _ _ _ h⟩
        · refine ⟨Multiplicative.ofAdd 1, trivial, ?_⟩
          show (u : R) ^ 1 * _ ∈ _
          rw [pow_one, uu, ← Units.val_mul, show u * (x b / x a) = (∏ j ∈ univ.erase a, x j / x i) * (x b / x i) by
            rw [show u = _ from (prod_erase_mul _ _ (mem_univ a)).symm, mul_assoc, div_mul_div_cancel'], Units.val_mul, Units.coe_prod]
          exact mul_mem (prod_mem fun j _ => hu j) (hu b)) hy
      refine ⟨k.toAdd, ?_⟩
      replace hk : (u : R) ^ k.toAdd * y ∈ chB L (uu x) s := hk
      generalize k.toAdd = k at hk
      clear hy
      induction k generalizing y with
      | zero => simpa using hk
      | succ k ih =>
        have h5 := ih (u * y) (by rw [mul_left_comm]; exact mul_mem h1 h4) (by rwa [← mul_assoc, ← pow_succ])
        obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (h3 ((m ^ k : ℕ) * y) (Submodule.mem_span_singleton.2 ⟨⟨_, h5⟩, by
          show ((_ : R) * (_ : R)) * (_ : R) = _
          rw [mul_assoc, mul_comm (u : R), Units.mul_inv_cancel_right]⟩) q hq (Submodule.mem_span_singleton.2
            ⟨⟨_, mul_mem (natCast_mem _ (m ^ k)) h4⟩, by
              show ((_ : R) * (_ : R)) * (_ : R) = _
              rw [nsmul_eq_mul]; ring⟩))
        rw [pow_succ', Nat.cast_mul, mul_assoc, ← nsmul_eq_mul, ← e]
        exact mul_mem c.2 (one_mem _)
  refine ⟨m, nonZeroDivisors.ne_zero h0, fun L' h1 h2 h3 s hs y hy q hq h4 => ?_⟩
  obtain ⟨a, a1, a2⟩ := mem_subringLocalizationNat.1 (chartRing_le_subringLocalizationNat h2 _ _ hy)
  obtain ⟨b, b1, b2⟩ := mem_subringLocalizationNat.1 (chartRing_le_subringLocalizationNat h2 _ _ h4)
  obtain ⟨k, e⟩ := hm s hs _ a2 (b * q) (mul_ne_zero b1.1 hq) (by
    rw [Nat.cast_mul, mul_left_comm, mul_assoc]; exact mul_mem (natCast_mem _ _) b2)
  obtain ⟨-, u, u1, u2⟩ := mul_mem (pow_mem h3 k) a1
  have := mul_mem (le_chartRing _ _ _ u1) (chB_mono h1 _ le_rfl e)
  rwa [← mul_assoc ((m ^ k : ℕ) : R), ← Nat.cast_mul, ← mul_assoc, u2, one_mul] at this

variable [LinearOrder ι] [Fintype τ] {r : ℕ} {η : τ → Finset ι → R}
omit [Fintype ι] in
lemma coboundary_smul_apply (c : R) (F : Finset ι → R) (s : Finset ι) : dd (c • F) s = c * dd F s := congrFun ((dL R).map_smul c F) s
omit [Fintype ι] in
lemma cochainOperator_natCast_smul (m : ℕ) (F : Finset ι → R) : LowDegreeCochainOperator r ((m : R) • F) = m • LowDegreeCochainOperator r F := funext fun s => by
  by_cases c : s.card = r + 1
  · rw [Pi.smul_apply, degreeCoboundary_eq_of_card_eq _ c, degreeCoboundary_eq_of_card_eq _ c, coboundary_smul_apply, nsmul_eq_mul]
  · rw [Pi.smul_apply, degreeCoboundary_eq_zero_of_card_ne _ c, degreeCoboundary_eq_zero_of_card_ne _ c, smul_zero]
lemma lo_mul {F} (c : R) (a : τ → L') (G : Finset ι → R) (h1 : ∀ k, c * a k ∈ L)
    (h2 : ∀ s, s.card = r → c * (F s - ∑ k, a k * η k s - dd G s) ∈ ChartSubmodule L x s) : Lo L x r η (c • F) :=
  ⟨fun k => ⟨_, h1 k⟩, c • G, fun s k => by
    convert h2 s k using 1
    simp only [coboundary_smul_apply, mul_sub, mul_sum, mul_assoc, Pi.smul_apply, smul_eq_mul]⟩
lemma exists_denominator_smul_of_le_localization (h : L' ≤ subringLocalizationNat L T) {F} (hF : Lo L' x r η F) : ∃ m ∈ T, Lo L x r η ((m : R) • F) := by
  obtain ⟨a, G, e⟩ := hF
  obtain ⟨m, m1, m2⟩ := exists_forall_nsmul_mem_chartSections h e
  obtain ⟨k, k1, k2⟩ := comm T (fun t (k : ℕ) => (k : R) * a t ∈ L) (fun t m k a => by
    rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) a) fun t => h (a t).2
  refine ⟨m * k, mul_mem m1 k1, lo_mul _ a G (fun t => ?_) fun s c => ?_⟩
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (k2 t)
  · rw [← nsmul_eq_mul, mul_comm, mul_smul]; exact nsmul_mem (m2 s c) _
variable (x r η) in
theorem sat_lo [Nonempty ι] [IsNoetherianRing L] : ∃ m : ℕ, m ≠ 0 ∧ ∀ L' Q : Subring R, L ≤ L' → L' ≤ subringLocalizationNat L (invertibleNaturals L') → Q ≤ subringLocalizationNat L (nonZeroDivisors ℕ) →
    m ∈ invertibleNaturals L' → ∀ F, Up L' x r F → Lo Q x r η F → Lo L' x r η F := by
  obtain ⟨m, h0, hm⟩ := FinQ.tors ((show HasFiniteCechGroup (ChartSubmodule L x) r from twistedGenerators_hasFiniteCechGroup _ _ _ _).mono le_rfl (le_sup_right : _ ≤ LowDegreeSpanSubmodule L x r η))
  refine ⟨m, h0, fun L' Q h1 h2 h3 h4 F h5 h6 => ?_⟩
  obtain ⟨a, a1, a2⟩ := exists_forall_nsmul_mem_chartSections h2 h5
  obtain ⟨b, b1, b2⟩ := exists_denominator_smul_of_le_localization h3 h6
  have := hm (LowDegreeCochainOperator r ((a : R) • F)) ⟨up_iff.1 fun s c => by rw [coboundary_smul_apply, ← nsmul_eq_mul]; exact a2 s c, coboundary_coboundary_eq_zero _⟩ b (nonZeroDivisors.ne_zero b1) (by
    rw [cochainOperator_natCast_smul, smul_comm, ← cochainOperator_natCast_smul b]; exact nsmul_mem (lo_iff.1 b2) _)
  rw [cochainOperator_natCast_smul, smul_smul, ← cochainOperator_natCast_smul] at this
  obtain ⟨c, G, e⟩ := lo_iff.2 this
  obtain ⟨-, u, u1, u2⟩ := mul_mem h4 a1
  have := lo_mul (L := L') u c G (fun k => mul_mem u1 (h1 (c k).2)) fun s k => Submodule.smul_mem _ (⟨u, u1⟩ : L') (mem_chartSubmodule_of_le h1 (e s k))
  rwa [smul_smul, u2, one_smul] at this

end MumfordTateTateForms.LG.LevelRing.P
