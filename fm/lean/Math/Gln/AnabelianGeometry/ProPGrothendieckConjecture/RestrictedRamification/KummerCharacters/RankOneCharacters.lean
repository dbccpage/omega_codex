import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Subgroup
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G]
variable (p) in
def charactersKillingRankLeOne (B B' : Set G) : Prop := ∀ θ ∈ CharactersKilling₂ p B, ∀ θ' ∈ CharactersKilling₂ p B, ∀ a ∈ B', ∀ b ∈ B', θ a ≠ 1 → θ' a = 1 → θ' b = 1

theorem encard_charactersKilling_union_le (A : Set G) {B B' : Set G} (h : charactersKillingRankLeOne p B B') : (CharactersKilling₂ p (A ∪ B)).encard ≤ p * (CharactersKilling₂ p (A ∪ B')).encard := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ θ ∈ CharactersKilling₂ p B, θ n = 1 → B' ⊆ θ.ker := by
    by_cases k : ∃ θ ∈ CharactersKilling₂ p B, ∃ a ∈ B', θ a ≠ 1
    · obtain ⟨θ, k, a, ha, e⟩ := k
      exact ⟨a, fun θ' k' e' b hb => h θ k θ' k' a ha b hb e e'⟩
    · push Not at k
      exact ⟨1, fun θ m _ b hb => k θ m b hb⟩
  let s := Function.invFunOn (fun θ : G →* Multiplicative (ZMod p) => θ n) (CharactersKilling₂ p (A ∪ B))
  have : (p : ℕ∞) = (Set.univ : Set (Multiplicative (ZMod p))).encard := by simp
  rw [this, ← Set.encard_prod]
  refine Set.encard_le_encard_of_injOn (f := fun θ => (θ n, θ / s (θ n))) (fun θ m => ⟨trivial, ?_⟩) fun θ _ θ' _ e => ?_
  · obtain ⟨m', e⟩ := Function.invFunOn_pos (f := fun θ : G →* Multiplicative (ZMod p) => θ n) ⟨θ, m, rfl⟩
    have l : θ.ker ⊓ (s (θ n)).ker ≤ (θ / s (θ n)).ker := fun t k => by rw [MonoidHom.mem_ker, MonoidHom.div_apply, k.1, k.2, div_one]
    have o : θ / s (θ n) ∈ ContinuousCharactersModN p G := isOpen_mono l (IsOpen.inter m.1 m'.1)
    exact ⟨o, Set.union_subset (fun t k => l ⟨m.2 (.inl k), m'.2 (.inl k)⟩) (hn _ ⟨o, fun t k => l ⟨m.2 (.inr k), m'.2 (.inr k)⟩⟩ (div_eq_one.2 e.symm))⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1] at e2
    exact div_left_injective e2

set_option synthInstance.maxSize 512 in
theorem charactersKillingRankLeOne_of_hom_padicInt (hp : p ≠ 2) (H : Subgroup G) (hH : IsClosed (H : Set G)) (ψ : H →* ℤ_[p]) (hψ : Continuous ψ) (B : Set G) (hB : ∀ h, ψ h = 1 → h.1 ∈ B) : charactersKillingRankLeOne p B H := by
  intro θ m θ' m' a ha b hb e e'
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  obtain ⟨n, hn⟩ := ((IsOpen.inter m.1 m'.1).preimage (continuous_subtype_val (p := (· ∈ H)))).isClosed_compl.isCompact.elim_directed_family_closed
    (fun n => {h | PadicInt.toZModPow n (ψ h) = 1}) (fun n => ((isLocallyConstant_toZModPow₉ n).comp_continuous hψ).isClosed_fiber 1)
    (Set.disjoint_iff_inter_eq_empty.2 (Set.eq_empty_of_forall_notMem fun h k => by
      have := hB h (PadicInt.ext_of_toZModPow.1 fun n => (Set.mem_iInter.1 k.2 n).trans (map_one _).symm)
      (first | simpa using! (k.1 ⟨m.2 this, m'.2 this⟩) | (convert (k.1 ⟨m.2 this, m'.2 this⟩) using 2 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (k.1 ⟨m.2 this, m'.2 this⟩) using 3 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (k.1 ⟨m.2 this, m'.2 this⟩) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (have hh := (k.1 ⟨m.2 this, m'.2 this⟩); simp_all; done) | with_unfolding_all exact (k.1 ⟨m.2 this, m'.2 this⟩))))
    (directed_of_isDirected_le fun i j l h (k : _ = _) => by
      rw [Set.mem_ofPred_eq, ← PadicInt.cast_toZModPow i j l, k, ZMod.cast_one (pow_dvd_pow p l)])
  let φ := ((PadicInt.toZModPow n).toMonoidHom.comp ψ).toHomUnits
  have := ZMod.isCyclic_units_of_prime_pow p Fact.out hp n
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := φ.range)
  have k : ∀ x ∈ H, ∃ i : ℤ, (θ x).toAdd = i * (θ g).toAdd ∧ (θ' x).toAdd = i * (θ' g).toAdd := fun x hx => by
    obtain ⟨i, hi⟩ := hg ⟨_, ⟨x, hx⟩, rfl⟩
    have h1 : φ (⟨x, hx⟩ / g ^ i) = 1 := by rw [map_div, map_zpow, div_eq_one]; exact (congrArg Subtype.val hi).symm
    have h2 : x / g ^ i ∈ θ.ker ∧ x / g ^ i ∈ θ'.ker := by
      by_contra h; exact Set.eq_empty_iff_forall_notMem.1 hn.inter_eq (⟨x, hx⟩ / g ^ i) ⟨h, congrArg Units.val h1⟩
    simp only [MonoidHom.mem_ker, map_div, map_zpow, div_eq_one] at h2
    exact ⟨i, by simp [h2.1], by simp [h2.2]⟩
  obtain ⟨i, i1, i2⟩ := k a ha
  obtain ⟨j, -, j2⟩ := k b hb
  rw [e', toAdd_one] at i2
  rcases mul_eq_zero.1 i2.symm with h | h
  · exact (e (toAdd.injective (by simp [i1, h]))).elim
  · exact toAdd.injective (by simp [j2, h])

variable (c : Multiplicative ℤ_[p] →ₜ* G)
def padicPowerImage (k : ℕ) : Set G := c '' {t | (p : ℤ_[p]) ^ k ∣ t.toAdd}
def padicPowerParametrization (k : ℕ) : Multiplicative ℤ_[p] →ₜ* G := c.comp ⟨(AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ k)).toMultiplicative, continuous_const_mul ((p : ℤ_[p]) ^ k)⟩

omit [Pf G] in
theorem nb_Z_eq_range_nb_e (k : ℕ) : padicPowerImage c k = Set.range (padicPowerParametrization c k) :=
  Set.ext fun _ => ⟨fun ⟨_, ⟨u, hu⟩, e⟩ => ⟨ofAdd u, (congrArg (fun t => c (ofAdd t)) hu.symm).trans e⟩, fun ⟨u, e⟩ => ⟨_, ⟨u.toAdd, rfl⟩, e⟩⟩

theorem conj_apply_ofAdd_eq (h : G) (u : Multiplicative ℤ_[p]) (e : c u = h * c (ofAdd 1) * h⁻¹) (t : ℤ_[p]) : h * c (ofAdd t) * h⁻¹ = c (ofAdd (u.toAdd * t)) := by
  simpa using map_apply_ofAdd_eq_conj_of_one c c (MulAut.conj h).toMonoidHom (show Continuous fun x => h * x * h⁻¹ by fun_prop) u.toAdd 1 (by simpa using e.symm) t

theorem conj_mem_padicPowerImage_of_le {k k' : ℕ} (l : k ≤ k') (h : G) (e : h * padicPowerParametrization c k (ofAdd 1) * h⁻¹ ∈ padicPowerImage c k) (x : G) (hx : x ∈ padicPowerImage c k') : h * x * h⁻¹ ∈ padicPowerImage c k' := by
  rw [nb_Z_eq_range_nb_e] at e
  obtain ⟨u, e⟩ := e
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨s, hs⟩ := (pow_dvd_pow (p : ℤ_[p]) l).trans ht
  refine ⟨_, ?_, ((congrArg (fun t => h * c (ofAdd t) * h⁻¹) hs).trans (conj_apply_ofAdd_eq (padicPowerParametrization c k) h u e s)).symm⟩
  change _ ∣ (p : ℤ_[p]) ^ k * (u.toAdd * s)
  rw [mul_left_comm, ← hs]
  exact Dvd.dvd.mul_left ht _

theorem mem_normalizer_of_conj_generator_mem {k k' : ℕ} (l : k ≤ k') (h : G) (e : h * padicPowerParametrization c k (ofAdd 1) * h⁻¹ ∈ padicPowerImage c k) (e' : h⁻¹ * padicPowerParametrization c k (ofAdd 1) * h⁻¹⁻¹ ∈ padicPowerImage c k) : h ∈ normalizer (padicPowerImage c k') :=
  fun x => ⟨conj_mem_padicPowerImage_of_le c l h e x, fun m => by simpa [mul_assoc] using conj_mem_padicPowerImage_of_le c l h⁻¹ e' _ m⟩

omit [Pf G] in
theorem conj_padicPowerParametrization_mem (k : ℕ) {h : G} (m : h ∈ normalizer (padicPowerImage c k)) : h * padicPowerParametrization c k (ofAdd 1) * h⁻¹ ∈ padicPowerImage c k := (m _).1 (nb_Z_eq_range_nb_e c k ▸ ⟨_, rfl⟩)

theorem normalizer_padicPowerImage_mono {k k' : ℕ} (l : k ≤ k') : normalizer (padicPowerImage c k) ≤ normalizer (padicPowerImage c k') := fun h m => mem_normalizer_of_conj_generator_mem c l h (conj_padicPowerParametrization_mem c k m) (conj_padicPowerParametrization_mem c k (inv_mem m))

theorem isClosed_normalizer_padicPowerImage (k : ℕ) : IsClosed (normalizer (padicPowerImage c k) : Set G) := by
  have z : IsClosed (padicPowerImage c k) := nb_Z_eq_range_nb_e c k ▸ (isCompact_range (padicPowerParametrization c k).continuous_toFun).isClosed
  rw [show (normalizer (padicPowerImage c k) : Set G) = (fun h => h * padicPowerParametrization c k (ofAdd 1) * h⁻¹) ⁻¹' padicPowerImage c k ∩ (fun h => h⁻¹ * padicPowerParametrization c k (ofAdd 1) * h⁻¹⁻¹) ⁻¹' padicPowerImage c k from
    Set.ext fun h => ⟨fun m => ⟨conj_padicPowerParametrization_mem c k m, conj_padicPowerParametrization_mem c k (inv_mem m)⟩, fun m => mem_normalizer_of_conj_generator_mem c le_rfl h m.1 m.2⟩]
  exact (z.preimage (by fun_prop)).inter (z.preimage (by fun_prop))

theorem exists_continuous_hom_commute_of_eq_one (i : Function.Injective c) (H : Subgroup G) (hH : ∀ h ∈ H, h * c (ofAdd 1) * h⁻¹ ∈ Set.range c) :
    ∃ ψ : H →* ℤ_[p], Continuous ψ ∧ ∀ h, ψ h = 1 → Commute (c (ofAdd 1)) h := by
  choose u hu using fun h : H => hH h h.2
  refine ⟨⟨⟨fun h => (u h).toAdd, congrArg toAdd (i ((hu 1).trans (by simp : _ = c (ofAdd 1))))⟩, fun g h => congrArg toAdd (i ((hu _).trans
    (Eq.trans ?_ (conj_apply_ofAdd_eq c g _ (hu g) (u h).toAdd))))⟩, continuous_toAdd.comp ?_, fun h (e : (u h).toAdd = 1) => ?_⟩
  · rw [ofAdd_toAdd, hu]; simp [mul_assoc]
  · rw [(c.continuous_toFun.isClosedEmbedding i).isInducing.continuous_iff, show c.toFun ∘ u = _ from funext hu]
    fun_prop
  · have := hu h
    rw [← ofAdd_toAdd (u h), e] at this
    exact eq_mul_inv_iff_mul_eq.1 this
end ProPGrothendieck.RestrictedRamification
