import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctions

noncomputable section
namespace ArtinSoluble.C.Zeta.HeckeSeries₂
open scoped BigOperators
variable {G Q : Type} [CommGroup G] [CommGroup Q] [Fintype Q] {f : G → ℂ} {H : Subgroup G}

theorem expect_comp [Fintype G] (φ : G →* Q) (s : Function.Surjective φ) (F : Q → ℂ) : 𝔼 g, F (φ g) = 𝔼 q, F q := by
  have a (q : Q) : 𝔼 g, F (φ g * q) = 𝔼 g, F (φ g) := by
    obtain ⟨h, rfl⟩ := s q
    exact Fintype.expect_equiv (Equiv.mulRight h) _ _ (by simp)
  have b (g : G) : 𝔼 q, F (φ g * q) = 𝔼 q, F q := Fintype.expect_equiv (Equiv.mulLeft (φ g)) _ _ (by simp)
  simpa [a, b] using Finset.expect_comm .univ .univ fun q g => F (φ g * q)

theorem apply_out (h : H ≤ periods f) (g : G) : f (g : G ⧸ H).out = f g := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [e, h k.2]

theorem mean_eq (φ : G →* Q) (s : Function.Surjective φ) (F : Q → ℂ) (e : ∀ g, F (φ g) = f g) : mean f = 𝔼 q, F q := by
  have le : φ.ker ≤ periods f := fun h m g => by simp [← e, MonoidHom.mem_ker.1 m]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Q →* G ⧸ periods f, ∀ g, ψ (φ g) = g :=
    ⟨φ.liftOfSurjective s ⟨QuotientGroup.mk' _, by simpa using le⟩, by simp⟩
  have t : Function.Surjective ψ := fun c => ⟨φ c.out, by simp [hψ]⟩
  have := Finite.of_surjective _ t
  let _ := Fintype.ofFinite (G ⧸ periods f)
  rw [mean, finsum_eq_sum_of_fintype, Subgroup.index, Nat.card_eq_fintype_card, ← Fintype.expect_eq_sum_div_card,
    ← expect_comp ψ t]
  refine Finset.expect_congr rfl fun q _ => ?_
  obtain ⟨g, rfl⟩ := s q
  rw [hψ, apply_out (f := f) le_rfl, e]

theorem mean_eq_quot [Fintype (G ⧸ H)] (h : H ≤ periods f) : mean f = 𝔼 c : G ⧸ H, f c.out :=
  mean_eq (QuotientGroup.mk' H) QuotientGroup.mk_surjective _ (apply_out h)

theorem mean_const_mul (c : ℂ) (f : G → ℂ) : mean (fun g => c * f g) = c * mean f := by
  by_cases h : c = 0
  · simp [mean, h]
  have : periods (fun g => c * f g) = periods f := Subgroup.ext fun _ => forall_congr' fun _ => mul_right_inj' h
  unfold mean
  rw [this, ← mul_div_assoc, mul_finsum]

theorem mean_change [Finite (G ⧸ H)] {f' : G → ℂ} (h : H ≤ periods f) (h' : H ≤ periods f') (σ : G → G)
    (inj : ∀ a b, (σ a : G ⧸ H) = σ b → (a : G ⧸ H) = b) (c : ℂ) (e : ∀ g, f (σ g) = c * f' g) : mean f = c * mean f' := by
  let _ := Fintype.ofFinite (G ⧸ H)
  rw [mean_eq_quot h, mean_eq_quot h', Finset.mul_expect]
  exact (Fintype.expect_bijective (fun a : G ⧸ H => (σ a.out : G ⧸ H))
    (Function.Injective.bijective_of_finite fun a b k => by simpa using inj _ _ k) _ _ fun a => by rw [apply_out h, e]).symm

theorem norm_mean_le [Finite (G ⧸ H)] (h : H ≤ periods f) {r : ℝ} (b : ∀ g, ‖f g‖ ≤ r) : ‖mean f‖ ≤ r := by
  let _ := Fintype.ofFinite (G ⧸ H)
  rw [mean_eq_quot h]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le Finset.univ_nonempty fun _ _ => b _)

theorem mean_prod {ι : Type} [Fintype ι] {U : ι → Type} [∀ i, CommGroup (U i)] (φ : ∀ i, G →* U i) (H : ∀ i, Subgroup (U i))
    (fin : ∀ i, Finite (U i ⧸ H i)) (s : ∀ u : ∀ i, U i, ∃ g, ∀ i, (φ i g : U i ⧸ H i) = u i) (f : ∀ i, U i → ℂ)
    (h : ∀ i, H i ≤ periods (f i)) : mean (fun g => ∏ i, f i (φ i g)) = ∏ i, mean (f i) := by
  classical
  let _ := fun i => Fintype.ofFinite (U i ⧸ H i)
  rw [mean_eq (MonoidHom.pi fun i => (QuotientGroup.mk' (H i)).comp (φ i)) _ (fun q => ∏ i, f i (q i).out)
    fun g => Finset.prod_congr rfl fun i _ => apply_out (h i) _]
  · simp only [fun i => mean_eq_quot (h i), Fintype.expect_eq_sum_div_card]
    rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]
  · intro q
    obtain ⟨g, e⟩ := s fun i => (q i).out
    exact ⟨g, funext fun i => by simpa using e i⟩

end ArtinSoluble.C.Zeta.HeckeSeries₂
