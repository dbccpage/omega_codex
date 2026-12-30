import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Defs
import Gln.ArtinConjecture.AllFields.Chains.PullbackLemmas
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.O
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K L G M V V₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Group G] [MulSemiringAction G L] [AddCommGroup M]

theorem finsum_fixed (ch : ∀ x : M, p • x = 0) (θ : V → V) (o : θ^[p] = id) {g : V → M} (fin : (support g).Finite) (inv : ∀ x, g (θ x) = g x)
    {j : V₀ → V} (inj : Injective j) (r : ∀ x, x ∈ Set.range j ↔ θ x = x) : ∑ᶠ x, g x = ∑ᶠ x, g (j x) := by
  have θi : Injective θ := .of_comp (f := θ^[p.pred]) (by rw [iterate_pred_comp_of_pos _ (NeZero.pos p), o]; exact injective_id)
  rw [← finsum_mem_range inj, finsum_mem_eq_sum_filter _ _ fin, finsum_eq_sum _ fin, ← Finset.sum_filter_add_sum_filter_not _ (· ∈ Set.range j), add_eq_left]
  refine (Finset.sum_comp id g).trans (Finset.sum_eq_zero fun w _ => ?_)
  have k (T : Finset V) (m : Set.MapsTo θ T T) (n : ∀ x ∈ T, θ x ≠ x) : T.card • w = 0 := by
    have := Equiv.Perm.card_fixedPoints_modEq (f := m.restrict) (p := p) (n := 1) (by
      rw [pow_one]; exact funext fun x => Subtype.ext ((m.coe_iterate_restrict x p).trans (congrFun o _)))
    rw [@Fintype.card_eq_zero (fixedPoints _) _ ⟨fun x => n _ x.1.2 (congrArg Subtype.val x.2)⟩] at this
    obtain ⟨a, e⟩ : p ∣ T.card := by simpa [Nat.modEq_zero_iff_dvd] using this
    rw [e, mul_smul, ch]
  exact k _ (fun x m => by simpa [-Set.mem_range, r, inv, θi.eq_iff] using m) (by simp +contextual [-Set.mem_range, r])

def based : Set (List (SubspaceFlagVertex K N)) := {t | ∀ v ∈ t.head?, v.g = 1}

theorem map_based (i : K →+* L) (t : List (SubspaceFlagVertex K N)) : t.map (vertexEmbeddingMap i) ∈ based ↔ t ∈ based := by
  have : Injective (generalLinearEmbeddingMap (N := N) i) := Units.map_injective (Matrix.map_injective i.injective)
  simp [based, vertexEmbeddingMap, map_eq_one_iff _ this]

theorem sum_based {g : List (SubspaceFlagVertex K N) → M} (inv : ∀ (γ : GeneralLinearOver K N) t, g (List.map (γ • ·) t) = g t) : (tits K N).sum g = ∑ᶠ t, based.indicator g t ∧
    ((support fun o : Pl.SimplexOrbits (tits K N) => g o.out).Finite → (support (based.indicator g)).Finite) := by
  have v : (tits K N).Valid := Cut.valid_tits
  have e (t) : g (Quot.mk _ t : Pl.SimplexOrbits (tits K N)).out = g t := by obtain ⟨γ, e⟩ := Pl.exists_rep v t; rw [← e]; exact inv γ t
  have b : Set.BijOn (Quot.mk _ : _ → Pl.SimplexOrbits (tits K N)) based .univ := by
    refine ⟨fun _ _ => trivial, fun s a t b e => ?_, ?_⟩
    · obtain ⟨γ, x⟩ := Pl.exists_rep v s
      obtain ⟨δ, y⟩ := Pl.exists_rep v t
      obtain ⟨γ, rfl⟩ : ∃ γ, s.map ((tits K N).act γ) = t := ⟨δ⁻¹ * γ, by rw [← Pl.mv_mv v, x, e, ← y, Pl.mv_inv v]⟩
      rcases s with _ | ⟨w, s⟩
      · rfl
      have : γ * w.g = 1 := b _ rfl
      rw [a w rfl, mul_one] at this
      rw [this, Pl.mv_one v]
    · rintro ⟨_ | ⟨w, t⟩⟩ -
      exacts [⟨[], by simp [based], rfl⟩, ⟨_, by rintro _ ⟨⟩; exact inv_mul_cancel w.g, (Quot.sound ⟨w.g⁻¹, rfl⟩).symm⟩]
  refine ⟨?_, fun f => ?_⟩
  · rw [← finsum_mem_def, Fib.sum, ← finsum_mem_univ]; exact (finsum_mem_eq_of_bijOn _ b fun t _ => (e t).symm).symm
  · rw [Set.support_indicator]; exact f.of_injOn (fun t m => by simpa [e] using m.2) (b.injOn.mono Set.inter_subset_left)

theorem sum_gal (τ : G) {g : List (SubspaceFlagVertex L N) → M} (inv : ∀ (γ : GeneralLinearOver L N) t, g (List.map (γ • ·) t) = g t) :
    (tits L N).sum g = (tits L N).sum fun t => g (t.map (vertexEmbeddingMap (gal L τ))) := by
  rw [(sum_based inv).1, (sum_based fun γ t => by simpa [comp_def, vertexEmbeddingMap_smul] using inv (generalLinearEmbeddingMap (gal L τ) γ) (t.map (vertexEmbeddingMap (gal L τ)))).1]
  exact (finsum_eq_of_bijective _ (Bijective.list_map ⟨vertexEmbeddingMap_injective (gal L τ), fun v => ⟨vertexEmbeddingMap (gal L τ⁻¹) v, by simp [← vertexEmbeddingMap_comp, ← gal_mul]⟩⟩)
    fun t => by simp only [Set.indicator_apply, map_based]).symm

variable {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G} (h : IsLayer X T Y S i σ)
include h

theorem functor (F : (L →+* L) → V → V) (one : ∀ x, F (.id L) x = x) (mul : ∀ a b x, F (RingHom.comp b a) x = F b (F a x)) :
    (F (gal L σ))^[p] = id ∧ ∀ x, (∀ τ : Subgroup.zpowers σ, F (gal L τ) x = x) ↔ F (gal L σ) x = x := by
  let _ : MulAction G V := @MulAction.ofEndHom _ _ _ ⟨⟨fun τ => F (gal L τ), by rw [gal_one]; exact funext one⟩, fun a b => by
    dsimp only; rw [gal_mul]; exact funext (mul _ _)⟩
  refine ⟨(smul_iterate (α := V) σ p).trans (by ext; simp [← h.order]), fun x => ⟨fun a => a ⟨σ, Subgroup.mem_zpowers _⟩, fun a τ => ?_⟩⟩
  exact Subgroup.zpowers_le (H := MulAction.stabilizer G x).2 a τ.2

theorem sum_fixed (ch : ∀ x : M, p • x = 0) {g : List (SubspaceFlagVertex L N) → M} (inv : ∀ (γ : GeneralLinearOver L N) t, g (List.map (γ • ·) t) = g t)
    (fin : (support fun o : Pl.SimplexOrbits (tits L N) => g o.out).Finite) (e : ∀ t, g (List.map (vertexEmbeddingMap (gal L σ)) t) = g t) :
    (tits L N).sum g = (tits K N).sum fun t => g (t.map (vertexEmbeddingMap i)) := by
  obtain ⟨o, f⟩ := functor h (vertexEmbeddingMap (N := N)) vertexEmbeddingMap_id vertexEmbeddingMap_comp
  have it (θ : SubspaceFlagVertex L N → SubspaceFlagVertex L N) (n) : (List.map θ)^[n] = List.map θ^[n] := by induction n <;> simp [*]
  rw [(sum_based inv).1, (sum_based fun γ t => by simpa [comp_def, vertexEmbeddingMap_smul] using inv (generalLinearEmbeddingMap i γ) (t.map (vertexEmbeddingMap i))).1,
    finsum_fixed ch (List.map (vertexEmbeddingMap (gal L σ))) (by simp [it, o]) ((sum_based inv).2 fin) (fun t => by simp only [Set.indicator_apply, map_based, e])
      (vertexEmbeddingMap_injective i).list_map fun t => ?_]
  · simp only [Set.indicator_apply, map_based]
  conv_rhs => rhs; rw [← t.map_id]
  simp only [Set.range_list_map, Set.mem_setOf, h.fixed.bx, f, List.map_inj_left, id]

end ArtinAllFields.SphereSpectrum.BrauerQuotient.O
