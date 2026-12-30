import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Filter ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T Finset
open ProPGrothendieck.CurveTowers.W (Lw)
open ProPGrothendieck.CurveTowers.X.E (NormsSupportedOn LevelSubgroupAt)
theorem completeNormSupportLemma_holds : CompleteNormSupportLemma := by
  intro p _ Y _ _ l I τ _ hU hτ d e w dI τd nc ⟨x, xI, τx, nx⟩
  have mU : ∀ q : Y.Q, q ∈ l.U.toSubgroup := fun q => by rw [hU]; trivial
  have lk : ∀ k (q : Y.Q), q ∈ B.CharacterLevelSubgroup₂ l.τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ q).toAdd := fun k q => by
    rw [show τ q = l.τ ⟨q, mU q⟩ from (hτ ⟨q, mU q⟩).symm]; exact W.mem_mapsIntoFinitePadicExtension_iff_dvd (⟨q, mU q⟩ : l.U.toSubgroup)
  have lv : ∀ k (q : Y.Q), q ∈ LevelSubgroupAt τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ q).toAdd := fun k q => Ideal.mem_span_singleton
  have cτ : Continuous τ := by
    have : (τ : Y.Q → _) = l.τ ∘ fun q => (⟨q, mU q⟩ : l.U.toSubgroup) := funext fun q => (hτ ⟨q, mU q⟩).symm
    rw [this]; exact l.cl.1.2.1.comp (Continuous.subtype_mk continuous_id _)
  have nl : ∀ k (g : Y.Q), ∀ x ∈ B.CharacterLevelSubgroup₂ l.τ k, g⁻¹ * x * g ∈ B.CharacterLevelSubgroup₂ l.τ k := fun k g x m =>
    (lk k _).2 (by simpa only [map_mul, map_inv, inv_mul_cancel_comm] using (lk k x).1 m)
  have mo : ∀ k, B.CharacterLevelSubgroup₂ l.τ (k + 1) ≤ B.CharacterLevelSubgroup₂ l.τ k := fun k x m => (lk k x).2 ((pow_dvd_pow _ k.le_succ).trans ((lk _ x).1 m))
  refine ⟨cτ, d.1, dI, by rw [τd]; rfl, fun k => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (d.1 ^ (p ^ k - 1))⁻¹ * x * d.1 ^ (p ^ k - 1) := ⟨_, rfl⟩
  have τy : τ y = 1 := by rw [hy, map_mul, map_mul, map_inv, inv_mul_cancel_comm, τx]
  have τc : ∀ g, τ (g * y * g⁻¹) = 1 := fun g => by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, τy]
  have yI : y ∈ I := by rw [hy]; exact I.mul_mem (I.mul_mem (I.inv_mem (I.pow_mem dI _)) xI) (I.pow_mem dI _)
  have ad := (nc k).1.2.1
  have ml : ∀ q : LevelSubgroupAt τ k, q.1 ∈ B.CharacterLevelSubgroup₂ l.τ k ⊓ ⊤ := fun q => ⟨(lk k _).2 ((lv k _).1 q.2), Subgroup.mem_top _⟩
  have key : e 0 x = ∑ i : Fin (p ^ k), e k (d.1 ^ i.1 * y * (d.1 ^ i.1)⁻¹) := by
    rw [V.eq_sum_conj_norm_tower nc (Subgroup.mem_top _) nl mo k x ⟨(lk k x).2 (by rw [τx, toAdd_one]; exact dvd_zero _), Subgroup.mem_top _⟩, ← sum_range_reflect,
      Fin.sum_univ_eq_sum_range (fun n => e k (d.1 ^ n * y * (d.1 ^ n)⁻¹))]
    refine sum_congr rfl fun i hi => congrArg (e k) ?_
    have : d.1 ^ (p ^ k - 1) = d.1 ^ (p ^ k - 1 - i) * d.1 ^ i := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (mem_range.1 hi))]
    rw [hy, this]; group
  refine ⟨MonoidHom.mk' (fun q => ofAdd (e k q.1)) fun a b => by rw [← ofAdd_add, ← ad.2 _ (ml a) _ (ml b)]; rfl, y,
    fun i => ⟨d.1 ^ i.1 * y * (d.1 ^ i.1)⁻¹, (lv k _).2 (by rw [τc, toAdd_one]; exact dvd_zero _)⟩,
    continuous_ofAdd.comp (ad.1.comp_continuous continuous_subtype_val ml), ⟨yI, τy⟩, fun _ => rfl, ?_⟩
  rw [toAdd_prod]
  exact key ▸ nx
end ProPGrothendieck.CurveTowers.X
