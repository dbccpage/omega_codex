import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldReciprocity.WildInertiaStep
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.DegreeOnePlace
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.CharacterOrder
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ PuncturedLineFrobeniusOrbits
theorem ramificationOfDerivations_holds : RamificationOfDerivations := by
  intro hD _ hI hA l p _ ka K _ _ _ hB pi M₀ f ch et hpi hc hG₀ x hx s hs i hi
  have ⟨hp, hlp, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hG := galOf_union pi M₀ (insert x f.support) ch et hG₀
  have hxM : x ∈ M₀ ∪ insert x f.support := by simp
  have hf : f.support ⊆ M₀ ∪ insert x f.support := (Finset.subset_insert _ _).trans Finset.subset_union_right
  generalize M₀ ∪ insert x f.support = M at hG hxM hf
  have cp : ∀ n : ℕ, IsHeckeCharacterModDivisor f (ch ^ n) := fun n => ⟨hc.1, hc.2.1.imp fun m h => ⟨h.1, fun u => by
      rw [MonoidHom.pow_apply, ← pow_mul, mul_comm, pow_mul, h.2, one_pow]⟩,
    fun u hu => by rw [MonoidHom.pow_apply, hc.2.2.1 u hu, one_pow], fun u hu => by rw [MonoidHom.pow_apply, hc.2.2.2 u hu, one_pow]⟩
  have gp : ∀ n : ℕ, GalOf pi M (ch ^ n) (et ^ n) := fun n => ⟨Subgroup.isOpen_mono (H₁ := et.ker) (fun g hg => by
      rw [MonoidHom.mem_ker, MonoidHom.pow_apply, show et g = 1 from hg, one_pow]) hG.1,
    fun w a b j hj => by rw [MonoidHom.pow_apply, hG.2.1 w a b j hj, one_pow],
    fun v hv g hg => by rw [MonoidHom.pow_apply, MonoidHom.pow_apply, hG.2.2 v hv g hg]⟩
  have down : ∀ k : ℕ, et i ^ p ^ k = 1 → et i = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun h => ih (WildInertiaStep.step hD hI hA hB hpi (cp (p ^ k)) (gp _) hf x hx s hs i hi (by
        rw [MonoidHom.pow_apply, ← pow_mul, ← pow_succ, h]))
  obtain ⟨n, n0, hn⟩ := hc.2.1
  have hn' : ∀ g, et g ^ n = 1 := fun g => by
    obtain ⟨c, rfl⟩ : orderOf ch ∣ n := orderOf_dvd_of_pow_eq_one (MonoidHom.ext hn)
    rw [pow_mul, etOrd_holds l ka K hK pi M ch et hG g, one_pow]
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.ne_one
  obtain ⟨b, hb⟩ := CharactersOfPrimeOrder.bd M f
  have un : ∀ (u : Ide ka K) v, IsUnitAtAllPlaces u → f v = 0 → Og v (ideleComponentFamily u v - 1) (f v) := fun u v hu e => by
    rw [e]; exact BoundedPoleProjection.of_mem (sub_mem ((v.1.valuation_le_one_iff _).1 (hu v).le) (one_mem _))
  refine down (a + b) (tameConductorDescent_of_noRationalPlace (primGNoRat_of_deg1 primNDeg1_holds) l p hp hlp ka K hK pi hpi (et ^ p ^ (a + b)) (gp _).1
    ⟨m, Nat.pos_of_mul_pos_left n0, hm, fun g => by
      rw [MonoidHom.pow_apply, ← pow_mul, pow_add, mul_right_comm, pow_mul, hn', one_pow]⟩ M _
    ⟨(cp _).2.1, (cp _).2.2.1, fun u hu hu' => ?_⟩ (gp _) x hxM (fun u hu => ?_) s hs i hi)
  · rw [MonoidHom.pow_apply, ← map_pow]
    have e : ∀ v, ideleComponentFamily (u ^ p ^ (a + b)) v = ideleComponentFamily u v ^ p ^ (a + b) := fun v => by simp [ideleComponentFamily]
    have hU : IsUnitAtAllPlaces (u ^ p ^ (a + b)) := fun v => by
      change v.1.valuation (ideleComponentFamily _ v) = 1
      rw [e, map_pow, show v.1.valuation (ideleComponentFamily u v) = 1 from hu v, one_pow]
    refine hc.2.2.2 _ (Subgroup.subset_closure ⟨hU, fun v => ?_⟩)
    by_cases z : f v = 0
    · exact un _ v hU z
    have hv := hf (Finsupp.mem_support_iff.2 z)
    have e' : ideleComponentFamily u v ^ p ^ (a + b) - 1 = (ideleComponentFamily u v - 1) ^ p ^ (a + b) := by rw [sub_pow_char_pow, one_pow]
    rw [e, e']
    refine BoundedPoleProjection.mono (m := (p ^ (a + b) : ℕ)) (fun t ht => ?_) ?_
    · rw [map_pow, zpow_natCast]
      exact pow_le_pow_left' (ht.2 _ (hu' v hv)) _
    · have := hb v hv
      have := Nat.lt_pow_self hp.one_lt (n := a + b)
      omega
  · have hU : IsUnitAtAllPlaces u := fun v => by
      by_cases q : v = x
      · rw [q]; exact hu.2
      · rw [hu.1 v q]; simp
    refine (cp _).2.2.2 _ (Subgroup.subset_closure ⟨hU, fun v => ?_⟩)
    by_cases q : v = x
    · exact un u v hU (q ▸ hx)
    · rw [ideleComponentFamily, hu.1 v q, Units.val_one, sub_self]; exact BoundedPoleProjection.zero
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
