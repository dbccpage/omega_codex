import Gln.GaussianModel.AllRanks.Families.SectionDimensions
import Gln.GaussianModel.AllRanks.LefschetzLift.Defs

noncomputable section

namespace Grand

open RamanujanBound Submodule
open scoped TensorProduct

variable {E R M : Type} [AddCommGroup E] [Module ℚ E] [Ring R] [BigLength R] [AddCommGroup M] [Module R M]

theorem ParametrisedFamilies.moduleLength_map {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (X : Submodule R M) :
    moduleLength R (X.map f) = moduleLength R (X ⧸ f.ker.comap X.subtype) := by
  rw [← f.range_domRestrict]; exact (moduleLength_congr (f.domRestrict X).quotKerEquivRange).symm

variable (R) in
def ParametrisedFamilies.gauge : QuaternionForms.Gauge R where
  of X Y := moduleLength R (X.map Y.mkQ)
  map_left f X Y := by rw [← map_comp, moduleLength_map, moduleLength_map, LinearMap.ker_comp, ker_mkQ, ker_mkQ]
  sup_left X X' Y := by
    have e : (X ⊔ X').map (X ⊔ Y).mkQ = X'.map (X ⊔ Y).mkQ := by
      rw [Submodule.map_sup, LinearMap.le_ker_iff_map.1 (le_sup_left.trans (ker_mkQ _).ge), bot_sup_eq]
    rw [moduleLength_eq_add_quotient ((X.map Y.mkQ).comap ((X ⊔ X').map Y.mkQ).subtype), moduleLength_congr (comapSubtypeEquivOfLe (map_mono le_sup_left)), ← e]
    congr 1
    rw [← ker_mkQ (X.map Y.mkQ), ← moduleLength_map, ← map_comp, moduleLength_map, moduleLength_map, LinearMap.ker_comp, ker_mkQ, ker_mkQ, comap_map_mkQ, sup_comm Y]
  eq_zero l := by rw [LinearMap.le_ker_iff_map.1 (l.trans (ker_mkQ _).ge), moduleLength_of_subsingleton]
  le_of_fg {_ _ _ X Y _} h := by
    have e : X = ⨆ Z : {Z // Z ≤ X ∧ Z.FG}, Z.1 := le_antisymm
      (fun x m => mem_iSup_of_mem ⟨R ∙ x, by simpa, fg_span_singleton x⟩ (mem_span_singleton_self x)) (iSup_le (·.2.1))
    rw [e, Submodule.map_iSup, moduleLength_iSup_of_directed fun a b => ⟨⟨_, sup_le a.2.1 b.2.1, a.2.2.sup b.2.2⟩, map_mono le_sup_left, map_mono le_sup_right⟩]
    exact iSup_le fun Z => h _ Z.2.1 Z.2.2

@[simp] theorem ParametrisedFamilies.gauge_bot (X : Submodule R M) : gauge R X ⊥ = moduleLength R X :=
  (moduleLength_congr (equivMapOfInjective _ (LinearMap.ker_eq_bot.1 (ker_mkQ ⊥)) X)).symm

abbrev ToricAlg.Sheaf.times [Algebra ℚ R] {𝒜 : ToricAlg E} (S : 𝒜.Sheaf R) [Module ℚ S.M] (V : Blocks) : (V.alg 𝒜).Sheaf R :=
  have e := V.exact_times S.exact
  have c := V.counts_times (𝔤 := ParametrisedFamilies.gauge R) (χ := S.chi) S.exact fun P p => by
    rw [zero_add, ParametrisedFamilies.gauge_bot]; exact ⟨S.finite p, S.len_sec p⟩
  { M := S.M ⊗[ℚ] V.K
    act := V.act S.act
    sec P := V.times S.sec (V.start 0 + P)
    act_mem _ _ a x := add_left_comm _ (V.start (0 : Val E → ℝ)) _ ▸ V.act_mem S.act S.act_mem a x
    exact := ⟨.zero, e.le, by simpa only [zero_add] using @e.sup, by simpa only [zero_add] using @e.inf⟩
    chi := V.chi S.chi ∘ₗ .mulLeft ℝ (Chow.ch (V.start 0))
    finite p := ParametrisedFamilies.gauge_bot (R := R) (M := S.M ⊗[ℚ] V.K) _ ▸ (c _ p).1
    len_sec p := by rw [← ParametrisedFamilies.gauge_bot, (c _ p).2, Chow.chernCharacter_add e.polytope.toric p.toric]; rfl }

end Grand
