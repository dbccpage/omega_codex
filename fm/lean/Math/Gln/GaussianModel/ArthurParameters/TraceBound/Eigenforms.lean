import Gln.GaussianModel.ArthurParameters.Trace.Limit.PureClassesInChart
import Gln.GaussianModel.ArthurParameters.TraceBound.CharacterEigenvalue
import Gln.GaussianModel.ArthurParameters.TraceBound.NeighbouringChambers
import Gln.GaussianModel.ArthurParameters.Satake.DividedDifferences
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.RetracingClass

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {D : List C.Node}
  {𝔖 : Setup G 𝔊 (D ++ D.reverse)} [𝔖.Wide] {E : Embedding 𝔖} {M : E.Moduli} {ξ : (ι → ℤ) × ℤ →+ ℤ} {h : G.Contracts ξ} (A : M.Atlas (sides 𝔊 D h))
open Satake (Mat correspondenceCycle dual moment positive)

theorem exists_eigenform [Nonempty ι] {l} (hl : ∀ i ε, bundle ε (sides 𝔊 D h i).F.lam = l (Satake.walk (half D i) ε.1)) {x : ∀ i, Mat (half D i) (half D i)}
    (prim : ∀ i, Satake.IsPrimitive (x i)) (opp : ∀ i w, correspondenceCycle (x !i) w = correspondenceCycle (dual (x i)) w) {c : ℝ} (ne : c ≠ 0)
    (low : ∀ i, ∀ j < (positive C).card, moment l (x i) j = 0) (top : ∀ i, moment l (x i) (positive C).card = (c : ℂ) • Satake.Δ C)
    (pr : ∀ i, ∃ N ≤ 𝔊.p ^ (𝔊.F₀.f - 1), Limit.Precise (sides 𝔊 D h i).F N) :
    ∃ m : ∀ i, (sides 𝔊 D h i).F.cone.EigenvectorSplitting, (∀ i, ∑ d ∈ (m i).weights, |(m i).mass d| ≤ Fintype.card (Satake.Sub (half D i)) ^ 2) ∧
      (∀ i, (m i).Positive (positive C).card) ∧ (m false).profile ((sides 𝔊 D h false).F.detector (D := D) rfl).z ≠ 0 ∧
      ∀ {H : Type} [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ 𝔖.Γ H} (f : equivariant (base 𝔊) (inclusion 𝔖) ρ) {g j} {z : Bool → _},
        (∀ v, f.1 v ≠ 0) → Satake.IsForm 𝔊.q g (hop ·) f.1 → (∀ i, Satake.HasCharacter 𝔊.q (dual (x i)) (z i)) →
        (∀ i, ∃ N ≤ 𝔖.radius / 4, ∃ d, ∀ (F M : Type) [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
          (T : Satake.Trace F M 𝔊.q N (sides 𝔊 D h i).word) (f), Satake.IsForm 𝔊.q g T.B f →
            T.tr [] d (.of fun y _ => l (Satake.walk (half D i) y.2.1) ^ (j + 1) * correspondenceCycle (x i) _ y.2) f = 0) →
        ∃ F : A.carrier.Eigenform m ρ D.length j, F.b false * F.b true = z false g * z true g / 𝔊.q ^ D.length := by
  have : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
  have len (i) : (half D i).length = D.length := by cases i <;> simp [half]
  obtain ⟨s, abs, sq, pos⟩ : ∃ s : ℝ, |s| = 1 ∧ (s * s : ℂ) = 1 ∧ 0 < s * c := ne.lt_or_gt.elim (fun _ => ⟨-1, by simpa⟩) fun _ => ⟨1, by simpa⟩
  choose m mass positive cyc profile using fun i => Limit.exists_eigenvectorSplitting (sides 𝔊 D h i).F rfl (prim i) (hl i) abs pos (low i) (top i)
  choose y o dim cls gen using cyc
  refine ⟨m, mass, positive, fun zero => ?_, fun {H _ _ ρ} f {g j z} no form char kills => ?_⟩
  · obtain ⟨a, na, p⟩ := Limit.exists_isProbe_detector_smul_one (D := D) (sides 𝔊 D h false).F rfl
    have e : x false = 0 := by simpa [zero, (prim _).idem, na] using profile false _ (a • (1 : Mat (half D false) _)) p
    exact Satake.Δ_ne_zero (C := C) (by simpa [e, moment, ne] using (top false).symm)
  refine ⟨⟨fun _ (c : 𝔖.Site) => f.1 c.γ, fun e => (𝔖.exists_site (one_mem _)).elim fun _ p => p.2.elim fun c _ => no _ (congrFun e c),
    fun i => cycle M (sides 𝔊 D h i) ρ (A.t i) (f.1 ·.γ) (y i), fun i => ?_, fun i => ?_, fun i u v e => ?_,
    fun i => s * z i g / (sides 𝔊 D h !i).F.q ^ D.length, fun {i} (c : 𝔖.Site) v mem => ?_⟩, ?_⟩
  · refine (cycle_apply ..).trans (Finset.sum_congr rfl fun d _ => (DFunLike.congr_fun (test_ringChar (M := M) (ρ := ρ) _) _).trans <| .trans ((Limit.transports A.carrier (i := i) d).gen ρ
      (a := (m i).x.mapDomain fun a : _ × ℤ => (sides 𝔊 D h i).F.cone.point a.1) (core_dom M _ ρ _ d.γ (f.1 d.γ)) (Limit.mem_rat_core _) (fun _ h => ?_) (o i) (.trans ?_ (gen i))).symm ?_)
    · classical
      obtain ⟨a, mem, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
      exact Ideal.span_le.2 (Set.range_subset_iff.2 ((m i).x_le a mem))
    all_goals exact Finsupp.sum_mapDomain_index (fun _ => zero_smul ..) fun _ _ _ => add_smul ..
  · rw [cycle_apply, ← (y i).sum_single]
    simp only [map_finsuppSum]
    refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun v mem => ?_
    obtain ⟨r, iff, e⟩ := (isMap_chart (M.chart (sides 𝔊 D h i) d.γ (A.t i))).push_single (o i mem)
    obtain rfl | ne := eq_or_ne r 0 <;> simp only [e, test, Finsupp.linearCombination_single]
    · simp
    exact Submodule.smul_mem _ _ (M.cover.cyc_mem_below (by rw [iff.1 ne, dim i v mem, len]; omega) _)
  · have near {u} : (Variety.Test.chern (A.L i) ^ (u + 1) : Module.End ℂ _) (cycle M (sides 𝔊 D h i) ρ (A.t i) (f.1 ·.γ) (y i)) = 0 := by
      rw [pow_succ, Module.End.mul_apply, chern_cycle (A.near i) (o i), ← chern_cycle (L := 0) (fun _ => map_zero _) (o i)]; simp
    obtain ⟨N, le, d, K⟩ := kills i
    have far := chern_pow_cycle (M := M) (j := j + 1) (d := d) (v := correspondenceCycle (x i) _) le (by simpa only [hl] using K) form (A.a_pos i) (A.far i) (o i) (cls i)
    change (Variety.Test.chern (A.L false) ^ u * Variety.Test.chern (A.L true) ^ v : Module.End ℂ (M.cover.Test ρ)) _ = 0
    cases i
    · obtain _ | u := u
      · rwa [pow_zero, one_mul, show v = j + 1 by omega]
      rw [(Commute.pow_pow (a := Variety.Test.chern (A.L false)) (b := Variety.Test.chern (A.L true)) (LinearMap.ext (Variety.Test.chern_comm _ _)) ..).eq,
        Module.End.mul_apply, near, map_zero]
    obtain _ | v := v
    · rwa [pow_zero, mul_one, show u = j + 1 by omega]
    rw [Module.End.mul_apply, near, map_zero]
  · obtain ⟨B, p⟩ := Limit.exists_hasClassOfMorphism (D := half D i) _ rfl mem
    refine (against_cycle A (pr i).choose_spec.2 (pr i).choose_spec.1 c p (prim i).dual.hom (o !i) (by simpa only [len] using dim !i) (opp i _ ▸ cls !i) f
      (fun _ => rfl) (fun _ => walk_of_character_ne_zero) rfl).trans ?_
    rw [finsum_character_smul_eq (prim i) (char i) form p.hom (profile i v B p), map_smul, smul_smul, len]
    exact congrArg₂ _ (by ring) rfl
  change _ / (𝔊.q : ℂ) ^ _ * (_ / ((1 : ℕ) : ℂ) ^ _) = _
  rw [Nat.cast_one, one_pow]
  linear_combination z false g * z true g / 𝔊.q ^ D.length * sq

end ArthurParameters.Bound
