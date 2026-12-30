import Gln.GaussianModel.AllRanks.Complexes.ProjectiveModels
import Gln.GaussianModel.AllRanks.Complexes.StabilityConditions
import Gln.GaussianModel.AllRanks.Complexes.NullityRules
import Gln.GaussianModel.AllRanks.Families.Koszul
import Gln.GaussianModel.Ramanujan.Sheaf.Regular

noncomputable section
namespace Grand
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Free Function Filter Finset GradedComplexes

section
variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r)
  {C : Type*} [Category C] [Abelian C] (M : GrMod 𝒜 C) (g : G) {R R' : Type} [Ring R] [Ring R'] (U : C ⥤ ModuleCat.{0} R) [U.Additive]

abbrev GradedComplexes.raySheaf : (Sp 0 r).Sheaf C := (affine 𝔸).sheaf M (fun n : ℤ => g + n • 𝔸.h) fun a b : ℤ => show (b - a) • 𝔸.h = _ by module

def GradedComplexes.rayElements : (affine 𝔸).Elements (fun n : ℤ => g + n • 𝔸.h) (M.map U) ((raySheaf 𝔸 M g).mod U) := Affine.elementsAt ..

theorem GradedComplexes.coords_mem (i) : (coords 0 r).val i ∈ (Sp 0 r).irr := irr_eq.ge (Ideal.subset_span ⟨i, rfl⟩)

theorem GradedComplexes.affine_coords (i) : (affine 𝔸).ring ((coords 0 r).val i) = 𝔸.x i := (affine_red ..).trans (toSpace_X 𝔸 i)

variable {𝔸 M g U}

theorem GradedComplexes.good_iff_koszul {N : GrMod 𝒜 (ModuleCat.{0} R)} {V} (E : (affine 𝔸).Elements (fun n : ℤ => g + n • 𝔸.h) N V) :
    (∀ n : ℕ, 𝔸.Good N (g + n • 𝔸.h)) ↔ ∀ n p : ℕ, V.KoszulExact (coords 0 r).form p (n : ℤ) := by
  have e (n : ℕ) : 𝔸.Good N (g + n • 𝔸.h) ↔ V.Good (n : ℤ) := natCast_zsmul 𝔸.h n ▸ E.good_iff (n : ℤ)
  simp only [e]
  refine ⟨fun h n p => Variety.Mod.koszulExact_of_good (coords 0 r).irr_le fun T _ => ?_, fun h n => ?_⟩
  · exact (congrArg V.Good (show ((n + #T : ℕ) : ℤ) = n + ∑ _ ∈ T, 1 by simp)).mp (h _)
  · exact Variety.Mod.good_of_koszulExact (fun _ : Unit => (coords 0 r).form) (fun _ => (coords 0 r).irr_le)
      (fun j => Ideal.le_radical (Ideal.prod_mem _ (mem_univ ()) (coords_mem _))) (R := .range fun n : ℕ => (n : ℤ))
      (Set.forall_mem_range.2 fun n _ _ => ⟨n + 1, rfl⟩) (Set.forall_mem_range.2 fun n _ => h n) ⟨n, rfl⟩

theorem good_transfer [U.Faithful] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (h : ∀ n : ℕ, 𝔸.Good (M.map U) (g + n • 𝔸.h))
    (U' : C ⥤ ModuleCat.{0} R') [U'.Additive] [PreservesFiniteLimits U'] [PreservesFiniteColimits U'] : ∀ n : ℕ, 𝔸.Good (M.map U') (g + n • 𝔸.h) := by
  rw [good_iff_koszul (rayElements ..)] at *
  have key {X : Variety (ZMod 0)} (E : X.Sheaf C) (s : Fin (r + 1) → X.Form) (p g) (h : (E.mod U).KoszulExact s p g) : (E.mod U').KoszulExact s p g := by
    have m (T V : Finset _) : Koszul.coef (fun j => (s j).val) V T ∈ X.deg (g + ∑ i ∈ V, (s i).deg - (g + ∑ i ∈ T, (s i).deg)) :=
      sum_mem fun i m => by
        split_ifs with e
        · exact zsmul_mem (by simpa [← e, m] using (s i).mem) _
        · exact zero_mem _
    rw [Variety.Mod.koszulExact_iff_solves] at *
    refine h.map m (r := Sum.elim (fun T => g + ∑ i ∈ T, (s i).deg) fun T => g + ∑ i ∈ T.1, (s i).deg) (fun T => Sum.rec (m T) fun V => ?_) (𝟭 C) U'
    by_cases e : T = V <;> simp [e, X.one_mem]
  exact fun n p => key _ _ _ _ (h n p)

theorem GradedComplexes.fin_of_good [BigLength R] {N : GrMod 𝒜 (ModuleCat.{0} R)} (h : ∀ n : ℕ, 𝔸.Good N (g + n • 𝔸.h) ∧ elen (N.obj (g + n • 𝔸.h)) ≠ ⊤) :
    isFin _ ((𝔸.of R).obj N) := by
  refine isFin.of_iso (KeepsFin.fin (F := 𝔸.twist R (-g)) (isFin_of_homologyLength_lt_top (E := (𝔸.twist R g).obj ((𝔸.of R).obj N)) fun n _ => ?_))
    ((𝔸.twistAdd R g (-g) 0 (by simp) ≪≫ 𝔸.twistZero R).app _)
  rw [funext (cohomologyLength_twist₂ 𝔸 R g _ _), add_comm, funext (Large.cohomologyLength_of_good₂ (h n).1), finiteSupportSum, ite_eq_left ⟨0, by simp +contextual⟩]
  simpa using (h n).2.lt_top

theorem GradedComplexes.chi_of_good [BigLength R] {N : GrMod 𝒜 (ModuleCat.{0} R)} (h : 𝔸.Good N g) : ((𝔸.of R).obj N).chi g = (elen (N.obj g)).toReal := by
  rw [Large.chi, finsum_eq_single _ 0] <;> simp +contextual only [Large.cohomologyLength_of_good₂ h] <;> simp +contextual

end

namespace GradedComplexes
open Toric
variable {E : Type} [AddCommGroup E] (𝒜 : ToricAlg E) (X : Fan E) {R R' M : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [Module 𝒜.A M]
  {N : (Val E → ℝ) → Submodule R M} {Δ P : Val E → ℝ}

variable {𝒜 X} in
theorem good_of_exact (h : ExactFrom N Δ) (p : IsPolytope P) (unit : ∀ φ P, IsPolytope P → ∀ x ∈ N P, 𝒜.unit φ • x ∈ N (P + lin φ))
    {W : GrMod (graded 𝒜 X.G) (ModuleCat.{0} R')} {g : X.G} (v : ∀ a, W.obj a →+ M) (inj : ∀ a, Injective (v a))
    (act : ∀ a b, ∀ x ∈ graded 𝒜 X.G (b - a), ∀ m, v b (W.act a b x m) = Rees.val _ x • v a m)
    (range : ∀ (n : ℕ) m, m ∈ N (Δ + P + n • X.h.1) ↔ m ∈ (v (g + n • X.h)).range) : ∀ n : ℕ, (axes 𝒜 X).Good W (g + n • X.h) := by
  obtain ⟨V, F, w, e⟩ : ∃ (V : _) (F : (affine (axes 𝒜 X)).Elements (fun n : ℤ => g + n • X.h) W V) (w : V →+ M), ∀ n m, w (F.of n m) = v _ m :=
    ⟨_, rayElements (axes 𝒜 X) W g (𝟭 _), GrMod.desc _ _ fun _ => v _, fun _ _ => GrMod.desc_of ..⟩
  have smul i (m : V) : w ((coords 0 _).val i • m) = 𝒜.unit (X.x i) • w m := F.induction (fun (n : ℤ) m => by
    have k : (coords 0 _).val i ∈ (Sp 0 (X.r + 1)).deg (n + 1 - n : ℤ) := (add_sub_cancel_left n 1).symm ▸ (coords 0 _).mem i
    rw [← F.of_act (a := n) (b := (n + 1 : ℤ)) k, e, e, affine_coords, act _ _ _ (by simpa [add_smul] using (axes 𝒜 X).mem i), Rees.val_of])
    (fun _ _ a b => by simp only [smul_add, map_add, a, b]) m
  have bij (n : ℕ) (T : Finset (Fin (X.r + 1 + 1))) : Set.BijOn w (V.deg (n + ∑ _ ∈ T, 1 : ℤ)) (N (Δ + P + n • X.h.1 + ∑ _ ∈ T, X.h.1)) := by
    have k := range (n + #T)
    rw [← natCast_zsmul X.h, add_smul, ← add_assoc] at k
    rw [sum_const, sum_const, nsmul_one, ← Nat.cast_add]
    refine ⟨fun _ m => ?_, fun _ a _ b q => ?_, fun _ m => let ⟨x, q⟩ := (k _).1 m; ⟨_, F.of_mem _ x, (e ..).trans q⟩⟩
    · obtain ⟨x, rfl⟩ := F.mem_deg.1 m; exact (k _).2 ⟨x, (e ..).symm⟩
    · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (F.mem_deg.1 a) (F.mem_deg.1 b)
      exact congrArg _ (inj _ (by rwa [e, e] at q))
  let u : AddChar E (Subring.center 𝒜.A) := ⟨fun φ => ⟨𝒜.unit φ, Subring.mem_center_iff.2 fun a => (𝒜.central φ a).symm⟩,
    Subtype.ext 𝒜.unit.map_zero_eq_one, fun _ _ => Subtype.ext (𝒜.unit.map_add_eq_mul ..)⟩
  have d (c : Finset _ → V) T : w (Koszul.d (coords 0 _).val c T) = Koszul.d (fun i => u (X.x i)) (w ∘ c) T := by
    simp only [Koszul.d_apply, map_sum, map_zsmul]; exact sum_congr rfl fun i _ => congrArg _ (smul ..)
  refine (good_iff_koszul F).2 fun n _ c m z => ?_
  obtain ⟨b, k, q⟩ := h.koszul u unit (fun _ => X.polytope) X.le (fun v => (X.exists_eq v).imp fun _ => ge_of_eq) (p.add (X.polytope.nsmul n))
    (c := w ∘ c) (fun T => add_assoc Δ .. ▸ (bij n T).1 (m.mem T)) (funext fun T => (d c T).symm.trans ((congrArg w (congrFun z T)).trans w.map_zero))
  choose b' k' q' using fun T => (bij n T).2.2 (show b T ∈ _ by rw [add_assoc Δ]; exact k T)
  obtain rfl : w ∘ b' = b := funext q'
  exact ⟨b', funext fun T => (bij n T).2.1 (sum_mem fun i m => zsmul_mem (V.smul_mem' ((coords 0 _).mem i) (k' _)
    (show (1 + (n + ∑ _ ∈ T.erase i, 1) : ℤ) = _ by rw [sum_erase_eq_sub m]; ring)) _) (m.mem T) ((d b' T).trans (congrFun q T))⟩

theorem good_self (h : ExactFrom 𝒜.sec Δ) (g : X.G) (p : IsPolytope (g.1 - Δ)) : (axes 𝒜 X).Good (selfMod _) g := by
  simpa using good_of_exact (W := selfMod (graded 𝒜 X.G)) (g := g) h p
    (fun φ P p x m => add_comm (lin φ) P ▸ 𝒜.mul_mem (isPolytope_lin φ) p (𝒜.unit_mem φ) m)
    (fun a => (Rees.val _).toAddMonoidHom.comp (graded 𝒜 X.G a).subtype) (fun _ x y e => Subtype.ext (Rees.ext x.2 y.2 e))
    (fun a b x h m => (congrArg (Rees.val _) (selfMod_act h m)).trans (map_mul ..)) (fun n m => by
      have q := (h.polytope.add p).add (X.polytope.nsmul n)
      rw [← full_eq (N := 𝒜.sec) q fun _ p => h.mono p q, add_sub_cancel]
      exact ⟨fun k => ⟨⟨_, Rees.of_mem (F := filt 𝒜 X.G) (g + n • X.h) m k⟩, Rees.val_of ..⟩, fun ⟨x, e⟩ => e ▸ Rees.val_mem x.2⟩) 0

theorem fineAxes (h : ExactFrom 𝒜.sec Δ) (m : Δ ∈ X.G) : FineAxes (axes 𝒜 X) where
  ne_zero := X.r.succ_ne_zero
  central g := (X.mem_iff.1 g.2).imp fun n d => exists_pow_mem 𝒜 X (g + n • X.h) (add_comm _ g ▸ d.1)
    fun φ l => Ideal.subset_span ⟨Rees.of_mem .., (unitForm 𝒜 _ φ l).central⟩
  regular := by
    obtain ⟨k, d⟩ := X.mem_iff.1 m
    exact (eventually_ge_atTop k).mono fun n l => good_self 𝒜 X h _ (d.mono (H' := n • X.h.1) (by rw [sub_eq_add_neg, ← sub_nsmul _ l]; exact X.polytope.nsmul _)).2

theorem eventually_fineAxes : ∀ᶠ X in fine, FineAxes (axes 𝒜 X) := let ⟨_, h⟩ := 𝒜.exact; (eventually_mem h.polytope.toric).mono (fineAxes 𝒜 · h)

variable [SMulCommClass 𝒜.A R M] (G : AddSubgroup (Val E → ℝ)) (N)
  (smul : ∀ {P Q a m}, IsPolytope P → IsPolytope Q → a ∈ 𝒜.sec P → m ∈ N Q → a • m ∈ N (P + Q))

abbrev toricMod : GrMod (graded 𝒜 G) (ModuleCat.{0} R) :=
  filtMod _ (Rees.val _) (fun D => full N D.1) fun a b _ h _ m => sub_add_cancel b.1 a ▸ 𝒜.smul_mem_full smul (Rees.val_mem h) m

theorem good_toricMod (h : ExactFrom N Δ) (g : X.G) (p : IsPolytope (g.1 - Δ)) : (axes 𝒜 X).Good (toricMod 𝒜 N X.G smul) g := by
  simpa using good_of_exact (W := toricMod 𝒜 N X.G smul) (g := g) h p (fun φ P p x m => add_comm (lin φ) P ▸ smul (isPolytope_lin φ) p (𝒜.unit_mem φ) m)
    (fun a => (full N a.1).subtype.toAddMonoidHom) (fun _ => Subtype.val_injective) (fun _ _ _ h m => congr(Rees.val _ $(DirectSum.decompose_of_mem_same _ h) • m.1)) (fun n m => by
      have q := (h.polytope.add p).add (X.polytope.nsmul n)
      rw [← full_eq (N := N) q fun _ p => h.mono p q, add_sub_cancel]
      exact ⟨fun k => ⟨⟨m, k⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩) 0

end GradedComplexes
end Grand
