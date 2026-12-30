import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Staircase
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
open scoped Classical
open Function Set
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Kron
variable {p n : ℕ} {Y R : Type} [TopologicalSpace Y] [CommRing R] {O Z U : Set Y} {θ : Y → Y} {μ : Set Y → R}

variable (R O Z) in
def ds : Submodule R (Set Y → R) where
  carrier := {μ | IsDist O μ ∧ ∀ U, (IsTest O U → Disjoint U Z) → μ U = 0}
  zero_mem' := ⟨IsDist.zero, fun _ _ => rfl⟩
  add_mem' a b := ⟨a.1.add b.1, fun U h => by simp [a.2 U h, b.2 U h]⟩
  smul_mem' r _ a := ⟨a.1.smul r, fun U h => by simp [a.2 U h]⟩

theorem supportedDistributions_mono {Z'} (h : Z ⊆ Z') : ds R O Z ≤ ds R O Z' := fun _ a => ⟨a.1, fun U k => a.2 U fun t => (k t).mono_right h⟩

theorem ite_mem_supportedDistributions (h : IsDist O μ) (z : ∀ U, IsTest O U → Disjoint U Z → μ U = 0) : (fun U => if IsTest O U then μ U else 0) ∈ ds R O Z :=
  ⟨h.congr fun _ => (if_pos ·), fun U k => ite_eq_right_iff.2 fun t => z U t (k t)⟩

variable [Fact p.Prime] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

theorem exists_lc_idx (co : Continuous θ) (pw : θ^[p] = id) (c : IsCompact U) (fr : ∀ y ∈ U, θ y ≠ y) :
    ∃ idx : Y → ZMod p, IsLocallyConstant idx ∧ ∀ y j, θ^[j] y ∈ U → ∀ k : ℕ, idx (θ^[k] y) = idx y + k := by
  obtain ⟨T, hT⟩ := c.elim_finite_subcover (fun w : LocallyConstant Y (Fin 2) => {y | w (θ y) ≠ w y})
    (fun w => isOpen_ne_fun (w.continuous.comp co) w.continuous) fun y m => by
      obtain ⟨W, t, a⟩ := exists_test (compl_singleton_mem_nhds (fr y m).symm)
      exact mem_iUnion.2 ⟨.ofIsClopen t.isClopen, by simp [LocallyConstant.ofIsClopen, a, show θ y ∉ W from (t.sub · rfl)]⟩
  let q (y : Y) (a : ZMod p) (w : T) := w.1 (θ^[a.val] y)
  let F (x : ZMod p → T → Fin 2) (a : ZMod p) := x (a + 1)
  have Fj (j x) : F^[j] x = fun a => x (a + j) := by induction j generalizing x <;> simp [*, F, add_assoc]
  have sc : Semiconj q θ F := fun y => by
    ext a w : 2; simp only [q, F, ZMod.val_add, ZMod.val_one]; rw [IsPeriodicPt.iterate_mod_apply (congrFun pw y)]; rfl
  obtain ⟨idx, h⟩ := exists_idx (p := p) (F := F) (by ext1; simp [Fj])
  have lc : IsLocallyConstant q := (IsLocallyConstant.iff_continuous q).2 (continuous_pi fun _ => continuous_pi fun w => w.1.continuous.comp (co.iterate _))
  refine ⟨idx ∘ q, lc.comp _, fun y j m k => (congrArg idx (sc.iterate_right k y)).trans (h _ (fun e => ?_) k)⟩
  obtain ⟨w, l, ne⟩ := mem_iUnion₂.1 (hT m)
  have : q (θ (θ^[j] y)) = q (θ^[j] y) := by rw [sc, sc.iterate_right j, iterate_fixed e, e]
  exact ne (by simpa [q] using congrFun₂ this 0 ⟨w, l⟩)

theorem exists_off_fixed (ch : (p : R) = 0) (co : Continuous θ) (pw : θ^[p] = id) (hO : ∀ U, IsTest O U → IsTest O (θ ⁻¹' U)) (hZ : MapsTo θ Z Z)
    (h : μ ∈ ds R O Z) (cl : ∀ U, alt p n (fun j => μ (θ^[j] ⁻¹' U)) = 0) :
    ∃ ν ∈ ds R O Z, ∀ U, IsTest O U → (∀ y ∈ U, θ y ≠ y) → alt p (n + 1) (fun j => ν (θ^[j] ⁻¹' U)) = μ U := by
  have : Module (ZMod p) R := AddCommGroup.zmodModule (by simp [ch])
  let O' := {y ∈ O | θ y ≠ y}
  let A := schwartzFunctionsOn (ZMod p) O'
  have le : O' ⊆ O := fun _ => And.left
  have inj : Injective θ := .of_comp (f := θ^[p - 1]) (by rw [← iterate_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel NeZero.one_le, pw]; exact injective_id)
  have ts (j) {U} (t : IsTest O' U) : IsTest O' (θ^[j] ⁻¹' U) := by
    induction j with
    | zero => exact t
    | succ j t => exact (hO _ (t.mono le)).of_sub fun y m => ⟨(hO _ (t.mono le)).sub m, inj.ne_iff.1 (t.sub m).2⟩
  obtain ⟨I, hI⟩ : ∃ I : (Y → ZMod p) →ₗ[ZMod p] R, ∀ U, IsTest O' U → I (U.indicator 1) = μ U := by
    obtain ⟨I, e⟩ := (h.1.mono le).exists_linear (R := ZMod p)
    obtain ⟨I, rfl⟩ := I.exists_extend
    exact ⟨I, e⟩
  let L (j : ℕ) := LinearMap.funLeft (ZMod p) (ZMod p) θ^[j]
  have Li (j) (U : Set Y) : L j (U.indicator 1) = (θ^[j] ⁻¹' U).indicator 1 := rfl
  have La (m f) : alt p m L f = alt p m (L · f) := map_alt (LinearMap.evalAddMonoidHom f) L
  have A1 {f} (m : f ∈ A) : IsLocallyConstant f ∧ ∃ U, IsTest O' U ∧ ∀ y ∉ U, f y = 0 := by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨⟨U, t⟩, rfl⟩ := m; exact ⟨(LocallyConstant.charFn _ t.isClopen).2, U, t, by simp⟩
    | zero => exact ⟨.const _, ∅, .empty, by simp⟩
    | add f g _ _ a b => obtain ⟨a, U, t, e⟩ := a; obtain ⟨b, W, u, k⟩ := b; exact ⟨a.add b, _, t.union u, by simp +contextual [e, k]⟩
    | smul r f _ a => obtain ⟨a, U, t, e⟩ := a; exact ⟨a.comp (r * ·), U, t, by simp +contextual [e]⟩
  have A2 (j) : A ≤ A.comap (L j) := Submodule.span_le.2 (range_subset_iff.2 fun U => (ts j U.2).mem_schwartzFunctionsOn (R := ZMod p))
  have A3 : A ≤ LinearMap.ker (I ∘ₗ alt p n L) := Submodule.span_le.2 (range_subset_iff.2 fun U => by
    simp [La, map_alt, Li, hI _ (ts _ U.2), cl])
  have A4 {f} (m : f ∈ A) (z : ∀ y ∈ Z, f y = 0) : I f = 0 := by
    obtain ⟨lc, U, t, e⟩ := A1 m
    have : f = ∑ a : ZMod p, a • (U ∩ {y | f y = a}).indicator 1 := by ext y; by_cases m : y ∈ U <;> simp [indicator, m, e y]
    rw [this, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases o : a = 0; simp [o]
    rw [map_smul, hI _ (t.inter (lc.isClopen_fiber a)), h.2 _ fun _ => disjoint_left.2 fun y m k => o (m.2.symm.trans (z y k)), smul_zero]
  let res := LinearMap.funLeft (ZMod p) (ZMod p) (Subtype.val : Z → Y)
  let Θ := res ∘ₗ alt p (n + 1) L ∘ₗ A.subtype
  have ker : LinearMap.ker Θ ≤ LinearMap.ker (I ∘ₗ A.subtype) := by
    rintro ⟨f, m⟩ z
    obtain ⟨-, U, t, e⟩ := A1 m
    obtain ⟨idx, lc, hi⟩ := exists_lc_idx co pw t.compact fun y m => (t.sub m).2
    have gm : (fun y => prim (n + 1) (idx y) fun j => f (θ^[j] y)) ∈ A := by
      convert A.sum_mem (t := .univ) (f := fun a y => if idx y = a then prim (n + 1) a (L · f) y else 0) fun a _ => ?_ using 1
      · ext y; simp [prim_apply, L]
      obtain ⟨l, U, t, e⟩ := A1 (prim_mem (n := n + 1) (a := a) (x := (L · f)) fun j => A2 j m)
      exact mem_schwartzFunctionsOn (lc.comp₂ l fun b x => if b = a then x else 0) t (by simp +contextual [e])
    refine .trans (b := I (alt p n L _)) ?_ (A3 gm)
    refine sub_eq_zero.1 ((map_sub I _ _).symm.trans (A4 (sub_mem m (La .. ▸ alt_mem fun j => A2 j gm)) fun y l => sub_eq_zero.2 ?_))
    rw [La, alt_apply, alt_mod (m := n + 1 + 1) (by omega)]
    by_cases o : ∃ j, θ^[j] y ∈ U
    · have := alt_prim (n := n + 1) (idx y) (fun j => f (θ^[j] y)) fun k => by
        simpa [Θ, res, La, alt_apply, L, iterate_add_apply] using congrFun z ⟨_, hZ.iterate k l⟩
      simpa [L, hi y _ o.choose_spec, iterate_add_apply] using this.symm
    · simp [L, ← iterate_add_apply, fun j => e _ (not_exists.1 o j), e y (not_exists.1 o 0)]
  obtain ⟨ρ, hρ⟩ := ((LinearMap.ker Θ).liftQ Θ le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : _ →ₗ[ZMod p] R, ∀ f, Λ (Θ f) = I f :=
    ⟨Submodule.liftQ _ _ ker ∘ₗ ρ, fun f => congrArg (Submodule.liftQ _ _ ker) (LinearMap.congr_fun hρ (Submodule.Quotient.mk f))⟩
  refine ⟨_, ite_mem_supportedDistributions (μ := fun U => Λ (res (U.indicator 1))) ((isDist_indicator (1 : ZMod p)).map (Λ ∘ₗ res).toAddMonoidHom)
    fun U _ k => (congrArg Λ (funext fun y => indicator_of_notMem (disjoint_right.1 k y.2) _)).trans Λ.map_zero, fun U t fr => ?_⟩
  replace t : IsTest O' U := t.of_sub fun y m => ⟨t.sub m, fr y m⟩
  simpa [Θ, La, map_alt, Li, hI U t, (ts _ t).mono le] using hΛ ⟨_, t.mem_schwartzFunctionsOn⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient
