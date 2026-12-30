import Gln.GaussianModel.ArthurParameters.Tower.ExternalProduct02
import Gln.GaussianModel.ArthurParameters.Tower.SheafBundleProduct
import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.ClassOfFlatModule
import Gln.GaussianModel.Ramanujan.Stability.Norm

namespace ArthurParameters

open CategoryTheory Limits Module RamanujanBound Variety Spectator Function Axes Pairing

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {q : ℕ} {X : Variety k} {R : Type} [Ring R] [BigLength R] {𝔏 𝔅 : (base k q).Alg} {𝒜 : X.Alg} {N N' : Spectator.Sheaf 𝔏}

def Spectator.Sheaf.Second.sections (α : N.Second 𝔅) (W : Bundle 𝔅) (j : ℤ) : Submodule k (W.ι → N.mod) :=
  .span k {x | (∀ a, x a ∈ N.mod.deg (j + W.twist : ℤ)) ∧ ∀ i a, ∑ b, α.ρ (W.e i a b) (x b) = var k i ^ W.c • x a}

namespace Tower

variable {α : N.Second 𝔅} {W : Bundle 𝔅} {n : ℕ}

theorem IsSections.finrank_eq (S : IsSections α W n N') : finrank k (N'.mod.deg (0 : ℤ)) = finrank k (α.sections W n) := by
  refine (Submodule.equivMapOfInjective (S.val.restrictScalars k) S.injective _).finrank_eq.trans
    (congrArg (fun S : Submodule k _ => finrank k S) ((Submodule.span_eq _).symm.trans (congrArg _ (Set.ext fun x => ⟨?_, fun h => ?_⟩))))
  · rintro ⟨m, h, rfl⟩
    exact ⟨by simpa using S.mem.1 h, S.range.1 ⟨m, rfl⟩⟩
  · obtain ⟨m, rfl⟩ := S.range.2 h.2
    exact ⟨m, S.mem.2 (by simpa using h.1), rfl⟩

variable (α W) in
theorem finrank_sections_le (j : ℤ) : finrank k (α.sections W j) ≤ Fintype.card W.ι * finrank k (N.mod.deg (j + W.twist : ℤ)) :=
  (Submodule.finrank_mono (t := ((N.mod.deg (j + W.twist : ℤ)).subtype.compLeft W.ι).range) (Submodule.span_le.2 fun _ h => ⟨fun a => ⟨_, h.1 a⟩, rfl⟩)).trans
    ((LinearMap.finrank_range_le _).trans (by simp [finrank_pi_fintype]))

variable (k q) in
def start (d : ℕ) : ℕ := (exists_sections k q d).choose

variable [Nonneg 𝔏]

variable (N) in
def euler (d : ℕ) (V : Bundle 𝔏) : ℝ := extra q fun s => finrank k (N.second.sections V ((s + 1) * start k q d : ℕ))

theorem le_size {𝔏 : (base k q).Alg} (N : Spectator.Sheaf 𝔏) {j b : ℕ} (h : j ≤ b) : finrank k (N.mod.deg (j : ℤ)) ≤ N.size b :=
  Finset.single_le_sum (f := fun j : ℕ => (finrank k (N.mod.deg (j : ℤ)) : ℝ)) (by simp) (Finset.mem_range_succ_iff.2 h)

variable (𝔏) in
theorem exists_euler_le (d : ℕ) : ∃ C ≥ 0, ∀ᶠ b in Filter.atTop, ∀ (N : Spectator.Sheaf 𝔏) w, IsBoundedBundleCombination d w → |Finsupp.linearCombination ℝ (euler N d) w| ≤ C * N.size b := by
  refine ⟨d * ∑ s ∈ .range (q + 1), ((q + 1).choose (s + 1) : ℝ), by positivity, (Filter.eventually_ge_atTop ((q + 1) * start k q d + d)).mono fun b le N w h => ?_⟩
  have : 0 ≤ N.size b := (Nat.cast_nonneg _).trans (le_size N le_rfl)
  grw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.abs_sum_le_sum_abs, ← h.cost, Finsupp.sum, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun V m => ?_
  rw [smul_eq_mul, abs_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  gcongr
  grw [euler, extra, LinearMap.sum_apply, Finset.abs_sum_le_sum_abs]
  refine Finset.sum_le_sum fun s hs => ?_
  grw [mul_left_comm, ← le_size N (j := (s + 1) * start k q d + V.twist) (by grw [(h.degrees V m).1, Finset.mem_range_succ_iff.1 hs, le])]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  exact_mod_cast Nat.mul_le_mul_left _ (finrank_sections_le N.second V _)

theorem additive_copies {𝔸 : Axes 𝒜.deg n} {f : 𝔸.Mod R → ℝ} (add : TriAdditive f) {M} (h : isFin _ ((𝔸.of R).obj M)) (m : ℕ) :
    ∃ h', f ⟨(𝔸.of R).obj (⨁ fun _ : Fin m => M), h'⟩ = m * f ⟨_, h⟩ := by
  induction m with
  | zero =>
    have z : IsZero ((𝔸.of R).obj (⨁ fun _ : Fin 0 => M)) := Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ nofun))
    exact ⟨.of_isZero z, (add.zero (FinPart.isZero_iff.2 z)).trans (by simp)⟩
  | succ m ih =>
    obtain ⟨fin, e⟩ := ih
    have t := (𝔸.isTri_of (S := .mk (X₁ := ⨁ fun _ : Fin m => M) (X₂ := ⨁ fun _ : Fin (m + 1) => M) (biproduct.lift (Fin.cons 0 (biproduct.π _))) (biproduct.π _ 0) (by simp))
      (ShortComplex.Splitting.shortExact ⟨biproduct.lift fun a => biproduct.π _ a.succ, biproduct.lift (Fin.cons (𝟙 M) 0), biproduct.hom_ext _ _ (by simp), by simp,
        biproduct.hom_ext _ _ (Fin.cases (by simp) (by simp))⟩)).isExt
    exact ⟨t.fin₂ fin h, (add (A := ⟨_, fin⟩) (B := ⟨_, t.fin₂ fin h⟩) (C := ⟨_, h⟩) (FinPart.isExt_iff.2 t)).trans (by rw [e, Nat.cast_succ, add_one_mul])⟩

theorem Segre.value (c : Segre q X) {f : (c.axes 𝒜).Mod R → ℝ} (add : TriAdditive f) {M} (good : ∀ n : ℕ, (c.axes 𝒜).Good M (n • c.S.deg))
    (fin : isFin _ (((c.axes 𝒜).of R).obj M)) (fin' : isFin _ (((c.big 𝒜 𝔏).of R).obj (boxed M N))) {d} {V : Bundle 𝔏} (le : V.c ≤ d) :
    f ((FinPart.map (c.push 𝒜 R V)).obj ⟨_, fin'⟩) = euler N d V * f ⟨_, fin⟩ := by
  classical
  refine ((c.extra (f := fun E => if h : isFin _ E then f ((FinPart.map (c.push 𝒜 R V)).obj ⟨E, h⟩) else 0) (fun t a b => ?_) fin' (start k q d)).trans
    (dite_eq_left fin')).symm.trans ?_
  · rw [dite_eq_left a, dite_eq_left b, dite_eq_left (t.fin₂ a b)]
    exact add (FinPart.isExt_iff.2 (t.map (c.push 𝒜 R V)))
  rw [mul_comm, euler, ← smul_eq_mul, ← map_smul]
  refine congrArg _ (funext fun s => (dite_eq_left (KeepsFin.fin fin')).trans ?_)
  obtain ⟨N', ⟨S⟩⟩ := (exists_sections k q d).choose_spec N.second V le ((s + 1) * start k q d) (Nat.le_mul_of_pos_left _ s.succ_pos)
  obtain ⟨i⟩ := (tens _ M).times_total c S
  have E : (c.affine 𝒜).Elements id M ((plain M).mod (𝟭 _)) :=
    ⟨fun _ _ => rfl, (plain M).of (𝟭 _), (plain M).of_injective (𝟭 _), (plain M).mem_deg (𝟭 _), (plain M).of_act (𝟭 _)⟩
  obtain ⟨j⟩ := Values.image_iso (N := N') c (splits_tens M (𝟭 _)) fun n => good_tens M _ ((E.good_iff _).1 (good n)) _
  obtain ⟨h, e⟩ := additive_copies add fin (finrank k (N'.mod.deg (0 : ℤ)))
  exact (add.iso (B := ⟨_, h⟩) (ObjectProperty.isoMk _ (((c.fibred 𝒜).image R).mapIso i ≪≫ j))).trans (e.trans (S.finrank_eq ▸ mul_comm ..))

end Tower

end

end ArthurParameters
