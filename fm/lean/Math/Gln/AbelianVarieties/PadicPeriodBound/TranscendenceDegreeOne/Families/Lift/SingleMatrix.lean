import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.MatrixBlocks
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.CoefficientGrid
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one all')
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν : ExponentialSizeIndexSets b} {x : S.X ι} {y : S.X κ}
theorem lw (S : UltrafilterModuleSystem b R G) : S.Laws := moduleSystemLawsStatement_holds _ _ _ _
abbrev k1 (t : Mat R κ ι) (ν : ExponentialSizeIndexSets b) : Mat R (κ.mul ν) (ι.mul ν) := fun j => t j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (R j))
abbrev k0 (ν : ExponentialSizeIndexSets b) (t : Mat R κ ι) : Mat R (ν.mul κ) (ν.mul ι) := fun j => oneKronecker (ν.ι j) (t j)
theorem qi1 {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) (ν : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (k1 t ν) := (lw S).quasiIso_kronecker _ _ q .one
theorem qi0 {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) (ν : ExponentialSizeIndexSets b) : S.AsymptoticMatrixCondition (k0 ν t) := (lw S).quasiIso_kronecker _ _ .one q
theorem cp1 {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) (x) : S.op (k1 t ν) (S.cp 1 x) = S.cp 1 (S.op t x) := (lw S).copies_operator_compat 1 1 _ _ q .one (.of_forall fun _ _ _ _ => rfl) x
theorem op_inj {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) : Function.Injective (S.op t) := ((lw S).op_iso _ q).1.1.injective
theorem op_sq {E : Mat R κ ι} {s : Mat R μ κ} {t : Mat R ν ι} {E' : Mat R μ ν} (a : S.AsymptoticMatrixCondition s) (q : S.AsymptoticMatrixCondition E) (q' : S.AsymptoticMatrixCondition E') (c : S.AsymptoticMatrixCondition t)
    (n : S.AreNearMatrices (fun j => s j * E j) fun j => E' j * t j) (x) : S.op s (S.op E x) = S.op E' (S.op t x) := by
  rw [← (lw S).op_mul _ _ a q, ← (lw S).op_mul _ _ q' c, (lw S).op_nr _ _ (a.mul q) n]
theorem canL {H : Mat R μ κ} {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition H) (m : SmallnessTransfers₂ ι μ) (h : S.MatrixCarriesInto (fun j => H j * t j) x (S.op H y)) : S.MatrixCarriesInto t x y := le_of_rep fun c => by
  obtain ⟨s, e⟩ := (S.U ι).surj (x.step c)
  refine ⟨s, e.ge, le_of_map_le_map_of_inf (S.op_inf _ q) ?_⟩
  have := h.rep m e.le
  rw [S.op_eq q, LengthPreservingMonotoneMap.fil_step] at this
  rw [S.op_cls' q]
  exact le_trans (S.cls_le (.of_forall fun j => by rw [S.e_mp, S.e_mp, S.e_mp, Sub.map_map])) this
theorem canR {E : Mat R μ ι} {t : Mat R κ μ} (q : S.AsymptoticMatrixCondition E) (m : SmallnessTransfers₂ ι κ) (h : S.MatrixCarriesInto (fun j => t j * E j) x y) : S.MatrixCarriesInto t (S.op E x) y := le_of_rep fun c => by
  obtain ⟨s, e⟩ := (S.U ι).surj (x.step c)
  exact ⟨_, (S.op_step q x e).le, le_trans (S.cls_le (.of_forall fun j => by rw [S.e_mp, S.e_mp, S.e_mp, Sub.map_map])) (h.rep m e.le)⟩
theorem le_via {E : Mat R κ ι} {s : Mat R κ κ} {t : Mat R ι ι} (q : S.AsymptoticMatrixCondition E) (n : S.AreNearMatrices (fun j => s j * E j) fun j => E j * t j) :
    S.MatrixCarriesInto t x x ↔ S.MatrixCarriesInto s (S.op E x) (S.op E x) :=
  have m := SmallnessTransfers₂.sim q.sim.symm
  ⟨fun h => canR q m (((MatrixCarriesInto.op q x).mul h m).nr q.sim n), fun h => canL q m ((h.mul (MatrixCarriesInto.op q x) .rfl).nr q.sim n.symm)⟩
theorem le_kroneckerOne_copies_iff {t : Mat R ι ι} : S.MatrixCarriesInto (k1 t ν) (S.cp 1 x) (S.cp 1 x) ↔ S.MatrixCarriesInto t x x := ⟨fun h => h.carriesInto_aux_transfer .rfl, fun h => MatrixCarriesInto.tn h (.of_forall fun j q' q =>
  Submodule.mem_span_singleton.2 ⟨(1 : Matrix _ _ (R j)) q' q, by ext; simp [mul_comm]⟩)⟩
theorem fix_le {t : Mat R ι ι} (q : S.AsymptoticMatrixCondition t) : S.op t x = x ↔ S.MatrixCarriesInto t x x := ⟨fun h => (congrArg _ h).mp (MatrixCarriesInto.op q x), fun h => h.eq q le_rfl⟩
abbrev IsStableUnderMatrixSets (S : UltrafilterModuleSystem b R G) (𝒜 : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (R j))) (x : S.X ι) : Prop := S.Into (RenamingMatrixPairSets.of 𝒜) x x
variable {𝒜 𝒜' : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (R j))}
theorem isStableUnderMatrixSets_of_span (h : ∀ T : Mat R ι ι, (∀ j, T j ∈ Submodule.span (R j) (𝒜 j)) → S.MatrixCarriesInto T x x) : IsStableUnderMatrixSets S 𝒜 x := by
  have := all' (S := S) (x := x) (𝒜 := 𝒜) .one fun T => by rw [op_one']; exact h _ fun j => (T j).2
  rwa [op_one'] at this
theorem nr_R {A B : Mat R κ ι} {p : Mat R ι μ} (q : S.AsymptoticMatrixCondition p) (h : S.AreNearMatrices (fun j => A j * p j) fun j => B j * p j) : S.AreNearMatrices A B :=
  (q.sim.symm.isNegligibleSize (ExponentialSizeIndexSets.Lil.add h q)).of_le (.of_forall fun j => ⟨S.rk_nn _, by
    have := (S.rk_mul (p j) (A j - B j)).2.2
    rw [Matrix.sub_mul] at this; linarith [(S.rk_le (p j)).1]⟩)
theorem nr_L {A B : Mat R κ ι} {p : Mat R μ κ} (q : S.AsymptoticMatrixCondition p) (s : ι.Sim κ) (h : S.AreNearMatrices (fun j => p j * A j) fun j => p j * B j) : S.AreNearMatrices A B :=
  (ExponentialSizeIndexSets.Lil.add h (s.isNegligibleSize q)).of_le (.of_forall fun j => ⟨S.rk_nn _, by
    have := (S.rk_mul (A j - B j) (p j)).2.2
    rw [Matrix.mul_sub] at this; linarith [(S.rk_le (p j)).2]⟩)
theorem nr_left {A B : Mat R κ ι} (C : Mat R μ κ) (h : S.AreNearMatrices A B) : S.AreNearMatrices (fun j => C j * A j) fun j => C j * B j :=
  ExponentialSizeIndexSets.Lil.of_le h (.of_forall fun j => ⟨S.rk_nn _, by rw [← Matrix.mul_sub]; exact (S.rk_mul _ _).2.1⟩)
theorem matrix_near_refl {A : Mat R κ ι} : S.AreNearMatrices A A := .of_eq (.of_forall fun _ => rfl)
section
variable {k α : Type} [CommRing k] [Fintype α] [DecidableEq α]
def blockShearHom (U : Submodule k (Matrix α α k)) : Multiplicative U →* Matrix (α × Bool) (α × Bool) k where
  toFun g := 1 + g.toAdd.1 ⊗ₖ single true false 1
  map_one' := by simp
  map_mul' g g' := by simp [add_mul, mul_add, ← mul_kronecker_mul, add_kronecker, add_assoc]
def krL (k α : Type) [CommRing k] : Matrix α α k →ₗ[k] Matrix (α × Bool) (α × Bool) k := ⟨⟨(· ⊗ₖ 1), fun _ _ => add_kronecker _ _ _⟩, fun _ _ => smul_kronecker _ _ _⟩
theorem commute_shear_kronecker {A B : Set (Matrix α α k)} (c : ∀ s ∈ A, ∀ t ∈ B, Commute s t) {s} (a : s ∈ Submodule.span k A) (g) : Commute (blockShearHom (Submodule.span k B) g) (krL k α s) := by
  have : Commute s g.toAdd.1 := Submodule.span_induction₂ (p := fun s t _ _ => Commute s t) (fun s t a b => c s a t b) (fun _ _ => Commute.zero_left _) (fun _ _ => Commute.zero_right _)
    (fun _ _ _ _ _ _ => Commute.add_left) (fun _ _ _ _ _ _ => Commute.add_right) (fun r _ _ _ _ a => a.smul_left r) (fun r _ _ _ _ a => a.smul_right r) a g.toAdd.2
  refine (Commute.one_left _).add_left (?_ : g.toAdd.1 ⊗ₖ single true false 1 * s ⊗ₖ 1 = s ⊗ₖ 1 * g.toAdd.1 ⊗ₖ single true false 1)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, this.eq, Matrix.mul_one, Matrix.one_mul]
theorem shear_offDiagonal_block (U : Submodule k (Matrix α α k)) (s) (t : U) : (mx k (·, true))ᵀ * (krL k α s * blockShearHom U (.ofAdd t) * mx k (·, false) : Matrix (α × Bool) α k) = s * t.1 := by
  rw [show krL k α s * blockShearHom U (.ofAdd t) = s ⊗ₖ 1 * (1 + t.1 ⊗ₖ single true false 1) from rfl, mul_add, ← mul_kronecker_mul, mul_one, Matrix.one_mul, MumfordTateTateForms.N.mul_functionMatrix]
  ext; rw [Matrix.mul_apply]; simp [mx]
variable {V ι κ ν μ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq μ]
theorem evalModule_mul_cyclic_mul_proj {e : V → ℕ} (ψ : PolynomialModuleStructure V k ν) (w : Matrix ν μ k) {θ : Matrix κ ι (MvPolynomial V k)} {E : ι × ExponentBox₅ e → Prop} (h : ∀ i s, E s → ∀ v, (θ i s.1).degreeOf v + s.2 v < e v) :
    atM ψ θ * cyc ι e ψ w * pjR k E ⊗ₖ (1 : Matrix μ μ k) = cyc κ e ψ w * truncatedMulMatrix e e θ ⊗ₖ (1 : Matrix μ μ k) * pjR k E ⊗ₖ (1 : Matrix μ μ k) := by
  have z : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (t : Matrix β α k), oneKronecker β w * t ⊗ₖ (1 : Matrix μ μ k) = atM ψ (t.map C) * oneKronecker α w := fun t => by
    rw [evalAtModule_map_C, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  rw [cyc_eq, cyc_eq, ← Matrix.mul_assoc, ← atM_mul, Matrix.mul_assoc, z, Matrix.mul_assoc (atM _ _), z, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← atM_mul, ← atM_mul,
    Matrix.mul_assoc (atM _ _), z, ← Matrix.mul_assoc, ← atM_mul]
  congr 2
  ext1 i s
  have : ∀ t : Matrix κ (ι × ExponentBox₅ e) (MvPolynomial V k), (t * (pjR k E).map C : Matrix κ (ι × ExponentBox₅ e) _) i s = if E s then t i s else 0 := fun t => by
    simp [Matrix.mul_apply, pjR, apply_ite C, ite_and]
  rw [this, this]
  split_ifs with o
  exacts [(generators_mul_mulCoeffMatrix (h i s o)).symm, rfl]
end
theorem two_le (x : S.X ι) (i : Bool) : S.MatrixCarriesInto (κ := ι.mul (two b)) (fun j => mx _ (·, i)) x (S.cp 1 x) ∧ S.MatrixCarriesInto (ι := ι.mul (two b)) (fun j => (mx _ (·, i))ᵀ) (S.cp 1 x) x := by
  have e : (blockDiagonalFamily (ν := two b) fun j _ => (1 : Matrix (ι.ι j) (ι.ι j) (R j))) = fun _ => 1 := funext fun _ => blockDiagonal_one
  have := le_bd (S := S) (ν := two b) (θ := fun j _ => (1 : Matrix (ι.ι j) (ι.ι j) (R j))) (e ▸ .one) (fun _ => i) .one x
  rwa [e, op_one', op_one'] at this
theorem shear_fixes_of_kept (h : IsStableUnderMatrixSets S 𝒜 x) (γ : ∀ j, (blockShearHom (Submodule.span (R j) (𝒜 j))).toHomUnits.range) :
    S.op (ι := ι.mul (two b)) (κ := ι.mul (two b)) (fun j => (γ j).1.1) (S.cp 1 x) = S.cp 1 x := by
  choose g e using fun j => (γ j).2
  refine (fix_le (.left (.refl _) (.of_forall fun j => ⟨_, (γ j).1.inv_mul⟩))).2 (((le_one _).add (MatrixCarriesInto.tn (ν := two b) (ν' := two b)
    (T := fun j => (g j).toAdd.1 ⊗ₖ single true false 1) h (.of_forall fun j q' q => ?_))).congr (.of_forall fun j => by rw [← e]; rfl))
  refine (congrArg (· ∈ _) ?_).mp (Submodule.smul_mem _ (single true false (1 : R j) q' q) (g j).toAdd.2)
  ext; exact mul_comm _ _
theorem IsStableUnderMatrixSets.prod (h : IsStableUnderMatrixSets S 𝒜 x) (h' : IsStableUnderMatrixSets S 𝒜' x) (c : ∀ j, ∀ s ∈ 𝒜 j, ∀ t ∈ 𝒜' j, Commute s t) : IsStableUnderMatrixSets S (fun j => {u | ∃ s ∈ 𝒜 j, ∃ t ∈ 𝒜' j, u = s * t}) x := by
  have m' : SmallnessTransfers₂ (ι.mul (two b)) ι := .of 2 two_pos (.of_forall fun j => by simp [mul_comm])
  have k := UltrafilterModuleSystem.all (S := S) (ι := ι.mul (two b)) (x := S.cp 1 x) (fun j => (Submodule.span (R j) (𝒜 j)).map (krL _ _)) (fun j => (blockShearHom (Submodule.span (R j) (𝒜' j))).toHomUnits.range) .one
    (fun j _ ⟨g, e⟩ => ⟨Commute.one_right _, fun _ ⟨_, a, e'⟩ => e ▸ e' ▸ commute_shear_kronecker (c j) a g⟩) (shear_fixes_of_kept h') fun t => by
      choose s a e using fun j => (t j).2
      rw [op_one']
      exact (le_kroneckerOne_copies_iff.2 (Into.one h (.of_forall a))).congr (.of_forall fun j => (e j).symm)
  rw [op_one'] at k
  refine ((k.pre (two_le x false).1 m').post (two_le x true).2 m').span (.of_forall fun j => ?_)
  rintro _ ⟨s, a, t, a', rfl⟩
  exact Submodule.subset_span ⟨_, ⟨_, ⟨_, ⟨s, Submodule.subset_span a, rfl⟩, _, ⟨.ofAdd ⟨t, Submodule.subset_span a'⟩, rfl⟩, rfl⟩, rfl⟩, shear_offDiagonal_block _ _ _⟩

variable {V : Type} [Fintype V] [DecidableEq V] {e : BoxSides b V} {ψ : PolynomialModuleFamily R V ν} {w : Mat R ν μ} {u : S.X (ι.mul e.ix)}
abbrev aM (ψ : PolynomialModuleFamily R V ν) (θ : PM R V κ ι) : Mat R (κ.mul ν) (ι.mul ν) := fun j => atM (ψ j) (θ j)
abbrev JetModuleFamily (R : ℕ → Type) [∀ j, CommRing (R j)] (e : BoxSides b V) : PolynomialModuleFamily R V e.ix := fun j => J (R j) (e.e j)
abbrev cyM (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (w : Mat R ν μ) : Mat R (ι.mul ν) ((ι.mul e.ix).mul μ) := fun j => cyc _ _ (ψ j) (w j)
theorem cyc_nr {θ : PM R V κ ι} (s : e.HasLittleODegrees θ) : S.AreNearMatrices (fun j => aM ψ θ j * cyM ι e ψ w j) fun j => cyM κ e ψ w j * k1 (aM (JetModuleFamily R e) θ) μ j := by
  let d := fun j (s : ι.ι j × ExponentBox₅ (e.e j)) => if ∀ v, s.2 v < e.e j v - degreeBoundInVariable θ j v then 0 else 1
  have q : S.AsymptoticMatrixCondition (ι := ι.mul e.ix) (κ := ι.mul e.ix) fun j => pjR _ (d j · = 0) := UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨.refl _, (negligible_colength_vanishing_off_shrunk_box (S := S) s).of_le (.of_forall fun j =>
    ⟨sub_nonneg.2 (S.rk_le _).1, sub_le_sub_left (by
      rw [S.rk_eq]
      exact sub_length_mono ((le_gradedPiece (d := d j) (c := 0) le_top (le_of_eq (by simp [d]))).trans (Sub.map_mono _ le_top))) _⟩)⟩
  exact nr_R (qi1 q μ) (.of_eq (.of_forall fun j => evalModule_mul_cyclic_mul_proj _ _ fun i s o v => by
    have := degreeOf_le_maxDegree (θ := θ) j i s.1 v; have : ∀ v, s.2 v + degreeBoundInVariable θ j v < e.e j v := by simpa [d] using o
    have := this v; omega))
theorem quasiIso_evalModule_of_cyclic {θ : PM R V ι ι} (s : e.HasLittleODegrees θ) (f : S.AsymptoticMatrixCondition (cyM ι e ψ w)) (q : S.AsymptoticMatrixCondition (aM (JetModuleFamily R e) θ)) : S.AsymptoticMatrixCondition (aM ψ θ) :=
  (((f.mul (qi1 q μ)).nr (cyc_nr s).symm).of_mul f.sim).1
variable (H : Tendsto b.H₀ b.U atTop)
def vw (S : UltrafilterModuleSystem b R G) (V : Type) [Fintype V] [DecidableEq V] : S.ValLaws V := (valAll b R G S H V).some
include H
theorem le_valueOnModule {θ : PM R V ι ι} (s : e.HasLittleODegrees θ) (f : S.AsymptoticMatrixCondition (cyM ι e ψ w)) (m : S.Mod e u) : S.MatrixCarriesInto (aM (JetModuleFamily R e) θ) u u ↔ S.MatrixCarriesInto (aM ψ θ) (S.vl e ψ u) (S.vl e ψ u) := by
  rw [(vw H S V).full e ψ w _ u (fun _ => rfl) f m, ← le_via f (cyc_nr s), le_kroneckerOne_copies_iff]
omit H in
def atL {k ι κ ν : Type} [CommRing k] [Fintype ν] [DecidableEq ν] (ψ : PolynomialModuleStructure V k ν) : Matrix κ ι (MvPolynomial V k) →ₗ[k] Matrix (κ × ν) (ι × ν) k :=
  ⟨⟨atM ψ, fun _ _ => by ext; simp [atM]⟩, fun _ _ => by ext; simp [atM]⟩
omit H in
def PolynomialMatrixSetCondition (e : BoxSides b V) (𝒯 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (MvPolynomial V (R j)))) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ t ∈ 𝒯 j, ∀ a' a v, ((t a' a).degreeOf v : ℝ) ≤ ε * e.e j v
variable {𝒯 : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (MvPolynomial V (R j)))}
omit H in
theorem PolynomialMatrixSetCondition.sm (h : PolynomialMatrixSetCondition e 𝒯) {θ : PM R V ι ι} (m : ∀ j, θ j ∈ Submodule.span (R j) (𝒯 j)) : e.HasLittleODegrees θ := fun ε p => (h ε p).mono fun j h a' a v =>
  Submodule.span_induction (p := fun t _ => ((t a' a).degreeOf v : ℝ) ≤ ε * e.e j v) (fun t m => h t m _ _ _) (by simp; positivity)
    (fun _ _ _ _ l l' => (Nat.cast_le.2 (degreeOf_add_le _ _ _)).trans (by rw [Nat.cast_max]; exact max_le l l'))
    (fun r _ _ l => (Nat.cast_le.2 (by rw [Matrix.smul_apply, smul_eq_C_mul]; exact degreeOf_C_mul_le _ _ _)).trans l) (m j)
omit H in
theorem kept_at_module {z} : IsStableUnderMatrixSets S (ι := ι.mul ν) (fun j => atM (ψ j) '' 𝒯 j) z ↔ ∀ θ : PM R V ι ι, (∀ j, θ j ∈ Submodule.span (R j) (𝒯 j)) → S.MatrixCarriesInto (aM ψ θ) z z :=
  ⟨fun h _ m => h.one (.of_forall fun j => Submodule.apply_mem_span_image_of_mem_span (atL (ψ j)) (m j)), fun h => isStableUnderMatrixSets_of_span fun T m => by
    choose θ a e using fun j => (Submodule.map_span (atL (ψ j)) (𝒯 j)).ge (m j)
    exact (h θ a).congr (.of_forall fun j => (e j).symm)⟩
theorem kept_value (s : PolynomialMatrixSetCondition e 𝒯) (f : S.AsymptoticMatrixCondition (cyM ι e ψ w)) (m : S.Mod e u) :
    IsStableUnderMatrixSets S (ι := ι.mul e.ix) (fun j => atM (JetModuleFamily R e j) '' 𝒯 j) u ↔ IsStableUnderMatrixSets S (ι := ι.mul ν) (fun j => atM (ψ j) '' 𝒯 j) (S.vl e ψ u) :=
  kept_at_module.trans ((forall₂_congr fun _ a => le_valueOnModule H (s.sm a) f m).trans kept_at_module.symm)
theorem kept_hom (m : S.Mod e u) : IsStableUnderMatrixSets S (ι := ι.mul ν) (fun j => {t | ∃ s, (∀ p, s * ψ j p = ψ j p * s) ∧ t = oneKronecker _ s}) (S.vl e ψ u) := (vw H S V).hom e ψ ψ u m
theorem kept_with_module_maps (s : PolynomialMatrixSetCondition e 𝒯) (f : S.AsymptoticMatrixCondition (cyM ι e ψ w)) (m : S.Mod e u) (h : IsStableUnderMatrixSets S (ι := ι.mul e.ix) (fun j => atM (JetModuleFamily R e j) '' 𝒯 j) u) :
    IsStableUnderMatrixSets S (ι := ι.mul ν) (fun j => {t | ∃ θ ∈ 𝒯 j, ∃ s, (∀ p, s * ψ j p = ψ j p * s) ∧ t = atM (ψ j) θ * oneKronecker _ s}) (S.vl e ψ u) :=
  Into.span (((kept_value H s f m).1 h).prod (kept_hom H m) (by rintro j _ ⟨θ, -, rfl⟩ _ ⟨s, c, rfl⟩; exact (atM_hom _ _ c θ).symm)) (.of_forall fun j => by
    rintro _ ⟨θ, a, s, c, rfl⟩; exact Submodule.subset_span ⟨_, ⟨θ, a, rfl⟩, _, ⟨s, c, rfl⟩, rfl⟩)
theorem le_pol (s : PolynomialMatrixSetCondition e 𝒯) (f : S.AsymptoticMatrixCondition (cyM ι e ψ w)) (m : S.Mod e u) (h : IsStableUnderMatrixSets S (ι := ι.mul e.ix) (fun j => atM (JetModuleFamily R e j) '' 𝒯 j) u) {t : Mat R (ι.mul ν) (ι.mul ν)}
    (a : ∀ᶠ j in (b.U : Filter ℕ), ∃ θ ∈ Submodule.span (MvPolynomial V (R j)) (insert 1 (𝒯 j)), t j = atM (ψ j) θ) : S.MatrixCarriesInto t (S.vl e ψ u) (S.vl e ψ u) := by
  refine ((kept_with_module_maps H s f m h).union (kept_hom H m)).one (a.mono fun j ⟨θ, a, e⟩ => ?_)
  have z : ∀ p (θ : Matrix (ι.ι j) (ι.ι j) _), atM (ψ j) (p • θ) = atM (ψ j) θ * oneKronecker _ (ψ j p) := fun p θ => by
    rw [oneKronecker, ← atM_diag, ← atM_mul, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
  have c : ∀ p q, ψ j p * ψ j q = ψ j q * ψ j p := fun p q => by rw [← map_mul, mul_comm, map_mul]
  rw [e, ← one_smul (MvPolynomial V (R j)) θ]
  refine Submodule.span_induction (p := fun θ _ => ∀ p : MvPolynomial V (R j), atM (ψ j) (p • θ) ∈ _) (fun θ a p => Submodule.subset_span ?_) (fun p => ?_)
    (fun _ _ _ _ l l' p => ?_) (fun r t _ l p => smul_smul p r t ▸ l _) a 1
  · obtain rfl | a := a
    exacts [.inr ⟨_, c p, by rw [z, atM_one, one_mul]⟩, .inl ⟨θ, a, _, c p, z _ _⟩]
  · rw [_root_.smul_zero]; exact (congrArg (· ∈ _) (atL (ψ j)).map_zero).mpr (zero_mem _)
  · rw [smul_add]; exact (congrArg (· ∈ _) ((atL (ψ j)).map_add _ _)).mpr (add_mem (l p) (l' p))

end TranscendenceDegreeOne.E.Lf
