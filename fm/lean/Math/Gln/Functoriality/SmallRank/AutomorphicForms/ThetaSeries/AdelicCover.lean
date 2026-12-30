import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
import Gln.Functoriality.SmallRank.RealGroups.HarishChandraXi.UnipotentIntegralBound
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
section re
variable {n : ℕ} {α : ℝ} (N : MpR n α)
theorem realMetaplectic_proj_center_eq_one : N.pr N.zz = 1 := (N.ker _).2 (Or.inr rfl)
theorem realMetaplectic_eq_or_eq_center_mul {x y : N.G} (h : N.pr x = N.pr y) : x = y ∨ x = N.zz * y := by
  rcases (N.ker (x * y⁻¹)).1 (by rw [map_mul, map_inv, h, mul_inv_cancel]) with e | e
  · exact .inl (mul_inv_eq_one.1 e)
  · exact .inr (mul_inv_eq_iff_eq_mul.1 e)
end re
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem mem_Ghf {x : FiniteAdelicSymplecticGroup F S0 n × ∀ v, (M v).G} : x ∈ Ghf M ↔
    (∀ v, (M v).pr (x.2 v) = spMap (finiteAdeleEval v) x.1) ∧ ∀ᶠ v in cofinite, ∃ k, x.2 v = (M v).s k := by
  let H : Subgroup (FiniteAdelicSymplecticGroup F S0 n × ∀ v, (M v).G) :=
    { carrier := {x | (∀ v, (M v).pr (x.2 v) = spMap (finiteAdeleEval v) x.1) ∧ ∀ᶠ v in cofinite, ∃ k, x.2 v = (M v).s k}
      one_mem' := ⟨fun v => by simp, .of_forall fun v => ⟨1, by simp⟩⟩
      mul_mem' := fun a b => ⟨fun v => by simp [a.1, b.1, spMap_mul],
        (a.2.and b.2).mono fun v ⟨⟨k, h⟩, k', h'⟩ => ⟨k * k', by simp [h, h']⟩⟩
      inv_mem' := fun a => ⟨fun v => by simp [a.1, spMap_inv],
        a.2.mono fun v ⟨k, h⟩ => ⟨k⁻¹, by simp [h]⟩⟩ }
  have : Ghf M = H := H.closure_eq
  rw [this]; rfl
theorem proj_finite_component_eq (x : AdelicMetaplecticGroup C M) (v) : (M v).pr (x.2.1.2 v) = spMap (finiteAdeleEval v) (prH C M x).2 := (mem_Ghf.1 x.2.2).1 v
theorem proj_real_component_eq (x : AdelicMetaplecticGroup C M) (w) : (C.re w).pr (x.1.1 w) = (prH C M x).1.1 w := rfl
theorem pr_fin_eq_prH_component (x : AdelicMetaplecticGroup C M) (v) : (C.fin v).pr (x.1.2 v) = (prH C M x).1.2 v := rfl
theorem ae_s (x : AdelicMetaplecticGroup C M) : ∀ᶠ v in cofinite, ∃ k, x.2.1.2 v = (M v).s k := (mem_Ghf.1 x.2.2).2
variable (C M) in
def adelicCoverProjectionHom : AdelicMetaplecticGroup C M →* GA F S0 n where
  toFun := prH C M
  map_one' := Prod.ext (Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)) rfl
  map_mul' _ _ := Prod.ext (Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)) rfl
theorem metaplecticProjection_one : prH C M 1 = 1 := (adelicCoverProjectionHom C M).map_one
theorem metaplecticProjection_mul (x y : AdelicMetaplecticGroup C M) : prH C M (x * y) = prH C M x * prH C M y := (adelicCoverProjectionHom C M).map_mul x y
theorem metaplecticProjection_inv (x : AdelicMetaplecticGroup C M) : prH C M x⁻¹ = (prH C M x)⁻¹ := (adelicCoverProjectionHom C M).map_inv x
theorem exists_Ghf (g : FiniteAdelicSymplecticGroup F S0 n) : ∃ x : Ghf M, x.1.1 = g := by
  classical
  refine ⟨⟨(g, fun v => if h : spMap (finiteAdeleEval v) g ∈ (M v).K' then (M v).s ⟨_, h⟩ else
    (M v).lift (spMap (finiteAdeleEval v) g)), mem_Ghf.2 ⟨fun v => ?_, ?_⟩⟩, rfl⟩
  · dsimp only
    split_ifs
    · rw [Mp.projSection]
    · rw [Mp.proj_lift₂]
  · filter_upwards [ae_good ψ, eventually_spMap_evf_mem_Kv g] with v h1 h2
    have : spMap (finiteAdeleEval v) g ∈ (M v).K' := by rw [((M v).good h1).1]; exact h2
    exact ⟨_, dif_pos this⟩
theorem exists_CG (g : SAdicSymplecticGroup F S0 n) : ∃ y, C.pr y = g := by
  choose a ha using fun w => (C.re w).surj (g.1 w)
  choose b hb using fun v => (C.fin v).surj (g.2 v)
  exact ⟨(a, b), Prod.ext (funext ha) (funext hb)⟩
theorem semilocalCover_proj_lift (g : SAdicSymplecticGroup F S0 n) : C.pr (C.lift g) = g := Classical.epsilon_spec (exists_CG g)
theorem metaplecticProjection_lift (g : GA F S0 n) : prH C M (liftH C M g) = g := by
  refine Classical.epsilon_spec (p := fun x => prH C M x = g) ?_
  obtain ⟨y, hy⟩ := exists_CG (C := C) g.1
  obtain ⟨x, hx⟩ := exists_Ghf (M := M) g.2
  exact ⟨(y, x), Prod.ext hy hx⟩
theorem mH_components (a : AdelicGL F S0 (Fin n)) :
    (∀ w, (mH C M a).1.1 w = (C.re w).mt (GeneralLinearGroup.map (evR w) a.1)) ∧
    (∀ v, (mH C M a).1.2 v = (C.fin v).mt (GeneralLinearGroup.map (evS v) a.1)) ∧ (mH C M a).2.1.1 = mS a.2 ∧
    ∀ v, (mH C M a).2.1.2 v = (M v).mt (GeneralLinearGroup.map (finiteAdeleEval v) a.2) := by
  refine Classical.epsilon_spec (p := fun x : AdelicMetaplecticGroup C M =>
    (∀ w, x.1.1 w = (C.re w).mt (GeneralLinearGroup.map (evR w) a.1)) ∧
    (∀ v, x.1.2 v = (C.fin v).mt (GeneralLinearGroup.map (evS v) a.1)) ∧ x.2.1.1 = mS a.2 ∧
    ∀ v, x.2.1.2 v = (M v).mt (GeneralLinearGroup.map (finiteAdeleEval v) a.2)) ?_
  refine ⟨((fun w => _, fun v => _), ⟨(mS a.2, fun v => (M v).mt (GeneralLinearGroup.map (finiteAdeleEval v) a.2)),
    mem_Ghf.2 ⟨fun v => by rw [Mp.proj_auxMap_eq, spMap_siegelLevi], ?_⟩⟩), fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  exact ((ae_good ψ).and (eventually_map_finiteAdeleEval_mem_integralGL a.2)).mono fun v h => exists_eq_of_mem_integralGL_of_oddUnramified (M v) h.1 h.2
theorem metaplecticProjection_leviLift (a : AdelicGL F S0 (Fin n)) : prH C M (mH C M a) = mA a := by
  obtain ⟨h1, h2, h3, -⟩ := mH_components (C := C) (M := M) a
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) h3
  · rw [← proj_real_component_eq, h1, MpR.proj_auxMap_eq]; rfl
  · rw [← pr_fin_eq_prH_component, h2, Mp.proj_auxMap_eq]; rfl
theorem exists_siegelUnipotent_components_of_mem_radical {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) : (∀ w, ∃ b, u.1.1 w = nS b) ∧
    (∀ v, ∃ b, u.1.2 v = nS b) ∧ ∃ b, u.2 = nS b := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu
  exact ⟨fun w => mem_siegelRadical_iff.1 (h1 w), fun v => mem_siegelRadical_iff.1 (h2 v), mem_siegelRadical_iff.1 h3⟩
theorem nH_exists_components {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) : prH C M (nH C M u) = u ∧
    (∀ w, ∃ b, (nH C M u).1.1 w = (C.re w).nt b) ∧ (∀ v, ∃ b, (nH C M u).1.2 v = (C.fin v).nt b) ∧
    ∀ v, ∃ b, (nH C M u).2.1.2 v = (M v).nt b := by
  refine Classical.epsilon_spec (p := fun x : AdelicMetaplecticGroup C M => prH C M x = u ∧
    (∀ w, ∃ b, x.1.1 w = (C.re w).nt b) ∧ (∀ v, ∃ b, x.1.2 v = (C.fin v).nt b) ∧
    ∀ v, ∃ b, x.2.1.2 v = (M v).nt b) ?_
  obtain ⟨h1, h2, b, h3⟩ := exists_siegelUnipotent_components_of_mem_radical hu
  choose b1 h1 using h1
  choose b2 h2 using h2
  refine ⟨((fun w => (C.re w).nt (b1 w), fun v => (C.fin v).nt (b2 v)),
    ⟨(nS b, fun v => (M v).nt (symMap (finiteAdeleEval v) b)),
    mem_Ghf.2 ⟨fun v => by rw [Mp.proj_unipotentLift, spMap_siegelUnipotent], ?_⟩⟩), ?_, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
      fun _ => ⟨_, rfl⟩⟩
  · exact ((ae_good ψ).and (eventually_isIntegralMatrix_finiteAdeleEval b.1)).mono fun v h => exists_nt_eq_s_of_intM (M v) h.1 h.2
  · refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) h3.symm
    · rw [h1, ← (C.re w).proj_unipotentLift]; rfl
    · rw [h2, ← (C.fin v).proj_unipotentLift]; rfl
theorem metaplecticProjection_unipotentLift {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) : prH C M (nH C M u) = u := (nH_exists_components hu).1
theorem nH_component_eq_nt {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) :
    (∀ w b, u.1.1 w = nS b → (nH C M u).1.1 w = (C.re w).nt b) ∧
    (∀ v b, u.1.2 v = nS b → (nH C M u).1.2 v = (C.fin v).nt b) ∧
    ∀ v b, spMap (finiteAdeleEval v) u.2 = nS b → (nH C M u).2.1.2 v = (M v).nt b := by
  obtain ⟨h0, h1, h2, h3⟩ := nH_exists_components (C := C) (M := M) hu
  refine ⟨fun w b e => ?_, fun w b e => ?_, fun w b e => ?_⟩
  · obtain ⟨b', h⟩ := h1 w
    rw [← h0, ← proj_real_component_eq, h, MpR.proj_unipotentLift] at e; rw [h, siegelUnipotent_injective e]
  · obtain ⟨b', h⟩ := h2 w
    rw [← h0, ← pr_fin_eq_prH_component, h, Mp.proj_unipotentLift] at e; rw [h, siegelUnipotent_injective e]
  · obtain ⟨b', h⟩ := h3 w
    rw [← h0, ← proj_finite_component_eq, h, Mp.proj_unipotentLift] at e; rw [h, siegelUnipotent_injective e]
def adelicSiegelLeviHom : AdelicGL F S0 (Fin n) →* GA F S0 n where
  toFun := mA
  map_one' := Prod.ext (Prod.ext (funext fun _ => by simp [mA]) (funext fun _ => by simp [mA])) (by simp [mA])
  map_mul' _ _ := Prod.ext (Prod.ext (funext fun _ => by simp [mA, siegelLevi_mul])
    (funext fun _ => by simp [mA, siegelLevi_mul])) (by simp [mA, siegelLevi_mul])
theorem adelicSiegelLevi_one : mA (1 : AdelicGL F S0 (Fin n)) = 1 := adelicSiegelLeviHom.map_one
theorem adelicSiegelLevi_mul (a b : AdelicGL F S0 (Fin n)) : mA (a * b) = mA a * mA b := adelicSiegelLeviHom.map_mul a b
theorem adelicSiegelLevi_inv (a : AdelicGL F S0 (Fin n)) : mA a⁻¹ = (mA a)⁻¹ := adelicSiegelLeviHom.map_inv a
theorem mA_ratGL_eq_siegelLevi (a : GL (Fin n) F) : mA (rationalToAdelicGL₃ a) = ιG S0 (mS a) :=
  Prod.ext (Prod.ext (funext fun w => (congrArg mS (Units.ext rfl)).trans (spMap_siegelLevi (re w) a).symm)
    (funext fun v => (congrArg mS (Units.ext rfl)).trans (spMap_siegelLevi (toV v.1) a).symm))
    (spMap_siegelLevi _ _).symm
theorem mA_conj_mem_siegelRadical (a : AdelicGL F S0 (Fin n)) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) :
    mA a * u * (mA a)⁻¹ ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) := by
  obtain ⟨h1, h2, b, h3⟩ := exists_siegelUnipotent_components_of_mem_radical hu
  refine mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => ?_, fun w => ?_, mem_siegelRadical_iff.2 ⟨symCongruence a.2.val b, ?_⟩⟩
  · obtain ⟨b, h⟩ := h1 w
    exact mem_siegelRadical_iff.2 ⟨_, Eq.trans (by rw [← h]; rfl) (siegelLevi_conj_siegelUnipotent _ b)⟩
  · obtain ⟨b, h⟩ := h2 w
    exact mem_siegelRadical_iff.2 ⟨_, Eq.trans (by rw [← h]; rfl) (siegelLevi_conj_siegelUnipotent _ b)⟩
  · rw [← siegelLevi_conj_siegelUnipotent a.2 b, ← h3]; rfl
theorem exists_semilocalGL_of_components (a : InfinitePlace F → GL (Fin n) ℝ) (b : ∀ v : S0, GL (Fin n) (Fv F v.1)) :
    ∃ g : GL (Fin n) (RR F S0), (∀ w, GeneralLinearGroup.map (evR w) g = a w) ∧
      ∀ v, GeneralLinearGroup.map (evS v) g = b v := by
  have key : ∀ (a a' : InfinitePlace F → Matrix (Fin n) (Fin n) ℝ)
      (b b' : ∀ v : S0, Matrix (Fin n) (Fin n) (Fv F v.1)), (∀ w, a w * a' w = 1) → (∀ v, b v * b' v = 1) →
      (Matrix.of fun i j => ((fun w => a w i j, fun v => b v i j) : RR F S0)) *
        (Matrix.of fun i j => ((fun w => a' w i j, fun v => b' v i j) : RR F S0)) = 1 := by
    intro a a' b b' h h'
    ext i j : 1
    refine Prod.ext (funext fun w => ?_) (funext fun v => ?_)
    · change evR w _ = evR w _
      rw [← Matrix.map_apply (f := evR w), Matrix.map_mul, ← Matrix.map_apply (f := evR w),
        Matrix.map_one _ (map_zero _) (map_one _), ← h w]; rfl
    · change evS v _ = evS v _
      rw [← Matrix.map_apply (f := evS v), Matrix.map_mul, ← Matrix.map_apply (f := evS v),
        Matrix.map_one _ (map_zero _) (map_one _), ← h' v]; rfl
  exact ⟨⟨_, _, key (fun w => (a w).val) (fun w => (a w)⁻¹.val) (fun w => (b w).val) (fun w => (b w)⁻¹.val)
    (fun _ => Units.mul_inv _) (fun _ => Units.mul_inv _),
    key _ _ _ _ (fun _ => Units.inv_mul _) (fun _ => Units.inv_mul _)⟩,
    fun _ => Units.ext rfl, fun _ => Units.ext rfl⟩
end SymplecticTransfer.AdelicThetaCover
