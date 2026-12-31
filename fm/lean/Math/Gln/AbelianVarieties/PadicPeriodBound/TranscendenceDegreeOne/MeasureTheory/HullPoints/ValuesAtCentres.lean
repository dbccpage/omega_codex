import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.GridValuesInModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S Rc
open JetTheory (NameSampleSpace Ren Loc variableMap₂)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open MvPolynomial (C X)
namespace TX
theorem swapFactorsMatrix_gridEval_map {A O K V ν : Type} [CommRing A] [CommRing O] [CommRing K] [Fintype V] [DecidableEq V] [Fintype ν] [DecidableEq ν] {e : V → ℕ} {f : O →+* K}
    {φ : A →+* Matrix ν ν O} {ψ : JetModuleSystems.PolynomialModuleStructure V K ν} {n} {x : V → A} {N : O} (h : φ n = N • (1 : Matrix _ _ O)) (k : ∀ u, (φ (x u)).map f = f N • ψ (X u)) :
    (swapFactorsMatrix φ (GridEvaluationMatrix e n x)).map f = (∏ u, f N ^ e u) • swapFactorsMatrix ψ.toRingHom (GridEvaluationMatrix e 1 X) := by
  ext y z
  have a : _ = _ := rel_Ev (f.mapMatrix.comp φ) ψ.toRingHom (intertwinedPairs₂ 1) (N := n) (N' := C (f N)) (x := x) (x' := fun u => C (f N) * X u)
    (show _ = _ by simp [h, Matrix.map_smul', Algebra.algebraMap_eq_smul_one]) (fun u => show _ = _ by simp [k, Algebra.smul_def]) y.2 z.1.2
  have b := Ev_mul (1 : MvPolynomial V K) X y.2 z.1.2
  simp only [one_mul, one_pow, Finset.prod_const_one] at b
  rw [Ev_mul] at a
  simp only [Matrix.one_mul, Matrix.mul_one, ← b, ← map_pow, ← map_prod, MvPolynomial.C_mul'] at a
  exact (congrFun₂ a y.1.2 z.2).trans (by simp [swapFactorsMatrix])
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V P : Type} [Fintype V]
  {c : Rc A 𝕂 k ℛ 𝒞} (h : HullContext c V) {ν : ExponentialSizeIndexSets c.b} {𝒯 : HullAuxiliaryType V} {y : h.X}
def vL (_ : HullContext c V) : c.g.m.ms.ValLaws V := (valAll _ _ _ _ (tendsto_atTop_mono' _ c.H₀_ge
  ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))) V).some
theorem shM_eq (s) : h.shM s = GridShiftMatrix c.F.L h.e s := by funext j y x; simp [HullContext.shM, shB, kp, sh]
theorem eqv_iff : y ∈ h.Eqv 𝒯 ↔ y ∈ c.BoundedElements₂ (c.sc 1) _ ∧ c.g.m.ms.Mod h.e y ∧ ∀ s : ℕ → V → ℕ, (∀ᶠ j in c.UU, ∀ u, s j u ≤ c.sc 2 j) →
    c.g.m.ms.op (GridShiftMatrix c.F.L h.e s) y = c.g.m.ms.ren (fun j => 𝒯 j (s j)) y := by simp only [← shM_eq]; rfl
theorem cn (𝒯) : IsClosedUnderAddSmul (h.Eqv 𝒯) ∧ IsClosed (h.Eqv 𝒯) := by
  have a := fun s => ((lw c.g.m.ms).op_iso _ (nearlyInvertible_gridShift (e := h.e) s)).1
  have b := fun g => (lw c.g.m.ms).rename_iso (ι := c.O h.e) g
  have m := (vL h).cn (one c.b) h.e
  have n := c.isCone_boundCone (c.sc 1) (c.O h.e)
  rw [show h.Eqv 𝒯 = _ from Set.ext fun _ => (eqv_iff h).trans Set.mem_setOf.symm]
  exact ⟨⟨⟨n.1, m.1.1, fun s _ => (a s).zero.trans (b _).zero.symm⟩, fun r y l => ⟨n.2.1 r y l.1, m.1.2.1 r y l.2.1, fun s t =>
    ((a s).2.1 r y).trans ((congrArg _ (l.2.2 s t)).trans ((b _).2.1 r y).symm)⟩, fun y l z o => ⟨n.2.2 y l.1 z o.1, m.1.2.2 y l.2.1 z o.2.1, fun s t =>
    ((a s).2.2 y z).trans ((congrArg₂ _ (l.2.2 s t) (o.2.2 s t)).trans ((b _).2.2 y z).symm)⟩⟩,
    (c.isClosed_boundCone _ _).inter (m.2.inter (HadamardCones.IsClosedConvex.all fun s => .all fun _ => HadamardCones.cc_eq (a s) (b _)).1)⟩
theorem renaming_copies_of_fixed {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem c.b R G} {ι : ExponentialSizeIndexSets c.b} {g} {z : S.X ι} (f : S.ren g z = z) :
    S.ren g (S.cp (ν := ν) 1 z) = S.cp 1 z := by
  have o := (lw S).rename_one₂ 1 (.of_forall fun _ => rfl) z
  have a := (lw S).rename_copies_rename₂ (ν := ν) 1 g 1 z
  rewrite [o] at a
  refine a.trans (copies_eq_of_renaming_eq fun q => ?_)
  simp only [Pi.one_apply, mul_one]
  exact f.trans o.symm
theorem in_box (s : ∀ j, h.e.ix.ι j) : ∀ᶠ j in c.UU, ∀ u, (s j u : ℕ) ≤ c.sc 2 j := h.e_eq.mono fun j a u => (s j u).2.le.trans_eq (a u)
theorem evK (ψ : PolynomialModuleFamily c.F.L V ν) : c.g.m.ms.AsymptoticMatrixCondition (E h.e (fun j => (ψ j).toRingHom) 1 fun _ => X) ∧ ∀ 𝒯, ∀ y ∈ h.Eqv 𝒯,
    c.g.m.ms.op (E h.e (fun j => (ψ j).toRingHom) 1 fun _ => X) (c.g.m.ms.cp 1 y) = c.g.m.ms.cp (ν := h.e.ix) (fun j s => 𝒯 j (s ·)) (h.vl ψ y) :=
  have q := (nearlyInvertible_gridEval (c := 1) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one.nr (.of_eq (.of_forall fun j => by simp))) (.left (.refl _) (.of_forall fun j =>
    ⟨((c.sc 2 j).factorial : c.F.L j)⁻¹ • 1, by simp [smul_smul, Nat.factorial_ne_zero]⟩)) h.e_eq (.of_forall fun j => by simp)).1
  ⟨q, fun _ _ m => ev (vL h) ψ q m.2.1 fun s => ((eqv_iff h).1 m).2.2 _ (in_box h s)⟩
theorem br {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R fun _ => GG Name} {r : ∀ {ι}, c.g.m.ms.X ι → S.X ι} (ψ : PolynomialModuleFamily c.F.L V ν)
    (a : ∀ ι, LipschitzWith 1 (r (ι := ι)) ∧ (∀ x : c.g.m.ms.X ι, nrm (r x) = nrm x) ∧ ∀ g (x : c.g.m.ms.X ι), r (c.g.m.ms.ren g x) = S.ren g (r x))
    (i : IsoOn (c.BoundedElements₂ (c.sc 1) (c.O h.e)) r) {t : Mat R (((one c.b).mul ν).mul h.e.ix) ((c.O h.e).mul ν)} (q : S.AsymptoticMatrixCondition t)
    (l : ∀ 𝒯, ∀ y ∈ h.Eqv 𝒯, S.op t (S.cp 1 (r y)) = S.cp (ν := h.e.ix) (fun j s => 𝒯 j (s ·)) (r (h.vl ψ y))) : h.Br S.ren fun y => r (h.vl ψ y) :=
  have n : ∀ y, c.g.m.ms.Mod h.e y → nrm (r (h.vl ψ y)) = nrm y := fun y m => ((a _).2.1 _).trans ((vL h).isVal h.e ψ y m).2.2.1
  ⟨(lw S).rename_iso, (lw S).ren_mul, fun g y e => (lw S).rename_one₂ g e y, fun g y m => (congrArg r ((vL h).ren h.e ψ g y m).2).trans ((a _).2.2 _ _),
    fun y y' m m' => ⟨(((a _).1.dist_le_mul _ _).trans_eq (one_mul _)).trans (((vL h).isVal h.e ψ y m).2.2.2.2 y' m'), n y m⟩,
    fun 𝒯 => See.isoOn ⟨(cn h 𝒯).2, (cn h 𝒯).1, fun y m => n y m.2.1, fun y m z o => (((lw S).cp_iso _).1.dist_eq _ _).symm.trans
      ((congrArg₂ dist (l 𝒯 y m) (l 𝒯 z o)).symm.trans ((((lw S).op_iso _ q).1.1.dist_eq _ _).trans ((((lw S).cp_iso _).1.dist_eq _ _).trans (i.2 y m.1 z o.1).1)))⟩⟩
variable (w : LowDistanceReduction c)
structure Key {A : ℕ → Type} [∀ j, CommRing (A j)] (φ : ∀ j, A j →+* Matrix (ν.ι j) (ν.ι j) (w.R j)) (n : ∀ j, A j) (x : ∀ j, V → A j)
    (N : ∀ j, w.O j) (ψ : PolynomialModuleFamily c.F.L V ν) (θ : V → Mat w.R ν ν) : Prop where
  q : w.S.AsymptoticMatrixCondition (E h.e φ n x) ∧ w.S.AsymptoticMatrixCondition (I h.e φ n x) ∧ ∀ z, w.S.op (I h.e φ n x) (w.S.op (E h.e φ n x) z) = z
  eq : ∀ᶠ j in c.UU, φ j (n j) = w.ρ j (N j) • (1 : Matrix _ _ (w.R j)) ∧ ∀ u, φ j (x j u) = θ u j
  ev : ∀ 𝒯, ∀ y ∈ h.Eqv 𝒯, w.S.op (E h.e φ n x) (w.S.cp 1 (w.D.red y)) = w.S.cp (ν := h.e.ix) (fun j s => 𝒯 j (s ·)) (w.bar h ψ y)
theorem key (χ : PolynomialModuleFamily c.F.L P ν) : ∃ (A : ℕ → Type) (_ : ∀ j, CommRing (A j)) (φ : ∀ j, A j →+* Matrix (ν.ι j) (ν.ι j) (w.R j)) (l : ∀ j, MvPolynomial P (c.F.L j) → A j),
    ∀ N ψ θ (a : ∀ j, V → MvPolynomial P (c.F.L j)), w.Int N ψ θ → (∀ j u, ψ j (X u) = χ j (a j u)) →
      Key h w φ (fun j => l j (C (w.f j (N j)))) (fun j u => l j (w.f j (N j) • a j u)) N ψ θ := by
  choose A φ l e using fun j => ex_lift (w.f j) (w.inj j) (χ j).toRingHom
  refine ⟨fun j => A j, _, fun j => (w.ρ j).mapMatrix.comp (φ j), l, fun N ψ θ a i o => ?_⟩
  have n : ∀ j, φ j (l j (C (w.f j (N j)))) = N j • (1 : Matrix _ _ (w.O j)) := fun j => e j _ _ (by
    simp [Matrix.map_smul', Algebra.algebraMap_eq_smul_one])
  have n' : ∀ j, (w.ρ j).mapMatrix.comp (φ j) (l j (C (w.f j (N j)))) = w.ρ j (N j) • (1 : Matrix _ _ (w.R j)) := fun j => by simp [n, Matrix.map_smul']
  have x := i.2.mono fun j i u => show (φ j (l j (w.f j (N j) • a j u))).map (w.f j) = w.f j (N j) • ψ j (X u) ∧
    (φ j (l j (w.f j (N j) • a j u))).map (w.ρ j) = θ u j from let ⟨t, p⟩ := i u; by rwa [e j _ t (by simp [p.1, o])]
  have q := nearlyInvertible_gridEval (φ := fun j => (w.ρ j).mapMatrix.comp (φ j)) (x := fun j u => l j (w.f j (N j) • a j u)) i.1 w.fac h.e_eq (.of_forall n')
  refine ⟨q, x.mono fun j x => ⟨n' j, fun u => (x u).2⟩, fun 𝒯 y m => ?_⟩
  have D : w.D.Laws := gradingProjectionStatement_holds w.D
  have d := D.op _ _ (E h.e φ (fun j => l j (C (w.f j (N j)))) fun j u => l j (w.f j (N j) • a j u)) q.1
  have t := x.mono fun j x => swapFactorsMatrix_gridEval_map (e := h.e.e j) (n j) fun u => (x u).1
  have s := ((lw _).op_smul _ (E h.e (fun j => (ψ j).toRingHom) 1 fun _ => X) (d.1.nr (.of_eq t))).2.symm.trans (op_ev d.1 t)
  exact (congrArg _ (D.cp _ _ 1 y)).symm.trans ((d.2 _).symm.trans ((congrArg _ ((congrFun s _).symm.trans ((evK h ψ).2 𝒯 y m))).trans (D.cp _ _ _ _)))
variable {w} {N N' : ∀ j, w.O j} {ψ : PolynomialModuleFamily c.F.L V ν} {θ : V → Mat w.R ν ν}
theorem bar (i : w.Int N ψ θ) : h.Br w.S.ren (w.bar h ψ) :=
  let ⟨_, _, _, _, e⟩ := key h w ψ
  have K := e N ψ θ (fun _ => X) i fun _ _ => rfl
  have D : w.D.Laws := gradingProjectionStatement_holds w.D
  br h (r := w.D.red) ψ (fun ι => ⟨(D.lip ι).1, fun x => ((D.lip ι).2.1 x).1, D.ren ι⟩) (w.iso _) K.q.1 K.ev
theorem int_mul (i : w.Int N ψ θ) (t : w.Tm N') : w.Int (N' * N) ψ fun u j => w.ρ j (N' j) • θ u j :=
  ⟨(Sc.mul t i.1).nr (.of_eq (.of_forall fun j => by simp [mul_pow])), i.2.mono fun j i u => let ⟨t, a, b⟩ := i u
    ⟨N' j • t, by simp [Matrix.map_smul', a, smul_smul], by simp [Matrix.map_smul', b]⟩⟩
section
open JetTheory.FiniteVariables
variable {Γ Γ' Γ'' : ℕ → Type} {R R₁ R₂ : ∀ j, NameSampleSpace → Γ j} {R' R₁' : ∀ j, NameSampleSpace → Γ' j}
theorem aeq (h : ∀ᶠ j in c.UU, Loc (R j) ∧ R j = R₁ j) : c.AlmostEverywhereEqual R R₁ := fun _ e => h.mono fun _ h => ⟨h.1, h.2 ▸ h.1, (prob_eq_zero_of_forall_not fun ω => by simp [h.2]).trans_le e.le⟩
theorem almostEverywhereEqual_symm (h : c.AlmostEverywhereEqual R R₁) : c.AlmostEverywhereEqual R₁ R := fun ε e => (h ε e).mono fun _ h => ⟨h.2.1, h.1, (prob_congr₂ fun _ => ne_comm).trans_le h.2.2⟩
theorem almostEverywhereEqual_trans (h : c.AlmostEverywhereEqual R R₁) (h' : c.AlmostEverywhereEqual R₁ R₂) : c.AlmostEverywhereEqual R R₂ := fun ε e => ((h _ (half_pos e)).and (h' _ (half_pos e))).mono fun j h =>
  ⟨h.1.1, h.2.2.1, (U.parts_lemma121 _ (R₁ j) _).trans (by linarith [h.1.2.2, h.2.2.2])⟩
theorem ae_eq_rename_congr (h : c.AlmostEverywhereEqual R R₁) (g) : c.AlmostEverywhereEqual (vm g R) (vm g R₁) := fun ε e => (h ε e).mono fun _ h => ⟨h.1.variableMap₅ _, h.2.1.variableMap₅ _, (U.parts_lemma122 _ h.1 h.2.1).trans_le h.2.2⟩
theorem atPlace₃ (h : c.AlmostEverywhereEqual R R₁) (h' : c.AlmostEverywhereEqual R' R₁') (f : ∀ j, Γ j → Γ' j → Γ'' j) : c.AlmostEverywhereEqual (fun j ω => f j (R j ω) (R' j ω)) fun j ω => f j (R₁ j ω) (R₁' j ω) :=
  fun ε e => ((h _ (half_pos e)).and (h' _ (half_pos e))).mono fun j h => ⟨JetTheory.Vars.loc₂ h.1.1 h.2.1 _, JetTheory.Vars.loc₂ h.1.2.1 h.2.2.1 _,
    (JetTheory.Vars.prob_le_add₃ (B := fun ω => R j ω ≠ R₁ j ω) (C := fun ω => R' j ω ≠ R₁' j ω) fun ω a b => by simp_all).trans (by linarith [h.1.2.2, h.2.2.2])⟩
end
theorem aeval_shift_eq_self {p : PolynomialsIn V} {s : V → ℕ} (l : ∀ u, s u = 0 ∨ p.degreeOf u = 0) : MvPolynomial.aeval (fun u => X u + (s u : PolynomialsIn V)) p = p :=
  MvPolynomial.hom_congr_vars (f₁ := (MvPolynomial.aeval fun u => X u + (s u : PolynomialsIn V)).toRingHom) (f₂ := RingHom.id _) (RingHom.ext_int _ _) (fun u m _ => by
    obtain ⟨d, a, b⟩ := (MvPolynomial.mem_vars u).1 m
    simp [(l u).resolve_right fun z => Finsupp.mem_support_iff.1 b (Nat.le_zero.1 ((MvPolynomial.monomial_le_degreeOf u a).trans_eq z))]) rfl
theorem eqv₂ (m : y ∈ h.Eqv 𝒯) {s₀ s₁ : (V → ℕ) → V → ℕ} (b₀ : ∀ s, s₁ s + s₀ s = s) : y ∈ h.Eqv fun j s => 𝒯 j (s₀ s) * 𝒯 j (s₁ s) :=
  have m := (eqv_iff h).1 m
  (eqv_iff h).2 ⟨m.1, m.2.1, fun s b => by
    have := Sh_add (S := c.g.m.ms) (e := h.e) (fun j => s₁ (s j)) (fun j => s₀ (s j)) y
    rwa [m.2.2 (fun j => s₀ (s j)) (b.mono fun j b u => (le_add_self.trans_eq (congrFun (b₀ (s j)) u)).trans (b u)), ← (lw _).rename_operator_comm _ _ (nearlyInvertible_gridShift _),
      m.2.2 (fun j => s₁ (s j)) (b.mono fun j b u => (le_self_add.trans_eq (congrFun (b₀ (s j)) u)).trans (b u)),
      ← (lw _).ren_mul, show (fun j => s₁ (s j)) + (fun j => s₀ (s j)) = s from funext fun j => b₀ (s j)] at this⟩
theorem ae_cm {σ : Type} {G R : Nam V σ} {g g' : ℕ → Ren} {s : ℕ → V → ℕ} (a : c.AlmostEverywhereEqual (vm g G) (G + R)) (t : c.AlmostEverywhereEqual (vm g' G) (shiftName s G)) (f : c.AlmostEverywhereEqual (vm g' R) R)
    (z : ∀ᶠ j in c.UU, ∀ u, s j u = 0 ∨ ∀ ω p, (R j ω p).degreeOf u = 0) : c.AlmostEverywhereEqual (vm (g * g') G) (vm (g' * g) G) := by
  have a₁ : c.AlmostEverywhereEqual (vm g' (G + R)) (shiftName s G + R) := atPlace₃ t f fun _ x y => x + y
  have a₂ : c.AlmostEverywhereEqual (vm g (shiftName s G)) (shiftName s (G + R)) := atPlace₃ a a fun j G _ p => MvPolynomial.aeval (fun u => X u + (s j u : PolynomialsIn V)) (G p)
  have a₃ : c.AlmostEverywhereEqual (shiftName s (G + R)) (shiftName s G + R) := aeq (((a₂ 1 one_pos).and z).mono fun j z => ⟨z.1.2.1, funext₂ fun ω p =>
    (map_add _ (G j ω p) (R j ω p)).trans (congrArg (shiftName s G j ω p + ·) (aeval_shift_eq_self fun u => (z.2 u).imp_right (· ω p)))⟩)
  exact almostEverywhereEqual_trans (almostEverywhereEqual_trans (almostEverywhereEqual_trans (ae_eq_rename_congr t g) a₂) a₃) (almostEverywhereEqual_symm (almostEverywhereEqual_trans (ae_eq_rename_congr a g') a₁))
theorem auxiliaryLocalDatum₂ {β} (B : h.Br (w.S.ren (ι := (one c.b).mul ν)) β) (m : c.g.m.ms.Mod h.e y) {T₀ T₁ : Rg (fun _ => GG Name) h.e.ix} {g : ℕ → Ren}
    (cm : ∀ s : ∀ j, h.e.ix.ι j, c.K.S.ren (g * fun j => T₁ j (s j)) y = c.K.S.ren ((fun j => T₁ j (s j)) * g) y) :
    w.S.cp ((fun j s => T₀ j s * g j * (T₀ j s)⁻¹) * (T₀ * T₁)) (β y) = w.S.cp (T₀ * T₁) (β (c.K.S.ren g y)) := copies_eq_of_renaming_eq fun s => by
  have := congrArg (w.S.ren fun j => T₀ j (s j)) (congrArg β (cm s))
  rw [B.ren _ _ m, B.ren _ _ m, ← B.mul, ← B.mul] at this
  rw [B.ren _ _ m, ← B.mul]
  exact (congrArg (w.S.ren · (β y)) (funext fun j => by simp [mul_assoc])).trans (this.trans (congrArg (w.S.ren · (β y)) (funext fun j => by simp [mul_assoc])))
theorem reducedValue_hullPoint_add_eq_of_eq (hN : h.Nms) (H : h.Hul) {σ : Type} [Fintype σ] {χ : PolynomialModuleFamily c.F.L P ν} {a a' θ'} (M : c.PartialDegreeName V σ) {o d R} (i : w.Int N (pull a χ) θ)
    (i' : w.Int N (pull a' χ) θ') (p : HullContext.DepthCondition k d) (f : M.Fit R) (l : ∀ u, (∀ᶠ j in c.UU, a j u = a' j u) ∨ ∀ᶠ j in c.UU, ∀ ω p, (R j ω p).degreeOf u = 0)
    (e : w.bar h (pull a χ) (h.hp o d (M.G + R)) = w.bar h (pull a χ) (h.hp o d M.G)) :
    w.bar h (pull a' χ) (h.hp o d (M.G + R)) = w.bar h (pull a' χ) (h.hp o d M.G) := by
  obtain ⟨𝒯, t, r⟩ := hN.tw M
  obtain ⟨g, ae⟩ := hN.gd M R f
  have g₀ : c.Gd M.G := by
    simpa using (hN.gd M 0 ⟨.of_forall fun _ => ⟨∅, fun _ _ _ => rfl, by simp⟩, fun _ => (c.Q_top.eventually_ge_atTop 1).mono fun _ q _ _ =>
      ⟨by simp, fun _ => (pow_le_one₀ (abs_nonneg _) (by simp)).trans (one_le_pow₀ (Nat.one_le_cast.2 q))⟩⟩).1
  have m := H.eqv o d _ 𝒯 p g₀ t
  rw [← H.ren o d _ _ _ p g₀ g ae] at e ⊢
  obtain ⟨s₀, s₁, b₀, b₁, b₂⟩ : ∃ s₀ s₁ : (V → ℕ) → V → ℕ, (∀ s, s₁ s + s₀ s = s) ∧ (∀ s u, (∀ᶠ j in c.UU, a j u = a' j u) → s₁ s u = 0) ∧
      ∀ s s' u, s₀ s u ≠ s₀ s' u → (∀ᶠ j in c.UU, a j u = a' j u) ∧ s u ≠ s' u :=
    ⟨fun s u => if ∀ᶠ j in c.UU, a j u = a' j u then s u else 0, fun s u => if ∀ᶠ j in c.UU, a j u = a' j u then 0 else s u,
      fun s => funext fun u => by simp only [Pi.add_apply]; split_ifs <;> simp, fun _ _ q => if_pos q, fun s s' u n =>
        ⟨by_contra fun q => n (by simp only [if_neg q]), fun q => n (by simp only [q])⟩⟩
  have cm : ∀ s : ∀ j, h.e.ix.ι j, c.K.S.ren (M.add R * fun j => 𝒯 j (s₁ (s j ·))) (h.hp o d M.G) = c.K.S.ren ((fun j => 𝒯 j (s₁ (s j ·))) * M.add R) (h.hp o d M.G) := fun s => by
    have g₁ := hN.good_map₂ _ ((fun j => 𝒯 j (s₁ (s j ·))) * M.add R) g₀
    have a₂ := ae_cm ae (t (fun j => s₁ (s j ·)) (((in_box h s).and c.Q₀_le).mono fun j b u =>
      (le_self_add.trans_eq (congrFun (b₀ (s j ·)) u)).trans ((b.1 u).trans ((Nat.div_le_self _ _).trans b.2))))
      (almostEverywhereEqual_symm (aeq (f.1.mono fun j ⟨_, x, z⟩ => ⟨⟨_, x⟩, (JetTheory.Renaming.varMove_eq_of_disjoint (r j _) z.symm x).symm⟩)))
      (eventually_all.2 fun u => (l u).elim (fun l => .of_forall fun _ => .inl (b₁ _ u l)) fun l => l.mono fun _ => .inr)
    exact (H.ren o d _ _ _ p g₀ g₁ a₂).trans (H.ren o d _ _ _ p g₀ g₁ (almostEverywhereEqual_trans (almostEverywhereEqual_symm a₂) a₂)).symm
  have tw := fun {β} B => auxiliaryLocalDatum₂ h (w := w) (ν := ν) (β := β) B m.2.1 (T₀ := fun j s => 𝒯 j (s₀ (s ·))) (T₁ := fun j s => 𝒯 j (s₁ (s ·))) cm
  obtain ⟨_, _, φ, lf, ky⟩ := key h w χ
  have K := ky N _ θ a i fun j u => by simp [pull]
  have K' := ky N _ θ' a' i' fun j u => by simp [pull]
  obtain ⟨cd, ci⟩ := exists_injective_nat (V → ℕ)
  refine ((lw w.S).cp_iso _).1.injective ((tw (bar h i')).symm.trans (spare K.q.2.1 K.q.2.2 K'.q.1 (K.ev _ _ (eqv₂ h m b₀)) (K'.ev _ _ (eqv₂ h m b₀))
    (d := fun j s => cd (s₀ (s ·))) (fun j s t z => by simp only [ci z]) ?_ ((tw (bar h i)).trans (congrArg _ e))))
  filter_upwards [eventually_all.2 fun u => show ∀ᶠ j in c.UU, (∀ᶠ j in c.UU, a j u = a' j u) → a j u = a' j u from eventually_imp_distrib_left.2 id] with j z s t n
  obtain ⟨u, n⟩ := Function.ne_iff.1 (mt (congrArg cd) n)
  exact ⟨u, by rw [z u (b₂ _ _ u n).1], fun q => (b₂ _ _ u n).2 (congrArg Fin.val q)⟩
end TX
open TX
theorem values_at_centres : HullPointPropertyXi := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ c _ _ _ _ V _ h hN H =>
  { id := ⟨c.K.S.rename_iso, c.K.S.ren_mul, fun g y e => c.K.S.rename_one₂ g e y, fun _ _ _ => rfl, fun _ _ _ _ => ⟨le_rfl, rfl⟩,
      fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
    cn := fun 𝒯 => ⟨(cn h 𝒯).1, (cn h 𝒯).2, fun z m f => (eqv_iff h).2 ⟨c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) z m,
      ((vL h).const (ν := one c.b) h.e (fun _ => (Algebra.ofId _ _).comp (MvPolynomial.aeval 0)) z).1, fun s _ => (gridShift_op_copy (S := c.g.m.ms) (e := h.e) s z).trans (renaming_copies_of_fixed (S := c.g.m.ms) (ν := h.e.ix) (f s)).symm⟩⟩
    vl := fun _ ψ => br h (r := fun x => x) ψ (fun _ => ⟨LipschitzWith.id, fun _ => rfl, fun _ _ => rfl⟩) ⟨fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩ (evK h ψ).1 (evK h ψ).2
    ev := fun ν ψ 𝒯 t e => by
      obtain rfl : t = E h.e (fun j => (ψ j).toRingHom) 1 fun _ => X := funext₃ fun j y x => (e j y x).trans (by simp [swapFactorsMatrix, TX.GridEvaluationMatrix, kp, e1])
      exact ⟨(evK h ψ).1, (evK h ψ).2 𝒯⟩
    bar := fun _ _ _ _ _ => bar h
    hom := fun w _ _ ψ ψ' N θ θ' t 𝒯 i i' q l y m =>
      let ⟨_, _, _, _, e⟩ := key h w ψ
      let ⟨_, _, _, _, e'⟩ := key h w ψ'
      have K := e N ψ θ (fun _ => X) i fun _ _ => rfl
      have K' := e' N ψ' θ' (fun _ => X) i' fun _ _ => rfl
      hom K.q.1 K'.q.1 q (K.ev 𝒯 y m) (K'.ev 𝒯 y m) ((l.and (K.eq.and K'.eq)).mono fun j ⟨l, a, b⟩ =>
        ⟨by rw [a.1, b.1]; simp, fun u => by rw [a.2, b.2, l]⟩)
    tri := fun w _ ψ ψ' N θ θ' d 𝒯 i i' l y m =>
      let ⟨_, _, _, _, e⟩ := key h w ψ
      let ⟨_, _, _, _, e'⟩ := key h w ψ'
      have K := e N ψ θ (fun _ => X) i fun _ _ => rfl
      have K' := e' N ψ' θ' (fun _ => X) i' fun _ _ => rfl
      tri K'.q.1 (K.ev 𝒯 y m) (K'.ev 𝒯 y m) ((l.and (K.eq.and K'.eq)).mono fun j ⟨l, a, b⟩ =>
        ⟨by rw [a.1, b.1]; exact tri_smul _ _, fun u => by rw [a.2, b.2]; exact l u⟩)
    spare := fun _ _ _ _ _ _ _ _ _ N N' _ _ M _ _ _ i i' => reducedValue_hullPoint_add_eq_of_eq h hN H M (int_mul i i'.1) (mul_comm N N' ▸ int_mul i' i.1) }

end TranscendenceDegreeOne.E
