import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.BlockPreservingMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.IndexMap

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx JetTheory.FiniteVariables Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {X Y : ∀ j, Set (c.LevelRowIndex j)} {e : BoxSides c.b c.V} {s M : ℕ → ℕ} {w : c.S.X (P v)} {y : CarrierSpace v e}
def Rt (X : ∀ j, Set (c.LevelRowIndex j)) : Prop := ∀ j (S C : Type) [CommRing S] t u, PreservesBlocks₃ (X j) (tens (S := S) (C := C) t u).a
theorem shearFixedValues_condition (Z) : Rt (CopyIndexSet c Z) := fun _ _ _ _ _ _ _ _ o => by simp only [Set.mem_setOf, (tens_ne (y := ⟨0, 0, 0⟩) o).1]
theorem rational_of_lattice_point (y : Lt) : Rt (c := c) fun _ => {r | y.Has r.1 ∧ (r.2 : ℕ) = y.c} := fun _ _ _ _ _ _ _ _ o => by simp only [Set.mem_setOf, tens_ne (y := y) o]
theorem eq_mul_mul_of_intertwine {S : Type} [Monoid S] {r t t' a s b d : S} (u : IsUnit r) (q : t * r = r * t') (p : r = a * s) (o : s * b = 1) (h : a * d = t * a) : t' = b * d * s :=
  u.mul_left_cancel (by rw [← q, p, ← mul_assoc, ← h, ← mul_assoc, ← mul_assoc, mul_assoc a s, o, mul_one])
variable (J : c.Jets) (E : Ext v) (rX : Rt X) (rY : Rt Y)
include J E rX rY
theorem carrier_fixed (i : c.WindowInRange v) (hC : 2 * c.h ≤ c.C) (t : Thin v e s) (hM : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (T : SideOperationFacts v e s M) (α : At (c := c) s M) (C : Car s M w y)
    (o : Fxd (ν := c.Gx.mul α.o.ix) X Y (c.S.cp 1 (ind c.S w))) {h : c.IntegralMapPair} (u : IntegralMapPairCondition h) (p : ∀ j t, Pat (X j) (Y j) (h t j)) : Tm v e h y = y := by
  obtain ⟨b, a, B, F, q⟩ := ex_fr J E i t hM α
  obtain ⟨-, I, -, V⟩ := T.see α
  obtain ⟨z, V⟩ := (V y y C.1.1 C.1.1).1
  obtain ⟨Q, m, -⟩ := J.both v i h u
  have m := m _ _ α.E (c.Gx.mul α.o.ix) (wt_et t α (by omega)) (H_et i hC t α)
  have r := (α.E.act_red (θ := fun j => both v K h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ K)) m (off_eq (.of_forall fun j => by
    rw [← both_map, ← Matrix.map_one (ιc (K := K)) (map_zero _) (map_one _)]; ext; exact (map_mul ιc _ _).symm))).2 z
  have ta := F.tw (θa c) F.B F.a
  have tb := F.tw b F.B fun j => ⟨mul_eq_one_comm.1 (F.a j).1, fun W r r' => ((F.a j).2 W r r').symm⟩
  have ua := fun j σ => IsUnit.of_mul_eq_one _ (F.b j σ)
  have ub := fun j σ => IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 (F.b j σ))
  let hn : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j) := fun j _ => (h true j).map (↑)
  let ht : ∀ j, LevelMatrix₂ c j (PS n ℂ) := fun j => (h false j).map (↑)
  have pn := fun j σ => ((p j true).map (Int.castRingHom (c.Zn j))).cj (mul_eq_one_comm.1 (F.b j σ)) ((rX j _ _ _ _).inv (F.b j σ)) (rY j _ _ _ _)
  have uh : ∀ j σ, IsUnit (hn j σ) := fun j _ => ((p j true).map (Int.castRingHom (c.Zn j))).1
  have tc : Tame α.et (ρ v α.o (b * hn * θa c) (a * ht * aΩ c α.z)) := (ta.mul (m.mul tb)).congr (.of_forall fun j => by
    rw [ρ_mul J (fun σ => (ub j σ).mul (uh j σ)) (ua j), ρ_mul J (ub j) (uh j), ρ_int])
  refine dist_eq_zero.1 ((I.2 _ (E.lo e s h y t u C.1) _ C.1).1.symm.trans (dist_eq_zero.2 ?_))
  refine (q _ _ ((J.cst e α.Ψ _ y C.1.1.1 Q).2 z V)).trans ((congrArg (fun y => α.E.act _ (α.E.act _ y)) r.symm).trans ?_)
  rw [act_act_eq_of_mul_eq α.E F.S.1 m m F.S.1 (.of_forall fun j => by rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]),
    act_act_eq_of_mul_eq α.E ta m tc ta (.of_forall fun j => ?_), ← q y z V, C.2 α]
  · exact (fixed_copy_of_fixed_by_shears (z := α.z) α.E o).1 tc (.of_forall fun j => ⟨pn j,
      ((p j false).map (Int.castRingHom (PS n ℂ))).cj (mul_eq_one_comm.1 (F.a j).1) ((rX j _ _ _ _).inv (F.a j).1) (rY j _ _ _ _)⟩)
  · rw [← ρ_int, ← ρ_mul J (uh j) (ua j), ← ρ_mul J (ua j) fun σ => (pn j σ).1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      show θa c * b = 1 from funext₂ F.b, show aΩ c α.z * a = 1 from funext fun j => (F.a j).1, one_mul, one_mul]
theorem op_fixes_of_flatFrame_shear {z o w Ψ x} (m : z ∈ c.Z) (i : IsJet z o w Ψ) (V : c.bk.Val Ψ y x) (f : Fxd X Y x) {h : c.IntegralMapPair} {T t}
    (p : ∀ᶠ j in c.UU, T j = both v ℂ h j ∧ ∀ t, Pat (X j) (Y j) (h t j)) (q : IsConstantInFlatFrames v z o T t) : c.S.op t x = x := by
  obtain ⟨D⟩ := J.ex z m w
  obtain ⟨_, _, a⟩ := E.Ω z
  choose a ha using a
  let b : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j) := fun j σ => (E.θ j σ).unit⁻¹.1.a
  have hb : ∀ j σ, θa c j σ * b j σ = 1 := fun j σ => congrArg Aff.a (E.θ j σ).mul_val_inv
  let hn : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j) := fun j _ => (h true j).map (↑)
  let ht : ∀ j, LevelMatrix₂ c j (PS n ℂ) := fun j => (h false j).map (↑)
  have In := mapsIntoStatement_holds _ _ _ c.S
  refine (congrArg _ (operator_laws.rename_one₂ 1 (.of_forall fun _ => rfl) x).symm).trans (In.eq _ _ _ 1 _ (In.mono _ _ _ _ (into_shear_generators_self f (cm_val V)) (.of_forall fun _ => le_rfl)) ?_
    (quasiInvertible_of_isUnit (q.mono fun _ q => q.1)) le_rfl)
  filter_upwards [p, q, (J.jet D o).2 Ψ i] with j ⟨p₀, p⟩ ⟨_, u, q⟩ d
  obtain ⟨B, s, r⟩ := sh_comm' (j := j) (o := o) D
  have pn := fun σ => ((p true).map (Int.castRingHom (c.Zn j))).cj (hb j σ) (rX j _ _ _ _) ((rY j _ _ _ _).inv (hb j σ))
  have ua := fun σ => IsUnit.of_mul_eq_one _ (hb j σ)
  have k₀ : ρ v o (θa c) (aΩ c z) j * ρ v o (θa c * hn * b) (aΩ c z * ht * a) j = ρ v o hn ht j * ρ v o (θa c) (aΩ c z) j := by
    rw [← ρ_mul J ua fun _ => ((p true).map (Int.castRingHom (c.Zn j))).1, ← ρ_mul J (fun σ => (pn σ).1) ua, mul_assoc _ b, mul_assoc _ a,
      show b * θa c = 1 from funext₂ fun j σ => mul_eq_one_comm.1 (hb j σ), show a * aΩ c z = 1 from funext fun j => mul_eq_one_comm.1 (ha j).1, mul_one, mul_one]
  rw [p₀, ← ρ_int] at q
  have k := eq_mul_mul_of_intertwine (b := (1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ B) u q (J.rd_eq v z o j) (by rw [← mul_kronecker_mul, mul_eq_one_comm.1 s, one_mul, one_kronecker_one]) k₀
  refine span_desc (L := ℂ) (k ▸ Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span
    (LinearMap.mulLeftRight ℂ ((1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ B, (1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ Cx.Sh z o 1))
    (ρ_span (X := X) (Y := Y) o pn (((p false).map (Int.castRingHom (PS n ℂ))).cj (ha j).1 (rX j _ _ _ _) ((rY j _ _ _ _).inv (ha j).1)))))
  rintro _ ⟨_, ⟨h, t, σ, F, p, p', rfl⟩, rfl⟩
  rw [LinearMap.mulLeftRight_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span (kroneckerBilinear (R := ℂ) ((pq (R := K) v h t).map ιc))
    (comm_span (Set.range (Ψ.ψ j)) (by rintro _ ⟨f, rfl⟩; rw [d]; exact r σ F f)))
  rintro _ ⟨_, ⟨u, r, s, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨rfl, h, t, u, p, p', r, s, rfl⟩, by ext; exact (map_mul ιc _ _).symm⟩

end TranscendenceDegreeOne.E.Ca
