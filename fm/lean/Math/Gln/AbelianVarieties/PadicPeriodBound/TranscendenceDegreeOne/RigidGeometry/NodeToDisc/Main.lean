import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.Core

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
namespace Dd
open X
variable {z : c.NodeClassWithJet} {W : Set Ax} {μ μ' h : ℕ → ℕ} {r : z.JetGridPresentation W μ μ' h} {Λ Λ₀ : π.Loc} {e : BoxSides c.b c.V}
theorem ij (T : Type) [Fintype T] : Function.Injective fun a : T => (equivFin T a : ℕ) := fun _ _ h => Equiv.injective _ (Fin.ext h)
theorem nodeToDisc_fixed_aux {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι ν μ : ExponentialSizeIndexSets b} {y y'}
    (h : S.IsDirectSumOfPieces (S.op (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) (fun _ => mx _ fun a => ((a.1, a.2.1), a.2.2)) y) y') : S.gr (ι := ι.mul (ν.mul μ)) (fun _ a => equivFin _ a.2.2) 1 y = y :=
  let E : IndexEquiv₂ (ι.mul (ν.mul μ)) ((ι.mul ν).mul μ) := fun _ => (Equiv.prodAssoc _ _ _).symm
  (reindex_isometry_surjective E).1.1.injective ((grading_reindex_comm E (d := fun _ a => equivFin _ a.2.2) (d' := fun _ a => equivFin _ a.2) (.of_forall fun _ _ _ => .rfl) y).symm.trans (((X.pl S).ex _ _ fun _ => ij _).1 ⟨_, h⟩))
theorem dz : ∀ᶠ j in c.UU, π.io (r.d j) ≠ 0 := r.ok.mono fun _ h => (map_ne_zero _).2 (by simpa using h.1)
theorem ex_loc (I : r.Int π.io) (sa : ∀ᶠ j in c.UU, ∀ u, Λ.a.e j u = c.sc 1 j) (R : Le' (c := c) 4 (c.sc 1 ·) (π.r ·)) (At : r.At Λ) (w : WholeJets Λ e) : ∃ Λ₀ : π.Loc, WholeJets Λ₀ e ∧ r.At Λ₀ ∧
    Λ.o = Λ₀.o ∧ Λ.a = Λ₀.a ∧ ∀ᶠ j in c.UU, ∀ u, π.io (r.d j) • Λ₀.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j) := by
  let ω : ℕ → Ax → PS n ℂ_[p] := fun j u => (π.io (r.d j))⁻¹ • (r.b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j)
  have al : ∀ᶠ j in c.UU, ∀ u, π.io (r.d j) • ω j u = _ := dz.mono fun j z u => smul_inv_smul₀ z _
  obtain ⟨ψ, eq, Λ₀, b⟩ := has_loc π Λ.Sh Λ.sh Λ.o Λ.a ω (fun j => c.τ j ^ 2) Λ.share (fun u => by
    refine Tendsto.congr (fun j => by beta_reduce; rw [Nat.cast_mul, Nat.cast_add_one]) <| isLittleO_of_mul_tau_le (π := π) (f := fun j => (c.τ j ^ 2 + 1) * Λ.a.e j u) 2 (((num R).and sa).mono fun j f => by
      have := Nat.mul_le_mul_left (c.sc 1 j) (Nat.le_self_pow three_ne_zero (c.τ j))
      rw [f.2]; nlinarith [f.1.2.2.1])) (by
    filter_upwards [r.ok, al, I, π.tot] with j a b i G u β
    exact p_coeff (p := p) _ β ▸ cen (j := j) (S := (π.o.IntegralSeries₄ j n).comap (RingHom.snd _ _)) a.1 (a.2.1 u).1 (b u) (i u) (fun _ => Pw.C_mem)
      (fun i => ((c.X j).tay_y c.st.fam (π.φ j) i).subst (motive := (· ∈ π.o.IntegralSeries₄ j n)) (G.1.tay _)) β)
  refine ⟨Λ₀, ?_⟩
  subst b
  exact ⟨w, ⟨At.1, At.2.1, (At.2.2.and al).mono fun _ h => ⟨h.1.1, fun u _ => h.2 u⟩⟩, rfl, rfl, al⟩
theorem chgT (B : Bar Λ₀ e fun _ => {u | Fam e u}) (At : r.At Λ) (At₀ : r.At Λ₀) (o : Λ.o = Λ₀.o) (a : Λ.a = Λ₀.a) {u : X₁ e} (F : Fam e u) (f) (ρ : ℕ → (Ax → ℕ) → GG Name) :
    dist (om _ (PΛ Λ f) (gk _ (ι := Λ.I _) (fun _ a => boxExponentOnSubset W a.2.2) ρ (Λ.bar u))) (Λ.bar u) = dist (om _ (PΛ Λ₀ f) (gk _ (ι := Λ₀.I _) (fun _ a => boxExponentOnSubset W a.2.2) ρ (Λ₀.bar u))) (Λ₀.bar u) := by
  obtain ⟨τ, q, s, k⟩ := B.chg Λ o a fun j => (At.1 j).range_eq.trans (At₀.1 j).range_eq.symm
  rw [k _ u F]
  refine itw (ι := Λ₀.I _) (κ := Λ.I _) _ _ (cj (ι := Λ₀.I _) (κ := Λ.I _) (fun _ => .prodAssoc _ _ _) (fun _ => .prodAssoc _ _ _) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one.kron q) (.of_forall fun _ _ _ => by simp [one_apply])).1 ?_ _
  filter_upwards [s, At.2.2, At₀.2.2, dz (r := r) (π := π)] with j s a a₀ z y x
  by_cases n : τ j (y.1.2, y.2) (x.1.2, x.2) = 0
  · exact ⟨fun h => (h (ite_eq_right_iff.2 fun _ => n)).elim, (ite_eq_right_iff.2 fun _ => n).trans (ite_eq_right_iff.2 fun _ => n).symm⟩
  · exact ⟨fun _ => restriction_eq_of_eqOn fun u h => (s _ _ n).2 u (smul_right_injective _ z ((a.2 u h).trans (a₀.2 u h).symm)), if_congr ((rE (f j (Λ.sh j y.2.1))).injective.eq_iff.symm.trans
      (Eq.congr_right (congrArg (fun σ => rE (f j σ) x.1.1) (s _ _ n).1))) rfl rfl⟩
theorem pas (N : c.PartialDegreeName c.V c.σU) (e : BoxSides c.b c.V) (H : ∀ (p : ℕ) [Fact p.Prime] (π : c.Pt p), Le' (c := c) 4 1 (π.r ·) → WholeJetLaws π e ∧ ∀ Λ : π.Loc, WholeJets Λ e → Bar Λ e fun _ => {u | Fam e u}) : Pas N e := by
  rintro p _ π io s x t W m m' h r Λ a u η O I sa L R w At ⟨θ, y, is, v, d⟩
  obtain ⟨ws, br⟩ := H p π ((num R).mono fun j a => by rw [Pi.one_apply, one_mul]; beta_reduce; exact_mod_cast a.2.2.2)
  have F := (c.bk.into _ _ _ v).1
  let ρ : ℕ → (Ax → ℕ) → GG Name := fun j v => N.add (fun j' ω α => col (c := c) a j' ω •
    MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => (v u : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (r.F j' α)) j
  have hρ : ∀ᶠ j in c.UU, ∀ (a : Ax → ℕ) (v : ExponentBox₅ a), ρ j (v ·) = ρ j (boxExponentOnSubset W v) := r.ok.mono fun j h a v =>
    add_congr (funext₂ fun ω α => congrArg _ (shift_eq_shift_restriction v (h.2.2 α).2.1))
  have g := nodeToDisc_fixed_aux (c.bk.pc r.Ψ r.φ u y (fun q => (r.blk q).2) v).choose_spec.1
  have k := fun ρ' ρ'' => graded_eq_keyGraded (ι := r.I) (y := fun _ a => boxExponentOnSubset W a.2.2) (ρ := ρ') (ρ' := ρ'') g fun _ _ _ h => by beta_reduce; rw [ij _ h]
  have k₁ := k ρ (fun j a => ρ j (a.2.2 ·)) (fun j _ _ h => by beta_reduce; rw [ij _ h]) (hρ.mono fun _ h _ => h _ _)
  have k₂ := graded_eq_keyGraded (ι := Λ.I (F₁ c)) (y := fun _ a => boxExponentOnSubset W a.2.2) (ρ := ρ) (ρ' := fun j a => ρ j (a.2.2 ·)) (((X.pl _).ex _ _ fun _ => ij _).1 ((br Λ w).val _ u F).2.2.1) (fun _ _ _ h => by beta_reduce; rw [ij _ h])
    (fun j _ _ h => by beta_reduce; rw [ij _ h]) (hρ.mono fun _ h _ => h _ _)
  obtain ⟨Λ₀, w₀, At₀, o, b, al⟩ := ex_loc I sa R At w
  obtain ⟨e', u', ⟨-, q, qu, rfl⟩, X, v'⟩ := (ws.ex Λ₀).2 _ u w₀ F
  have := core O I (b ▸ sa) L R At₀ al X ((c.bk.up _ _ _ F.1 X.1 qu).1 v) v' is ρ ((k 1 1 (fb _) (.of_forall fun _ _ => rfl)).symm.trans g)
  rw [← chgT (br Λ₀ w₀) At At₀ o b F, ← k₁, ← k₂] at this
  exact this.trans d
end Dd
theorem nodeToDiscPassage_of_wholeJetsIsometricOnLow (ws : BranchesFirstProperty) (wh : WholeJetsIsometricOnLow) : NodeToDiscPassage := fun k A dg 𝒮 𝒮₁ => ((ws k A dg 𝒮 𝒮₁).and (wh k A dg 𝒮 𝒮₁)).mono
  fun _ h _ _ _ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ _ _ N e _ _ _ _ => Dd.pas N e fun p _ π R =>
    ⟨h.1 _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ p π e R, fun Λ w => (h.2 _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ p π e Λ w R).1⟩

end TranscendenceDegreeOne.E
