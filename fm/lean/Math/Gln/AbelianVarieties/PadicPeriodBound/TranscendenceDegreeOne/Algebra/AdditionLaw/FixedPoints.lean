import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.AdditionLaw.NumeratorsOnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical Multiplicative
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S JetModuleSystems.Vl MumfordTateTateForms MumfordTateTateForms.LU MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {m m' m'' : SignedMove} {ε : ℤˣ}
namespace Cx
theorem full_of {e : BoxSides c.b c.V} (Ψ : c.cov.CoverModuleFamily (c.β.mul e.ix)) (w : ∀ j, (c.β.mul e.ix).ι j → K) (u : ∀ j, IsUnit (Matrix.of fun z x : (c.β.mul e.ix).ι j =>
    (Ψ.ψ j (c.cov.fr j x.1 * c.cov.y j (.monomial (JetModuleSystems.mon x.2) 1)) *ᵥ w j) z)) : Full e Ψ := ⟨one _, fun j z _ => w j z, fun ι => by
  have q : c.S.AsymptoticMatrixCondition (ι := ι.mul (c.β.mul e.ix)) (κ := ι.mul (c.β.mul e.ix)) _ :=
    .left (.refl _) (.of_forall fun j => ((isUnit_one (M := Matrix (ι.ι j) (ι.ι j) K)).kronecker (u j)).exists_left_inv)
  convert q.mul (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ((ι.mul c.β).mul e.ix).mul (one _)) fun j => (Equiv.prodPUnit _).trans (Equiv.prodAssoc _ _ _)) using 1
  ext j z s
  rw [Vl.mul_functionMatrix, kroneckerMap_apply, one_apply, ite_mul, one_mul, zero_mul]; rfl⟩
theorem ev_dep {β : ℕ → Type} [∀ j, Nonempty (β j)] {p : ∀ j, β j → Prop} {U : Filter ℕ} (h : ∀ᶠ j in U, ∃ y, p j y) : ∃ f : ∀ j, β j, ∀ᶠ j in U, p j (f j) :=
  ⟨fun j => epsilon (p j), h.mono fun _ => epsilon_spec⟩
theorem share_lt {η : ℝ} {r a b n N s : ℕ} (p : 0 < η) (n0 : 0 < n) (e : a = N ^ s) (N0 : 0 < N) (h : r * a ≤ 4 * b * n) (q : (b : ℝ) ≤ η / 8 * N ^ s) :
    dist ((r : ℝ) / n) 0 < η := by
  have h : (r * N ^ s : ℝ) ≤ 4 * b * n := by exact_mod_cast e ▸ h
  have n0 : (0 : ℝ) < n := by positivity
  have N0 : (0 : ℝ) < N ^ s := by positivity
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ n0]
  refine lt_of_mul_lt_mul_right (h.trans_lt ?_) N0.le
  nlinarith [mul_pos (mul_pos p N0) n0, mul_le_mul_of_nonneg_right q n0.le]
theorem add_of {e D y} (o : m.IsAdmissibleMove δ) (o' : m'.IsAdmissibleMove δ) (h : ∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1) (fr : ∃ x ∈ m', ∀ x' ∈ m, x.2 ≠ x'.2)
    (eq : ∀ᶠ j in c.UU, ∀ B μ, (m''.nil B μ : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) = m.nil B μ + ε • m'.nil B μ) (D0 : ∀ᶠ j in c.UU, 1 ≤ D j)
    (nm : ∀ t, ∀ᶠ j in c.UU, NumeratorsOnCover v (tri3 m m' m'' t) (c.τ j * D j) (D j) j) (rp : ∀ t a, (∀ j i, a j i ≤ D j) → ∃ θ, Rep e (moveMonomialMatrix v (tri3 m m' m'' t) (c.τ * D) a) θ)
    (f : Fam e y) (fx : ∀ f ∈ Hat v e m D ∪ Hat v e m' D, f y = y) : ∀ f ∈ Hat v e m'' D, f y = y := by
  obtain ⟨τ, τ₁, τ₂⟩ := exists_good_point c.gens ⟨c.std.2.1, c.std.2.2.1, inferInstance⟩ c.Z_finite_nonempty_le.2.1 c.X
  obtain ⟨R, R₁, R₂⟩ := adL c.gens τ ε
  obtain ⟨S, hS⟩ := (((mv_in o).and ((mv_in o').and (eq.and (D0.and (eventually_all.2 nm))))).mono fun j a =>
    levD τ R₁ R₂ o o' h fr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).choice
  have G := f.1
  have := fun j => (G.2 j).1
  choose ψ w B b Λ s li d u using fun j => genMod (c.cov.y j) (c.cover_coordinateHom_finiteType j)
    (c.cov.fr j) (G.2 j).2.2.2.1 (G.2 j).2.2.2.2 ((c.iso j).toRingHom.comp MvPolynomial.C) ((c.iso j).injective.comp (MvPolynomial.C_injective _ _)) (evS τ j)
    ((injective_iff_map_eq_zero _).2 fun x a => Subtype.ext (τ₁ j _ x.2 a)) (if (S j).Finite ∧ S j ⊆ Subfield.closure (Set.range (evS (c := c) τ j)) then S j else ∅)
    (by split_ifs with a; exacts [a.1, Set.finite_empty]) (by split_ifs with a; exacts [a.2, Set.empty_subset _]) (e.e j)
  let Ψ : c.cov.CoverModuleFamily (c.β.mul e.ix) := ⟨ψ, li⟩
  have F : Full e Ψ := full_of Ψ w u
  obtain ⟨z, vz⟩ := F.ex f
  obtain ⟨U, hU⟩ := ev_dep (hS.mono fun j a => a.2.2 (B j) _ K (Λ j) (fun t a => (moveMonomialMatrixOver v (em₀ (c := c) j) (tri3 m m' m'' t) (c.τ j * D j) a j).map ((evS τ j).codRestrict _ (b j)))
    (by simpa only [if_pos (And.intro a.1 a.2.1)] using s j) fun _ _ => rfl)
  obtain ⟨γ, hγ⟩ := @ev_dep _ (fun _ => ⟨0⟩) _ _ hU
  have E : ∀ t a, onM Ψ (moveMonomialMatrix v (tri3 m m' m'' t) (c.τ * D) a) = fun j =>
      via (Λ j) ((moveMonomialMatrixOver v (em₀ (c := c) j) (tri3 m m' m'' t) (c.τ j * D j) (a j) j).map ((evS τ j).codRestrict _ (b j))) := fun t a => funext fun j => by
    rw [onM, show moveMonomialMatrix v _ _ a j = moveMonomialMatrixOver v (c.em j) _ _ _ j from rfl, show c.em j = ((c.iso j).toRingHom.comp MvPolynomial.C) ∘ em₀ j from funext fun f => by
      rw [em, Function.comp, em₀]; split_ifs; exacts [rfl, (map_zero _).symm], ← moveMonomialMatrixOver_map]
    exact Matrix.ext fun y x => congrFun₂ (d j _).symm _ _
  have V := fun t a l => E t a ▸ (rp t a l).choose_spec.mv_val F vz
  have r₀ := fun t => (rp t 0 fun _ _ => Nat.zero_le _).choose_spec.iso
  rintro _ ⟨a, l', rfl⟩
  have := addition_law_monomial_span (ι := (FrameProductIndex v).mul (c.β.mul e.ix)) (S := c.S) (z := z) (hγ.mono fun _ a => a.1) ?_ (fun t a l => E t a ▸ ((rp t a l).choose_spec.val G F).1) ?_ (fun t a l => ?_) a l'
  · exact (congrArg _ (F.inj (V none a l') ((congrArg (c.bk.Val Ψ _) this).mpr (V none 0 fun _ _ => Nat.zero_le _)))).trans (@Function.leftInverse_invFun _ _ ⟨0⟩ _ (r₀ none).1.1.injective y)
  · refine Metric.tendsto_nhds.2 fun η p => ?_
    filter_upwards [hγ, c.tendsto_level_pow_atTop.eventually (τ₂ (η / 8) (by positivity))] with j a q
    exact share_lt p (@card_pos _ _ (((FrameProductIndex v).mul (c.β.mul e.ix)).ne j)) (by rw [card_fun, ZMod.card, Fintype.card_fin]) (NeZero.pos _) a.2 (q c.std.2.1.b_dvd.1.pow)
  · refine (mapsIntoStatement_holds _ _ _ _).mono _ _ _ _ (c.bk.hom Ψ Ψ y z z vz vz) (.of_forall fun j => ?_)
    rintro ⟨_, _⟩ ⟨rfl, ⟨_, _⟩, ⟨x, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨rfl, _, fun f => by rw [d]; exact ((Commute.all _ _).map (ψ j)).eq, rfl⟩
  · have := fx _ (show _ ∈ _ ∪ _ by cases t; exacts [.inl ⟨a, l, rfl⟩, .inr ⟨a, l, rfl⟩] :
      @Function.invFun _ _ ⟨0⟩ (mv e (moveMonomialMatrix v (tri3 m m' m'' t) (c.τ * D) 0)) ∘ mv e (moveMonomialMatrix v (tri3 m m' m'' t) (c.τ * D) a) ∈ _)
    exact val_uniq (V t a l) ((congrArg (c.bk.Val Ψ · _) ((congrArg _ this).symm.trans (@Function.rightInverse_invFun _ _ ⟨0⟩ _ (r₀ t).2 _))).mp (V t 0 fun _ _ => Nat.zero_le _))
end Cx

end TranscendenceDegreeOne.E
