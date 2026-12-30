import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeToDisc
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearModulesEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FiniteType

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace DF
theorem ex_k (io : K →+* ℂ_[p]) : ∃ k₀ : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] k₀ ∧ ∀ y, io y ∈ k₀ := by
  let b := Module.finBasis ℚ K
  refine ⟨.adjoin ℚ_[p] (Set.range fun i => io (b i)), IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map io.toRatAlgHom).tower_top), fun y => ?_⟩
  rw [← b.sum_repr y, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
theorem ev_mem {R S : Type} [CommRing R] [CommRing S] (T : Subring S) (f : R →+* S) (x : Fin n → S) (hx : ∀ i, x i ∈ T) (P : MvPolynomial (Fin n) R) (a : S)
    (h : ∀ m, a * f (P.coeff m) ∈ T) (β) : a * MvPowerSeries.coeff β (P.eval₂ (MvPowerSeries.C.comp f) fun i => .C (x i) + .X i) ∈ T := by
  rw [MvPolynomial.eval₂_eq', map_sum, Finset.mul_sum]
  refine sum_mem fun m _ => ?_
  rw [RingHom.comp_apply, MvPowerSeries.coeff_C_mul, ← mul_assoc, show (∏ i, (.C (x i) + .X i) ^ m i : MvPowerSeries (Fin n) S) =
    MvPowerSeries.map T.subtype (∏ i, (.C ⟨x i, hx i⟩ + .X i) ^ m i) by simp, MvPowerSeries.coeff_map]
  exact mul_mem (h m) (Subtype.prop _)
variable {m' h : ℕ → ℕ} (S : Spn c c.Q₀ m' h) {e : BoxSides c.b c.V}
theorem exists_points_over_with_reduction {C} (hP : c.HasPt C) (hM : NodeMovesStatement) (hD : DecompositionGroupKeepsClass) (r : ℕ → ℕ) (r0 : ∀ j, 0 < r j) : ∃ (π : c.Pt S.p) (t : _ → ∀ j, (c.X j).G), π.r = r ∧
    π.io = S.j.comp (algebraMap K ℂ) ∧ (∀ j f, π.φ j f = S.j (f.1 S.y₀)) ∧ ∀ i, π.Ovr S.j (S.s i).z (S.j ∘ Φ.y S.y₀) (t i) ∧
      ∀ j, (c.X j).r (t i j)⁻¹ = (S.γ i).map (PadicInt.toZModPow (c.ν j)) ∧ (c.X j).χ (t i j) = 1 := by
  have st := std_of c
  have M := ((hM _ _ _ l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1).2 _ S.j _ S.pt.2.1).2
  have G := fun i => M _ (S.pt.2.2 i).1 (S.pt.2.2 i).2.1
  choose s hs using fun i j => (hD _ _ _ l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 _ (c.X j) S.y₀).2 _ S.j _ _ (G i).1 (S.pt.2.2 i).1 (G i).2 (S.pt.2.2 i).2.2
  obtain ⟨k₀, fk, mk⟩ := ex_k (S.j.comp (algebraMap K ℂ))
  have nm : ∀ z : Φ.T, Φ.Good S.j z → ∀ f ∈ RegK Φ K, ‖S.j (f z)‖ ≤ 1 := fun z a f m => pt_norm st _ z a (isIntegral_algebraMap (x := (⟨f, m⟩ : RegK Φ K)))
  obtain ⟨π, io, hr, -, φ, -⟩ := (hP _ _ r (S.j.comp (at' Φ K S.y₀)) k₀ (S.j ∘ Φ.y S.y₀) r0 fk mk
    (fun i => mk ⟨_, c.Z_finite_nonempty_le.2.2 _ S.pt.1 (le_sup_right (α := IntermediateField ℚ ℂ) (IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)))⟩)
    (fun f => ⟨nm _ S.pt.2.1 _ f.2, fun y a => congrArg (fun f => S.j (f S.y₀)) a, fun y a => congrArg (fun f => S.j (f S.y₀)) a⟩) S.tame).2
    (fun j => S.j.comp ((Pi.evalRingHom _ S.y₀).comp (c.X j).S.subtype)) (.of_forall fun _ => rfl)
  refine ⟨π, fun i j => (s i j)⁻¹, hr, io, fun j f => by rw [φ]; rfl, fun i => ⟨⟨⟨nm _ (G i).1, .inl S.odd⟩, (S.pt.2.2 i).1, fun y => by rw [io]; rfl, .of_forall fun j f => ?_⟩,
    fun j => ⟨by rw [inv_inv, (hs i j).1], ?_⟩⟩⟩
  · rw [(hs i j).2.2, φ]; exact congrArg (fun f : (c.X j).S => S.j (f.1 S.y₀)) ((s i j).1.apply_symm_apply f).symm
  · have := map_mul (c.X j).χ (s i j)⁻¹ (s i j)
    rwa [inv_mul_cancel, map_one, (hs i j).2.1, mul_one, eq_comm] at this
variable {π : c.Pt S.p} {j : ℕ}
variable (π j) in
def cw (u : Ax) : MvPowerSeries (Fin n) ℂ_[S.p] := ∑ i, (π.io ((S.r i).d j))⁻¹ • ((S.r i).b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j)
theorem eventually_pow_mul_coeff_mem_integers (I : ∀ i, (S.r i).Int π.io) : ∀ᶠ j in c.UU, ∀ u β, (S.p : ℂ_[S.p]) ^ c.τ j ^ 2 * MvPowerSeries.coeff β (cw S π j u) ∈ PadicFieldIntegerSubring (π.o.k j) := by
  filter_upwards [eventually_all.2 I, π.ok] with j a o u β
  rw [cw, map_sum, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_assoc]
  refine ev_mem _ _ (fun i => π.φ j ((c.X j).y i)) (fun _ => o.2.1 _) _ _ (fun m => mem_admissible_iff.2 ?_) β
  rw [RingHom.comp_apply]
  refine ⟨mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (inv_mem ((π.o.fin j).2.2 _))) ((π.o.fin j).2.2 _), ?_⟩
  rw [mul_right_comm, norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ (a i u m) (norm_nonneg _)
theorem eventually_smul_series_eq_eval (i) : ∀ᶠ j in c.UU, ∀ u ∈ S.W i, π.io ((S.r i).d j) • cw S π j u = ((S.r i).b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j) := by
  filter_upwards [eventually_all.2 fun i => (S.int i).2, (S.r i).ok] with j a o u m
  rw [cw, Finset.sum_eq_single i (fun i' _ z => by rw [a i' u (Set.disjoint_left.1 (S.dj z.symm) m), MvPolynomial.eval₂_zero, _root_.smul_zero]) (fun z => (z (Finset.mem_univ _)).elim),
    smul_inv_smul₀ ((_root_.map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 o.1))]
theorem points_over_of_hasLoc (hL : π.HasLoc) (io : π.io = S.j.comp (algebraMap K ℂ)) (sd : Sid e c.Q₀) (R : Le' (c := c) 4 (c.sc 1 ·) (π.r ·)) :
    ∃ Λ : π.Loc, Λ.SidesAgreeExceptOrderOne e (fun _ => False) ∧ ∀ i, (S.r i).At Λ := by
  have s1 := (c.sc_top (i := 1) (by omega)).eventually_ge_atTop 1
  have le : ∀ j, c.sc 1 j ≤ c.Q₀ j := fun _ => Nat.div_le_self _ _
  obtain ⟨o, ho⟩ := exists_side_of_le_pow (c := c) (Fin n) (m := c.Q₀) (i := 1) ((s1.and c.num).mono fun j a => ⟨a.1.trans (le j), a.2.2.2.1.2.trans_eq (pow_one _).symm⟩)
  obtain ⟨a, ha⟩ := exists_side_of_le_pow (c := c) Ax (m := c.sc 1) (i := 1) ((s1.and c.num).mono fun j a => ⟨a.1, ((le j).trans a.2.2.2.1.2).trans_eq (pow_one _).symm⟩)
  have t : IsSmallAgainst c.UU (fun j => c.sc 1 j * (c.τ j ^ 2 + c.τ j ^ 0)) π.r := (((IsSmallAgainst.pow c.τ_top (show 2 < 4 by omega)).add (IsSmallAgainst.pow c.τ_top (show 0 < 4 by omega))).mul
    (s1.mono fun _ a => ⟨le_rfl, a⟩)).mono (.of_forall fun _ => le_rfl) (R.mono fun _ a => by beta_reduce at a; exact_mod_cast a)
  have G := c.good e (((c.τ_sc 3 (i := 1) (by omega)).lt.and sd).mono fun j a i => (a.1.le.trans (le j)).trans_eq (a.2 (.inl i)).symm)
  obtain ⟨ψ, q, Λ, hΛ⟩ := hL c.Gx (fun j => (c.eG j).toEmbedding) o a (cw S π) (c.τ · ^ 2) ⟨1, .of_forall fun j => by rw [one_mul, card_congr (c.eG j)]⟩
    (fun u => t.lim.congr' (ha.mono fun j a => by beta_reduce; rw [a u, pow_zero, Nat.cast_mul, Nat.cast_add_one, mul_comm])) (eventually_pow_mul_coeff_mem_integers S fun i => by rw [io]; exact (S.int i).1)
  refine ⟨Λ, ?_⟩
  subst hΛ
  exact ⟨⟨G, (ho.and (ha.and sd)).mono fun j b => ⟨fun u => (b.2.1 u).trans (b.2.2 (.inr u)).symm, fun i => (b.1 i).trans ((b.2.2 (.inl i)).symm.trans (if_neg id).symm)⟩⟩, fun i =>
    ⟨fun j => (c.eG j).surjective, fun v => tendsto_const_nhds.congr' (ho.mono fun j a => (div_eq_zero_iff.2 (.inl (sub_eq_zero.2 (congrArg Nat.cast (a v).symm)))).symm),
      (ho.and (eventually_smul_series_eq_eval S i)).mono fun j b => ⟨fun v => (b.1 v).le, b.2⟩⟩⟩
end DF
open DF
theorem points_over_of_components (hP : PtStmt) (hL : LocalDataExist₂) (hM : NodeMovesStatement) (hD : DecompositionGroupKeepsClass) : ExistsPointOverDiscCentre := fun k A dg 𝒮 𝒮₁ =>
  ((hP.choose_spec k A dg 𝒮 𝒮₁).and (hL k A dg 𝒮 𝒮₁)).mono fun _ ⟨hP, hL⟩ _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ _ _ e _ _ sd _ _ _ S r r0 R => by
  obtain ⟨π, t, rfl, io, φ, o⟩ := exists_points_over_with_reduction S (hP _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅) hM hD r r0
  obtain ⟨Λ, x, a⟩ := points_over_of_hasLoc S (hL _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ π e) io sd R
  exact ⟨π, Λ, t, rfl, φ, x, fun i => ⟨(o i).1, a i, .of_forall (o i).2⟩⟩

end TranscendenceDegreeOne.E
