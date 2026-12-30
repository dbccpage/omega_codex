import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitSurjectivity
noncomputable section
open NumberField MeasureTheory ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity
open ArtinGalois.AutomorphicAnalyticInputs (cpt)
namespace ArtinSoluble.X.Fr.SplitTestFunction
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {w : RamanujanSelberg.Pl k} {N : ℕ}

theorem mem_int (x : w.adicCompletion k) : ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers k := Valued.toNormedField.norm_le_one_iff

theorem unit_iff (x : w.adicCompletionIntegers k) : IsUnit x ↔ ‖x.1‖ = 1 := by
  refine isUnit_iff_exists_inv.trans ⟨fun ⟨y, e⟩ => ?_, fun h =>
    ⟨⟨x.1⁻¹, (mem_int _).1 (by rw [norm_inv, h, inv_one])⟩, Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)))⟩⟩
  have : ‖x.1‖ * ‖y.1‖ = 1 := by rw [← norm_mul, show x.1 * y.1 = 1 from congrArg Subtype.val e, norm_one]
  exact ((mem_int _).2 x.2).antisymm (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) ((mem_int _).2 y.2)))

theorem mem_maximalCompact_iff_norm {y : GL (Fin N) (w.adicCompletion k)} : y ∈ RamanujanSelberg.KO w N ↔ (∀ i j, ‖y.1 i j‖ ≤ 1) ∧ ‖y.1.det‖ = 1 := by
  have e (M : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k)) : IsUnit M ↔ ‖((w.adicCompletionIntegers k).subtype.mapMatrix M).det‖ = 1 := by
    rw [← RingHom.map_det, Matrix.isUnit_iff_isUnit_det]; exact unit_iff _
  refine ⟨?_, fun h => ⟨((e (.of fun i j => ⟨_, (mem_int _).1 (h.1 i j)⟩)).2 h.2).unit, Units.ext rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact ⟨fun i j => (mem_int _).2 (x.1 i j).2, (e _).1 x.isUnit⟩

theorem norm_eq_one {z : w.adicCompletion k} (ne : z ≠ 0) (lo : RamanujanSelberg.q w ^ (-N : ℤ) < ‖z‖ ^ N) (hi : ‖z‖ ^ N ≤ 1) : ‖z‖ = 1 := by
  have hv : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 ne
  obtain ⟨n, e⟩ : ∃ n : ℤ, ‖z‖ = RamanujanSelberg.q w ^ n :=
    ⟨(WithZero.unzero hv).toAdd, by rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv]; push_cast; rfl⟩
  have q : 1 < RamanujanSelberg.q w := Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  rw [e, ← zpow_natCast, ← zpow_mul] at lo hi
  rw [zpow_lt_zpow_iff_right₀ q] at lo; rw [zpow_le_one_iff_right₀ q] at hi
  rw [e, show n = 0 by nlinarith, zpow_zero]

variable {G : Glob F k} (Q : QS G) (t : Q.x.G N) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (c : ℂ)

def Shell : Prop := ∀ s : Matrix (Fin N) (Fin N) Q.x.K, (Q.x.q : ℝ) ^ (-N : ℤ) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * splitCentreMaximalCompactIndicator Q t s

theorem shell (h : ∀ y : Q.x.G N, (y ∈ RamanujanSelberg.KO Q.w N → Φ (t * y * t⁻¹).1 = c) ∧
    (Φ (t * y * t⁻¹).1 ≠ 0 → ∃ z : Q.x.Kˣ, ∃ x ∈ RamanujanSelberg.KO Q.w N, x.1 = z.1 • y.1)) : Shell Q t Φ c := fun s lo hi => by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det s).2 (norm_pos_iff.1 (lo.trans_le' (by positivity))).isUnit
  obtain ⟨y, rfl⟩ : ∃ y, t * y * t⁻¹ = u := (MulAut.conj t).surjective u
  rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj] at lo hi
  have e : (t⁻¹).1 * (t * y * t⁻¹).1 * t.1 = y.1 := congrArg Units.val (show t⁻¹ * (t * y * t⁻¹) * t = y by group)
  unfold splitCentreMaximalCompactIndicator
  split_ifs with m <;> rw [e] at m
  · obtain ⟨z, a, b⟩ := m
    rw [Matrix.det_smul, norm_mul, inv_pow, norm_inv, inv_mul_eq_one₀ (by simp), norm_pow, Fintype.card_fin] at b
    have z1 := norm_eq_one (w := Q.w) z.ne_zero (lo.trans_eq b.symm) (b.trans_le hi)
    rw [mul_one]
    exact (h y).1 (mem_maximalCompact_iff_norm.2 ⟨by simpa only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, z1, inv_one, one_mul] using a, by rw [← b, z1, one_pow]⟩)
  rw [mul_zero]; by_contra ne
  obtain ⟨z, x, hx, q⟩ := (h y).2 ne
  exact m ⟨z⁻¹, by rw [Units.val_inv_eq_inv_val, inv_inv, ← q]; exact mem_maximalCompact_iff_norm.1 hx⟩

theorem Shell.whittakerTransform_eq_mul_of_shell (h : Shell Q t Φ c) (pos : 0 < N) : Q.SplitWhittakerOfTestFunction Φ 1 1 = c * Q.SplitWhittakerOfTestFunction (splitCentreMaximalCompactIndicator Q t) 1 1 := by
  rw [QS.SplitWhittakerOfTestFunction, QS.SplitWhittakerOfTestFunction, ← integral_const_mul]
  refine congrArg _ (funext fun b => ?_)
  have : (Q.uT b).det = 1 := (Matrix.det_of_upperTriangular fun i j (l : j < i) => by simp [QS.uT, l.ne', l.not_gt]).trans (by simp [QS.uT])
  rw [← mul_assoc c, h]
  · exact (zpow_lt_one_of_neg₀ (Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm Q.w)) (by omega)).trans_eq (by simp [this])
  · simp [this]

theorem component_scalar_mul (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) : ∃ u : (w.adicCompletion k)ˣ, (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).1 = u.1 • (cpt w s).1 := by
  obtain ⟨f, e⟩ : ∃ f, cpt (N := N) w = Matrix.GeneralLinearGroup.map f := ⟨_, rfl⟩
  refine ⟨z.map f.toMonoidHom, Matrix.ext fun i j => ?_⟩
  rw [e]
  exact (congrArg f (show (RamanujanSelberg.blockScalarDiagonal N z * s).1 i j = z.1 * s.1 i j by simp [RamanujanSelberg.blockScalarDiagonal])).trans (f.map_mul _ _)
end SplitTestFunction

open scoped Classical in
open ArtinGalois.AutomorphicHeckeAnalysis.L12 ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces in
theorem splitWeightOfSurjectivity_holds : SplitWeightOfSurjectivity := by
  intro surj bv ex _ _ _ _ _ _ _ _ k _ _ k' L K _ _ hS T gc _ g n O _
  refine ⟨0, fun κ _ Tw hN S sy => ?_⟩
  obtain ⟨C, C0, bv⟩ := bv (2 * n)
  rcases isEmpty_or_nonempty (ArtinGalois.PW.Fam Tw) with e | ⟨⟨i₀⟩⟩
  · exact ⟨0, C, C0, e.elim⟩
  have ok : EOk S (E0 S, T0 S) := by rw [E0, T0, dif_pos sy.2, dif_pos sy.2]; exact sy.2.choose_spec
  obtain ⟨-, bar : g.bar (T0 S) = T0 S, -, diag, -, -, std⟩ := ok
  replace std i := std i 0 fun _ m => (Finset.notMem_empty _ m).elim
  suffices ∀ v : (ArtinGalois.PW.places k).V, v ∉ (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).S → ∀ h, ∃ a : ℂ, ∀ i (τ : ArtinGalois.PW.Mem Tw i),
      ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ wtS g v h ((DsW S i 0).Φs v h) τ = a * ρ by
    choose! a ha using this
    exact ⟨a, C, C0, fun i τ v m h => (ha v (Finset.mem_sdiff.1 m).2 h i τ).imp fun _ e => ⟨e.1, e.2.1, (dif_pos h).trans e.2.2⟩⟩
  intro v off h
  obtain ⟨hw, -, -, hψ⟩ := g.hs v h
  obtain ⟨a₀, κ, -, hκ, bv⟩ := bv _ k g.G (g.Qs v h) (cpt _ (T0 S)) (fun i j ne => congrArg (fun a : RamanujanSelberg.Ad k => a.2 (g.Qs v h).w) (diag ne)) (by
    rw [show (g.Qs v h).D.ψ = (g.Z (2 * n + 1)).ψl (g.Qs v h).w from DFunLike.ext _ _ fun y => by rw [hψ, ← g.hψ.1 (2 * n + 1)]; rfl]
    exact (std i₀).choose_spec.2 v off _ (by simp [hw]))
  refine ⟨κ⁻¹ * a₀, fun i τ => ?_⟩
  obtain ⟨f, -, f1, pure, -, un⟩ : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (E0 S) (T0 S) i 0 (DsW S i 0) := by
    have e : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (E0 S) (T0 S) i 0 D := (std i).imp fun _ => And.left
    rw [DsW, dif_pos e]; exact e.choose_spec
  obtain ⟨c, c0, -, un⟩ := un v off fun _ m => (Finset.notMem_empty _ m).elim
  have sh := SplitTestFunction.shell (g.Qs v h) (cpt _ (T0 S)) ((DsW S i 0).Φs v h) c fun y => by
    have := surj k g (2 * n + 1) v h
    rw [← hw] at this
    obtain ⟨s, hs, rfl⟩ := this y
    have := un s hs
    simp only [dif_pos h] at this
    rw [ArtinGalois.SliceCentralCharacter.GlobalChoices.act, show g.bar (T0 S)⁻¹ = (g.bar (T0 S))⁻¹ from rfl, bar, inv_inv, map_mul, map_mul, map_inv, ← hw] at this
    exact ⟨this.1, fun ne => let ⟨z, _, m, _⟩ := this.2 ne; (SplitTestFunction.component_scalar_mul _ z s).imp fun _ e => ⟨_, m, e⟩⟩
  have cκ : c * κ = 1 := by
    obtain ⟨_, E, -, -, -, e⟩ := pure.2.2.1 v h
    obtain ⟨p, -, -, e⟩ := (if_neg off).mp e
    replace e o : E.f o = 1 := (e o).1.trans (congrFun (f1 v fun _ m => (Finset.notMem_empty _ m).elim) _)
    have := E.prob
    rw [← hκ, ← sh.whittakerTransform_eq_mul_of_shell _ _ _ _ (Nat.succ_pos _), E.mean]; simp [e, E.one]
  replace bv φ σ (m : IsFormOfMember τ φ) := bv c _ c0 sh φ _ σ (m.snd.2.2.1 ⟨(g.Qs v h).w, by rw [hw]; exact fun m => off (Finset.mem_subtype.2 m)⟩)
  rw [← eq_inv_of_mul_eq_one_left cκ, wtS]
  split_ifs with e
  · obtain ⟨φ, σ, σ', m, l, d, b⟩ := e.choose_spec
    exact ((bv φ σ m l).2 σ' d).imp fun _ r => ⟨r.1, r.2.1, r.2.2.2 _ b⟩
  obtain ⟨φ, σ, m, l⟩ := ex k Tw n i τ (g.Qs v h).w hN
  obtain ⟨⟨σ', d⟩, r⟩ := bv φ σ m l
  exact (e ⟨_, φ, σ, σ', m, l, d, (r σ' d).choose_spec.2.2.1⟩).elim

end ArtinSoluble.X.Fr
