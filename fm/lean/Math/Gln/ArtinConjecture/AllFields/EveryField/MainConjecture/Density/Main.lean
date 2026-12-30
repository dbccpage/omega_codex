import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Model
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Classical
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Hensel
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Approximation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Span
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R]
  {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : Rep p n R} {Y : ParallelSolutionData M n R}
open DensityLemmas

theorem ParallelSolutionModel.Maps.wt {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] {z : A →ₐ[ℤ_[p]] B} {U : ParallelSolutionData M n A} {X s Y} (h : Maps U X s z Y) (u i) :
    Y.wt u i = z (U.wt u i) := by
  have m := (M.units u.1).mem u.2
  rw [ParallelSolutionData.wt, ParallelSolutionData.wt, h.c _ _ ⟨Place.I_le_D _ m.1, m.2⟩, map_mul, z.commutes]; rfl

theorem ParallelSolutionModel.map_frames {B : Type} [CommRing B] (h : Frames Y Z) (f : R →+* B) : Frames (Y.map f) (Z.map f) := by
  have tr {b} (h : b ∈ tri n R true) : b.map f ∈ tri n B true := fun i k o => by simp [h i k o]
  constructor <;> simp only [ParallelSolutionData.map, Rep.map, h.t, h.x, ← Matrix.transpose_map, ← Gal.map_orderMul]
  exacts [fun i g m => let ⟨b, a, e⟩ := h.up i g m; ⟨_, tr a, by rw [e, Gal.map_orderMul]⟩, fun i g m => tr (h.down i g m)]

theorem ParallelSolutionModel.Model.approx [PComplete p R] [Finite (ResidueField R)] {σ κ O : Type} [Fintype σ] [Fintype κ] {f} (𝔐 : Model Y (MvPowerSeries.X (σ := σ) (R := ℤ_[p])) f κ)
    [IsLocalHom f.toRingHom] [CommRing O] [IsCNL O] [IsDomain O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (z : R →ₐ[ℤ_[p]] O) [loc : IsLocalHom z]
    (hZ : IsRep D.E D.K.G S.set Z) (sl : Y.AtLim) (fr : Frames Y Z) (st : Stout D (Z.map z)) (t0 : ∀ j, z (Z.t j) ≠ 0) {u} (u0 : z u ≠ 0)
    (jac : ∀ i, ∃ d, Flag.Der f.toRingHom d ∧ d (𝔐.eq i) = u ∧ ∀ k ≠ i, d (𝔐.eq k) = 0) {e : ℕ} (zero : ∀ k, z (Y.cls (p ^ e) k) = 0)
    (indep : ∀ a : _ → O, (∀ d, Flag.Der z.toRingHom d → ∑ k, a k * d (Y.cls (p ^ e) k) = 0) → a = 0) :
    ∃ Z' : ℕ → Rep p n R, IsApprox S (Z.map z) M.lev fun m => (Z' m).map z := by
  obtain ⟨B, _, _, _, _, _, π, ι, su, inj, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℤ_[p] B) (_ : IsDomain B) (_ : CharZero B) (_ : Module.Finite ℤ_[p] B)
      (π : R →ₐ[ℤ_[p]] B) (ι : B →ₐ[ℤ_[p]] O), Function.Surjective π ∧ Function.Injective ι ∧ ι.comp π = z :=
    ⟨z.range, inferInstance, inferInstance, inferInstance, inferInstance, .of_injective z.range.val.toLinearMap Subtype.val_injective, z.rangeRestrict, z.range.val,
      z.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
  obtain ⟨_, _, _⟩ := Flag.of_finite (RingHom.Finite.of_surjective π.toRingHom su)
  have := pComplete (p := p) π.toRingHom
  have : IsLocalHom ι := ⟨su.forall.2 fun a u => (loc.1 a u).map π⟩
  have : IsLocalHom ι.toRingHom := ⟨this.1⟩
  have : IsLocalHom (π.comp f) := ⟨(RingHom.isLocalHom_comp π.toRingHom f.toRingHom).1⟩
  let cls (X : (ℕ → GQ) → Mat n (MvPowerSeries σ ℤ_[p])) := Sum.elim (fun a : M.U × Fin (n + 1) => 𝔐.U.wt a.1 a.2 ^ p ^ e - 1)
    fun a : M.Q × Fin (n + 1) => (diamondEquation 𝔐.U.t (p ^ e) (𝔐.U.η a.1) (X (M.φ a.1))).coeff a.2
  have fc : ∀ k, f (cls 𝔐.L k) = Y.cls (p ^ e) k := by
    rintro (a | a)
    · simp [cls, ParallelSolutionData.cls, 𝔐.maps.wt]
    simp only [cls, Sum.elim_inr]
    refine (Polynomial.coeff_map f.toRingHom _).symm.trans ?_
    rw [map_diamondEquation, ParallelSolutionData.cls, Sum.elim_inr, 𝔐.maps.t, 𝔐.maps.η, 𝔐.maps.x _ ((M.pair a.1).gen.le (.inr rfl)).2]; rfl
  obtain ⟨z, loc, sol, conv⟩ := hensel ι.toRingHom inj (π.comp f) (f := Sum.elim 𝔐.eq (cls 𝔐.L)) (f' := fun m => Sum.elim (𝔐.eq' m) (cls (𝔐.X m)))
    (Sum.rec 𝔐.conv (Sum.rec (fun _ _ => by simp [cls]) fun a i => (𝔐.lim (M.φ a.1) i).mono fun m h => Ideal.Quotient.eq.1 (by
      simp only [cls, Sum.elim_inr, ← Polynomial.coeff_map, map_diamondEquation, cong_iff.1 h])))
    (Sum.rec (fun k => by simp [𝔐.zero]) fun k => inj (by simpa [fc] using zero k)) fun a h => by
      simp only [Fintype.sum_sum_type (α₁ := κ), Sum.elim_inl, Sum.elim_inr] at h
      have r := congrFun (indep (fun k => a (.inr k)) fun d der => by simpa [𝔐.zero, fc] using h (d.comp f) fun x y => by simpa using der (f x) (f y))
      refine funext (Sum.rec (fun i => ?_) r)
      obtain ⟨d, der, rfl, off⟩ := jac i
      have := h (AddMonoidHom.comp (ι.comp π) d) fun x y => by simp [der x y]
      rw [Fintype.sum_eq_single i fun k n => by simp [off k n]] at this
      exact Or.resolve_right (by simpa [r] using this) u0
  obtain ⟨Y', hY⟩ := (((𝔐.stage e).and sol).mono fun m h => have : IsLocalHom (z m).toRingHom := ⟨(loc m).1⟩
    h.1 B (z m).toRingHom (fun k => h.2 (.inl k)) fun v => map_diamondEquation_eq_zero _ fun i => h.2 (.inr (.inr (v, i)))).choice
  obtain ⟨Z', h⟩ := exists_approx ι (hZ.map π.toRingHom) st (fun j (h : π _ = 0) => t0 j (by simp [h])) (map_sl π.toRingHom sl) (map_frames fr _) (Y' := Y') (e := e)
    ((hY.and sol).mono fun m h => ⟨h.1.1, fun u i => by simpa [cls, sub_eq_zero, Maps.wt (z := z m) h.1.2.1] using h.2 (.inr (.inl (u, i))), h.1.2.2⟩)
    (fun j e => (hY.and (conv (𝔐.U.t j) e)).mono fun m h => by beta_reduce; rw [h.1.2.1.t, ParallelSolutionData.map_t, 𝔐.maps.t]; exact h.2)
    (fun v i k e => (hY.and (conv (𝔐.U.j v i k) e)).mono fun m h => by beta_reduce; rw [h.1.2.1.j, ParallelSolutionData.map_j, 𝔐.maps.j]; exact h.2) fun s ms i k e => by
      filter_upwards [hY, conv (𝔐.L s i k) e, 𝔐.lim s e, stage_mem ms] with m h a b c
      have : IsLocalHom (z m).toRingHom := ⟨(loc m).1⟩
      simpa [h.2.1.x s c, 𝔐.maps.x s ms] using add_mem (map_cong (z m).toRingHom (b i k)) a
  choose s hs using su
  have e (m) : ((Z' m).map s).map (ι.comp π) = (Z' m).map ι := by ext <;> simp [hs]
  exact ⟨fun m => (Z' m).map s, by simp only [e]; exact h⟩

theorem Hyp.dense {A X} (h : Hyp S A X 𝔭 P Z) (l1 : S.L1) (dict : IsMarkingDictionary P Y) (fr : Frames Y Z) (sp : Y.Spans) (int : Y.Integral) {𝔵 : Ideal R} [𝔵.IsPrime] (sum : IsSum Y 𝔵)
    (r : R) (r0 : r ≠ 0) : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : IsCNL O) (_ : Algebra ℤ_[p] O)
    (z : R →ₐ[ℤ_[p]] O), IsLocalHom z ∧ z r ≠ 0 ∧ ∃ (Q' : _) (Z' : ℕ → Rep p n R), IsApprox S (Z.map z) Q' fun m => (Z' m).map z := by
  obtain ⟨_, _, _, _, -, t0⟩ := h.ring
  obtain ⟨sha, x, y, b, c₁, c₂, gen, eig⟩ := exists_gens h.level l1 M
  obtain ⟨a, small, H⟩ := ParallelSolutionModel.exists_model h dict sha gen eig
  obtain ⟨f, _, hf⟩ := exists_local_eval p a small
  obtain ⟨𝔐⟩ := H _ MvPowerSeries.X f X_mem hf
  obtain ⟨d, y, dim, rank⟩ := 𝔐.rank
  obtain ⟨le, jac⟩ := ParallelSolutionModel.jacobian f _ rank
  rw [Fintype.card_sum (β := Fin d), Fintype.card_fin] at le jac
  have count := ParallelSolutionModel.count (n := n) c₁ c₂
  obtain ⟨rfl, cl⟩ := exists_classical dict.sl sp int sum dim (Nat.le_of_add_le_add_left (count.trans le))
  obtain ⟨u, u0, jac⟩ := jac count
  obtain ⟨v, v0, st⟩ := h.stout
  obtain ⟨O', _, _, _, _, _, _, _, z, e, loc, ne, zero, indep⟩ := cl (r * u * v * ∏ j, Z.t j) (by simp [r0, u0, v0, Finset.prod_eq_zero_iff, h.t, t0])
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff] at ne
  exact ⟨O', _, ‹_›, ‹_›, ‹_›, ‹_›, z, loc, ne.1.1.1, _, 𝔐.approx z h.isRep dict.sl fr (st O' z ne.1.2) ne.2 ne.1.1.2
    (fun i => (jac (.inl i)).imp fun d h => ⟨h.1, h.2.1, fun k n => h.2.2 (.inl k) (Sum.inl_injective.ne n)⟩) zero indep⟩

end ArtinAllFields.EF.MC.ParallelDensity
