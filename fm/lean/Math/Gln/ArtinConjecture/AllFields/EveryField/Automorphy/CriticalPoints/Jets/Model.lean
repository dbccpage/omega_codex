import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.DiagonalConjugation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.Finiteness
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalGroup
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {O C : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [Algebra O C] {n : ℕ} {E 𝒦 : PField p}
  {z : PlainUniversalRingEmpty O D n →ₐ[O] C} (M : Model S z)

theorem t_eq : M.P.t = M.s ^ 2 := (funext M.sq).symm
theorem mul_eq : M.P.mul 0 = triangularAlgebraMul (M.s ^ 2) := by rw [Pl.mul, dmul_zero_exp_eq_omul, t_eq]

theorem res_sym {R : Type} [CommRing R] (s : Fin n → R) {y : Mat n R} (h : EveryFieldAutomorphy.IsResiduallyTrivial y) : EveryFieldAutomorphy.IsResiduallyTrivial (symLinearMap₃ s y) := fun i k => by
  rw [← symLinearMap_one s, ← map_sub]; exact mul_mem_nonunits_right (h i k)

theorem lift_sym {G : Type} [Group G] [TopologicalSpace G] {y : G → Mat n (IntegerSubring₂ M.E)} (mul : ∀ g h, y (g * h) = M.P.mul 0 (y g) (y h))
    (c : ∀ i k, IsCont (IntegerSubring₂ M.E) (y · i k)) (r : ∀ g, EveryFieldAutomorphy.IsResiduallyTrivial (y g)) : EveryFieldAutomorphy.IsLift fun g => symLinearMap₃ M.s (y g) :=
  ⟨fun _ _ => by rw [mul, mul_eq, symLinearMap_mul], (EveryFieldAutomorphy.DomainFamilyAlgebra.isCont_mat.2 c).map _, fun g => res_sym _ (r g)⟩

theorem lift_r {H : Subgroup (𝔾 p)} (l : H ≤ D.k.toSubgroup) : EveryFieldAutomorphy.IsLift fun g : H => symLinearMap₃ M.s (M.P.r g) :=
  lift_sym M (fun g h => by rw [Subgroup.coe_mul, M.isPlainSolution₂.mul _ (l g.2).1 _ (l h.2).1, star_of_mem (l g.2).2])
    (fun i k => (M.isPlainSolution₂.cont i k).comp (f := fun g : H => ⟨g, (l g.2).1⟩) (by fun_prop)) fun g i k => M.small (.inr (.inr (g, i, k)))

theorem isSol : EveryFieldAutomorphy.IsSol S (toLast M.s M.P.toSol) := by
  have h := M.isPlainSolution₂
  have x : (toLast M.s M.P.toSol).x = fun g => symLinearMap₃ M.s (M.P.r g.1) := funext fun g => congrArg (sym M.s) (h.x g)
  refine ⟨x ▸ lift_r M D.K_le_k, fun v => lift_sym M (y := fun g => (M.P.c v g).y) (h.c_mul v) (h.c_cont v) fun g i k => M.small (.inl (.loc (.c v g (.y i k)))),
    fun g m => by simp only [x, h.unr g m, symLinearMap_one], fun v => ?_, fun v i => M.small (.inl (.η v i)), h.η_zero,
    fun v => res_sym M.s (y := (M.P.j v).y) fun i k => M.small (.inl (.j v (.y i k))), fun v g => ?_⟩
  · simp only [x, h.chart v, mul_eq, map_add, map_sum, LinearMap.map_smul, symLinearMap_iterate, map_sub, symLinearMap_one]; rfl
  · have := congrArg (symLinearMap₃ M.s) (h.frame v g)
    rw [mul_eq, symLinearMap_mul, symLinearMap_mul] at this
    rw [x]; exact this

theorem sol_x (g) : M.sol.x g = symLinearMap₃ (fun j => (M.s j).1) ((M.P.r g).map Subtype.val) :=
  .trans (congrArg (fun a => (sym M.s a).map _) (M.isPlainSolution₂.x g)) (symLinearMap_map M.s (M.P.r g) (IntegerSubring₂ M.E).subtype)

theorem isParPt {u} (ne : z u ≠ 0) (sp : ∀ y, u • y ∈ Submodule.span (PlainUniversalRingEmpty O D n) (.range fun g : D.Γ => (uP O D Empty n).r g))
    (sep : ∀ v ∈ S.primes, ¬ Wild v → (((uP O D Empty n).charpoly 0 (frob v)).map z.toRingHom).Separable) : EveryFieldAutomorphy.IsParPt D S M.sol := by
  have h := M.isPlainSolution₂
  have un (j) : IsUnit (M.s j).1 := Ne.isUnit (by simpa using M.ne j)
  have r (g) : ((uP O D Empty n).r g).map z.toRingHom = ((M.P.r g).map Subtype.val).map (algebraMap _ C) := congrArg (·.r g) M.eq
  refine ⟨⟨M.E, _, fun g => symLinearMap₃ M.s (M.P.r g), M.fd, isSol M, rfl, fun g => (congrArg (sym M.s) (h.x g)).symm, lift_r M le_rfl, fun g m => ?_⟩, ?_, fun v m w => ?_⟩
  · dsimp only
    rw [symLinearMap_transpose, ← symLinearMap_mul, ← mul_eq, mul_assoc, h.mul _ D.c_mem _ (mul_mem m.1 D.c_mem), h.mul _ m.1 _ D.c_mem, h.junk _ (.inr (.inr rfl))]
    simp only [Pl.mul, isAssociativeExponents_zero.star_one, isAssociativeExponents_zero.one_mul, isAssociativeExponents_zero.mul_one]
    rw [isAssociativeExponents_zero.comm (isAssociativeExponents_zero.mul_star (fun e => D.c_notMem ⟨D.c_mem, e⟩) (h.unit_r isAssociativeExponents_zero g)), symLinearMap_one]
  · obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one (PadicAlgCl p) (one_ne_zero' C)
    have k (c a) : l (c * algebraMap _ C a) = l c * a := by rw [mul_comm, ← Algebra.smul_def, map_smul]; exact mul_comm ..
    refine Submodule.eq_top_iff'.2 ((symLinearMap_bijective un).2.forall.2 fun y => ?_)
    obtain ⟨c, q⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.eq_top_iff'.1
      (TwistedMatrixFreeness.spans_field (RingHom.ker_isPrime z) ⟨u, ne, fun y _ => Submodule.mem_sup_left (sp y)⟩ z.toRingHom fun _ => id) (y.map (algebraMap _ C)))
    obtain rfl : ∑ g ∈ c.support, l (c g) • (M.P.r g).map Subtype.val = y := Matrix.ext fun i j => by
      have := congrArg l ((congrFun₂ q i j).trans (one_mul _).symm)
      simp only [r] at this
      simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum, k] at this ⊢
      rw [this, e, one_mul]
    simp only [map_sum, map_smul]
    exact sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g, D.Γ_le_K g.2⟩, g.2, sol_x M _⟩)
  · obtain ⟨d, e⟩ := exists_diag un
    have := sep v m w
    rw [Pl.charpoly, TwistedMatrixFreeness.map_charpoly, r] at this
    rw [sol_x, ← charpoly_diagonal_conj _ d, ← e, ← Polynomial.separable_map (algebraMap _ C), ← Matrix.charpoly_map, map_toMat]
    refine (congrArg₂ (fun t y => (toMat t y).charpoly.Separable) (funext fun j => ?_) (by ext; simp [scale])).mp this
    exact (congrArg (·.t j) M.eq).trans (congrArg (fun a : IntegerSubring₂ M.E => algebraMap _ C a.1) (M.sq j).symm)

theorem side_link (v : WildPrime D.K) (g : Dec v.1) (h : Dec (base D v).1) (e : g.1.1 * carry D v = carry D v * h.1.1) : EveryFieldAutomorphy.side (M.sol.c v) g = EveryFieldAutomorphy.side (M.sol.c _) h := by
  have s := M.isPlainSolution₂
  have l (g) := (s.link v (Lo.carry_spec v).1 g _ (Lo.pull_iff.1 rfl)).1
  obtain rfl := Lo.pull_iff.2 e
  rw [EveryFieldAutomorphy.side, EveryFieldAutomorphy.side, if_pos (Lo.up_base v)]
  simp only [Model.sol, EveryFieldAutomorphy.Sol.map_c, toLast, comp_apply, sym_eq, l]
  split_ifs with u
  · rw [star_of_mem ((Lo.carry_E v).2 u)]
  · rw [isAssociativeExponents_zero.star_eq (z := (M.P.c _ (Lo.pull v g)).yᵀ) (mt (Lo.carry_E v).1 u), ← symLinearMap_transpose]; rfl
    rw [← isAssociativeExponents_zero.transpose, ← s.c_mul, map_inv, mul_inv_cancel, s.c_one, Matrix.transpose_one]

theorem z_δ (v g i) : z ((uP O D Empty n).δ v g i) = algebraMap _ C (M.P.δ v g i).1 := congrArg (·.δ v g i) M.eq
theorem z_c (v g i k) : z (((uP O D Empty n).c v g).y i k) = algebraMap _ C ((M.P.c v g).y i k).1 := congrArg (fun P => (P.c v g).y i k) M.eq

variable (fl : (RankInduction₂.blk D 0).ideal O (uP O D Empty n).toLoc ≤ RingHom.ker z) (hC : Bounded O C)
include fl
theorem eqn {r} (h : (RankInduction₂.blk D 0).Eqn O (uP O D Empty n).toLoc r) : z r = 0 := fl (Ideal.subset_span h)

theorem sol_diag (v g i) : M.sol.c v g i i = M.P.δ v g i := by
  have := eqn fl (.chr v g i)
  rw [map_sub, sub_eq_zero, z_δ M, z_c M] at this
  exact (congrArg Subtype.val (symLinearMap_diag M.s (M.P.c v g).y i)).trans ((algebraMap _ C).injective this)

include hC
theorem isTriQ (av : (uP O D Empty n).Avoids O 1 (RingHom.ker z)) (v) : EveryFieldAutomorphy.IsTriQ (M.sol.c v) := by
  refine ⟨⟨fun g i k o => ?_, fun g t i => by rw [sol_diag M fl, M.isPlainSolution₂.δ_tors v g i t]; rfl⟩, ?_, fun i k ne => (av v ne).imp fun g => mt fun e => ?_⟩
  · exact mul_eq_zero_of_right (symmetrizingWeight M.s i k).1 ((map_eq_zero _).1 ((z_c M ..).symm.trans (eqn fl (.tri v g i k o))))
  · have := M.fd
    exact EveryFieldAutomorphy.IsLift.pt (E := M.E) (B := { R := IntegerSubring₂ M.E, loc := ⟨fun _ => id⟩ }) ((isSol M).comp v) ⟨(IntegerSubring₂ M.E).subtype, fun _ => rfl, (·.2.2), fun _ => EveryFieldAutomorphy.IntegerSubring₂.not_isUnit.1⟩
  · rw [sol_diag M fl, sol_diag M fl] at e
    rw [RingHom.mem_ker, map_sub, map_mul, z_δ M, z_δ M, e, FlaggedLoci.map_epow, epow_eq hC, zpow_one, map_mul, sub_self]

theorem sol_wt (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) (h) (e : (RankInduction₂.blk D 0).wt v i = some h) (m : g.1.1 ∈ v.1.place.I) : M.sol.c v g i i = EveryFieldAutomorphy.toQ (D.K.ε g.1) ^ h := by
  have := eqn fl (.wt v g i h e m)
  rw [map_sub, sub_eq_zero, z_δ M, FlaggedLoci.map_epow, epow_eq hC] at this
  exact (sol_diag M fl ..).trans ((algebraMap _ C).injective this)

omit hC fl in
theorem blk_wt (v : InV D) (i : Fin D.N) : (RankInduction₂.blk D 0).wt v i = some (if up v.1.1 then D.h i else -D.h i) :=
  Lo.blk_wt.2 ⟨⟨v.2, Nat.zero_le _, i.2.trans_eq (zero_add _).symm⟩, by split <;> simp [Const.h]⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
