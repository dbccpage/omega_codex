import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Lift
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

private instance compactSpace_profiniteMatrix : CompactSpace M2 := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ProfiniteIntegerRing₂))

private def AffineValueSet : Set M3 :=
  {A | ∃ (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂), IsUnit g ∧ IsIdentityModTwo g ∧ A = aff g (2 • t)}

private theorem continuous_affine_two_smul : Continuous fun q : M2 × M2 × M2 × (Fin 2 → ProfiniteIntegerRing₂) => aff q.1 (2 • q.2.2.2) := by
  unfold aff
  refine Continuous.matrix_fromBlocks continuous_fst continuous_const ?_ continuous_const
  change Continuous fun q : M2 × M2 × M2 × (Fin 2 → ProfiniteIntegerRing₂) => (fun (_ : Unit) => 2 • q.2.2.2)
  exact continuous_pi fun _ => (continuous_const_smul 2).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

private theorem isClosed_affineValueSet : IsClosed AffineValueSet := by
  let T : Set (M2 × M2 × M2 × (Fin 2 → ProfiniteIntegerRing₂)) :=
    {q | q.1 * q.2.1 = 1} ∩ ⋂ i, ⋂ j, {q | q.1 i j - (1 : M2) i j = 2 * q.2.2.1 i j}
  have hT : IsClosed T := by
    refine IsClosed.inter (isClosed_eq (continuous_fst.mul (continuous_fst.comp continuous_snd)) continuous_const) ?_
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · exact (continuous_fst.matrix_elem i j).sub continuous_const
    · exact continuous_const.mul ((continuous_fst.comp (continuous_snd.comp continuous_snd)).matrix_elem i j)
  have hS : AffineValueSet = (fun q : M2 × M2 × M2 × (Fin 2 → ProfiniteIntegerRing₂) => aff q.1 (2 • q.2.2.2)) '' T := by
    ext A
    constructor
    · rintro ⟨g, t, hu, hm, rfl⟩
      obtain ⟨h, hh⟩ := hu.exists_right_inv
      choose c hc using hm
      exact ⟨(g, h, Matrix.of c, t), ⟨hh, Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j => hc i j⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨q.1, q.2.2.2, ⟨⟨q.1, q.2.1, h1, mul_eq_one_comm.mp h1⟩, rfl⟩,
        fun i j => ⟨_, Set.mem_iInter.1 (Set.mem_iInter.1 h2 i) j⟩, rfl⟩
  rw [hS]
  exact (hT.isCompact.image continuous_affine_two_smul).isClosed

private theorem isIdentityModTwo_smul_of_gammaTwo (g : SL(2, ℤ)) (hg : G2 g) (s : ℤˣ) :
    IsIdentityModTwo ((s : ℤ) • g.1.map (Int.cast : ℤ → ProfiniteIntegerRing₂)) := by
  intro a b
  have hz : (2 : ℤ) ∣ (s : ℤ) * g.1 a b - (1 : Matrix (Fin 2) (Fin 2) ℤ) a b := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using hg a b
    · have h : (((-1 : ℤˣ) : ℤ)) * g.1 a b - (1 : Matrix (Fin 2) (Fin 2) ℤ) a b =
          -(g.1 a b - (1 : Matrix (Fin 2) (Fin 2) ℤ) a b) - 2 * (1 : Matrix (Fin 2) (Fin 2) ℤ) a b := by
        push_cast; ring
      rw [h]
      exact (dvd_neg.2 (hg a b)).sub (dvd_mul_right 2 _)
  have := (Int.castRingHom ProfiniteIntegerRing₂).map_dvd hz
  have e1 : ((1 : M2) a b) = Int.castRingHom ProfiniteIntegerRing₂ ((1 : Matrix (Fin 2) (Fin 2) ℤ) a b) := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [Matrix.smul_apply, Matrix.map_apply, e1]
  simpa [zsmul_eq_mul] using this

private theorem isUnit_smul_map_intCast (g : SL(2, ℤ)) (s : ℤˣ) :
    IsUnit ((s : ℤ) • g.1.map (Int.cast : ℤ → ProfiniteIntegerRing₂)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h1 : ((s : ℤ) • g.1.map (Int.cast : ℤ → ProfiniteIntegerRing₂)) = (Int.castRingHom ProfiniteIntegerRing₂).mapMatrix ((s : ℤ) • g.1) := by
    refine Matrix.ext fun a b => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, zsmul_eq_mul, eq_intCast, Int.cast_mul]
  rw [h1, ← RingHom.map_det, Matrix.det_smul, g.2]
  refine (IsUnit.map _ ?_)
  simp

private theorem monodromy_cls_mem_affineValueSet (e : El) (K : Type) [Finite K] (x : X K) (i : K)
    (l : Path (e.Wm K x) (e.Wm K x)) : e.om x i (cls l) ∈ AffineValueSet := by
  obtain ⟨y, p, hy, hp⟩ := exists_lift_loop_valueMap e K x l
  obtain ⟨g, s, t, hd⟩ := (e.cov.fib K x y).1 hy.symm
  rw [← hp, El.w, e.auxiliaryActionDatum K x y p g s t i hd]
  refine ⟨(s i : ℤ) • g.1.map Int.cast, fun k => ((t i k : ℤ) : ProfiniteIntegerRing₂), isUnit_smul_map_intCast g (s i),
    isIdentityModTwo_smul_of_gammaTwo g hd.1 (s i), ?_⟩
  congr 1
  funext k
  simp [nsmul_eq_mul]

theorem exists_monodromy_eq_affine (e : El) (K : Type) [Finite K] (x : X K) (i : K) : ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x),
    ∃ (g : M2) (t : Fin 2 → ProfiniteIntegerRing₂), IsUnit g ∧ IsIdentityModTwo g ∧ e.om x i y = aff g (2 • t) := by
  have hcl : IsClosed (P (e.Wm K x) (e.Wm K x) ∩ e.om x i ⁻¹' AffineValueSet) :=
    ((e.omega_compatibility K x i).1.mono fun y hy => mem_Pi.2 hy).preimage_isClosed_of_isClosed
      (P.closed _ _) isClosed_affineValueSet
  intro y hy
  exact (P.ind hcl (fun l => ⟨cls_mem l, monodromy_cls_mem_affineValueSet e K x i l⟩) (mem_Pi.1 hy)).2

end PadicSections.GrothendieckTeichmullerTheory.R
