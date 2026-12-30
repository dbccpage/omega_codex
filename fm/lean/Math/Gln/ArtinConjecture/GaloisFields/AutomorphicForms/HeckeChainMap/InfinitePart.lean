import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DeRhamResolution
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeDifferential
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B)

def adelicInfinitePart : RamanujanSelberg.G D.K D.N →* GL (Fin D.N) (InfiniteAdeleRing D.K) :=
  Matrix.GeneralLinearGroup.map (RingHom.fst _ _)

theorem adelicInfinitePart_apply (x : RamanujanSelberg.G D.K D.N) (a b : Fin D.N) : (adelicInfinitePart D x).val a b = (x.val a b).1 := rfl
theorem finitePart_apply_eq_snd (x : RamanujanSelberg.G D.K D.N) (a b : Fin D.N) : (adelicFinitePart D x).val a b = (x.val a b).2 := rfl

theorem ext_parts {x y : RamanujanSelberg.G D.K D.N} (h1 : adelicInfinitePart D x = adelicInfinitePart D y) (h2 : adelicFinitePart D x = adelicFinitePart D y) : x = y := by
  apply Units.ext; refine Matrix.ext fun a b => ?_
  have e1 := congrArg (fun g : GL (Fin D.N) (InfiniteAdeleRing D.K) => g.val a b) h1
  have e2 := congrArg (fun g : FiniteAdelicGL₁₁ D => g.val a b) h2
  exact Prod.ext e1 e2

theorem isFinPartA_iff_infinitePart_finitePart (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) : IsFinPartA D u h ↔ adelicInfinitePart D h = 1 ∧ adelicFinitePart D h = u := by
  constructor
  · intro hh
    refine ⟨Units.ext (Matrix.ext fun a b => ?_), Units.ext (Matrix.ext fun a b => ?_)⟩
    · rw [adelicInfinitePart_apply, (hh a b).1]; rfl
    · rw [finitePart_apply_eq_snd, (hh a b).2]
  · rintro ⟨h1, h2⟩ a b
    have e1 := congrArg (fun g : GL (Fin D.N) (InfiniteAdeleRing D.K) => g.val a b) h1
    have e2 := congrArg (fun g : FiniteAdelicGL₁₁ D => g.val a b) h2
    refine ⟨?_, ?_⟩
    · rw [← adelicInfinitePart_apply]; exact e1.trans (by simp [Matrix.one_apply])
    · rw [← finitePart_apply_eq_snd]; exact e2

theorem finOne_iff (h : RamanujanSelberg.G D.K D.N) : (∀ a b, (h.val a b).2 = if a = b then 1 else 0) ↔ adelicFinitePart D h = 1 := by
  constructor
  · intro hh; apply Units.ext; refine Matrix.ext fun a b => ?_
    rw [finitePart_apply_eq_snd, hh a b]; simp [Matrix.one_apply]
  · intro h2 a b
    rw [← finitePart_apply_eq_snd]
    exact (congrArg (fun g : FiniteAdelicGL₁₁ D => g.val a b) h2).trans (by simp [Matrix.one_apply])

theorem mkG (P1 Q1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K))
    (P2 Q2 : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) (h1 : P1 * Q1 = 1) (h2 : P2 * Q2 = 1) :
    ∃ g : RamanujanSelberg.G D.K D.N, ∀ a b, (g.val a b).1 = P1 a b ∧ (g.val a b).2 = P2 a b := by
  let P : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K × FiniteAdeleRing (𝓞 D.K) D.K) :=
    Matrix.of fun a b => (P1 a b, P2 a b)
  let Q : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K × FiniteAdeleRing (𝓞 D.K) D.K) :=
    Matrix.of fun a b => (Q1 a b, Q2 a b)
  have e1 : (P * Q).map (RingHom.fst _ _) = P1 * Q1 := by rw [Matrix.map_mul]; rfl
  have e2 : (P * Q).map (RingHom.snd _ _) = P2 * Q2 := by rw [Matrix.map_mul]; rfl
  have hPQ : P * Q = 1 := by
    refine Matrix.ext fun a b => Prod.ext ?_ ?_
    · have := congrFun (congrFun e1 a) b
      rw [h1] at this
      exact this.trans (by simp [Matrix.one_apply, apply_ite])
    · have := congrFun (congrFun e2 a) b
      rw [h2] at this
      exact this.trans (by simp [Matrix.one_apply, apply_ite])
  let g0 : GL (Fin D.N) (InfiniteAdeleRing D.K × FiniteAdeleRing (𝓞 D.K) D.K) :=
    ⟨P, Q, hPQ, mul_eq_one_comm.mp hPQ⟩
  exact ⟨(g0 : RamanujanSelberg.G D.K D.N), fun a b => ⟨rfl, rfl⟩⟩

theorem isFinPartA_finiteAdelicLift (u : FiniteAdelicGL₁₁ D) : IsFinPartA D u (adelicOfFinitePart D u) := by
  apply Classical.epsilon_spec
  obtain ⟨g, hg⟩ := mkG D 1 1 u.val (u⁻¹).val (by simp) (by simp)
  exact ⟨g, fun a b => ⟨by rw [(hg a b).1, Matrix.one_apply], (hg a b).2⟩⟩

theorem adelicInfinitePart_finiteAdelicLift (u : FiniteAdelicGL₁₁ D) : adelicInfinitePart D (adelicOfFinitePart D u) = 1 := ((isFinPartA_iff_infinitePart_finitePart D u _).1 (isFinPartA_finiteAdelicLift D u)).1
theorem finitePart_finiteAdelicLift (u : FiniteAdelicGL₁₁ D) : adelicFinitePart D (adelicOfFinitePart D u) = u := ((isFinPartA_iff_infinitePart_finitePart D u _).1 (isFinPartA_finiteAdelicLift D u)).2

theorem comm_parts {g h : RamanujanSelberg.G D.K D.N} (hg : adelicFinitePart D g = 1) (hh : adelicInfinitePart D h = 1) : g * h = h * g :=
  ext_parts D (by simp only [map_mul, hh, mul_one, one_mul]) (by simp only [map_mul, hg, mul_one, one_mul])

theorem mapInf_one (ι : D.K →+* ℂ) {h : RamanujanSelberg.G D.K D.N} (hh : adelicInfinitePart D h = 1) :
    Matrix.GeneralLinearGroup.map ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp
      (RingHom.fst _ _))) h = 1 := by
  have e : ∀ a b, (h.val a b).1 = (1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) a b := fun a b => by
    rw [← adelicInfinitePart_apply, hh]; rfl
  apply Units.ext; refine Matrix.ext fun a b => ?_
  change (ext D ι) ((h.val a b).1 (InfinitePlace.mk ι)) = (1 : Matrix (Fin D.N) (Fin D.N) ℂ) a b
  rw [e a b]
  by_cases hab : a = b
  · subst hab; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; exact map_one (ext D ι)
  · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab]; exact map_zero (ext D ι)

theorem twistedCoord_mul_of_infinitePart_eq_one (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) (x h : RamanujanSelberg.G D.K D.N) (hh : adelicInfinitePart D h = 1) :
    twistedInfiniteCoordinate D j ι (x * h) = twistedInfiniteCoordinate D j ι x := by
  unfold twistedInfiniteCoordinate
  split_ifs
  · rw [map_mul, mapInf_one D ι hh, mul_one]
  · rw [map_mul, mapInf_one D ι hh, mul_one]

end ArtinGaloisProofs.CochainHeckeDifferential
