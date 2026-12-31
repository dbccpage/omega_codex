import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
open Filter Topology
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G] {L L' : Lift p A ν} (h : L.Adapted S) (π : S.H S.v →ₜ* G) (χ : Chars G C)

include h in
theorem map_U (g : S.H S.v) : (IsJet.r (C := C)).mapMatrix (L.U g) = .diagonal fun i => S.ψ₀ (S.v, i) g := Matrix.ext (h.rep.red_eq g)

def liftMatrixRep : S.H S.v →ₜ* Matrix ν ν A where
  toFun g := L.U g
  map_one' := by
    have : IsUnit (L.U (1 : S.H S.v)) := by
      rw [Matrix.isUnit_iff_isUnit_det, CrystallineBlocks.isUnit_iff C, AlgHom.map_det, map_U h]; simp [Site.ψ₀]
    exact this.mul_eq_left.1 (h.rep.mul 1 1).symm
  map_mul' := h.rep.mul
  continuous_toFun := h.rep.cont

def rU : S.H S.v →ₜ* Matrix ν ν A := tws (χ.comp π) (liftMatrixRep h)

def wU : ContinuousWeilRep (S.K S.v) A ν := (rU h π χ).comp weilToGalois

theorem localTwistRep_apply (g) : rU h π χ g = (χ (π g) : C) • L.U g := rfl
theorem rU_galK_eq_wU (w) : rU h π χ (weilToGalois w) = wU h π χ w := rfl
theorem wU_apply_eq_smul (w i j) : wU h π χ w i j = (χ (π (weilToGalois w)) : C) • L.U (gal w.1) i j := rfl

theorem twist_recip (η : (S.K S.v)ˣ →ₜ* Aˣ) (w) : (twist η (onUnits π) χ (recip w) : A) = (χ (π (weilToGalois w)) : C) • (η (recip w) : A) := by
  rw [twist_apply, onUnits_recip, Algebra.smul_def, mul_comm]

include h in
theorem lo (j : ν) : IsPeriod (K := S.K S.v) (.of fun _ _ => Per.map (isHom_scalarMap p A) (L.l j))
    (ofChar (twist (S.δ (S.v, j)) (onUnits π) χ)) (ofChar (twist (onUnits (S.ψ (S.v, j))) (onUnits π) χ)) := fun w _ _ => by
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, ofChar_apply, twist_apply]
  rw [← Per.map_act, h.l_eq, Per.map_smul, cp_coe_eq_algebraMap, smul_smul, CrystallineBlocks.δ_apply (S.v, j), mul_right_comm]

theorem col (j : ν) : IsPeriod (K := S.K S.v) (.of fun i _ => L.X i j) (ofChar (twist (S.δ (S.v, j)) (onUnits π) χ)) (wU h π χ) := fun w i _ => by
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, ofChar_apply, twist_recip, wU_apply_eq_smul, Algebra.smul_def (_ : C) (_ : A),
    mul_smul, h.period, Finset.smul_sum]

theorem lo_eq (F : Frame (S.K S.v)) (j) : ∃ a : Aˣ, ∀ χ (s : Shift (S.gap (S.v, j)) _ _) x, (lo h π χ j).mul x = F.shift s (a.1 • x) := by
  obtain ⟨a, e⟩ := (F.eigen_iff (k := S.gap (S.v, j)) S.odd (L.l j)).1 (h.l_eq j)
  refine ⟨((left_ne_zero_of_smul (e ▸ h.l_ne j)).isUnit.map (cp p A)).unit, fun χ s x => ?_⟩
  have el (σ) : Per.map (isHom_scalarMap p A) (F.ell ℂ_[p] σ) = F.ell A σ := by
    rw [Frame.ell, Per.map_map, Frame.ell]; congr 2
    exact RingHom.ext (IsLin.cp (fun a => cp_coe_eq_algebraMap a) (isHom_scalarMap p A).cont)
  obtain ⟨c, m, rfl⟩ := Coh.exists_cls x
  rw [map_smul, Frame.shift, IsPeriod.mul_cls _ m, IsPeriod.mul_cls _ m, ← cls_smul _ ((F.isPeriod s).mem m)]
  congr 1; ext; simp [Matrix.mulVec, e, el]

structure Good : Prop where
  ne : ∀ j, χ (π (S.base S.v)) * S.ψ₀ (S.v, j) (S.base S.v) ≠ 1
  wt : ∀ j, IsUnit (wtPoly (twist (onUnits (S.ψ (S.v, j))) (onUnits π) χ) (S.gap (S.v, j)))

theorem base_ne {χ : S.X} (g : χ ∈ S.clean) (j) : χ (S.π S.v (S.base S.v)) * S.ψ₀ (S.v, j) (S.base S.v) ≠ 1 := fun e =>
  S.base_ne χ g (S.v, j) (by convert! IsOfFinOrder.one)

theorem good {χ : S.X} (g : χ ∈ S.gen) : Good (S.π S.v) χ := ⟨base_ne g.1, fun j => CrystallineBlocks.isUnit_wtPoly (b := (S.v, j)) (g.2 _).flat⟩

variable {π χ} {w c c' : ν → S.H S.v → A}

theorem isUnit_det (ne : ∀ j, χ (π (S.base S.v)) * S.ψ₀ (S.v, j) (S.base S.v) ≠ 1) : IsUnit (rU h π χ (S.base S.v) - 1).det := by
  rw [CrystallineBlocks.isUnit_iff C, AlgHom.map_det, map_sub, map_one, localTwistRep_apply, map_smul, map_U h, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
    Matrix.diagonal_sub, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (ne j)

theorem Good.bij (g : Good π χ) (j) : Function.Bijective (lo h π χ j).mul := by
  obtain ⟨F⟩ : Nonempty (Frame (S.K S.v)) := nonempty_frame _ S.odd
  obtain ⟨a, e⟩ := lo_eq h π F j
  rw [funext (e χ fun u => by rw [twist_apply, twist_apply, CrystallineBlocks.δ_apply (S.v, j), mul_right_comm])]
  exact (F.shift_bijective S.odd _ (g.wt j)).comp (MulAction.bijective a)

def Good.mu (g : Good π χ) (j : ν) : H (twist (onUnits (S.ψ (S.v, j))) (onUnits π) χ) →ₗ[A] Coh (wU h π χ) :=
  (col h π χ j).mul ∘ₗ (LinearEquiv.ofBijective _ (g.bij h j)).symm.toLinearMap

theorem Good.mu_lo (g : Good π χ) (j x) : g.mu h j ((lo h π χ j).mul x) = (col h π χ j).mul x :=
  congrArg (col h π χ j).mul ((LinearEquiv.ofBijective _ (g.bij h j)).symm_apply_apply x)

variable (π χ) in
theorem isGal (j : ν) : CrystallineBlocks.IsGal (twist (onUnits (S.ψ (S.v, j))) (onUnits π) χ) fun g => (χ (π g) : C) • (S.ψ (S.v, j) g : A) :=
  ⟨S.ψ (S.v, j) * .comp ⟨Units.map (algebraMap C A).toMonoidHom, Continuous.units_map _ (continuous_algebraMap C A)⟩ (χ.comp π),
    fun _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm, rfl⟩

theorem cls_sum {K : PField p} {ρ : ContinuousWeilRep K A ν} {c : ν → weil K → ν → Per p A} (h : ∀ j, c j ∈ Z1 ρ) : ∑ j, cls ρ (c j) = cls ρ (∑ j, c j) := by
  simp only [cls_eq (h _), cls_eq (sum_mem fun j _ => h j), ← map_sum]
  congr 1; ext1; simp

theorem cls_eq_ofGal {K : PField p} [FiniteDimensional ℚ_[p] K] {r : K.fixingSubgroup →ₜ* Matrix ν ν A} {ρ : ContinuousWeilRep K A ν} (h : ∀ w, r (weilToGalois w) = ρ w)
    {c z} (a : c ∈ Z1 ρ) (b : z ∈ cocycles r) :
    cls ρ c = ofGal ρ z ↔ ∃ t : ν → Per p A, ∀ g i, c g i = algebraMap A _ (z (weilToGalois g) i) + (∑ j, ρ g i j • g.1 • t j - t i) :=
  (cls_eq_iff a (gal_mem h b)).trans (exists_congr fun _ => (eq_comm.trans sub_eq_iff_eq_add').trans
    (funext_iff.trans (forall_congr' fun _ => funext_iff)))

variable (hw : ∀ j, w j ∈ coc (S.base S.v) fun g => (χ (π g) : C) • (S.ψ (S.v, j) g : A))
include hw

theorem maps_iff (g : Good π χ) (hc : (fun g i => c i g) ∈ cocycles (rU h π χ)) : L.Maps S (fun g => χ (π g)) w c ↔
    ofGal (wU h π χ) (fun g i => c i g) = ∑ j, g.mu h j (ofGal _ fun g _ => w j g) := by
  have a (j) {x} (m : x ∈ Z1 (ofChar (twist (S.δ (S.v, j)) (onUnits π) χ))) :
      (lo h π χ j).mul (cls _ x) = ofGal _ (fun g _ => w j g) ↔ ∃ s : Per p A, ∀ g,
      Per.map (isHom_scalarMap p A) (L.l j) * x g () = algebraMap A _ (w j (weilToGalois g)) + (((χ (π (weilToGalois g)) : C) • (S.ψ (S.v, j) (weilToGalois g) : A)) • g.1 • s - s) := by
    obtain ⟨r, e, -, k⟩ := (isGal π χ j).mat
    rw [(lo h π χ j).mul_cls m, cls_eq_ofGal e ((lo h π χ j).mem m) (k (hw j))]
    refine (Equiv.funUnique Unit _).exists_congr fun s => forall_congr' fun g => ?_
    simp only [Unique.forall_iff, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, ofChar_apply, twist_recip, onUnits_recip]; rfl
  have b {x : ν → weil (S.K S.v) → Unit → Per p A} (m : ∀ j, x j ∈ Z1 (ofChar (twist (S.δ (S.v, j)) (onUnits π) χ))) :
      ofGal (wU h π χ) (fun g i => c i g) = ∑ j, (col h π χ j).mul (cls _ (x j)) ↔ ∃ t : ν → Per p A, ∀ g i, ∑ j, L.X i j * x j g () =
        algebraMap A _ (c i (weilToGalois g)) + (∑ j, ((χ (π (weilToGalois g)) : C) • L.U (Blk.gal g.1) i j) • g.1 • t j - t i) := by
    have k (j) := (col h π χ j).mem (m j)
    simp only [IsPeriod.mul_cls _ (m _)]
    rw [cls_sum k, eq_comm, cls_eq_ofGal (rU_galK_eq_wU h π χ) (sum_mem fun j _ => k j) hc]
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton]; rfl
  have t (j g x u) : tw (ofChar (twist (S.δ (S.v, j)) (onUnits π) χ)) g x u = ((χ (π (weilToGalois g)) : C) • (S.δ (S.v, j) (recip g) : A)) • g.1 • x () := by
    rw [tw_apply, Fintype.sum_unique, ofChar_apply, twist_recip]
  constructor
  · rintro ⟨x, s, u, cont, e⟩
    have m (j) : (fun g _ => x g j) ∈ Z1 (ofChar (twist (S.δ (S.v, j)) (onUnits π) χ)) :=
      ⟨continuous_pi fun _ => (continuous_apply j).comp cont, fun g g' => funext fun _ => by rw [Pi.add_apply, t]; exact (e g j).1 g'⟩
    refine ((b m).2 ⟨u, fun g i => (e g i).2.2⟩).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← g.mu_lo, (a j (m j)).2 ⟨s j, fun g => (e g j).2.1⟩]
  intro e
  choose y hy using fun j => (g.bij h j).2 (ofGal _ fun g _ => w j g)
  choose x m ex using fun j => Coh.exists_cls (y j)
  obtain rfl := funext ex
  choose s hs using fun j => (a j (m j)).1 (hy j)
  obtain ⟨u, hu⟩ := (b m).1 (e.trans (Finset.sum_congr rfl fun j _ => by rw [← g.mu_lo, hy]))
  exact ⟨fun g j => x j g (), s, u, continuous_pi fun j => (continuous_apply _).comp (m j).1,
    fun g i => ⟨fun g' => (congrFun ((m i).2 g g') ()).trans (by rw [Pi.add_apply, t]), hs i g, hu g i⟩⟩

include h in
theorem Good.maps (g : Good π χ) : ∃! c : ν → S.H S.v → A, (∀ i, c i (S.base S.v) = 0) ∧ L.Maps S (fun g => χ (π g)) w c ∧
    (fun g i => c i g) ∈ cocycles fun g : S.H S.v => (χ (π g) : C) • L.U g := by
  obtain ⟨s, hs⟩ := exists_section (rU_galK_eq_wU h π χ) (isUnit_det h g.ne)
  replace hs := hs (∑ j, g.mu h j (ofGal _ fun g _ => w j g))
  generalize s _ = z at hs
  obtain ⟨a, b, e⟩ := (hs z).1 rfl
  refine ⟨fun i g => z g i, ⟨congrFun b, (maps_iff h hw g a).2 e, a⟩, fun c k => ?_⟩
  rw [(hs _).2 ⟨k.2.2, funext k.1, (maps_iff h hw g k.2.2).1 k.2.1⟩]

theorem row_eq {B : Type} [NormedCommRing B] [Algebra (Unr p) B] [Coef p B] {f : A →+* B} (hf : IsHom p f) (g : Good π χ)
    (hc : (fun g i => c i g) ∈ cocycles (rU h π χ)) (m : L.Maps S (fun g => χ (π g)) w c) {i} (b : c i (S.base S.v) = 0)
    (hX : ∀ j, Per.map hf (L.X i j) = if i = j then Per.map hf (Per.map (isHom_scalarMap p A) (L.l j)) else 0)
    (hU : ∀ (g : S.H S.v) j, f (L.U g i j) = if i = j then f (S.ψ (S.v, j) g) else 0) (t) : f (c i t) = f (w i t) := by
  obtain ⟨r, -, e, k⟩ := (isGal π χ i).mat
  replace e (g a b) : r g a b = algebraMap C A (χ (π g)) * S.ψ (S.v, i) g := by
    simpa [Matrix.mulVec, Algebra.smul_def] using congrFun (e g 1) a
  have c₁ := map_mem (r' := matrixRepBaseChange f hf.cont r) hf.cont (fun _ _ _ => rfl) (k (hw i))
  have c₂ : (fun g _ => f (c i g)) ∈ cocycles (matrixRepBaseChange f hf.cont r) := ⟨continuous_pi fun _ => hf.cont.comp ((continuous_apply i).comp hc.1),
    fun g g' => funext fun _ => by
      have := congr(f ($(hc.2 g g') i))
      simp only [Pi.add_apply, Matrix.mulVec, localTwistRep_apply, Matrix.smul_apply] at this
      simpa [Matrix.mulVec, dotProduct, Algebra.smul_def, hU, e] using this⟩
  have ga (w) : matrixRepBaseChange f hf.cont r (weilToGalois w) = (matrixRepBaseChange f hf.cont r).comp weilToGalois w := rfl
  refine congrFun₂ (eq_of_ofGal (b := S.base S.v) ga ?_ c₂ c₁ (by simp [b, (hw i).2.1]) ((cls_eq_iff (gal_mem ga c₂) (gal_mem ga c₁)).2 ?_)) t ()
  · simpa using ((CrystallineBlocks.isUnit_iff C (a := r (S.base S.v) () () - 1)).2 (by simpa [e, sub_eq_zero] using! g.ne i)).map f
  obtain ⟨x, s, u, -, m⟩ := m
  refine ⟨fun _ => Per.map hf (s i) - Per.map hf (u i), funext₂ fun g _ => ?_⟩
  have a := congrArg (Per.map hf) (m g i).2.1
  have b := congrArg (Per.map hf) (m g i).2.2
  have hU (j) : f (L.U (gal g.1) i j) = _ := hU (weilToGalois g) j
  simp only [map_add, map_sub, map_mul, map_sum, Per.map_smul, Per.map_act, Per.map_algebraMap, hX, Algebra.smul_def (_ : C) (_ : A), hU,
    ite_mul, mul_ite, ite_smul, zero_mul, mul_zero, zero_smul, Fintype.sum_ite_eq] at a b
  simp only [cob_apply, Pi.sub_apply, tw_apply, Fintype.sum_unique, ← ga, matrixRepBaseChange_apply, e, map_mul, smul_sub]
  linear_combination b - a

end ArtinSoluble.L.Crys.CrystallineNaturality
