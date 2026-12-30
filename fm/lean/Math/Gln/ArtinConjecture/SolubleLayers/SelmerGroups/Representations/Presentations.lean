import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity

open Matrix

namespace ArtinSoluble

variable {A R R' G Ω I ι m n m' n' : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Fintype n] [Fintype n']
  {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

theorem map_matVec (f : M →ₗ[R] M') (D : Matrix m n R) (x : n → M) (i : m) : f (mvec D x i) = mvec D (fun j => f (x j)) i := by
  simp [mvec]

theorem matVec_map_algebraMap [Algebra R R'] [Module R' M] [IsScalarTower R R' M] (D : Matrix m n R) (x : n → M) :
    mvec (D.map (algebraMap R R')) x = mvec D x := by
  ext; simp [mvec]

abbrev RowCoker (D : Matrix m n R) : Type := (n → R) ⧸ Submodule.span R (Set.range D.row)

namespace RowCoker

variable [DecidableEq n] (D : Matrix m n R)

def gen (j : n) : RowCoker D := Submodule.mkQ _ (Pi.single j 1)

theorem matVec_gen (u : Matrix ι n R) (i : ι) : mvec u (gen D) i = Submodule.mkQ _ (u i) := by
  refine (map_matVec (Submodule.mkQ _) u (fun j => Pi.single j 1) i).symm.trans (congrArg _ ?_)
  ext; simp [mvec, Pi.single_apply]

theorem rel : mvec D (gen D) = 0 := by
  ext i
  exact (matVec_gen D D i).trans ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩))

variable (M) in
theorem bijOn : Set.BijOn (fun (f : RowCoker D →ₗ[R] M) j => f (gen D j)) Set.univ {x | mvec D x = 0} := by
  refine ⟨fun f _ => funext fun i => ?_, fun f _ g _ h => ?_, fun x hx => ?_⟩
  · rw [← map_matVec, rel]; simp
  · ext j; exact congrFun h j
  · refine ⟨Submodule.liftQ _ (Fintype.linearCombination R x) (Submodule.span_le.2 ?_), trivial, by ext; simp [gen]⟩
    rintro _ ⟨i, rfl⟩
    exact congrFun hx i

theorem fitt_eq (D : Matrix n n R) : fitt R (RowCoker D) = Ideal.span {D.det} := by
  rw [← D.det_transpose, ← fitt_coker_matrix]
  exact fitt_congr (Submodule.quotEquivOfEq _ _ (Matrix.range_mulVecLin Dᵀ).symm)

end RowCoker

namespace Presents

variable {F : Families A R I ι} {D : Matrix m n R} {u : I → Matrix ι n R}

theorem reindex (P : Presents F D u) (e : m' ≃ m) (f : n' ≃ n) :
    Presents F (D.submatrix e f) fun t => (u t).submatrix id f := by
  intro M _ _ _ _
  have k : ∀ {a b : Type} (C : Matrix a n R) (e : b → a) (x : n' → M),
      mvec (C.submatrix e f) x = mvec C (f.arrowCongr (.refl M) x) ∘ e := fun C e x => by
    ext i; simp [mvec, ← f.sum_comp]
  simp only [k]
  refine (P M).comp ((f.arrowCongr (.refl M)).bijOn fun x => ?_)
  exact (e.surjective.injective_comp_right.eq_iff' rfl).symm

theorem represents (P : Presents F D u) (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] :
    Set.BijOn (fun (f : RowCoker D →ₗ[R] M) t i => f (Submodule.mkQ _ (u t i))) Set.univ (F M) := by
  classical
  refine ((P M).comp (RowCoker.bijOn M D)).congr fun f _ => ?_
  ext t i
  simp only [Function.comp, ← map_matVec, RowCoker.matVec_gen]

theorem univ_mem (P : Presents F D u) : (fun t i => (Submodule.mkQ _ (u t i) : RowCoker D)) ∈ F (RowCoker D) :=
  (P.represents (RowCoker D)).mapsTo (x := .id) trivial

theorem span_univ (P : Presents F D u) :
    Submodule.span R {y : RowCoker D | ∃ t i, Submodule.mkQ _ (u t i) = y} = ⊤ := by
  set N := Submodule.span R {y : RowCoker D | ∃ t i, Submodule.mkQ _ (u t i) = y}
  have : N.mkQ = 0 := (P.represents (RowCoker D ⧸ N)).injOn trivial trivial <| funext₂ fun t i =>
    (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨t, i, rfl⟩)
  rw [← N.ker_mkQ, this, LinearMap.ker_zero]

noncomputable def equiv (P : Presents F D u) (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] :
    LinearMap.ker (matVecLin M D) ≃ₗ[R] F M :=
  .ofBijective ((LinearMap.pi fun t => matVecLin M (u t)).restrict fun _ h => (P M).mapsTo h) (P M).bijective

theorem map [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] (P : Presents F D u) {F' : Families A R' I ι}
    (h : ∀ (M : Type) [AddCommGroup M] [Module R' M] [Module R M] [Module A M] [IsScalarTower A R M]
      [IsScalarTower A R' M] [IsScalarTower R R' M] b, b ∈ F' M ↔ b ∈ F M) :
    Presents F' (D.map (algebraMap R R')) fun t => (u t).map (algebraMap R R') := by
  intro M _ _ _ _
  let _ := Module.compHom M (algebraMap R R')
  have : IsScalarTower R R' M := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A R M := .to₁₂₄ A R R' M
  simpa only [matVec_map_algebraMap, show (F' M : Set (I → ι → M)) = F M from Set.ext (h M)] using P M

end Presents

variable [Group G] [TopologicalSpace G] [MulAction G Ω] [Fintype ι] [DecidableEq ι] {ρ : MatRep G ι R} {J : Set G} {Z : Set Ω}

section Base

variable [Algebra R R'] [Module R' M] [IsScalarTower R R' M] [Module A M]

omit [Algebra A R]

omit [TopologicalSpace G] in
theorem MatRep.base_tensor (g : G) (x : ι → M) : (ρ.base R').tensor M g x = ρ.tensor M g x := matVec_map_algebraMap _ _

theorem isContCocycle_base {h : G → ι → M} :
    IsContCocycle A ((ρ.base R').tensor M) J h ↔ IsContCocycle A (ρ.tensor M) J h :=
  ⟨fun a => ⟨by simpa only [MatRep.base_tensor] using a.mul, a.cont, a.unr⟩,
    fun a => ⟨by simpa only [MatRep.base_tensor] using a.mul, a.cont, a.unr⟩⟩

theorem isSymbol_base {b : Ω × Ω → ι → M} : IsSymbol A ((ρ.base R').tensor M) J Z b ↔ IsSymbol A (ρ.tensor M) J Z b :=
  ⟨fun a => ⟨a.zero, a.add, by simpa only [MatRep.base_tensor] using a.equiv, a.unr, a.cont⟩,
    fun a => ⟨a.zero, a.add, by simpa only [MatRep.base_tensor] using a.equiv, a.unr, a.cont⟩⟩

end Base

theorem Presents.base_cocycle {D : Matrix m n R} {u} (P : Presents (ρ.cocycleFam A J) D u) (R' : Type) [CommRing R']
    [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] :
    Presents ((ρ.base R').cocycleFam A J) (D.map (algebraMap R R')) fun t => (u t).map (algebraMap R R') :=
  P.map fun _ _ _ _ _ _ _ _ _ => isContCocycle_base

theorem Presents.base_symbol {D : Matrix m n R} {u} (P : Presents (ρ.symbolFam A J Z) D u) (R' : Type) [CommRing R']
    [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] :
    Presents ((ρ.base R').symbolFam A J Z) (D.map (algebraMap R R')) fun t => (u t).map (algebraMap R R') :=
  P.map fun _ _ _ _ _ _ _ _ _ => isSymbol_base

theorem MatRep.symbolIdeal_le [Module A M] [IsScalarTower A R M] {b : Ω × Ω → ι → M} (hb : IsSymbol A (ρ.tensor M) J Z b)
    (hs : Submodule.span R {m | ∃ t i, b t i = m} = ⊤) : ρ.symbolIdeal A J Z ≤ fitt R M :=
  sInf_le ⟨M, _, _, _, ‹_›, b, hb, hs, rfl⟩

theorem Presents.symbolIdeal_eq_fitt {D : Matrix m n R} {u} (P : Presents (ρ.symbolFam A J Z) D u) :
    ρ.symbolIdeal A J Z = fitt R (RowCoker D) := by
  refine le_antisymm (MatRep.symbolIdeal_le P.univ_mem P.span_univ) (le_sInf ?_)
  rintro _ ⟨M, _, _, _, _, b, hb, hs, rfl⟩
  obtain ⟨f, -, rfl⟩ := (P.represents M).surjOn hb
  refine fitt_le_of_surjective f (LinearMap.range_eq_top.1 (top_unique (hs ▸ Submodule.span_le.2 ?_)))
  rintro _ ⟨t, i, rfl⟩
  exact ⟨_, rfl⟩

theorem Presents.symbolIdeal_eq [DecidableEq n] {D : Matrix n n R} {u} (P : Presents (ρ.symbolFam A J Z) D u) :
    ρ.symbolIdeal A J Z = Ideal.span {D.det} := P.symbolIdeal_eq_fitt.trans (RowCoker.fitt_eq D)

end ArtinSoluble
