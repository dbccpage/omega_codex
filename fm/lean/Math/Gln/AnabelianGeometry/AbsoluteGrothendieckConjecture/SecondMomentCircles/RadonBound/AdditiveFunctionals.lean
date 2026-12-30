import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.ReductionModP

namespace AbsoluteGrothendieck.SecondMomentDistributions.RadonBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rad_zero_of_section {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (nub : LocallyConstant A (ZMod p) →+ ZMod p) (T : C(A, B)) (T' : C(B, A))
    (hT : ∀ a, T' (T a) = a) (h : ∀ g : LocallyConstant B (ZMod p), nub (g.comap T) = 0) :
    nub = 0 := by
  ext f
  have hf : f = (f.comap T').comap T := by
    ext a
    simp [hT]
  rw [AddMonoidHom.zero_apply, hf]
  exact h _

theorem rad_lin_cont {ι : Type} [Finite ι] (l : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) : Continuous l :=
  LinearMap.continuous_on_pi l

def rad_mk {X ι : Type} [TopologicalSpace X] [Finite ι] (l : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) :
    C(X × ℤ_[p] × (ι → ℤ_[p]), X × ℤ_[p]) :=
  ⟨fun q => (q.1, q.2.1 + l q.2.2),
    continuous_fst.prodMk (continuous_snd.fst.add ((rad_lin_cont p l).comp continuous_snd.snd))⟩

def prodMapIdLinear {X ι : Type} [TopologicalSpace X] [Finite ι] (l : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) :
    C(X × (ι → ℤ_[p]), X × ℤ_[p]) :=
  ⟨fun q => (q.1, l q.2), continuous_fst.prodMk ((rad_lin_cont p l).comp continuous_snd)⟩

def functionalCompComap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (nub : LocallyConstant A (ZMod p) →+ ZMod p) (T : C(A, B)) :
    LocallyConstant B (ZMod p) →+ ZMod p :=
  nub.comp (LocallyConstant.comapₗ (ZMod p) T).toAddMonoidHom

@[simp] theorem functionalCompComap_apply {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (nub : LocallyConstant A (ZMod p) →+ ZMod p) (T : C(A, B)) (g : LocallyConstant B (ZMod p)) :
    functionalCompComap p nub T g = nub (g.comap T) := rfl

theorem rad_S (hM : MergeTwoCoordinatesModP p) (k : ℕ) : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (nub : LocallyConstant (X × ℤ_[p] × (Fin k → ℤ_[p])) (ZMod p) →+ ZMod p),
    (∀ (l : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) (g : LocallyConstant (X × ℤ_[p]) (ZMod p)),
      nub (g.comap (rad_mk p l)) = 0) → nub = 0 := by
  induction k with
  | zero =>
    intro X _ _ nub h
    refine rad_zero_of_section p nub (rad_mk p 0)
      ⟨fun q => (q.1, q.2, fun i => i.elim0), by fun_prop⟩ (fun q => ?_) (h 0)
    exact Prod.ext rfl (Prod.ext (by simp [rad_mk]) (Subsingleton.elim _ _))
  | succ k ih =>
    intro X _ _ nub h
    let E : C(X × ℤ_[p] × (Fin (k + 1) → ℤ_[p]), (X × (Fin k → ℤ_[p])) × ℤ_[p] × ℤ_[p]) :=
      ⟨fun q => ((q.1, fun i => q.2.2 i.succ), q.2.1, q.2.2 0), by fun_prop⟩
    let E' : C((X × (Fin k → ℤ_[p])) × ℤ_[p] × ℤ_[p], X × ℤ_[p] × (Fin (k + 1) → ℤ_[p])) :=
      ⟨fun w => (w.1.1, w.2.1, Fin.cons w.2.2 w.1.2), by
        refine continuous_fst.fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun i => ?_))
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_snd.snd
        · simp only [Fin.cons_succ]
          exact (continuous_apply j).comp continuous_fst.snd⟩
    have key : functionalCompComap p nub E = 0 := by
      refine hM (X × (Fin k → ℤ_[p])) (functionalCompComap p nub E) (fun n g => ?_)
      let T : C(X × ℤ_[p] × (Fin (k + 1) → ℤ_[p]), X × ℤ_[p] × (Fin k → ℤ_[p])) :=
        ⟨fun q => (q.1, q.2.1 + (p : ℤ_[p]) ^ n * q.2.2 0, fun i => q.2.2 i.succ), by fun_prop⟩
      let Sw : C(X × ℤ_[p] × (Fin k → ℤ_[p]), (X × (Fin k → ℤ_[p])) × ℤ_[p]) :=
        ⟨fun q => ((q.1, q.2.2), q.2.1), by fun_prop⟩
      have hT : functionalCompComap p nub T = 0 := by
        refine ih X (functionalCompComap p nub T) (fun l g' => ?_)
        let L : (Fin (k + 1) → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] :=
          (p : ℤ_[p]) ^ n • LinearMap.proj 0 + l.comp (LinearMap.funLeft ℤ_[p] ℤ_[p] Fin.succ)
        rw [functionalCompComap_apply]
        convert h L g' using 2
        ext q
        simp [rad_mk, T, L, add_assoc, Function.comp_def]
        rfl
      have e1 : (g.comap ⟨fun w => (w.1, w.2.1 + (p : ℤ_[p]) ^ n * w.2.2), by fun_prop⟩).comap E =
          (g.comap Sw).comap T := by
        ext q
        rfl
      rw [functionalCompComap_apply, e1]
      exact DFunLike.congr_fun hT _
    refine rad_zero_of_section p nub E E' (fun q => ?_) (fun g => DFunLike.congr_fun key g)
    exact Prod.ext rfl (Prod.ext rfl (Fin.cons_self_tail _))

theorem rad_A (hM : MergeTwoCoordinatesModP p) {ι : Type} [Fintype ι] (X : Type) [TopologicalSpace X]
    [CompactSpace X] (nub : LocallyConstant (X × (ι → ℤ_[p])) (ZMod p) →+ ZMod p)
    (h : ∀ (l : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) (g : LocallyConstant (X × ℤ_[p]) (ZMod p)),
      nub (g.comap (prodMapIdLinear p l)) = 0) : nub = 0 := by
  let e := Fintype.equivFin ι
  let T : C(X × (ι → ℤ_[p]), X × ℤ_[p] × (Fin (Fintype.card ι) → ℤ_[p])) :=
    ⟨fun q => (q.1, 0, fun i => q.2 (e.symm i)), by fun_prop⟩
  let T' : C(X × ℤ_[p] × (Fin (Fintype.card ι) → ℤ_[p]), X × (ι → ℤ_[p])) :=
    ⟨fun q => (q.1, fun j => q.2.2 (e j)), by fun_prop⟩
  have key : functionalCompComap p nub T = 0 := by
    refine rad_S p hM _ X _ (fun l g => ?_)
    let L : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] := l.comp (LinearMap.funLeft ℤ_[p] ℤ_[p] e.symm)
    rw [functionalCompComap_apply]
    convert h L g using 2
    ext q
    simp [rad_mk, prodMapIdLinear, T, L, Function.comp_def]
    rfl
  refine rad_zero_of_section p nub T T' (fun q => ?_) (fun g => DFunLike.congr_fun key g)
  exact Prod.ext rfl (funext fun j => by simp [T, T'])

def linearFormProdMap {ι ι' : Type} [Finite ι] [Finite ι'] (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (l' : Lat p ι' →ₗ[ℤ_[p]] ℤ_[p]) : C(Lat p ι × Lat p ι', ℤ_[p] × ℤ_[p]) :=
  ⟨fun q => (l q.1, l' q.2),
    ((rad_lin_cont p l).comp continuous_fst).prodMk ((rad_lin_cont p l').comp continuous_snd)⟩

theorem rad_B (hM : MergeTwoCoordinatesModP p) {ι ι' : Type} [Fintype ι] [Fintype ι']
    (nub : LocallyConstant (Lat p ι × Lat p ι') (ZMod p) →+ ZMod p)
    (h : ∀ (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (l' : Lat p ι' →ₗ[ℤ_[p]] ℤ_[p])
      (g : LocallyConstant (ℤ_[p] × ℤ_[p]) (ZMod p)), nub (g.comap (linearFormProdMap p l l')) = 0) :
    nub = 0 := by
  refine rad_A p hM (Lat p ι) nub (fun l' g => ?_)
  let Tl : C(Lat p ι × Lat p ι', ℤ_[p] × Lat p ι) :=
    ⟨fun q => (l' q.2, q.1), ((rad_lin_cont p l').comp continuous_snd).prodMk continuous_fst⟩
  have key : functionalCompComap p nub Tl = 0 := by
    refine rad_A p hM ℤ_[p] _ (fun l h' => ?_)
    have e2 : (h'.comap (prodMapIdLinear p l)).comap Tl =
        (h'.comap ⟨Prod.swap, continuous_swap⟩).comap (linearFormProdMap p l l') := by
      ext q
      rfl
    rw [functionalCompComap_apply, e2]
    exact h l l' _
  have e1 : g.comap (prodMapIdLinear p l') = (g.comap ⟨Prod.swap, continuous_swap⟩).comap Tl := by
    ext q
    rfl
  rw [e1]
  exact DFunLike.congr_fun key _

end
end AbsoluteGrothendieck.SecondMomentDistributions.RadonBound
