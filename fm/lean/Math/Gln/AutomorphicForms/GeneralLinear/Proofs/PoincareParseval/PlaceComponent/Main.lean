import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.PlaceComponent.Quotient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParsevalPlaceComponent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → PoincareParseval.AllPlaceFactorProperties := by
  intro hB hC hM k _ _ K _ P n
  have B := hB k
  have C := hC k n
  have extensionEmbedding_diagonal_mul_eq_diagonal : ∀ t : Fin n → Kˣ, P.j (dg t) = dg fun i => P.ι (t i) := fun t => by
    refine ext P ?_ ?_
    · rw [pj]; refine Eq.trans ?_ (((hM _ n).map _ P.p).2.2.1 _).symm
      simp only [pι]
    · rw [ρj]; refine Eq.trans ?_ (((hM _ n).map _ (ρ P)).2.2.1 _).symm
      simp only [ρι, diagonalGL_const_one₂]
  have ι1 : P.ι 1 = 1 := idele_ext_of_component_and_quotient P (by rw [pι, map_one]) (by rw [ρι, MonoidHom.map_one])
  have one : ∀ {R : Type} [CommRing R] (f : Ad k →+* R) (a b : Fin n), f ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b) = (1 : Matrix (Fin n) (Fin n) R) a b := by
    intro R _ f a b; rw [one_apply, one_apply]; split_ifs <;> simp
  have hap : ∀ u, P.IsAwayFromPlace u → ∀ x : GL (Fin n) K, gv u (P.j x) = 1 := fun u hu x => by
    refine GeneralLinearGroup.ext fun a b => ?_
    show pv u ((P.j x).val a b) = _
    rw [placeEmbedding_val_apply, map_add, hu, add_zero, one]; rfl
  have hz : ∀ z, P.s 1 * z = 0 → P.p z = 0 := fun z h => by rw [← P.ps (P.p z), ← es, h, map_zero]
  refine ⟨⟨cont_j P, cont_π P, continuous_id.mul ((cont_j P).comp (cont_π P)).inv⟩, pj P, fun y x hy => ext P (by simp [hy]) (by simp [ρj]),
    ⟨fun g h => ext P (by simp [πoff]) (by simp [ρoff]), πoff P, fun x => ext P (by simp [πoff]) (by simp [ρoff, ρj]), fun h hh => by simp [AdelicFactorPlace.off, hh],
      fun h => by simp [AdelicFactorPlace.off]⟩, ⟨fun y hy => ⟨uni_of P (by rwa [pj]) (by rw [ρj]; exact uni_one), adele_ext_of_component_and_quotient P ?_ ?_⟩,
      fun y hy => ⟨uni_map _ hy, uni_of P (by rw [πoff]; exact uni_one) (by rw [ρoff]; exact uni_map _ hy), adele_ext_of_component_and_quotient P ?_ ?_⟩⟩,
    fun m h => ⟨fun x => ext P ?_ ?_, fun g => ((hM _ n).map _ P.p).2.1 m h g⟩, ⟨extensionEmbedding_diagonal_mul_eq_diagonal, fun i z => ?_, fun x => idele_ext_of_component_and_quotient P ?_ ?_, ι1, fun s t => idele_ext_of_component_and_quotient P (by simp only [map_mul, pι]) (by simp only [map_mul, ρι, mul_one])⟩,
    fun u hu => ⟨hap u hu, fun y => ?_⟩, fun hu => ⟨fun x => C.ext _ _ (C.jE _).1 fun v => by rw [(C.jE _).2, hap v (hu v)], fun y hy => ?_⟩⟩
  · rw [← sup_map, P.ps]; exact congrArg _ (pj P y)
  · rw [← sup_map, ρs]; exact (congrArg _ (ρj P y)).trans sup_one
  · rw [map_add, P.ps, ← sup_map, ← sup_map, show GeneralLinearGroup.map P.p (P.off y) = 1 from πoff P y, sup_one, zero_add]; rfl
  · rw [map_add, ρs, ← sup_map, ← sup_map, show GeneralLinearGroup.map (ρ P) (P.off y) = _ from ρoff P y, add_zero]; rfl
  · rw [pj]; refine Eq.trans ?_ (((hM _ n).map _ P.p).2.1 m h _).symm
    exact congrArg _ (pj P x).symm
  · rw [ρj]; refine Eq.trans ?_ (((hM _ n).map _ (ρ P)).2.1 m h _).symm
    rw [show GeneralLinearGroup.map (ρ P) (P.j x) = 1 from ρj P x, MonoidHom.map_one]
  · rw [(hM K n).dg.2.2.1, (hM (Ad k) n).dg.2.2.1, extensionEmbedding_diagonal_mul_eq_diagonal]
    congr 1; funext j; split_ifs
    · rfl
    · exact ι1
  · rw [pι]; exact (GeneralLinearGroup.map_det P.p _).symm.trans (congrArg _ (pj P x))
  · rw [ρι]; exact (GeneralLinearGroup.map_det (ρ P) _).symm.trans ((congrArg _ (ρj P x)).trans (map_one _))
  · refine GeneralLinearGroup.ext fun a b => ?_
    show P.p ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b + ev u ((y.val - 1) a b)) = _
    rw [map_add, one, hz, add_zero]; · rfl
    refine B.ext _ _ (by rw [map_mul, (B.ev _ _).1, mul_zero, map_zero]) fun w => ?_
    by_cases hw : w = u
    · subst hw; rw [map_mul, hu, zero_mul, map_zero]
    · rw [map_mul, (B.ev _ _).2.2 w hw, mul_zero, map_zero]
  · refine GeneralLinearGroup.ext fun a b => ?_
    have : P.p (y.val a b - (1 : Matrix (Fin n) (Fin n) (Ad k)) a b) = 0 := by
      refine hz _ (B.ext _ _ ?_ fun w => by rw [map_mul, hu, zero_mul, map_zero])
      have : pinf (y.val a b) = (1 : Matrix (Fin n) (Fin n) (EE k)) a b := congrArg (fun g : GL (Fin n) (EE k) => g.val a b) hy
      rw [map_mul, map_sub, this, one, sub_self, mul_zero, map_zero]
    rw [map_sub, one, sub_eq_zero] at this
    exact this

end GeneralLinearForms.Proofs₂.PoincareParsevalPlaceComponent
