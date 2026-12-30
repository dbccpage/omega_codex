import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.InvolutionTwist
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.StabiliserHeckeOperator
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.OrdinaryParameters
namespace ArtinSoluble.L.PatchedFamilies.Ord.Line
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs ArtinGaloisProofs.f42
open ArtinGaloisProofs.OrdinaryPartLine (ValuationSelectedSpan mem_Fix)
open DworkFamily.St (Ql)
variable {x : LocalCorrespondence.LF} {m c j p : ℕ} [Fact p.Prime] {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ σ' : LocalCorrespondence.Irr x (m + 1)} {ι : Ql p ≃+* ℂ} {s : Fin (m + 1) → ℝ}

theorem generalizedEigenvector_apply_of_commute {V : Type} [AddCommGroup V] [Module ℂ V] {T S : Module.End ℂ V} {E : Submodule ℂ V} (st : ∀ y ∈ E, T y ∈ E)
    (comm : ∀ y ∈ E, T (S y) = S (T y)) {y z} (hy : y ∈ E) (h : GEv T z y) : GEv T z (S y) := h.imp fun k h => by
  induction k generalizing y with
  | zero => exact (congrArg S h).trans S.map_zero
  | succ k ih => rw [Function.iterate_succ_apply, comm y hy, ← map_smul, ← map_sub]; exact ih (sub_mem (st y hy) (E.smul_mem z hy)) ⟨k, h⟩ h

theorem hkJ_apply_of_mem_SelV (l4 : L4) (nz : PrincipalSeriesEigenspaceNeZero) {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (gen : σ.Generic) (C : Ctx σ c ϖ χ ι s) {A B}
    (G : Good a r σ ϖ χ ι (PartialSum₂ s (m + 1) - PartialSum₂ s m) A B) (j0 : 1 ≤ j) (hj : j ≤ m) {v}
    (hv : v ∈ ValuationSelectedSpan σ c ϖ χ (val ι) (val ι x.q * (m / 2) + PartialSum₂ s m)) :
    hkJ σ m χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ) v = ((x.q : ℂ) ^ j * chP (n := m + 1) ϖ m A j) • v := by
  replace l4 := l4 a ε r L x _ m c σ gen m.le_succ C.hc ϖ χ C.hχ
  have ne := nz a ε r L x _ m c σ gen m.le_succ C.hc ϖ χ C.hχ A B G.1 G.2.1 G.2.2.1
  have one := ((l4 A B G.1).2 (hF_int C ne G.2.2.2).2).1 ⟨G.2.1, G.2.2.1⟩
  have q0 (k : ℕ) : (x.q : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 q_pos.ne')
  have le {v z} hv hz h := selected_mem_of_eigenspaces_le C (v := v) hv (cz := z) hz h (JacquetGenEigenspace σ ϖ χ m A B) fun A' B' P ne' e => by
    obtain ⟨h, k⟩ := good C ne'
    have := not_not.1 (mt ((l4 A' B' P).2 (k e).2).2 ne')
    obtain ⟨Φ, hΦ⟩ := (L.1 x).1 ϖ
    exact (jacquetGenEigenspace_unique C (congrArg Units.val hΦ) G ⟨P, this.1, this.2, by linarith⟩ ne).ge
  let T : Module.End ℂ _ := HeckeJacquetOperator C.hχ hj σ
  have ge : JacquetGenEigenspace σ ϖ χ m A B ≤ T.maxGenEigenspace (chP (n := m + 1) ϖ m A j) := Submodule.span_le.2 fun y h =>
    (genEigenvector_iff_mem_maxGenEigenspace ..).1 (funext (heckeOnJacquet_eq_heckeJacquetOperator (σ := σ) C.hχ hj) ▸ h.2.1 j j0 hj)
  have key : v ∈ InvertiblePartSubmodule C.hχ σ ⊓ (T.eigenspace (chP (n := m + 1) ϖ m A j)).comap (jacquetQuotientMap σ) := by
    refine Submodule.span_le.2 ?_ hv
    rintro v ⟨hv, z, hz, h⟩
    refine ⟨hv, Module.End.mem_eigenspace_iff.2 ?_⟩
    by_cases v0 : jacquetQuotientMap σ v = 0
    · rw [v0, map_zero, smul_zero]
    have m₁ := le hv hz h
    have hv' := hkJ_mem_EI C.hχ C.hc hj hv
    have m₂ := le hv' hz (by
      rw [← mul_inv_cancel_left₀ (q0 m) z] at h ⊢
      rw [genEigenvector_centralBlockOperator_iff C.hχ C.hc C.hI C.hF _ hv', jacquetQuotientMap_heckeOperator C.hχ hj C.hF, genEigenvector_iff_mem_maxGenEigenspace]
      exact Submodule.smul_mem _ _ ((genEigenvector_iff_mem_maxGenEigenspace ..).1 (generalizedEigenvector_apply_of_commute (E := JacquetModuleEigenspace σ m χ) (fun _ => HJ_mem_JE C.hχ C.hc C.hS C.hF le_rfl)
        (fun _ => heckeJacquetOperator_comm C.hχ hj C.hm le_rfl) (C.hS.le ⟨v, hv, rfl⟩) ((genEigenvector_centralBlockOperator_iff C.hχ C.hc C.hI C.hF _ hv).1 h))))
    rw [jacquetQuotientMap_heckeOperator C.hχ hj C.hF, Submodule.smul_mem_iff _ (q0 j)] at m₂
    obtain ⟨z, e⟩ := exists_smul_eq_of_finrank_eq_one one (x := ⟨_, m₁⟩) (fun e => v0 (congrArg Subtype.val e)) ⟨_, m₂⟩
    have e : T (jacquetQuotientMap σ v) = z • jacquetQuotientMap σ v := congrArg Subtype.val e.symm
    by_contra n
    exact v0 (Submodule.disjoint_def.1 (T.disjoint_genEigenspace (μ₁ := z) (fun h => n (e.trans (congrArg (· • jacquetQuotientMap σ v) h))) 1 ⊤) _
      (Module.End.mem_eigenspace_iff.2 e) (ge m₁))
  refine C.hI (hkJ_mem_EI C.hχ C.hc hj key.1) ((InvertiblePartSubmodule C.hχ σ).smul_mem _ key.1) ?_
  rw [jacquetQuotientMap_heckeOperator C.hχ hj C.hF, map_smul, mul_smul]
  exact congrArg _ (Module.End.mem_eigenspace_iff.1 key.2)

theorem chP_odd (odd : Odd (m + 1)) (hj : j ≤ m) (A) :
    (x.q : ℂ) ^ j * chP (n := m + 1) ϖ m A j = (x.q : ℂ) ^ (j * (m + 1 - j) / 2) * (Finset.univ.val.map fun k => A k ϖ).esymm j := by
  have e : (x.q : ℂ) = ArtinGaloisProofs.f42.sq x ^ 2 := by rw [← Complex.ofReal_pow]; simp
  have two : Even (j * (m + 1 - j)) := Nat.even_mul.2 (j.even_or_odd.imp_right (Nat.Odd.sub_odd odd))
  have := sq_ne (x := x)
  rw [chP_eq, e, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' two.two_dvd, Nat.sub_add_comm hj]
  field_simp; ring

theorem transport (τ : x.G (m + 1) →* x.G (m + 1)) (hτ : ∀ g, τ (τ g) = g) (e : σ'.V ≃ₗ[ℂ] σ.V) (he : ∀ g v, e (σ'.π g v) = σ.π (τ g) (e v))
    (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (U : Subgroup (x.G (m + 1))) (hU : ∀ g, τ g ∈ U ↔ g ∈ ParahoricCongruenceSubgroup m c ϖ ∧ χ (secondBlockDet m g) = 1)
    (T : ℕ → Module.End ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ U)) (hT : ∀ i, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ U (τ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ)) (T i))
    {v₀} {P : ℂ → Prop} (h0 : ¬ P 0) (hP : ∀ a ≠ 0, P a ↔ val ι a = v₀) {y} (hy : y ∈ ⨆ z : {z // P z}, (T m).maxGenEigenspace z.1)
    (neb : ∀ g ∈ ParahoricCongruenceSubgroup m c ϖ, σ.π (τ g) y.1 = χ (secondBlockDet m g) • y.1) (hj : j ≤ m) {z : ℂ}
    (h : ∀ v ∈ ValuationSelectedSpan σ' c ϖ χ (val ι) v₀, hkJ σ' m χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ) v = z • v) : T j y = z • y := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ArtinGalois.CohomologicalHeckeSystems.Fix σ U →ₗ[ℂ] σ'.V, ∀ y, e (φ y) = y := ⟨e.symm.toLinearMap.comp (Submodule.subtype _), fun _ => e.apply_symm_apply _⟩
  have inj : Function.Injective φ := fun a b h => Subtype.ext (by rw [← hφ, h, hφ])
  have op {j} (hj : j ≤ m) {w} (hw : φ w ∈ ParahoricEigenvectors σ' m c ϖ χ) : φ (T j w) = hkJ σ' m χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ) (φ w) := by
    by_cases w0 : w = 0
    · simp [w0, hkJ, ArtinGalois.ParahoricJacquetModule.star]
    have w0 := (map_ne_zero_iff φ inj).2 w0
    refine e.injective ?_
    rw [ArtinGaloisProofs.f43.lp_eq, ArtinGaloisProofs.EigenvalueIntegrality.heckeOperator_eq_stabiliser_sum hχ hc m.lt_succ_self (p := ArtinGaloisProofs.f43.pz j) (fun a b _ _ (h : b.1 < j) => by omega)
      (fun a _ (h : a.1 < j) => by omega) hw w0 hw, ← ArtinGaloisProofs.f43.lp_eq, hφ, hT,
      ArtinGaloisProofs.OrdinaryPartLine.sum_transport τ hτ U (ArtinGaloisProofs.EigenvalueIntegrality.VectorStabiliserInLevel σ' m c ϖ (φ w)) ?_ e.toAddEquiv (σ.π · w) (σ'.π · (φ w))
        (fun g u h => by rw [map_mul, Module.End.mul_apply, (mem_Fix σ U).1 w.2 u h]) fun g => (he g _).trans (congrArg _ (hφ w)), hτ]
    · rfl
    · exact fun g => .trans ⟨fun h => ⟨h.1, ArtinGaloisProofs.EigenvalueIntegrality.character_det_eq_one_of_mem_Ufix hw w0 h⟩, fun h => ⟨h.1, by rw [hw g h.1, h.2, one_smul]⟩⟩ (hU g).symm
  have mem : φ y ∈ ParahoricEigenvectors σ' m c ϖ χ := fun g h => e.injective (by rw [he, map_smul, hφ, neb g h])
  refine inj (((op hj mem).trans (h _ ?_)).trans (φ.map_smul ..).symm)
  refine (ArtinGaloisProofs.OrdinaryPartLine.map_eigenspaces_eq_valuationSelectedSpan hχ hc φ inj ((TwistedFixedSubmodule σ' c ϖ χ).comap φ) (Submodule.map_comap_eq_self fun u (hu : u ∈ ParahoricEigenvectors σ' m c ϖ χ) => ?_) (T m)
    (fun w hw => (op le_rfl hw).trans (heckeOperator_top_eq_centralBlockOperator hχ hc hw)) (val ι) v₀ {a | P a} h0 hP).le ⟨y, ⟨mem, by rwa [iSup_subtype] at hy⟩, rfl⟩
  refine ⟨⟨e u, (mem_Fix σ U).2 fun g hg => ?_⟩, e.injective (hφ _)⟩
  have h := (hU (τ g)).1 (by rwa [hτ])
  rw [← hτ g, ← he, hu _ h.1, h.2, one_smul]

end ArtinSoluble.L.PatchedFamilies.Ord.Line
