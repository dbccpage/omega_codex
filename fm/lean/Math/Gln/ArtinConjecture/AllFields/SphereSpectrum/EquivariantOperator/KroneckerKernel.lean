import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KernelDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open Matrix ArtinAllFields.Cx Function NumberField Kron.RestrictionOfScalars
open Ch (GeneralLinearOver dimX)
open Kron (IsTest IsDist lin punct above)
open ArtinSoluble.Z.K (prism cob_prism prism_mem map_prism)
variable {p N n : ℕ} {E K A R G J : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [CommRing R] [CommRing A] [Group G]
  [MulSemiringAction G K] [SMulCommClass G E K] [Fintype J] [DecidableEq J] {P : Set (Pl E)} {χ : Eˣ →* R} (b : Module.Basis (Fin n) E K) (σ : G)
  {X : Side p K} {S : Set (Pl K)}
namespace EquivariantOperator

theorem prism_map {I I' V V' : Type} {f g : V → I} {f' g' : V' → I'} {h : V' → V} (k : I' → I) (a : ∀ x, f (h x) = k (f' x)) (b : ∀ x, g (h x) = k (g' x))
    (c : List I → R) (s : List V') : prism f g c (s.map h) = prism f' g' (fun t => c (t.map k)) s := by
  induction s generalizing c <;> simp [prism, comp_def, *]

variable (J P χ) in
def absLin : Kron.Site (GL J E) (J → Af E) R := ⟨fun _ => True, punct P, fun _ => .univ, .range fun γ => ((γ * ·), Kron.act P γ, χ γ.det)⟩

theorem isCocycle_absLin {c} (h : (lin J P χ).IsCocycle (n + 1) c) : (absLin J P χ).IsCocycle n (BrauerQuotient.absKer c) := by
  have di s : IsDist (punct P) (BrauerQuotient.absKer c s) := fun U U' x y z => by
    unfold BrauerQuotient.absKer
    rw [← sub_eq_iff_eq_add, ← ArtinSoluble.Z.K.prism_sub]; simp [h.dist _ trivial U U' x y z]
  refine ⟨⟨rfl, fun s _ => di s, fun s U _ _ e => ?_, ?_⟩, fun s l => funext fun U => ?_, fun s U _ t => ?_⟩
  · rw [Set.disjoint_univ.1 e]; exact (di s).empty
  · rintro _ ⟨γ, rfl⟩ s U _ t
    unfold BrauerQuotient.absKer
    rw [prism_map (f' := (·, ⊥)) (g' := (·, ⊤)) (Kron.actVx γ) (by simp [Kron.actVx])
      (by simp [Kron.actVx, LinearMap.range_eq_top_of_surjective γ.val.mulVecLin (Kron.mulVec_surj γ)])]
    exact (map_prism (AddMonoidHom.mulLeft (χ γ.det)) ..).trans (congrArg (prism _ _ · s) (funext fun r => h.sym _ ⟨γ, rfl⟩ r U trivial t))
  · exact prism_mem (S := (⊥ : AddSubgroup R)) fun t _ e => congrFun (h.deg t (by omega)) U
  · unfold BrauerQuotient.absKer
    rw [cob_prism, h.supp _ U trivial t, h.supp _ U trivial t, sub_self, zero_sub, neg_eq_zero]
    · exact prism_mem (S := (⊥ : AddSubgroup R)) fun r _ _ => h.closed r U trivial t
    · exact Set.disjoint_left.2 fun y m st => (t.sub m).2 ((Kron.idem_smul_eq_zero ..).2 fun f => st.2 f (by simp +contextual))
    · exact Set.disjoint_left.2 fun y m st => (t.sub m).1 ((Kron.idem_smul_eq_zero ..).2 fun f => st.1 f (by simp +contextual))

theorem galoisMatrix_apply (x y) : (galoisMatrix b J σ).val x y = if x.1 = y.1 then b.repr (σ • b y.2) x.2 else 0 := by
  by_cases e : x.1 = y.1 <;> simp [galoisMatrix, diagonal_apply, e, LinearMap.toMatrixAlgEquiv_apply]

theorem galoisMatrix_mulVec_coord (l : J → K) : (galoisMatrix b J σ).val *ᵥ co b l = co b (σ • l) := funext fun x => by
  rw [co_apply, Pi.smul_apply, ← b.sum_repr (l x.1), Finset.smul_sum]
  simp [mulVec, dotProduct, galoisMatrix_apply, Fintype.sum_prod_type, co_apply, smul_comm σ, mul_comm]

theorem trace_smul (x : K) : Algebra.trace E K (σ • x) = Algebra.trace E K x := Algebra.trace_eq_of_algEquiv (MulSemiringAction.toAlgEquiv E K σ) x

theorem det_galoisMatrix (o : Odd (Nat.card G)) : (galoisMatrix b J σ).det = 1 := by
  have sq : (b.toMatrix (σ • ⇑b)).det ^ 2 = 1 := by
    refine mul_right_cancel₀ (Algebra.discr_not_zero_of_basis E b) ?_
    rw [← Algebra.discr_of_matrix_vecMul, b.toMatrix_map_vecMul, one_mul]
    exact (Algebra.discr_eq_discr_of_algEquiv b (MulSemiringAction.toAlgEquiv E K σ)).symm
  refine (pow_eq_one_iff_of_coprime o.coprime_two_left).1 ⟨Units.ext ?_, by simp only [← map_pow, pow_card_eq_one', map_one]⟩
  change (galoisMatrix b J σ).val.det ^ 2 = 1
  rw [show (galoisMatrix b J σ).val = (blockDiagonal fun _ : J => b.toMatrix (σ • ⇑b)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) from
    Matrix.ext (galoisMatrix_apply b σ), det_submatrix_equiv_self, det_blockDiagonal, ← Finset.prod_pow, sq, Finset.prod_const_one]

theorem hom_gal (st : below (gal K σ) ⁻¹' above K P = above K P) :
    ∀ y : J → Af K, (hom b P fun i => finiteAdeleEmbeddingMap (gal K σ) (y i)) = Kron.act P (galoisMatrix b J σ) (hom b P y) := by
  refine eq_of_pt (above K P) fun t => ?_
  rw [show (fun i => finiteAdeleEmbeddingMap (gal K σ) (Kron.pt (above K P) t i)) = Kron.pt (above K P) (σ • t) from funext fun i => by simp [Kron.pt, finiteAdeleEmbeddingMap_idem, st],
    hom_pt, hom_pt, Kron.act_pt, resRat_eq, resRat_eq]
  refine congrArg _ (Prod.ext (dotProduct_eq _ _ ((co b).surjective.forall.2 fun l => ?_)) (galoisMatrix_mulVec_coord ..).symm)
  simp only [Kron.actRat, ← dotProduct_mulVec, ← map_inv, galoisMatrix_mulVec_coord, co_dot]
  rw [← trace_smul σ (t.1 ⬝ᵥ _)]
  simp [dotProduct, Finset.smul_sum]

variable (P) in
def matHom : Mat K N N ≃ₜ ((Fin N × Fin N) × Fin n → Af E) := Homeomorph.trans Homeomorph.piCurry.symm (hom b P).toHomeomorph

theorem matHom_apply (y : Mat K N N) : matHom P b y = hom b P (uncurry y) := rfl

theorem matHom_toMat (y) : matHom (N := N) P b (Zeta.RankOneMeasure.toMat y) = hom b P y := (matHom_apply b _).trans (congrArg (hom b P) (uncurry_curry y))

variable [Fact p.Prime] [NeZero N] (h : IsGalLev G X S) (side : X.P = above K P) (one : ∀ a : Kˣ, χ (Units.map (Algebra.norm E) a) = 1)

theorem isTest_mv (γ) {U} (t : IsTest (eqSite N R G X S).dom U) : IsTest (eqSite N R G X S).dom (X.mvMat γ '' U) := by
  have u (a : GA K N) v : ev v a.val.det ≠ 0 := (a.det.isUnit.map (ev v)).ne_zero
  have co (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Continuous (X.mvMat γ) := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact t.image ⟨⟨X.mvMat γ, X.mvMat γ⁻¹, fun _ => by simp [Side.mvMat, Matrix.mul_assoc, -coe_units_inv], fun _ => by simp [Side.mvMat, Matrix.mul_assoc, -coe_units_inv]⟩,
    co γ, co γ⁻¹⟩ fun y m v k => by simpa [Side.mvMat, u, -coe_units_inv] using m v k

include h in
theorem isTest_gal {U} (t : IsTest (eqSite N R G X S).dom U) : IsTest (eqSite N R G X S).dom ((·.map (finiteAdeleEmbeddingMap (gal K σ))) '' U) := by
  have k (σ : G) x : finiteAdeleEmbeddingMap (gal K σ⁻¹) (finiteAdeleEmbeddingMap (gal K σ) x) = x := by rw [← RingHom.comp_apply, ← finiteAdeleEmbeddingMap_comp, ← gal_mul]; simp
  refine t.image ⟨⟨(·.map (finiteAdeleEmbeddingMap (gal K σ))), (·.map (finiteAdeleEmbeddingMap (gal K σ⁻¹))), fun _ => Matrix.ext fun _ _ => k .., fun _ => Matrix.ext fun _ _ => by simpa using k σ⁻¹ _⟩,
    continuous_id.matrix_map (continuous_finiteAdeleEmbeddingMap _), continuous_id.matrix_map (continuous_finiteAdeleEmbeddingMap _)⟩ fun y m v a => ?_
  exact (congrArg (ev v) ((finiteAdeleEmbeddingMap (gal K σ)).map_det y)).symm.trans_ne ((map_ne_zero (locMap (gal K σ) v)).2 (m _ ((h.stable σ).ge a)))

include h side one in
theorem mor_res : Mor (.id R) (eqSite N R G X S) (absLin _ P χ) (fun v => Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep v.1) * galoisMatrix b _ v.2) (matHom P b) := by
  refine ⟨fun _ => id, fun y m => ?_, fun _ _ => id, ?_⟩
  · have k (T : Set (Pl E)) v (a : v ∈ S) (e : ev v (up K (idem T)) = 1) : idem T • matHom P b y ≠ 0 := fun o => m v a <| by
      have := (map_eq_zero_iff _ (hom b P).injective).1 ((hom_smul b P (idem T) (uncurry y)).trans o)
      rw [RingHom.map_det]
      exact det_eq_zero_of_row_eq_zero 0 fun j => by simpa [e, uncurry] using congrArg (ev v) (congrFun this (0, j))
    obtain ⟨v, a⟩ := X.nonempty.1
    obtain ⟨w, x, z⟩ := Set.exists_of_ssubset X.nonempty.2
    exact ⟨k P v (h.wild (X.nonempty.2.1 a)) (by simp [up_idem, ← side, ArtinSoluble.Z.K.Ad.ev_idem, a]),
      k Pᶜ w (h.wild x) (by simp [up_idem_compl, ← side, ArtinSoluble.Z.K.Ad.ev_idem, z])⟩
  rintro _ (⟨γ, rfl⟩ | ⟨σ, rfl⟩)
  · refine ⟨_, ⟨Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep γ), rfl⟩, fun v => by simp [mul_assoc], fun y => ?_, by simp [det_restrictScalarsGL, one]⟩
    obtain ⟨y, rfl⟩ : ∃ x, Zeta.RankOneMeasure.toMat x = y := ⟨uncurry y, rfl⟩
    dsimp only
    rw [← Zeta.RankOneMeasure.toMat_act, matHom_toMat, matHom_toMat, side, hom_act]
  refine ⟨_, ⟨galoisMatrix b _ σ, rfl⟩, fun v => ?_, fun y => by
    simp only [matHom_apply]; exact (congrArg (hom b P) (by rfl)).trans (hom_gal b σ (side ▸ h.side σ) (uncurry y)), by simp [det_galoisMatrix b σ h.odd]⟩
  refine Units.ext (mulVec_injective (funext ((co b).surjective.forall.2 fun l => ?_)))
  simp only [Units.val_mul, ← mulVec_mulVec, galoisMatrix_mulVec_coord, restrictScalarsGL_mulVec_coord]
  refine congrArg _ (funext fun i => .trans (Finset.sum_congr rfl fun j _ => ?_) Finset.smul_sum.symm)
  exact (congrArg₂ (· * ·) (smul_mul' σ _ _).symm (mul_smul σ v.2 (l j))).trans (smul_mul' σ _ _).symm

include h side one in
theorem isCocycle_resKer {g ek} (k : (absLin _ P χ).IsCocycle g ek) : (eqSite N R G X S).IsCocycle g (resKer b P ek) := by
  refine cocycle_congr ((EquivariantOperator.mor_res b h side one).cocycle k) (fun s l => funext fun U => congrFun (k.deg _ (by simpa using l)) _) (fun U t s => ?_) ?_
  · let e : Mat K N N ≃ₜ (Fin N × Fin N → Af K) := Homeomorph.piCurry.symm
    exact congrArg (ek _) ((congrArg (Kron.resSet b P) (e.image_eq_preimage_symm U)).symm.trans ((resSet_eq b P (test_image e t)).trans (Set.image_image ..)))
  · rintro _ (⟨γ, rfl⟩ | ⟨σ, rfl⟩) U; exacts [isTest_mv γ, isTest_gal σ h]

end EquivariantOperator

theorem BrauerQuotient.IsKerOf.isCocycle [Fact p.Prime] [NeZero N] {μ} {e : EqKer N K R G} (k : BrauerQuotient.IsKerOf P χ μ e) (h : IsGalLev G X S) (rank : Module.finrank ℚ E = 2)
    (side : X.P = above K P) (one : ∀ a : Kˣ, χ (Units.map (Algebra.norm E) a) = 1) : (eqSite N R G X S).IsCocycle (dimX K N - 1) e := by
  obtain ⟨n, b, c, k, -, rfl⟩ := k
  have := X.totallyComplex
  have e := Module.finrank_mul_finrank ℚ E K
  rw [rank, Module.finrank_eq_card_basis b, ← InfinitePlace.sum_mult_eq] at e
  have e : n = Fintype.card (InfinitePlace K) := by simpa [IsTotallyComplex.mult_eq, mul_comm] using e
  refine EquivariantOperator.isCocycle_resKer b h side one (EquivariantOperator.isCocycle_absLin ?_)
  rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero (by simp [dimX, NeZero.ne])), show dimX K N = Fintype.card ((Fin N × Fin N) × Fin n) by simp [dimX, e]; ring]

variable {χ : Eˣ →* A} (κ : Kron p 1 P χ) (φ : A →+* R)

def stdKer : EqKer N K R G := resKer b P (BrauerQuotient.absKer fun s U => φ (κ.c _ (s.map (·, 0)) U))

theorem isKerOf_stdKer {μ} (sy : Kron.HasSymbol P μ fun s => κ.c ((Fin N × Fin N) × Fin n) (s.map (·, 0))) :
    BrauerQuotient.IsKerOf (N := N) (G := G) P (φ.toMonoidHom.comp χ) (φ ∘ μ) (stdKer b κ φ) := by
  have k := (mapKron κ φ).cocycle ((Fin N × Fin N) × Fin n)
  have al (s : List (Kron.LVx E _)) : (Kron.aff ((Fin N × Fin N) × Fin n) P χ).allowed (s.map (·, 0)) :=
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => by simp [Kron.along]
  refine ⟨n, b, fun s => (mapKron κ φ).c _ (s.map (·, 0)), ⟨⟨k.nil, fun s _ => (k.dist _ (al s)).mono (Set.subset_univ _), ?_, ?_⟩, fun s l => k.deg _ (by simpa using l),
    fun s U _ t => (ArtinSoluble.Z.K.cob_map ..).symm.trans (k.closed _ U (al s) t.univ)⟩, sy.imp fun u w => ?_, rfl⟩
  · rintro (_ | ⟨v, s⟩) U _ t dj
    · exact congrFun k.nil U
    · exact k.supp _ U (al _) t.univ (dj.mono_right fun y m => by simpa [lin, comp_def] using m (v, 0) (by simp))
  · rintro _ ⟨γ, rfl⟩ s U _ t
    simpa [comp_def] using k.sym _ (.inl ⟨γ, rfl⟩) _ U (al s) t.univ
  · refine ⟨(w.dist.map φ.toAddMonoidHom).congr fun U _ => ?_, fun U t => .trans ?_ ((congrArg φ (w.pi U t)).trans (map_prod ..))⟩ <;>
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Kron.cube, Kron.kuhn, map_mul, map_intCast, map_sum, map_zsmul] <;> rfl

theorem stdKer_one {c : Ker N N K R}
    (hc : ∀ s U, c s U = φ (κ.c _ ((s.map (Zeta.homVertex ·, 0)).map (Kron.restrictScalarsVertex b)) (Kron.resSet b P {y | of (curry y) ∈ U}))) (s) :
    stdKer (G := G) b κ φ (List.map (·, 1) s) = ArtinAllFields.Cx.absKer c s := funext fun U => by
  simp only [stdKer, resKer, BrauerQuotient.absKer, ArtinAllFields.Cx.absKer, hc, List.map_map]
  rw [EquivariantOperator.prism_map (I' := Kx N N K) (f' := (⟨·, {(⊤, ⊥)}, .singleton⟩)) (g' := (⟨·, {(⊥, ⊤)}, .singleton⟩))
    fun v => (Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep v.g), resSub b (Zeta.homVertex v).2)]
  · simp only [List.map_map, comp_def, restrictScalarsVertex_eq, resRat_coe, map_zero]; rfl
  all_goals refine fun g => Prod.ext (by simp) (Submodule.ext ((co b).surjective.forall.2 fun l => ?_)); simp [mem_resSub, Zeta.RankOneMeasure.mem_homVertex]
  exact ⟨fun e x => e ▸ zero_mulVec x, fun e => funext fun i => by simpa [Zeta.RankOneMeasure.toMat] using congrFun (e (Pi.single i.2 1)) i.1⟩

end ArtinAllFields.SphereSpectrum
