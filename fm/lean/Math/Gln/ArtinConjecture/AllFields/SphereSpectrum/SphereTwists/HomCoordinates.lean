import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.GaloisAction
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.AdelicTrace
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
noncomputable section
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram.HomCoordinates₂
open Matrix ArtinAllFields.Cx Function Kron.RestrictionOfScalars
open Ch (GeneralLinearOver)
variable {p N n : ℕ} {E K G : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Group G] [MulSemiringAction G K] [SMulCommClass G E K]
  {P : Set (Pl E)} (b : Module.Basis (Fin n) E K) {X : Side p K} {S : Set (Pl K)}

def coM : Matrix (Fin N) (Fin N) K ≃ₗ[E] (Fin N × Fin N) × Fin n → E := (LinearEquiv.curry E K _ _).symm.trans (co b)

theorem resGL_mul_galGL_mulVec_coordinates (γ : GeneralLinearOver K N × GeneralLinearOver K N) (σ : G) (a) :
    (Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep γ) * galoisMatrix b _ σ).val *ᵥ coM b a = coM b (γ.2.val * (σ • a) * γ.1⁻¹.val) := by
  change _ *ᵥ co b (fun i : Fin N × Fin N => a i.1 i.2) = co b fun i : Fin N × Fin N => (γ.2.val * (σ • a) * γ.1⁻¹.val) i.1 i.2
  rw [Units.val_mul, ← mulVec_mulVec, EquivariantOperator.galoisMatrix_mulVec_coord, restrictScalarsGL_mulVec_coord]
  refine congrArg _ (funext fun i => ?_)
  simp only [Matrix.mul_apply, Finset.sum_mul, mulVec, dotProduct, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm ..

variable (N G) in
def res : Sym₂ N K G →* GL ((Fin N × Fin N) × Fin n) E := .mk' (fun g => Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep g.1) * galoisMatrix b _ g.2) fun g k => by
  refine Units.ext (mulVec_injective (funext ((coM b).surjective.forall.2 fun a => ?_)))
  have m (x y : Matrix (Fin N) (Fin N) K) : g.2 • (x * y) = (g.2 • x) * (g.2 • y) := Matrix.map_mul (f := gal K g.2)
  rw [resGL_mul_galGL_mulVec_coordinates, Units.val_mul (_ * _), ← mulVec_mulVec, resGL_mul_galGL_mulVec_coordinates, resGL_mul_galGL_mulVec_coordinates, m, m]
  change coM b (g.1.2.val * (g.2 • k.1.2.val) * ((g.2 * k.2) • a) * ((g.2 • k.1.1⁻¹.val) * g.1.1⁻¹.val)) = _
  simp only [mul_assoc, mul_smul]

def dg : Sym₁ N K G →* Sym₂ N K G := .mk' (fun g => ⟨(g.1, g.1), g.2⟩) fun _ _ => rfl

theorem ori_res_eq_one_of_odd_card {k : Type} [Field k] {χ : Eˣ →* k} (o : Odd (Nat.card G)) (one : ∀ a : Kˣ, χ (Units.map (Algebra.norm E) a) = 1) (g) :
    EisensteinKronecker₂.inverseDetCharacter χ (res N G b g) = 1 := by
  change χ (GeneralLinearGroup.det (Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep g.1) * galoisMatrix b _ g.2))⁻¹ = 1
  rw [map_mul, EquivariantOperator.det_galoisMatrix b _ o, mul_one, det_restrictScalarsGL, ← map_inv, one]

theorem matHom_smul (x : Af E) (y : Mat K N N) : EquivariantOperator.matHom P b (up K x • y) = x • EquivariantOperator.matHom P b y := by
  rw [EquivariantOperator.matHom_apply, EquivariantOperator.matHom_apply, ← hom_smul]; exact congrArg _ rfl

variable (N P) in
theorem exists_left : ∃ l : Mat K N N →* Matrix ((Fin N × Fin N) × Fin n) ((Fin N × Fin N) × Fin n) (Af E), Continuous l ∧
    ∀ x y, l x *ᵥ EquivariantOperator.matHom P b y = EquivariantOperator.matHom P b (x * y) := by
  have add (x y : Mat K N N) : EquivariantOperator.matHom P b (x + y) = EquivariantOperator.matHom P b x + EquivariantOperator.matHom P b y := by simp only [EquivariantOperator.matHom_apply, ← map_add]; exact congrArg _ rfl
  have sm := matHom_smul (N := N) (P := P) b
  generalize EquivariantOperator.matHom (N := N) P b = u at *
  let L (x : Mat K N N) : Module.End (Af E) ((Fin N × Fin N) × Fin n → Af E) :=
    ⟨⟨fun z => u (x * u.symm z), u.surjective.forall₂.2 fun _ _ => by simp only [← add, u.symm_apply_apply, mul_add]⟩,
      fun r => u.surjective.forall.2 fun _ => by simp only [← sm, u.symm_apply_apply, Matrix.mul_smul, RingHom.id_apply]⟩
  have k (x y) : (L x).toMatrix' *ᵥ u y = u (x * y) := by simp [L]
  refine ⟨⟨⟨fun x => (L x).toMatrix', ?_⟩, fun _ _ => ?_⟩,
    continuous_matrix fun i j => (continuous_apply i).comp (u.continuous.comp (continuous_id.matrix_mul continuous_const)), k⟩
  all_goals exact mulVec_injective (funext (u.surjective.forall.2 fun _ => by simp only [← mulVec_mulVec, k, one_mul, one_mulVec, mul_assoc]))

variable [Fact p.Prime] [NeZero N] (h : IsGalLev G X S) (side : X.P = Kron.above K P)
include h side

theorem matHom_mv (g : Sym₂ N K G) (y : Mat K N N) :
    EquivariantOperator.matHom P b (X.mvMat g.1 (y.map (finiteAdeleEmbeddingMap (gal K g.2)))) = Kron.act P (res N G b g) (EquivariantOperator.matHom P b y) := by
  have a (y : Mat K N N) : EquivariantOperator.matHom P b (X.mvMat g.1 y) = Kron.act P (Kron.restrictScalarsGL₂ b (Zeta.homSpaceRep g.1)) (EquivariantOperator.matHom P b y) := by
    obtain ⟨y, rfl⟩ : ∃ x, Zeta.RankOneMeasure.toMat x = y := ⟨uncurry y, rfl⟩
    rw [← Zeta.RankOneMeasure.toMat_act, EquivariantOperator.matHom_toMat, EquivariantOperator.matHom_toMat, side, hom_act]
  rw [a, res, MonoidHom.mk'_apply, Kron.act_mul, EquivariantOperator.matHom_apply, EquivariantOperator.matHom_apply]
  exact congrArg _ ((congrArg (hom b P) (by rfl)).trans (EquivariantOperator.hom_gal b g.2 (side ▸ h.side g.2) (uncurry y)))

theorem matHom_ne {y : Mat K N N} (m : y ∈ Ab.invs N S) : idem P • EquivariantOperator.matHom P b y ≠ 0 ∧ idem (wild p E)ᶜ • EquivariantOperator.matHom P b y ≠ 0 := by
  have k (T : Set (Pl E)) v (a : v ∈ S) (e : ArtinAllFields.Cx.ev v (up K (idem T)) = 1) : idem T • EquivariantOperator.matHom P b y ≠ 0 := fun o => m v a <| by
    have := (map_eq_zero_iff _ (hom b P).injective).1 ((hom_smul b P (idem T) (uncurry y)).trans o)
    rw [RingHom.map_det]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simpa [e, uncurry] using congrArg (ArtinAllFields.Cx.ev v) (congrFun this (0, j))
  obtain ⟨v, a⟩ := X.nonempty.1
  obtain ⟨l, pr, ne, w, s, t⟩ := h.tame
  have z : w ∉ Kron.above K (wild p E) := fun ⟨u, (x : _ ∈ u.asIdeal), e⟩ => by
    rw [← e, Ideal.mem_comap, map_natCast] at x
    exact w.isPrime.notMem_of_isCoprime_of_mem ((Nat.coprime_primes pr Fact.out).2 ne).cast t x
  exact ⟨k P v (h.wild (X.nonempty.2.1 a)) (by simp [up_idem, ← side, ArtinSoluble.Z.K.Ad.ev_idem, a]), k _ w s (by simp [up_idem_compl, ArtinSoluble.Z.K.Ad.ev_idem, z])⟩

variable (N) in
theorem exists_act : ∃ (α : HomeomorphismAction (Sym₂ N K G) (Ab.invs N S)) (t : C(Ab.invs N S, GL ((Fin N × Fin N) × Fin n) (Af E))),
    (∀ g y, (α.f g y).1 = X.mvMat g.1 (y.1.map (finiteAdeleEmbeddingMap (gal K g.2)))) ∧ ∀ g y,
      t (α.f g y) * part P (GeneralLinearGroup.map (algebraMap E (Af E)) (EisensteinKronecker₂.dual (res N G b (dg (symFst g))))) =
        part P (GeneralLinearGroup.map (algebraMap E (Af E)) (EisensteinKronecker₂.dual (res N G b g))) * t y := by
  obtain ⟨L, cL, r⟩ := ArtinAllFields.Cx.Tr.exists_lift (N := N) h.1.1
  obtain ⟨l, cl, hl⟩ := exists_left N P b
  have r' (g : Sym₂ N K G) (y : Ab.invs N S) := ArtinAllFields.Cx.Tr.Rel.mv X (g := adelicGeneralLinearMap (gal K g.2) (L y)) ((EquivariantOperator.idem_eq_iff g.2 h _ _).2 (r y)) g.1
  have mv := matHom_mv (N := N) b h side
  have sm := matHom_smul (N := N) (P := P) b
  generalize EquivariantOperator.matHom (N := N) P b = u at *
  generalize res N G b = R at *
  obtain ⟨α, hα⟩ : ∃ α : HomeomorphismAction (Sym₂ N K G) (Ab.invs N S), ∀ g y, (α.f g y).1 = X.mvMat g.1 (y.1.map (finiteAdeleEmbeddingMap (gal K g.2))) :=
    ⟨⟨fun g y => ⟨X.mvMat g.1 (y.1.map (finiteAdeleEmbeddingMap (gal K g.2))), (r' g y).invOn⟩, fun _ => Subtype.ext (u.injective (by simp only [mv, map_one, Kron.act_one])),
      fun _ _ _ => Subtype.ext (u.injective (by simp only [mv, map_mul, Kron.act_mul])),
      fun _ => ((continuous_const.matrix_mul (continuous_subtype_val.matrix_map (continuous_finiteAdeleEmbeddingMap _))).matrix_mul continuous_const).subtype_mk _⟩, fun _ _ => rfl⟩
  have ext {A B : Matrix ((Fin N × Fin N) × Fin n) _ (Af E)} (e : ∀ y, A *ᵥ u y = B *ᵥ u y) : A = B := mulVec_injective (funext (u.surjective.forall.2 e))
  have nat (γ : GL ((Fin N × Fin N) × Fin n) E) : ∃ ν : GL _ (Af E), part P (GeneralLinearGroup.map (algebraMap E (Af E)) (EisensteinKronecker₂.dual γ)) = part P ν ∧
      ∀ y, ν.val *ᵥ y = Kron.act P γ y :=
    ⟨mix P (GeneralLinearGroup.map (algebraMap E (Af E)) (EisensteinKronecker₂.dual γ), GeneralLinearGroup.map (algebraMap E (Af E)) γ),
      Lc.part_eq_iff.2 (by simp [val_mix, smul_smul, idem_mul]), fun y => by rw [val_mix, add_mulVec, smul_mulVec, smul_mulVec, Kron.act, ← mulVec_transpose]; rfl⟩
  have dep {a a' : GA K N} (e : idem S • a.val = idem S • a'.val) : part P (Units.map l a) = part P (Units.map l a') := Lc.part_eq_iff.2 <| ext fun y => by
    have := congrArg (idem X.P • ·) e
    simp only [smul_smul, idem_mul, Set.inter_eq_left.2 (X.nonempty.2.1.trans h.wild)] at this
    simp only [smul_mulVec, Units.coe_map, hl, ← sm, up_idem, ← side, ← Matrix.smul_mul, this]
  refine ⟨α, ⟨fun y => part P (Units.map l (L y)), (Lc.continuous_part P).comp ((cl.units_map l).comp cL)⟩, hα, fun g y => ?_⟩
  obtain ⟨ν, e, hν⟩ := nat (R g)
  obtain ⟨ν', e', hν'⟩ := nat (R (dg (symFst g)))
  rw [ContinuousMap.coe_mk, e, e', dep ((r (α.f g y)).symm.trans ((congrArg (idem S • ·) (hα g y)).trans (r' g y))), ← map_mul, ← map_mul]
  refine congrArg _ (Units.ext (ext fun z => ?_))
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, Units.coe_map, Units.coe_map, hν, hν', hl, ← mv, ← mv, hl]
  simp only [Side.mvMat, show dg (symFst g) = ⟨(g.1.1, g.1.1), g.2⟩ from rfl, Units.val_mul, EquivariantOperator.val_adelicGeneralLinearMap_galois, Matrix.map_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram.HomCoordinates₂
