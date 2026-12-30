import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.DominantTwistsAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.TwistPolynomials.GaloisInvariance
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceDominantTwists
open Function Charts
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O K K' : Type} [CommRing O] [Field K] [Field K'] {M : Meas X} {Q : Finset D.Probe}
  {y : Gen X} {S S' : LagrangianBundles.Lev D} {T T' : KuriharaNumbers.KuriharaLevel D.K}
  {G H J : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommGroup J] [TopologicalSpace J] [IsFiniteZpModule p J] {E : Edge p G} {E' : Edge p H} {E'' : Edge p J}

theorem map_comp {φ ψ χ} (a : E.IsHom E' φ) (b : E'.IsHom E'' ψ) (c : E.IsHom E'' χ) (e : ∀ g, ψ (φ g) = χ g) :
    (Edge.map b (.id X.Λ)).comp (Edge.map a (.id X.Λ)) = Edge.map c (.id X.Λ) := by
  obtain rfl : ψ.comp φ = χ := DFunLike.ext _ _ e
  exact RingHom.ext fun x => by rw [RingHom.comp_apply, Edge.map_map (h := a) (f := .id _) b _ c x]; simp only [RingHom.id_comp]
theorem map_self {φ} (h : E.IsHom E φ) (e : ∀ g, φ g = g) (f : _ →+* O) : f.comp (Edge.map h (.id X.Λ)) = f := by
  obtain rfl : φ = .id G := DFunLike.ext _ _ e
  exact RingHom.ext fun a => congrArg f (Edge.map_id_injective X.Λ h (RingHom.congr_fun (map_comp h h h e) a))
theorem map_algebraMap_iwasawa {φ} (h : E.IsHom E' φ) (a : Iwasawa X.Λ G) : Edge.map h (.id X.Λ) (algebraMap _ _ a) = algebraMap _ _ (Iwasawa.push X.Λ φ a) := by simp
theorem map_coef {φ} (h : E.IsHom E' φ) (f : _ →+* O) : ((f.comp (Edge.map h (.id X.Λ))).comp (algebraMap (Iwasawa X.Λ G) _)).comp (algebraMap X.Λ _) =
    (f.comp (algebraMap (Iwasawa X.Λ H) _)).comp (algebraMap X.Λ _) := RingHom.ext fun a => by simp only [RingHom.comp_apply, map_algebraMap_iwasawa, AlgHom.commutes]
theorem coef_proj (h : S.S ⊆ T.S) (j : _ →+* O) : KuriharaNumbers.BoundaryTwist.coef ⟨T, j.comp (proj X h)⟩ = j.comp (algebraMap X.Λ _) := (map_coef (isHom_proj h) j).trans (RingHom.comp_assoc ..)

theorem cl_map {K : Subgroup (𝔾 p)} {S T} (h : S ⊆ T) (g) : Cl.map (le_refl K) h (toCl K T g) = toCl K S g := by
  simpa only [cl_coe] using Cl.map_cl (le_refl K) h g.2
theorem classToTorus_map_toCl {S T} (h : S ⊆ T) (g) : (D.classGroupToMinusQuotient S).comp (Cl.map le_rfl h) (toCl _ T g) = D.toT S g := by simp [cl_map]
theorem proj_lower (h : S.S ⊆ T.S) (le : T ≤ T') : (proj X h).comp (KuriharaNumbers.lower le) = proj X (h.trans le) :=
  map_comp _ _ _ ((toCl_surjective _ _).forall.2 fun g => by rw [cl_map, classToTorus_map_toCl, classToTorus_map_toCl])
theorem res_proj (le : S ≤ S') (h : S'.S ⊆ T.S) : (LagrangianBundles.Lev.res X.Λ le).comp (proj X h) = proj X (Set.Subset.trans le h) :=
  map_comp _ _ _ ((toCl_surjective _ _).forall.2 fun g => by rw [classToTorus_map_toCl, classToTorus_map_toCl]; rfl)
theorem raise_self (x : Pt X O) : (x.raise le_rfl).f = x.f := map_self _ ((toCl_surjective _ _).forall.2 (cl_map _)) _
theorem to_K (x : Pt X O) : x.to .K 1 = x.tw := (KuriharaNumbers.BoundaryTwist.mul_one _).trans (congrArg (KuriharaNumbers.BoundaryTwist.mk x.T.lv) (raise_self x))

def From (x : Pt X O) (S : LagrangianBundles.Lev D) : Prop := ∃ (h : S.S ⊆ x.T.S) (j : _ →+* O), x.f = j.comp (proj X h)
theorem From.raise {x : Pt X O} {T} (le : x.T ≤ T) : From x S → From (x.raise le) S := fun ⟨h, j, e⟩ =>
  ⟨h.trans le, j, by dsimp only; rw [e, RingHom.comp_assoc, proj_lower]⟩
theorem From.ker {f : _ →+* O} (a : From ⟨y.x.T, f⟩ S) (c : y.Covers S) (r) (e : y.x.f r = 0) : f r = 0 := by
  obtain ⟨_, j, k : f = j.comp (proj X c.le)⟩ := a
  rw [k, RingHom.comp_apply, c.ker r e, RingHom.map_zero]

variable (X E) in
theorem axis [IsMulTorsionFree G] : (X.𝔓.map (algebraMap X.Λ (E.𝔸 X.Λ))).IsPrime ∧ (X.𝔓.map (algebraMap X.Λ (E.𝔸 X.Λ))).comap (algebraMap _ _) = X.𝔓 ∧
    ∀ g : G, g ≠ 1 → ∀ P : Polynomial X.Λ, P.coeff 0 = 1 → algebraMap _ _ (P.aeval (Iwasawa.of X.Λ g)) ∉ X.𝔓.map (algebraMap X.Λ (E.𝔸 X.Λ)) := by
  obtain ⟨A, _, _, _, _, _, π, _, g, -, i, e⟩ := Edge.exists_image p (Ideal.Quotient.mk X.𝔓)
  have := i.isDomain g
  rw [← X.𝔓.mk_ker, e, RingHom.ker_comp_of_injective _ i, ← E.ker_spec]
  have k (a : Iwasawa X.Λ G) : algebraMap _ _ a ∈ RingHom.ker (E.spec π) ↔ Iwasawa.mapCoeff G π a = 0 := by
    rw [← map_eq_zero_iff _ E.algebraMap_injective]; simp [Edge.spec]
  refine ⟨RingHom.ker_isPrime _, Ideal.ext fun a => (k (algebraMap _ _ a)).trans ⟨fun h => by simpa using congrArg (Iwasawa.aug A G) h, by simp +contextual⟩, fun g n P c => ?_⟩
  rw [k, Polynomial.map_aeval_eq_aeval_map (φ := π) (RingHom.ext (by simp)), Iwasawa.mapCoeff_of]
  exact open ArtinSoluble.G ArtinSoluble.G.Calc in aeval_ne_zero (fun h => n h.eq_one') (by simp [c])

theorem proj_aeval (h : S.S ⊆ T.S) {φ} (n : D.IsNontrivialInGamma φ) (P : Polynomial X.Λ) : ∃ g : D.T S.S, g ≠ 1 ∧
    proj X h (algebraMap _ _ (P.aeval (Iwasawa.of X.Λ (cl D.K T.S φ)))) = algebraMap _ _ (P.aeval (Iwasawa.of X.Λ g)) :=
  ⟨D.toT _ ⟨φ, n.1⟩, fun e => n.2 ((congrArg (D.TorusToGamma S.level.pPlaces_subset) e).trans (map_one _)), (map_algebraMap_iwasawa (isHom_proj h) _).trans
    (by rw [← Polynomial.aeval_algHom_apply, Iwasawa.push_of, cl_of_mem n.1, classToTorus_map_toCl])⟩

theorem eval_ne (c : y.Covers S) {φ} (n : D.IsNontrivialInGamma φ) {P : Polynomial X.Λ} (h : P.coeff 0 ≠ 0) : P.eval₂ y.x.tw.coef (y.x.tw.ch φ) ≠ 0 := fun z => by
  obtain ⟨g, n, e⟩ := proj_aeval c.le n P
  exact open ArtinSoluble.G ArtinSoluble.G.Calc in aeval_ne_zero (fun h => n h.eq_one') h ((map_eq_zero_iff _ S.edge.algebraMap_injective).1
    (e.symm.trans (c.ker _ ((P.hom_eval₂ _ y.x.tw.iwasawaTwist _).trans z))))

theorem atK (s : (⊤ : D.Layer).Splits Q) {x : Pt X O} (h : x.Thru Q) (b) : At b .K x 1 (lnK Q) := at_K (L := ⟨D.K, .inl rfl⟩) ⟨s.1, fun _ _ => inf_le_right⟩ h b

variable (M Q) in
def all (x : Pt X O) (k : Bool × Bool × Finset Q) : O := M.BaseFieldPolynomials k.1 x Q k.2.1 k.2.2

theorem all_map [IsLocalRing O] (hM : M.Laws) (s : (⊤ : D.Layer).Splits Q) {x : Pt X O} (n : x.Near) (h : x.Thru Q) (r : M.Reg x) (j : O →+* K) :
    j ∘ all M Q x = all M Q (x.map j) := funext fun k => by
  have := hM.A_map n (atK s h k.1) k.2.1 (by rw [to_K]; exact r _ _) j fun _ _ => rfl
  rw [show j ∘ (1 : 𝔾 p → O) = 1 from funext fun _ => j.map_one] at this
  exact (congrFun this k.2.2).symm

theorem all_spec (hM : M.Laws) (s : (⊤ : D.Layer).Splits Q) {T : SliceModulus D} (f : _ →+* K) (f' : _ →+* K') (r : M.Reg ⟨T, f'⟩) (k : ∀ a, f a = 0 → f' a = 0)
    (n : Pt.Near ⟨T, f'⟩) (h : Pt.Thru ⟨T, f⟩ Q) : ArtinSoluble.G.Spec (all M Q ⟨T, f⟩) (all M Q ⟨T, f'⟩) := by
  obtain ⟨S, _, g, rfl, rfl⟩ := exists_common_localRing_of_dominates f f' k
  have e {K : Type} [Field K] := all_map (K := K) hM s (x := ⟨T, g⟩) (fun a m => S.unit _ (n a m).ne_zero) (fun q m => S.inj ((h q m).trans S.i.map_one.symm))
    fun t b => S.unit _ (r t b).ne_zero
  exact S.spec fun k => ⟨_, congrFun (e S.i) k, congrFun (e S.f) k⟩

theorem up (hM : M.Laws) {z : Gen X} (a : From z.x S) (c : y.Covers S) (e : z.x.T = y.x.T) (r : M.Reg z.x) :
    M.Reg y.x ∧ ∀ Q, (⊤ : D.Layer).Splits Q → y.x.Thru Q → M.Universal z Q → M.Universal y Q := by
  have n := z.near
  obtain ⟨Ω, V, ⟨T, f⟩, _, ax⟩ := z
  obtain rfl : T = y.x.T := e
  have k (u) (e : y.V.red (y.x.f u) = 0) : V.red (f u) = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j : _ →+* V.O, f = j.comp (proj X c.le) := a.2
    exact (Ideal.map_le_iff_le_comap (K := RingHom.ker (V.red.comp j))).2 (fun a h => (congrArg V.red (RingHom.congr_fun (coef_proj c.le j) a)).symm.trans ((ax a).2 h)) (c.red u e)
  have ry : M.Reg y.x := fun t b => (y.V.isUnit_iff _).2 (mt (k _) ((r t b).map V.red).ne_zero)
  refine ⟨ry, fun Q s th u H sk P z => ?_⟩
  have sp : ArtinSoluble.G.Spec (y.V.red ∘ all M Q y.x) (V.red ∘ all M Q ⟨_, f⟩) := by
    rw [all_map hM s y.near th ry, all_map hM s n (Pt.Anti.thru ⟨S, a⟩ Q) r]
    exact all_spec hM s _ _ (fun t b => (r t b).map V.red) k (fun a h => (n a h).map V.red) fun q h => (congrArg y.V.red (th q h)).trans (map_one _)
  exact transfer p P (fun H sk => u H sk P (sp P z)) H sk
end ArtinSoluble.L.SliceTheory.SliceDominantTwists
