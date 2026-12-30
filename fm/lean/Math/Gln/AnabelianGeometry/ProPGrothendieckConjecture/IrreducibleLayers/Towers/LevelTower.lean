import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.OpenImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.ClosedCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.FiniteIndexSubgroups

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology IntermediateField ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (α : H →* MulAut Y.Q) (cα : Continuous fun z : H × Y.Q => α z.1 z.2)
include cα
theorem exists_subgroup_acting_by_character (χ : H →* ℤ_[p]ˣ) (cχ : Continuous χ) : ∃ S : Subgroup H, IsClosed (S : Set H) ∧
    ∀ h, h ∈ S ↔ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (α h ∘ Y.a) (α h ∘ Y.b) l m = χ h * om p Y.a Y.b l m := by
  obtain ⟨A, _, _, _, _, _, K, J, S, ki, lift, -, cS, hS, into, -⟩ := f1_aut Y
  obtain ⟨k, rfl⟩ : ∃ k : H →* A, K.comp k = α := by
    choose k0 h0 using fun e => (lift (α e)).1 (cα.comp (Continuous.prodMk_right e))
    exact ⟨.mk' k0 fun u v => ki (by rw [map_mul, h0, h0, h0, map_mul]), MonoidHom.ext h0⟩
  have ck : Continuous k := into H k fun x => cα.comp (f := fun e => (e, x)) (by fun_prop)
  exact ⟨S.comap (k.prod χ), cS.preimage (ck.prodMk cχ), fun h => hS _ _⟩
variable [CompactSpace H] (D : Subgroup H) (cD : IsClosed (D : Set H))
include cD
theorem irreducibleOnCofinalLayers_and_discrete_centralizer (og : OneLayerGivesAllLayers) (z1 : Z1) (fi : IrreducibleLayersFiniteIndex) [D.Normal] (inn : MulAut.conj.range ≤ D.map α) (g1 : G1 p (cs (D.map α))) (h : H) (u : ℤ_[p]ˣ) (hu : ¬ IsOfFinOrder u)
    (h2 : ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (α h ∘ Y.a) (α h ∘ Y.b) l m = u * om p Y.a Y.b l m) :
    IrreducibleOnCofinalLayers p (cs (D.map α)) ∧ ∃ N : OpenSubgroup Y.Q, ∀ c, CentralizesModuloInner (D.map α) c → (∀ q, (c q)⁻¹ * q ∈ N) → c ∈ MulAut.conj.range := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 cD.isCompact
  have G := og p Y D (α.comp D.subtype) (cα.comp (continuous_subtype_val.prodMap continuous_id))
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at G
  have gl := (G inn).2 (α h) (Subgroup.le_normalizer_map α ⟨h, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) u (cα.comp (Continuous.prodMk_right h)) hu h2 g1
  obtain ⟨A, _, _, _, _, _, K, ki, kc, -, into⟩ := exists_compact_continuous_aut_group (endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf)
  obtain ⟨k, ck, hk⟩ := into H α cα
  obtain ⟨J, -, hJ⟩ := into Y.Q MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)
  have : CompactSpace (D.map k) := isCompact_iff_compactSpace.1 (cD.isCompact.image ck)
  have c1 : Continuous fun z : D.map k × Y.Q => K.comp (D.map k).subtype z.1 z.2 := kc.comp (continuous_subtype_val.prodMap continuous_id)
  obtain ⟨S, a, b⟩ := exists_subgroup_acting_by_character Y _ c1 1 continuous_const
  have e : (K.comp (D.map k).subtype).range = D.map α := by rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_map, show K.comp k = α from MonoidHom.ext hk]
  have := (centralizer_discrete_and_Gl_open_subgroup Y (J.codRestrict (D.map k) fun q => (inn ⟨q, rfl⟩).imp fun d r => ⟨r.1, ki ((hk d).trans (r.2.trans (hJ q).symm))⟩) z1 fi _ c1 hJ (e ▸ gl) S a b).1
  exact ⟨gl, e ▸ this⟩
omit cD in
theorem exists_tower_of_level (hif : IrreducibleLayersCriterion) (fi : IrreducibleLayersFiniteIndex) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (sK : IsSubPadic p K) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (ι : Nonempty (Ω →+* Qb p)) (ρ : H →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) (cρ : Continuous ρ) (hD : ∀ d ∈ D, ρ d ∈ Ge _) (gl : IrreducibleOnCofinalLayers p (cs (D.map α))) (S : Subgroup H) (cS : IsClosed (S : Set H))
    (oS : IsOpen (S.map ρ : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) (hS : ∀ h, h ∈ S ↔ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
      om p (α h ∘ Y.a) (α h ∘ Y.b) l m = (cyclotomicCharacter Ω p (ρ h).toRingEquiv : ℤ_[p]ˣ) * om p Y.a Y.b l m) (R : OpenSubgroup H)
    (r1 : ∀ y, ∃ d ∈ D, d ∈ R ∧ ρ d = 1 ∧ α d = MulAut.conj y) (r2 : ∀ h ∈ R, ρ h = 1 → α h ∈ MulAut.conj.range)
    (r3 : ∀ (s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) (n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)), n.IsMaximal → (∀ y z, z.1 = s y.1 → z - y ∈ n) → ∃ h ∈ R, ρ h = s ∧ α h = 1) :
    ∃ T : BranchedGaloisCover Ω Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup H, ∀ h ∈ U, ∃ τ, T.LiesOverWithActionFixing (ρ h) τ (α h) B := by
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨G, _, _, _, _, _, L, ki, kc, -, into⟩ := exists_compact_continuous_aut_group (endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf)
  obtain ⟨k, ck, hk⟩ := into H α cα
  obtain ⟨J, cJ, hJ⟩ := into Y.Q MulAut.conj (show Continuous fun z : Y.Q × Y.Q => z.1 * z.2 * z.1⁻¹ by fun_prop)
  have o1 := isOpen_map_inf_of_isOpen_map ρ cρ S R cS R.isOpen oS
  have s1 : ∀ h ∈ R, ρ h = 1 → h ∈ S := fun h m e => (hS h).2 fun l l' _ _ => by
    obtain ⟨y, a⟩ := r2 h m e
    rw [e, ← a, show (1 : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω).toRingEquiv = (1 : RingAut Ω) from rfl, map_one]
    simp [om]
  have s2 : ∀ h ∈ R, ρ h ∈ (S ⊓ R.toSubgroup).map ρ → h ∈ S ⊓ R.toSubgroup := fun h m ⟨t, a, e⟩ =>
    ⟨by simpa using mul_mem (s1 (h * t⁻¹) (mul_mem m (inv_mem a.2)) (by simp [e])) a.1, m⟩
  have s3 : S ⊓ R.toSubgroup ≤ S := inf_le_left
  have s4 : S ⊓ R.toSubgroup ≤ R := inf_le_right
  generalize S ⊓ R.toSubgroup = N at o1 s2 s3 s4
  have oN : IsOpen (N : Set H) := Subgroup.isOpen_mono (H₁ := R.toSubgroup ⊓ (N.map ρ).comap ρ) (fun h m => s2 h m.1 m.2) (R.isOpen.inter (o1.preimage cρ))
  let M := N.map (k.prod ρ)
  have : CompactSpace M := isCompact_iff_compactSpace.1 ((N.isClosed_of_isOpen oN).isCompact.image (ck.prodMk cρ))
  let m : N →* M := ((k.prod ρ).comp N.subtype).codRestrict M fun n => ⟨n, n.2, rfl⟩
  have cm : Continuous m := ((ck.prodMk cρ).comp continuous_subtype_val).subtype_mk _
  have ms : Function.Surjective m := fun ⟨_, n, a, rfl⟩ => ⟨⟨n, a⟩, rfl⟩
  let j : Y.Q →* M := (J.prod 1).codRestrict M fun y => let ⟨d, _, a, b, c⟩ := r1 y; ⟨d, s2 d a (b ▸ one_mem _), Prod.ext (ki ((hk d).trans (c.trans (hJ y).symm))) b⟩
  let π : M →* _ := (MonoidHom.snd _ _).comp M.subtype
  let κ : M →* _ := L.comp ((MonoidHom.fst _ _).comp M.subtype)
  have km : ∀ n, κ (m n) = α n := fun n => hk n
  have kj : ∀ y, κ (j y) = MulAut.conj y := hJ
  have ij : Function.Injective j := (injective_iff_map_eq_one _).2 fun y e => eq_one_of_centralizes_openSubgroup Y ⊤ y fun v _ => mul_inv_eq_iff_eq_mul.1 (by
    rw [← MulAut.conj_apply, ← kj, e, map_one]; rfl)
  have hκ : ∀ e y, j (κ e y) = e * j y * e⁻¹ := fun e y => Subtype.ext (Prod.ext (ki (MulEquiv.ext fun x => by
    show κ (j _) x = κ (e * j y * e⁻¹) x
    simp [kj])) (show 1 = π (e * j y * e⁻¹) by rw [map_mul, map_mul, show π (j y) = 1 from rfl]; simp))
  obtain ⟨-, T, t1, t2⟩ := (irreducibleOnCofinalLayers_of_relIndex_eq_zero hif sK A ι Y (j := j) (π := π) (κ := κ) ⟨(cJ.prodMk continuous_const).subtype_mk _, ij, continuous_snd.comp continuous_subtype_val,
    Subgroup.isOpen_mono (by rintro _ ⟨n, a, rfl⟩; exact ⟨m ⟨n, a⟩, rfl⟩) o1, le_antisymm (ms.forall.2 fun n a => (r2 n (s4 n.2) a).imp fun y b =>
      Subtype.ext (Prod.ext (ki ((hJ y).trans (b.trans (hk n).symm))) a.symm)) (by rintro _ ⟨y, rfl⟩; rfl), hκ⟩ (by
      rintro s ⟨n, a, b⟩ ⟨e, c⟩
      obtain ⟨e, rfl⟩ := ms e
      obtain ⟨h, u, v, w⟩ := r3 s n a b
      exact ⟨m ⟨h, s2 h u ⟨e, e.2, c.trans v.symm⟩⟩, v, (km _).trans w⟩) (ms.forall.2 fun n c a => by
      obtain rfl : c = α n := funext fun y => ij ((a y).trans (by rw [← km, hκ]))
      exact (hS n).1 (s3 n.2)) _ rfl).1 (Gl_of_relIndex_ne_zero_of_conj_range_le g0_holds fi Y (D.map α) _ (by rintro _ ⟨d, -, rfl⟩; exact cα.comp (Continuous.prodMk_right d))
      (by rintro _ ⟨y, rfl⟩; exact (r1 y).imp fun d r => ⟨r.1, r.2.2.2⟩) (by rintro _ ⟨y, rfl⟩; exact ⟨j y, one_mem (Ge _), kj y⟩) (fun z => by
      rw [← Subgroup.relIndex_comap] at z
      have z' := Subgroup.relIndex_eq_zero_of_le_left (H := N ⊓ D) (fun e a => by exact ⟨m ⟨e, a.1⟩, hD e a.2, km _⟩) z
      rw [Subgroup.inf_relIndex_right] at z'
      have := N.quotient_finite_of_isOpen oN
      exact N.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero z')) gl)
  refine ⟨T, t1, fun B => ?_⟩
  obtain ⟨U, hU⟩ := t2 B
  refine ⟨⟨(U.toSubgroup.comap m).map N.subtype, oN.isOpenMap_subtype_val _ (U.isOpen.preimage cm)⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, a⟩ := hU _ he
  rw [km] at a
  exact ⟨τ, a⟩
end ProPGrothendieck.IR
