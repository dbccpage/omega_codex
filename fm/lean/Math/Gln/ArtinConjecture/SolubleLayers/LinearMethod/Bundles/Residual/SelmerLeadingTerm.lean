import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.DeterminantTensor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.GaloisDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.CyclesOverArcs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.GaussPointHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.GaloisInvariants
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
open Matrix Lines Function Rep IsLocalRing ArtinSoluble.R.Setting
open ArtinSoluble.R.Red (marksK baseFieldRows)
open PowerSeries (constantCoeff)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa

theorem localise {A O κ : Type} [CommRing A] [CommRing O] [IsLocalRing O] [CommRing κ] (j : A →+* O) (g : O →+* κ) :
    ∃ (P : Type) (_ : CommRing P) (_ : IsLocalRing P) (_ : Algebra A P) (f : P →+* O), (∀ a, f (algebraMap A P a) = j a) ∧
      (∀ a, IsUnit (j a) → IsUnit (algebraMap A P a)) ∧ ∀ F : A →+* PowerSeries κ, (∀ a, constantCoeff (F a) = g (j a)) →
        ∃ G : P →+* PowerSeries κ, G.comp (algebraMap A P) = F ∧ ∀ r, constantCoeff (G r) = g (f r) := by
  let I := (maximalIdeal O).comap j
  have u (a : I.primeCompl) : IsUnit (j a) := not_not.1 a.2
  refine ⟨Localization.AtPrime I, _, inferInstance, _, _, IsLocalization.lift_eq u, fun a h => IsLocalization.map_units _ (⟨a, not_not.2 h⟩ : I.primeCompl), fun F e => ?_⟩
  have v (a : I.primeCompl) : IsUnit (F a) := by rw [PowerSeries.isUnit_iff_constantCoeff, e]; exact (u a).map g
  exact ⟨_, IsLocalization.lift_comp v, RingHom.congr_fun (IsLocalization.ringHom_ext I.primeCompl
    (j := constantCoeff.comp (IsLocalization.lift v)) (k := g.comp (IsLocalization.lift u)) (by ext; simp [e]))⟩

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} (X : R.Slice D) [X.Principal] {B : D.Layer} {Q : Finset D.Probe} (b : Bool)
  (O : Type) {A κ : Type} [CommRing O] [Algebra (Iwasawa X.Λbar D.Γ) O] [CommRing A] [Algebra (Iwasawa X.Λbar D.Γ) A]
  [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] {y : D.Pt X.toSliceRing} (T : KuriharaNumbers.KuriharaLevel D.K)

def BranchTwistedRep : MatRep D.K.toSubgroup (ZMod p) O := ((D.VΓ X.toSliceRing).base O).twist (D.branch O b)

def ψ : Iwasawa X.Λbar (Cl D.K.toSubgroup T.S) →+* Iwasawa X.Λbar D.Γ := (Iwasawa.push X.Λbar (D.toTorus le_rfl T.level.pPlaces_subset)).toRingHom

instance : IsLocalHom (ψ X T) := ⟨(Iwasawa.isLocalHom_push _).1⟩

theorem ψ_of (g : D.GK) : ψ X T (Iwasawa.of X.Λbar (toCl _ T.S g)) = Iwasawa.of X.Λbar (D.toΓ g) := (Iwasawa.push_of ..).trans (by rw [D.toTorus_toCl])

theorem psi_eq_one_of_mem_decomposition (q : D.Probe) (g : D.GK) (h : g.1 ∈ q.w.D) : ψ X T (Iwasawa.of X.Λbar (cl D.K T.S g)) = 1 := by
  rw [cl_coe, ψ_of, show D.toΓ g = 1 from q.toT_eq_one_of_mem_decomposition q.notMem_pPlaces h, MonoidHom.map_one]

theorem isRep : (BranchTwistedRep X b O).IsRep (Iwasawa X.Λbar D.Γ) (pPlaces p) := R.Red.isRep_branch ((VΓ_isRep subset_rfl).base O) b

theorem rep_eq : Tr.rep X.toSliceRing (LagrangianSigns.br O B b) = BranchTwistedRep X b O := congrArg (MatRep.twist _) (MonoidHom.ext fun g => Units.ext (by rw [R.Red.coe_branch B]; rfl))

variable {X O T}

theorem Vb_apply_eq_branch_mul (g i j) : BranchTwistedRep X b O g i j = D.branch O b g * algebraMap _ O (R.Red.TwistedRepOverT X (pPlaces p) g i j) := rfl

theorem Vb_map_algHom (f : O →ₐ[Iwasawa X.Λbar D.Γ] A) : (BranchTwistedRep X b O).map f.toRingHom = BranchTwistedRep X b A := MonoidHom.ext fun g => Matrix.ext fun i j =>
  (f.toRingHom.map_mul ..).trans (congrArg₂ (· * ·) (D.map_branch f.toRingHom b g) (f.commutes _))

theorem univ_map {f : _ →+* O} (h : ∀ a, f a = algebraMap _ O (ψ X T a)) : (D.univ X.V b T.S).map f = BranchTwistedRep X b O := by
  ext g i j
  rw [R.Red.univ_map_apply, h, h, ψ_of, show ψ X T _ = _ from AlgHom.commutes .., Vb_apply_eq_branch_mul, R.Red.VT_apply_eq_of_mul_algebraMap, RingHom.map_mul]

variable (X T) in
theorem univ_diag (g : D.GK) (h : g.1 ∈ D.K1) : ∃ d, D.univ X.V b T.S g = diagonal d ∧ (∀ j, ψ X T (d j) = D.bracket X.toSliceRing (D.wt j g)) ∧
    (D.ξ 0 g = 1 → d 0 = Iwasawa.of X.Λbar (cl D.K T.S g)) := by
  refine ⟨fun j => Iwasawa.of X.Λbar (toCl _ T.S g) * algebraMap X.Λbar _ (X.θ (D.ξ j g)), Matrix.ext fun i j => ?_, fun j => ?_, fun e => by simp [e]⟩
  · refine (R.Red.univ_map_apply (X := X) (S := T.S) (.id _) b g i j).trans ?_
    rw [show X.V g = _ from Eq.trans (by rw [R.Slice.V_eq]) (D.V_K1 X.θ h)]
    by_cases e : i = j <;> simp [e, branch_Kω, D.K1_le_Kω h]
  · rw [RingHom.map_mul, ψ_of, show ψ X T _ = _ from AlgHom.commutes .., PointWeights.wt_eq j g.2, PointWeights.bracket_apply, mul_comm]; rfl

theorem det_unit (u : ∀ a ∉ y.asIdeal, IsUnit (algebraMap _ O a)) {w} (h : D.Harmless y w) (φ : D.GK) (f : w.IsFrob D.K φ) : IsUnit (1 - BranchTwistedRep X b O φ).det := by
  have := u _ (((harmless_iff le_rfl h.good.1 f).1 h).det_notMem (D.branch_sq b φ))
  rw [RingHom.map_det, RingHom.map_sub, RingHom.map_one] at this
  rw [← Vb_map_algHom b (Algebra.ofId _ O)]; exact this

theorem exists_harmless (h : D.MemOpenSet y) : ∃ w, D.Harmless y w := by
  obtain ⟨z, m, -, k⟩ := h.exists_isHarmlessFrobenius (one_mem _) D.K
  rw [one_mul] at k
  obtain ⟨U, hU⟩ : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ x ∈ U, D.IsHarmlessFrobenius y (z * x) :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((isOpen_isHarmlessFrobenius y).preimage (continuous_const_mul z)) (show D.IsHarmlessFrobenius y (z * 1) by simpa)
  obtain ⟨q, o, -, -, n, -, -, -, H⟩ := ArtinSoluble.chebotarev (K := D.K) (isLevel_pPlaces _).1 m (Set.countable_singleton U.toOpenSubgroup)
  have := H _ rfl
  exact ⟨q.w, IsHarmlessFrobenius.harmless (by simpa using hU (z⁻¹ * q.φ) (by tauto)) (by simpa using n 1) o.isFrob.mem_D⟩

variable (O) [IsLocalization.AtPrime O y.asIdeal] [IsLocalRing O] (s : B.Sufficient y Q)

theorem ker (a) (h : algebraMap _ (ResidueField O) a = 0) : a ∈ y.asIdeal :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff O y.asIdeal a).1 ((residue_eq_zero_iff _).1 h)

theorem Vb_base_residueField : (BranchTwistedRep X b O).base (ResidueField O) = BranchTwistedRep X b (ResidueField O) := Vb_map_algHom b ⟨algebraMap O (ResidueField O), fun _ => rfl⟩

theorem reg (C : Type) [CommRing C] [CharP C p] [Algebra C O] {w} (h : D.NoInv y w) :
    localInv ((BranchTwistedRep X b O).base (ResidueField O)).lin w = ⊥ ∧ localInv (((BranchTwistedRep X b O).base (ResidueField O)).tate C).lin w = ⊥ := by
  have n : D.Near y (BranchTwistedRep X b (ResidueField O)) := (near_VΓ _ (ker O)).twist_ω fun _ => D.branch_Kω b
  rw [Vb_base_residueField]
  exact ⟨n.localInv_eq_bot h le_rfl, (n.tate C).localInv_eq_bot h le_rfl⟩

include s

theorem lined : (BranchTwistedRep X b O).Lined (Iwasawa X.Λbar D.Γ) (D.side true) (pPlaces p) (pPlaces p \ (D.side true).P) (marksK Q) (baseFieldRows O Q) := by
  have l := (SelmerSummand.tw₀ X.toSliceRing O).linedK true s.splits fun q m j n => by
    have := (IsLocalization.AtPrime.isUnit_to_map_iff O y.asIdeal _).2 (simple_iff.1 (s.simple q m) j n)
    rwa [RingHom.map_sub, RingHom.map_one] at this
  refine ⟨l.odd, l.bal, isRep X b O, l.new, fun q => ?_⟩
  rw [BranchTwistedRep, MatRep.twist_apply, D.branch_Kω b (by rw [R.Red.inK_frobenius]; exact D.K1_le_Kω q.1.φ_mem_K1), Units.val_one, one_smul]; exact l.line q

theorem point : ((BranchTwistedRep X b O).base (ResidueField O)).IsBundlePoint (Iwasawa X.Λbar D.Γ) (pPlaces p) (marksK Q) fun i => algebraMap O _ ∘ baseFieldRows O Q i := by
  have : CharP (ResidueField O) p := CharP.of_ringHom_of_ne_zero (algebraMap (Iwasawa X.Λbar D.Γ) _) p (Fact.out : p.Prime).ne_zero
  rw [Vb_base_residueField, SelmerSummand.rows_map]
  exact Rep.Free.pointK ⟨s.inU, near_VΓ _ (ker O), (VΓ_isRep subset_rfl).base _, (R.Moduli.rowFixed_VΓ D _).map _,
    fun s => s.splits.lined_VΓ _ D.K_le_E fun q m j n => Ne.isUnit (mt (ker O _) (simple_iff.1 (s.simple q m) j n)), fun s => s.isBundlePoint_field _ (ker O)⟩ s

variable {b O} {z : Q ⊕ Fin (rK D) → D.K.toSubgroup → ZMod p → O} (h : IsBasis (Iwasawa X.Λbar D.Γ) (marksK Q) (BranchTwistedRep X b O) (baseFieldRows O Q) z)
  {S : Set (Place p)} (hS : Tame D.K S) (hQ : IsNew D.K S (marksK Q)) (g : O →ₐ[Iwasawa X.Λbar D.Γ] κ)

variable (z) in
def pv (g : O →+* κ) (c : Fin (rK D) → Chain D.K κ (ZMod p)) := AlternatingShuffle.vec ((mat (inertiaFrobeniusChains D.K (marksK Q) (baseFieldRows O Q)) z).map g) (mat c fun j x => g ∘ z j x)

include h hS hQ

theorem num_eq (N : LModel (Iwasawa X.Λbar D.Γ) (BranchTwistedRep X b O) S (marksK Q)) : ∃ u : Oˣ, ∀ c, (∀ i, c i ∈ cycles (BranchTwistedRep X b O)) → ∀ J,
    g.toRingHom (N.num (marksK Q) (baseFieldRows O Q) c J) =
      g.toRingHom u * Tr.eul (BranchTwistedRep X b κ) (S \ pPlaces p) * pv z g.toRingHom (fun i => Chain.map g.toRingHom (c i)) (Charts.sel J) := by
  have : IsDomain O := IsLocalization.isDomain_of_atPrime O y.asIdeal
  have L := lined b O s
  obtain ⟨w, hw⟩ := exists_harmless s.inU
  have lv := (isLevel_pPlaces D.K.toSubgroup).union (Place.isPrimeSet_prime _ w)
  have hl : ∀ v ∈ (pPlaces p ∪ w.prime D.K) \ pPlaces p, D.Harmless y v := fun v m => by
    obtain ⟨g, k, rfl⟩ := m.1.resolve_left m.2; exact hw.smul (D.setting_le_conjugationFixedField k)
  refine ((h.comp (.sumComm ..)).det L lv (fun v m => reg b O _ (hl v m).noInv)
    (fun v m => det_unit b (fun a => (IsLocalization.AtPrime.isUnit_to_map_iff O y.asIdeal a).2) (hl v m))
    ⟨hS.odd, hS.complex, lv, w, .inr ⟨1, one_mem _, one_smul ..⟩, hw.good.1⟩
    { hQ with not_mem q m := q.1.not_good (hl _ ⟨m, q.1.notMem_pPlaces⟩).good } hS.level hQ N).imp fun u e c hc J => ?_
  rw [Point.num_eq, e _ (Point.rows_closed L.rep L.new L.line hc J), RingHom.map_mul, RingHom.map_mul,
    eul_map _ (hS.level.1.diff (isLevel_pPlaces _).stable), Vb_map_algHom, rows_eq, pv, ← mat_map, RingHom.map_det, AlternatingShuffle.vec, ← det_submatrix_equiv_self (.sumComm ..)]
  refine congrArg _ (congrArg det ?_)
  ext (i | i) (j | j) <;> rfl

theorem arc (eT : S ∪ primes D.K (marksK Q) = T.S)
    (M : GModel (K := D.K) (Iwasawa X.Λbar (Cl D.K.toSubgroup T.S)) (D.univ X.V b T.S) T.S (T.S \ pPlaces p) (Fin (rK D))) :
    ∃ u : Oˣ, ∀ F : _ →+* PowerSeries κ, (∀ r, constantCoeff (F r) = algebraMap _ κ (ψ X T r)) → ∀ α β : Q → κ,
      (∀ q : Q, F (Iwasawa.of X.Λbar (cl D.K T.S q.1.τ)) = 1 + .C (α q) * .X) → (∀ q : Q, F (Iwasawa.of X.Λbar (cl D.K T.S q.1.φ)) = 1 - .C (β q) * .X) →
      ∀ c, (∀ i, c i ∈ cycles (K := D.K) ((D.univ X.V b T.S).map F)) → Expansion.Lead (Fintype.card Q) (M.detAt F c) (Expansion.form (fun J =>
        g.toRingHom u * Tr.eul (BranchTwistedRep X b κ) (S \ pPlaces p) * pv z g.toRingHom (fun i => Chain.map (constantCoeff (R := κ)) (c i)) (Charts.sel J)) α β) := by
  have : CA.IsCNL (Iwasawa X.Λbar (Cl D.K.toSubgroup T.S)) := {}
  obtain ⟨P, _, _, _, f, hf, un, lift⟩ := localise ((algebraMap _ O).comp (ψ X T)) g.toRingHom
  have dg (x : D.GK) (m : x.1 ∈ D.K1) : ∃ d, (D.univ X.V b T.S).base P x = diagonal d ∧ (∀ j, D.wt j x ∉ D.ptKer y → IsUnit (d j - 1)) ∧
      (D.ξ 0 x = 1 → d 0 = algebraMap _ P (Iwasawa.of X.Λbar (cl D.K T.S x))) := by
    obtain ⟨d, d1, d2, d3⟩ := univ_diag X b T x m
    refine ⟨_, by rw [MatRep.map_apply, d1]; exact diagonal_map (RingHom.map_zero _), fun j n => ?_, fun e => congrArg _ (d3 e)⟩
    have := un (d j - 1) ((IsLocalization.AtPrime.isUnit_to_map_iff O y.asIdeal _).2 (by rw [RingHom.map_sub, d2, RingHom.map_one]; exact mt mem_ptKer.2 n))
    rwa [RingHom.map_sub, RingHom.map_one] at this
  obtain ⟨N, H⟩ := lead_detAt (R := P) hS hQ eT (R.Red.univ_isRep (X := X) T.level.2 b) (fun v m j => by
      obtain ⟨x, x1, x2, x3⟩ := s.inU.noInv v m j
      obtain ⟨d, e, u, -⟩ := dg ⟨x, D.K1_le_K x2⟩ x2
      obtain ⟨a, ha⟩ := (u j x3).exists_left_inv
      exact ⟨⟨x, D.K1_le_K x2⟩, Pi.single j a, x1, by rw [e, ← diagonal_one, diagonal_sub, single_vecMul_diagonal, ha]⟩)
    M f (ψ X T) hf (univ_map b (f := f.comp (algebraMap _ P)) hf) (l := baseFieldRows P Q)
    (X := fun q => algebraMap _ P (Iwasawa.of X.Λbar (cl D.K T.S q.1.τ)) - 1) (Y := fun q => 1 - algebraMap _ P (Iwasawa.of X.Λbar (cl D.K T.S q.1.φ)))
    (fun ⟨q, m⟩ => by
      obtain ⟨t, t1, -, t3⟩ := dg q.τK q.τ_mem_K1
      obtain ⟨d, d1, d2, d3⟩ := dg q.φK q.φ_mem_K1
      rw [R.Red.inK_frobenius, R.Red.inK_tau, t1, d1]
      refine .of_diagonal 0 ((t3 ?_).trans (add_sub_cancel ..).symm) ((d3 q.ξ_zero_φ).trans (sub_sub_cancel ..).symm) fun j n => d2 j ?_
      · exact congrArg Prod.fst ((PointWeights.wt_eq 0 q.τK.2).symm.trans (PointWeights.wt_unram 0 q.notMem_pPlaces q.isDeep.isTau.1.1 q.τK.2))
      · rw [PointWeights.wt_eq j q.φK.2, show D.toΓ q.φK = 1 from q.toT_eq_one_of_mem_decomposition q.notMem_pPlaces q.isDeep.isFrob.mem_D]; exact s.simple q m j n)
    (fun ⟨q, _⟩ => by
      have k (x m) := (hf _).trans ((congrArg (algebraMap _ O) (psi_eq_one_of_mem_decomposition X T q x m)).trans (RingHom.map_one _))
      simp only [f.map_sub, f.map_one, sub_eq_zero]
      exact ⟨k q.τK (q.w.I_le_D q.isDeep.isTau.1.1), (k q.φK q.isDeep.isFrob.mem_D).symm⟩) g.toRingHom
  rw [SelmerSummand.rows_map] at H
  refine (num_eq s h hS hQ g N).imp fun u e F hF α β hα hβ => ?_
  obtain ⟨F, rfl, k⟩ := lift F fun r => (hF r).trans (g.commutes _).symm
  simp only [RingHom.comp_apply] at hα hβ
  exact H _ (fun J => ((mat (inertiaFrobeniusChains D.K (marksK Q) (baseFieldRows O Q)) z).map g.toRingHom).submatrix (Charts.sel J) id)
    (LinearMap.pi fun j => (Point.evₗ D.K κ (ZMod p)).flip fun x => g.toRingHom ∘ z j x) e F k α β
    (fun q => ⟨.C (α q), by simp [hα, mul_comm], by simp⟩) fun q => ⟨.C (β q), by simp [hβ, mul_comm], by simp⟩

end ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
