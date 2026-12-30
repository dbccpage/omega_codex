import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualTwist
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField em)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.H.s
open TotallyRealModularity.Se TotallyRealModularity.Sm TotallyRealModularity.SerreFontaineMazurTraces TotallyRealModularity.NebentypusTeichmullerLift
section
variable {l : ℕ} [Fact l.Prime]

theorem dual_eq_map_invTranspose (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) (g : G) :
    KhareWintenbergerLifts.dl i r g = Matrix.GeneralLinearGroup.map i (HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (r g)) := Units.ext rfl

theorem invTranspose_one₂ {K : Type} [Field K] : HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (1 : GL (Fin 2) K) = 1 := by
  ext1; simp [HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose_val₃]

theorem invTranspose_pow {K : Type} [Field K] (a : GL (Fin 2) K) (n : ℕ) : HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (a ^ n) = HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ a ^ n := by
  induction n with
  | zero => simpa using invTranspose_one₂
  | succ n ih => rw [pow_succ, pow_succ, invTranspose_mul₄, ih]

theorem invTranspose_invTranspose₅ {K : Type} [Field K] (a : GL (Fin 2) K) : HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ (HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ a) = a := by
  ext1; rw [HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose_val₃, HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose_inv_val, Matrix.transpose_transpose]

theorem ent_bot (i : ZMod l →+* kl l) (x : ZMod l) : i x ∈ (⊥ : Subfield (kl l)) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact natCast_mem _ _

theorem dl_entry_mem_bot (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) (g : G) (a b : Fin 2) :
    (KhareWintenbergerLifts.dl i r g).val a b ∈ (⊥ : Subfield (kl l)) := ent_bot i _

theorem dual_pow_eq_one (i : ZMod l →+* kl l) {r : Rep 2 (ZMod l)} {g : G} {n : ℕ} (h : r g ^ n = 1) : KhareWintenbergerLifts.dl i r g ^ n = 1 := by
  rw [dual_eq_map_invTranspose, ← map_pow, ← invTranspose_pow, h, invTranspose_one₂, map_one]

theorem openKernel_dual (i : ZMod l →+* kl l) {H : Subgroup G} {r : Rep 2 (ZMod l)} (h : IsOpenKernelHom H r) : IsOpenKernelHom H (KhareWintenbergerLifts.dl i r) := by
  obtain ⟨hh, N, fN, hN⟩ := h
  refine ⟨fun a ha b hb => ?_, N, fN, fun g hg => ?_⟩
  · rw [dual_eq_map_invTranspose, dual_eq_map_invTranspose, dual_eq_map_invTranspose, hh a ha b hb, invTranspose_mul₄, map_mul]
  · rw [dual_eq_map_invTranspose, hN g hg, invTranspose_one₂, map_one]

theorem det_mul_det_dual (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) (g : G) :
    (((r g).val.det.val : ℕ) : kl l) * (KhareWintenbergerLifts.dl i r g).val.det = 1 := by
  have e1 : (KhareWintenbergerLifts.dl i r g).val.det = i ((r g)⁻¹.val).det := by
    have : (KhareWintenbergerLifts.dl i r g).val = (((r g)⁻¹.val)ᵀ).map i := rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
  have e2 : (((r g).val.det.val : ℕ) : kl l) = i (r g).val.det := by
    rw [← map_natCast i, ZMod.natCast_zmod_val]
  rw [e1, e2, ← map_mul, ← Matrix.det_mul]
  simp

theorem archimedeanParameter_two_one : PolarisedDeformation.apM 2 1 = ({1 / 2, -1 / 2} : Multiset ℂ) := by
  rw [PolarisedDeformation.apM, show Multiset.range 2 = {0, 1} from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  norm_num
  exact Multiset.pair_comm _ _

theorem fin_bot : Finite (⊥ : Subfield (kl l)) :=
  Set.Finite.to_subtype ((Set.finite_range (zmodCastToCharField l)).subset fun _ hx => ResidualTwistData.bot_range hx)

theorem Rs_dl_of_Fz_of_det_one_surjective {F : Fld} {r : Rep 2 (ZMod l)} (i : ZMod l →+* kl l) (fz : IsOpenKernelHom (Gal F) r)
    (full : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal F, r g = s) :
    LargeResidualData entriesInPrimeField F (KhareWintenbergerLifts.dl i r) ⊥ 1 := by
  have e1 : ∀ s : GL (Fin 2) (⊥ : Subfield (kl l)), em ⊥ 1 s = Matrix.GeneralLinearGroup.map (⊥ : Subfield (kl l)).subtype s :=
    fun s => by unfold G.em; rw [inv_one, one_mul, mul_one]
  refine ⟨openKernel_dual i fz, ⟨fin_bot, fun s hs => ?_, fun g _ => ?_⟩, fun g _ a b => ?_⟩
  · have ir : i = zmodCastToCharField l := Subsingleton.elim _ _
    obtain ⟨x, hx⟩ := ResidualTwistData.lift_gl i (Matrix.GeneralLinearGroup.map (⊥ : Subfield (kl l)).subtype s) fun a b => by
      rw [ir]
      exact ResidualTwistData.bot_range (s.val a b).2
    have d : i x.val.det = 1 := by
      have h1 : (Matrix.GeneralLinearGroup.map i x).val.det = i x.val.det := (RingHom.map_det i x.val).symm
      have h2 : (Matrix.GeneralLinearGroup.map (⊥ : Subfield (kl l)).subtype s).val.det =
          (⊥ : Subfield (kl l)).subtype s.val.det := (RingHom.map_det _ _).symm
      rw [← h1, hx, h2, hs, map_one]
    have d' : x.val.det = 1 := i.injective (by rw [d, map_one])
    have dT : (HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose₂ x).val.det = 1 := by
      have : (x⁻¹).val.det * x.val.det = 1 := by rw [← Matrix.det_mul]; simp
      rw [HilbertGaloisRepresentation.ContragredientRepresentation.invTranspose_val₃, Matrix.det_transpose]
      rwa [d', mul_one] at this
    obtain ⟨g, hg, t⟩ := full _ dT
    exact ⟨g, hg, by rw [dual_eq_map_invTranspose, t, invTranspose_invTranspose₅, hx, e1]⟩
  · obtain ⟨s, hs⟩ := ResidualTwistData.lift_gl (⊥ : Subfield (kl l)).subtype (KhareWintenbergerLifts.dl i r g) fun a b =>
      ⟨⟨_, dl_entry_mem_bot i r g a b⟩, rfl⟩
    exact ⟨1, s, by rw [e1, hs, one_smul]⟩
  · simpa using dl_entry_mem_bot i r g a b

theorem auxiliaryCharacterExistence_congr {F : Fld} {ρ ρ' : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)} {Q : G.ResidualMatrixCondition}
    (h : LargeResidualData Q F ρ k₀ Y) (e : ∀ g ∈ Gal F, ρ' g = ρ g) : LargeResidualData Q F ρ' k₀ Y := by
  obtain ⟨⟨hh, N, fN, hN⟩, ⟨fin, sl, pr⟩, cn⟩ := h
  refine ⟨⟨fun a ha b hb => ?_, N, fN, fun g hg => ?_⟩, ⟨fin, fun s hs => ?_, fun g hg => ?_⟩, fun g hg => ?_⟩
  · rw [e _ (mul_mem ha hb), e a ha, e b hb]; exact hh a ha b hb
  · rw [e g hg.1]; exact hN g hg
  · obtain ⟨g, hg, t⟩ := sl s hs
    exact ⟨g, hg, by rw [e g hg, t]⟩
  · rw [e g hg]; exact pr g hg
  · rw [e g hg]; exact cn g hg

theorem fz_loc {A : Type} [Monoid A] {k : Fld} {P : Ideal Zb} {x : G → A} (h : IsOpenKernelHom (Gal k) x) : IsOpenKernelHom (loc k P) x := by
  obtain ⟨hh, N, fN, hN⟩ := h
  exact ⟨fun a ha b hb => hh a ha.2 b hb.2, N, fN, fun g hg => hN g ⟨hg.1.2, hg.2⟩⟩

theorem OvP_dl (i : ZMod l →+* kl l) (H : Subgroup G) (r : Rep 2 (ZMod l)) : OvP H (KhareWintenbergerLifts.dl i r) :=
  ⟨1, fun g _ a b => by simpa using dl_entry_mem_bot i r g a b⟩
end

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F} {p : ℕ} [Fact p.Prime]

theorem tame_of (M : NumberFieldGaloisModel F k σ τ e) {r : Γ F →* GL (Fin 2) (ZMod p)} (i : ZMod p →+* kl p) {P : Ideal Zb} (hP : P.IsMaximal)
    (hp : (p : Zb) ∉ P) (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal → TameAt r v) :
    Tame k P (KhareWintenbergerLifts.dl i fun g => r (e g)) := by
  have hu : P.under (𝓞 k) = (pl k P hP).asIdeal := rfl
  set v := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) (pl k P hP) with hv
  have lies := pulledBackClosureIdeal_liesOver M (τ := τ) hu
  have hpv : (p : 𝓞 F) ∉ v.asIdeal := fun c => hp (by
    rw [lies.over, Ideal.under_def, Ideal.mem_comap, map_natCast, Ideal.mem_comap, map_natCast] at c
    exact c)
  rcases h v hpv with ⟨n, hn, H⟩ | H
  · exact Or.inl ⟨n, hn, fun g hg => dual_pow_eq_one i (H _ inferInstance lies _ (inert_e M hg.2 hg.1))⟩
  · refine Or.inr ?_
    rw [HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ P hu, ← ArtinSatoTate.Tr.absNorm_comap (RingOfIntegers.mapRingEquiv σ) (pl k P hP).asIdeal]
    exact H
end
end TotallyRealModularity.H.s
namespace TotallyRealModularity.H
open TotallyRealModularity.Se TotallyRealModularity.Sm TotallyRealModularity.SerreFontaineMazurTraces TotallyRealModularity.NebentypusTeichmullerLift TotallyRealModularity.H.s
theorem serreOf : SerreOf := by
  intro lf pI pR pV fm ft i2 mx F _ _ _ p _ r ι h7 lg od ta
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have l6 : 6 < p := by omega
  have res := wt_res M lg
  have tch : SerreNebentypus.IsTeichmullerCharacter (Gal k) (wt r e) := ⟨wt_fz M (fz_of M r lg.1), fun _ _ => teichmullerLift_pow_sub_one _⟩
  have rs := Rs_dl_of_Fz_of_det_one_surjective (zmodCastToCharField p) res.fz res.full
  have det : ∀ g ∈ Gal k, ((SerreNebentypus.eZ (wt r e) g).val : kl p) * (KhareWintenbergerLifts.dl (zmodCastToCharField p) (fun g => r (e g)) g).val.det = 1 := fun g hg => by
    rw [← res.det g hg]
    exact det_mul_det_dual (zmodCastToCharField p) (fun g => r (e g)) g
  have rl : ∀ P : Ideal Zb, P.IsMaximal → ResidualLocalData (wt r e) k P (KhareWintenbergerLifts.dl (zmodCastToCharField p) fun g => r (e g)) := fun P hP =>
    ⟨by omega, fd, hP, ⟨fz_loc tch.fz, fun g hg => tch.ord g hg.2⟩, fz_loc rs.fz, fun g hg => det g hg.2⟩
  have pts : ∀ P : Ideal Zb, P.IsMaximal → ∃ σ', IsPotCrystallineLocalLift (wt r e) k P (KhareWintenbergerLifts.dl (zmodCastToCharField p) (fun g => r (e g))) σ' := fun P hP => by
    by_cases hp : (p : Zb) ∈ P
    · by_cases ir : Irr (loc k P) (KhareWintenbergerLifts.dl (zmodCastToCharField p) fun g => r (e g))
      · exact pI p _ k P _ (rl P hP) hp ir
      · exact pR p _ k P _ (rl P hP) hp ir (OvP_dl _ _ _)
    · exact pV p _ k P _ (rl P hP) hp (OvP_dl _ _ _) (tame_of M _ hP hp ta)
  obtain ⟨R, tg, hR⟩ := lf p (wt r e) k _ ⊥ 1 l6 ⟨fd, inferInstance⟩ rs tch
    (fun _ hk hc => wt_one (det_conj M od hk hc)) det pts
  have pp : p.Prime := Fact.out
  obtain ⟨π, wu, B, hB⟩ := fm p 1 0 k ι R ⊥ 1 l6 ⟨fd, inferInstance⟩ odd_one
    (fun c => pp.one_lt.ne' (Nat.dvd_one.1 c)) (by norm_num) tg (auxiliaryCharacterExistence_congr rs hR)
  have w2 : QuaternionJacquetLanglands.IsWeightTwo π := (i2 k π wu.1).2 fun t => by
    rw [wu.2.1 t]
    exact archimedeanParameter_two_one
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  have dual : DualRed (Gal k) R (fun g => r (e g)) := ⟨zmodCastToCharField p, 1, fun g hg => by
    rw [hR g hg, inv_one, Units.val_one, one_mul, mul_one]
    rfl⟩
  refine ⟨φ, hφ, (eig_of M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have := res_tr dual (hom_of M r) (galoisTransport_mem M Φ.σ)
  rw [e_T M] at this
  rw [hΦ Φ, RingEquiv.symm_apply_apply]
  exact this
end TotallyRealModularity.H
