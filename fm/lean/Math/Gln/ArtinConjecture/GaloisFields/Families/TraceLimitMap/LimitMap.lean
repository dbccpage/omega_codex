import Gln.ArtinConjecture.GaloisFields.Families.TraceLimitMap.LevelwiseLimit
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_trace
open ArtinGalois.Fam
open ArtinGalois.Fam.F8_trace (PB IsLimitMapExtension)
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem ev_ge (N : ℕ) : ∀ᶠ n in NatHyperfilter₂, N ≤ n :=
  Filter.Eventually.filter_mono hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop N)

section lam
variable {B : Base} (D : Datum B) (c : Coef B) {m : ℕ} (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))

@[instance_reducible] def weightDiamondQuotientFintype (V : OpenSubgroup (WeightGroup D × Dg D)) : Fintype ((WeightGroup D × Dg D) ⧸ V.toSubgroup) :=
  @Fintype.ofFinite _ (finite_weightDiamondGroup_quotient e V)

def FV (V : OpenSubgroup (WeightGroup D × Dg D)) : PB D c →+* ArtinSoluble.Iwasawa.Level c.WW V :=
  (@limQ B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) ((WeightGroup D × Dg D) ⧸ V.toSubgroup) _ (weightDiamondQuotientFintype D e V)).comp
    (RingHom.pi fun n => (kap D c n V).comp (Pi.evalRingHom (fun n => Sbr D c n) n))

theorem FV_eq_limQ_kap (V : OpenSubgroup (WeightGroup D × Dg D)) (s : PB D c) :
    FV D c e V s = @limQ B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) ((WeightGroup D × Dg D) ⧸ V.toSubgroup) _ (weightDiamondQuotientFintype D e V)
      (fun n => kap D c n V (s n)) := rfl

theorem transition_FV_eq_FV (s : PB D c) (U V : OpenSubgroup (WeightGroup D × Dg D)) (h : U ≤ V) :
    ArtinSoluble.Iwasawa.transition c.WW h (FV D c e U s) = FV D c e V s := by
  obtain ⟨N, hN⟩ := weightDiamondGroup_powRange_le e U
  refine (trans_eq h _).trans ?_
  refine (congrArg (MonoidAlgebra.mapDomain _) (FV_eq_limQ_kap D c e U s)).trans ?_
  refine (@mapDomain_groupRingUltralimit B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e U) _ _ (weightDiamondQuotientFintype D e V) _ _).trans ?_
  refine (@groupRingUltralimit_congr B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e V) _ _ ?_).trans (FV_eq_limQ_kap D c e V s).symm
  filter_upwards [ev_ge N] with n hn
  exact (trans_eq h _).symm.trans (kap_trans D c n h (hN n hn) (s n))

def Lam : PB D c →+* SrW D c := ArtinSoluble.Iwasawa.limitHom (FV D c e) fun s U V h => transition_FV_eq_FV D c e s U V h

theorem proj_Lam (V : OpenSubgroup (WeightGroup D × Dg D)) (s : PB D c) : ArtinSoluble.Iwasawa.proj V (Lam D c e s) = FV D c e V s := rfl

theorem Lam_null (s : PB D c) (hs : ∀ᶠ n in NatHyperfilter₂, s n = 0) : Lam D c e s = 0 := by
  refine ArtinSoluble.Iwasawa.ext fun V => ?_
  refine (proj_Lam D c e V s).trans ?_
  refine (FV_eq_limQ_kap D c e V s).trans ?_
  refine ((@groupRingUltralimit_congr B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e V) _ (fun _ => 0) ?_).trans
    (map_zero _)).trans (map_zero _).symm
  filter_upwards [hs] with n hn
  rw [hn, map_zero]
theorem levelMap_eq {A G G' : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (φ : G →ₜ* G') (U : OpenSubgroup G) (V : OpenSubgroup G') (h : ∀ g ∈ U, φ g ∈ V)
    (x : ArtinSoluble.Iwasawa.Level A U) :
    ArtinSoluble.Iwasawa.levelMap A φ U V h x =
      MonoidAlgebra.mapDomain (QuotientGroup.map U.toSubgroup V.toSubgroup φ.toMonoidHom h) x := rfl

theorem kap_toBr_eq_mapRingHom_proj_liftS (n : ℕ) (V : OpenSubgroup (WeightGroup D × Dg D))
    (h : (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ V.toSubgroup) (s : LevelWeightDiamondAlgebra D c n) :
    kap D c n V (toBreveLevelRing D c n s) = MonoidAlgebra.mapRingHom _ (integersToCompletedUnramified c) (ArtinSoluble.Iwasawa.proj V (liftLevelToIwasawa D c s)) := by
  let φ : (WeightGroup D × Dg D) →ₜ* WeightDiamondModPow D n := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have hφ : ∀ g ∈ V, φ g ∈ OpenImageModPow D n V := fun g hg => ⟨g, hg, rfl⟩
  have hid : (lq D n V h) ∘ (QuotientGroup.map V.toSubgroup (OpenImageModPow D n V).toSubgroup φ.toMonoidHom hφ) = id := by
    funext z
    induction z using QuotientGroup.induction_on with
    | H g => rfl
  refine (kap_of D c n V h _).trans ?_
  refine (congrArg (MonoidAlgebra.mapDomain (lq D n V h))
    ((ArtinSoluble.Iwasawa.proj_push φ V (OpenImageModPow D n V) hφ (ArtinSoluble.Iwasawa.mapCoeff _ (integersToCompletedUnramified c) (liftLevelToIwasawa D c s))).trans
      (levelMap_eq φ V (OpenImageModPow D n V) hφ _))).trans ?_
  refine (monoidAlgebra_mapDomain_comp _ _ _).trans ?_
  rw [hid]
  exact monoidAlgebra_mapDomain_id _

end lam

theorem norm_prime_padicAlgCl₄ (p : ℕ) [Fact p.Prime] : ‖((p : ℕ) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have : ((p : ℕ) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [this, PadicAlgCl.norm_extends, Padic.norm_p]

theorem tendsto_of_span {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p)) (hO : ∀ o ∈ O, ‖o‖ ≤ 1)
    (a : ℕ → O) (b : O)
    (h : ∀ k : ℕ, ∀ᶠ n in NatHyperfilter₂, ∃ r : O, (a n : PadicAlgCl p) - b = ((p ^ k : ℕ) : PadicAlgCl p) * r) :
    Tendsto (fun n => (algebraMap (PadicAlgCl p) ℂ_[p] (a n) - algebraMap (PadicAlgCl p) ℂ_[p] b)) NatHyperfilter₂ (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  filter_upwards [h k] with n ⟨r, hr⟩
  have hnm : ∀ z : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) ℂ_[p] z‖ = ‖z‖ := fun z => by simp
  rw [dist_zero_right, ← map_sub, hnm, hr, norm_mul, Nat.cast_pow, norm_pow, norm_prime_padicAlgCl₄]
  refine lt_of_le_of_lt ?_ hk
  have hr1 : ‖(r : PadicAlgCl p)‖ ≤ 1 := hO _ r.2
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ k := by positivity
  simpa using mul_le_mul_of_nonneg_left hr1 h0

section limS
variable {B : Base} (D : Datum B) (c : Coef B) {m : ℕ} (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))

theorem coeff_span {O G : Type} [CommRing O] [CommMonoid G] (q : G) (x r : MonoidAlgebra O G) (N k : ℕ)
    (hr : r * (N : MonoidAlgebra O G) ^ k = x) : x.coeff q = (N ^ k) • r.coeff q := by
  rw [← hr, mul_comm, ← Nat.cast_pow, ← nsmul_eq_mul, MonoidAlgebra.coeff_smul_apply]

theorem span_coeff {p : ℕ} [Fact p.Prime] (O : Subring (PadicAlgCl p)) {G : Type} [CommMonoid G]
    (u w : MonoidAlgebra O G) (q : G) (k : ℕ) (h : u - w ∈ Ideal.span {((p : MonoidAlgebra O G)) ^ k}) :
    ∃ r : O, ((u.coeff q : O) : PadicAlgCl p) - ((w.coeff q : O) : PadicAlgCl p) =
      ((p ^ k : ℕ) : PadicAlgCl p) * (r : PadicAlgCl p) := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h
  refine ⟨r.coeff q, ?_⟩
  have h1 := coeff_span q _ r p k hr
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h1
  have h2 : ((u.coeff q - w.coeff q : O) : PadicAlgCl p) = ((p ^ k • r.coeff q : O) : PadicAlgCl p) :=
    congrArg Subtype.val h1
  simpa [nsmul_eq_mul] using h2

theorem Lam_lim (s : bS D c) (x : WeightDiamondIwasawaAlgebra D c) (hx : IsLimS D c s x) :
    Lam D c e (fun n => toBreveLevelRing D c n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) = algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) x := by
  refine ArtinSoluble.Iwasawa.ext fun V => ?_
  obtain ⟨N, hN⟩ := weightDiamondGroup_powRange_le e V
  refine (proj_Lam D c e V _).trans ((FV_eq_limQ_kap D c e V _).trans ?_)
  show _ = MonoidAlgebra.mapRingHom _ (oW c) (ArtinSoluble.Iwasawa.proj V x)
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q => ?_
  refine (@coeff_groupRingUltralimit B.p _ (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _ _ (weightDiamondQuotientFintype D e V) _ q).trans ?_
  refine Eq.trans ?_ (MonoidAlgebra.coeff_mapRingHom _ _ _).symm
  have hev : ∀ᶠ n in NatHyperfilter₂, (kap D c n V (toBreveLevelRing D c n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n))).coeff q =
      integersToCompletedUnramified c ((ArtinSoluble.Iwasawa.proj V (liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n))).coeff q) := by
    filter_upwards [ev_ge N] with n hn
    rw [kap_toBr_eq_mapRingHom_proj_liftS D c n V (hN n hn), MonoidAlgebra.coeff_mapRingHom]
  refine (ultralimitRingHom_congr (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) hev).trans ?_
  apply Subtype.ext
  refine (hasLim_ultralimitRingHom (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep) _).unique ?_
  refine (ArtinSoluble.Ultra.HasLim.const _).of_sub ?_
  refine tendsto_of_span (Oof B c.Ep) (norm_le_one_of_mem_integers₄ B c.Ep)
    (fun n => (ArtinSoluble.Iwasawa.proj V (liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n))).coeff q)
    ((ArtinSoluble.Iwasawa.proj V x).coeff q) fun k => ?_
  filter_upwards [hx V k] with n hn
  have hn' : ArtinSoluble.Iwasawa.proj V (liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) - ArtinSoluble.Iwasawa.proj V x ∈
      Ideal.span {((B.p : ArtinSoluble.Iwasawa.Level c.O V)) ^ k} := by
    rw [← map_sub]; exact hn
  exact span_coeff (Oof B c.Ep) (ArtinSoluble.Iwasawa.proj V (liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)))
    (ArtinSoluble.Iwasawa.proj V x) q k hn'
end limS

end ArtinGaloisProofs.F8_trace
