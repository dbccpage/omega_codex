import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.EigenvectorSpanning
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.InitialLiftForm
variable {p : ℕ} [Fact p.Prime]

def ιE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem scalar_of_map {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (g : GL (Fin n) R) (hg : Matrix.GeneralLinearGroup.map f g ∈ Subgroup.center (GL (Fin n) S))
    (X : Matrix (Fin n) (Fin n) R) : Commute g.val X := by
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hg
  have hc' : Matrix.scalar (Fin n) c = f.mapMatrix g.val := hc
  apply Matrix.map_injective hf
  show f.mapMatrix (g.val * X) = f.mapMatrix (X * g.val)
  rw [map_mul, map_mul, ← hc']
  exact Matrix.scalar_commute c (Commute.all c) _

theorem map_scalar {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin n) R)
    (hg : ∀ X, Commute g.val X) : Matrix.GeneralLinearGroup.map f g ∈ Subgroup.center (GL (Fin n) S) := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := g.val) fun i j _ => (hg _).symm
  refine Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨f c, ?_⟩
  ext i j
  show _ = f (g.val i j)
  rw [← hc]; by_cases h : i = j <;> simp [h]

theorem schur {n : ℕ} [NeZero n] {K : Type} [Field K] [IsAlgClosed K] {H : Subgroup G} {r : AutomorphyLiftingStatement.Rep n K}
    (hr : Irr H r) (g : GL (Fin n) K) (hg : ∀ h ∈ H, (r h).val * g.val = g.val * (r h).val) :
    g ∈ Subgroup.center (GL (Fin n) K) := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' g.val)
  have hst : ∀ h ∈ H, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' g.val) μ,
      (r h).val.mulVec v ∈ Module.End.eigenspace (Matrix.toLin' g.val) μ := fun h hh v hv => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hg h hh, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hr _ hst with h | h
  · exact absurd h hμ
  · refine Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨μ, ?_⟩
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' g.val) μ := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply, Matrix.scalar_apply]
    ext i; simp [Matrix.mulVec_diagonal]

end ArtinGaloisProofs.InitialLiftForm

namespace ArtinGalois.DeformationLinkStatements
open ArtinGaloisProofs.InitialLiftForm

theorem formLiftImplication_holds : FormLiftImplication := by
  intro hPF p hpr δ s F E r D h7 hok fd hl hD hirr hfin
  have hcpl := isComplete_coefficientRing E fd
  have : IsLocalRing (OE E) := hcpl.loc
  have : NeZero p := ⟨hpr.out.ne_zero⟩
  obtain ⟨hex, htr, -⟩ := hPF p δ s F (OE E) r h7 hok hcpl hl
  obtain ⟨g0, hg0, hg0s⟩ := exists_move hok
  obtain ⟨e0, he0, -, -⟩ := hex g0 hg0 hg0s
  have mulK : ∀ a ∈ Gal (kF δ F), ∀ b ∈ Gal (kF δ F), r (a * b) = r a * r b := fun a ha b hb => by
    rw [hl.hom a (chi_eq_one_of_mem_gal_adjoin ha).2 b (chi_eq_one_of_mem_gal_adjoin hb).2, (chi_eq_one_of_mem_gal_adjoin ha).1, th, if_pos rfl]
  let φ : Gal (kF δ F) →* GL (Fin p) (OE E) := MonoidHom.mk' (fun g => r g.1) fun a b => mulK _ a.2 _ b.2
  have hDK : D ≤ Gal (kF δ F) := fun g hg => (chi_k' (hD hg)).2.2.1
  let φD : D →* GL (Fin p) (OE E) := φ.comp (Subgroup.inclusion hDK)
  have hred : ∀ (g : D) i j, ((φD g).val - 1) i j ∈ Ring.jacobson (OE E) := fun g i j => by
    have h1 := hl.red g.1 (chi_k' (hD g.2)).2.2.2 i j
    rw [(chi_k' (hD g.2)).2.1] at h1
    have hs1 : sg p (OE E) 1 = 1 := by simp [sg]
    rw [hs1] at h1
    simpa [φD, φ] using h1
  let qQ : GL (Fin p) (OE E) →* GL (Fin p) (Ql p) := Matrix.GeneralLinearGroup.map (toPadicAlgClosure E)
  let ψ : D →* GL (Fin p) (Ql p) ⧸ Subgroup.center (GL (Fin p) (Ql p)) :=
    (QuotientGroup.mk' _).comp (qQ.comp φD)
  have ψ1 : ∀ g, ψ g = 1 ↔ qQ (φD g) ∈ Subgroup.center _ := fun g => QuotientGroup.eq_one_iff _
  have : Finite ψ.range := by
    refine (hfin.subset ?_).to_subtype
    rintro _ ⟨g, rfl⟩
    exact ⟨g.1, g.2, rfl⟩
  have hqinj : Function.Injective (toPadicAlgClosure E) := Subtype.val_injective
  have hPG : IsPGroup p ψ.range := fun a => by
    obtain ⟨_, g, rfl⟩ := a
    have hfo : IsOfFinOrder (ψ.rangeRestrict g) := isOfFinOrder_of_finite _
    have hpos := hfo.orderOf_pos
    refine ⟨_, show ψ.rangeRestrict g ^ _ = 1 from orderOf_dvd_iff_pow_eq_one.1
      (dvd_of_eq (Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne' fun {q} hq hqd => ?_))⟩
    by_contra hne
    have hu : IsUnit (q : OE E) := by
      by_contra hu
      obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hpr.out).2 hne)).map
        (Int.castRingHom (OE E))
      simp only [map_natCast] at hab
      have h1 : (1 : OE E) ∈ IsLocalRing.maximalIdeal (OE E) := hab ▸ add_mem
        (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 hu))
        (Ideal.mul_mem_left _ _ (mem_lam.2 norm_natCast_coefficientRing_lt_one))
      exact (IsLocalRing.mem_maximalIdeal _).1 h1 isUnit_one
    obtain ⟨o', ho⟩ := hqd
    have hb : ψ (g ^ o') ^ q = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, ← ho, map_pow]
      exact congrArg Subtype.val (pow_orderOf_eq_one (ψ.rangeRestrict g))
    rw [← map_pow, ψ1, map_pow] at hb
    have hc : ∀ X, Commute (φD (g ^ o')).val X := fun X => by
      refine central_of_pow _ X q hu (hred _) ?_
      have := scalar_of_map (toPadicAlgClosure E) hqinj ((φD (g ^ o')) ^ q) (by simpa [qQ] using hb) X
      simpa using this
    have h1 : ψ.rangeRestrict g ^ o' = 1 := Subtype.ext (by
      simpa using (ψ1 (g ^ o')).2 (map_scalar (toPadicAlgClosure E) _ hc))
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ho; omega) (orderOf_dvd_of_pow_eq_one h1)
    have := Nat.mul_le_mul_right o' hq.two_le
    omega
  have : Nontrivial ψ.range := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have hsc : ∀ g : D, qQ (φD g) ∈ Subgroup.center _ := fun g =>
      (ψ1 g).1 (congrArg Subtype.val (Subsingleton.elim (ψ.rangeRestrict g) 1))
    let v : Fin p → Ql p := Pi.single ⟨0, by omega⟩ 1
    have hst : ∀ h ∈ D, ∀ w ∈ Submodule.span (Ql p) {v}, (push (toPadicAlgClosure E) r h).val.mulVec w ∈ Submodule.span (Ql p) {v} :=
      fun h hh w hw => by
        obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (hsc ⟨h, hh⟩)
        have hc' : Matrix.scalar (Fin p) c = (push (toPadicAlgClosure E) r h).val := hc
        have : (Matrix.scalar (Fin p) c).mulVec w = c • w := by ext i; simp [Matrix.mulVec_diagonal]
        rw [← hc', this]; exact Submodule.smul_mem _ _ hw
    rcases hirr _ hst with h | h
    · simp [v] at h
    · have hm : (Pi.single ⟨1, by omega⟩ 1 : Fin p → Ql p) ∈ Submodule.span (Ql p) {v} := h ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
      simpa [v, Pi.single_apply, Fin.ext_iff] using congrFun hc ⟨1, by omega⟩
  have := hPG.center_nontrivial
  obtain ⟨⟨⟨_, gx, rfl⟩, hzc⟩, hz1⟩ := exists_ne (1 : Subgroup.center ψ.range)
  have hx1 : qQ (φD gx) ∉ Subgroup.center _ := fun h => hz1 (Subtype.ext (Subtype.ext ((ψ1 gx).2 h)))
  obtain ⟨gy, hy⟩ : ∃ gy, qQ (φD gy) * qQ (φD gx) ≠ qQ (φD gx) * qQ (φD gy) := by
    by_contra hall
    push Not at hall
    exact hx1 (schur hirr _ fun h hh => congrArg Units.val (hall ⟨h, hh⟩))
  have hcomm : qQ (φD (gx * gy * (gy * gx)⁻¹)) ∈ Subgroup.center _ := by
    rw [← ψ1, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 hzc (ψ.rangeRestrict gy))).symm
  let fE : GL (Fin p) (OE E) →* GL (Fin p) E := Matrix.GeneralLinearGroup.map (ιE E)
  let f : D →* GL (Fin p) E := fE.comp φD
  have hcE : ∀ X, Commute (f (gx * gy * (gy * gx)⁻¹)).val X :=
    scalar_of_map (algebraMap E (Ql p)) (algebraMap E (Ql p)).injective _ (by convert hcomm using 1; exact Units.ext rfl)
  obtain ⟨ζ, hζ⟩ := Matrix.mem_range_scalar_of_commute_single (M := (f (gx * gy * (gy * gx)⁻¹)).val)
    fun i j _ => (hcE _).symm
  have hxy : (f gx).val * (f gy).val = ζ • ((f gy).val * (f gx).val) := by
    have : f gx * f gy = f (gx * gy * (gy * gx)⁻¹) * (f gy * f gx) := by simp [mul_assoc]
    rw [← Units.val_mul, this, Units.val_mul, Units.val_mul, ← hζ, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      smul_mul_assoc, one_mul]
  have hζ1 : ζ ≠ 1 := fun h => hy (by
    have h2 : f gx * f gy = f gy * f gx := Units.ext (by simpa [h] using hxy)
    have h3 := congrArg (Matrix.GeneralLinearGroup.map (algebraMap E (Ql p))) h2
    simp only [map_mul] at h3
    exact h3.symm)
  let μ : Matrix (Fin p) (Fin p) (OE E) →+* Matrix (Fin p) (Fin p) E := (ιE E).mapMatrix
  let W : Submodule E (Matrix (Fin p) (Fin p) E) := Submodule.span E (μ '' InvolutionProjectors (Gal (kF δ F)) r)
  have stab : ∀ g : D, ∀ w ∈ W, cj (f g) w ∈ W := fun g => by
    suffices W ≤ W.comap (cj (f g)) from fun w hw => this hw
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, ⟨a, ha, h1, h2, h3⟩, rfl⟩
    refine Submodule.subset_span ⟨(φD g).val * (e * (φD g)⁻¹.val), ?_, ?_⟩
    · let b : Gal (kF δ F) := Subgroup.inclusion hDK g
      have hr : r (b * (⟨a, ha⟩ : Gal (kF δ F)) * b⁻¹ : Gal (kF δ F)) = φD g * r a * (φD g)⁻¹ := by
        show φ _ = φ b * φ ⟨a, ha⟩ * (φ b)⁻¹
        simp
      refine ⟨_, (b * (⟨a, ha⟩ : Gal (kF δ F)) * b⁻¹).2, ?_, ?_, ?_⟩
      · rw [hr, show φD g * r a * (φD g)⁻¹ * (φD g * r a * (φD g)⁻¹) = φD g * (r a * r a) * (φD g)⁻¹ by group,
          h1, mul_one, mul_inv_cancel]
      · rw [hr]; simpa [conj_eq_one_iff] using h2
      · rw [hr, ← mul_smul_comm, ← smul_mul_assoc, h3]
        simp [sub_mul, mul_sub, mul_assoc]
    · simp only [μ, map_mul]; rfl
  have hp0 : (p : E) ≠ 0 := by
    intro h; exact l_ne (l := p) (by simpa using congrArg (algebraMap E (Ql p)) h)
  have htop : W = ⊤ := mat_top hp0 (f gx) (f gy) hxy hζ1 W (stab gx) (stab gy) (μ e0)
    (Submodule.subset_span ⟨e0, he0, rfl⟩) fun i j => by
      let g : D := gy ^ i * gx⁻¹ ^ j
      have hf : f g = f gy ^ i * (f gx)⁻¹ ^ j := by simp [g]
      rw [← hf]
      have hu : ((φD g)⁻¹.val * e0).trace ∉ Ring.jacobson (OE E) := fun hm => by
        have h1 : (((φD g)⁻¹.val - 1) * e0).trace ∈ Ring.jacobson (OE E) := by
          rw [← map_inv]
          refine Submodule.sum_mem _ fun a _ => ?_
          rw [Matrix.diag_apply, Matrix.mul_apply]
          exact Submodule.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ (hred g⁻¹ a b)
        have h2 : ((p / 2 : ℕ) : OE E) ∈ Ring.jacobson (OE E) := by
          have := sub_mem hm h1
          rw [← Matrix.trace_sub, ← sub_mul, sub_sub_cancel, one_mul, (htr e0 he0).1] at this
          exact this
        have hodd : 2 * (p / 2) + 1 = p :=
          Nat.two_mul_div_two_add_one_of_odd (hpr.out.odd_of_ne_two (by omega))
        have h3 : ((2 * (p / 2) + 1 : ℕ) : OE E) ∈ Ring.jacobson (OE E) := by rw [hodd]; exact hcpl.ch
        push_cast at h3
        have h4 : (1 : OE E) ∈ Ring.jacobson (OE E) := by simpa using sub_mem h3 (Ideal.mul_mem_left _ 2 h2)
        rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h4
        exact (IsLocalRing.mem_maximalIdeal _).1 h4 isUnit_one
      intro h0
      refine hu ?_
      have : ((φD g)⁻¹.val * e0).trace = 0 := by
        apply (show Function.Injective (ιE E) from fun a b h => Subtype.ext (congrArg Subtype.val h :))
        rw [map_zero, ← h0, AddMonoidHom.map_trace]
        congr 1
        exact map_mul μ _ _
      rw [this]; exact zero_mem _
  exact htop

end ArtinGalois.DeformationLinkStatements
