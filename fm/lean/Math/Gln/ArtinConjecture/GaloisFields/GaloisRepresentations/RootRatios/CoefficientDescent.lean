import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.FrameComparison
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
set_option autoImplicit false
set_option linter.style.haveILetI false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly IsLocalRing Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r15_1
variable {p : ℕ} [Fact p.Prime]

theorem map_wedge {O O' T T' : Type} [CommRing O] [CommRing O'] [CommRing T] [CommRing T'] {m : ℕ}
    [Algebra (MvPowerSeries (Fin m) O) T] [Algebra (MvPowerSeries (Fin m) O') T'] {P : Ideal T} [P.IsPrime]
    {P' : Ideal T'} [P'.IsPrime] (Φ : Frame O m P) (Φ' : Frame O' m P') (j : Φ.𝕂 →+* Φ'.𝕂)
    (hD : ∀ i x, j (Φ.D i x) = Φ'.D i (j x)) {n : ℕ} (a : Fin n → Φ.𝕂) (ix : Fin n → Fin m) :
    j (Φ.wedge a ix) = Φ'.wedge (fun k => j (a k)) ix := by
  show j (Matrix.det _) = Matrix.det _
  rw [RingHom.map_det]
  congr 1
  ext a b
  exact hD _ _

theorem p_mem {D₀ D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m} {ρ : Det D.GK (ZMod p) X.T}
    (a : AxOn D₀ X ρ) : (p : X.T) ∈ a.P := by
  simp only [AxOn.P, RingHom.mem_ker, map_natCast]
  rw [← map_natCast (MvPowerSeries.C (σ := Fin D₀.d) (R := ResidueField k.O)),
    ← map_natCast (residue k.O), (residue_eq_zero_iff _).2 (ArtinGaloisProofs.r14_0.natCast_mem_max p _), map_zero]

theorem same_kernel {F : LimitField p} {f : ℕ} (C C' : Cyc F f) (h : ∀ g, C.π g = 1 ↔ C'.π g = 1)
    (v : Place p) : (C.Split v → C'.Split v) ∧ (C.Inert v → C'.Inert v) := by
  refine ⟨fun hs g hg => (h g).1 (hs g hg), fun ⟨hu, ha⟩ => ⟨fun g hg => (h g).1 (hu g hg), fun a => ?_⟩⟩
  obtain ⟨g₀, rfl⟩ := C'.surj a
  obtain ⟨g, hg, e⟩ := ha (C.π g₀)
  refine ⟨g, hg, ?_⟩
  have := (h (g * g₀⁻¹)).1 (by rw [map_mul, map_inv, e, mul_inv_cancel])
  rwa [map_mul, map_inv, mul_inv_eq_one] at this

theorem op_map {D D' : Setting p} {k k' : PadicCoefficientRing₂ p} {m m' : ℕ} (B : Fam D k m) (B' : Fam D' k' m')
    (E : B.T →+* B'.T) (t : Place p × ℕ →₀ ℤ) (h : ∀ x ∈ t.support, (B.H x.1).map E = B'.H x.1) :
    E (B.op t) = B'.op t := by
  unfold Fam.op Finsupp.sum
  rw [map_sum]
  exact Finset.sum_congr rfl fun x hx => by simp [← h x hx]

section enl
variable (𝓦 : FamilySystem p) (hL : 𝓦.Laws) (i : 𝓦.I) {k k' : 𝓦.Kf} (hk : (𝓦.cf k).O ≤ (𝓦.cf k').O)

theorem incl_inj : Function.Injective (Subring.inclusion hk) := Set.inclusion_injective hk

include hL in
theorem red_enlarge_coefficients (u : (𝓦.Y i k).T) :
    haveI := incl_local (p := p) (incl_inj 𝓦 hk)
    (𝓦.ax i k').red (𝓦.enl i hk u) =
      MvPowerSeries.map (ResidueField.map (Subring.inclusion hk)) ((𝓦.ax i k).red u) := by
  simp only [AxOn.red, RingHom.comp_apply, (hL.enl i k k' hk).2.2.2.2 u]
  ext n
  simp [MvPowerSeries.coeff_map]

include hL in
theorem comap_enlargement_prime : (𝓦.ax i k').P.comap (𝓦.enl i hk) = (𝓦.ax i k).P := by
  haveI := incl_local (p := p) (incl_inj 𝓦 hk)
  ext u
  simp only [Ideal.mem_comap, AxOn.P, RingHom.mem_ker, red_enlarge_coefficients 𝓦 hL i hk u]
  refine ⟨fun h => MvPowerSeries.ext fun n => ?_, fun h => by rw [h, map_zero]⟩
  have := congrArg (MvPowerSeries.coeff n) h
  rw [MvPowerSeries.coeff_map, map_zero] at this
  rw [map_zero]
  exact (map_eq_zero _).1 this

include hL in
theorem red_map {F : Hat (𝓦.ax i k).P →+* Hat (𝓦.ax i k').P}
    (hh : IsHatMap (𝓦.enl i hk) (𝓦.ax i k).P (𝓦.ax i k').P F) {x : Hat (𝓦.ax i k).P} {v : (𝓦.D i).W}
    (h : (𝓦.ax i k).Red x v) : (𝓦.ax i k').Red (F x) v := by
  haveI := incl_local (p := p) (incl_inj 𝓦 hk)
  obtain ⟨t, s, hs, hu, e⟩ := h
  refine ⟨𝓦.enl i hk t, 𝓦.enl i hk s, fun h' => hs (by rw [← comap_enlargement_prime 𝓦 hL i hk]; exact h'), ?_, ?_⟩
  · rw [← hh.2, ← hh.2, ← map_mul, ← map_sub]
    exact fun h' => hu (hh.1.map_nonunit _ h')
  · rw [red_enlarge_coefficients 𝓦 hL i hk, red_enlarge_coefficients 𝓦 hL i hk, e, map_mul]
    congr 1
    have := univ_unique (𝓦.D i).d (univ_map (𝓦.D i).d (incl_inj 𝓦 hk) (𝓦.ax i k).univ) (𝓦.ax i k').univ
    rw [← this]
    ext n
    simp [MvPowerSeries.coeff_map]

include hL in
theorem roots_map {F : Hat (𝓦.ax i k).P →+* Hat (𝓦.ax i k').P}
    (hh : IsHatMap (𝓦.enl i hk) (𝓦.ax i k).P (𝓦.ax i k').P F) {w : Place p} (hw : Tame w)
    {g : (𝓦.D i).GK} {α β : ZMod p → Hat (𝓦.ax i k).P} (h : Roots (𝓦.ax i k) w g α β) :
    Roots (𝓦.ax i k') w g (fun l => F (α l)) (fun l => F (β l)) := by
  have hc : (toHat (𝓦.ax i k').P).comp (𝓦.enl i hk) = F.comp (toHat (𝓦.ax i k).P) :=
    RingHom.ext fun a => (hh.2 a).symm
  have hu : ∀ a, IsUnit (F a) ↔ IsUnit a := fun a => ⟨hh.1.map_nonunit a, fun ha => ha.map F⟩
  refine ⟨?_, ?_, fun l => red_map 𝓦 hL i hk hh (h.rα l), fun l => red_map 𝓦 hL i hk hh (h.rβ l),
    fun l => ⟨(hu _).2 (h.unit l).1, (hu _).2 (h.unit l).2⟩,
    fun a b hab => ⟨?_, ?_⟩, fun l => ?_⟩
  · rw [← (hL.enl i k k' hk).2.2.1 w hw, Polynomial.map_map, hc, ← Polynomial.map_map, h.H,
      Polynomial.map_prod]
    simp
  · rw [← (hL.enl i k k' hk).2.2.2.1 g, Polynomial.map_map, hc, ← Polynomial.map_map, h.P,
      Polynomial.map_prod]
    simp
  · rw [← map_sub, hu]; exact (h.dist a b hab).1
  · rw [← map_sub, hu]; exact (h.dist a b hab).2
  · rw [← map_sub, hu]; exact h.cong l

end enl

theorem one_of_forall_sit_one (hA : Alg) (hEq : R14_Eq) (h0 : CyclicExtensionSettingExists) (hR : CompletedRepresentationExists) (hP : AxisBaseChange) (𝓦 : FamilySystem p)
    (hL : 𝓦.Laws) (hOne : ∀ 𝔰 : CyclicExtensionSetting 𝓦, 𝔰.One) : 𝓦.One := by
  intro i k w g α β l x hw hg hrt hxl
  obtain ⟨P, t, hPm, hsupp, hroot, hd, hpts⟩ := hL.existsMonicPolynomial i k w hw.1
  refine ⟨aeval ((𝓦.Y i k).op t) (derivative P),
    {v | ∃ x ∈ t.support, v ∈ x.1.prime (𝓦.D i).F}, hd, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro g hg v ⟨y, hy, g', hg', rfl⟩
    exact ⟨y, hy, g * g', mul_mem hg hg', mul_smul _ _ _⟩
  · refine (t.support.finite_toSet.image fun y => Place.char y.1).subset ?_
    rintro _ ⟨v, ⟨y, hy, g', -, rfl⟩, rfl⟩
    exact ⟨y, hy, (Place.char_smul _ _).symm⟩
  · rintro v ⟨y, hy, g', -, rfl⟩
    obtain ⟨ℓ, hℓ⟩ := (hsupp y hy).1.1
    exact ⟨ℓ, by rw [Place.char_smul, hℓ]⟩
  · rintro ⟨y, hy, g', hg', rfl⟩
    exact (hsupp y hy).2 ⟨g'⁻¹, inv_mem hg', inv_smul_smul _ _⟩
  intro Φ S z n C hn hS hz hshape ix
  obtain ⟨hsplit, hin, htot, hunr⟩ := hshape
  obtain ⟨𝔰, hi, hsn, hsz, hk, hker⟩ := h0 hA hR hP hEq p 𝓦 hL i k n hn C z
    (fun v hv => hsplit v (hS (Or.inr hv))) hz htot hunr
  subst hi; subst hsn; subst hsz
  obtain ⟨-, hE, hB, hF, -, hFr, -⟩ := hA
  have hk' : ∀ g, C.π g = 1 ↔ 𝔰.C.π g = 1 := fun g => (hker g).trans (𝔰.cuts.2 g)
  obtain ⟨hinj, halg, hH, -, -⟩ := hL.enl 𝔰.i k 𝔰.k hk
  have hT := (𝓦.Y 𝔰.i k).cover
  have hT' := (𝓦.Y 𝔰.i 𝔰.k).cover
  have := noeth (p := p) hT
  have := noeth (p := p) hT'
  obtain ⟨F, hh⟩ := ArtinGaloisProofs.r14_0.hatMap hB (𝓦.enl 𝔰.i hk) _ _ (comap_enlargement_prime 𝓦 hL 𝔰.i hk)
  obtain ⟨j, hj, hjD⟩ := frame_compare (p := p) (Subring.inclusion hk) (𝓦.enl 𝔰.i hk) hE hB hF hT hT'
    (p_mem _) (comap_enlargement_prime 𝓦 hL 𝔰.i hk) hinj halg hh Φ 𝔰.Φ
  have hje : ∀ a, j (Φ.e a) = 𝔰.Φ.e (F a) := fun a => RingHom.congr_fun hj a
  have hjT : ∀ a, j (Φ.eT a) = 𝔰.Φ.eT (𝓦.enl 𝔰.i hk a) := fun a => by
    simp [Frame.eT, hje, hh.2]
  let P' := P.map (MvPowerSeries.map (Subring.inclusion hk))
  have hop : 𝓦.enl 𝔰.i hk ((𝓦.Y 𝔰.i k).op t) = (𝓦.Y 𝔰.i 𝔰.k).op t :=
    op_map _ _ _ t fun y hy => hH y.1 (hsupp y hy).1
  have haev : ∀ Q : (WeightAlgebra (𝓦.cf k) (𝓦.m 𝔰.i))[X], 𝓦.enl 𝔰.i hk (aeval ((𝓦.Y 𝔰.i k).op t) Q) =
      aeval ((𝓦.Y 𝔰.i 𝔰.k).op t) (Q.map (MvPowerSeries.map (Subring.inclusion hk))) := fun Q => by
    rw [aeval_def, aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hop]
    congr 1
    exact RingHom.ext halg
  obtain ⟨s, hs⟩ := hOne 𝔰 w g (fun a => F (α a)) (fun a => F (β a)) l (F x) hw hg
    (roots_map 𝓦 hL 𝔰.i hk hh hw.1 hrt) (by rw [← map_mul, hxl]) ((same_kernel C 𝔰.C hk' w).2 hin)
    P' t (hPm.map _)
    (fun y hy => ⟨(hsupp y hy).1, (same_kernel C 𝔰.C hk' y.1).1
      (hsplit y.1 (hS (Or.inl ⟨y, hy, Place.mem_prime_self _ _⟩)))⟩)
    (by rw [← haev, hroot, map_zero])
    (fun j' ι' hram hlev hι' hcomp => by
      have hinj' : Function.Injective 𝔰.Φ.eT :=
        𝔰.Φ.inj.comp ((hB _ (𝓦.ax 𝔰.i 𝔰.k).P).2.1 hT'.1)
      obtain ⟨h1, h2⟩ := hpts 𝔰.k hk 𝔰.Φ.𝕂 𝔰.Φ.eT j' ι' hram hlev hinj' hι' hcomp
      exact ⟨by rw [Polynomial.eval₂_map]; exact h1, fun he β' hb => h2 he 𝔰.i' 𝔰.h β' hb⟩) ix
  rw [show derivative P' = (derivative P).map _ from Polynomial.derivative_map _ _, ← haev] at hs
  set W := Φ.wedge (Fin.cons (Φ.e x) fun b : Fin p => Φ.eT (((𝓦.Y 𝔰.i k).H 𝔰.z).coeff (b + 1))) ix with hW
  have hjW : j W = 𝔰.Φ.wedge
      (Fin.cons (𝔰.Φ.e (F x)) fun b : Fin p => 𝔰.Φ.eT (((𝓦.Y 𝔰.i 𝔰.k).H 𝔰.z).coeff (b + 1))) ix := by
    rw [hW, map_wedge Φ 𝔰.Φ j hjD]
    congr 1
    funext b
    refine Fin.cases ?_ (fun c => ?_) b
    · simp [hje]
    · simp [hjT, ← hH 𝔰.z hz.1, Polynomial.coeff_map]
  set q := Φ.eT (aeval ((𝓦.Y 𝔰.i k).op t) (derivative P)) * (Φ.e x)⁻¹ * W with hq
  have hjq : j q = (p : 𝔰.Φ.𝕂) ^ 𝔰.n * 𝔰.Φ.e s := by
    rw [hq, map_mul, map_mul, map_inv₀, hjT, hje, hjW]
    exact hs
  have hpne : (p : Φ.𝕂) ^ 𝔰.n ≠ 0 := by
    obtain ⟨σ, -, hσu, hσi, -, -, -, htQ⟩ := ArtinGaloisProofs.CompleteFrameUniqueness.sigma_factsC hE hB hF (𝓦.ax 𝔰.i k).P hT (p_mem _)
    have : CharZero Φ.𝕂 := ArtinGaloisProofs.FrameExistenceUniqueness.charZero_frame (p := p) (toHat _) htQ (Φ.e.comp Φ.σ)
      (Φ.inj.comp (hσu _ Φ.hσ ▸ hσi))
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hmem : q / (p : Φ.𝕂) ^ 𝔰.n ∈ Φ.e.range := by
    refine descend (p := p) (Subring.inclusion hk) (𝓦.enl 𝔰.i hk) hE hB hF hT hT' (p_mem _) hinj halg hh
      Φ 𝔰.Φ j hj _ (fun σ hσ => ?_) ⟨s, ?_⟩
    · have hσe : ∀ a, σ (Φ.e a) = Φ.e a := fun a => RingHom.congr_fun hσ a
      have hσT : ∀ a, σ (Φ.eT a) = Φ.eT a := fun a => hσe _
      have hσD := (hFr hE hB hF p _ _ _ _ hT (p_mem (𝓦.ax 𝔰.i k))).2.2 Φ Φ σ hσ
      rw [map_div₀, map_pow, map_natCast, hq, map_mul, map_mul, map_inv₀, hσT, hσe, hW,
        map_wedge Φ Φ σ hσD]
      congr 3
      funext b
      refine Fin.cases ?_ (fun c => ?_) b
      · simp [hσe]
      · simp [hσT]
    · rw [map_div₀, map_pow, map_natCast, hjq,
        mul_div_cancel_left₀ _ (by simpa using (map_ne_zero j).2 hpne)]
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ hpne]⟩

end ArtinGaloisProofs.r15_1

theorem ArtinGalois.ReciprocityTheoremAssembly.r15_1_holds : ArtinGalois.ReciprocityTheoremAssembly.DescentFromLargeCoefficients := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.DescentFromLargeCoefficients
  intro hA _ hEq h0 hR hP p _ 𝓦 hL hOne
  exact ArtinGaloisProofs.r15_1.one_of_forall_sit_one hA hEq h0 hR hP 𝓦 hL hOne
