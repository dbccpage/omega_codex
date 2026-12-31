import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.LimitExistence
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.TameInertia
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner

set_option autoImplicit false
set_option maxHeartbeats 800000

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data Filter IsLocalRing
open scoped Classical Pointwise

noncomputable section

theorem ArtinGaloisProofs.PolarizedExtensionReduction.samePl_smul {F : DworkFamily.St.Fld} {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ Gal F) (P : Ideal Zb) :
    LieOverSamePlace F (g • P) P := by
  refine Ideal.ext fun a => ?_
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    ArtinSoluble.FrobeniusInertiaGalois₂.smul_alg (inv_mem hg)]

namespace ArtinGalois.BNodes
open ArtinGaloisProofs.PolarizedExtensionReduction

theorem extensionStepReduction_holds : ExtensionStepReduction := by
  intro polarization_condition h24 hex p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hat d11 Q hP hok Gm himp A _ _ _ hjet θ hθ
  obtain ⟨ρ, ⟨⟨A₀, f, ρ₀, hfo, hlim, hρ, hproj⟩, hred⟩, hcsd, hfrob, hcrys⟩ := himp.jets A hjet θ hθ
  have := hjet.fin
  obtain ⟨π, hπ⟩ := jet_pt hjet
  have hFS : S.F = d9.F := hat.F
  rw [hFS] at hρ hred hcsd
  have hl0 := hat.l0
  rw [hFS] at hl0
  have hKfd := K_fd d9
  have hMfd := finiteDimensional_Mt₂ (d6 := d6)
  have hFfd := (F_facts d9).2
  have hkFK : kF S.δ d9.F ≤ d9.K :=
    sup_le (F_le_K d9) (IntermediateField.adjoin_simple_le_iff.2 (hat.δ ▸ δ_mem_K d9))
  have hKkF : ∀ g ∈ Gal d9.K, g ∈ Gal (kF S.δ d9.F) := fun g hg => gal_le hkFK hg
  have hIK : ∀ P : Ideal Zb, P.IsMaximal → ∀ g ∈ Ine P ⊓ Gal d9.F, g ∈ Gal (d9.K ⊔ d6.Mt) :=
    fun P hP g hg => mem_gal.2 (d9.large.1 P hP g hg)
  have hI : ∀ P : Ideal Zb, P.IsMaximal → ∀ g ∈ Ine P ⊓ Gal d9.F, g S.δ = S.δ :=
    fun P hP g hg => (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.1 (hKkF g (gal_le le_sup_left (hIK P hP g hg)))).2
  have hδ : ∃ d : ℚ, S.δ ^ 2 = algebraMap ℚ Qb d :=
    ⟨-(d2.q1 : ℚ), by rw [hat.δ]; exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ two_pos)⟩
  obtain ⟨c, hc⟩ := (hex p d1 d2 d3 d4 d5 d6 d7 d8 d9).1
  obtain ⟨c', hc', -⟩ : ∃ c', RegularReciprocity.St.IsComplexConjugationElement c' ∧ True := by
    obtain ⟨-, -, ⟨c', hc', -⟩, -⟩ := hc
    exact ⟨c', hc', trivial⟩
  obtain ⟨hcF, hcmove, hcc⟩ := cc_facts d9 hc'
  have hcδ : chi S.δ c' = -1 := by rw [hat.δ]; exact if_neg hcmove
  have hcs : c' S.s = S.s := by
    rw [hat.s]; exact ArtinGaloisProofs.InducedConjugateSelfDual.cc_fix_sq hc' (Nat.cast_nonneg _)
  have hcU : (fun _ => c' : ℕ → G) ∈ EventuallyGaloisSequences d9.F := Filter.Eventually.of_forall fun _ => hcF
  have hcUδ : ultralimitQuadraticCharacter S.δ (fun _ : ℕ => c') = -1 := by
    obtain ⟨n, hn⟩ := (ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi S.δ (fun _ : ℕ => c')).exists
    rw [hn, hcδ]
  obtain ⟨rO, hrO, hrhom⟩ := near_total (F := d9.F) hδ hl0.hom hcF hcc hcδ fun g hg =>
    let ⟨X, hX, _⟩ := Near.of_red π (ρ g).val (hred g hg)
    ⟨X, hX⟩
  have hres : ∀ g : EventuallyGaloisSequences d9.F, ultralimitQuadraticCharacter S.δ g.1 = 1 → (ρ g.1).val.map π = (rO g).val.map (iE S.E) := fun g h1 => by
    obtain ⟨X, hX, e⟩ := Near.of_red π (ρ g.1).val (hred g.1 (mem_GU_kF_of_chiU_eq_one g.2 h1))
    rw [(hrO g).unique hX]; exact e.symm
  let η : EventuallyGaloisSequences d9.F →* ℤˣ := MonoidHom.mk' (fun g => ultralimitQuadraticCharacter S.δ g.1) fun a b => ultralimitSign_mul_of_sq_rat hδ a.1 b.1
  let cΓ : EventuallyGaloisSequences d9.F := ⟨fun _ => c', hcU⟩
  have hcΓ : cΓ * cΓ = 1 := Subtype.ext (funext fun _ => hcc)
  let r : EventuallyGaloisSequences d9.F → GL (Fin p) S.E := fun g => Matrix.GeneralLinearGroup.map (iE S.E) (rO g)
  have hrG : IsTwistedGroupHom (fun g => η g) ⊤ r := fun a ha b hb => by
    simp only [r, hrhom a ha b hb, map_mul, ArtinGaloisProofs.UltralimitLink.map_th]
    rfl
  have hspan : Submodule.span S.E {x | ∃ g, η g = 1 ∧ (r g).val = x} = ⊤ := by
    obtain ⟨⟨dW, a, ha⟩, tt, htt⟩ := (hex p d1 d2 d3 d4 d5 d6 d7 d8 d9).2 c hc d8.Pv (smallV d8)
    obtain ⟨γ, hγ, hli⟩ := (h24 p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc d8.Pv (smallV d8) dW a ha tt htt).1.1
    obtain ⟨X, hX⟩ := hat.i0
    have hK : ∀ i, γ i ∈ Gal d9.K := fun i => gal_le le_sup_left (hγ i)
    have hG : ∀ i, (fun _ => γ i : ℕ → G) ∈ EventuallyGaloisSequences (kF S.δ d9.F) := fun i =>
      Filter.Eventually.of_forall fun _ => hKkF _ (hK i)
    let gs : Fin (p * p) → EventuallyGaloisSequences d9.F := fun i => ⟨fun _ => γ i, (mem_GU_and_chiU_eq_one_of_mem_GU_kF (hG i)).1⟩
    refine top_le_iff.1 (le_trans (le_of_eq (span_of_indep (Fact.out : p.Prime).pos
      (g := fun i => (r (gs i)).val) X hli fun i => ?_).symm) (Submodule.span_mono ?_))
    · have := congrArg Units.val (hX (γ i) (gal_le (sup_le (k_le_K d9) (F_le_K d9)) (hK i)))
      simp only [Units.val_mul] at this
      rw [← this]
      simp only [r, show rO (gs i) = r₀ (γ i) from (hrO (gs i)).unique (Near.const _)]
      rfl
    · rintro _ ⟨i, rfl⟩
      exact ⟨gs i, (mem_GU_and_chiU_eq_one_of_mem_GU_kF (hG i)).2, rfl⟩
  obtain ⟨Xc, hXc⟩ := hcsd c' hc'
  have h2 : (2 : S.E) ≠ 0 := two_ne_zero
  obtain ⟨ρ', hρ'hom, hρ'eq, hρ'res⟩ := polarization_condition p (EventuallyGaloisSequences d9.F) η cΓ S.E A π hjet.fin h2 hcUδ hcΓ
    (fun g => ρ g.1) r (fun a b ha hb => by
      have := hlim.hom
      rw [hFS] at this
      simp only [hρ a.1 (mem_GU_kF_of_chiU_eq_one a.2 ha), hρ b.1 (mem_GU_kF_of_chiU_eq_one b.2 hb),
        hρ (a * b).1 (mem_GU_kF_of_chiU_eq_one (a * b).2 (by simpa [η] using (map_mul η a b).trans (by rw [ha, hb, one_mul]))),
        ← map_mul]
      exact congrArg _ (this a.1 (mem_GU_kF_of_chiU_eq_one a.2 ha) b.1 (mem_GU_kF_of_chiU_eq_one b.2 hb)))
    hrG (fun g hg => Units.ext (hres g hg)) hspan ⟨Xc, fun g hg => hXc g.1 (mem_GU_kF_of_chiU_eq_one g.2 hg)⟩
  have hπr : ∀ g : EventuallyGaloisSequences d9.F, ∀ a b, π ((ρ' g).val a b) = iE S.E ((rO g).val a b) := fun g a b =>
    congrArg (fun Z : GL (Fin p) S.E => Z.val a b) (hρ'res g)
  have hπr' : ∀ g : EventuallyGaloisSequences d9.F, ∀ a b, π ((ρ' g)⁻¹.val a b) = iE S.E ((rO g)⁻¹.val a b) := fun g a b => by
    have := congrArg (fun Z : GL (Fin p) S.E => Z⁻¹.val a b) (hρ'res g)
    simp only [r, ← map_inv] at this
    exact this
  obtain ⟨B, ι, g₀, hι, hιo, hιg, hgm, hT⟩ := model S.fd π A₀ f hfo
    ((Finset.univ.image fun q : Fin p × Fin p => (ρ' cΓ).val q.1 q.2) ∪
      (Finset.univ.image fun q : Fin p × Fin p => (ρ' cΓ)⁻¹.val q.1 q.2)) (by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨_, hπr cΓ q.1 q.2⟩
      · exact ⟨_, hπr' cΓ q.1 q.2⟩)
  choose M hM using fun a b => hT ((ρ' cΓ).val a b) (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩))
  choose M' hM' using fun a b => hT ((ρ' cΓ)⁻¹.val a b) (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩))
  have hinj : Function.Injective (ι.mapMatrix : Matrix (Fin p) (Fin p) B.R →+* Matrix (Fin p) (Fin p) A) :=
    Matrix.map_injective hι
  have hMe : ι.mapMatrix (Matrix.of M) = (ρ' cΓ).val := Matrix.ext hM
  have hMe' : ι.mapMatrix (Matrix.of M') = (ρ' cΓ)⁻¹.val := Matrix.ext hM'
  let XB : GL (Fin p) B.R := ⟨Matrix.of M, Matrix.of M', hinj (by simp only [map_mul, map_one, hMe, hMe', Units.mul_inv]),
    hinj (by simp only [map_mul, map_one, hMe, hMe', Units.inv_mul])⟩
  have hXB : Matrix.GeneralLinearGroup.map ι XB = ρ' cΓ := Units.ext hMe
  have hGinj : Function.Injective (Matrix.GeneralLinearGroup.map ι : GL (Fin p) B.R → GL (Fin p) A) :=
    fun a b h => Units.ext (hinj (congrArg Units.val h))
  have hcm : ρ' 1 = 1 := by
    have := hρ'hom 1 trivial 1 trivial
    simpa [th] using this
  have hX1 : XB * inverseTranspose₆ XB = 1 := hGinj (by
    have := hρ'hom cΓ trivial cΓ trivial
    simp only [hcΓ, hcm, show η cΓ = -1 from hcUδ] at this
    rw [map_mul, map_one, ArtinGaloisProofs.PolarisedRepresentationExtension.map_invTranspose₃, hXB, this]
    simp [th])
  have hρg : ∀ g : EventuallyGaloisSequences d9.F, ultralimitQuadraticCharacter S.δ g.1 = 1 →
      Matrix.GeneralLinearGroup.map ι (Matrix.GeneralLinearGroup.map g₀ (ρ₀ g.1)) = ρ' g := fun g h1 => by
    rw [hρ'eq g h1, hρ g.1 (mem_GU_kF_of_chiU_eq_one g.2 h1)]
    refine Units.ext (Matrix.ext fun a b => ?_)
    exact RingHom.congr_fun hιg _
  let ρB := ext (ultralimitQuadraticCharacter S.δ) (fun _ => c') (fun a => Matrix.GeneralLinearGroup.map g₀ (ρ₀ a)) XB
  have hρB : ∀ g : EventuallyGaloisSequences d9.F, Matrix.GeneralLinearGroup.map ι (ρB g.1) = ρ' g := fun g => by
    by_cases h1 : ultralimitQuadraticCharacter S.δ g.1 = 1
    · simp only [ρB, ext, if_pos h1]; exact hρg g h1
    · have h' : ultralimitQuadraticCharacter S.δ g.1 = -1 := (Int.units_eq_one_or _).resolve_left h1
      have hgc : η (g * cΓ) = 1 := by
        rw [map_mul, show η g = -1 from h', show η cΓ = -1 from hcUδ]; simp
      have := hρ'hom (g * cΓ) trivial cΓ trivial
      simp only [mul_assoc, hcΓ, mul_one, hgc] at this
      simp only [ρB, ext, if_neg h1]
      rw [map_mul, hXB, this]
      have e := hρg (g * cΓ) hgc
      rw [show ((g * cΓ : EventuallyGaloisSequences d9.F)).1 = g.1 * fun _ => c' from rfl] at e
      rw [e]
      simp [th]
  have hX0 : Cong (maximalIdeal B.R) XB.val 1 := by
    intro a b
    refine (mem_maximalIdeal _).2 fun hu => ?_
    have h0 : (rO cΓ).val a b - (1 : Matrix (Fin p) (Fin p) (OE S.E)) a b ∈ maximalIdeal (OE S.E) := by
      have := hl0.red c' hcF a b
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, show chi S.s c' = 1 from if_pos hcs] at this
      rw [(hrO cΓ).unique (Near.const c')]
      simpa [sg] using this
    obtain ⟨o, ho⟩ := pt_int π B ι hιo ↑hu.unit⁻¹
    have e : iE S.E ((rO cΓ).val a b - (1 : Matrix (Fin p) (Fin p) (OE S.E)) a b) * iE S.E o = 1 := by
      rw [← ho, map_sub, ← hπr cΓ a b, ← hM a b]
      have h11 : iE S.E ((1 : Matrix (Fin p) (Fin p) (OE S.E)) a b) = π (ι ((1 : Matrix (Fin p) (Fin p) B.R) a b)) := by
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      rw [h11, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
      rw [show (M a b - (1 : Matrix (Fin p) (Fin p) B.R) a b) = XB.val a b - (1 : Matrix (Fin p) (Fin p) B.R) a b
        from rfl, IsUnit.mul_val_inv, map_one, map_one]
    rw [← map_mul, ← map_one (iE S.E)] at e
    exact (mem_maximalIdeal _).1 h0 (IsUnit.of_mul_eq_one _ (coefficientEmbedding_injective₂ e))
  have hconj : ∀ a ∈ EventuallyGaloisSequences (kF S.δ d9.F), Matrix.GeneralLinearGroup.map g₀ (ρ₀ ((fun _ => c') * a * fun _ => c'))
      = XB * inverseTranspose₆ (Matrix.GeneralLinearGroup.map g₀ (ρ₀ a)) * XB⁻¹ := fun a ha => by
    obtain ⟨haF, h1⟩ := mem_GU_and_chiU_eq_one_of_mem_GU_kF ha
    let g : EventuallyGaloisSequences d9.F := ⟨a, haF⟩
    have h1' : η (cΓ * g * cΓ) = 1 := by
      rw [map_mul, map_mul, show η g = 1 from h1, show η cΓ = -1 from hcUδ]; simp
    apply hGinj
    rw [map_mul, map_mul, map_inv, ArtinGaloisProofs.PolarisedRepresentationExtension.map_invTranspose₃, hXB]
    refine (hρg (cΓ * g * cΓ) h1').trans ?_
    rw [show a = g.1 from rfl, hρg g h1]
    have e1 := hρ'hom (cΓ * g) trivial cΓ trivial
    have e2 := hρ'hom cΓ trivial g trivial
    have e3 := hρ'hom cΓ trivial cΓ trivial
    simp only [hcΓ, hcm, show η cΓ = -1 from hcUδ] at e3
    rw [e1, e2]
    simp only [map_mul, show η g = 1 from h1, show η cΓ = -1 from hcUδ]
    simp only [th, mul_one, show (-1 : ℤˣ) ≠ 1 by decide, if_false] at e3 ⊢
    rw [show inverseTranspose₆ (ρ' cΓ) = (ρ' cΓ)⁻¹ from (inv_eq_of_mul_eq_one_right e3.symm).symm]
  have hlimB : LimLift p S.δ S.s d9.F Q ρB :=
    limLift_ext S d9.F hFS hδ Q A₀ B g₀ hgm ρ₀ hlim c' hcF hcc hcδ hcs hI XB hX1 hX0 hconj
  let ρF : (ℕ → G) → GL (Fin p) A := fun g => Matrix.GeneralLinearGroup.map ι (ρB g)
  have hρF : ∀ g ∈ EventuallyGaloisSequences (kF S.δ d9.F), ρF g = ρ g := fun g hg => by
    obtain ⟨hgF, h1⟩ := mem_GU_and_chiU_eq_one_of_mem_GU_kF hg
    exact (hρB ⟨g, hgF⟩).trans (hρ'eq ⟨g, hgF⟩ h1)
  have hφ : ∀ i, ∀ n, (Q n).φ i ∈ Gal (kF S.δ d9.F) ∧ (Q n).τ i ∈ Gal (kF S.δ d9.F) := fun i n => by
    refine ⟨hKkF _ (mem_gal.2 fun x hx => ?_), hKkF _ (gal_le le_sup_left
      (hIK _ ((hok n).max i).1 _ ((hok n).tame i).1))⟩
    have hf := (hok n).frob i
    rw [hP n i] at hf
    have := (d11.frob i i.2 n).2.2 _ hf x (((le_sup_left.trans le_sup_left).trans (d11.big n)) hx)
    rw [inv_inv] at this
    rw [this]
    exact mem_gal.1 (gal_le le_sup_left (d11.refl i i.2).1.2.1) x hx
  refine ⟨ρF, ⟨⟨B, ι, ρB, hιo, hlimB, fun g _ => rfl, fun i => ?_⟩, fun g hg j => ?_, fun P hP' hpP => ?_⟩, ?_⟩
  · obtain ⟨e₀, ⟨he1, he2, he3⟩, hτ⟩ := hproj i
    have hφU : (fun n => (Q n).φ i) ∈ EventuallyGaloisSequences (kF S.δ d9.F) := Filter.Eventually.of_forall fun n => (hφ i n).1
    have hBφ : (ρB fun n => (Q n).φ i) = Matrix.GeneralLinearGroup.map g₀ (ρ₀ fun n => (Q n).φ i) := by
      simp only [ρB, ext, if_pos (mem_GU_and_chiU_eq_one_of_mem_GU_kF hφU).2]
    refine ⟨g₀.mapMatrix e₀, ⟨by rw [← map_mul, he1], ?_, fun a b => ?_⟩, ?_⟩
    · rw [hBφ]; exact he2.map g₀.mapMatrix
    · have := he3 a b
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at this ⊢
      have e : g₀ (eb p A₀.R a b) = eb p B.R a b := by simp [eb, apply_ite g₀, Matrix.diagonal_apply]
      rw [← e]
      simpa using hgm _ this
    · rw [hρF _ (Filter.Eventually.of_forall fun n => (hφ i n).2), hτ]
      congr 2
      ext a b
      exact (RingHom.congr_fun hιg _).symm
  · refine (hrO ⟨g, hg⟩ j).mono fun n hn a b => ⟨(rO ⟨g, hg⟩).val a b, ?_, ?_⟩
    · exact Ideal.Quotient.eq.1 (congrArg (fun Z : GL (Fin p) _ => Z.val a b) hn)
    · rw [← hπ, map_sub, AlgHom.commutes, show ρF g = ρ' ⟨g, hg⟩ from hρB ⟨g, hg⟩, hπr]
      exact sub_self _
  · intro j hj
    have hdec : Dec P ⊓ Gal d9.F = Dec P ⊓ Gal d9.K := le_antisymm
      (fun g hg => ⟨hg.1, gal_le le_sup_left (mem_gal.2 (d9.large.2.1 P ⟨hP', hpP⟩ g hg))⟩)
      (fun g hg => ⟨hg.1, gal_le (F_le_K d9) hg.2⟩)
    obtain ⟨m, b, σ, hσ, heq⟩ := hcrys P hP' hpP j hj
    refine ⟨m, b, σ, ?_, fun γ hγ a b' x y => ?_⟩
    · convert hσ using 1
      simp only [DworkFamily.St.localGaloisSubgroup]
      exact congrArg _ hdec
    · have hγ' : DworkFamily.St.res j γ ∈ Dec P ⊓ Gal d9.K := hdec ▸ hγ
      show _ = ((Algebra.leftMulMatrix b ((ρF fun _ => DworkFamily.St.res j γ).val a b') x y : S.E) : Ql p)
      rw [hρF _ (Filter.Eventually.of_forall fun _ => hKkF _ hγ'.2)]
      exact heq γ hγ' a b' x y
  · intro P n hP' hpP hq φ hφ'
    obtain ⟨φ₀, h₀, hh⟩ := frob_pow (k' := d9.K ⊔ d6.Mt) le_sup_left hq hφ'
    obtain ⟨Hf, hH, hρH⟩ := hfrob P n hP' hpP hq φ₀ h₀
    set h := (φ₀ ^ n)⁻¹ * φ with hdef
    have hev : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ¬ (Q m).S p S.F P := by
      refine Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite ?_
      rw [Filter.eventually_cofinite]
      refine Set.Finite.subset (Set.finite_iUnion (f := fun i : d11.gs =>
        {m | LieOverSamePlace d9.F (d11.q i m) P}) fun i => Set.Subsingleton.finite fun m hm m' hm' =>
          (d11.dist i i.2 i i.2 m m' (hm.trans hm'.symm)).2) fun m hm => ?_
      simp only [Set.mem_ofPred_eq, not_not] at hm
      rcases hm with hm | ⟨i, hi⟩
      · exact absurd hm hpP
      · rw [hP m i, hFS] at hi
        obtain ⟨g, hg, rfl⟩ := hi
        exact Set.mem_iUnion.2 ⟨i, (ArtinGaloisProofs.PolarizedExtensionReduction.samePl_smul hg _).symm⟩
    have hhK : h ∈ Gal (kF S.δ d9.F) := hKkF _ hh.2
    have hone : ρ₀ (fun _ => h) = 1 := by
      refine ArtinGaloisProofs.UltralimitLink.haus_GL fun j => ?_
      obtain ⟨σ, hσ, heq⟩ := hlim.lev j
      obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := ((hσ.and hev).and (heq (fun _ => h)
        (Filter.Eventually.of_forall fun _ => by rw [hFS]; exact hhK))).exists
      have e := (hm1.2 P hP' hm2 h ⟨hh.1, by rw [hFS]; exact hhK⟩).1
      rw [map_one, ← IsLocalRing.ringJacobson_eq_maximalIdeal A₀.R, hm3, e]
    have hU : ∀ a ∈ Gal d9.K, (fun _ => a : ℕ → G) ∈ EventuallyGaloisSequences (kF S.δ d9.F) := fun a ha =>
      Filter.Eventually.of_forall fun _ => hKkF _ ha
    have hmul : ∀ a ∈ Gal d9.K, ∀ b ∈ Gal d9.K, ρ (fun _ => a * b) = ρ (fun _ => a) * ρ fun _ => b := by
      intro a ha b hb
      have := hlim.hom
      rw [hFS] at this
      rw [hρ _ (hU a ha), hρ _ (hU b hb), hρ _ (hU _ (mul_mem ha hb)), ← map_mul]
      exact congrArg _ (this _ (hU a ha) _ (hU b hb))
    let Φ : Gal d9.K →* GL (Fin p) A := MonoidHom.mk' (fun a => ρ fun _ => a.1) fun a b => hmul a.1 a.2 b.1 b.2
    have hρh : Φ ⟨h, hh.2⟩ = 1 := by
      show ρ (fun _ => h) = 1
      rw [hρ _ (hU h hh.2), hone, map_one]
    have hφK : φ ∈ Gal d9.K := by
      have := mul_mem (pow_mem h₀.1 n) hh.2
      rwa [hdef, mul_inv_cancel_left] at this
    have hΦ : Φ ⟨φ, hφK⟩ = Φ ⟨φ₀, h₀.1⟩ ^ n := by
      rw [← map_pow, show (⟨φ, hφK⟩ : Gal d9.K) = ⟨φ₀, h₀.1⟩ ^ n * ⟨h, hh.2⟩ from Subtype.ext (by simp [hdef]),
        map_mul, hρh, mul_one]
    have hfin : (ρF fun _ => φ⁻¹) = (ρ fun _ => φ₀⁻¹) ^ n := by
      rw [hρF _ (hU _ (inv_mem hφK))]
      show Φ ⟨φ, hφK⟩⁻¹ = Φ ⟨φ₀, h₀.1⟩⁻¹ ^ n
      rw [map_inv, map_inv, hΦ, inv_pow]
    obtain ⟨m₁, M₁, e₁, e₁'⟩ := hH
    obtain ⟨m₂, M₂, e₂, e₂'⟩ := hρH
    refine ⟨m₁, M₁, e₁, ?_⟩
    rw [hfin, Units.val_pow_eq_pow_val, e₁', ← e₂']
    have hm : m₂ = p := by
      have := congrArg Polynomial.natDegree e₂
      rwa [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Fintype.card_fin] at this
    subst hm
    exact charpoly_pow_congr (K := S.E) e₂ n

end ArtinGalois.BNodes
