import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.InertCyclicStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ}

structure WeightDataAtEll₂ (e : ℕ) (K : Fld) (T : Finset (Ideal Zb)) (ψ : Ideal Zb → Fin c → G → (Ol l)ˣ)
    (v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ) (w : Fin c → ℤ) : Prop where
  fd : Fd K
  cov : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)
  ch : ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ t j)) ∧
    PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ t j)) fun τ => {v t j τ}
  wt : ∀ t ∈ T, ∀ τ, PadicHodge.Ind τ t → (Finset.univ.val.map fun j => v t j τ) = Finset.univ.val.map w
  sym : (Finset.univ.val.map fun j => 2 * (e : ℤ) - w j) = Finset.univ.val.map w

structure Dat (e : ℕ) (K : Fld) (T : Finset (Ideal Zb)) (ψ : Ideal Zb → Fin c → G → (Ol l)ˣ)
    (D : Set (Ideal Zb)) (L M Mt L₂ : Fld) (σ : Fin c → G) (θ : G → (Ol l)ˣ) : Prop where
  har : HarrisFields c L M Mt L₂ σ
  le : K ≤ L
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal Mt
  rep : IsRep (Gal M) (c1 θ)
  pol : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
    eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  wild : ∀ P ∈ D, Wild L M Mt L₂ σ θ P
  lT : ∀ t ∈ T, ∀ s ∈ Gal K, ∃ π : Equiv.Perm (Fin c), ∀ j, ∀ g ∈ Ine (s • t) ⊓ Gal L,
    θ ((σ j)⁻¹ * g * σ j) = ψ t (π j) (s⁻¹ * g * s)

variable {e : ℕ} {K L M Mt L₂ : Fld} {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ}
  {v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ} {w : Fin c → ℤ} {D : Set (Ideal Zb)} {σ : Fin c → G}
  {θ : G → (Ol l)ˣ}

theorem chi_ex [NumberField M] (I : WeightDataAtEll₂ e K T ψ v w) (d : Dat e K T ψ D L M Mt L₂ σ θ) (ι : Ql l ≃+* ℂ) :
    ∃ χ : Cusp M (Fin 1), IsUnitaryConjSelfDual χ ∧ IsAttachedIntegerExponent χ ι e (c1 θ) ∧
    (∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
      (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
        Finset.univ.val.map fun j => ((e - w j : ℤ) : ℂ)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}) ∧
      ((l : Zb) ∈ P → Sph χ P) := by
  obtain ⟨u, hu1, hu2⟩ := wt_ex d.har d.rep d.ell fun P hP hl =>
    alpha_deRham d.har I.fd d.le d.rep d.pol I.cov I.ch I.wt I.sym d.ell d.lT hP hl
  obtain ⟨χ, a1, a2, a3, a4, -⟩ := PolarisedDeformation.K.ch l M ι e θ u d.har.fdM d.rep (fun s hs sn g hg => by
    have := d.pol s hs sn g hg
    rwa [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat] at this) fun P hP hl => (hu1 P hP hl).2
  refine ⟨χ, a1, a2, ⟨fun φ => ((e - u (ι.symm.toRingHom.comp φ) : ℤ) : ℂ), fun φ => ⟨?_, ?_⟩⟩,
    fun P hP => ⟨(a4 P hP).1, fun hl => ((a4 P hP).2 hl).2 (hu1 P hP hl).1⟩⟩
  · have := a3 (ι.symm.toRingHom.comp φ)
    rwa [show ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ from RingHom.ext fun x => by simp] at this
  · have := congrArg (Multiset.map fun a : ℤ => ((e - a : ℤ) : ℂ)) (hu2 (ι.symm.toRingHom.comp φ))
    rw [Multiset.map_map, Multiset.map_map] at this
    exact this

lemma c1_one {g : G} : c1 θ g = 1 ↔ θ g = 1 :=
  ⟨fun h => Units.ext (by
    simpa [TensorProductLifting.dg] using congrArg (fun x : GL (Fin 1) (Ol l) => x.val 0 0) h),
   fun h => Units.ext (by simp [TensorProductLifting.dg, h])⟩

theorem ram_ex (hLo : PolarisedDeformation.K.Lo) (I : WeightDataAtEll₂ e K T ψ v w) (d : Dat e K T ψ D L M Mt L₂ σ θ) (ι : Ql l ≃+* ℂ) :
    (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧
      ∀ g ∈ Ine P ⊓ Gal M, g ∈ Gal N → θ g = 1 := by
  have := hu.nf d.har.fdM
  obtain ⟨χ, a1, ⟨-, B, hB⟩, -, a4⟩ := chi_ex I d ι
  refine ⟨⟨B, fun P hP o g hg => c1_one.1 ((hB P hP o).2.1 g hg)⟩, fun P hP hl => ?_⟩
  obtain ⟨N, fN, gN, hN⟩ := ((hLo 1 M χ P one_pos d.har.fdM a1.1).2.2.2.2.2.2.2.1 _ ((a4 P hP).1 hl)).2.2.2
  refine ⟨N, fN, fun g h hh => gN.2 g (Gal_bot g) h hh, fun g hg gn => units_eq (ι.injective ?_)⟩
  simpa using hN _ (Multiset.mem_singleton_self _) g ⟨hg, gn⟩

lemma harrisFields_conj_mem_inertia (h : HarrisFields c L M Mt L₂ σ) (j : Fin c) {P : Ideal Zb} {g : G} (hg : g ∈ Ine P) (hm : g ∈ Gal Mt) :
    (σ j)⁻¹ * g * σ j ∈ Ine ((σ j)⁻¹ • P) ⊓ Gal M :=
  Subgroup.mem_inf.2 ⟨by simpa using conj_mem_inertia_smul₁₀ (g := (σ j)⁻¹) hg, Gal_anti (harrisFields_inducing_le_top₂ h) (by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal₂ h j))) g hm)⟩

theorem fil_of [NumberField M] (hLo : PolarisedDeformation.K.Lo) (I : WeightDataAtEll₂ e K T ψ v w) (d : Dat e K T ψ D L M Mt L₂ σ θ)
    (hD : IsSplitPlaceSetAwayFromEll l K D) (ι : Ql l ≃+* ℂ)
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) :
    ∃ χ, Fil L M Mt L₂ σ ι e w D θ (ind d.har (c1_hom d.rep)) χ := by
  have h := d.har
  have hθ := c1_hom d.rep
  have fL := h.fdL.1.fd
  obtain ⟨χ, a1, a2, a3, a4⟩ := chi_ex I d ι
  have rW := ind_rep h hθ (c1_cont d.rep)
  refine ⟨χ, a1, a2, ind_isInd h hθ, rW, ind_pol h hθ d.pol, fun s hs sn g hg => ?_, a3,
    fun P hP => (a4 P hP).1, fun P hP nD => ⟨?_, d.out P hP nD, fun hl g hg => ?_⟩, d.wild,
    fun P hP hl => ⟨d.ell P hP hl, ?_⟩⟩
  · have p := d.pol s hs sn g hg
    have u1 : θ g⁻¹ * θ g = 1 := by rw [← hθ _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one hθ]
    have yy : ((θ g⁻¹ : Ol l) : Ql l) * ((θ g : Ol l) : Ql l) = 1 := by
      simpa using congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) u1
    simp only [Matrix.trace_fin_one, c1_gen]
    linear_combination ((θ g⁻¹ : Ol l) : Ql l) * p -
      eps l g ^ (2 * e) * ((θ (s * g * s⁻¹) : Ol l) : Ql l) * yy
  · by_cases hl : (l : Zb) ∈ P
    · exact (a4 P hP).2 hl
    · have lo := hLo 1 M χ P one_pos h.fdM a1.1
      refine lo.2.2.2.1.2 ((lo.2.2.2.2.2.2.2.1 _ ((a4 P hP).1 hl)).2.2.1 _ ?_)
      rw [Multiset.replicate_one]
      exact Multiset.Rel.cons (fun g hg => by simp [unr P hP nD hl g hg]) Multiset.Rel.zero
  · have gM := d.out P hP nD hg
    rw [ind_diag h hθ gM]
    have one : ∀ j, θ ((σ j)⁻¹ * g * σ j) = 1 := fun j =>
      unr _ (WeilDeligneTheory.A.max_smul hP _) (fun z => nD (by
        simpa using hD.inv _ z (σ j) (Gal_anti (inf_le_left.trans d.le) (harrisFields_rep_mem_gal₂ h j))))
        (fun z => hl (Same.nat (k := L) ⟨σ j, harrisFields_rep_mem_gal₂ h j, by simp⟩ z)) _ (harrisFields_conj_mem_inertia h j hg.1 gM)
    exact Units.ext (by simp [TensorProductLifting.dg, one])
  · obtain ⟨a, b1, b2⟩ := alpha_deRham h I.fd d.le d.rep d.pol I.cov I.ch I.wt I.sym d.ell d.lT hP hl
    have eq : ∀ g ∈ loc L P, ind h hθ g = TensorProductLifting.dg (fun j x => θ ((σ j)⁻¹ * x * σ j)) g :=
      fun g hg => ind_diag h hθ (d.ell P hP hl hg)
    have cl := kf.deRham_diagonal_characters (at_of hP hl : LocalLiftingRing.At l L P) (fun j x => θ ((σ j)⁻¹ * x * σ j))
      (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun j => isCharacter_of_isRep₂ (b1 j).1.1.2.2.2)
    have iso : Iso (loc L P) (gen (TensorProductLifting.dg fun j x => θ ((σ j)⁻¹ * x * σ j))) (gen (ind h hθ)) :=
      ⟨1, fun g hg => by simp only [one_mul, inv_one, mul_one, gen, eq g hg]⟩
    exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fL le_rfl iso (cl.1.2 fun j => (b1 j).1),
      deRham_congr_weights₂ (PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL le_rfl iso (cl.2 a fun j => (b1 j).2)) b2⟩

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime]

def ru (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (kl l)ˣ := Units.map (IsLocalRing.residue (Ol l)).toMonoidHom

lemma red_c1 {a b : G → (Ol l)ˣ} {g g' : G} : red (c1 a) g = red (c1 b) g' ↔ ru l (a g) = ru l (b g') :=
  ⟨fun h => Units.ext (by
    simpa [red, TensorProductLifting.dg, ru] using congrArg (fun x : GL (Fin 1) (kl l) => x.val 0 0) h),
   fun h => Units.ext (by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [red, TensorProductLifting.dg, ru] using congrArg Units.val h)⟩

lemma exists_finite_field_ru_eq_one {M : Fld} (fM : FiniteDimensional ℚ M) {a : G → (Ol l)ˣ} (h : IsRep (Gal M) (c1 a)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, g ∈ Gal M ∧ ru l (a g) = 1 := by
  obtain ⟨N, fN, hN⟩ := exists_ker fM h
  refine ⟨N, fN, fun g hg => ⟨(hN g hg).1, Units.ext ?_⟩⟩
  simpa [red, TensorProductLifting.dg, ru] using congrArg (fun x : GL (Fin 1) (kl l) => x.val 0 0) (hN g hg).2

lemma isCh_comp_ru_for_teichmuller {M : Fld} (fM : FiniteDimensional ℚ M) {a : G → (Ol l)ˣ} (h : TensorProductLifting.IsCh (Gal M) a)
    (ω : (kl l)ˣ →* (Ol l)ˣ) : TensorProductLifting.IsCh (Gal M) fun g => ω (ru l (a g)) := by
  obtain ⟨N, fN, hN⟩ := exists_finite_field_ru_eq_one fM (rep_of h)
  refine ⟨fun x hx y hy => by simp only [h.1 x hx y hy, map_mul], fun g₀ h₀ => ?_⟩
  have n : {g : G | g₀⁻¹ * g ∈ Gal N} ∈ nhds g₀ :=
    ((isOpen_Gal N).preimage (by fun_prop : Continuous fun g : G => g₀⁻¹ * g)).mem_nhds (by simp)
  refine (ContinuousAt.congr (continuousAt_const (y := ((ω (ru l (a g₀)) : Ol l) : Ql l))) ?_).continuousWithinAt
  filter_upwards [n] with g hg
  have := h.1 g₀ h₀ _ (hN _ hg).1
  rw [mul_inv_cancel_left] at this
  rw [this, map_mul, (hN _ hg).2, mul_one]

theorem exists_polarised_character {M : Fld} (hM : Fd M) {I : Type} [Finite I] (P : I → Ideal Zb) (ψ : I → G → (Ol l)ˣ) (e : ℕ)
    (hm : ∀ i, (P i).IsMaximal ∧ Spl M (P i)) (hd : ∀ i i', Same (kp M) (P i) (P i') → i = i')
    (hl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same (kp M) (P i) Q)
    (hψ : ∀ i, IsRep (loc M (P i)) (c1 (ψ i)) ∧ ((l : Zb) ∈ P i → PadicHodge.cris 1 l M (P i) (c1 (ψ i)))) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal M) (c1 θ) ∧ (∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      ∀ i, ∀ g ∈ Ine (P i) ⊓ Gal M, θ g = ψ i g := by
  obtain ⟨E₀, hE, le, -⟩ := hM.2.1
  have E := hs.sup_eq hM hE le
  have := WeilDeligneTheory.A.exists_crystalline_character_split (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity) (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) hM.1.tr hE P ψ ((2 * e : ℕ) : ℤ)
    (by push_cast; exact even_two_mul _) (fun i => ⟨(hm i).1, fun g hg => Gal_anti le ((hm i).2 hg)⟩) hd hl
    (by rw [E]; exact hψ)
  rw [E] at this
  obtain ⟨θ, a, b, -, d⟩ := this
  refine ⟨θ, a, fun s hs sn g hg => ?_, d⟩
  have := b s hs (fun z => sn (by rw [← E, Gal_sup]; exact ⟨hs, z⟩)) g hg
  rwa [zpow_natCast] at this

theorem exists_congruent_polarised_characters {M : Fld} (hM : Fd M) {I : Type} [Finite I] (P : I → Ideal Zb)
    (ψ : Bool → I → G → (Ol l)ˣ) (e : ℕ)
    (hm : ∀ i, (P i).IsMaximal ∧ Spl M (P i)) (hd : ∀ i i', Same (kp M) (P i) (P i') → i = i')
    (hl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same (kp M) (P i) Q)
    (hψ : ∀ b i, IsRep (loc M (P i)) (c1 (ψ b i)) ∧ ((l : Zb) ∈ P i → PadicHodge.cris 1 l M (P i) (c1 (ψ b i))))
    (hr : ∀ i, ∀ g ∈ Ine (P i) ⊓ Gal M, ru l (ψ false i g) = ru l (ψ true i g)) :
    ∃ θ : Bool → G → (Ol l)ˣ, (∀ b, IsRep (Gal M) (c1 (θ b)) ∧ (∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ b g : Ol l) : Ql l) * ((θ b (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      ∀ i, ∀ g ∈ Ine (P i) ⊓ Gal M, θ b g = ψ b i g) ∧ ∀ g, ru l (θ false g) = ru l (θ true g) := by
  obtain ⟨f, f1, f2, f3⟩ := exists_polarised_character hM P (ψ false) e hm hd hl (hψ false)
  obtain ⟨t, t1, t2, t3⟩ := exists_polarised_character hM P (ψ true) e hm hd hl (hψ true)
  obtain ⟨ω, hω⟩ := TensorProductLifting.teich l
  have rω : ∀ x, ru l (ω x) = x := fun x => Units.ext (hω x)
  have cδ := WeilDeligneTheory.A.isWeilCharacter_mul (isCharacter_of_isRep₂ t1) (WeilDeligneTheory.A.isWeilCharacter_inv (isCharacter_of_isRep₂ f1))
  refine ⟨fun b => cond b t fun g => f g * ω (ru l (t g * (f g)⁻¹)), fun b => ?_, fun g => by simp [rω]⟩
  cases b
  · refine ⟨rep_of (WeilDeligneTheory.A.isWeilCharacter_mul (isCharacter_of_isRep₂ f1) (isCh_comp_ru_for_teichmuller hM.1.fd cδ ω)), fun s hs sn g hg => ?_,
      fun i g hg => ?_⟩
    · have e1 : t g * t (s * g * s⁻¹) = f g * f (s * g * s⁻¹) := units_eq (by
        simp only [Units.val_mul, MulMemClass.coe_mul]
        exact mul_left_cancel₀ (pow_ne_zero _ (PolarisedDeformation.hu.eps_ne g)) ((t2 s hs sn g hg).trans (f2 s hs sn g hg).symm))
      have e2 : (t g * (f g)⁻¹) * (t (s * g * s⁻¹) * (f (s * g * s⁻¹))⁻¹) = 1 := by
        rw [mul_mul_mul_comm, e1, ← mul_inv, mul_inv_cancel]
      have e3 : (f g * ω (ru l (t g * (f g)⁻¹))) *
          (f (s * g * s⁻¹) * ω (ru l (t (s * g * s⁻¹) * (f (s * g * s⁻¹))⁻¹))) = f g * f (s * g * s⁻¹) := by
        rw [mul_mul_mul_comm, ← map_mul ω, ← map_mul (ru l), e2, map_one, map_one, mul_one]
      have e4 := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) e3
      simp only [Units.val_mul (_ * _) (_ * _), Units.val_mul (f g) (f _), MulMemClass.coe_mul] at e4
      have := f2 s hs sn g hg
      rw [← e4] at this
      exact this
    · show f g * ω (ru l (t g * (f g)⁻¹)) = _
      rw [map_mul, map_inv, t3 i g hg, f3 i g hg, hr i g hg, mul_inv_cancel, map_one, mul_one]
  · exact ⟨t1, t2, t3⟩

lemma sign_ex {M : Fld} {θ : G → (Ol l)ˣ} {e : ℕ} (hθ : IsHom (Gal M) θ)
    (hp : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {u : Ideal Zb} (hu : u.IsMaximal) (hl : (l : Zb) ∉ u) {g : G} (hg : g ∈ Gal (kp M)) {x : G}
    (hx : x ∈ Ine u ⊓ Gal M) : θ (g * x * g⁻¹) = if g ∈ Gal M then θ x else (θ x)⁻¹ := by
  split_ifs with a
  · rw [hθ _ (mul_mem a hx.2) _ (inv_mem a), hθ _ a _ hx.2, mul_comm (θ g), mul_assoc,
      ← hθ _ a _ (inv_mem a), mul_inv_cancel, hom_one hθ, mul_one]
  · have := hp g hg a x hx.2
    rw [LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hu hl hx.1, one_pow, one_mul] at this
    exact eq_inv_of_mul_eq_one_right (units_eq (by simpa using this))

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

def IsNonsplitIn (L M L₂ : Fld) (σ : Fin c → G) (P : Ideal Zb) : Prop :=
  loc L P ≤ Gal L₂ ∧ ∀ j, ∃ g ∈ loc L P, (σ j)⁻¹ * g ∈ Gal M

lemma mem_local_of_mem_inertia₂ {k : Fld} {P : Ideal Zb} {g : G} (h : g ∈ Ine P) (h' : g ∈ Gal k) : g ∈ loc k P :=
  Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer _ h, h'⟩

lemma dec_conj {P : Ideal Zb} {g x : G} (h : x ∈ Dec (g • P)) : g⁻¹ * x * g ∈ Dec P := by
  show (g⁻¹ * x * g) • P = P
  have : x • g • P = g • P := h
  rw [mul_smul, mul_smul, this, inv_smul_smul]

lemma inv_conj_mem_inertia_of_smul {P : Ideal Zb} {g x : G} (h : x ∈ Ine (g • P)) : g⁻¹ * x * g ∈ Ine P := by
  simpa using conj_mem_inertia_smul₁₀ (g := g⁻¹) h

lemma inv_conj_mem_gal_of_fd {K : Fld} (h : Fd K) {g x : G} (hg : g ∈ Gal (kp K)) (hx : x ∈ Gal K) : g⁻¹ * x * g ∈ Gal K := by
  simpa using conj_mem_gal_of_cm₃ h.1 (inv_mem hg) hx

lemma relIndex_local_of_isNonsplitIn (h : HarrisFields c L M Mt L₂ σ) {P : Ideal Zb} (n : IsNonsplitIn L M L₂ σ P) :
    (loc M P).relIndex (loc L P) = c := by
  choose gg hgg hgu using n.2
  let f : Fin c → loc L P ⧸ (loc M P).subgroupOf (loc L P) := fun j => QuotientGroup.mk ⟨gg j, hgg j⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j e => (harrisFields_inv_mul_mem_iff h i j).1 ?_, fun q => ?_⟩
    · have z : (gg i)⁻¹ * gg j ∈ Gal M := by
        have := QuotientGroup.eq.1 e
        exact (show (gg i)⁻¹ * gg j ∈ loc M P from this).2
      have e : (σ i)⁻¹ * σ j = ((σ i)⁻¹ * gg i) * ((gg i)⁻¹ * gg j) * ((σ j)⁻¹ * gg j)⁻¹ := by group
      rw [e]; exact mul_mem (mul_mem (hgu i) z) (inv_mem (hgu j))
    · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, hj, -⟩ := h.rep x hx.2
      refine ⟨j, QuotientGroup.eq.2 ?_⟩
      show (gg j)⁻¹ * x ∈ loc M P
      refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (mul_mem (inv_mem (hgg j)) hx)).1, ?_⟩
      simpa [mul_assoc] using mul_mem (inv_mem (hgu j)) hj
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_eq_of_bijective f bij]; simp

lemma inertia_mem_gal_top_of_isNonsplitIn (h : HarrisFields c L M Mt L₂ σ) {P : Ideal Zb} (n : IsNonsplitIn L M L₂ σ P) {x : G} (hx : x ∈ Ine P ⊓ Gal M) :
    x ∈ Gal Mt := by
  rw [h.cap]; exact Subgroup.mem_inf.2 ⟨hx.2, n.1 (mem_local_of_mem_inertia₂ hx.1 (Gal_anti h.le hx.2))⟩

def IsWildWithDistinctConjugates (L M : Fld) (c : ℕ) (u : Ideal Zb) (φ : G → (Ol l)ˣ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ u ∧ p.Coprime c ∧ (∀ x ∈ Ine u ⊓ Gal M, φ x ^ p = 1) ∧
    ∀ g ∈ loc L u, g ∉ Gal M → ∃ x ∈ Ine u ⊓ Gal M, φ (g * x * g⁻¹) ≠ φ x

lemma exists_wildCharacter_of_isNonsplitIn (h : HarrisFields c L M Mt L₂ σ) {u : Ideal Zb} (hu : u.IsMaximal) (n : IsNonsplitIn L M L₂ σ u)
    (hp : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ u ∧ p.Coprime c) :
    ∃ φ : G → (Ol l)ˣ, IsRep (loc M u) (c1 φ) ∧ IsWildWithDistinctConjugates L M c u φ := by
  obtain ⟨p, p1, p2, p3⟩ := hp
  obtain ⟨φ, a, b, d⟩ := locWild l L M u p h.fdM.1.fd h.le hu p1 p2
    (fun g hg x hx => Gal_anti (harrisFields_inducing_le_top₂ h) (h.comm g (n.1 hg) x (n.1 hx))) (by rwa [relIndex_local_of_isNonsplitIn h n])
  exact ⟨φ, a, p, p1, p2, p3, b, d⟩

lemma wild_of (h : HarrisFields c L M Mt L₂ σ) {θ φ : G → (Ol l)ˣ} {e : ℕ} (hθ : IsHom (Gal M) θ)
    (hp : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {u : Ideal Zb} (hm : u.IsMaximal) (hl : (l : Zb) ∉ u) {g : G} (hg : g ∈ Gal (kp M))
    (n : IsNonsplitIn L M L₂ σ u) (n' : IsNonsplitIn L M L₂ σ (g • u)) (w : IsWildWithDistinctConjugates L M c u φ)
    (eq : ∀ x ∈ Ine u ⊓ Gal M, θ x = φ x) : Wild L M Mt L₂ σ θ (g • u) := by
  obtain ⟨p, p1, p2, p3, w1, w2⟩ := w
  refine ⟨n'.1, n'.2, p, p1, Same.nat ⟨g, hg, rfl⟩ p2, p3, fun y hy => ?_, fun y hy yn => ?_⟩
  · have m : g⁻¹ * y * g ∈ Ine u ⊓ Gal M :=
      ⟨inv_conj_mem_inertia_of_smul hy.1, inv_conj_mem_gal_of_fd h.fdM hg (Gal_anti (harrisFields_inducing_le_top₂ h) hy.2)⟩
    have := sign_ex hθ hp hm hl hg m
    rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group, eq _ m] at this
    rw [this]; split_ifs <;> simp [w1 _ m]
  · have gL : g ∈ Gal (kp L) := Gal_anti (hu.totally_real_subfield_mono h.le) hg
    have y1 : g⁻¹ * y * g ∈ loc L u := Subgroup.mem_inf.2 ⟨dec_conj hy.1, inv_conj_mem_gal_of_fd h.fdL gL hy.2⟩
    obtain ⟨x, hx, ne⟩ := w2 _ y1 fun z => yn (by simpa [mul_assoc] using conj_mem_gal_of_cm₃ h.fdM.1 hg z)
    have m1 : g * x * g⁻¹ ∈ Ine (g • u) ⊓ Gal M := ⟨conj_mem_inertia_smul₁₀ hx.1, conj_mem_gal_of_cm₃ h.fdM.1 hg hx.2⟩
    have m2 : (g⁻¹ * y * g) * x * (g⁻¹ * y * g)⁻¹ ∈ Ine u ⊓ Gal M := ⟨conj_mem_inertia_of_mem_decomposition₆ y1.1 hx.1,
      Gal_anti (harrisFields_inducing_le_top₂ h) (h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) y1.2) _ (inertia_mem_gal_top_of_isNonsplitIn h n hx))⟩
    refine ⟨g * x * g⁻¹, ⟨m1.1, inertia_mem_gal_top_of_isNonsplitIn h n' m1⟩, fun z => ne ?_⟩
    rw [show y * (g * x * g⁻¹) * y⁻¹ = g * ((g⁻¹ * y * g) * x * (g⁻¹ * y * g)⁻¹) * g⁻¹ by group,
      sign_ex hθ hp hm hl hg m2, sign_ex hθ hp hm hl hg hx, eq _ m2, eq _ hx] at z
    split_ifs at z
    · exact z
    · exact inv_injective z

lemma eq_conj {M : Fld} (hM : Fd M) {θ θ' : G → (Ol l)ˣ} {e : ℕ} (hθ : IsHom (Gal M) θ) (hθ' : IsHom (Gal M) θ')
    (hp : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    (hp' : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ' g : Ol l) : Ql l) * ((θ' (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {u : Ideal Zb} (hm : u.IsMaximal) (hl : (l : Zb) ∉ u) {g : G} (hg : g ∈ Gal (kp M)) {y : G}
    (hy : y ∈ Ine (g • u) ⊓ Gal M) :
    ((∀ x ∈ Ine u ⊓ Gal M, θ x = θ' x) → θ y = θ' y) ∧ ((∀ x ∈ Ine u ⊓ Gal M, θ x = 1) → θ y = 1) := by
  have m : g⁻¹ * y * g ∈ Ine u ⊓ Gal M := ⟨inv_conj_mem_inertia_of_smul hy.1, inv_conj_mem_gal_of_fd hM hg hy.2⟩
  have a := sign_ex hθ hp hm hl hg m
  have b := sign_ex hθ' hp' hm hl hg m
  rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at a b
  exact ⟨fun q => by rw [a, b, q _ m], fun q => by rw [a, q _ m]; simp⟩

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}

lemma spl_smul (hK : Fd K) {t : Ideal Zb} {y : G} (hy : y ∈ Gal (kp K)) (s : Spl K t) : Spl K (y • t) :=
  fun g hg => by
    have := s (Subgroup.mem_inf.2 ⟨dec_conj hg.1, mul_mem (mul_mem (inv_mem hy) (Subgroup.mem_inf.1 hg).2) hy⟩)
    simpa [mul_assoc] using conj_mem_gal_of_cm₃ hK.1 hy this

lemma reps_ex (F : Fld) (fF : FiniteDimensional ℚ F) (A : Set (Ideal Zb)) (B : Finset ℕ)
    (hA : ∀ P ∈ A, P.IsMaximal ∧ ¬ Off B P) : ∃ T : Finset (Ideal Zb), GreenbergWilesCohomology.Reps F T ∧ (∀ P ∈ T, P ∈ A) ∧
      ∀ P ∈ A, ∃ u ∈ T, ∃ g ∈ Gal F, P = g • u := by
  obtain ⟨T, -, a, b, d⟩ := ke.exists_representatives_superset_subset A F B ∅ fF hA ⟨by simp, by simp⟩ (by simp)
  refine ⟨T, a, b, fun P hP => ?_⟩
  have := d P hP
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
  obtain ⟨u, hu, s⟩ := this
  exact ⟨u, hu, s⟩

structure PlaceRepresentatives (l : ℕ) (K L : Fld) (T TL : Finset (Ideal Zb)) (tt : Ideal Zb → Ideal Zb) (xx : Ideal Zb → G) :
    Prop where
  reps : GreenbergWilesCohomology.Reps L TL
  mem : ∀ R ∈ TL, tt R ∈ T ∧ xx R ∈ Gal K ∧ R = xx R • tt R
  cov : ∀ t ∈ T, ∀ s ∈ Gal K, ∃ R ∈ TL, ∃ y ∈ Gal L, s • t = y • R

lemma placeRepresentatives_ex (fL : FiniteDimensional ℚ L) {T : Finset (Ideal Zb)}
    (hT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t) : ∃ TL tt xx, PlaceRepresentatives l K L T TL tt xx := by
  obtain ⟨TL, a, b, d⟩ := reps_ex L fL {Q | ∃ t ∈ T, ∃ x ∈ Gal K, Q = x • t} {l} (by
    rintro _ ⟨t, ht, x, hx, rfl⟩
    exact ⟨WeilDeligneTheory.A.max_smul (hT t ht).1 _, fun o => o l (by simp) Fact.out (Same.nat ⟨x, hx, rfl⟩ (hT t ht).2)⟩)
  choose! tt h1 xx h2 h3 using b
  exact ⟨TL, tt, xx, a, fun R hR => ⟨h1 R hR, h2 R hR, h3 R hR⟩, fun t ht s hs => d _ ⟨t, ht, s, hs, rfl⟩⟩

variable {T TL : Finset (Ideal Zb)} {tt : Ideal Zb → Ideal Zb} {xx : Ideal Zb → G}

lemma placeRepresentatives_inj (r : PlaceRepresentatives l K L T TL tt xx) (h : HarrisFields c L M Mt L₂ σ) (hK : Fd K) (le : K ≤ L)
    (rT : GreenbergWilesCohomology.Reps (kp K) T) (hT : ∀ t ∈ T, (l : Zb) ∈ t ∧ Spl K t)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    {R R' : Ideal Zb} (hR : R ∈ TL) (hR' : R' ∈ TL) {j j' : Fin c}
    (s : Same (kp M) (((σ j)⁻¹ * xx R) • tt R) (((σ j')⁻¹ * xx R') • tt R')) : R = R' ∧ j = j' := by
  obtain ⟨g, hg, e⟩ := s
  obtain ⟨a1, a2, a3⟩ := r.mem R hR
  obtain ⟨b1, b2, b3⟩ := r.mem R' hR'
  have KK : Gal K ≤ Gal (kp K) := Gal_anti inf_le_left
  have σK : ∀ j, σ j ∈ Gal K := fun j => Gal_anti le (harrisFields_rep_mem_gal₂ h j)
  have y1 := mul_mem (inv_mem (σK j)) a2
  have y2 := mul_mem (inv_mem (σK j')) b2
  have gK : g ∈ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono (le.trans h.le)) hg
  have m := mul_mem (mul_mem (inv_mem (KK y2)) gK) (KK y1)
  have e1 : tt R' = (((σ j')⁻¹ * xx R')⁻¹ * g * ((σ j)⁻¹ * xx R)) • tt R := by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul]
  have et := rT.2 _ a1 _ b1 ⟨_, m, e1⟩
  have z := (hT _ a1).2 (Subgroup.mem_inf.2 ⟨(e1.symm.trans et.symm : _ • tt R = tt R), m⟩)
  rw [mul_mem_cancel_right y1, mul_mem_cancel_left (inv_mem y2)] at z
  have gM : g ∈ Gal M := hu.cm_key hK h.fdM (le.trans h.le) ⟨hg, z⟩
  rw [mul_smul, mul_smul, ← a3, ← b3] at e
  have mL := mul_mem (mul_mem (harrisFields_rep_mem_gal₂ h j') (Gal_anti h.le gM)) (inv_mem (harrisFields_rep_mem_gal₂ h j))
  have e2 : R' = (σ j' * g * (σ j)⁻¹) • R := by rw [mul_smul, mul_smul, ← e, smul_inv_smul]
  have eR := r.reps.2 _ hR _ hR' ⟨_, mL, e2⟩
  refine ⟨eR, (harrisFields_inv_mul_mem_iff h j j').1 ?_⟩
  have n := ell R (r.reps.1 R hR) (by rw [a3]; exact Same.nat ⟨_, a2, rfl⟩ (hT _ a1).1)
    (Subgroup.mem_inf.2 ⟨(e2.symm.trans eR.symm : _ • R = R), mL⟩)
  have n2 := Gal_anti (harrisFields_inducing_le_top₂ h) (h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal₂ h j'))) _ n)
  simpa [mul_assoc] using mul_mem (inv_mem gM) n2

lemma placeRepresentatives_cov (r : PlaceRepresentatives l K L T TL tt xx) (h : HarrisFields c L M Mt L₂ σ) (hK : Fd K)
    {t : Ideal Zb} (ht : t ∈ T) {x : G} (hx : x ∈ Gal (kp K)) :
    ∃ R ∈ TL, ∃ j, Same (kp M) (((σ j)⁻¹ * xx R) • tt R) (x • t) := by
  have key : ∀ s ∈ Gal K, ∃ R ∈ TL, ∃ j, Same (kp M) (((σ j)⁻¹ * xx R) • tt R) (s • t) := fun s hs => by
    obtain ⟨R, hR, y, hy, e⟩ := r.cov t ht s hs
    obtain ⟨j, hj, -⟩ := h.rep y⁻¹ (inv_mem hy)
    refine ⟨R, hR, j, y * σ j, Gal_anti inf_le_left (by simpa using inv_mem hj), ?_⟩
    rw [e, mul_smul, mul_smul, smul_inv_smul, ← (r.mem R hR).2.2]
  by_cases a : x ∈ Gal K
  · exact key x a
  · obtain ⟨c', hc⟩ := hu.conj_ex
    obtain ⟨R, hR, j, s⟩ := key _ (hK.1.two c' (hu.conj_mem hc) x hx (hK.1.cx c' hc) a)
    exact ⟨R, hR, j, s.trans ⟨c', hu.conj_mem hc, by rw [← mul_smul, ← mul_assoc, conj_sq hc, one_mul]⟩⟩

lemma placeRepresentatives_lT (r : PlaceRepresentatives l K L T TL tt xx) (h : HarrisFields c L M Mt L₂ σ) (le : K ≤ L)
    (rT : GreenbergWilesCohomology.Reps (kp K) T) (hT : ∀ t ∈ T, (l : Zb) ∈ t)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ}
    (hψ : ∀ t ∈ T, ∀ j, IsHom (loc K t) (ψ t j))
    (eq : ∀ R ∈ TL, ∀ j, ∀ g ∈ Ine (((σ j)⁻¹ * xx R) • tt R) ⊓ Gal M,
      θ g = ψ (tt R) j (((σ j)⁻¹ * xx R)⁻¹ * g * ((σ j)⁻¹ * xx R))) :
    ∀ t ∈ T, ∀ s ∈ Gal K, ∃ π : Equiv.Perm (Fin c), ∀ j, ∀ g ∈ Ine (s • t) ⊓ Gal L,
      θ ((σ j)⁻¹ * g * σ j) = ψ t (π j) (s⁻¹ * g * s) := by
  intro t ht s hs
  obtain ⟨R, hR, y, hy, e⟩ := r.cov t ht s hs
  obtain ⟨a1, a2, a3⟩ := r.mem R hR
  have dK := mul_mem (mul_mem (inv_mem hs) (Gal_anti le hy)) a2
  have e1 : t = (s⁻¹ * y * xx R) • tt R := by rw [mul_smul, mul_smul, ← a3, ← e, inv_smul_smul]
  have et : tt R = t := rT.2 _ a1 _ ht ⟨_, Gal_anti inf_le_left dK, e1⟩
  have dl : s⁻¹ * y * xx R ∈ loc K t := Subgroup.mem_inf.2 ⟨by rw [et] at e1; exact e1.symm, dK⟩
  obtain ⟨π, hπ⟩ := harrisFields_exists_coset_perm₂ h hy
  have inj : Function.Injective π := fun i j q => (harrisFields_inv_mul_mem_iff h i j).1 (by
    have := mul_mem ((hπ i _).2 rfl) (inv_mem ((hπ j _).2 q))
    simpa [mul_assoc] using this)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun j g hg => ?_⟩
  show _ = ψ t (π j) _
  have gM := ell _ (WeilDeligneTheory.A.max_smul (rT.1 t ht) s) (Same.nat ⟨s, hs, rfl⟩ (hT t ht)) (mem_local_of_mem_inertia₂ hg.1 hg.2)
  have g1 : y⁻¹ * g * y ∈ Gal Mt := by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem hy)) g gM
  have g2 := harrisFields_conj_mem_inertia h (π j) (inv_conj_mem_inertia_of_smul (e ▸ hg.1 : g ∈ Ine (y • R))) g1
  have sg : s⁻¹ * g * s ∈ loc K t :=
    mem_local_of_mem_inertia₂ (inv_conj_mem_inertia_of_smul hg.1) (mul_mem (mul_mem (inv_mem hs) (Gal_anti le hg.2)) hs)
  rw [show (σ j)⁻¹ * g * σ j = ((σ j)⁻¹ * y * σ (π j)) * ((σ (π j))⁻¹ * (y⁻¹ * g * y) * σ (π j)) *
    ((σ j)⁻¹ * y * σ (π j))⁻¹ by group, θ_conj h hθ ((hπ j _).2 rfl) g2.2,
    eq R hR (π j) _ (by rw [mul_smul, ← a3]; exact g2), et,
    show ((σ (π j))⁻¹ * xx R)⁻¹ * ((σ (π j))⁻¹ * (y⁻¹ * g * y) * σ (π j)) * ((σ (π j))⁻¹ * xx R) =
      (s⁻¹ * y * xx R)⁻¹ * ((s⁻¹ * g * s) * (s⁻¹ * y * xx R)) by group,
    hψ t ht _ _ (inv_mem dl) _ (mul_mem sg dl), hψ t ht _ _ sg _ dl, mul_left_comm,
    ← hψ t ht _ _ (inv_mem dl) _ dl, inv_mul_cancel, hom_one (hψ t ht _), mul_one]

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}

theorem theta_ex (e : ℕ) (h : HarrisFields c L M Mt L₂ σ) (hK : Fd K) (le : K ≤ L) {T : Finset (Ideal Zb)}
    {D Z : Set (Ideal Zb)} (hD : IsSplitPlaceSetAwayFromEll l K D) (hZ : IsSplitPlaceSetAwayFromEll l K Z) (dz : Disjoint D Z)
    (rT : GreenbergWilesCohomology.Reps (kp K) T) (cov : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P))
    (sT : ∀ t ∈ T, Spl K t) {ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ}
    {v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    (hψ : ∀ b, ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ b t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ b t j)) ∧
      (PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ b t j)) fun τ => {v b t j τ}) ∧
      ∀ g ∈ Ine t ⊓ Gal K, red (c1 (ψ b t j)) g = red (c1 (ψ true t j)) g)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    (out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal Mt)
    (ns : ∀ P ∈ D, IsNonsplitIn L M L₂ σ P) (hp : ∀ P ∈ D, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ p.Coprime c) :
    ∃ θ : Bool → G → (Ol l)ˣ, (∀ b, Dat e K T (ψ b) D L M Mt L₂ σ (θ b)) ∧
      (∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal M, θ true g = θ false g) ∧
      (∀ P ∈ Z, ∀ b, ∀ g ∈ Ine P ⊓ Gal M, θ b g = 1) ∧ ∀ g, ru l (θ false g) = ru l (θ true g) := by
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have KM := le.trans h.le
  have lT : ∀ t ∈ T, (l : Zb) ∈ t := fun t ht => (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)
  obtain ⟨TL, tt, xx, r⟩ := placeRepresentatives_ex (l := l) (K := K) fL fun t ht => ⟨rT.1 t ht, lT t ht⟩
  obtain ⟨BD, hBD⟩ := hD.fin
  obtain ⟨BZ, hBZ⟩ := hZ.fin
  have dv : ∀ P ∈ D ∪ Z, P.IsMaximal ∧ Spl K P ∧ (l : Zb) ∉ P := fun P hP =>
    hP.elim (fun a => ⟨hD.max P a, hD.spl P a, hD.ne P a⟩) fun a => ⟨hZ.max P a, hZ.spl P a, hZ.ne P a⟩
  obtain ⟨U, u1, u2, u3⟩ := reps_ex (kp M) (totallyReal_maximalRealSubfield₂ M).1 (D ∪ Z) (BD ∪ BZ) fun P hP => ⟨(dv P hP).1, fun o =>
    hP.elim (fun a => hBD P a fun p q => o p (Finset.mem_union_left _ q))
      fun a => hBZ P a fun p q => o p (Finset.mem_union_right _ q)⟩
  choose! φ φ1 φ2 using fun u (hu : u ∈ D) => exists_wildCharacter_of_isNonsplitIn (l := l) h (hD.max u hu) (ns u hu) (hp u hu)
  let y : TL × Fin c → G := fun i => (σ i.2)⁻¹ * xx i.1
  have yK : ∀ i, y i ∈ Gal K := fun i => mul_mem (inv_mem (Gal_anti le (harrisFields_rep_mem_gal₂ h i.2))) (r.mem _ i.1.2).2.1
  have tT : ∀ i : TL × Fin c, tt i.1 ∈ T := fun i => (r.mem _ i.1.2).1
  have yl : ∀ i, (l : Zb) ∈ y i • tt i.1 := fun i => Same.nat ⟨_, yK i, rfl⟩ (lT _ (tT i))
  have ym : ∀ i, (y i • tt i.1).IsMaximal := fun i => WeilDeligneTheory.A.max_smul (rT.1 _ (tT i)) _
  let P : (TL × Fin c) ⊕ U → Ideal Zb := Sum.elim (fun i => y i • tt i.1) fun u => u.1
  let ψ' : Bool → (TL × Fin c) ⊕ U → G → (Ol l)ˣ := fun b => Sum.elim
    (fun i g => ψ b (tt i.1) i.2 ((y i)⁻¹ * g * y i)) fun u => if u.1 ∈ D then φ u.1 else fun _ => 1
  have cj : ∀ i, ∀ g ∈ Gal M, (y i)⁻¹ * g * y i ∈ Gal K := fun i g hg =>
    mul_mem (mul_mem (inv_mem (yK i)) (Gal_anti KM hg)) (yK i)
  obtain ⟨θ, t1, t2⟩ := exists_congruent_polarised_characters h.fdM P ψ' e
    (by
      rintro (i | u)
      · exact ⟨ym i, hu.spl_mono hK h.fdM KM (spl_smul hK (Gal_anti inf_le_left (yK i)) (sT _ (tT i)))⟩
      · exact ⟨u1.1 _ u.2, hu.spl_mono hK h.fdM KM (dv _ (u2 _ u.2)).2.1⟩)
    (by
      rintro (i | u) (i' | u') s
      · obtain ⟨a, b⟩ := placeRepresentatives_inj r h hK le rT (fun t ht => ⟨lT t ht, sT t ht⟩) ell i.1.2 i'.1.2 s
        exact congrArg _ (Prod.ext (Subtype.ext a) b)
      · exact ((dv _ (u2 _ u'.2)).2.2 (Same.nat s (yl i))).elim
      · exact ((dv _ (u2 _ u.2)).2.2 (Same.nat s.symm (yl i'))).elim
      · exact congrArg _ (Subtype.ext (u1.2 _ u.2 _ u'.2 s)))
    (fun Q hQ hl => by
      have nP := (cov Q hQ).1 hl
      simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at nP
      obtain ⟨t, ht, x, hx, rfl⟩ := nP
      obtain ⟨R, hR, j, s⟩ := placeRepresentatives_cov r h hK ht hx
      exact ⟨.inl (⟨R, hR⟩, j), s⟩)
    (by
      rintro b (i | u)
      · have a := hψ b _ (tT i) i.2
        have ra : IsRep (loc M (y i • tt i.1)) (c1 fun g => ψ b (tt i.1) i.2 ((y i)⁻¹ * g * y i)) :=
          c1_conj_rep a.1 fun g hg => Subgroup.mem_inf.2 ⟨dec_conj hg.1, cj i g hg.2⟩
        exact ⟨ra, fun _ => (exists_conjugate_character_on_inertia KM (yK i) (ym i) (yl i) a.1 a.2.1 a.2.2.1 ra fun _ _ => rfl).1⟩
      · refine ⟨?_, fun z => ((dv _ (u2 _ u.2)).2.2 z).elim⟩
        show IsRep (loc M u.1) (c1 (if u.1 ∈ D then φ u.1 else fun _ => 1))
        split_ifs with a
        · exact φ1 _ a
        · exact c1_rep (fun _ _ _ _ => by simp) continuousOn_const)
    (by
      rintro (i | u) g hg
      · exact red_c1.1 ((hψ false _ (tT i) i.2).2.2.2 _ ⟨inv_conj_mem_inertia_of_smul hg.1, cj i g hg.2⟩)
      · rfl)
  have hθ := fun b => c1_hom (t1 b).1
  have gK : ∀ g ∈ Gal (kp M), g⁻¹ ∈ Gal (kp K) := fun g hg => inv_mem (Gal_anti (hu.totally_real_subfield_mono KM) hg)
  have tU : ∀ b, ∀ u ∈ U, ∀ x ∈ Ine u ⊓ Gal M, θ b x = (if u ∈ D then φ u else fun _ => 1) x :=
    fun b u hu => (t1 b).2.2 (.inr ⟨u, hu⟩)
  refine ⟨θ, fun b => ⟨h, le, ell, out, (t1 b).1, (t1 b).2.1, fun Q hQ => ?_,
    placeRepresentatives_lT r h le rT lT ell (hθ b) (fun t ht j => c1_hom (hψ b t ht j).1)
      fun R hR j => (t1 b).2.2 (.inl (⟨R, hR⟩, j))⟩, fun Q hQ x hx => ?_, fun Q hQ b x hx => ?_, t2⟩
  · obtain ⟨u, hu, g, hg, rfl⟩ := u3 Q (.inl hQ)
    have uD : u ∈ D := by simpa using hD.inv _ hQ _ (gK g hg)
    exact wild_of h (hθ b) (t1 b).2.1 (hD.max u uD) (hD.ne u uD) hg (ns u uD) (ns _ hQ) (φ2 u uD)
      fun x hx => by rw [tU b u hu x hx, if_pos uD]
  · obtain ⟨u, hu, g, hg, rfl⟩ := u3 Q (.inl hQ)
    exact (eq_conj h.fdM (hθ true) (hθ false) (t1 true).2.1 (t1 false).2.1 (u1.1 u hu) (dv u (u2 u hu)).2.2
      hg hx).1 fun x hx => by rw [tU _ u hu x hx, tU _ u hu x hx]
  · obtain ⟨u, hu, g, hg, rfl⟩ := u3 Q (.inr hQ)
    have uZ : u ∈ Z := by simpa using hZ.inv _ hQ _ (gK g hg)
    exact (eq_conj h.fdM (hθ b) (hθ b) (t1 b).2.1 (t1 b).2.1 (u1.1 u hu) (dv u (u2 u hu)).2.2
      hg hx).2 fun x hx => by rw [tU _ u hu x hx, if_neg (Set.disjoint_right.1 dz uZ)]

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}

theorem exists_disjoint_field_with_local_groups (hFl : PolarisedDeformation.K.Fl) (hL : Fd L) {X : Fld} (fX : FiniteDimensional ℚ X) (gX : GalOver (kp L) X)
    (B : Finset ℕ) (N : Ideal Zb → Fld) (fN : ∀ P, FiniteDimensional ℚ (N P))
    (nN : ∀ P, ∀ g ∈ Gal (kp L), ∀ x ∈ Gal (N P), g * x * g⁻¹ ∈ Gal (N P))
    (iN : ∀ P, ∀ g ∈ Gal (kp L), N (g • P) = N P) :
    ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') X ∧ LinearlyDisjointFromGalois L L' X ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P →
      ∀ x, x ∈ loc L' P ↔ x ∈ loc L P ∧ x ∈ Gal (N P) := by
  obtain ⟨S, s1, -, s3⟩ := reps_ex (kp L) hL.1.tr.1 {P | P.IsMaximal ∧ ¬ Off B P} B fun _ h => h
  obtain ⟨L', a, b, d, d', f⟩ := hFl.1 L X S N hL fX gX s1 fun P _ => ⟨fN P, fun g hg x hx => nN P g hg.2 x hx.2⟩
  refine ⟨L', a, b, d, d', fun P hP o x => ?_⟩
  obtain ⟨u, hu, g, hg, rfl⟩ := s3 P ⟨hP, o⟩
  have := (f u hu g hg).2 (g⁻¹ * x * g)
  rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
  rw [iN u g hg]
  refine ⟨fun z => ⟨⟨z.1, Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ a) z.2⟩, ?_⟩, fun z => this.2 ⟨⟨dec_conj z.1.1,
    inv_conj_mem_gal_of_fd hL hg z.1.2⟩, by simpa using nN u _ (inv_mem hg) _ z.2⟩⟩
  simpa [mul_assoc] using nN u g hg _ (this.1 z).2

theorem nbar_ex (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal M) (c1 θ)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ x, x ∈ Gal N ↔ x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ (g⁻¹ * x * g)) = 1 := by
  have hθ := c1_hom hr
  have cj : ∀ g ∈ Gal (kp L), ∀ x ∈ Gal Mt, g⁻¹ * x * g ∈ Gal M := fun g hg x hx =>
    Gal_anti (harrisFields_inducing_le_top₂ h) (by simpa using h.nor _ (inv_mem hg) x hx)
  let H : Subgroup G :=
    { carrier := {x | x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ (g⁻¹ * x * g)) = 1}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun g hg => by
        rw [show g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) by group,
          hθ _ (cj g hg a ha.1) _ (cj g hg b hb.1), map_mul, ha.2 g hg, hb.2 g hg, one_mul]⟩
      one_mem' := ⟨one_mem _, fun g _ => by simp [hom_one hθ]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun g hg => by
        have := congrArg (ru l) (hθ _ (cj g hg a ha.1) _ (cj g hg _ (inv_mem ha.1)))
        rw [show g⁻¹ * a * g * (g⁻¹ * a⁻¹ * g) = 1 by group, hom_one hθ, map_mul, ha.2 g hg, one_mul,
          map_one] at this
        exact this.symm⟩ }
  obtain ⟨N₁, f1, h1⟩ := exists_finite_field_ru_eq_one h.fdM.1.fd hr
  have fMt := (hu.harrisFields_isUnramifiedCMField h).1.fd
  obtain ⟨N₀, f0, le0, n0⟩ := exists_normal (N₁ ⊔ Mt)
  obtain ⟨N, fN, e⟩ := fld_of_sub H f0 fun x hx => ⟨Gal_anti (le_sup_right.trans le0) hx, fun g _ =>
    (h1 _ (Gal_anti (le_sup_left.trans le0) (by simpa using n0 g⁻¹ x hx))).2⟩
  exact ⟨N, fN, fun x => by rw [e]; rfl⟩

lemma big_ex {I : Type} (U : Finset I) (N : I → Fld) (fN : ∀ u ∈ U, FiniteDimensional ℚ (N u)) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ IsGaloisOverRat₂ N' ∧ ∀ u ∈ U, N u ≤ N' := by
  induction U using Finset.induction_on with
  | empty => obtain ⟨N', a, -, b⟩ := exists_normal ⊥; exact ⟨N', a, b, by simp⟩
  | insert u U _ ih =>
    obtain ⟨N₁, a, -, b⟩ := ih fun u hu => fN u (Finset.mem_insert_of_mem hu)
    have := fN u (Finset.mem_insert_self _ _)
    obtain ⟨N', a', le, n⟩ := exists_normal (N u ⊔ N₁)
    refine ⟨N', a', n, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact le_sup_left.trans le
    · exact (b x hx).trans (le_sup_right.trans le)

theorem exists_normal_field_killing_ramification (fM : FiniteDimensional ℚ M) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) (B : Finset ℕ)
    (hN : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧
      ∀ g ∈ Ine P ⊓ Gal M, g ∈ Gal N → θ g = 1) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ N', N ≤ N' → IsGaloisOverRat₂ N' → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
      ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal M, g ∈ Gal N' → θ g = 1 := by
  choose! N n1 n2 n3 using hN
  obtain ⟨U, -, u2, u3⟩ := reps_ex M fM {P | P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ Off B P} B fun _ h => ⟨h.1, h.2.2⟩
  obtain ⟨N₀, a, -, b⟩ := big_ex U N fun u hu => n1 u (u2 u hu).1 (u2 u hu).2.1
  refine ⟨N₀, a, fun N' le n P hP hl o x hx xN => ?_⟩
  obtain ⟨u, hu, g, hg, rfl⟩ := u3 P ⟨hP, hl, o⟩
  have m : g⁻¹ * x * g ∈ Gal M := mul_mem (mul_mem (inv_mem hg) (Subgroup.mem_inf.1 hx).2) hg
  have := n3 u (u2 u hu).1 (u2 u hu).2.1 _ ⟨inv_conj_mem_inertia_of_smul hx.1, m⟩
    (Gal_anti ((b u hu).trans le) (by simpa using n g⁻¹ x xN))
  rw [hθ _ (mul_mem (inv_mem hg) hx.2) _ hg, hθ _ (inv_mem hg) _ hx.2, mul_right_comm,
    ← hθ _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one hθ, one_mul] at this
  exact this

theorem dat_up {L' : Fld} {σ' : Fin c → G} (h' : HarrisFields c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ') (le : L ≤ L')
    (hσ : ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt) {D : Set (Ideal Zb)} (sD : ∀ P ∈ D, loc L P ≤ Gal L')
    {e : ℕ} {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ} {θ : G → (Ol l)ˣ}
    (hT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t) (d : Dat e K T ψ D L M Mt L₂ σ θ) :
    Dat e K T ψ D L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ' θ := by
  have h := d.har
  have MM := Gal_anti (harrisFields_inducing_le_top₂ h)
  refine ⟨h', d.le.trans le, fun P hP hl g hg => mem_Gal_sup.2 ⟨d.ell P hP hl (hu.loc_anti le P hg), hg.2⟩,
    fun P hP n g hg => mem_Gal_sup.2 ⟨d.out P hP n ⟨hg.1, Gal_anti le hg.2⟩, hg.2⟩,
    hu.isRep_mono Gal_sup_le_left d.rep, fun s hs sn g hg => d.pol s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs)
      (fun z => sn (hu.cm_key h.fdM h'.fdM le_sup_left ⟨hs, z⟩)) g (Gal_sup_le_left hg),
    fun P hP => ?_, fun t ht s hs => ?_⟩
  · obtain ⟨w1, w2, p, p1, p2, p3, w3, w4⟩ := d.wild P hP
    refine ⟨fun g hg => mem_Gal_sup.2 ⟨w1 (hu.loc_anti le P hg), hg.2⟩, fun j => ?_, p, p1, p2, p3,
      fun x hx => w3 x ⟨hx.1, Gal_sup_le_left hx.2⟩, fun g hg gn => ?_⟩
    · obtain ⟨g, hg, m⟩ := w2 j
      refine ⟨g, ⟨hg.1, sD P hP hg⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem (hσ j).1) (sD P hP hg)⟩⟩
      simpa [mul_assoc] using mul_mem (MM (hσ j).2) m
    · obtain ⟨x, hx, ne⟩ := w4 g (hu.loc_anti le P hg) fun z => gn (mem_Gal_sup.2 ⟨z, hg.2⟩)
      exact ⟨x, ⟨hx.1, mem_Gal_sup.2 ⟨hx.2, sD P hP (mem_local_of_mem_inertia₂ hx.1 (harrisFields_gal_top_le_gal_base₂ h hx.2))⟩⟩, ne⟩
  · obtain ⟨π, hπ⟩ := d.lT t ht s hs
    refine ⟨π, fun j g hg => ?_⟩
    have gM := d.ell _ (WeilDeligneTheory.A.max_smul (hT t ht).1 s) (Same.nat ⟨s, hs, rfl⟩ (hT t ht).2)
      (mem_local_of_mem_inertia₂ hg.1 (Gal_anti le hg.2))
    rw [← hπ j g ⟨hg.1, Gal_anti le hg.2⟩, show (σ' j)⁻¹ * g * σ' j =
      ((σ' j)⁻¹ * σ j) * ((σ j)⁻¹ * g * σ j) * ((σ' j)⁻¹ * σ j)⁻¹ by group,
      θ_conj h (c1_hom d.rep) (MM (hσ j).2) (harrisFields_conj_mem_inertia h j hg.1 gM).2]

lemma aff_up {L' : Fld} {σ' : Fin c → G} (h : HarrisFields c L M Mt L₂ σ) (hσ : ∀ j, (σ' j)⁻¹ * σ j ∈ Gal Mt)
    {c' : ℕ} {e : Fin c ≃ ZMod l × ZMod c'} {g u : G} (hu : u ∈ Gal Mt) {s b : ZMod l} {d : ZMod c'}
    (a : ActsAffinelyOnCosets M σ e g s b d) : ActsAffinelyOnCosets (M ⊔ L') σ' e (g * u) s b d := fun i j z => a i j (by
  have MM := Gal_anti (harrisFields_inducing_le_top₂ h)
  have n : (σ j)⁻¹ * u⁻¹ * σ j ∈ Gal Mt := by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal₂ h j))) _ (inv_mem hu)
  have := mul_mem (mul_mem (mul_mem (inv_mem (MM (hσ i))) (Gal_sup_le_left z)) (MM (hσ j))) (MM n)
  simpa [mul_assoc] using this)

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}

lemma cop_ex {m k a : ℕ} (hm : m.Prime) (hk : k = 1 ∨ k.Prime) (fK : FiniteDimensional ℚ K) {P : Ideal Zb}
    (hP : P.IsMaximal) (hq : GaloisComparison.qq K P ≡ 1 [MOD m]) (kP : (k : Zb) ∉ P) :
    ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ p.Coprime (m ^ a * k) := by
  obtain ⟨p, hp, pP⟩ := exists_prime_under P
  refine ⟨p, hp, pP, Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hm).2 ?_)) ?_⟩
  · rintro rfl
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((hq.dvd_iff dvd_rfl).1 (ha.prime_dvd_residue_card fK hP hp pP)))
  · rcases hk with rfl | hk
    · exact Nat.coprime_one_right _
    · exact (Nat.coprime_primes hp hk).2 (by rintro rfl; exact kP pP)

lemma smul_mem_splitPlaceSet_iff {D : Set (Ideal Zb)} (hD : IsSplitPlaceSetAwayFromEll l K D) {g : G} (hg : g ∈ Gal (kp K)) (P : Ideal Zb) :
    g • P ∈ D ↔ P ∈ D := ⟨fun z => by simpa using hD.inv _ z _ (inv_mem hg), fun z => hD.inv _ z _ hg⟩

lemma red_one (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {x : G} (hx : x ∈ Gal Mt)
    (o : ∀ j, ru l (θ ((σ j)⁻¹ * x * σ j)) = 1) : red (ind h hθ) x = 1 := Units.ext (by
  rw [red_diag h hθ hx, Units.val_one, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun j => congrArg Units.val (o j)))

lemma red_eq (h : HarrisFields c L M Mt L₂ σ) {θ θ' : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) (hθ' : IsHom (Gal M) θ')
    (q : ∀ g, ru l (θ g) = ru l (θ' g)) {g : G} (hg : g ∈ Gal L) : red (ind h hθ) g = red (ind h hθ') g :=
  Units.ext (by
    ext i j
    rw [red_val, red_val, ind_val h hθ hg, ind_val h hθ' hg]
    simp only [indA, Matrix.of_apply]
    split_ifs
    · exact congrArg Units.val (q _)
    · rfl)

theorem kill (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (ι : Ql l ≃+* ℂ) (b₀ : Bool) {e : ℕ} {T : Finset (Ideal Zb)}
    {ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ} {v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    {w : Bool → Fin c → ℤ} {D Z : Set (Ideal Zb)} {θ : Bool → G → (Ol l)ˣ}
    (I : ∀ b, WeightDataAtEll₂ e K T (ψ b) (v b) (w b)) (d : ∀ b, Dat e K T (ψ b) D L M Mt L₂ σ (θ b))
    (hD : IsSplitPlaceSetAwayFromEll l K D) (hZ : IsSplitPlaceSetAwayFromEll l K Z) (dz : Disjoint D Z) (zs : ∀ P ∈ Z, loc L P ≤ Gal Mt)
    (zθ : ∀ P ∈ Z, ∀ b, ∀ g ∈ Ine P ⊓ Gal M, θ b g = 1) (rq : ∀ g, ru l (θ false g) = ru l (θ true g))
    {X : Fld} (fX : FiniteDimensional ℚ X) (gX : GalOver (kp L) X) :
    ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') X ∧ LinearlyDisjointFromGalois L L' X ∧
      (∀ P : Ideal Zb, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P ∧ b₀ = false)) → loc L P ≤ Gal L') ∧
      (∀ P ∈ Z, Ine P ⊓ Gal L ≤ Gal L') ∧
      (∀ P : Ideal Zb, (P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P ∧ b₀ = true)) → ∀ b, ∀ x ∈ loc L' P,
        ∀ g ∈ Gal (kp L), ru l (θ b (g⁻¹ * x * g)) = 1) ∧
      ∀ b, ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (M ⊔ L'), θ b g = 1 := by
  have h := (d true).har
  have le := (d true).le
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have r := fun b => ram_ex hLo (I b) (d b) ι
  choose B hB using fun b => (r b).1
  obtain ⟨BD, hBD⟩ := hD.fin
  obtain ⟨BZ, hBZ⟩ := hZ.fin
  let B' := B true ∪ B false ∪ BD ∪ BZ ∪ {l}
  choose N₁ f1 n1 using fun b => exists_normal_field_killing_ramification fM (c1_hom (d b).rep) B' (r b).2
  obtain ⟨Ns, fs, ns, ls⟩ := big_ex Finset.univ N₁ fun b _ => f1 b
  obtain ⟨Nb, fb, nb⟩ := nbar_ex h (d true).rep
  have nbn : ∀ g ∈ Gal (kp L), ∀ x ∈ Gal Nb, g * x * g⁻¹ ∈ Gal Nb := fun g hg x hx =>
    (nb _).2 ⟨h.nor g hg x ((nb x).1 hx).1, fun g' hg' => by
      simpa [mul_assoc] using ((nb x).1 hx).2 _ (mul_mem (inv_mem hg) hg')⟩
  let N : Ideal Zb → Fld := fun P => if P ∈ D then L else if (l : Zb) ∈ P then (if b₀ = true then Nb else L)
    else if P ∈ Z then Nb else Ns
  have gK : Gal (kp L) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le)
  obtain ⟨L', a1, a2, a3, a4, a5⟩ := exists_disjoint_field_with_local_groups hFl h.fdL fX gX B' N
    (fun P => by
      have : N P = L ∨ N P = Nb ∨ N P = Ns := by simp only [N]; split_ifs <;> simp
      rcases this with q | q | q <;> rw [q] <;> assumption)
    (fun P g hg x => by
      simp only [N]; split_ifs
      exacts [conj_mem_gal_of_cm₃ h.fdL.1 hg, nbn g hg x, conj_mem_gal_of_cm₃ h.fdL.1 hg, nbn g hg x, ns g x])
    (fun P g hg => by
      have : (l : Zb) ∈ g • P ↔ (l : Zb) ∈ P :=
        ⟨Same.nat (Same.symm ⟨g, hg, rfl⟩), Same.nat ⟨g, hg, rfl⟩⟩
      simp only [N, smul_mem_splitPlaceSet_iff hD (gK hg), smul_mem_splitPlaceSet_iff hZ (gK hg), this])
  have oD : ∀ P ∈ D, ¬ Off B' P := fun P hP o => hBD P hP fun p q => o p (by simp [B', q])
  have oZ : ∀ P ∈ Z, ¬ Off B' P := fun P hP o => hBZ P hP fun p q => o p (by simp [B', q])
  have ol : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B' P := fun P hP o => o l (by simp [B']) Fact.out hP
  have NZ : ∀ P ∈ Z, N P = Nb := fun P hP => by
    simp only [N, if_neg (Set.disjoint_right.1 dz hP), if_neg (hZ.ne P hP), if_pos hP]
  refine ⟨L', a1, a2, a3, a4, fun P hP x hx => ?_, fun P hP x hx => ?_, fun P hP b x hx g hg => ?_,
    fun b P hP nD nl x hx => ?_⟩
  · rcases hP with hP | ⟨p1, p2, p3⟩
    · exact ((a5 P (hD.max P hP) (oD P hP) x).2 ⟨hx, by simp only [N, if_pos hP]; exact hx.2⟩).2
    · refine ((a5 P p1 (ol P p2) x).2 ⟨hx, ?_⟩).2
      have : N P = L := by simp [N, p2, p3]
      rw [this]; exact hx.2
  · have xl := mem_local_of_mem_inertia₂ hx.1 hx.2
    refine ((a5 P (hZ.max P hP) (oZ P hP) x).2 ⟨xl, ?_⟩).2
    rw [NZ P hP]
    refine (nb x).2 ⟨zs P hP xl, fun g hg => ?_⟩
    rw [zθ (g⁻¹ • P) (hZ.inv P hP _ (inv_mem (gK hg))) true _ ⟨by simpa using conj_mem_inertia_smul₁₀ (g := g⁻¹) hx.1,
      Gal_anti (harrisFields_inducing_le_top₂ h) (by simpa using h.nor _ (inv_mem hg) x (zs P hP xl))⟩, map_one]
  · have : x ∈ Gal Nb := by
      rcases hP with hP | ⟨p1, p2, p3⟩
      · rw [← NZ P hP]; exact ((a5 P (hZ.max P hP) (oZ P hP) x).1 hx).2
      · have nD : P ∉ D := fun z => hD.ne P z p2
        have : N P = Nb := by simp [N, p2, p3, nD]
        rw [← this]; exact ((a5 P p1 (ol P p2) x).1 hx).2
    have := ((nb x).1 this).2 g hg
    cases b
    · rw [rq, this]
    · exact this
  · have xM : x ∈ Ine P ⊓ Gal M := ⟨hx.1, Gal_sup_le_left hx.2⟩
    by_cases z : P ∈ Z
    · exact zθ P z b x xM
    by_cases o : Off B' P
    · exact hB b P hP (fun p q => o p (by cases b <;> simp [B', q])) x xM
    · have := ((a5 P hP o x).1 (mem_local_of_mem_inertia₂ hx.1 (Gal_sup_le_right hx.2))).2
      simp only [N, if_neg nD, if_neg nl, if_neg z] at this
      exact n1 b Ns (ls b (Finset.mem_univ _)) ns P hP nl o x xM this

end PolarisedDeformation.hf
end
end
