import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.TameCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

lemma pow_l_diag {d : Fin c → kl l} (h : (Matrix.diagonal d) ^ l = 1) : Matrix.diagonal d = 1 := by
  have cp := char_kl (l := l)
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff] at h
  rw [← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  intro j
  have hj : d j ^ l = 1 := by simpa using h j
  exact frobenius_inj (kl l) l (by rw [frobenius_def, frobenius_def, hj, one_pow])

variable (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ

def residualInducedHom₂ : Gal L →* GL (Fin c) (kl l) :=
  MonoidHom.mk' (fun g => red (ind h hθ) g) fun a b => (ind_hom h hθ).red _ a.2 _ b.2

lemma residualInducedHom_range₂ : ((residualInducedHom₂ h hθ).range : Set (GL (Fin c) (kl l))) = red (ind h hθ) '' Gal L := by
  ext x; simp [residualInducedHom₂]

omit hθ in
lemma pow_mem (hMt : Mt = M) {g : G} (hg : g ∈ Gal L) : g ^ c ∈ Gal M := by
  subst hMt
  let N := (Gal Mt).subgroupOf (Gal L)
  have : N.Normal := ⟨fun n hn a => by
    show ((a * n * a⁻¹ : Gal L) : G) ∈ Gal Mt
    exact h.nor a (Gal_anti (inf_le_left : kp L ≤ L) a.2) n hn⟩
  let f : Fin c → Gal L ⧸ N := fun j => ((⟨σ j, harrisFields_rep_mem_gal₂ h j⟩ : Gal L) : Gal L ⧸ N)
  have bij : Function.Bijective f := by
    refine ⟨fun i j e => ?_, fun q => ?_⟩
    · have := QuotientGroup.eq.1 e
      exact (harrisFields_inv_mul_mem_iff h i j).1 this
    · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, hj, -⟩ := h.rep x hx
      exact ⟨j, QuotientGroup.eq.2 hj⟩
  have : Finite (Gal L ⧸ N) := Finite.of_surjective f bij.2
  have card : Nat.card (Gal L ⧸ N) = c := by rw [← Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_fin]
  have := pow_card_eq_one' (G := Gal L ⧸ N) (x := ((⟨g, hg⟩ : Gal L) : Gal L ⧸ N))
  rw [card, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
  exact this

lemma residualInducedHom_range_finite (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) :
    Finite (residualInducedHom₂ h hθ).range := by
  have := TensorProductLifting.fin_img h.fdL.1.fd (ind_rep h hθ cθ)
  rw [← residualInducedHom_range₂ h hθ] at this
  exact this.to_subtype

lemma not_dvd_card_residualInducedHom_range (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) (hMt : Mt = M)
    (hc : ¬ l ∣ c) : ¬ l ∣ Nat.card (residualInducedHom₂ h hθ).range := by
  have := residualInducedHom_range_finite h hθ cθ
  intro dv
  obtain ⟨⟨A, hA⟩, hx⟩ := exists_prime_orderOf_dvd_card' (G := (residualInducedHom₂ h hθ).range) l dv
  have oA : orderOf A = l := (Subgroup.orderOf_coe _).trans hx
  obtain ⟨⟨g, hg⟩, hgA⟩ := MonoidHom.mem_range.1 hA
  have gc := pow_mem h hMt hg
  have e : A ^ c = red (ind h hθ) (g ^ c) := by
    rw [← hgA, ← map_pow]; rfl
  have diag : (red (ind h hθ) (g ^ c)).val = Matrix.diagonal fun j =>
      IsLocalRing.residue (Ol l) (θ ((σ j)⁻¹ * g ^ c * σ j) : Ol l) := by
    ext i j
    rw [red_val, ind_diag_val h hθ (hMt ▸ gc)]
    by_cases ij : i = j
    · subst ij; simp
    · simp [ij]
  have Al : A ^ l = 1 := by have := pow_orderOf_eq_one A; rwa [oA] at this
  have one : (A ^ c) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, Al, one_pow]
  have one' : A ^ c = 1 := by
    refine Units.ext ?_
    rw [e, diag, Units.val_one]
    refine pow_l_diag ?_
    rw [← diag, ← e, ← Units.val_pow_eq_pow_val, one, Units.val_one]
  have := orderOf_dvd_of_pow_eq_one one'
  rw [oA] at this
  exact hc this

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

lemma hom_comm {A : Type} [CommGroup A] {H : Subgroup G} {ξ : G → A} (hξ : IsHom H ξ) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : ξ (a * b * a⁻¹ * b⁻¹) = 1 := by
  have inv : ∀ x ∈ H, ξ x⁻¹ = (ξ x)⁻¹ := fun x hx => eq_inv_of_mul_eq_one_right (by
    rw [← hξ _ hx _ (inv_mem hx), mul_inv_cancel, hom_one hξ])
  rw [hξ _ (mul_mem (mul_mem ha hb) (inv_mem ha)) _ (inv_mem hb), hξ _ (mul_mem ha hb) _ (inv_mem ha),
    hξ _ ha _ hb, inv _ ha, inv _ hb, mul_comm (ξ a) (ξ b)]
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, one_mul]

lemma der_le (h : HarrisFields c L M Mt L₂ σ) : derivedSeries (Gal L) 2 ≤ (Gal Mt).subgroupOf (Gal L) := by
  have d1 : derivedSeries (Gal L) 1 ≤ (Gal L₂).subgroupOf (Gal L) := by
    rw [derivedSeries_succ, derivedSeries_zero]
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    show ((a * b * a⁻¹ * b⁻¹ : Gal L) : G) ∈ Gal L₂
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rcases h.two with ⟨e, -⟩ | ⟨⟨-, -, -, -, ⟨ξ, hξ, hk, -⟩, -⟩, -⟩
    · subst e; exact mul_mem (mul_mem (mul_mem a.2 b.2) (inv_mem a.2)) (inv_mem b.2)
    · exact (hk _ (mul_mem (mul_mem (mul_mem a.2 b.2) (inv_mem a.2)) (inv_mem b.2))).1 (hom_comm hξ a.2 b.2)
  rw [derivedSeries_succ]
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  show ((a * b * a⁻¹ * b⁻¹ : Gal L) : G) ∈ Gal Mt
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  exact h.comm _ (d1 ha) _ (d1 hb)

variable (h : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ

lemma red_diag {x : G} (hx : x ∈ Gal Mt) : (red (ind h hθ) x).val = Matrix.diagonal fun j =>
    IsLocalRing.residue (Ol l) (θ ((σ j)⁻¹ * x * σ j) : Ol l) := by
  ext i j
  rw [red_val, ind_diag_val h hθ hx]
  by_cases ij : i = j
  · subst ij; simp
  · simp [ij]

lemma red_comm {x y : G} (hx : x ∈ Gal Mt) (hy : y ∈ Gal Mt) :
    red (ind h hθ) x * red (ind h hθ) y = red (ind h hθ) y * red (ind h hθ) x :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, red_diag h hθ hx, red_diag h hθ hy,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp only [mul_comm])

theorem ind_solv : Group.IsSolvable (residualInducedHom₂ h hθ).range := by
  have surj := (residualInducedHom₂ h hθ).rangeRestrict_surjective
  refine (Group.isSolvable_def _).2 ⟨3, ?_⟩
  rw [← map_derivedSeries_eq surj 3, derivedSeries_succ, Subgroup.map_commutator,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  rintro _ ⟨a, ha, rfl⟩
  refine Subgroup.mem_centralizer_iff.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  have ha' := der_le h ha
  have hb' := der_le h hb
  exact Subtype.ext (red_comm h hθ hb' ha')

def residualInducedCyclotomicHom : (Gal L ⊓ Gal (cyc l) : Subgroup G) →* GL (Fin c) (kl l) :=
  (residualInducedHom₂ h hθ).comp (Subgroup.inclusion inf_le_left)

lemma residualInducedCyclotomicHom_range : ((residualInducedCyclotomicHom h hθ).range : Set (GL (Fin c) (kl l))) =
    red (ind h hθ) '' (Gal L ⊓ Gal (cyc l) : Subgroup G) := by
  ext x; simp [residualInducedCyclotomicHom, residualInducedHom₂]

lemma residualInducedCyclotomicHom_range_le : (residualInducedCyclotomicHom h hθ).range ≤ (residualInducedHom₂ h hθ).range := by
  rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩

lemma ind_hom0 : IsHom (Gal L ⊓ Gal (cyc l) : Subgroup G) (red (ind h hθ)) :=
  fun a ha b hb => (ind_hom h hθ).red _ ha.1 _ hb.1

lemma ind_as_prime (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) (hMt : Mt = M)
    (hc : ¬ l ∣ c) (hirr : Irr (Gal L ⊓ Gal (cyc l)) (red (ind h hθ))) :
    TameTaylorWilesSystems.IsAdequateSpanning (red (ind h hθ) '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) := by
  have := residualInducedHom_range_finite h hθ cθ
  refine TameTaylorWilesSystems.adPrime c l _ _ (residualInducedCyclotomicHom h hθ).range h.odd.pos (ind_hom0 h hθ) hirr (residualInducedCyclotomicHom_range h hθ)
    fun dv => not_dvd_card_residualInducedHom_range h hθ cθ hMt hc (dv.trans (Subgroup.card_dvd_of_le (residualInducedCyclotomicHom_range_le h hθ)))

lemma aff_of {c' : ℕ} {e : Fin c ≃ ZMod l × ZMod c'} {g : G} (hg : g ∈ Gal L) {s b : ZMod l} {d : ZMod c'}
    (ha : ActsAffinelyOnCosets M σ e g s b d) : TameTaylorWilesSystems.Aff e (red (ind h hθ) g) s b d := fun i j ne => ha i j (by
  by_contra z
  rw [red_val, ind_val h hθ hg] at ne
  simp only [indA, Matrix.of_apply, if_neg z, map_zero] at ne
  exact ne rfl)

lemma as_red_ind_of_wild (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) (hl : l ∣ c) {c' : ℕ}
    (e : Fin c ≃ ZMod l × ZMod c') (hc' : ¬ l ∣ c')
    (isAffineOpen_coverInter : ∀ g ∈ Gal L, ∃ s b d, (s = 1 ∨ s = -1) ∧ ActsAffinelyOnCosets M σ e g s b d)
    (hdih : ∀ b d, ∃ g ∈ Gal L ⊓ Gal (cyc l), ActsAffinelyOnCosets M σ e g (-1) b d)
    {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∉ P) (hw : Wild L M Mt L₂ σ θ P) :
    TameTaylorWilesSystems.IsAdequateSpanning (red (ind h hθ) '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) := by
  have := residualInducedHom_range_finite h hθ cθ
  have l2 : l ≠ 2 := fun e2 => by
    rw [e2] at hl; exact (Nat.not_even_iff_odd.2 h.odd) (even_iff_two_dvd.2 hl)
  rw [← residualInducedCyclotomicHom_range h hθ]
  obtain ⟨p, hp, hpP⟩ : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := ⟨_, hw.2.2.choose_spec.1, hw.2.2.choose_spec.2.1⟩
  have hpl : p ≠ l := fun e => hlP (e ▸ hpP)
  refine TameTaylorWilesSystems.adDih c c' l e _ l2 hc' (Finite.Set.subset _ (SetLike.coe_subset_coe.2 (residualInducedCyclotomicHom_range_le h hθ)))
    ?_ (fun b d => ?_) (fun i j ij => ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨s, b, d, hs, ha⟩ := isAffineOpen_coverInter x x.2.1
    exact ⟨s, b, d, hs, aff_of h hθ x.2.1 ha⟩
  · obtain ⟨g, hg, ha⟩ := hdih b d
    exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, aff_of h hθ hg.1 ha⟩
  · obtain ⟨x, hx, ne⟩ := ind_sep h hθ hlP hw i j ij
    have xH : x ∈ (Gal L ⊓ Gal (cyc l) : Subgroup G) :=
      ⟨harrisFields_gal_top_le_gal_base₂ h hx.2, AutomorphyLiftingStatement.unram_cyc hp Fact.out hpl P hP hpP hx.1⟩
    refine ⟨_, ⟨⟨x, xH⟩, rfl⟩, fun a b nz => ?_, ne⟩
    have ab : a = b := by
      by_contra z
      exact nz (by
        show (red (ind h hθ) x).val a b = 0
        rw [red_val, ind_diag_val h hθ hx.2, if_neg z, map_zero])
    subst ab; simp

theorem induced_image_of_actsAffinelyOnCosets (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M))
    {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∉ P) (hw : Wild L M Mt L₂ σ θ P)
    (htr : ∀ x ∈ Gal L, ∃ y ∈ Gal Mt, y⁻¹ * x ∈ Gal (cyc l))
    (hc1 : ¬ l ∣ c → L₂ = L ∧ Mt = M)
    (hc2 : l ∣ c → ∃ (c' : ℕ) (e : Fin c ≃ ZMod l × ZMod c'), ¬ l ∣ c' ∧
      (∀ g ∈ Gal L, ∃ s b d, (s = 1 ∨ s = -1) ∧ ActsAffinelyOnCosets M σ e g s b d) ∧
      ∀ b d, ∃ g ∈ Gal L ⊓ Gal (cyc l), ActsAffinelyOnCosets M σ e g (-1) b d) :
    ImW L (red (ind h hθ)) := by
  refine ⟨?_, (residualInducedHom₂ h hθ).range, ind_solv h hθ, fun g hg => ⟨⟨g, hg⟩, rfl⟩,
    fun hc => ⟨residualInducedHom_range_finite h hθ cθ, not_dvd_card_residualInducedHom_range h hθ cθ (hc1 hc).2 hc⟩⟩
  by_cases hc : l ∣ c
  · obtain ⟨c', e, hc', ha, hd⟩ := hc2 hc
    exact as_red_ind_of_wild h hθ cθ hc e hc' ha hd hP hlP hw
  · exact ind_as_prime h hθ cθ (hc1 hc).2 hc (ind_irr h hθ hP hlP hw htr)

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime]

lemma deRham_congr_weights₂ {n : ℕ} {k : Fld} {P : Ideal Zb} {ρ : Rep n (Ol l)} {M M' : (Qb →+* Ql l) → Multiset ℤ}
    (d : PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M) (e : ∀ j, PadicHodge.Ind j P → M j = M' j) : PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M' :=
  ⟨d.1, fun j hj => e j hj ▸ d.2 j hj⟩

lemma c1_conj_rep {H H' : Subgroup G} {θ : G → (Ol l)ˣ} {s : G} (hr : IsRep H (c1 θ))
    (hle : ∀ g ∈ H', s⁻¹ * g * s ∈ H) : IsRep H' (c1 fun g => θ (s⁻¹ * g * s)) := by
  refine c1_rep (fun a ha b hb => ?_) ?_
  · have e : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
    rw [e, c1_hom hr _ (hle a ha) _ (hle b hb)]
  · exact (c1_cont hr).comp (by fun_prop : Continuous fun g : G => s⁻¹ * g * s).continuousOn hle

lemma iso_refl {n : ℕ} {A : Type} [CommRing A] (H : Subgroup G) (r : Rep n A) : Iso H r r :=
  ⟨1, fun _ _ => by simp⟩

lemma at_of {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    LocalLiftingRing.At l k P := ⟨inferInstance, hP, hl⟩

theorem exists_conjugate_character_on_inertia {K L : Fld} [FiniteDimensional ℚ L] (hKL : K ≤ L) {t : Ideal Zb} {x : G} (hx : x ∈ Gal K)
    (hm : (x • t).IsMaximal) (hl : (l : Zb) ∈ x • t) {ψ α : G → (Ol l)ˣ} {v : (Qb →+* Ql l) → ℤ}
    (hr : IsRep (loc K t) (c1 ψ)) (hc : PadicHodge.cris 1 l K t (c1 ψ)) (hd : PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 ψ) fun τ => {v τ})
    (ha : IsRep (loc L (x • t)) (c1 α)) (he : ∀ g ∈ Ine (x • t) ⊓ Gal L, α g = ψ (x⁻¹ * g * x)) :
    PadicHodge.cris 1 l L (x • t) (c1 α) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l L (x • t) (c1 α) fun τ => {v (τ.comp (x : Qb →+* Qb))} := by
  have hL := PadicHodge.local_admissibility_laws l
  have fK : FiniteDimensional ℚ K := fd_le hKL
  have le : ∀ g ∈ loc K (x • t), x⁻¹ * g * x ∈ loc K t := fun g hg => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hx) h2) hx⟩
    show (x⁻¹ * g * x) • t = t
    have : g • x • t = x • t := h1
    rw [mul_smul, mul_smul, this, inv_smul_smul]
  have mv := PadicHodge.move hL (k := K) (k' := K) (s := x) (at_of hm hl) le (c1 ψ)
  have leL : loc L (x • t) ≤ loc K (x • t) := hu.loc_anti hKL _
  have cL := PadicHodge.cris_res hL inferInstance leL (iso_refl _ _) (mv.1 hc)
  have dL := PadicHodge.deRham_restrict_iso hL inferInstance leL (iso_refl _ _) (mv.2 _ hd)
  have rb : IsRep (loc L (x • t)) (c1 fun g => ψ (x⁻¹ * g * x)) :=
    c1_conj_rep hr fun g hg => le g (leL hg)
  have io := PadicHodge.crystalline_deRham_diagonal_of_eq_on_inertia hL (n := 1) (a := fun _ => α) (b := fun _ g => ψ (x⁻¹ * g * x))
    (at_of hm hl) ha rb fun _ g hg => he g hg
  exact ⟨io.1 cL, io.2 _ dL⟩

lemma isCharacter_of_isRep₂ {H : Subgroup G} {a : G → (Ol l)ˣ} (h : IsRep H (c1 a)) : TensorProductLifting.IsCh H a := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 h
lemma rep_of {H : Subgroup G} {a : G → (Ol l)ˣ} (h : TensorProductLifting.IsCh H a) : IsRep H (c1 a) := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 h

lemma isCh_te (H : Subgroup G) (k : ℤ) : TensorProductLifting.IsCh H (PolarisedDeformation.hu.te l k) := WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter k

lemma tw_dual_eq (β θ' : G → (Ol l)ˣ) :
    TensorProductLifting.tw (LocalLiftingRing.dual (c1 β)) θ' = c1 fun g => θ' g * (β g)⁻¹ := funext fun g => Units.ext (by
  simp only [TensorProductLifting.tw, LocalLiftingRing.dual, Units.val_mul, TensorProductLifting.dg, Units.inv_mk]
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal])

theorem exists_character_at_conjugate_place {K L : Fld} [FiniteDimensional ℚ L] (hK : CM (kp K) K) (hKL : K ≤ L) {t : Ideal Zb} {y : G}
    (hy : y ∈ Gal (kp K)) (hm : (y • t).IsMaximal) (hl : (l : Zb) ∈ y • t) {ψ α : G → (Ol l)ˣ}
    {v : (Qb →+* Ql l) → ℤ} (e : ℕ)
    (hr : IsRep (loc K t) (c1 ψ)) (hc : PadicHodge.cris 1 l K t (c1 ψ)) (hd : PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 ψ) fun τ => {v τ})
    (ha : IsRep (loc L (y • t)) (c1 α))
    (he : ∀ g ∈ Ine (y • t) ⊓ Gal L, α g = PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g * (ψ (y⁻¹ * g * y))⁻¹) :
    PadicHodge.cris 1 l L (y • t) (c1 α) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l L (y • t) (c1 α) fun τ => {2 * (e : ℤ) - v (τ.comp (y : Qb →+* Qb))} := by
  have hL := PadicHodge.local_admissibility_laws l
  have fK : FiniteDimensional ℚ K := fd_le hKL
  have le : ∀ g ∈ loc K (y • t), y⁻¹ * g * y ∈ loc K t := fun g hg => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    refine Subgroup.mem_inf.2 ⟨?_, by simpa using conj_mem_gal_of_cm₃ hK (inv_mem hy) h2⟩
    show (y⁻¹ * g * y) • t = t
    have : g • y • t = y • t := h1
    rw [mul_smul, mul_smul, this, inv_smul_smul]
  have mv := PadicHodge.move hL (k := K) (k' := K) (s := y) (at_of hm hl) le (c1 ψ)
  have leL : loc L (y • t) ≤ loc K (y • t) := hu.loc_anti hKL _
  have cL := PadicHodge.cris_res hL inferInstance leL (iso_refl _ _) (mv.1 hc)
  have dL := PadicHodge.deRham_restrict_iso hL inferInstance leL (iso_refl _ _) (mv.2 _ hd)
  have du := PadicHodge.dual_of hL (k := L) (P := y • t) (2 * e) (θ := PolarisedDeformation.hu.te l (-(2 * e : ℕ)))
    (fun g => PolarisedDeformation.hu.eps_pow_mul_te_neg (2 * e) g) (fun g => c1 ψ (y⁻¹ * g * y))
  have eq : TensorProductLifting.tw (LocalLiftingRing.dual (fun g => c1 ψ (y⁻¹ * g * y))) (PolarisedDeformation.hu.te l (-(2 * e : ℕ))) =
      c1 fun g => PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g * (ψ (y⁻¹ * g * y))⁻¹ :=
    tw_dual_eq (fun g => ψ (y⁻¹ * g * y)) _
  rw [eq] at du
  have rβ : IsRep (loc L (y • t)) (c1 fun g => ψ (y⁻¹ * g * y)) := c1_conj_rep hr fun g hg => le g (leL hg)
  have rb : IsRep (loc L (y • t)) (c1 fun g => PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g * (ψ (y⁻¹ * g * y))⁻¹) :=
    rep_of (WeilDeligneTheory.A.isWeilCharacter_mul (isCh_te _ _) (WeilDeligneTheory.A.isWeilCharacter_inv (isCharacter_of_isRep₂ rβ)))
  have io := PadicHodge.crystalline_deRham_diagonal_of_eq_on_inertia hL (n := 1) (a := fun _ => α)
    (b := fun _ g => PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g * (ψ (y⁻¹ * g * y))⁻¹)
    (at_of hm hl) ha rb fun _ g hg => he g hg
  refine ⟨io.1 (du.1 cL), deRham_congr_weights₂ (io.2 _ (du.2 _ dL)) fun τ _ => ?_⟩
  simp [sub_eq_add_neg, add_comm]

end PolarisedDeformation.hf
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation.hf
variable {l : ℕ} [Fact l.Prime]

lemma conj_mem_inertia_smul₁₀ {P : Ideal Zb} {g y : G} (hy : y ∈ Ine P) : g * y * g⁻¹ ∈ Ine (g • P) := by
  intro a
  have h1 := hy (g⁻¹ • a)
  have : g • (y • (g⁻¹ • a) - g⁻¹ • a) ∈ g • P := Ideal.smul_mem_pointwise_smul_iff.2 h1
  rw [smul_sub, smul_smul, smul_smul, smul_inv_smul] at this
  simpa [mul_smul] using this

lemma map_perm {α : Type} {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → α) :
    Finset.univ.val.map (fun j => f (π j)) = Finset.univ.val.map f := by
  calc _ = Multiset.map f (Multiset.map π Finset.univ.val) := by rw [Multiset.map_map]; rfl
    _ = _ := by simp

lemma units_eq {a b : (Ol l)ˣ} (h : ((a : Ol l) : Ql l) = ((b : Ol l) : Ql l)) : a = b :=
  Units.ext (Subtype.ext h)

variable {c e : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G} {θ : G → (Ol l)ˣ}

lemma pol_conj (h : HarrisFields c L M Mt L₂ σ) (hr : IsRep (Gal M) (c1 θ))
    (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {c' : G} (hc : GreenbergWilesCohomology.Conj c') (j : Fin c) {g : G} (hg : g ∈ Gal Mt) :
    θ ((σ j)⁻¹ * g * σ j) = PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g * (θ ((σ j)⁻¹ * (c' * g * c') * σ j))⁻¹ := by
  have hθ := c1_hom hr
  have hsq := conj_sq hc
  have ci := conj_inv hc
  set Y := (σ j)⁻¹ * g * σ j
  set r := (σ j)⁻¹ * c' * σ j * c'
  have rM : r ∈ Gal M := Gal_anti (harrisFields_inducing_le_top₂ h) (h.real j c' hc)
  have YM : Y ∈ Gal M := Gal_anti (harrisFields_inducing_le_top₂ h) (by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal₂ h j))) g hg)
  have e1 : (σ j)⁻¹ * (c' * g * c') * σ j = r * (c' * Y * c') * r⁻¹ := by
    have := (show (σ j)⁻¹ * (c' * g * c'⁻¹) * σ j = r * (c'⁻¹ * Y * c') * r⁻¹ by simp only [r, Y]; group)
    rwa [ci] at this
  have p := polarization_condition c' (hu.conj_mem hc) (h.fdM.1.cx c' hc) Y YM
  rw [ci] at p
  have cYM : c' * Y * c' ∈ Gal M := by simpa [ci] using conj_mem_gal_of_cm₃ h.fdM.1 (hu.conj_mem hc) YM
  rw [e1, θ_conj h hθ rM cYM]
  have ey : eps l Y = eps l g := eps_conj _ _
  rw [ey] at p
  refine units_eq ?_
  have ne : ((θ (c' * Y * c') : Ol l) : Ql l) ≠ 0 := by simp
  have ne2 : eps l g ≠ 0 := PolarisedDeformation.hu.eps_ne g
  have ui : (((θ (c' * Y * c'))⁻¹ : (Ol l)ˣ) : Ol l) = (((θ (c' * Y * c') : Ol l) : Ql l))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have key : ((θ (c' * Y * c'))⁻¹ : (Ol l)ˣ) * θ (c' * Y * c') = 1 := inv_mul_cancel _
    have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) key
    simpa only [Units.val_mul, Units.val_one, MulMemClass.coe_mul, OneMemClass.coe_one] using this
  have h1 : ((PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g : Ol l) : Ql l) = (eps l g ^ (2 * e))⁻¹ := by
    rw [PolarisedDeformation.hu.cyclotomicPower_val, zpow_neg, zpow_natCast]
  simp only [Units.val_mul, MulMemClass.coe_mul, h1, ui]
  field_simp
  linear_combination p

theorem alpha_deRham {K : Fld} (h : HarrisFields c L M Mt L₂ σ) (hK : Fd K) (hKL : K ≤ L) (hr : IsRep (Gal M) (c1 θ))
    (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ} {v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    {w : Fin c → ℤ} (hT : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P))
    (hψ : ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ t j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ t j)) fun τ => {v t j τ})
    (hv : ∀ t ∈ T, ∀ τ, PadicHodge.Ind τ t → (Finset.univ.val.map fun j => v t j τ) = Finset.univ.val.map w)
    (hw2 : (Finset.univ.val.map fun j => 2 * (e : ℤ) - w j) = Finset.univ.val.map w)
    (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    (lT : ∀ t ∈ T, ∀ s ∈ Gal K, ∃ π : Equiv.Perm (Fin c), ∀ j, ∀ g ∈ Ine (s • t) ⊓ Gal L,
      θ ((σ j)⁻¹ * g * σ j) = ψ t (π j) (s⁻¹ * g * s))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    ∃ a : Fin c → (Qb →+* Ql l) → ℤ, (∀ j, PadicHodge.cris 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) fun τ => {a j τ}) ∧
      ∀ τ, PadicHodge.Ind τ P → (Finset.univ.val.map fun j => a j τ) = Finset.univ.val.map w := by
  have fL : FiniteDimensional ℚ L := h.fdL.1.fd
  have hθ := c1_hom hr
  have nP := (hT P hP).1 hl
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at nP
  obtain ⟨t, ht, x, hx, rfl⟩ := nP
  have GMt : ∀ g ∈ loc L (x • t), g ∈ Gal Mt := fun g hg => hell _ hP hl hg
  have rα : ∀ j, IsRep (loc L (x • t)) (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) := fun j =>
    c1_conj_rep hr fun g hg => Gal_anti (harrisFields_inducing_le_top₂ h) (by
      simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal₂ h j))) g (GMt g hg))
  by_cases hxK : x ∈ Gal K
  · obtain ⟨π, hπ⟩ := lT t ht x hxK
    refine ⟨fun j τ => v t (π j) (τ.comp (x : Qb →+* Qb)), fun j => exists_conjugate_character_on_inertia hKL hxK hP hl
      (hψ t ht (π j)).1 (hψ t ht (π j)).2.1 (hψ t ht (π j)).2.2 (rα j) (hπ j), fun τ hτ => ?_⟩
    rw [map_perm π (fun j => v t j (τ.comp (x : Qb →+* Qb)))]
    exact hv t ht _ hτ.smul
  · obtain ⟨c', hc⟩ := hu.conj_ex
    have hsq := conj_sq hc
    have ci := conj_inv hc
    have x'K : c' * x ∈ Gal K := hK.1.two c' (hu.conj_mem hc) x hx (hK.1.cx c' hc) hxK
    obtain ⟨π, hπ⟩ := lT t ht (c' * x) x'K
    refine ⟨fun j τ => 2 * (e : ℤ) - v t (π j) (τ.comp (x : Qb →+* Qb)), fun j => exists_character_at_conjugate_place hK.1 hKL hx hP hl e
      (hψ t ht (π j)).1 (hψ t ht (π j)).2.1 (hψ t ht (π j)).2.2 (rα j) (fun g hg => ?_), fun τ hτ => ?_⟩
    · have gMt : g ∈ Gal Mt := GMt g ⟨Ideal.inertia_le_stabilizer _ hg.1, hg.2⟩
      rw [pol_conj h hr polarization_condition hc j gMt]
      have m1 : c' * g * c' ∈ Ine ((c' * x) • t) ⊓ Gal L := by
        refine ⟨?_, ?_⟩
        · rw [mul_smul]; simpa [ci] using conj_mem_inertia_smul₁₀ (g := c') hg.1
        · simpa [ci] using conj_mem_gal_of_cm₃ h.fdL.1 (hu.conj_mem hc) hg.2
      rw [hπ j _ m1]
      congr 2
      have e2 : (c' * x)⁻¹ * (c' * g * c') * (c' * x) = x⁻¹ * (c'⁻¹ * c') * g * (c' * c') * x := by group
      rw [e2, hsq, inv_mul_cancel, mul_one, mul_one]
    · rw [map_perm π (fun j => 2 * (e : ℤ) - v t j (τ.comp (x : Qb →+* Qb)))]
      have := congrArg (Multiset.map fun a => 2 * (e : ℤ) - a) (hv t ht _ hτ.smul)
      rw [Multiset.map_map, Multiset.map_map] at this
      exact this.trans hw2

theorem wt_ex (h : HarrisFields c L M Mt L₂ σ) (hr : IsRep (Gal M) (c1 θ)) {w : Fin c → ℤ}
    (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    (ha : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a : Fin c → (Qb →+* Ql l) → ℤ,
      (∀ j, PadicHodge.cris 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) fun τ => {a j τ}) ∧
      ∀ τ, PadicHodge.Ind τ P → (Finset.univ.val.map fun j => a j τ) = Finset.univ.val.map w) :
    ∃ u : (Qb →+* Ql l) → ℤ, (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.cris 1 l M P (c1 θ) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l M P (c1 θ) fun τ => {u τ}) ∧
      ∀ τ : Qb →+* Ql l, (Finset.univ.val.map fun j => u (τ.comp (σ j : Qb →+* Qb))) = Finset.univ.val.map w := by
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have hL := PadicHodge.local_admissibility_laws l
  have hθ := c1_hom hr
  choose! a ha1 ha2 using ha
  choose Pt hPt using PadicHodge.exists_P (p := l)
  have uq : ∀ τ P, PadicHodge.Ind τ P → Pt τ = P := fun τ P hP => Ideal.ext fun x => (hPt τ x).trans (hP x).symm
  obtain ⟨j₀, hj, -⟩ := h.rep 1 (one_mem _)
  rw [mul_one] at hj
  have main : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.cris 1 l M P (c1 θ) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l M P (c1 θ) fun τ => {a (Pt τ) j₀ τ} := fun P hP hl => by
    have iso : Iso (loc M P) (gen (c1 fun g => θ ((σ j₀)⁻¹ * g * σ j₀))) (gen (c1 θ)) := ⟨1, fun g hg => by
      have := θ_conj h hθ hj hg.2
      rw [inv_inv] at this
      simp only [one_mul, inv_one, mul_one, gen, TensorProductLifting.dg, this]⟩
    exact ⟨PadicHodge.cris_res hL fM (hu.loc_anti h.le P) iso (ha1 P hP hl j₀).1,
      deRham_congr_weights₂ (PadicHodge.deRham_restrict_iso hL fM (hu.loc_anti h.le P) iso (ha1 P hP hl j₀).2) fun τ hτ => by rw [uq τ P hτ]⟩
  refine ⟨fun τ => a (Pt τ) j₀ τ, main, fun τ => ?_⟩
  have hP := (hPt τ).max
  have hl : (l : Zb) ∈ Pt τ := (hPt τ _).2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1)
  rw [← ha2 _ hP hl τ (hPt τ)]
  refine Multiset.map_congr rfl fun j _ => ?_
  have m' : ((σ j)⁻¹ • Pt τ).IsMaximal := WeilDeligneTheory.A.max_smul hP _
  have l' : (l : Zb) ∈ (σ j)⁻¹ • Pt τ := Same.nat (k := L) ⟨_, inv_mem (harrisFields_rep_mem_gal₂ h j), rfl⟩ hl
  have mv := (PadicHodge.move hL (k := M) (k' := L) (P := (σ j)⁻¹ • Pt τ) (s := σ j)
    (by rw [smul_inv_smul]; exact at_of hP hl) (fun g hg => by
      rw [smul_inv_smul] at hg
      refine Subgroup.mem_inf.2 ⟨?_, Gal_anti (harrisFields_inducing_le_top₂ h) (by
        simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal₂ h j))) g (hell _ hP hl hg))⟩
      show ((σ j)⁻¹ * g * σ j) • (σ j)⁻¹ • Pt τ = _
      have : g • Pt τ = Pt τ := (Subgroup.mem_inf.1 hg).1
      rw [mul_smul, mul_smul, smul_inv_smul, this]) (c1 θ)).2 _ (main _ m' l').2
  rw [smul_inv_smul] at mv
  exact Multiset.singleton_inj.1 ((mv.2 τ (hPt τ)).2.uniq ((ha1 _ hP hl j).2.2 τ (hPt τ)).2)

end PolarisedDeformation.hf
end
end
