import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
variable {l : ℕ} [Fact l.Prime]
set_option linter.unusedSectionVars false

theorem IsAttachedIntegerExponent.iso {K : Fld} [NumberField K] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R R₂ : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R) (r : IsRep (Gal K) R₂)
    (i : Iso (Gal K) (gen R) (gen R₂)) : IsAttachedIntegerExponent π ι e R₂ := by
  obtain ⟨-, B, hB⟩ := h
  refine ⟨r, B, fun P hP hO => ?_⟩
  obtain ⟨s, u, f⟩ := hB P hP hO
  obtain ⟨X, hX⟩ := i
  refine ⟨s, fun g hg => gen_inj ?_, fun φ hφ => ?_⟩
  · change gen R₂ g = gen (fun _ => 1) g
    rw [hX g hg.2, show gen R g = 1 by simp [gen, u g hg]]
    simp [gen]
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, charpoly_conj]
    exact f φ hφ

namespace th2
variable {F : Fld}

lemma exists_representatives_superset (hF : FiniteDimensional ℚ F) (A : Ideal Zb → Prop) (B : Finset ℕ)
    (hA : ∀ P, A P → P.IsMaximal ∧ ¬ Off B P) (T₀ : Finset (Ideal Zb)) (h₀ : ∀ P ∈ T₀, A P)
    (hT₀ : ∀ P ∈ T₀, ∀ P' ∈ T₀, Same F P P' → P = P') :
    ∃ T : Finset (Ideal Zb), T₀ ⊆ T ∧ (∀ P ∈ T, A P) ∧
      (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') ∧ ∀ P, A P → ∃ P' ∈ T, Same F P' P := by
  classical
  obtain ⟨T₁, h1, h2, h3⟩ := AutomorphyLiftingStatement.reps hF (fun P => A P ∧ ∀ P₀ ∈ T₀, Same F P₀ P → P = P₀) B
    (fun P h => hA P h.1)
  refine ⟨T₀ ∪ T₁, Finset.subset_union_left, fun P hP => ?_, fun P hP P' hP' hs => ?_,
    fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hP with h | h
    exacts [h₀ P h, (h1 P h).1]
  · rcases Finset.mem_union.1 hP with h | h <;> rcases Finset.mem_union.1 hP' with h' | h'
    · exact hT₀ P h P' h' hs
    · exact ((h1 P' h').2 P h hs).symm
    · exact (h1 P h).2 P' h' hs.symm
    · exact h2 P h P' h' hs
  · by_cases e : ∃ P₀ ∈ T₀, Same F P₀ P
    · obtain ⟨P₀, a, b⟩ := e; exact ⟨P₀, Finset.mem_union_left _ a, b⟩
    · push Not at e
      obtain ⟨P', a, b⟩ := h3 P ⟨hP, fun P₀ h s => (e P₀ h s).elim⟩
      exact ⟨P', Finset.mem_union_right _ a, b⟩

lemma cov {K : Fld} {T : Finset (Ideal Zb)} {D : Set (Ideal Zb)}
    (hD : ∀ P ∈ D, ∀ g ∈ Gal (kp K), g • P ∈ D) (hT : ∀ P ∈ T, P ∈ D ∨ (l : Zb) ∈ P)
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ D ∨ (l : Zb) ∈ P) → ∃ P' ∈ T, Same (kp K) P' P) :
    Cov l K T D := by
  intro P hP
  constructor
  · intro h
    by_contra h'
    rw [not_and_or, not_not, not_not] at h'
    obtain ⟨P', a, b⟩ := hc P hP h'
    exact h P' a b
  · rintro ⟨h1, h2⟩ P' a s
    obtain ⟨g, hg, rfl⟩ := s
    rcases hT P' a with h | h
    · exact h1 (hD P' h g hg)
    · exact h2 (Same.nat ⟨g, hg, rfl⟩ h)

lemma finiteDimensional_kp₂ {K : Fld} (h : FiniteDimensional ℚ K) : FiniteDimensional ℚ (kp K) :=
  Module.Finite.of_injective (IntermediateField.inclusion (inf_le_left : kp K ≤ K)).toLinearMap
    (IntermediateField.inclusion (inf_le_left : kp K ≤ K)).injective

lemma emb_conj (j j' : Qb →+* Ql l) : ∃ g : G, ∀ x, j (g x) = j' x := by
  let _ : Algebra Qb (Ql l) := j.toAlgebra
  have : IsScalarTower ℚ Qb (Ql l) := IsScalarTower.of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra]
  exact ⟨(j'.toRatAlgHom).restrictNormal' Qb, fun x => by
    exact AlgHom.restrictNormal_commutes (j'.toRatAlgHom) Qb x⟩

lemma induces_smul {j j' : Qb →+* Ql l} {g : G} (e : ∀ x, j (g x) = j' x) {P : Ideal Zb}
    (hj : Induces j P) : Induces j' (g⁻¹ • P) := by
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hj, ← e]
  rfl

lemma induces_uniq {j : Qb →+* Ql l} {P P' : Ideal Zb} (h : Induces j P) (h' : Induces j P') :
    P = P' := by
  ext x; rw [h, h']

open Classical in
theorem degSum {K : Fld} (hK : FiniteDimensional ℚ K) {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hs : ∀ P ∈ T, (l : Zb) ∈ P → Spl K P) :
    ∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P ≤ Module.finrank ℚ (kp K) := by
  have := finiteDimensional_kp₂ hK
  have hFK : kp K ≤ K := inf_le_left
  let S := T.filter fun P => (l : Zb) ∈ P
  let Φ : (Σ P : S, PerfectRingCohomology.Emb l K P.1) → (kp K →ₐ[ℚ] Ql l) := fun p =>
    ((p.2.1).comp (IntermediateField.inclusion hFK).toRingHom).toRatAlgHom
  have inj : Function.Injective Φ := by
    rintro ⟨⟨P, hP⟩, τ, hτ⟩ ⟨⟨P', hP'⟩, τ', hτ'⟩ h
    obtain ⟨j, hj, ej⟩ := hτ
    obtain ⟨j', hj', ej'⟩ := hτ'
    obtain ⟨g, eg⟩ := emb_conj j j'
    have hF : ∀ a ∈ kp K, g a = a := fun a ha => by
      have := congrArg (fun φ : kp K →ₐ[ℚ] Ql l => φ ⟨a, ha⟩) h
      simp only [Φ, RingHom.toRatAlgHom_apply, RingHom.comp_apply] at this
      apply j.injective
      rw [eg]
      exact (ej' ⟨a, hFK ha⟩).trans (this.symm.trans (ej ⟨a, hFK ha⟩).symm)
    have gF : g ∈ Gal (kp K) := mem_Gal.2 hF
    have e1 : P' = g⁻¹ • P := induces_uniq hj' (induces_smul eg hj)
    have eP : P' = P := hT.2 P' (Finset.mem_filter.1 hP').1 P (Finset.mem_filter.1 hP).1
      ⟨g, gF, by rw [e1, smul_inv_smul]⟩
    subst eP
    have gd : g ∈ Dec P' := by
      change g • P' = P'
      rw [smul_eq_iff_eq_inv_smul]; exact e1
    have gK : g ∈ Gal K := hs P' (Finset.mem_filter.1 hP).1 (Finset.mem_filter.1 hP).2 ⟨gd, gF⟩
    have : τ = τ' := RingHom.ext fun a => by
      rw [← ej, ← ej', ← eg, mem_Gal.1 gK a a.2]
    subst this; rfl
  have fin : ∀ P : S, Finite (PerfectRingCohomology.Emb l K P.1) := fun P =>
    Finite.of_injective (fun τ => Φ ⟨P, τ⟩) fun a b h => by
      have := inj h; simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this; exact this
  calc ∑ P ∈ S, PerfectRingCohomology.deg l K P = ∑ P : S, Nat.card (PerfectRingCohomology.Emb l K P.1) := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun P _ => (Nat.card_coe_set_eq _).symm
    _ = Nat.card (Σ P : S, PerfectRingCohomology.Emb l K P.1) := Nat.card_sigma.symm
    _ ≤ Nat.card (kp K →ₐ[ℚ] Ql l) := Nat.card_le_card_of_injective Φ inj
    _ ≤ Module.finrank ℚ (kp K) := card_algHom_le_finrank ℚ (kp K) (Ql l)

theorem exists_representatives_cover_ell {K : Fld} {D : Set (Ideal Zb)} (hK : FiniteDimensional ℚ K) (dv : IsSplitPlaceSetAwayFromEll l K D)
    (T₀ : Finset (Ideal Zb)) (h₀ : ∀ P ∈ T₀, P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P))
    (hT₀ : ∀ P ∈ T₀, ∀ P' ∈ T₀, Same (kp K) P P' → P = P') :
    ∃ T : Finset (Ideal Zb), T₀ ⊆ T ∧ GreenbergWilesCohomology.Reps (kp K) T ∧ Cov l K T D ∧
      ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P) := by
  obtain ⟨B, hB⟩ := dv.fin
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_representatives_superset (finiteDimensional_kp₂ hK) (fun P => P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P))
    (insert l B) (fun P hP => ⟨hP.1, fun ho => hP.2.elim
      (fun h => hB P h fun p hp => ho p (Finset.mem_insert_of_mem hp))
      fun h => ho l (Finset.mem_insert_self _ _) Fact.out h⟩) T₀ h₀ hT₀
  exact ⟨T, h1, ⟨fun P hP => (h2 P hP).1, h3⟩,
    cov dv.inv (fun P hP => (h2 P hP).2) (fun P hP h => h4 P ⟨hP, h⟩), h2⟩

section E
variable {a : ℕ}

lemma sm_red_of_isRep {K : Fld} {R : Rep a (Ol l)} (h : IsRep (Gal K) R) : Sm (Gal K) (red R) := by
  obtain ⟨U, hU, hb⟩ := IsRep.near h one_pos
  obtain ⟨N, fN, sN⟩ := nhds_Gal hU
  refine ⟨N, fN, fun g hg hN => ?_⟩
  have hb' := hb g (sN hN) hg
  apply Units.ext
  ext i j
  have v : ((((R g).val - 1) i j : Ol l) : Ql l) = ((gen R g).val - 1) i j := by
    simp only [gen, Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> simp
  have z : residue (Ol l) (((R g).val - 1) i j) = 0 := res_eq_zero.2 (v ▸ hb' i j)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at z
  change residue (Ol l) ((R g).val i j) = (1 : Matrix (Fin a) (Fin a) (kl l)) i j
  rw [z, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma fin_img {K : Fld} (hK : FiniteDimensional ℚ K) {ρb : Rep a (kl l)} (hh : IsHom (Gal K) ρb)
    (hs : Sm (Gal K) ρb) :
    (ρb '' (Gal K : Set G)).Finite := by
  obtain ⟨N, fN, hN⟩ := hs
  have cK : IsCompact (Gal K : Set G) := by
    unfold Gal; exact (IntermediateField.fixingSubgroup_isClosed K).isCompact
  obtain ⟨t, ht, hc⟩ := cK.elim_nhds_subcover (fun x => {y | x⁻¹ * y ∈ Gal N}) fun x _ => by
    have : ContinuousAt (fun y : G => x⁻¹ * y) x := (continuous_const.mul continuous_id).continuousAt
    exact this.preimage_mem_nhds (by rw [inv_mul_cancel]; exact Gal_nhds N fN)
  refine (t.finite_toSet.image ρb).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hc hy)
  refine ⟨x, hx, ?_⟩
  have hxK := ht x hx
  have e : y = x * (x⁻¹ * y) := by group
  rw [e, hh x hxK _ (mul_mem (inv_mem hxK) hy), hN _ (mul_mem (inv_mem hxK) hy) hyx, mul_one]

lemma exE (E₀ : Cf l) (h₀ : FiniteDimensional ℚ_[l] E₀) (ks : Finset (Fld × Ideal Zb))
    (hks : ∀ p ∈ ks, FiniteDimensional ℚ p.1) (s : Set (kl l)) (hs : s.Finite) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ (∀ p ∈ ks, Large E p.1 p.2) ∧
      s ⊆ Set.range (rs E) := by
  classical
  let t : Fld × Ideal Zb → Cf l := fun p =>
    if h : FiniteDimensional ℚ p.1 then (largeEx l p.1 p.2 h).choose else ⊥
  have ht : ∀ p ∈ ks, FiniteDimensional ℚ_[l] (t p) ∧ Large (t p) p.1 p.2 := fun p hp => by
    rw [show t p = _ from dif_pos (hks p hp)]; exact (largeEx l p.1 p.2 (hks p hp)).choose_spec
  let lift : kl l → Ol l := fun z => (residue_surjective z).choose
  let L : Set (Ql l) := (fun z => ((lift z : Ol l) : Ql l)) '' s
  have : Finite L := (hs.image _).to_subtype
  let E₁ : Cf l := ⨆ p ∈ ks, t p
  refine ⟨E₀ ⊔ E₁ ⊔ IntermediateField.adjoin ℚ_[l] L, le_sup_left.trans le_sup_left,
    ?_, fun p hp => (ht p hp).2.mono ?_, fun z hz => ?_⟩
  · have f1 : FiniteDimensional ℚ_[l] E₁ :=
      IntermediateField.finiteDimensional_iSup_of_finset' fun p hp => (ht p hp).1
    have f2 : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] L) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact fd_sup' (fd_sup' h₀ f1) f2
  · exact ((le_iSup₂_of_le p hp le_rfl : t p ≤ E₁)).trans (le_sup_right.trans le_sup_left)
  · have m : ((lift z : Ol l) : Ql l) ∈ E₀ ⊔ (⨆ p ∈ ks, t p) ⊔ IntermediateField.adjoin ℚ_[l] L :=
      (le_sup_right : IntermediateField.adjoin ℚ_[l] L ≤ _)
        (IntermediateField.subset_adjoin _ _ ⟨z, hz, rfl⟩)
    exact ⟨⟨_, m, (lift z).2⟩, (residue_surjective z).choose_spec⟩

end E

end th2
end PolarisedDeformation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

lemma eta_reg (P : Ideal Zb) {h : HodgeTateWeightFamily l} (e : ∀ j, Induces j P → eta l a j = h j) :
    Regular a P h := fun j hj => by
  rw [← e j hj]
  exact ⟨Multiset.Nodup.map (fun i j h => Fin.ext (by exact_mod_cast h)) Finset.univ.nodup,
    by simp [eta]⟩

theorem compL {E : Cf l} {K : Fld} {P : Ideal Zb} {ρb : Rep a (kl l)} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep a R.R}
    {I : Ideal R.R} (t : At l K P) (fE : FiniteDimensional ℚ_[l] E) (u : IsUniv E (loc K P) ρb R ρ)
    (q : IsQuot (loc K P) R ρ (PadicHodge.D.S K K P (eta l a)) I) {ρ₁ ρ₂ : Rep a (Ol l)}
    (l₁ : ρ₁ ∈ Lifts (loc K P) ρb) (l₂ : ρ₂ ∈ Lifts (loc K P) ρb) {y₁ y₂ : Pt R}
    (p₁ : IsPt (loc K P) ρ (y₁ : R.R →+* Ql l) ρ₁) (p₂ : IsPt (loc K P) ρ (y₂ : R.R →+* Ql l) ρ₂)
    (c₂ : PadicHodge.D.cris a l K P ρ₂) (d₂ : PadicHodge.D.dR a l K P ρ₂ (eta l a))
    (s : simB PadicHodge.D a l K P ρ₁ ρ₂) : y₁ ∈ Comp R I y₂ := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have g := Q.good (l := l) t.1 t.2.1
  obtain ⟨-, -, X, -, h2⟩ := (Q.si a l K P ρ₁ ρ₂).1 s
  obtain ⟨h, k', le, fk, c⟩ := h2 t.2.2
  have e : ∀ g ∈ loc K P, red (cj 1 ρ₂) g = red ρ₁ g := fun g hg => by
    rw [conjRep_one₂, l₂.2 g hg, l₁.2 g hg]
  have c' := Conn.choice Q.a g (fun σ Y r s => Q.L.cj t r (isRep_conjRep₂ r Y) (iso_conjRep₂ Y σ).gen le fk s) c e
  rw [conjRep_one₂] at c'
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c'
  have heta : ∀ j, Induces j P → eta l a j = h j :=
    (Q.L.uniq a l K P ρ₂ (eta l a) h t l₂.1 d₂).1 (z2 ρ₂ z5).1
  have SZ : ∀ σ ∈ Z, PadicHodge.D.S K K P (eta l a) σ := fun σ hσ =>
    ⟨(Q.L.uniq a l K P σ h (eta l a) t (z1 hσ).1 (z2 σ hσ).1).2 fun j hj => (heta j hj).symm,
     ((connEq Q.a Q.gl Q.lg Q.K) a l K k' P h σ ρ₂ t le fk (Conn.of z1 z2 z3 hσ z5)).2
       (eta_reg P heta) c₂⟩
  let Zp : Set (Pt R) := {x | ∃ σ ∈ Z, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ}
  have u' : IsUniv E (loc K P) (red ρ₁) R ρ := u.congr fun g hg => (l₁.2 g hg).symm
  have RI := regIff Q.a l a E (loc K P) (red ρ₁) R ρ fE g u'
  have key : ∀ σ ∈ Z, ∃ x ∈ Zp, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ := fun σ hσ =>
    let ⟨x, hx, _⟩ := RI.1 σ (z1 hσ); ⟨x, ⟨σ, hσ, hx⟩, hx⟩
  refine ⟨Zp, fun x ⟨σ, hσ, hx⟩ => (q.pts x σ hx).2 (SZ σ hσ), ⟨⟨y₁, ρ₁, z4, p₁⟩, fun c d hcd => ?_⟩,
    ⟨ρ₂, z5, p₂⟩, ⟨ρ₁, z4, p₁⟩⟩
  obtain ⟨f, hf, ef⟩ := RI.2.2 c
  obtain ⟨f', hf', ef'⟩ := RI.2.2 d
  rcases z3 f f' hf hf' (fun σ hσ => by
    obtain ⟨x, hx, px⟩ := key σ hσ
    rw [ef x σ px, ef' x σ px]; exact hcd x hx) with w | w
  · left; rintro x ⟨σ, hσ, px⟩; rw [← ef x σ px]; exact w σ hσ
  · right; rintro x ⟨σ, hσ, px⟩; rw [← ef' x σ px]; exact w σ hσ

lemma map_pow_one {E : Cf l} {K k' : Fld} {P : Ideal Zb} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep a R.R} (hk : K ≤ k')
    {e : ℕ} {σ : Rep a (Ol l)} (i : ∀ g ∈ Ine P ⊓ Gal k', σ g ^ e = 1) {y : Pt R}
    (p : IsPt (loc K P) ρ (y : R.R →+* Ql l) σ) {g : G} (hg : g ∈ Ine P ⊓ Gal k') :
    (ρ g ^ e).val.map y = 1 := by
  have hgl : g ∈ loc K P := loc_mono hk (mem_loc_of_mem_inertia_inf_gal hg)
  have h1 : (Matrix.GeneralLinearGroup.map (y : R.R →+* Ql l) (ρ g ^ e)).val = (ρ g ^ e).val.map y :=
    rfl
  rw [← h1, map_pow]
  change ((push (y : R.R →+* Ql l) ρ g) ^ e).val = 1
  rw [p g hgl, gen, ← map_pow, i g hg, map_one]; rfl

theorem mem_component_of_isPt {E : Cf l} {K k' : Fld} {P : Ideal Zb} {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep a R.R}
    (hw : ∀ (e : ℕ), ¬ l ∣ e → ∀ y y' : Pt R, (∀ g ∈ Ine P ⊓ Gal k', (ρ g ^ e).val.map y = 1 ∧
      (ρ g ^ e).val.map y' = 1) → y' ∈ Comp R ⊥ y) (hk : K ≤ k') {e : ℕ} (he : ¬ l ∣ e)
    {ρ₁ ρ₂ : Rep a (Ol l)} (i₁ : ∀ g ∈ Ine P ⊓ Gal k', ρ₁ g ^ e = 1)
    (i₂ : ∀ g ∈ Ine P ⊓ Gal k', ρ₂ g ^ e = 1) {y₁ y₂ : Pt R}
    (p₁ : IsPt (loc K P) ρ (y₁ : R.R →+* Ql l) ρ₁) (p₂ : IsPt (loc K P) ρ (y₂ : R.R →+* Ql l) ρ₂) :
    y₁ ∈ Comp R ⊥ y₂ :=
  hw e he y₂ y₁ fun _ hg => ⟨map_pow_one hk i₂ p₂ hg, map_pow_one hk i₁ p₁ hg⟩

end th2
end PolarisedDeformation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

lemma trace_gen (R : Rep a (Ol l)) (g : G) :
    (gen R g).val.trace = algebraMap (Ol l) (Ql l) (R g).val.trace :=
  (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)) _).symm
lemma trace_red (R : Rep a (Ol l)) (g : G) :
    (red R g).val.trace = residue (Ol l) (R g).val.trace :=
  (AddMonoidHom.map_trace (residue (Ol l)) _).symm

lemma pol_red {F L : Fld} {R : Rep a (Ol l)} (E : Cf l) (h : Pol F L (eps l) (gen R)) :
    Pol F L (fun g => rs E (integralCyclotomicChar E g)) (red R) := by
  intro s hs hsL g hg
  have e := h s hs hsL g hg
  let ε : Ol l := coefficientRingInclusion₂ E (integralCyclotomicChar E g)
  have hε : eps l g = algebraMap (Ol l) (Ql l) ε := rfl
  rw [hε, trace_gen, trace_gen, ← map_pow, ← map_mul] at e
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := fun x y h => Subtype.ext h
  have e' := congrArg (residue (Ol l)) (inj e)
  rw [map_mul, map_pow] at e'
  rw [trace_red, trace_red]
  exact e'

theorem resE {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {R' : Rep a (Ol l)}
    {D : Set (Ideal Zb)} (hk : Known K ι π' R' D) (hB : Big K (red R')) {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T D)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P)) (hne : T.Nonempty) (E₀ : Cf l)
    (h₀ : FiniteDimensional ℚ_[l] E₀) (Xs : Ideal Zb → GL (Fin a) (kl l)) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ Res (kp K) K T E (red R') ∧
      IsAdequateWithEigenvalues K E (red R') ∧ (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) ∧
      ∀ P ∈ T, ∀ i j, (Xs P).val i j ∈ (rs E).range := by
  classical
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  have rep : IsRep (Gal K) R' := hk.att.1
  have hom := rep.1.red
  have sm := sm_red_of_isRep rep
  have img := fin_img fdK hom sm
  let s : Set (kl l) := (⋃ M ∈ red R' '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})) ∪
    ⋃ P ∈ (T : Set (Ideal Zb)), Set.range (fun p : Fin a × Fin a => (Xs P).val p.1 p.2)
  have hs : s.Finite := (img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)).union
    (T.finite_toSet.biUnion fun P _ => Set.finite_range _)
  obtain ⟨E, le, fE, lar, sub⟩ := exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fdK) s hs
  have mem : ∀ z ∈ s, z ∈ (rs E).range := fun z h => RingHom.mem_range.2 (sub h)
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R' g).val i j ∈ (rs E).range := fun g hg i j =>
    mem _ (Or.inl (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩))
  have eig : ∀ g ∈ Gal K, ∀ α, (red R' g).val.charpoly.IsRoot α → α ∈ (rs E).range :=
    fun g hg α hα => mem _ (Or.inl (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inr hα⟩))
  refine ⟨E, le, fE, ⟨hk.fd.1, hk.odd, fE, hT, hne, fun P hP hO => ((hC P hP).1 hO).2,
    fun P hP => ?_, ⟨hom, sm, ent⟩, pol_red E hk.pol, fun P hP hO _ g hg => ?_, hk.irr⟩,
    ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl => lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩)), fun P hP i j =>
      mem _ (Or.inr (Set.mem_iUnion₂.2 ⟨P, hP, ⟨(i, j), rfl⟩⟩))⟩
  · rcases (hTm P hP).2 with h | h
    · exact hk.dv.spl P h
    · exact hk.ell P (hTm P hP).1 h
  · have := hk.unr P hP ((hC P hP).1 hO).1 ((hC P hP).1 hO).2 g hg
    simp [red, this]

end th2
end PolarisedDeformation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

lemma over_mono {E : Cf l} {H H' : Subgroup G} {ρb : Rep a (kl l)} (o : Over E H ρb) (h : H' ≤ H) :
    Over E H' ρb :=
  ⟨o.1.mono h, let ⟨N, f, s⟩ := o.2.1; ⟨N, f, fun g hg => s g (h hg)⟩, fun g hg => o.2.2 g (h hg)⟩

theorem localDeformation_at_ell (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) {K : Fld} {P : Ideal Zb}
    (hComp : ∀ (E : Cf l) (ρb : Rep a (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ I, PerfectRingCohomology.UniversalLiftingRingData K P E ρb R ρ →
      IsQuot (loc K P) R ρ (PadicHodge.D.S K K P (eta l a)) I → ∀ y ∈ V R I, IsGeometricallyIrreducibleSet R (Comp R I y))
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) (fK : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (lar : Large E K P) {ρb : Rep a (kl l)} (ov : Over E (loc K P) ρb) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J I : Ideal Rv.R), IsUniv E (loc K P) ρb Rv ρv ∧
      Cuts (loc K P) ρb Rv ρv (fun σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) J ∧
      Box Rv J I (a ^ 2 + PerfectRingCohomology.deg l K P * (a * (a - 1) / 2)) ∧
      quotientKrullDim Rv (I ⊔ lam Rv) ≤ (a ^ 2 + PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) : ℕ) ∧
      IsQuot (loc K P) Rv ρv (PadicHodge.D.S K K P (eta l a)) I ∧ ∀ y ∈ V Rv I, IsGeometricallyIrreducibleSet Rv (Comp Rv I y) := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  have t : At l K P := ⟨fK, hP, hl⟩
  have sit : PerfectRingCohomology.UniversalLiftingRingData K P E ρb Rv ρv := ⟨t, fE, lar, u⟩
  obtain ⟨J, qJ, -⟩ := hBR a l K P E ρb Rv ρv (a - 1) sit
  obtain ⟨I, qI, -⟩ := BreuilKisin.kisin_potentially_crystalline_lifting_rings a l K P E ρb Rv ρv (eta l a) fK hP hl fE lar u K le_rfl fK
  obtain ⟨hdm, -, hbox, -⟩ := hBE a l K P E ρb Rv ρv J I sit qJ qI
  have hkd := (hDL a l K P E ρb Rv ρv (PerfectRingCohomology.eta l a) I sit qI).1
  rw [hdm] at hbox hkd
  refine ⟨Rv, ρv, J, I, u, fun σ γ y s hσ hy => ?_, hbox, hkd, qI, hComp _ _ _ _ _ sit qI⟩
  have r := hσ.1
  have L := Q.L.res a l K K P σ (cj γ σ) t t le_rfl r (isRep_conjRep₂ r γ) (iso_conjRep₂ γ σ).gen
  obtain ⟨c, M, d, bd⟩ := s hl
  exact (qJ.pts y (cj γ σ) hy).2 ⟨L.1 c, M, L.2 M d, bd⟩

theorem exists_isUniv_dim_le_girr_component (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K k' : Fld}
    (fK : FiniteDimensional ℚ K) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {ρb : Rep a (kl l)} (ov : Over E (loc K P) ρb) (ha : 0 < a) {X : GL (Fin a) (kl l)}
    {ψ : Fin a → G → (kl l)ˣ} (s1 : K ≤ k') (s2 : FiniteDimensional ℚ k')
    (s3 : ∀ g ∈ loc K P, ∀ h ∈ loc k' P, g * h * g⁻¹ ∈ loc k' P)
    (s4 : (loc k' P).relIndex (loc K P) = a) (s5 : ∀ g ∈ loc k' P, cj X ρb g = TensorProductLifting.dg ψ g)
    (s6 : ∀ i j, i ≠ j → ∃ g ∈ Ine P ⊓ Gal k', ψ i g ≠ ψ j g)
    (s7 : ∀ i j, ∃ g ∈ loc K P, (cj X ρb g).val i j ≠ 0) (hX : ∀ i j, X.val i j ∈ (rs E).range) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R), IsUniv E (loc K P) ρb Rv ρv ∧
      quotientKrullDim Rv (⊥ ⊔ lam Rv) ≤ (a ^ 2 : ℕ) ∧ (∀ y, IsGeometricallyIrreducibleSet Rv (Comp Rv ⊥ y)) ∧
      ∀ (e : ℕ), ¬ l ∣ e → ∀ y y' : Pt Rv, (∀ g ∈ Ine P ⊓ Gal k', (ρv g ^ e).val.map y = 1 ∧
        (ρv g ^ e).val.map y' = 1) → y' ∈ Comp Rv ⊥ y := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  have w := hRw l a E K k' P ρb X ψ Rv ρv ⟨fK, hP, hl⟩ fE s1 s2 ha s3 s4 hX s5 s6 s7 u
  exact ⟨Rv, ρv, u, by rw [bot_sup_eq]; exact w.2.1, fun y => (w.2.2.2.1 y).1, w.2.2.2.2.2⟩

end th2
end PolarisedDeformation
end
section

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime]

theorem gen_one {n : ℕ} {a : GL (Fin n) (Ol l)}
    (h : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) a = 1) : a = 1 := by
  ext i j
  have := congrArg (fun u : GL (Fin n) (Ql l) => u.val i j) h
  simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
  simp only [Units.val_one, Matrix.one_apply] at this ⊢
  split_ifs at this ⊢ <;> simpa using this

theorem isAttachedIntegerExponent_of_iso {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R R' : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R) (hR : IsRep (Gal K) R')
    (hi : Iso (Gal K) (gen R) (gen R')) : IsAttachedIntegerExponent π ι e R' := by
  obtain ⟨_, B, hB⟩ := h
  obtain ⟨X, hX⟩ := hi
  refine ⟨hR, B, fun P hP hO => ?_⟩
  obtain ⟨hs, hu, hc⟩ := hB P hP hO
  refine ⟨hs, fun g hg => gen_one ?_, fun φ hφ => ?_⟩
  · have := hX g hg.2
    rw [show gen R g = 1 by simp [gen, hu g hg]] at this
    simpa [gen] using this
  · rw [← hc φ hφ, hX _ (inv_mem hφ.1)]
    simp only [Units.val_mul]
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem out_iso {K : Fld} [NumberField K] {a : ℕ} {ι : Ql l ≃+* ℂ} {π' π : Cusp K (Fin a)}
    {R R' : Rep a (Ol l)} {D U X : Set (Ideal Zb)} (h : Out ι π' π R D U X) (hR : IsRep (Gal K) R')
    (hi : Iso (Gal K) (gen R) (gen R')) : Out ι π' π R' D U X :=
  ⟨h.1, isAttachedIntegerExponent_of_iso h.2.1 hR hi, h.2.2⟩

theorem inv_le (n : ℕ) (μ : Fin n → ℕ) :
    (Finset.univ.filter fun ij : Fin n × Fin n => μ ij.1 < μ ij.2).card ≤ n * (n - 1) / 2 := by
  set S := Finset.univ.filter fun ij : Fin n × Fin n => μ ij.1 < μ ij.2
  have h1 : Disjoint S (S.map (Equiv.prodComm _ _).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map_equiv, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hx hy
    omega
  have h2 : S ∪ S.map (Equiv.prodComm _ _).toEmbedding ⊆
      Finset.univ.filter fun ij : Fin n × Fin n => ¬ ij.1 = ij.2 := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_map_equiv, S, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hx ⊢
    rintro e; rw [e] at hx; omega
  have h3 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint h1, Finset.card_map] at h3
  have h4 : (Finset.univ.filter fun ij : Fin n × Fin n => ¬ ij.1 = ij.2).card = n * (n - 1) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
      (fun ij : Fin n × Fin n => ij.1 = ij.2)
    have e : (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 = ij.2).card = n := by
      rw [show (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 = ij.2) = Finset.univ.diag by
        ext x; simp [Finset.mem_diag]]
      simp
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, e] at this
    rw [Nat.mul_sub, mul_one]; omega
  rw [h4] at h3
  omega

variable {E : Cf l} {A : CompleteNoetherianLocalAlgebra E}

theorem V_van (J : Ideal A.R) : V A (van A (V A J)) = V A J :=
  Set.Subset.antisymm (fun _ hx => (ca1.le_van le_rfl).trans hx) fun x hx _ hr =>
    ca1.mem_van.1 hr x hx

theorem quotientEllTorsionFree_van (Z : Set (Pt A)) : QuotientEllTorsionFree A (van A Z) := fun r hr => ca1.mem_van.2 fun x hx => by
  have := ca1.mem_van.1 hr x hx
  rw [map_mul, map_natCast] at this
  exact (mul_eq_zero.1 this).resolve_left LocalLiftingRing.l_ne

theorem iharaAvoidance_self_of_kd_eq {D : Ideal A.R} (hD : D.IsPrime) (hG : IsGeometricallyIrreducibleSet A (V A D)) {y : Pt A} (hy : y ∈ V A D)
    {e : ℕ} (hk : quotientKrullDim A D = (e + 1 : ℕ)) : IharaAvoidanceHypotheses A D D e y :=
  ⟨D, hD, le_rfl, hy, hG, hk.ge, fun _ _ h𝔮 _ => ⟨le_sup_left.trans h𝔮, fun _ _ h1 _ h3 =>
    (ca1.eq_of_le_of_quotientKrullDim hD h1 hk.le h3).symm⟩⟩

end PolarisedDeformation.th3
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

open Classical in
lemma sumBound {K : Fld} (fK : FiniteDimensional ℚ K) {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hs : ∀ P ∈ T, (l : Zb) ∈ P → Spl K P) (e : T → ℕ)
    (he : ∀ P, e P = a ^ 2 + if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) :
    ∑ P, e P ≤ a ^ 2 * T.card + Module.finrank ℚ (kp K) * (a * (a - 1) / 2) := by
  have h1 : ∑ P, e P = a ^ 2 * T.card +
      (∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P) * (a * (a - 1) / 2) := by
    rw [Finset.sum_congr rfl fun P _ => he P, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm T.card, Finset.sum_mul,
      Finset.sum_filter]
    congr 1
    exact Finset.sum_coe_sort T (fun P => if (l : Zb) ∈ P then PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) else 0)
  rw [h1]
  have := degSum fK hT hs
  gcongr

theorem core (hPA : GaloisPatchingTheorem) (hSY : MinimalTaylorWilesSystem) (hCI : C.CopIrr) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe)
    (hComp : ∀ (K : Fld) (P : Ideal Zb) (E : Cf l) (ρb : Rep a (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ I,
      PerfectRingCohomology.UniversalLiftingRingData K P E ρb R ρ → IsQuot (loc K P) R ρ (PadicHodge.D.S K K P (eta l a)) I →
      ∀ y ∈ V R I, IsGeometricallyIrreducibleSet R (Comp R I y))
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {R' : Rep a (Ol l)}
    {D : Set (Ideal Zb)} {P₃ : Ideal Zb} (hk : Known K ι π' R' D) (h3 : P₃ ∈ D)
    (h2 : Two D {P | Same (kp K) P₃ P}) (hB : Big K (red R')) {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T D)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P)) (hne : T.Nonempty)
    (R₀ : Rep a (Ol l)) (hdv : ∀ P ∈ D, DivAt False K P R₀ R') :
    (∀ P ∈ T, (l : Zb) ∈ P → PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)) ∧
    (R₀ ∈ Lifts (Gal K) (red R') → Pol (kp K) K (eps l) (gen R₀) →
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P R₀) →
      (∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P R₀ R') →
      ∃ π, Out ι π' π R₀ D ∅ {P | Same (kp K) P₃ P}) := by
  classical
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  have ha : 0 < a := by have := hk.one; omega
  have hsh : ∀ P, ∃ (k' : Fld) (X : GL (Fin a) (kl l)) (ψ : Fin a → G → (kl l)ˣ) (e : ℕ), P ∈ D →
      (K ≤ k' ∧ FiniteDimensional ℚ k' ∧ (∀ g ∈ loc K P, ∀ h ∈ loc k' P, g * h * g⁻¹ ∈ loc k' P) ∧
        (loc k' P).relIndex (loc K P) = a ∧ (∀ g ∈ loc k' P, cj X (red R') g = TensorProductLifting.dg ψ g) ∧
        (∀ i j, i ≠ j → ∃ g ∈ Ine P ⊓ Gal k', ψ i g ≠ ψ j g) ∧
        (∀ i j, ∃ g ∈ loc K P, (cj X (red R') g).val i j ≠ 0)) ∧ ¬ l ∣ e ∧
      ∀ g ∈ Ine P ⊓ Gal k', R₀ g ^ e = 1 ∧ R' g ^ e = 1 := by
    intro P
    by_cases hP : P ∈ D
    · obtain ⟨k', ⟨s1, s2, s3, s4, X, ψ, s5, s6, s7⟩, -, e, he, hi⟩ := hdv P hP
      exact ⟨k', X, ψ, e, fun _ => ⟨⟨s1, s2, s3, s4, s5, s6, s7⟩, he, hi⟩⟩
    · exact ⟨⊥, 1, fun _ _ => 1, 0, fun h => (hP h).elim⟩
  choose ks Xs ψs es hsh using hsh
  obtain ⟨E₀, f₀, hE₀⟩ := hSY l a K ι π' R' D P₃ T hk h3 h2 hC
  obtain ⟨E, le, fE, hres, hadq, lar, hX⟩ := resE hk hB hT hC hTm hne E₀ f₀ Xs
  obtain ⟨d, M₀, hsys, ⟨x₀, iso₀⟩, hout⟩ := hE₀ E le hres
  have lc : ∀ P : T, ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (J I : Ideal Rv.R) (e : ℕ),
      IsUniv E (loc K P.1) (red R') Rv ρv ∧
      Cuts (loc K P.1) (red R') Rv ρv (fun σ => (l : Zb) ∈ P.1 → TameTaylorWilesSystems.Box a (a - 1) K P.1 σ) J ∧
      Box Rv J I e ∧ quotientKrullDim Rv (I ⊔ lam Rv) ≤ e ∧
      e = a ^ 2 + (if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ∧
      ((l : Zb) ∈ P.1 → IsQuot (loc K P.1) Rv ρv (PadicHodge.D.S K K P.1 (eta l a)) I) ∧
      (∀ y ∈ V Rv I, IsGeometricallyIrreducibleSet Rv (Comp Rv I y)) ∧
      ((l : Zb) ∉ P.1 → I = ⊥ ∧ ∀ (e : ℕ), ¬ l ∣ e → ∀ y y' : Pt Rv,
        (∀ g ∈ Ine P.1 ⊓ Gal (ks P.1), (ρv g ^ e).val.map y = 1 ∧ (ρv g ^ e).val.map y' = 1) →
          y' ∈ Comp Rv ⊥ y) := by
    rintro ⟨P, hP⟩
    have ov := over_mono hres.ovr (loc_le (k := K) (P := P))
    by_cases hl : (l : Zb) ∈ P
    · obtain ⟨Rv, ρv, J, I, u, cu, bx, kd, q, gi⟩ :=
        localDeformation_at_ell hBR hBE hDL (hComp K P) fE fdK (hTm P hP).1 hl (lar P hP hl) ov
      exact ⟨Rv, ρv, J, I, _, u, cu, bx, kd, by simp [hl], fun _ => q, gi, fun h => (h hl).elim⟩
    · have hD : P ∈ D := (hTm P hP).2.resolve_right hl
      obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7⟩, -, -⟩ := hsh P hD
      obtain ⟨Rv, ρv, u, kd, gi, w⟩ :=
        exists_isUniv_dim_le_girr_component hRw fE fdK (hTm P hP).1 hl ov ha s1 s2 s3 s4 s5 s6 s7 (hX P hP)
      exact ⟨Rv, ρv, ⊥, ⊥, a ^ 2, u, fun _ _ _ _ _ _ => Set.mem_ofPred.2 bot_le, fun _ _ _ _ => Or.inl bot_le, kd,
        by simp [hl], fun h => (hl h).elim, fun y _ => gi y, fun _ => ⟨rfl, w⟩⟩
  choose Rv ρv J I e hu hcu hbx hkd he hq hgi hD using lc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hh, hmod, -, hpts, -⟩ := hPA l a E (kp K) K T (red R') Unit
    (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) d M₀ Rv ρv (fun _ => J) hres hadq hsys hu
    (fun _ P => hcu P)
  have hsum : g + ∑ P, e P ≤ h := by
    have := sumBound fdK hT (fun P hP hl => hres.split P hP) e he
    omega
  have SL := C.suppL1 hCI l E T Rv g R f x h d φ (ψ ()) J I e fE hcop (hmod ()).1 hsum (hmod ()).2
    hbx hkd
  have gR' : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R' :=
    ⟨⟨hk.att.1, fun _ _ => rfl⟩, hk.pol,
      fun P hP hO _ g hg => hk.unr P hP ((hC P hP).1 hO).1 ((hC P hP).1 hO).2 g hg⟩
  obtain ⟨y', py', ey'⟩ := hpts R' gR'
  have yV : y' ∈ V R (RingHom.ker (ψ ())) := (ey' ()).2 ⟨x₀, iso₀⟩
  have c1 := (SL y' yV).1
  have cl1 : ∀ P : T, (l : Zb) ∈ P.1 →
      PadicHodge.D.cris a l K P.1 R' ∧ PadicHodge.D.dR a l K P.1 R' (eta l a) := fun P hl =>
    let s := ((hq P hl).pts (y'.comp (f P)) R' (py' P)).1 (c1 P); ⟨s.2, s.1⟩
  refine ⟨fun P hP hl => cl1 ⟨P, hP⟩ hl, fun hL polarization_condition hunr hsim => ?_⟩
  have gR : GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) R₀ :=
    ⟨hL, polarization_condition, fun P hP hO _ g hg => hunr P hP ((hC P hP).1 hO).1 ((hC P hP).1 hO).2 g hg⟩
  obtain ⟨y, py, ey⟩ := hpts R₀ gR
  have yV' : y ∈ V R (RingHom.ker (ψ ())) := (SL y' yV).2 y fun P => ⟨hgi P _ (c1 P), by
    by_cases hl : (l : Zb) ∈ P.1
    · exact compL ⟨fdK, (hTm _ P.2).1, hl⟩ fE (hu P) (hq P hl)
        ⟨hL.1.mono loc_le, fun g hg => hL.2 g (loc_le hg)⟩
        ⟨hk.att.1.mono loc_le, fun _ _ => rfl⟩ (py P) (py' P) (cl1 P hl).1 (cl1 P hl).2
        (hsim P.1 P.2 hl)
    · obtain ⟨hI, w⟩ := hD P hl
      rw [hI]
      obtain ⟨⟨s1, -⟩, he', hi⟩ := hsh P.1 ((hTm _ P.2).2.resolve_right hl)
      exact mem_component_of_isPt w s1 he' (fun g hg => (hi g hg).1) (fun g hg => (hi g hg).2) (py P) (py' P)⟩
  obtain ⟨z, hz⟩ := (ey ()).1 yV'
  obtain ⟨π, o1, o2, o3, o4⟩ := hout z
  exact ⟨π, o1, o2.iso hL.1 hz.symm, o3, o4⟩

end th2
end PolarisedDeformation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace th2
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

lemma gl_lift (Xb : GL (Fin a) (kl l)) :
    ∃ X : GL (Fin a) (Ol l), Matrix.GeneralLinearGroup.map (residue (Ol l)) X = Xb := by
  choose m hm using fun z : kl l => residue_surjective (R := Ol l) z
  let M : Matrix (Fin a) (Fin a) (Ol l) := fun i j => m (Xb.val i j)
  have hM : (residue (Ol l)).mapMatrix M = Xb.val := by ext i j; exact hm _
  have u : IsUnit M.det := IsUnit.of_map (residue (Ol l)) _ (by
    rw [RingHom.map_det, hM]; exact (Matrix.isUnit_iff_isUnit_det _).1 Xb.isUnit)
  exact ⟨((Matrix.isUnit_iff_isUnit_det M).2 u).unit, Units.ext hM⟩

lemma trace_gen_conjRep (X : GL (Fin a) (Ol l)) (R : Rep a (Ol l)) (x : G) :
    (gen (cj X R) x).val.trace = (gen R x).val.trace := by
  simp only [gen, cj, map_mul, map_inv, Units.val_mul]
  rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem cl2 (hPA : GaloisPatchingTheorem) (hSY : MinimalTaylorWilesSystem) (hCI : C.CopIrr) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe)
    (hComp : ∀ (K : Fld) (P : Ideal Zb) (E : Cf l) (ρb : Rep a (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ I,
      PerfectRingCohomology.UniversalLiftingRingData K P E ρb R ρ → IsQuot (loc K P) R ρ (PadicHodge.D.S K K P (eta l a)) I →
      ∀ y ∈ V R I, IsGeometricallyIrreducibleSet R (Comp R I y))
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {R' : Rep a (Ol l)}
    {D : Set (Ideal Zb)} {P₃ : Ideal Zb} (hk : Known K ι π' R' D) (h3 : P₃ ∈ D)
    (h2 : Two D {P | Same (kp K) P₃ P}) (hB : Big K (red R')) {T : Finset (Ideal Zb)}
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T D)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P)) (R : Rep a (Ol l)) (hR : Tgt K R R' D)
    (hdv : ∀ P ∈ D, DivAt False K P R R') (hsim : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P R R') :
    ∃ π, Out ι π' π R D ∅ {P | Same (kp K) P₃ P} := by
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ((hC P₃ (hk.dv.max P₃ h3)).1 (by rw [h]; intro P' hP'; simp at hP')).1
    exact this h3
  obtain ⟨Xb, hXb⟩ := hR.iso
  obtain ⟨X, hX⟩ := gl_lift Xb
  have hL : cj X R ∈ Lifts (Gal K) (red R') := ⟨isRep_conjRep₂ hR.rep X, fun g hg => by
    rw [red_conjRep₂, hX, hXb g hg]; rfl⟩
  have polarization_condition : Pol (kp K) K (eps l) (gen (cj X R)) := fun s hs hsL g hg => by
    rw [trace_gen_conjRep, trace_gen_conjRep]; exact hR.pol s hs hsL g hg
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P (cj X R) :=
    fun P hP hD hl g hg => by simp [cj, hR.unr P hP hD hl g hg]
  have hdv' : ∀ P ∈ D, DivAt False K P (cj X R) R' := fun P hP => by
    obtain ⟨k', sh, hb, e, he, hi⟩ := hdv P hP
    exact ⟨k', sh, hb, e, he, fun g hg => ⟨by simp only [cj]; rw [conj_pow, (hi g hg).1]; group,
      (hi g hg).2⟩⟩
  have hsim' : ∀ P ∈ T, (l : Zb) ∈ P → simB PadicHodge.D a l K P (cj X R) R' := fun P hP hl =>
    BreuilKisin.deformationRing_hypotheses_holds.res fdK le_rfl ((iso_conjRep₂ X R).mono loc_le) (Iso.refl _ _) (hsim P hP hl)
  obtain ⟨π, o1, o2, o3, o4⟩ := (core hPA hSY hCI hRw hBR hBE hDL hComp hk h3 h2 hB hT hC hTm hne
    (cj X R) hdv').2 hL polarization_condition hunr hsim'
  exact ⟨π, o1, o2.iso hR.rep (iso_conjRep₂ X R).gen.symm, o3, o4⟩

theorem l1_of (hPA : GaloisPatchingTheorem) (hSY : MinimalTaylorWilesSystem) (hCI : C.CopIrr) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe)
    (hComp : ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) (P : Ideal Zb) (E : Cf l) (ρb : Rep a (kl l))
      (R : CompleteNoetherianLocalAlgebra E) ρ I, PerfectRingCohomology.UniversalLiftingRingData K P E ρb R ρ → IsQuot (loc K P) R ρ (PadicHodge.D.S K K P (eta l a)) I →
      ∀ y ∈ V R I, IsGeometricallyIrreducibleSet R (Comp R I y)) : L1 := by
  intro l a _ K _ ι π' R' D P₃ hk h3 h2 hB
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  refine ⟨fun hdv P hP hl => ?_, fun R hR hdv hsim => ?_⟩
  · obtain ⟨T, hsub, hT, hC, hTm⟩ := exists_representatives_cover_ell fdK hk.dv {P}
      (fun P' h => by rw [Finset.mem_singleton.1 h]; exact ⟨hP, Or.inr hl⟩)
      (fun P₁ h₁ P₂ h₂ _ => by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])
    have m := hsub (Finset.mem_singleton_self P)
    exact (core hPA hSY hCI hRw hBR hBE hDL (hComp l a) hk h3 h2 hB hT hC hTm ⟨P, m⟩ R' hdv).1 P m hl
  · obtain ⟨T, -, hT, hC, hTm⟩ := exists_representatives_cover_ell fdK hk.dv ∅ (by simp) (by simp)
    exact cl2 hPA hSY hCI hRw hBR hBE hDL (hComp l a) hk h3 h2 hB hT hC hTm R hR hdv
      fun P hP hl => hsim P (hTm P hP).1 hl

end th2
end PolarisedDeformation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace th2
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E : Cf l} {H : Subgroup G} {ρb : Rep n (kl l)}
  {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}

lemma girr_points_of_irreducible_lifts (A : Alg) (fE : FiniteDimensional ℚ_[l] E) (g : Good l H) (u : IsUniv E H ρb R ρ)
    {Z : Set (Rep n (Ol l))} (z1 : Z ⊆ Lifts H ρb) (z3 : Irred H ρb Z) (ne : Z.Nonempty) :
    IsGeometricallyIrreducibleSet R {x | ∃ σ ∈ Z, IsPt H ρ (x : R.R →+* Ql l) σ} := by
  have RI := regIff A l n E H ρb R ρ fE g u
  have key : ∀ σ ∈ Z, ∃ x : Pt R, IsPt H ρ (x : R.R →+* Ql l) σ := fun σ hσ =>
    let ⟨x, hx, _⟩ := RI.1 σ (z1 hσ); ⟨x, hx⟩
  obtain ⟨σ₀, h₀⟩ := ne
  obtain ⟨x₀, p₀⟩ := key σ₀ h₀
  refine ⟨⟨x₀, σ₀, h₀, p₀⟩, fun c d hcd => ?_⟩
  obtain ⟨f, hf, ef⟩ := RI.2.2 c
  obtain ⟨f', hf', ef'⟩ := RI.2.2 d
  rcases z3 f f' hf hf' (fun σ hσ => by
    obtain ⟨x, px⟩ := key σ hσ
    rw [ef x σ px, ef' x σ px]; exact hcd x ⟨σ, hσ, px⟩) with w | w
  · left; rintro x ⟨σ, hσ, px⟩; rw [← ef x σ px]; exact w σ hσ
  · right; rintro x ⟨σ, hσ, px⟩; rw [← ef' x σ px]; exact w σ hσ

lemma conn_of_geometricallyIrreducible (A : Alg) (fE : FiniteDimensional ℚ_[l] E) (g : Good l H)
    (u : IsUniv E H ρb R ρ) {S : Rep n (Ol l) → Prop} {I : Ideal R.R} (q : IsQuot H R ρ S I)
    {Z : Set (Pt R)} (zI : Z ⊆ V R I) (gz : IsGeometricallyIrreducibleSet R Z) {x y : Pt R} (hx : x ∈ Z) (hy : y ∈ Z)
    {σx σy : Rep n (Ol l)} (px : IsPt H ρ (x : R.R →+* Ql l) σx)
    (py : IsPt H ρ (y : R.R →+* Ql l) σy) : Conn H S σy σx := by
  have RI := regIff A l n E H ρb R ρ fE g u
  have pt : ∀ x : Pt R, ∃ σ, IsPt H ρ (x : R.R →+* Ql l) σ := fun x =>
    ((A.ptInt l E R x fE).2.2 n H ρb ρ u.1).1
  refine Conn.of (ρb := ρb) (Z := {σ | ∃ x ∈ Z, IsPt H ρ (x : R.R →+* Ql l) σ})
    (fun σ ⟨x, _, p⟩ => A.pt_lift fE u.1 p) (fun σ ⟨x, hx, p⟩ => (q.pts x σ p).1 (zI hx))
    (fun f f' hf hf' e => ?_) ⟨y, hy, py⟩ ⟨x, hx, px⟩
  obtain ⟨c, ec⟩ := RI.2.1 f hf
  obtain ⟨d, ed⟩ := RI.2.1 f' hf'
  rcases gz.2 c d (fun x hx => by
    obtain ⟨σ, p⟩ := pt x
    rw [← ec x σ p, ← ed x σ p]; exact e σ ⟨x, hx, p⟩) with w | w
  · left; rintro σ ⟨x, hx, p⟩; rw [ec x σ p]; exact w x hx
  · right; rintro σ ⟨x, hx, p⟩; rw [ed x σ p]; exact w x hx

theorem compIrr {K : Fld} {P : Ideal Zb} (t : At l K P) (fE : FiniteDimensional ℚ_[l] E)
    (u : IsUniv E (loc K P) ρb R ρ) {h : HodgeTateWeightFamily l} {I : Ideal R.R}
    (q : IsQuot (loc K P) R ρ (PadicHodge.D.S K K P h) I) : ∀ y ∈ V R I, IsGeometricallyIrreducibleSet R (Comp R I y) := by
  intro y hy
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have g := Q.good (l := l) t.1 t.2.1
  have pt : ∀ x : Pt R, ∃ σ, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ := fun x =>
    ((Q.a.ptInt l E R x fE).2.2 n _ ρb ρ u.1).1
  obtain ⟨σy, py⟩ := pt y
  have sy := (q.pts y σy py).1 hy
  have ly := Q.a.pt_lift fE u.1 py
  have tr : ∀ σ₁ σ₂ σ₃, Conn (loc K P) (PadicHodge.D.S K K P h) σ₁ σ₂ →
      Conn (loc K P) (PadicHodge.D.S K K P h) σ₂ σ₃ → Conn (loc K P) (PadicHodge.D.S K K P h) σ₁ σ₃ :=
    fun _ _ _ c c' => ((connEq Q.a Q.gl Q.lg Q.K) n l K K P h _ _ t le_rfl t.1 c).1 _ c'
  have hA : ∀ x ∈ Comp R I y, ∀ σ, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ →
      Conn (loc K P) (PadicHodge.D.S K K P h) σy σ := fun x hx σ p => by
    obtain ⟨Z, zI, gz, hy', hx⟩ := hx
    exact conn_of_geometricallyIrreducible Q.a fE g u q zI gz hx hy' p py
  have hB : ∀ σ, Conn (loc K P) (PadicHodge.D.S K K P h) σy σ → ∀ x : Pt R,
      IsPt (loc K P) ρ (x : R.R →+* Ql l) σ → x ∈ Comp R I y := fun σ c x p => by
    obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c
    refine ⟨{x | ∃ σ ∈ Z, IsPt (loc K P) ρ (x : R.R →+* Ql l) σ}, fun x hx => ?_,
      girr_points_of_irreducible_lifts Q.a fE g (u.congr fun g hg => (ly.2 g hg).symm) z1 z3 ⟨_, z4⟩, ⟨σy, z4, py⟩, ⟨σ, z5, p⟩⟩
    obtain ⟨σ, hσ, p⟩ := hx
    exact (q.pts x σ p).2 (z2 σ hσ)
  refine ⟨⟨y, hB σy (Conn.refl ly.1 sy) y py⟩, fun c d hcd => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨⟨x₁, h₁, n₁⟩, ⟨x₂, h₂, n₂⟩⟩ := hne
  obtain ⟨σ₁, p₁⟩ := pt x₁
  obtain ⟨σ₂, p₂⟩ := pt x₂
  have c₁ := hA x₁ h₁ σ₁ p₁
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := tr _ _ _ c₁.symm (hA x₂ h₂ σ₂ p₂)
  have RI := regIff Q.a l n E _ _ R ρ fE g (u.congr fun g hg => ((Q.a.pt_lift fE u.1 p₁).2 g hg).symm)
  obtain ⟨f, hf, ef⟩ := RI.2.2 c
  obtain ⟨f', hf', ef'⟩ := RI.2.2 d
  rcases z3 f f' hf hf' (fun σ hσ => by
    obtain ⟨x, px, -⟩ := RI.1 σ (z1 hσ)
    rw [ef x σ px, ef' x σ px]
    exact hcd x (hB σ (tr _ _ _ c₁ (Conn.of z1 z2 z3 z4 hσ)) x px)) with w | w
  · exact n₁ (by rw [← ef x₁ σ₁ p₁]; exact w σ₁ z4)
  · exact n₂ (by rw [← ef' x₂ σ₂ p₂]; exact w σ₂ z5)

theorem compDim {K : Fld} {P : Ideal Zb} (t : At l K P) (fE : FiniteDimensional ℚ_[l] E)
    (u : IsUniv E (loc K P) ρb R ρ) {h : HodgeTateWeightFamily l} {I : Ideal R.R}
    (q : IsQuot (loc K P) R ρ (PadicHodge.D.S K K P h) I) {N : ℕ}
    (hN : ∀ 𝔮 ∈ I.minimalPrimes, quotientKrullDim R 𝔮 = (N + 1 : ℕ)) :
    ∀ y ∈ V R I, IsGeometricallyIrreducibleSet R (Comp R I y) ∧ (N + 1 : ℕ) ≤ quotientKrullDim R (van R (Comp R I y)) := by
  intro y hy
  refine ⟨compIrr t fE u q y hy, ?_⟩
  have := RingHom.ker_isPrime y
  obtain ⟨𝔮, h𝔮, hle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ RingHom.ker y from hy)
  obtain ⟨W, hW, gW, yW, vW⟩ := ca1.gd fE h𝔮.1.1 (show y ∈ V R 𝔮 from hle)
  have sub : W ⊆ Comp R I y := fun x hx =>
    ⟨W, fun z hz => show I ≤ RingHom.ker z from h𝔮.1.2.trans (hW hz), gW, yW, hx⟩
  rw [← hN 𝔮 h𝔮]
  exact ca1.quotientKrullDim_antitone (le_trans (fun r hr => ca1.mem_van.2 fun x hx => ca1.mem_van.1 hr x (sub hx)) vW)

theorem dimComp (hDE : PerfectRingCohomology.T.DimEq) : ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (E : Cf l)
    (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (h : HodgeTateWeightFamily l) (I : Ideal R.R),
    PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ → IsQuot (loc k P) R ρ (PadicHodge.D.S k k P h) I →
    ∀ y ∈ V R I, IsGeometricallyIrreducibleSet R (Comp R I y) ∧ (PerfectRingCohomology.dm n k P h + 1 : ℕ) ≤ quotientKrullDim R (van R (Comp R I y)) :=
  fun n l _ k P E ρb R ρ h I s q =>
    compDim s.at' s.fd s.univ q (hDE n l k P E ρb R ρ h I s q)

end th2

theorem l1 (hPA : GaloisPatchingTheorem) (hSY : MinimalTaylorWilesSystem) (hCI : C.CopIrr) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) : L1 :=
  th2.l1_of hPA hSY hCI hRw hBR hBE hDL fun _ _ _ _ _ _ _ _ _ _ s q =>
    th2.compIrr s.at' s.fd s.univ q

def L1r : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π' : AutomorphicRepresentationsGL.Cusp K (Fin a)) (R' : Rep a (Ol l)) (D : Set (Ideal Zb)) (P₃ : Ideal Zb)
  (T₁ : Finset (Ideal Zb)), Known K ι π' R' D → P₃ ∈ D → Two D {P | Same (kp K) P₃ P} →
  Big K (red R') → GreenbergWilesCohomology.Reps (kp K) T₁ → (∀ P ∈ T₁, (l : Zb) ∈ P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp K) P' P) →
  ((∀ P ∈ D, DivAt False K P R' R') → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.cris a l K P R' ∧ PadicHodge.D.dR a l K P R' (eta l a)) ∧
  ∀ R, Tgt K R R' D → (∀ P ∈ D, DivAt False K P R R') → (∀ P ∈ T₁, simB PadicHodge.D a l K P R R') →
    ∃ π, Out ι π' π R D ∅ {P | Same (kp K) P₃ P}

theorem l1r (hPA : GaloisPatchingTheorem) (hSY : MinimalTaylorWilesSystem) (hCI : C.CopIrr) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists)
    (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) : L1r := by
  intro l a _ K _ ι π' R' D P₃ T₁ hk h3 h2 hB hR1 hl1 hc1
  refine ⟨(l1 hPA hSY hCI hRw hBR hBE hDL l a K ι π' R' D P₃ hk h3 h2 hB).1, fun R hR hdv hsim => ?_⟩
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  obtain ⟨T, hsub, hT, hC, hTm⟩ := th2.exists_representatives_cover_ell fdK hk.dv T₁
    (fun P hP => ⟨hR1.1 P hP, Or.inr (hl1 P hP)⟩) hR1.2
  exact th2.cl2 hPA hSY hCI hRw hBR hBE hDL
    (fun _ _ _ _ _ _ _ s q => th2.compIrr s.at' s.fd s.univ q) hk h3 h2 hB hT hC hTm R hR hdv
    fun P hP hl => by
      obtain ⟨P', hP', s⟩ := hc1 P (hTm P hP).1 hl
      rw [← hT.2 P' (hsub hP') P hP s]; exact hsim P' hP'

end PolarisedDeformation
end
