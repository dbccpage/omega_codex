import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstruction.SquareZeroExtensions
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.ObstructionCocycle
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] {J : Ideal A} {δ : Qb} {F : Fld}

lemma chi_stab {g u : G} (hu : u δ = δ) : chi δ (g * u) = chi δ g := by simp [chi, hu]

lemma galois_delta_eq_or_eq_neg {s : Qb} (ok : Ok δ s F) (g : G) : g δ = δ ∨ g δ = -δ := by
  obtain ⟨d, hd, e⟩ := ok.im
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow, e]; simp

lemma delta_ne {s : Qb} (ok : Ok δ s F) : δ ≠ -δ := by
  obtain ⟨d, hd, e⟩ := ok.im
  intro h
  have h2 : δ = 0 := by linear_combination h / 2
  rw [h2] at e
  simp at e
  linarith

lemma chi_mul {s : Qb} (ok : Ok δ s F) (g h : G) : chi δ (g * h) = chi δ g * chi δ h := by
  have ne := delta_ne ok
  rcases galois_delta_eq_or_eq_neg ok g with a | a <;> rcases galois_delta_eq_or_eq_neg ok h with b | b <;>
    simp [chi, a, b, ne.symm]

lemma delta_fd {s : Qb} (ok : Ok δ s F) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({δ} : Set Qb)) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic δ).isIntegral

lemma mem_gal {N : Fld} {g : G} : g ∈ Gal N ↔ ∀ x ∈ N, g x = x := IntermediateField.mem_fixingSubgroup_iff _ _

lemma gal_anti {M N : Fld} (h : M ≤ N) : Gal N ≤ Gal M := fun g hg => mem_gal.2 fun x hx => mem_gal.1 hg x (h hx)

lemma mem_of_fix {M : Fld} {a : Qb} (h : ∀ g ∈ Gal M, g a = a) : a ∈ M := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup M]
  exact fun g => h g g.2

lemma push_hom {ρ : Rep n A} (f : A →+* B) (hρ : IsTwistedGroupHom (chi δ) (Gal F) ρ) {g u : G} (hg : g ∈ Gal F) (hu : u ∈ Gal F) :
    mp f (ρ (g * u)) = mp f (ρ g) * th (chi δ g) (mp f (ρ u)) := by
  rw [hρ g hg u hu, map_mul, th_mp]

lemma twistedHom_map_one₂ {H : Subgroup G} {ρ : Rep n A} (hρ : IsTwistedGroupHom (chi δ) H ρ) : ρ 1 = 1 := by
  have h := hρ 1 (one_mem _) 1 (one_mem _)
  rw [one_mul, show chi δ (1 : G) = 1 by simp [chi], th, if_pos rfl] at h
  exact left_eq_mul.1 h

lemma level {s : Qb} (ok : Ok δ s F) (S : Ideal Zb → Prop) {ρ : Rep n A} (hρ : IsTwistedGroupHom (chi δ) (Gal F) ρ)
    (hu : UnrOff δ F S ρ) (f : A →+* B) (hc : ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, g ∈ Gal F → mp f (ρ g) = 1) :
    ∃ N : Fld, Lev F S N ∧ ∀ u : G, u ∈ Gal N → u ∈ Gal F ∧ u δ = δ ∧ mp f (ρ u) = 1 := by
  let K : Subgroup G :=
    { carrier := {g | g ∈ Gal F ∧ g δ = δ ∧ mp f (ρ g) = 1}
      one_mem' := ⟨one_mem _, rfl, by rw [twistedHom_map_one₂ hρ, map_one]⟩
      mul_mem' := by
        rintro a b ⟨ha, da, ea⟩ ⟨hb, db, eb⟩
        exact ⟨mul_mem ha hb, by simp [da, db], by rw [push_hom f hρ ha hb, ea, eb, th_one, one_mul]⟩
      inv_mem' := by
        rintro a ⟨ha, da, ea⟩
        refine ⟨inv_mem ha, ?_, ?_⟩
        · conv_lhs => rw [← da]
          simp [← AlgEquiv.mul_apply]
        · have := push_hom f hρ ha (inv_mem ha)
          rw [mul_inv_cancel, twistedHom_map_one₂ hρ, map_one, ea, one_mul, show chi δ a = 1 by simp [chi, da], th, if_pos rfl] at this
          exact this.symm }
  have fdF : FiniteDimensional ℚ F := ok.tr.1
  have fdd := delta_fd ok
  obtain ⟨U, hU, hU'⟩ := hc
  have hK : IsOpen (K : Set G) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    have n1 : ((Gal F : Subgroup G) : Set G) ∈ 𝓝 (1 : G) :=
      (IntermediateField.fixingSubgroup_isOpen F).mem_nhds (one_mem _)
    have n2 : ((Gal (IntermediateField.adjoin ℚ {δ}) : Subgroup G) : Set G) ∈ 𝓝 (1 : G) :=
      (IntermediateField.fixingSubgroup_isOpen _).mem_nhds (one_mem _)
    refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hU n1) n2) ?_
    rintro g ⟨⟨g1, g2⟩, g3⟩
    exact ⟨g2, mem_gal.1 g3 δ (IntermediateField.mem_adjoin_simple_self ℚ δ), hU' g g1 g2⟩
  let N : Fld := IntermediateField.fixedField K
  have e : Gal N = K := InfiniteGalois.fixingSubgroup_fixedField ⟨K, K.isClosed_of_isOpen hK⟩
  have fN : FiniteDimensional ℚ N := (InfiniteGalois.isOpen_iff_finite N).1 (by
    change IsOpen ((Gal N : Subgroup G) : Set G); rwa [e])
  have le : F ≤ N := fun x hx => mem_of_fix fun g hg => mem_gal.1 (e.le hg).1 x hx
  refine ⟨N, ⟨fN, ⟨le, ?_⟩, ?_⟩, fun u hu => e.le hu⟩
  · intro g hg h hh
    rw [e] at hh ⊢
    obtain ⟨h1, h2, h3⟩ := hh
    refine ⟨mul_mem (mul_mem hg h1) (inv_mem hg), ?_, ?_⟩
    · rcases galois_delta_eq_or_eq_neg ok g⁻¹ with a | a
      · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, a, h2]
        conv_lhs => rw [← a]
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, a, map_neg, h2, ← a]
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    · rw [push_hom f hρ (mul_mem hg h1) (inv_mem hg), push_hom f hρ hg h1, h3, th_one, mul_one, chi_stab h2,
        ← push_hom f hρ hg (inv_mem hg), mul_inv_cancel, twistedHom_map_one₂ hρ, map_one]
  · intro P hP hS g hg
    obtain ⟨r, d⟩ := hu P hP hS g hg
    rw [e]
    exact ⟨hg.2, d, by rw [r, map_one]⟩

lemma cont_factor {H : Subgroup G} (hJ : J ≤ Ring.jacobson A) {ρ : Rep n (A ⧸ J)}
    (hc : Cont H (Ring.jacobson (A ⧸ J)) ρ) (k : ℕ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, g ∈ H →
      mp (Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ Ring.jacobson A ^ k)) (ρ g) = 1 := by
  obtain ⟨U, hU, h⟩ := hc k
  refine ⟨U, hU, fun g g1 g2 => ?_⟩
  have le : Ring.jacobson (A ⧸ J) ^ k ≤
      RingHom.ker (Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ Ring.jacobson A ^ k)) := by
    rw [show Ring.jacobson (A ⧸ J) = Ideal.map (Ideal.Quotient.mk J) (Ring.jacobson A) from
      (Ring.jacobson_quotient_of_le hJ).trans (Ideal.map_eq_submodule_map _ _).symm, ← Ideal.map_pow,
      Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_sup_right ha
  ext i j
  have := RingHom.mem_ker.1 (le (h g g1 g2 i j))
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  simpa [Matrix.one_apply, apply_ite] using this

lemma exists_pow (hn : IsNoetherianRing A) (hl : IsLocalRing A) (hf : Finite J) :
    ∃ k : ℕ, J ⊓ Ring.jacobson A ^ k = ⊥ := by
  have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ring.jacobson A)
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top)
  have ex : ∀ x : J, ∃ k, (x : A) ∈ Ring.jacobson A ^ k → x = 0 := by
    intro x
    by_contra hne
    push Not at hne
    have : (x : A) ∈ (⨅ k, Ring.jacobson A ^ k) := by
      simp only [Submodule.mem_iInf]; exact fun k => (hne k).1
    rw [hb] at this
    exact (hne 0).2 (Subtype.ext (by simpa using this))
  choose k hk using ex
  have := Fintype.ofFinite J
  refine ⟨Finset.univ.sup k, eq_bot_iff.2 fun x hx => ?_⟩
  have := hk ⟨x, hx.1⟩ (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ _)) hx.2)
  simpa using congrArg Subtype.val this

end ArtinGaloisProofs.ObstructionCocycle

namespace ArtinGalois.DeformationLinkStatements
open ArtinGaloisProofs.ObstructionCocycle
theorem obstructionCocycleExists_holds₂ : ObstructionCocycleExists := by
  intro p _ δ s F A _ J hp ok hA hf hJJ S ρ hlift hunr
  have _ := hA.noeth
  have _ := hA.loc
  have hJ : J ≤ Ring.jacobson A := fun x hx => by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := Ideal.eq_top_of_isUnit_mem _ hx hu
    have h2 := hJJ
    rw [h1, Ideal.mul_top] at h2
    exact top_ne_bot h2
  obtain ⟨k₀, hk⟩ := exists_pow hA.noeth hA.loc hf
  set I := Ring.jacobson A ^ k₀ with hI
  let σ : Rep p A := fun g => lg I hJJ (ρ g)
  let D : G → G → GL (Fin p) A := fun g h => σ g * th (chi δ g) (σ h) * (σ (g * h))⁻¹
  let c : G → G → Matrix (Fin p) (Fin p) J := fun g h => cof J (D g h)
  have σJ : ∀ g, mp (Ideal.Quotient.mk J) (σ g) = ρ g := fun g => map_mk_generalLinearSection I hJJ _
  have DJ : ∀ g ∈ Gal F, ∀ h ∈ Gal F, mp (Ideal.Quotient.mk J) (D g h) = 1 := by
    intro g hg h hh
    simp only [D, map_mul, map_inv, th_mp, σJ]
    rw [hlift.hom g hg h hh, mul_inv_cancel]
  have defc : ∀ g ∈ Gal F, ∀ h ∈ Gal F, σ g * th (chi δ g) (σ h) = W hJJ (c g h) * σ (g * h) := by
    intro g hg h hh
    rw [cof_spec hJJ (DJ g hg h hh)]
    simp only [D, inv_mul_cancel_right]
  have lev : ∀ j, k₀ ≤ j → ∃ N, Lev F S N ∧ ∀ u : G, u ∈ Gal N → u ∈ Gal F ∧ u δ = δ ∧ ∀ g ∈ Gal F,
      mp (Ideal.Quotient.mk (Ring.jacobson A ^ j)) (σ (g * u)) = mp (Ideal.Quotient.mk _) (σ g) := by
    intro j hj
    obtain ⟨N, hN, h⟩ := level ok S hlift.hom hunr _ (cont_factor hJ hlift.cont j)
    refine ⟨N, hN, fun u hu => ⟨(h u hu).1, (h u hu).2.1, fun g hg => ?_⟩⟩
    refine mp_mk_lg_eq_of_factor_eq I hJJ hk (Ideal.pow_le_pow_right hj) ?_
    rw [push_hom _ hlift.hom hg (h u hu).1, (h u hu).2.2, th_one, mul_one]
  have hov : Over (Gal F) J σ ρ := fun g _ => σJ g
  have sec : Sec F S σ := by
    refine ⟨?_, fun j => ?_⟩
    · show lg I hJJ (ρ 1) = 1
      rw [twistedHom_map_one₂ hlift.hom, generalLinearSection_one]
    · obtain ⟨N, hN, h⟩ := lev (max j k₀) (le_max_right _ _)
      refine ⟨N, hN, fun g hg u hu => ?_⟩
      have := (mp_iff _ _ _).1 ((h u hu.2).2.2 g hg)
      exact (mp_iff _ _ _).2 fun a b => Ideal.pow_le_pow_right (le_max_left _ _) (this a b)
  have defect : Defect δ F J σ c := fun g hg h hh => congrArg Units.val (defc g hg h hh)
  have z2 : Z2 (Gal F) (adM δ σ) c := by
    intro g hg h hh k hk'
    apply W_inj hJJ
    apply mul_right_cancel (b := σ (g * h * k))
    have hhk := mul_mem hh hk'
    have hgh := mul_mem hg hh
    calc W hJJ (adM δ σ g (c h k) + c g (h * k)) * σ (g * h * k)
        = W hJJ (adM δ σ g (c h k)) * (σ g * th (chi δ g) (σ (h * k))) := by
          rw [defc g hg _ hhk, ← W_mul, mul_assoc, mul_assoc]
      _ = σ g * th (chi δ g) (σ h * th (chi δ h) (σ k)) := by
          rw [defc h hh k hk', th_mul, ← conj_W]; group
      _ = (σ g * th (chi δ g) (σ h)) * th (chi δ (g * h)) (σ k) := by
          rw [th_mul, th_th, chi_mul ok, mul_assoc]
      _ = W hJJ (c g h) * (σ (g * h) * th (chi δ (g * h)) (σ k)) := by rw [defc g hg h hh, mul_assoc]
      _ = W hJJ (c (g * h) k + c g h) * σ (g * h * k) := by
          rw [defc _ hgh k hk', ← mul_assoc, W_mul, add_comm]
  obtain ⟨N₀, hN₀, h₀⟩ := lev k₀ le_rfl
  have fac : FactorsThroughGalQuotientTwo (Gal F) N₀ c := by
    intro g hg h hh u hu u' hu'
    have hu2 := h₀ u hu.2
    have hu'2 := h₀ u' hu'.2
    have hw : h⁻¹ * u * h * u' ∈ Gal N₀ := by
      refine mul_mem ?_ hu'.2
      simpa using hN₀.2.1.2 h⁻¹ (inv_mem hh) u hu.2
    have e : g * u * (h * u') = g * h * (h⁻¹ * u * h * u') := by group
    have hgu : g * u ∈ Gal F := mul_mem hg hu.1
    have hhu : h * u' ∈ Gal F := mul_mem hh hu'.1
    refine congrArg (cof J) (eq_of_both hk ((DJ _ hgu _ hhu).trans (DJ g hg h hh).symm) ?_)
    simp only [D, map_mul, map_inv, th_mp]
    rw [hu2.2.2 g hg, hu'2.2.2 h hh, chi_stab hu2.2.1, e, (h₀ _ hw).2.2 _ (mul_mem hg hh)]
  refine ⟨σ, c, hov, sec, defect, ⟨z2, N₀, hN₀, fac⟩, ?_⟩
  intro H hH σ' hloc hover
  let w : G → Matrix (Fin p) (Fin p) J := fun g => cof J (σ' g * (σ g)⁻¹)
  have wJ : ∀ g ∈ H, mp (Ideal.Quotient.mk J) (σ' g * (σ g)⁻¹) = 1 := by
    intro g hg
    rw [map_mul, map_inv, σJ, show mp (Ideal.Quotient.mk J) (σ' g) = ρ g from hover g hg, mul_inv_cancel]
  have hw : ∀ g ∈ H, σ' g = W hJJ (w g) * σ g := by
    intro g hg
    rw [cof_spec hJJ (wJ g hg), inv_mul_cancel_right]
  refine ⟨fun g => -w g, ?_, ?_⟩
  · obtain ⟨U, hU, hU'⟩ := hloc.2 k₀
    obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
    have := hN₀.1
    refine ⟨L ⊔ N₀, inferInstance, fun g hg u hu => ?_⟩
    have huN := h₀ u (gal_anti le_sup_right hu.2)
    have huU : u ∈ U := hLU (gal_anti le_sup_left hu.2)
    have s1 : mp (Ideal.Quotient.mk I) (σ' u) = 1 := by
      rw [← map_one (mp (n := p) (Ideal.Quotient.mk I)), mp_iff]
      intro i j
      simpa using hU' u huU hu.1 i j
    show -w (g * u) = -w g
    refine congrArg Neg.neg (congrArg (cof J) (eq_of_both hk ((wJ _ (mul_mem hg hu.1)).trans (wJ g hg).symm) ?_))
    simp only [map_mul, map_inv]
    rw [huN.2.2 g (hH hg), hloc.1 g hg u hu.1, map_mul, th_mp, s1, th_one, mul_one]
  · intro g hg h hh
    have key : w (g * h) = w g + adM δ σ g (w h) + c g h := by
      apply W_inj hJJ
      apply mul_right_cancel (b := σ (g * h))
      rw [← hw _ (mul_mem hg hh), hloc.1 g hg h hh, hw g hg, hw h hh, th_mul, ← W_mul, ← W_mul,
        ← conj_W, mul_assoc _ (W hJJ (c g h)), ← defc g (hH hg) h (hH hh)]
      group
    simp only [d1, adjointAction_neg, key]
    abel

end ArtinGalois.DeformationLinkStatements
