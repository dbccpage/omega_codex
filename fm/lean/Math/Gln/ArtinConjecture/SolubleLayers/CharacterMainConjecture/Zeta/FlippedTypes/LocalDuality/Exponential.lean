import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.TateDuality
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
noncomputable section
namespace ArtinSoluble.C.FamDual
open IsLocalRing LocalPair
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [Algebra ℤ_[p] Λ]

lemma exists_place (o : IsOpen (H : Set (Γ p))) : ∃ (K : LimitField p) (w : Place p) (e : LG K w ≃ₜ* H), w ∈ pPlaces p ∧
    ∀ g : LG K w, eps p g = cyclotomicCharacter (Qp p) p (e g).1.toRingEquiv := by
  obtain ⟨w, j, hw, c, b, he⟩ : ∃ (w : Place p) (j : w.D →* Γ p), w ∈ pPlaces p ∧ Continuous j ∧ Function.Bijective j ∧
      ∀ g : w.D, eps p g = cyclotomicCharacter (Qp p) p (j g).toRingEquiv := by
    obtain ⟨v, e, hv, he⟩ := LocEuler.exists_decomp p
    let t : (Place.ofQ p v).D →* v.D := ((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun g => (Place.bijOn_ofQ v).1.1 g.2
    exact ⟨_, e.symm.toMulEquiv.toMonoidHom.comp t, (Place.char_ofSeq fun _ => v).trans (by rw [hv]; rfl),
      e.symm.continuous.comp (((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _), e.symm.bijective.comp (Place.bijOn_ofQ v).1.bijective,
      fun g => Eq.trans (by rw [e.apply_symm_apply]; rfl) (he (e.symm (t g)))⟩
  obtain ⟨V, hV, eV⟩ := o.preimage c
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV (eV.ge (H.comap j).one_mem)
  obtain ⟨K, hK⟩ : ∃ K : LimitField p, ∀ g : w.D, g.1 ∈ K ↔ j g ∈ H := by
    refine ⟨⟨(H.comap j).map w.D.subtype ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩, fun g => ⟨fun h => ?_, fun h => Subgroup.mem_sup_left ⟨g, h, rfl⟩⟩⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 h
    rw [eq_inv_mul_of_mul_eq e] at hn
    exact ((H.comap j).mul_mem_cancel_left (inv_mem ha)).1 (eV.le (hN hn))
  let t : LG K w →* H := (j.comp (Subgroup.inclusion inf_le_left)).codRestrict _ fun g => (hK _).1 g.2.2
  let e := MulEquiv.ofBijective t ⟨fun x y h => Subgroup.inclusion_injective inf_le_left (b.1 (congrArg Subtype.val h)), fun ⟨x, h⟩ => by
    obtain ⟨g, rfl⟩ := b.2 x; exact ⟨⟨g, g.2, (hK g).2 h⟩, rfl⟩⟩
  have ce : Continuous e.toEquiv := (c.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  exact ⟨K, w, ⟨e, ce, ce.continuous_symm_of_equiv_compact_to_t2⟩, hw, fun g => he ⟨g, g.2.1⟩⟩

instance : CA.IsCNL ℤ_[p] := {}
instance : D.BoundaryPointRing.IsInt p ℤ_[p] := ⟨(algebraMap ℚ_[p] (Qp p)).injective.comp Subtype.val_injective, ⊥, inferInstance, Set.ext fun _ =>
  ⟨by rintro ⟨a, rfl⟩; exact ⟨⟨a, rfl⟩, (norm_algebraMap' (Qp p) a.1).trans_le a.2⟩,
    by rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨⟨a, (norm_algebraMap' (Qp p) a).ge.trans h⟩, rfl⟩⟩⟩

variable (H Λ) in
def cyc : H →* Λ := (algebraMap ℤ_[p] Λ).toMonoidHom.comp ((Units.coeHom _).comp
  ((cyclotomicCharacter (Qp p) p).comp ((MulSemiringAction.toRingAut (Γ p) (Qp p)).comp H.subtype)))
lemma cyc_apply (g) : cyc H Λ g = algebraMap ℤ_[p] Λ (cyclotomicCharacter (Qp p) p g.1.toRingEquiv) := rfl
def dag (χ : H →* Λ) : H →* Λ := ⟨⟨fun g => cyc H Λ g * χ g⁻¹, by simp⟩, fun a b => by simp; ring⟩
lemma dagger_apply (χ : H →* Λ) (g) : dag χ g = cyc H Λ g * χ g⁻¹ := rfl
lemma mul_dagger_eq_cyclotomic (χ : H →* Λ) (g) : χ g * dag χ g = cyc H Λ g := by rw [dagger_apply, mul_left_comm, ← map_mul]; simp

set_option maxHeartbeats 600000 in
theorem exists_exp (z : P.Roots p) (odd : p ≠ 2) (o : IsOpen (H : Set (Γ p))) [Finite (ResidueField Λ)] [Nonempty (Λ →ₐ[ℤ_[p]] ℤ_[p])]
    (hp : (p : Λ) ∈ maximalIdeal Λ) (χ : H →* Λ) (cont : IsCont Λ χ) (one : ∀ g, residue Λ (χ g) = 1) (one' : ∀ g, residue Λ (cyc H Λ g) = 1) (a b : H) :
    ∃ (n : ℕ) (E E' : Fin n → H → Λ) (u : Γ p → ℤ_[p]ˣ), (∀ l, IsContinuousCocycle₂ χ (E l)) ∧ (∀ l, IsContinuousCocycle₂ (dag χ) (E' l)) ∧
      ∀ (f : Λ →ₐ[ℤ_[p]] Qp p) (μ : Γ p → (Qp p)ˣ), P.IsChar H μ → (∀ g : H, μ g = f (χ g)) → f ((χ a - 1) * (χ b - cyc H Λ b)) ≠ 0 →
        ∀ s c Ω, IsExpAt z H (epsL / μ) s c Ω → c ∈ P.Z1 H (P.ofChar (epsL / μ)) → ∀ g, f (dag χ g) = 1 →
          ∑ l, expStar z μ s (f ∘ Function.extend Subtype.val (E l) 0) * (f (E' l g) : ℂ_[p]) =
            (algebraMap ℤ_[p] (Qp p) (u s) * (f ((χ a - 1) * (χ b - cyc H Λ b)) * c g) : Qp p) / Ω := by
  obtain ⟨K, w, e, hw, he⟩ := exists_place o
  have : CompactSpace H := e.toHomeomorph.compactSpace
  have hε (g : LG K w) : epsA Λ (g : 𝔾 p) = χ (e g) * dag χ (e g) := by rw [mul_dagger_eq_cyclotomic, epsA_eq_map_eps hp (algebraMap _ _), he]; rfl
  have cont' : IsCont Λ (dag χ) := IsCont.mul (((isCont_epsA hp).comp (map_continuous e.symm)).congr fun g => by rw [hε, mul_dagger_eq_cyclotomic, e.apply_symm_apply])
    (cont.comp continuous_inv)
  have d1 (g) : residue Λ (dag χ g) = 1 := by simp [dagger_apply, one, one']
  have pr (χ : H →* Λ) (c : IsCont Λ χ) (one : ∀ g, residue Λ (χ g) = 1) (g x) :
      ∃ (R : DemushkinPresentation (Fin (H.index + 2)) χ) (t : _), R.r ⬝ᵥ t = x * (χ g - cyc H Λ g) ∧ ∀ i, residue Λ (R.r i) = 0 := by
    have m (g) : χ g - cyc H Λ g ∈ maximalIdeal Λ := by rw [← residue_eq_zero_iff, map_sub, one, one', sub_self]
    obtain ⟨y, r, u, h1, h2, h3⟩ := Demushkin.exists_pres (ε := cyc H Λ) (LocEuler.euler_char hp o χ fun j => by simpa using isCont_self_iff.1 c j 1) m
    obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mul_mem_left _ x (h2.ge (Ideal.subset_span ⟨g, rfl⟩)))
    exact ⟨⟨y, r, u, h1, fun M _ _ k => h3 M fun v a h => k.imp fun n k => k _ (Ideal.pow_mem_pow (by rwa [ringJacobson_eq_maximalIdeal]) n) v⟩,
      t, (dotProduct_comm ..).trans ht, fun i => (residue_eq_zero_iff _).2 (Ideal.span_le.2 (Set.range_subset_iff.2 m) (h2.le (Ideal.subset_span ⟨i, rfl⟩)))⟩
  obtain ⟨R, t, ht, -⟩ := pr χ cont one b 1
  obtain ⟨R', t', ht', r0⟩ := pr _ cont' d1 a⁻¹ (cyc H Λ a)
  obtain ⟨E', cE, hE⟩ := exists_dual e hp hε R R' one d1 r0 cont' t t'
  rw [show R.r ⬝ᵥ t * R'.r ⬝ᵥ t' = (χ a - 1) * (χ b - cyc H Λ b) by
    rw [ht, ht', dagger_apply, inv_inv]; linear_combination (χ a - 1) * (χ b - cyc H Λ b) * map_mul_eq_one (cyc H Λ) (mul_inv_cancel a)] at hE
  choose u hu using pair_exp z odd o hw e fun g => by rw [he]; rfl
  refine ⟨_, R.proj t, E', u, R.cc_proj t, cE, fun f μ ch hμ ne s c Ω ex mem g g1 => ?_⟩
  have fin : Module.Finite ℤ_[p] f.range := by
    obtain ⟨n, t, -, h⟩ := D.BoundaryPointRing.pt_gen f
    exact (Module.Finite.iff_fg (N := f.range.toSubmodule)).2 ((Submodule.fg_span (Set.finite_range t)).of_le (by
      rintro _ ⟨a, rfl⟩; exact (Submodule.mem_span_range_iff_exists_fun _).2 (h a)))
  obtain ⟨_, hf⟩ : ∃ _ : Algebra Λ (Qp p), ∀ x, algebraMap Λ (Qp p) x = f x := ⟨f.toAlgebra, fun _ => rfl⟩
  have : IsScalarTower ℤ_[p] Λ (Qp p) := .of_algebraMap_eq (by simp [hf])
  have cP (l) : IsContinuousCocycle₂ χ fun g => algebraMap Λ (Qp p) (R.proj t l g) := (R.cc_proj t l).map (Algebra.linearMap Λ (Qp p))
  have cc : IsContinuousCocycle₂ (dag χ) fun g : H => c g := ⟨fun a b => (mem.1 a a.2 b b.2).trans (by
      have : (epsL a.1 / μ a).1 = f (dag χ a) := by
        rw [Units.val_div_eq_div_val, div_eq_iff (μ a).ne_zero, hμ, mul_comm, ← map_mul, mul_dagger_eq_cyclotomic, cyc_apply, f.commutes]; rfl
      rw [Algebra.smul_def, hf, ← this]; rfl),
    (P.isCont_cocycle (fun g : H => P.ofChar (epsL / μ) g) (c := fun g : H => c g) (fun a b => mem.1 a a.2 b b.2) fun φ => (mem.2 φ).restrict).extend (by
      simpa [ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span] using hp)⟩
  rw [← hf, ← Algebra.smul_def _ (c g), ← hE (Qp p) ⟨b, fun h => ne ?_⟩ _ cc g ((hf _).trans g1), Finset.mul_sum, PadicComplex.coe_eq, map_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun l _ => ?_
    have v (g : H) : (f ∘ Function.extend Subtype.val (R.proj t l) 0) g = algebraMap Λ _ (R.proj t l g) := by
      rw [hf, Function.comp, Subtype.val_injective.extend_apply]
    generalize f ∘ Function.extend Subtype.val (R.proj t l) 0 = h at v
    rw [← hu s μ c Ω ch ex h ⟨fun a ha b hb => ?_, fun φ => continuousOn_iff_continuous_restrict.2 (P.continuous_dual
      (((cP l).cont.congr fun g => (v g).symm).restrict_padic f fun r z x => by rw [Algebra.smul_def, hf, z, zero_mul]) φ)⟩]
    · rw [← inv_padic (by rwa [show IsScalarTower.toAlgHom ℤ_[p] Λ (Qp p) = f from AlgHom.ext hf]) ((exists_matrix e hp hε R R').choose_spec _ _ _ cc (cP l)).1, ← pair_eq]
      simp only [v, Algebra.smul_def, hf, PadicComplex.coe_eq, map_mul]; ring
    lift a to H using ha
    lift b to H using hb
    rw [← H.coe_mul, v, (cP l).mul, ← v, ← v, Algebra.smul_def, hf, ← hμ]; rfl
  rw [hf, map_mul, mul_eq_zero_iff_left ne, map_sub, sub_eq_zero] at h
  simp [← mul_dagger_eq_cyclotomic χ b, h]
end ArtinSoluble.C.FamDual
