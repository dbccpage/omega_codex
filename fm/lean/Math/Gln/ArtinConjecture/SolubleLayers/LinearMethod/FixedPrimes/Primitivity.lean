import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ThetaDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Primitivity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
namespace ArtinSoluble.L.Fix
variable {p : ℕ} [Fact p.Prime] {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

theorem exists_residual {B : Base p} {K : LimitField p} [B.Over K.toSubgroup] (S : Lev K) {R : Type} [CommRing R] [IsDomain R]
    (x : (Fam.edge B K S.S).𝔸 Λ →+* R) (h : (Fam.edge B K S.S).𝕀 Λ ≤ RingHom.ker x) :
    ∃ y : 𝔸 B Λ S →+* R, (S.edge B).𝕀 Λ ≤ RingHom.ker y ∧ x = y.comp (Edge.map (isHom_ofCl B S) (.id Λ)) := by
  let x₀ := x.comp (algebraMap (Iwasawa Λ (Cl K.toSubgroup S.S)) _)
  have h0 {a} (ha : a ∈ (Fam.edge B K S.S).I Λ) : x₀ a = 0 := h (Ideal.mem_map_of_mem _ ha)
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (map_natCast x₀ p ▸ h0 (Edge.natCast_mem_I _ _))
  obtain ⟨f, hf⟩ : ∃ f : _ →+* R, ∀ a, f (Iwasawa.push Λ (Torus.ofCl K.toSubgroup S.S) a) = x₀ a := by
    refine ⟨_, (Iwasawa.push Λ (Torus.ofCl K.toSubgroup S.S)).toRingHom.liftOfSurjective_comp_apply
      (Iwasawa.push_surjective (p := p) Torus.ofCl_surjective) ⟨x₀, (Iwasawa.ker_push (p := p) _).trans_le (Ideal.span_le.2 ?_)⟩⟩
    rintro _ ⟨g, hg, rfl⟩
    have fin : IsOfFinOrder g := (Set.Finite.isClosed (IsFiniteZpModule.finite_torsion (p := p) (G := Cl K.toSubgroup S.S))).closure_subset
      ((QuotientGroup.eq_one_iff g).1 hg)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g ^ p ^ n = 1 := IsFiniteZpModule.exists_pow_eq_one fin
    refine eq_zero_of_pow_eq_zero (x := x₀ _) (n := p ^ n) ?_
    rw [map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, hn, map_one, map_one, one_pow, sub_self]
  have lift : (S.edge B).D ≤ (Fam.edge B K S.S).D.map (Torus.ofCl _ _).toMonoidHom := iSup₂_le fun w hw => by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨g, hg, rfl⟩), rfl⟩
  suffices k : (S.edge B).I Λ ≤ RingHom.ker f ∧ IsUnit (f ((S.edge B).T Λ)) from ⟨Bdry.lift ⊥ f (Ideal.map_le_iff_le_comap.2 k.1) k.2,
    Ideal.map_le_iff_le_comap.2 fun a ha => (Bdry.lift_algebraMap ..).trans (k.1 ha),
    Bdry.hom_ext ⊥ (fun _ => h0) fun a => by simpa [x₀] using (hf a).symm⟩
  refine ⟨Edge.I_le _ (fun a ha => ?_) fun d m e => ?_, ?_⟩
  · simpa using (hf _).trans (h0 (Edge.algebraMap_mem_I _ ha))
  · obtain ⟨d, hd, rfl⟩ := lift m
    simpa using (hf _).trans (h0 (Edge.of_sub_one_mem_I Λ _ hd (((isHom_ofCl B S).ker d hd).1 e)))
  · obtain ⟨d, hd, e : Torus.ofCl _ _ d = _⟩ := lift (S.edge B).γ_mem
    have : IsUnit (x₀ (Iwasawa.of Λ d - 1)) :=
      (Edge.isUnit_of_sub_mem _ hd (mt ((isHom_ofCl B S).ker d hd).2 (e ▸ (S.edge B).ℓ_γ)) (by simp)).map x
    simpa [← hf, e, Edge.T] using this

theorem through_of_prim {D : Setting p} {V : Fam.Values D.B D.basic} {Y : Fam.Forms D.B D.basic D.K Λ} (h : Fam.Prim D V Y) (b t) :
    Through D.toR fun S => Edge.map (isHom_ofCl D.B S) (.id Λ) (V.Θ Y (Fam.br D b) S.S t) := fun 𝓛 h𝓛 dis => by
  have g : D.IsGoodModulus D.pR := D.isGoodModulus_basePlaces
  obtain ⟨T, hT, sub, dis, good, k⟩ := h _ 𝓛 g.toIsLevel subset_rfl h𝓛 dis
  obtain ⟨𝔫, _, le, nm, mem⟩ := k b t
  obtain ⟨y, ker, hy⟩ := exists_residual ⟨T, hT.1⟩ (Ideal.Quotient.mk 𝔫) (le.trans Ideal.mk_ker.ge)
  have e (a) : a ∈ 𝔫 ↔ y (Edge.map (isHom_ofCl D.B ⟨T, hT.1⟩) (.id Λ) a) = 0 := by rw [← Ideal.Quotient.eq_zero_iff_mem, hy]; rfl
  refine ⟨⟨T, hT.1⟩, ⟨⟨hT.1, g.R_subset.trans sub⟩, fun w hw n => (em _).elim (g.good w · n) fun k => (good w ⟨hw, k⟩).1,
    fun w hw n => (em _).elim (g.deep w · n) fun k => (good w ⟨hw, k⟩).2⟩, dis, _, RingHom.ker_isPrime y, ker, fun w hw g hg => ?_, mt (e _).2 nm⟩
  have := (e _).1 (mem w g (.inl ⟨hw, hg⟩))
  rw [map_sub, map_one, Edge.coe_univ, Edge.map_algebraMap, Iwasawa.mapCoeff_of, Iwasawa.push_of] at this
  exact this

end ArtinSoluble.L.Fix
