import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.StrongMultiplicityOne
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)

section
variable {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] {h : K ≤ K'}

theorem norm_ne (u : K'ˣ) : (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
    Algebra.norm K (u : K')) ≠ 0 := by
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : Module.Free K K' := Module.Free.of_divisionRing K K'
  by_cases hf : Module.Finite K K'
  · exact Algebra.norm_ne_zero_iff.2 u.ne_zero
  · rw [Algebra.norm_eq_one_of_not_module_finite hf]; exact one_ne_zero

theorem heckeCharacter_comp_norm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) {N : (RamanujanSelberg.Ad K')ˣ →* (RamanujanSelberg.Ad K)ˣ} (hN : Continuous N)
    (hp : ∀ (u : K'ˣ) (a : Kˣ), (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
      (a : K) = Algebra.norm K (u : K')) →
      N (Units.map (algebraMap K' (RamanujanSelberg.Ad K')).toMonoidHom u) = Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom a) :
    IsUnitaryHeckeCharacter₆ (c.comp N) := by
  refine ⟨hk.1.comp hN, fun u => ?_⟩
  rw [MonoidHom.comp_apply, hp u (Units.mk0 _ (norm_ne (h := h) u)) rfl]
  exact hk.2 _

theorem sat_pull {N : (RamanujanSelberg.Ad K')ˣ →* (RamanujanSelberg.Ad K)ˣ}
    (hex : ∀ (v : RamanujanSelberg.Pl K) (v' : RamanujanSelberg.Pl K'), ArtinGalois.Fam.PlaceLiesAbove v' v → ∃ e : LocalCorrespondence.Ext (lf v) (lf v'), ArtinGalois.Fam.EOv h e)
    (hloc : ∀ (v : RamanujanSelberg.Pl K) (v' : RamanujanSelberg.Pl K') (e : LocalCorrespondence.Ext (lf v) (lf v')), ArtinGalois.Fam.EOv h e →
      (∀ (b : (v'.adicCompletion K')ˣ) (a : (v.adicCompletion K)ˣ), (a : v.adicCompletion K) = e.nm b →
        N (uF v' b) = uF v a) ∧
      ∀ f : ℕ, Ideal.absNorm v'.asIdeal = Ideal.absNorm v.asIdeal ^ f → ∀ (b : v'.adicCompletion K') (m : ℤ),
        Valued.v b = WithZero.exp m → Valued.v (e.nm b) = WithZero.exp ((f : ℤ) * m))
    {c : (RamanujanSelberg.Ad K)ˣ →* Circle} {χ : RamanujanSelberg.G K 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (hc : Cen χ c)
    {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} {f : ℕ} {a : Multiset ℂ} (hO : ArtinGalois.Fam.LiesOverWithResidueDegree w' w f) (hs : RamanujanSelberg.Sat w χ a) :
    RamanujanSelberg.Sat w' (toG (c.comp N)) (a.map (· ^ f)) := by
  obtain ⟨e, he⟩ := hex w w' hO.1
  obtain ⟨hl1, hl2⟩ := hloc w w' e he
  obtain ⟨α, rfl⟩ := Multiset.card_eq_one.1 hs.1
  have hu : ∀ k : (w.adicCompletionIntegers K)ˣ,
      c (uF w (Units.map ((w.adicCompletionIntegers K).subtype : _ →* _) k)) = 1 :=
    fun k => cen_unit hc hχ.ne w hs.2.1 k
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.HeckeCharacterApproximation₂.unifEx w
  have hα : (c (uF w ϖ) : ℂ) = α := by simpa using cen_unif hc hχ.ne hs ϖ hϖ
  have himg : ∀ (b : (w'.adicCompletion K')ˣ) (m : ℤ), Valued.v (b : w'.adicCompletion K') = WithZero.exp m →
      (c.comp N) (uF w' b) = c (uF w ϖ) ^ (-((f : ℤ) * m)) := by
    intro b m hb
    have hv := hl2 f hO.2 b m hb
    have hne : e.nm (b : w'.adicCompletion K') ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
    rw [MonoidHom.comp_apply, hl1 b (Units.mk0 _ hne) rfl]
    exact char_val (c.comp (localIdeleHom w)) (fun k => hu k) hϖ _ _ hv
  rw [Multiset.map_singleton]
  refine satake_characterForm (α ^ f) (fun k => ?_) (fun ϖ' hϖ' => ?_)
  · have := himg (Units.map ((w'.adicCompletionIntegers K').subtype : _ →* _) k) 0
      (by rw [val_intUnit]; exact WithZero.exp_zero.symm)
    exact this.trans (by simp)
  · rw [himg ϖ' (-1) hϖ', ← hα]
    simp [mul_neg]
end
end ArtinGaloisProofs.F8B_hk2
