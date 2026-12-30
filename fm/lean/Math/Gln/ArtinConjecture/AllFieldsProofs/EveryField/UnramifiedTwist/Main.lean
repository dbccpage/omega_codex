import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UnramifiedTwist.LocalCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction.TwistAux
open ArtinSoluble ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [hp : Fact p.Prime]

theorem twist_main (hp2 : p ≠ 2) {H : LimitField p} (fxH : IsFixedField H.toSubgroup) (hC : TotallyComplex H.toSubgroup)
    {S : Set (Place p)} (hS : ArtinSoluble.IsLevel H.toSubgroup S)
    {A : Type} [AddCommGroup A] [Finite A] (tor : ∀ t : A, p • t = 0)
    {u : 𝔾 p → A} {K₁ : Subgroup (𝔾 p)} (oK₁ : IsOpen (K₁ : Set (𝔾 p))) (K₁H : K₁ ≤ H.toSubgroup)
    (kerK₁ : ∀ g ∈ H, toAbsoluteGalois p g = 1 → g ∈ K₁) (uK : ∀ a ∈ H, ∀ k ∈ K₁, u (a * k) = u a)
    (unr : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (a * j) = u a + u j - u 1)
    (unrL : ∀ w ∉ S, w.IsFixed → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u (j * a) = u j + u a - u 1)
    (X : Finset ℕ) :
    ∃ (u' : 𝔾 p → A) (Q : Finset ℕ) (K₂ : Subgroup (𝔾 p)), p ∉ Q ∧ Disjoint Q X ∧ IsOpen (K₂ : Set (𝔾 p)) ∧
      K₂ ≤ H.toSubgroup ∧ (∀ g ∈ H, toAbsoluteGalois p g = 1 → g ∈ K₂) ∧ (∀ a ∈ H, ∀ k ∈ K₂, u' (a * k) = u' a) ∧
      (∀ a ∈ H, ∀ b ∈ H, u' a + u' b - u' (a * b) = u a + u b - u (a * b)) ∧
      ∀ w ∉ S, w.IsFixed → w ∉ above p Q → ∀ a ∈ H, ∀ j ∈ w.I ⊓ H.toSubgroup, u' (a * j) = u' a := by
  classical
  obtain ⟨M, oM, eM⟩ := R.Setting.Aux.exists_comap fxH
  obtain ⟨k, fd, rfl⟩ := GQ.exists_field oM
  have : NumberField k := { to_finiteDimensional := fd }
  have memH : ∀ g, toAbsoluteGalois p g ∈ CharactersWithLocalConditions.Gal k ↔ g ∈ H.toSubgroup := SetLike.ext_iff.1 eM
  obtain ⟨M₁, oM₁, eM₁⟩ := R.Setting.Aux.exists_comap (U := (⟨K₁, oK₁⟩ : OpenSubgroup (𝔾 p)))
    (fun g hg => kerK₁ g (fxH g hg) hg)
  have memK₁ : ∀ g, toAbsoluteGalois p g ∈ M₁ ↔ g ∈ K₁ := SetLike.ext_iff.1 eM₁
  have le := fun w => loc_ext unr unrL tor oK₁ uK w
  choose e U eadd eU ej using le
  letI : Module (ZMod p) A := AddCommGroup.zmodModule tor
  haveI : Module.Finite (ZMod p) A := Module.Finite.of_finite (R := ZMod p) (M := A)
  let b := @Module.finBasis (ZMod p) A _ _ (AddCommGroup.zmodModule tor) inferInstance inferInstance inferInstance
  obtain ⟨T, hTA, hTs, hTc⟩ := AutomorphyLiftingStatement.reps fd (fun P => P.IsMaximal ∧ ¬ AutomorphyLiftingStatement.Off X P) X (fun P h => h)
  have memD : ∀ (Q : Ideal CharactersWithLocalConditions.Zb) (hQ : Q.IsMaximal) (x : GQ), x ∈ AutomorphyLiftingStatement.loc k Q →
      ofAbsGaloisRat p x ∈ (Place.ofQ p ⟨Q, hQ⟩).D ⊓ H.toSubgroup := fun Q hQ x hx =>
    ⟨Place.ofAbsGaloisRat_mem_D_ofQ.2 (by rw [QPlace.D_eq]; exact hx.1), (memH _).1 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hx.2)⟩
  let ψ : Fin (Module.finrank (ZMod p) A) → (Q : Ideal CharactersWithLocalConditions.Zb) → AutomorphyLiftingStatement.loc k Q →* Multiplicative (ZMod p) := fun i Q =>
    if hQ : Q.IsMaximal then MonoidHom.mk'
      (fun g => Multiplicative.ofAdd (b.repr (e (Place.ofQ p ⟨Q, hQ⟩) (ofAbsGaloisRat p g)) i))
      (fun g g' => by
        simp only [Subgroup.coe_mul, map_mul]
        rw [eadd _ _ (memD Q hQ _ g.2) _ (memD Q hQ _ g'.2), map_add, Finsupp.add_apply, ofAdd_add])
    else 1
  have top : ∀ Q : Ideal CharactersWithLocalConditions.Zb, ∃ N₀ : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N₀ ∧
      ∀ (i : Fin (Module.finrank (ZMod p) A)) (g : AutomorphyLiftingStatement.loc k Q), ↑g ∈ CharactersWithLocalConditions.Gal N₀ → ψ i Q g = 1 := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · let v : QPlace := ⟨Q, hQ⟩
      let B := (toAbsoluteGalois p) '' (((Place.ofQ p v).D : Set (𝔾 p)) ∩ ((U (Place.ofQ p v)).toSubgroup : Set (𝔾 p))ᶜ)
      have Bc : IsClosed B := (((Place.isClosed_D _).inter
        (U (Place.ofQ p v)).isOpen'.isClosed_compl).isCompact.image (map_continuous (toAbsoluteGalois p))).isClosed
      have B1 : (1 : GQ) ∉ B := by
        rintro ⟨d, ⟨hd, hdU⟩, h1⟩
        have := (Place.bijOn_ofQ (p := p) v).1.injOn hd (Place.ofQ p v).D.one_mem (by rw [h1, map_one])
        exact hdU (this ▸ (U (Place.ofQ p v)).toSubgroup.one_mem)
      obtain ⟨N₀, fN₀, hN₀⟩ := (krullTopology_mem_nhds_one_iff ℚ ArtinSoluble.Qb Bᶜ).1 (Bc.isOpen_compl.mem_nhds B1)
      refine ⟨N₀, fN₀, fun i g hg => ?_⟩
      have hm := memD Q hQ _ g.2
      have hU' : ofAbsGaloisRat p ↑g ∈ (U (Place.ofQ p v)).toSubgroup := by
        by_contra hn
        exact hN₀ hg ⟨ofAbsGaloisRat p ↑g, ⟨hm.1, hn⟩, toAbsGaloisRat_ofAbsGaloisRat _⟩
      simp only [ψ, dif_pos hQ, MonoidHom.mk'_apply]
      rw [eU _ _ hm hU', map_zero, Finsupp.zero_apply, ofAdd_zero]
    · exact ⟨⊥, inferInstance, fun i g _ => by simp [ψ, dif_neg hQ]⟩
  choose M₀ fM₀ hM₀ using top
  have hT : PolarisedDeformation.GreenbergWilesCohomology.Reps k T := ⟨fun P hP => (hTA P hP).1, hTs⟩
  have gw := fun i : Fin (Module.finrank (ZMod p) A) =>
    PolarisedDeformation.hg.grunwald_character_trivial_at_real_places k hp.out T hT (ψ i) M₀ fM₀ (fun Q _ g hg => hM₀ Q i g hg)
  choose ξ Nf fdN hN _ hξ using gw
  let Ψ : GQ → A := fun x => if hx : x ∈ CharactersWithLocalConditions.Gal k then
    ∑ i, (Multiplicative.toAdd (ξ i ⟨x, hx⟩)) • b i else 0
  have Ψmul : ∀ x ∈ CharactersWithLocalConditions.Gal k, ∀ y ∈ CharactersWithLocalConditions.Gal k, Ψ (x * y) = Ψ x + Ψ y := by
    intro x hx y hy
    simp only [Ψ, dif_pos hx, dif_pos hy, dif_pos (Subgroup.mul_mem _ hx hy)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : CharactersWithLocalConditions.Gal k) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, toAdd_mul,
      add_smul]
  have Ψone : Ψ 1 = 0 := by
    have := Ψmul 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at this
    calc Ψ 1 = Ψ 1 + Ψ 1 - Ψ 1 := by abel
      _ = 0 := by rw [← this, sub_self]
  have Ψzero : ∀ x ∈ CharactersWithLocalConditions.Gal k, (∀ i, x ∈ CharactersWithLocalConditions.Gal (Nf i)) → Ψ x = 0 := by
    intro x hx h
    simp only [Ψ, dif_pos hx]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hN i ⟨x, hx⟩ (h i), toAdd_one, zero_smul]
  have Ψloc : ∀ Q ∈ T, ∀ (hQ : Q.IsMaximal) (x : GQ) (hx : x ∈ AutomorphyLiftingStatement.loc k Q),
      Ψ x = e (Place.ofQ p ⟨Q, hQ⟩) (ofAbsGaloisRat p x) := by
    intro Q hQT hQ x hx
    have hxk : x ∈ CharactersWithLocalConditions.Gal k := hx.2
    simp only [Ψ, dif_pos hxk]
    conv_rhs => rw [← b.sum_repr (e (Place.ofQ p ⟨Q, hQ⟩) (ofAbsGaloisRat p x))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hξ i Q hQT ⟨x, hx⟩
    simp only [ψ, dif_pos hQ, MonoidHom.mk'_apply] at this
    rw [this, toAdd_ofAdd]
  let O : Subgroup GQ := M₁ ⊓ ⨅ i, CharactersWithLocalConditions.Gal (Nf i)
  have oO : IsOpen (O : Set GQ) := by
    simp only [O, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact oM₁.inter (isOpen_iInter_of_finite fun i => by
      haveI := fdN i; exact IntermediateField.fixingSubgroup_isOpen (Nf i))
  obtain ⟨B₀, hB₀⟩ := QPlace.exists_ram_bound oO
  refine ⟨fun g => u g - Ψ (toAbsoluteGalois p g), (Finset.range (B₀ + 1)).filter (fun l => l ∉ X ∧ l ≠ p),
    O.comap (toAbsoluteGalois p).toMonoidHom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [Finset.disjoint_left]; intro l hl; exact (Finset.mem_filter.1 hl).2.1
  · exact oO.preimage (map_continuous (toAbsoluteGalois p))
  · intro g hg; exact K₁H ((memK₁ g).1 hg.1)
  · intro g _ h1; show toAbsoluteGalois p g ∈ O; rw [h1]; exact O.one_mem
  · intro a ha k hk
    have hk₁ : k ∈ K₁ := (memK₁ k).1 hk.1
    show u (a * k) - Ψ (toAbsoluteGalois p (a * k)) = u a - Ψ (toAbsoluteGalois p a)
    rw [uK a ha k hk₁, map_mul, Ψmul _ ((memH a).2 ha) _ ((memH k).2 (K₁H hk₁)),
      Ψzero _ ((memH k).2 (K₁H hk₁)) (fun i => Subgroup.mem_iInf.1 hk.2 i), add_zero]
  · intro a ha b' hb
    show (u a - Ψ (toAbsoluteGalois p a)) + (u b' - Ψ (toAbsoluteGalois p b')) - (u (a * b') - Ψ (toAbsoluteGalois p (a * b'))) = u a + u b' - u (a * b')
    rw [map_mul, Ψmul _ ((memH a).2 ha) _ ((memH b').2 hb)]; abel
  · intro w hw fw hwQ a ha j hj
    suffices key : Ψ (toAbsoluteGalois p j) = u j - u 1 by
      show u (a * j) - Ψ (toAbsoluteGalois p (a * j)) = u a - Ψ (toAbsoluteGalois p a)
      rw [unr w hw fw a ha j hj, map_mul, Ψmul _ ((memH a).2 ha) _ ((memH j).2 hj.2), key]; abel
    obtain ⟨v, hvc, ⟨g, hg1, hwg⟩, -, hI, -⟩ := fw.exists_qPlace
    have hjv : toAbsoluteGalois p j ∈ v.I := hI.mapsTo hj.1
    by_cases hX : v.char ∈ X
    · have hA : v.ideal.IsMaximal ∧ ¬ AutomorphyLiftingStatement.Off X v.ideal :=
        ⟨v.isMaximal, fun h => h v.char hX (QPlace.char_prime v) (QPlace.char_mem v)⟩
      obtain ⟨Q', hQ'T, h, hh, hvh⟩ := hTc v.ideal hA
      have hQ' := (hTA Q' hQ'T).1
      have hv : v = h • (⟨Q', hQ'⟩ : QPlace) := QPlace.ext hvh
      have hw' : w = (g * ofAbsGaloisRat p h) • Place.ofQ p ⟨Q', hQ'⟩ := by
        rw [hwg, hv, ← Place.ofAbsGaloisRat_smul_ofQ, mul_smul]
      have h'H : g * ofAbsGaloisRat p h ∈ H.toSubgroup := (memH _).1 (by rw [map_mul, hg1, one_mul, toAbsGaloisRat_ofAbsGaloisRat]; exact hh)
      have w'S : Place.ofQ p ⟨Q', hQ'⟩ ∉ S := fun h₀ =>
        hw (hw' ▸ hS.toIsPrimeSet.stable _ h'H _ h₀)
      have fw' : (Place.ofQ p ⟨Q', hQ'⟩).IsFixed := ⟨(⟨Q', hQ'⟩ : QPlace).char, Place.char_ofSeq _⟩
      have hj'I : (g * ofAbsGaloisRat p h)⁻¹ * j * (g * ofAbsGaloisRat p h) ∈ (Place.ofQ p ⟨Q', hQ'⟩).I := by
        have h2 : j ∈ ((g * ofAbsGaloisRat p h) • Place.ofQ p ⟨Q', hQ'⟩).I := hw' ▸ hj.1
        exact Place.mem_I_smul.1 h2
      have hj'H : (g * ofAbsGaloisRat p h)⁻¹ * j * (g * ofAbsGaloisRat p h) ∈ H.toSubgroup :=
        H.toSubgroup.mul_mem (H.toSubgroup.mul_mem (H.toSubgroup.inv_mem h'H) hj.2) h'H
      have uj : u ((g * ofAbsGaloisRat p h)⁻¹ * j * (g * ofAbsGaloisRat p h)) = u j := by
        have := u_conj unr unrL hw fw w'S fw' (H.toSubgroup.inv_mem h'H) hj (by rw [inv_inv]; exact ⟨hj'I, hj'H⟩)
        rwa [inv_inv] at this
      have hj'loc : toAbsoluteGalois p ((g * ofAbsGaloisRat p h)⁻¹ * j * (g * ofAbsGaloisRat p h)) ∈ AutomorphyLiftingStatement.loc k Q' := by
        refine ⟨?_, (memH _).2 hj'H⟩
        have := QPlace.I_le_D _ ((Place.bijOn_ofQ (p := p) (⟨Q', hQ'⟩ : QPlace)).2.mapsTo hj'I)
        rw [QPlace.D_eq] at this
        exact this
      have e1 : Ψ (toAbsoluteGalois p ((g * ofAbsGaloisRat p h)⁻¹ * j * (g * ofAbsGaloisRat p h))) = Ψ (toAbsoluteGalois p j) := by
        have hx := (memH _).2 h'H
        have hy := (memH _).2 hj.2
        have hxi := (CharactersWithLocalConditions.Gal k).inv_mem hx
        rw [map_mul, map_mul, map_inv, Ψmul _ ((CharactersWithLocalConditions.Gal k).mul_mem hxi hy) _ hx, Ψmul _ hxi _ hy]
        have := Ψmul _ hxi _ hx
        rw [inv_mul_cancel, Ψone] at this
        calc Ψ (toAbsoluteGalois p (g * ofAbsGaloisRat p h))⁻¹ + Ψ (toAbsoluteGalois p j) + Ψ (toAbsoluteGalois p (g * ofAbsGaloisRat p h))
            = (Ψ (toAbsoluteGalois p (g * ofAbsGaloisRat p h))⁻¹ + Ψ (toAbsoluteGalois p (g * ofAbsGaloisRat p h))) + Ψ (toAbsoluteGalois p j) := by abel
          _ = Ψ (toAbsoluteGalois p j) := by rw [← this, zero_add]
      rw [← e1, Ψloc Q' hQ'T hQ' _ hj'loc, Place.ofAbsGaloisRat_toGQ_of_mem_decomposition ((Place.ofQ p ⟨Q', hQ'⟩).I_le_D hj'I),
        ej _ w'S fw' _ ⟨hj'I, hj'H⟩, uj]
    · have hℓp : v.char ≠ p := fun h₀ => hw (hS.pPlaces_subset (show w.char = ↑p by rw [hvc, h₀]; rfl))
      have hB : B₀ < v.char := by
        by_contra hle
        push Not at hle
        exact hwQ ⟨v.char, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hX, hℓp⟩, hvc⟩
      have hO := hB₀ v hB hjv
      have hjK : j ∈ K₁ := (memK₁ j).1 hO.1
      have u1 : u j = u 1 := by simpa using uK 1 H.one_mem j hjK
      rw [Ψzero _ ((memH j).2 hj.2) (fun i => Subgroup.mem_iInf.1 hO.2 i), u1, sub_self]

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction.TwistAux
