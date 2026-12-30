import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.QuadraticCharacters
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint
section lin
variable {p : ℕ} [hp : Fact p.Prime] {X : Type} [AddCommGroup X] [Module (ZMod p) X] [Finite X]

def mat (f : X →+ X) : Matrix (Fin (Module.finrank (ZMod p) X)) (Fin (Module.finrank (ZMod p) X)) (ZMod p) :=
  LinearMap.toMatrix' ((Module.finBasis (ZMod p) X).equivFun.toLinearMap ∘ₗ f.toZModLinearMap p ∘ₗ
    (Module.finBasis (ZMod p) X).equivFun.symm.toLinearMap)

abbrev zmodCoordinates : X ≃ₗ[ZMod p] (Fin (Module.finrank (ZMod p) X) → ZMod p) := (Module.finBasis (ZMod p) X).equivFun

lemma mat_mulVec (f : X →+ X) (x : X) : mat (p := p) f *ᵥ zmodCoordinates x = zmodCoordinates (f x) := by
  rw [mat, LinearMap.toMatrix'_mulVec]; simp

lemma mat_comp (f g : X →+ X) : mat (p := p) (f.comp g) = mat f * mat g := by
  rw [mat, mat, mat, ← LinearMap.toMatrix'_comp]; congr 1; ext v; simp

lemma mat_id : mat (p := p) (AddMonoidHom.id X) = 1 := by
  rw [mat, ← LinearMap.toMatrix'_id]; congr 1; ext v i; simp [Pi.single_apply, eq_comm]

variable (a : G → X →+ X)

omit [Finite X] in
lemma smul_a (g : G) (h : ZMod p) (x : X) : a g (h • x) = h • a g x :=
  ((a g).toZModLinearMap p).map_smul h x

structure Act (p : ℕ) [Fact p.Prime] (a : G → X →+ X) (F : Fld) : Prop where
  fd : FiniteDimensional ℚ F
  mul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)
  cont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ Gal F1 ⊓ Gal F, ∀ x, a h x = x
  fin : ∃ s : Finset (X →+ X), s.card < p ∧ ∀ g ∈ Gal F, a g ∈ s

lemma hyps {F : Fld} (h : Act p a F) :
    (∀ g ∈ Gal F, ∀ g' ∈ Gal F, mat (p := p) (a (g * g')) = mat (a g) * mat (a g')) ∧
    (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ g ∈ Gal F1 ⊓ Gal F, mat (p := p) (a g) = 1) ∧
    Nat.Coprime (Nat.card ((fun g => mat (p := p) (a g)) '' (Gal F : Set G))) p := by
  refine ⟨fun g hg g' hg' => ?_, ?_, ?_⟩
  · rw [← mat_comp]; congr 1; ext x; exact h.mul g hg g' hg' x
  · obtain ⟨F1, f1, h1⟩ := h.cont
    exact ⟨F1, f1, fun g hg => by rw [← mat_id]; congr 1; ext x; exact h1 g hg x⟩
  · obtain ⟨s, hs, hs'⟩ := h.fin
    have sub : (fun g => mat (p := p) (a g)) '' (Gal F : Set G) ⊆ (fun f => mat (p := p) f) '' (s : Set (X →+ X)) := by
      rintro _ ⟨g, hg, rfl⟩; exact ⟨a g, hs' g hg, rfl⟩
    have le : Nat.card ((fun g => mat (p := p) (a g)) '' (Gal F : Set G)) ≤ s.card := by
      rw [Nat.card_coe_set_eq]
      calc _ ≤ ((fun f => mat (p := p) f) '' (s : Set (X →+ X))).ncard :=
            Set.ncard_le_ncard sub ((s.finite_toSet).image _)
        _ ≤ (s : Set (X →+ X)).ncard := Set.ncard_image_le s.finite_toSet
        _ = s.card := Set.ncard_coe_finset s
    have pos : 0 < Nat.card ((fun g => mat (p := p) (a g)) '' (Gal F : Set G)) := by
      have : Finite ((fun g => mat (p := p) (a g)) '' (Gal F : Set G)) :=
        ((s.finite_toSet).image _).subset sub
      exact Nat.card_pos_iff.2 ⟨⟨_, ⟨1, one_mem _, rfl⟩⟩, this⟩
    exact (Nat.coprime_of_lt_prime pos.ne' (by omega) hp.out).symm


lemma coord_injective₂ {x y : X} (h : zmodCoordinates (p := p) x = zmodCoordinates y) : x = y := (zmodCoordinates (p := p)).injective h

lemma glob_cob (hL : LemmaB1_1) {F : Fld} (h : Act p a F) (c : G → G → X) (hz : Z2 (Gal F) (fun g => a g) c)
    (hN : ∃ N : Fld, FiniteDimensional ℚ N ∧ FactorsThroughGalQuotientTwo (Gal F) N c)
    (hloc : ∀ v : PlaceOfAlgebraicClosure, (∀ P, v = .inl P → P.IsMaximal) → B2 (DecompositionGroupAt₂ F v) (fun g => a g) c) :
    ∃ z, IsLocallyConstantOnSubgroup (Gal F) z ∧ ∀ g ∈ Gal F, ∀ g' ∈ Gal F, c g g' = d1 (fun g => a g) z g g' := by
  obtain ⟨hm, hc, hcp⟩ := hyps a h
  obtain ⟨N, fN, hN⟩ := hN
  have := (hL F h.fd p hp.out _ (fun g => mat (p := p) (a g)) hm hc hcp).2 (fun g g' => zmodCoordinates (c g g'))
    ⟨fun x hx y hy w hw => by
      simp only [mat_mulVec, ← map_sub, ← map_add]
      rw [show a x (c y w) - c (x * y) w + c x (y * w) - c x y = (a x (c y w) + c x (y * w)) - (c (x * y) w + c x y)
        by abel, hz x hx y hy w hw, sub_self, map_zero],
     ⟨N ⊔ F, fd_sup fN h.fd, fun x hx y hy u hu u' hu' => by
      have hu := (mem_Gal_sup (k := N) (k' := F)).1 (show u ∈ Gal (N ⊔ F) from hu)
      have hu' := (mem_Gal_sup (k := N) (k' := F)).1 (show u' ∈ Gal (N ⊔ F) from hu')
      exact congrArg zmodCoordinates (hN x hx y hy u ⟨hu.2, hu.1⟩ u' ⟨hu'.2, hu'.1⟩)⟩⟩
    (fun v hv => by
      obtain ⟨y, ⟨N', fN', hy⟩, hyz⟩ := hloc v hv
      exact ⟨fun g => zmodCoordinates (y g), ⟨N', fN', fun x hx u hu => congrArg zmodCoordinates (hy x hx u hu)⟩, fun x hx x' hx' => by
        dsimp only; rw [hyz x hx x' hx', d1, mat_mulVec, map_add, map_sub]⟩)
  obtain ⟨y, ⟨F1, f1, hy⟩, hyz⟩ := this
  refine ⟨fun g => zmodCoordinates.symm (y g), ⟨F1, f1, fun x hx u hu => by simp only [hy x hx u hu]⟩, fun x hx x' hx' => ?_⟩
  apply coord_injective₂ (p := p)
  have := hyz x hx x' hx'
  dsimp only at this
  rw [this, d1, map_add, map_sub, ← mat_mulVec]; simp only [LinearEquiv.apply_symm_apply]

lemma exists_global_cocycle_of_local_cocycles (hL : LemmaB1_1) {F : Fld} (h : Act p a F) (Z : Finset (Ideal Zb)) (hZ : ∀ P ∈ Z, P.IsMaximal)
    (hZi : ∀ P ∈ Z, ∀ P' ∈ Z, LieOverSamePlace F P P' → P = P') (cv : Ideal Zb → G → X)
    (hcv : ∀ P ∈ Z, Z1 (loc F P) (fun g => a g) (cv P) ∧ IsLocallyConstantOnSubgroup (loc F P) (cv P)) :
    ∃ w, Z1 (Gal F) (fun g => a g) w ∧ IsLocallyConstantOnSubgroup (Gal F) w ∧
      ∀ P ∈ Z, ∃ m, ∀ g ∈ loc F P, w g - cv P g = a g m - m := by
  obtain ⟨hm, hc, hcp⟩ := hyps a h
  let cv' : PlaceOfAlgebraicClosure → G → Fin (Module.finrank (ZMod p) X) → ZMod p :=
    fun v => Sum.elim (fun P g => zmodCoordinates (cv P g)) (fun _ _ => 0) v
  have := (hL F h.fd p hp.out _ (fun g => mat (p := p) (a g)) hm hc hcp).1 (Z.map Function.Embedding.inl) cv'
    (fun v hv P e => by
      obtain ⟨P', hP', rfl⟩ := Finset.mem_map.1 hv
      simp only [Function.Embedding.inl_apply, Sum.inl.injEq] at e
      exact e ▸ hZ P' hP')
    (fun v hv v' hv' hs => by
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hv
      obtain ⟨P', hP', rfl⟩ := Finset.mem_map.1 hv'
      simp only [Function.Embedding.inl_apply] at hs ⊢
      rw [hZi P hP P' hP' hs])
    (fun v hv => by
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hv
      obtain ⟨h1, N, fN, h2⟩ := hcv P hP
      exact ⟨fun x hx y hy => by
        simp only [cv', Function.Embedding.inl_apply, Sum.elim_inl]
        rw [h1 x hx y hy, map_add, mat_mulVec], N, fN, fun x hx u hu => by
        simp only [cv', Function.Embedding.inl_apply, Sum.elim_inl]
        rw [h2 x hx u hu]⟩)
  obtain ⟨c, ⟨h1, F1, f1, h2⟩, h3⟩ := this
  refine ⟨fun g => zmodCoordinates.symm (c g), fun x hx y hy => coord_injective₂ (p := p) ?_, ⟨F1, f1, fun x hx u hu => by
    simp only [h2 x hx u hu]⟩, fun P hP => ?_⟩
  · simp only [map_add, ← mat_mulVec, LinearEquiv.apply_symm_apply]; exact h1 x hx y hy
  · obtain ⟨m, hm'⟩ := h3 _ (Finset.mem_map_of_mem _ hP)
    refine ⟨zmodCoordinates.symm m, fun g hg => coord_injective₂ (p := p) ?_⟩
    have := hm' g hg
    simp only [cv', Function.Embedding.inl_apply, Sum.elim_inl] at this
    simp only [map_sub, ← mat_mulVec, LinearEquiv.apply_symm_apply]; exact this

omit [Finite X] in
lemma zp2 {c0 g : G} (hc : c0 * c0 = 1) (hg : g ∈ Subgroup.zpowers c0) : g = 1 ∨ g = c0 := by
  obtain ⟨k, rfl⟩ := hg
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left; dsimp only; rw [zpow_mul, show c0 ^ (2 : ℤ) = 1 by rw [zpow_two, hc], one_zpow]
  · right; dsimp only; rw [zpow_add, zpow_mul, show c0 ^ (2 : ℤ) = 1 by rw [zpow_two, hc], one_zpow, one_mul, zpow_one]

omit [Finite X] in
lemma inf_B2 (hp2 : p ≠ 2) {F : Fld} (c : G → G → X) (hz : Z2 (Gal F) (fun g => a g) c) (c0 : G)
    (hc2 : c0 * c0 = 1) (y0 : Qb) (hy0 : c0 y0 ≠ y0) :
    B2 (Subgroup.zpowers c0 ⊓ Gal F) (fun g => a g) c := by
  have cont : ∀ (y : G → X), IsLocallyConstantOnSubgroup (Subgroup.zpowers c0 ⊓ Gal F) y := fun y =>
    ⟨IntermediateField.adjoin ℚ {y0}, fd_adjoin y0, fun g _ u hu => by
      rcases zp2 hc2 hu.1.1 with rfl | rfl
      · rw [mul_one]
      · exact absurd (mem_Gal_adjoin.1 hu.2) hy0⟩
  by_cases hcF : c0 ∈ Gal F
  · have two : (2 : ZMod p) ≠ 0 := fun e => by
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e)
      have := Nat.le_of_dvd two_pos this; have := hp.out.two_le; omega
    refine ⟨fun b => (2 : ZMod p)⁻¹ • (c b 1 + c b c0), cont _, fun x hx x' hx' => ?_⟩
    have E1 := hz x hx.2 x' hx'.2 1 (one_mem _)
    have E2 := hz x hx.2 x' hx'.2 c0 hcF
    have sw : c x (x' * 1) + c x (x' * c0) = c x 1 + c x c0 := by
      rcases zp2 hc2 hx'.1 with rfl | rfl
      · rw [one_mul, one_mul]
      · rw [mul_one, hc2, add_comm]
    have key : (2 : ZMod p) • c x x' = a x (c x' 1 + c x' c0) - (c (x * x') 1 + c (x * x') c0) + (c x 1 + c x c0) := by
      rw [two_smul, map_add, ← sw]
      have := congrArg₂ (· + ·) E1 E2
      simp only at this
      rw [show a x (c x' 1) + a x (c x' c0) - (c (x * x') 1 + c (x * x') c0) + (c x (x' * 1) + c x (x' * c0)) =
        (a x (c x' 1) + c x (x' * 1) + (a x (c x' c0) + c x (x' * c0))) - (c (x * x') 1 + c (x * x') c0) by abel,
        this]; abel
    simp only [d1, smul_a, ← smul_sub, ← smul_add, ← key, smul_smul, inv_mul_cancel₀ two, one_smul]
  · refine ⟨fun b => c b 1, cont _, fun x hx x' hx' => ?_⟩
    have e1 : ∀ g ∈ Subgroup.zpowers c0 ⊓ Gal F, g = 1 := fun g hg => by
      rcases zp2 hc2 hg.1 with rfl | rfl
      · rfl
      · exact absurd hg.2 hcF
    obtain rfl := e1 x hx; obtain rfl := e1 x' hx'
    have := hz 1 (one_mem _) 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    simp only [d1, mul_one, sub_add_cancel]
    exact (add_right_cancel this).symm
end lin
end ArtinGaloisProofs.QuadraticCharacterAdjoint
