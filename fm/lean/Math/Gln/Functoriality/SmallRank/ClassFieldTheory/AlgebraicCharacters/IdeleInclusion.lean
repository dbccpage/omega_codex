import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdeleProductFormula
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter WeilDeligneTheory.F WeilDeligneTheory.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
lemma norm_two {A B : Type} [Field A] [Field B] [Algebra A B] [FiniteDimensional A B]
    (h : Module.finrank A B ≤ 2) (F : B ≃ₐ[A] B) (hF : F ≠ 1) (b : B) :
    algebraMap A B (Algebra.norm A b) = b * F b := by
  have h1 : Nat.card (B ≃ₐ[A] B) ≤ Module.finrank A B := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have h2 : ({1, F} : Finset (B ≃ₐ[A] B)).card = 2 := Finset.card_pair hF.symm
  have h3 := Finset.card_le_univ ({1, F} : Finset (B ≃ₐ[A] B))
  rw [← Nat.card_eq_fintype_card] at h3
  have := IsGalois.of_card_aut_eq_finrank A B (by omega)
  rw [Algebra.norm_eq_prod_automorphisms, ← Finset.eq_univ_of_card {1, F} (by
    rw [← Nat.card_eq_fintype_card]; omega), Finset.prod_pair hF.symm]
  rfl
lemma norm_one {A B : Type} [Field A] [Field B] [Algebra A B] (h : Module.finrank A B = 1) (b : B) :
    algebraMap A B (Algebra.norm A b) = b := by
  obtain ⟨a, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h).2 b
  rw [Algebra.norm_algebraMap, h, pow_one]
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (c : K →+* L)
lemma exists_place_below₄ (w : HeightOneSpectrum (𝓞 L)) : ∃ v, PlaceLiesOverAlong₂ c v w := by
  let _ := c.toAlgebra
  exact ⟨w.under (𝓞 K), rfl⟩
def und (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) := (exists_place_below₄ c w).choose
lemma liesOver_placeBelow₂ (w) : PlaceLiesOverAlong₂ c (und c w) w := (exists_place_below₄ c w).choose_spec
variable {c} {v : HeightOneSpectrum (𝓞 K)} {w w' : HeightOneSpectrum (𝓞 L)}
lemma placeUnder_eq_of_liesOver₂ (h : PlaceLiesOverAlong₂ c v w) : und c w = v := HeightOneSpectrum.ext ((liesOver_placeBelow₂ c w).symm.trans h)
lemma exists_ideleInclusion₃ (a : IdeleGroup₄ K) : ∃ b : IdeleGroup₄ L, b.1 = 1 ∧ ∀ w, evI w b = un (liesOver_placeBelow₂ c w).ex.choose (evI _ a) := by
  obtain ⟨S, hS⟩ := exists_finset_ideleComponent_mem_units₂ a
  obtain ⟨y, hy⟩ := exists_unit (E := L) (fun w => un (liesOver_placeBelow₂ c w).ex.choose (evI _ a)) (fun w => Units.ne_zero _)
    ((S.biUnion (PlacesOverHom c)).finite_toSet.subset fun w hw => by
      by_contra hn
      obtain ⟨e, -, he⟩ := (liesOver_placeBelow₂ c w).ex.choose_spec.val (liesOver_placeBelow₂ c w)
      exact hw ((he _).trans (by
        rw [mem_completionUnits_iff_valued.1 (hS _ fun h => hn (Finset.mem_biUnion.2 ⟨_, h, mem_placesOverHom.2 (liesOver_placeBelow₂ c w)⟩)), one_pow])))
  exact ⟨(1, y), rfl, fun w => Units.ext (hy w)⟩
def io (c : K →+* L) : IdeleGroup₄ K →* IdeleGroup₄ L := MonoidHom.mk' (fun a => (exists_ideleInclusion₃ (c := c) a).choose) fun a b =>
  idele_ext_component₂ (by rw [Prod.fst_mul, (exists_ideleInclusion₃ _).choose_spec.1, (exists_ideleInclusion₃ a).choose_spec.1, (exists_ideleInclusion₃ b).choose_spec.1, mul_one])
    fun w => by
      rw [map_mul, (exists_ideleInclusion₃ _).choose_spec.2, (exists_ideleInclusion₃ a).choose_spec.2, (exists_ideleInclusion₃ b).choose_spec.2, map_mul, map_mul]
lemma ideleInclusion_fst₂ (a : IdeleGroup₄ K) : (io c a).1 = 1 := (exists_ideleInclusion₃ a).choose_spec.1
lemma ideleComponent_ideleInclusion₂ (h : PlaceLiesOverAlong₂ c v w) {f} (hf : Ex c f) (a : IdeleGroup₄ K) : evI w (io c a) = un f (evI v a) := by
  obtain rfl := placeUnder_eq_of_liesOver₂ h
  rw [hf.uniq (liesOver_placeBelow₂ c w).ex.choose_spec]; exact (exists_ideleInclusion₃ a).choose_spec.2 w
lemma ideleInclusion_principalIdele₂ (y : Kˣ) (w) : evI w (io c (principalIdele₄ K y)) = evI w (principalIdele₄ L (un c y)) := by
  obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c w).ex
  rw [ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf]
  exact Units.ext (hf.2 y)
lemma liesOver_comp {σ : L →+* L} (e : σ.comp c = c) (h : PlaceLiesOverAlong₂ c v w) (h' : PlaceLiesOverAlong₂ σ w w') : PlaceLiesOverAlong₂ c v w' := by
  rw [PlaceLiesOverAlong₂, ← h, ← h', Ideal.comap_comap]
  congr 1
  ext a
  exact (DFunLike.congr_fun e (a : K)).symm
lemma ideleInclusion_norm (h2 : letI := c.toAlgebra; Module.finrank K L = 2) {σ : L →+* L} (e : σ.comp c = c)
    (ne : σ ≠ RingHom.id L) (h : PlaceLiesOverAlong₂ c v w) (h' : PlaceLiesOverAlong₂ σ w w') {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c f) {F : FinitePlaceCompletion w ≃+* FinitePlaceCompletion w'}
    (hF : Ex σ F.toRingHom) (all : ∀ u, PlaceLiesOverAlong₂ c v u → u = w ∨ u = w') (b : (FinitePlaceCompletion w)ˣ) (z : (FinitePlaceCompletion v)ˣ)
    (hz : (z : FinitePlaceCompletion v) = letI := f.toAlgebra; Algebra.norm (FinitePlaceCompletion v) (b : FinitePlaceCompletion w)) :
    io c (atF v z) = atF w b * atF w' (un F.toRingHom b) := by
  have o' := liesOver_comp e h h'
  have hf' : Ex c (F.toRingHom.comp f) := e ▸ hF.comp hf
  have s := finrank_sum (c := c) v
  rw [h2] at s
  have pos : ∀ u : PlacesOverHom c v, 0 < (letI := (exT u).toAlgebra; Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion u.1)) := fun u =>
    letI := (exT u).toAlgebra; haveI := (isContinuousExtension_placesOverHom u).fin; Module.finrank_pos
  obtain rfl := (isContinuousExtension_placesOverHom ⟨w, mem_placesOverHom.2 h⟩).uniq hf
  let _ := (exT ⟨w, mem_placesOverHom.2 h⟩).toAlgebra
  have := hf.fin
  refine idele_ext_component₂ (by simp [ideleInclusion_fst₂, localIdele_fst₃]) fun u => ?_
  rw [map_mul]
  by_cases hu : PlaceLiesOverAlong₂ c v u
  swap
  · rw [(localIdele_spec w _).ne fun e : u = w => hu (e ▸ h), (localIdele_spec w' _).ne fun e : u = w' => hu (e ▸ o'),
      ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c u) (liesOver_placeBelow₂ c u).ex.choose_spec, (localIdele_spec v _).ne fun e : und c u = v => hu (e ▸ liesOver_placeBelow₂ c u)]
    simp
  by_cases ee : w' = w
  · subst ee
    obtain rfl : u = w' := by simpa using all u hu
    rw [ideleComponent_ideleInclusion₂ h hf, (localIdele_spec _ _).self, (localIdele_spec _ _).self, (localIdele_spec _ _).self]
    refine Units.ext ((congrArg _ hz).trans (norm_two (s ▸ Finset.single_le_sum
      (f := fun u : PlacesOverHom c v => (letI := (exT u).toAlgebra; Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion u.1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨u, mem_placesOverHom.2 h⟩))
      (AlgEquiv.ofRingEquiv (f := F) fun a => DFunLike.congr_fun (hf'.uniq hf) a) (fun e => ne ?_) _))
    ext a
    exact (algebraMap L (FinitePlaceCompletion u)).injective ((hF.2 a).symm.trans (DFunLike.congr_fun e _))
  have d : Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w) = 1 := by
    have a := Finset.add_le_sum (f := fun u : PlacesOverHom c v => (letI := (exT u).toAlgebra; Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion u.1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨w, mem_placesOverHom.2 h⟩) (Finset.mem_univ ⟨w', mem_placesOverHom.2 o'⟩)
      fun e => ee (congrArg Subtype.val e).symm
    have p1 := pos ⟨w, mem_placesOverHom.2 h⟩
    have p2 := pos ⟨w', mem_placesOverHom.2 o'⟩
    rw [s] at a
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.lt_add_of_pos_right p2).trans_le a)) p1
  have n : exT ⟨w, mem_placesOverHom.2 h⟩ z = b := (congrArg _ hz).trans (norm_one d _)
  rcases all u hu with rfl | rfl
  · rw [ideleComponent_ideleInclusion₂ h hf, (localIdele_spec _ _).self, (localIdele_spec _ _).self, (localIdele_spec _ _).ne (Ne.symm ee), mul_one]
    exact Units.ext n
  · rw [ideleComponent_ideleInclusion₂ o' hf', (localIdele_spec _ _).self, (localIdele_spec _ _).self, (localIdele_spec _ _).ne ee, one_mul]
    exact Units.ext (congrArg F n)
end WeilDeligneTheory.A
