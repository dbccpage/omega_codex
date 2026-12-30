import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionFarTwists
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
open scoped Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {K : Fld E} [B.Over K.G] {ι R R' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {X S₀ S T : K.Lev}

theorem coe_toAdd_unitLog (u : ℤ_[p]ˣ) : ((unitLog₂ u).toAdd : ℚ_[p]) = P.padicLogarithm (u.1 : ℚ_[p]) := Det.coe_unitLog_eq_padicLog u
theorem Small.mono (h : Small S x) (l : S ≤ T) : Small T x := Det.small_mono h l
theorem Small.map (h : Small S x) (f : R →+* R') [IsLocalHom f] : Small S (x.map f) := Det.small_map f h
theorem Small.res (h : Small S x) {F} (l : F ≤ K) : Small (S.above l) (x.pull (Fld.res l).toMonoidHom) := ⟨h.1.res l, fun _ => h.2 _, h.3⟩
theorem Small.isRep_universalTwist₂ (h : Small S x) : (universalTwist K.ε S.toCl.toMonoidHom x).IsRep (𝕀 R S.LevelClassGroup) S.set := Det.isRep_universalTwist h.1 (.id _)
theorem Small.atEdge (h : Small S x) (v : B.PrimesAboveP K.K) : AtEdge (inc R S.LevelClassGroup) (cpt (MC.universalTwist K.ε S.toCl.toMonoidHom x) v) := Det.edge h _ v
theorem Small.isPos (h : Small S x) (v : B.PrimesAboveP K.K) : IsPos t ((algebraMap R _).comp j) (inc R S.LevelClassGroup) (cpt (MC.universalTwist K.ε S.toCl.toMonoidHom x) v)
    fun i => (forms B t j v (cpt x v) i).map (glob (wildLev K) S) := (Det.good B t j h).glob h v
theorem supp_glob (l : X ≤ S) (b : 𝔸 R X.H) : Supp (localIn S.toCl X.set) (glob X S b) := fun U q ne => by
  obtain ⟨_, ⟨a, rfl⟩, e⟩ := (supp_range_iff (Det.toS X S)).2 ⟨b, rfl⟩ U q ne
  refine ⟨_, (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun (X.hom_ext (f := (QuotientGroup.mk' (localIn S.toCl X.set)).comp (Det.toS X S).toMonoidHom) (f' := 1)
    fun w m g k => (QuotientGroup.eq_one_iff _).2 ?_) a), e⟩
  exact Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem m ⟨⟨g, k.2⟩, k.1, (Det.toS_loc l m k).symm⟩)

theorem Xi_map (h : Small S₀ x) (l : X ≤ S₀) (f : R →+* R') [IsLocalHom f] : ∃ b, IsUnit b ∧ ∀ S ≥ S₀, ∃ u, IsUnit u ∧
    measureRingMap f (Xi B t j x S) = inc R' _ u * glob X S b * Xi B t (f.comp j) (x.map f) S := by
  obtain ⟨b, hb, H⟩ := ((Det.good B t j h).map h f).xi_eq (h.map f) X
  refine ⟨b, hb, fun S l => ?_⟩
  replace h := h.mono l
  obtain ⟨u, hu, e⟩ := Det.xi_hom h.isRep_universalTwist₂ h.3 (fun v => ((Det.good B t j h).glob h v).1) _ (Det.measureRingMap_comp_inc f) (Det.universalTwist_map f ..)
  rw [Det.conds_map, show (measureRingMap f).comp (glob (wildLev K) S) = (glob (wildLev K) S).comp (measureRingMap f) from RingHom.ext fun _ => (push_mapCoeff ..).symm,
    ← Det.conds_map, H S (h.map f), ← mul_assoc] at e
  exact ⟨u, hu, e⟩
theorem Xi_down (h : Small S x) (l : S ≤ T) : ∃ u, IsUnit u ∧ down l (Xi B t j x T) = euler x S T * (inc R _ u * Xi B t j x S) := by
  have k := Det.good B t j h
  obtain ⟨N, eN, hN⟩ : ∃ N : T.LevelClassGroup →ₜ* S.LevelClassGroup, down l = Det.pu (𝕆 R) N ∧ ∀ g, N (T.toCl g) = S.toCl g :=
    ⟨Cl.map le_rfl l, rfl, fun g => congrArg S.toCl (Subtype.ext (by simp))⟩
  obtain ⟨u, hu, e⟩ := Det.xi_hom (h.mono l).isRep_universalTwist₂ (h.mono l).3 (fun v => (k.glob (h.mono l) v).1) _ (Det.pu_comp_inc_eq_inc_comp_pu N) (Det.map_pu_utw_eq_utw_comp N ..)
  obtain ⟨w, H⟩ := xi_level (B := B) h.isRep_universalTwist₂ h.3 l
  have : N.comp (Det.toS (wildLev K) T) = Det.toS (wildLev K) S := ContinuousMonoidHom.ext <| (wildLev K).eq_of_loc _ _ fun w m g k =>
    (congrArg N (Det.toS_loc (wildLev_le T) m k)).trans ((hN _).trans (Det.toS_loc (wildLev_le S) m k).symm)
  rw [Det.conds_map, show (Det.pu (𝕆 R) N).comp (glob (wildLev K) T) = glob (wildLev K) S from
    RingHom.ext fun b => (push_push (Det.toS (wildLev K) T) N b).trans (congrArg (push (𝕆 R) · b) this),
    show N.toMonoidHom.comp T.toCl.toMonoidHom = S.toCl.toMonoidHom from MonoidHom.ext hN, H _ _ _ fun v => (k.glob h v).cycle] at e
  have key {A : Type} [CommRing A] (a b c d : A) : a * (b * c * d) = c * (a * b * d) := by ring
  exact ⟨_, hu.mul w.isUnit, by rw [eN, Xi, e, (inc R S.LevelClassGroup).map_mul, (inc R S.LevelClassGroup).map_mul, key, Xi, euler]⟩
theorem primitive_euler (h : Small S x) (k : ∀ v ∈ T.primes \ S.primes, Deep v → ¬ IsOfFinOrder (S.toCl (frob v))) : IsPrimitive (euler x S T) := by
  have : CharP (ResidueField (𝕆 R)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <|
    map_natCast (residue (𝕆 R)) p ▸ (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p _)
  rw [euler, eul, map_prod]
  exact Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun v m => Det.primitive_det h _ fun e =>
    k v m (((isFrob_frob v).isDeep_iff fun w => (Finset.mem_sdiff.1 m).2 (S.mem_primes.2 (S.isLevel.2 w))).2 e)

theorem Xi_prod (h : Small S₀ x) (l : X ≤ S₀) (χ : ι → K.G →* Rˣ) (hχ : ∀ i, Small S₀ (.ofChar (χ i)))
    (triv : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D → x g = 1 ∧ ∀ i, χ i g = 1) (e : ∀ g, (x g).charpoly = ∏ i, (.X - .C (χ i g).1)) :
    ∃ b, IsUnit b ∧ ∀ S ≥ S₀, ∃ u, IsUnit u ∧
      ∏ i, tw (S.desc (χ i)) (Xi B t j (1 : MatRep K.G Unit R) S) = inc R _ u * glob X S b * Xi B t j x S := by
  have k := Det.good B t j (Det.small_one h)
  have tr (v : B.PrimesAboveP K.K) (g) := triv _ (B.place_mem v.emb) (B.loc K.K v.emb g) (Det.dec_mem g).1
  have k' := k.each h fun v g => (tr v g).1
  obtain ⟨b, hb, H⟩ := k'.xi_eq h X
  refine ⟨b, hb, fun S l => ?_⟩
  replace h := h.mono l
  choose u hu eq using fun i => Det.tw_Xi B t j ((hχ i).mono l) fun w m g d => (triv w m g d).2 i
  have poly {A : Type} [CommRing A] (f : R →+* A) (a : A) (g) : (a • (x g).map f).charpolyRev = (Matrix.diagonal (a • fun i => f (χ i g))).charpolyRev := by
    rw [Matrix.diagonal_smul, Amitsur.charpolyRev_smul, Amitsur.charpolyRev_smul, ← Matrix.diagonal_map f.map_zero]
    simp only [← Matrix.reverse_charpoly, Matrix.charpoly_map, e, Matrix.charpoly_diagonal]
  obtain ⟨w, hw⟩ := Det.xi_prod (f := inc R S.LevelClassGroup) h.3 h.isRep_universalTwist₂ (fun i => ((hχ i).mono l).isRep_universalTwist₂)
    (fun g => (congrArg _ (Matrix.ext fun _ _ => Det.universalTwist_apply ..)).trans <|
      (poly ((algebraMap R⟦X⟧ (𝕀 R S.LevelClassGroup)).comp PowerSeries.C) (Det.taut R K.ε S.toCl.toMonoidHom g) g).trans <|
      congrArg (fun d => (Matrix.diagonal d).charpolyRev) (funext fun i => by simp [Det.universalTwist_apply, MatRep.ofChar]))
    (c := Conds.map (B := B) (glob (wildLev K) S) fun v => forms B t j v (cpt (1 : MatRep K.G Unit R) v))
    (by rw [Det.each_map]; exact fun v => (k'.glob h v).cycle) fun i v => by
      rw [Det.cpt_utw_eq_utw_cpt, show cpt (.ofChar (χ i)) v = cpt (1 : MatRep K.G Unit R) v from MonoidHom.ext fun g => by simp [cpt, MatRep.ofChar, (tr v g).2], ← Det.cpt_utw_eq_utw_cpt]
      exact (k.glob (Det.small_one h) v).cycle
  refine ⟨_, (IsUnit.prod_univ_iff.2 hu).mul w.isUnit, ?_⟩
  rw [Finset.prod_congr rfl fun i _ => eq i, Finset.prod_mul_distrib, hw, Det.each_map, H S h, RingHom.map_mul, map_prod, mul_assoc, mul_assoc]

theorem exists_primitive (h : Small S x) {Q} (l : X ⊔ Q ≤ S) (hX : ∀ w ∈ X, w.IsFixed) :
    ∃ T, IsVisibleExtension X.set Q.set S T ∧ ∃ γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], Tame X.set Q.set γ ∧ IsPrimitive (push _ γ (Xi B t j x T)) := by
  obtain ⟨k, _, _, _, f, _, one⟩ : ∃ (k : Type) (_ : CommRing k) (_ : IsCNL k) (_ : PComplete p k) (f : R →+* k), IsLocalHom f ∧ ∀ g, x.map f g = 1 :=
    have := isCNL_of_surjective_of_nontrivial _ (residue_surjective (R := R))
    ⟨_, _, this, .of_mem (maximalIdeal _) (map_natCast (residue R) p ▸ map_nonunit _ _ (PComplete.mem_maximalIdeal p R)), residue R, inferInstance,
      fun g => Matrix.ext (Det.residue_one h g)⟩
  have : CharP (ResidueField (𝕆 k)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <|
    map_natCast (residue (𝕆 k)) p ▸ (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p _)
  have s := Det.small_one (h.map f)
  obtain ⟨T, vis, le, γ, tame, pr⟩ := Det.primitive_one B t (f.comp j) s l hX
  obtain ⟨b, hb, H⟩ := Xi_map B t j h le_rfl f
  obtain ⟨u, hu, e⟩ := H T le
  obtain ⟨b', -, H⟩ := Xi_prod B t (f.comp j) (h.map f) le_rfl (fun _ => 1) (fun _ => by convert s; ext; simp [MatRep.ofChar]) (fun _ _ g _ => ⟨one g, fun _ => rfl⟩)
    fun g => by rw [one, Matrix.charpoly_one]; simp
  obtain ⟨u', -, e'⟩ := H T le
  rw [show T.desc (1 : K.G →* kˣ) = 1 from MonoidHom.ext fun c => by rw [← T.toCl_out c, T.desc_toCl fun _ _ => rfl]; rfl, Det.tw_one, RingHom.id_apply] at e'
  have := Finset.prod_induction (s := .univ) (fun _ : ι => push _ γ (Xi B t (f.comp j) (1 : MatRep K.G Unit k) T))
    IsPrimitive (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun _ _ => pr
  rw [← map_prod, e', map_mul, isPrimitive_mul] at this
  refine ⟨T, vis, γ, tame, (isPrimitive_mapCoeff (𝕆.map f)).1 ?_⟩
  rw [← push_mapCoeff, ← measureRingMap, e, map_mul, isPrimitive_mul]
  exact ⟨.of_isUnit (((hu.map _).mul (hb.map _)).map _), this.2⟩

end ArtinAllFields.EF.MC
