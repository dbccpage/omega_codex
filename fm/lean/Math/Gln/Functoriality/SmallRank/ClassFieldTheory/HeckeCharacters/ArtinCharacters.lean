import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
section
variable {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {N : Fld}
theorem cont_fin (hN : FiniteDimensional ℚ N) (h : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) : Continuous χ :=
  continuous_of_continuousAt_one χ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (h g hg).symm))
theorem isConcentratedAt_localIdeleInclusion {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (b) : IsLocalIdeleAtFinitePlace v b (localIdeleEmbedding₂ v b) :=
  ⟨rfl, ev_update_self v 1 _, fun _ h => ev_update_ne h 1 _⟩
variable {η : Hecke k} (C : CFT) (hc : Continuous χ) (a : IsArt χ η)
include hc a
theorem IsArt.pow (r : ℕ) (h : ∀ g, χ g ^ r = 1) (x) : η.χ x ^ r = 1 := by
  obtain ⟨g, e⟩ := F.toAb_surj (globalArtinMap₂ k x)
  rw [a, F.hecke_spec hc x g e, inv_pow, h, inv_one]
include C
theorem IsArt.loc (v P hP ho) : parameterOfQuasicharacter ⟨k, inferInstance, v, P, hP, ho⟩ (η.loc v) =
    parameterOfCharacter ⟨k, inferInstance, v, P, hP, ho⟩ (restrictConjCharacter (WW k P) 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ))) := by
  refine congrArg _ (congrArg subgroupExtendByZero₃ (funext fun w => ?_))
  have hw : (w : G) ∈ Gal k := weilGroup_le_loc w.2 |>.2
  rw [η.loc_apply, a, F.hecke_loc C hc v P hP ho w ⟨w, hw⟩ _ rfl (isConcentratedAt_localIdeleInclusion v _), inv_one, one_mul, mul_one,
    subgroupExtendByZero₃, dif_pos hw]
theorem IsArt.re (w : RP k) : (∀ c : Gal k, IsConjAt k w.1 c → η.re w (-1) = χ c) ∧
    ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1 :=
  ⟨fun c h => (a _).trans ((((hecke_inf C.gr k hc).1 w _).2 (by simp)) c h),
    fun y hy => (a _).trans (((hecke_inf C.gr k hc).1 w y).1 hy)⟩
end
theorem exists_artin_heckeCharacter (C : CFT) {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} (hc : Continuous χ) :
    ∃ η : Hecke k, IsArt χ η :=
  have := (hecke' C weil).spec k ℂˣ χ hc
  ⟨⟨hecke k χ, this.1, this.2.1⟩, fun _ => rfl⟩
theorem finOrd {k N : Fld} {χ : Gal k →* ℂˣ} (hN : FiniteDimensional ℚ N)
    (h : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) : ∃ r : ℕ, 0 < r ∧ ∀ g, χ g ^ r = 1 := by
  have := finiteIndex_gal_of_finiteDimensional N
  have : χ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal k)) h
  exact ⟨_, Nat.pos_of_ne_zero this.index_ne_zero, fun g => (map_pow χ _ _).symm.trans (χ.ker.pow_index_mem g)⟩
theorem exists_conjAt (k : Fld) (w : InfinitePlace k) : ∃ c, IsConjAt k w c := by
  obtain ⟨φ, h⟩ := exists_ext k w.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  exact ⟨c, φ, by rw [show φ.comp (algebraMap k Qb) = w.embedding from RingHom.ext h, w.mk_embedding], hc⟩
theorem conjAt_mem {k : Fld} {w : InfinitePlace k} (hw : w.IsReal) {c} (h : IsConjAt k w c) : c ∈ Gal k := by
  obtain ⟨φ, rfl, h⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ((h x).trans ?_)
  exact RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 hw) ⟨x, hx⟩
theorem artinMapCompatible_of_localLanglandsGL (C : CFT) (BF : T.LocalComponentsAdmissible) (BI : T.LocInf) (H : LocalLanglandsGL) (X : GaloisHodgeTateData) : ArtinMapCompatible (rest X) := by
  intro K χ L h
  have hc := cont_fin (k := K.K) (χ := χ) L.fd h
  have ex := exists_artin_heckeCharacter C hc
  have a := ex.choose_spec
  obtain ⟨r, r0, hr⟩ := finOrd (k := K.K) (χ := χ) L.fd h
  have u : ex.choose.cusp.Unitary := ex.choose.unitary_of ((pow_eq_one_iff_of_nonneg (norm_nonneg _) r0.ne').1 (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, a.pow hc r hr]; simp))
  have e : (rest X).art χ = ⟨⟨1, ex.choose.cusp⟩, one_pos, u⟩ :=
    (dif_pos ex).trans (dif_pos ⟨one_pos, u⟩)
  rw [e]
  clear e
  refine ⟨rfl, funext fun v => ?_⟩
  generalize ex.choose = η at a u
  rcases v with v | w
  · exact (η.par_cusp BF H (pt K v)).trans (a.loc C hc v _ (pt K v).max (pt K v).ov)
  have hw := Classical.epsilon_spec (exists_conjAt K.K w)
  have hm := conjAt_mem (K.tr.isReal w) hw
  obtain ⟨r1, r2⟩ := a.re C hc ⟨w, K.tr.isReal w⟩
  have r1 := r1 ⟨_, hm⟩ hw
  have key : ∀ e : Bool, (χ ⟨_, hm⟩ : ℂ) = (-1) ^ e.toNat →
      η.cusp.parR ⟨w, K.tr.isReal w⟩ = {(.inl (e, 0), 0)} := fun e he =>
    η.parR_cusp BI _ e 0 0 fun y => by
      rcases y.ne_zero.lt_or_gt with h | h
      · rw [show y = -1 * -y by simp, map_mul, r1, r2 _ (by simpa using h), mul_one]
        refine he.trans ?_
        simp [chR, sign_neg h]
      · simp [r2 y h, chR, sign_pos h]
  have q : (χ ⟨_, hm⟩ : ℂ) = 1 ∨ (χ ⟨_, hm⟩ : ℂ) = -1 := mul_self_eq_one_iff.1 (by
    rw [← Units.val_mul, ← map_mul, show (⟨_, hm⟩ * ⟨_, hm⟩ : SymmetricPowerDeduction.GG K) = 1 from Subtype.ext (F.conj_sq hw)]
    simp)
  have e1 : subgroupExtendByZero₃ (fun g => (χ g : ℂ)) 1 = 1 := (dif_pos (one_mem _)).trans (congrArg _ χ.map_one)
  have e2 : subgroupExtendByZero₃ (fun g => (χ g : ℂ)) _ = χ ⟨_, hm⟩ := dif_pos hm
  show η.cusp.parR _ = artinLocalParameters K _ (.inr w)
  rw [artinLocalParameters, e1, e2]
  rcases q with q | q
  · rw [key false (by simpa using q), q]; simp; rfl
  · rw [key true (by simpa using q), q]; simp; rfl
theorem art (C : CFT) (BF : T.LocalComponentsAdmissible) (BI : T.LocInf) (H : LocalLanglandsGL) : T.ArtinFiniteOrderGaloisToHeckeCharacter :=
  ⟨artinMapCompatible_of_localLanglandsGL C BF BI H, fun k _ χ N hN h => by
    have hc := cont_fin hN h
    obtain ⟨η, a⟩ := exists_artin_heckeCharacter C hc
    exact ⟨η, a, (finOrd hN h).imp fun r hr => ⟨hr.1, a.pow hc r hr.2⟩, a.pow hc,
      fun P hP => a.loc C hc _ P hP rfl, fun w c hw => ⟨(a.re C hc w).1 c hw, (a.re C hc w).2⟩⟩⟩
theorem cycOf (C : CFT) : T.CycOf := by
  intro k k' _ _ d ξ s hd le hξ hk hs e
  let x : Gal k →* Multiplicative (ZMod d) := MonoidHom.mk' (fun g => ξ g) fun a b => hξ a a.2 b b.2
  have nm : ∀ s ∈ Gal k, ∀ g ∈ Gal k', s * g * s⁻¹ ∈ Gal k' := fun s hs g hg =>
    conj_mem_of_eq_ker x (Gal_anti le) (fun g => (hk g g.2).symm) hs hg
  have t : GaloisRepresentationBasics.Tr s k' k' := fun g => ⟨nm s hs g, fun h => by simpa [mul_assoc] using nm _ (inv_mem hs) _ h⟩
  have : NeZero d := ⟨hd.ne_zero⟩
  let z : Multiplicative (ZMod d) →* ℂˣ := (ZMod.stdAddChar (N := d)).toMonoidHom.toHomUnits
  have zi : ∀ y, z y = 1 ↔ y = 1 := fun y => ⟨fun h => ZMod.injective_stdAddChar
    ((congrArg Units.val h).trans (AddChar.map_zero_eq_one _).symm), fun h => by rw [h, map_one]⟩
  have hz : ∀ g : Gal k, z.comp x g = 1 ↔ (g : G) ∈ Gal k' := fun g => (zi _).trans (hk g g.2)
  obtain ⟨η, a⟩ := exists_artin_heckeCharacter C (cont_fin (N := k') inferInstance fun g => (hz g).2)
  exact ⟨t.e, η, le, hs, fun _ => rfl, ⟨x, fun g => hk g g.2, e⟩, _, hz, a⟩
end AutomorphicRepresentationsGL
