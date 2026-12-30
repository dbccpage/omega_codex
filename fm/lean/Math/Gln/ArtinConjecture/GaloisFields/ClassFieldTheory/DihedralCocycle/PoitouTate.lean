import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
set_option autoImplicit false
open scoped NumberField Pointwise Topology
open CharactersWithLocalConditions IsDedekindDomain NumberField WithZero Filter

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction

section
variable {k : Type} [Field k] [NumberField k]

def vl (w : HeightOneSpectrum (𝓞 k)) : (FiniteAdeleRing (𝓞 k) k)ˣ →* WithZero (Multiplicative ℤ) where
  toFun y := Valued.v ((y : FiniteAdeleRing (𝓞 k) k) w)
  map_one' := map_one (Valued.v : Valuation (w.adicCompletion k) _)
  map_mul' x y := map_mul (Valued.v : Valuation (w.adicCompletion k) _) (x.val w) (y.val w)

lemma vl_ne_zero (w : HeightOneSpectrum (𝓞 k)) (y) : vl w y ≠ 0 :=
  (IsUnit.map (vl w) (Group.isUnit y)).ne_zero

lemma fin_unit (f : ∀ w : HeightOneSpectrum (𝓞 k), w.adicCompletion k) (h0 : ∀ w, f w ≠ 0)
    (h1 : ∀ᶠ w in Filter.cofinite, Valued.v (f w) = 1) :
    ∃ y : (FiniteAdeleRing (𝓞 k) k)ˣ, ∀ w, (y : FiniteAdeleRing (𝓞 k) k) w = f w := by
  let a : FiniteAdeleRing (𝓞 k) k := ⟨f, h1.mono fun w hw => hw.le⟩
  have : IsUnit a := FiniteAdeleRing.isUnit_iff.2 ⟨h0, h1⟩
  exact ⟨this.unit, fun _ => rfl⟩

def cmp (v : HeightOneSpectrum (𝓞 k)) : WeilDeligneTheory.IdeleGroup₄ k →* (v.adicCompletion k)ˣ :=
  (Units.map (RestrictedProduct.evalRingHom
    (fun w : HeightOneSpectrum (𝓞 k) => w.adicCompletion k) v).toMonoidHom).comp (MonoidHom.snd _ _)

lemma cmp_cont (v : HeightOneSpectrum (𝓞 k)) : Continuous (cmp (k := k) v) :=
  (Continuous.units_map _ (RestrictedProduct.continuous_eval v)).comp continuous_snd

lemma cmp_prin_eq_units_map (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) :
    cmp v (WeilDeligneTheory.principalIdele₄ k u) = Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom u := Units.ext rfl

lemma cmp_fst (v : HeightOneSpectrum (𝓞 k)) (x) : cmp v (x, 1) = 1 := Units.ext rfl

lemma exists_at (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) : ∃ a, WeilDeligneTheory.IsLocalIdeleAtFinitePlace v b a := by
  classical
  obtain ⟨y, hy⟩ := fin_unit (Function.update (fun _ => 1) v (b : v.adicCompletion k))
    (fun w => by
      by_cases h : w = v
      · subst h; simp
      · simp [h]) ((eventually_cofinite_ne v).mono fun w h => by simp [h])
  exact ⟨(1, y), rfl, by simp [hy], fun w h => by simp [hy, h]⟩

lemma at_self {v : HeightOneSpectrum (𝓞 k)} {b} {a : WeilDeligneTheory.IdeleGroup₄ k} (h : WeilDeligneTheory.IsLocalIdeleAtFinitePlace v b a) : cmp v a = b :=
  Units.ext h.2.1

lemma at_ne {v w : HeightOneSpectrum (𝓞 k)} {b} {a : WeilDeligneTheory.IdeleGroup₄ k} (h : WeilDeligneTheory.IsLocalIdeleAtFinitePlace v b a) (hw : w ≠ v) :
    cmp w a = 1 := Units.ext (h.2.2 w hw)

def UnitIdelesOutside₂ (S : Set (HeightOneSpectrum (𝓞 k))) : Subgroup (WeilDeligneTheory.IdeleGroup₄ k) :=
  ⨅ v, ⨅ _ : v ∉ S, ((vl v).comp (MonoidHom.snd _ _)).ker

lemma mem_unitIdelesOutside {S : Set (HeightOneSpectrum (𝓞 k))} {a : WeilDeligneTheory.IdeleGroup₄ k} :
    a ∈ UnitIdelesOutside₂ S ↔ ∀ v ∉ S, Valued.v (cmp v a : v.adicCompletion k) = 1 := by
  simp only [UnitIdelesOutside₂, Subgroup.mem_iInf]; rfl

lemma isOpen_unitIdelesOutside₂ (S : Set (HeightOneSpectrum (𝓞 k))) : IsOpen (UnitIdelesOutside₂ S : Set (WeilDeligneTheory.IdeleGroup₄ k)) := by
  have h : IsOpen {x : FiniteAdeleRing (𝓞 k) k | ∀ v, v ∉ S → x.1 v ∈ v.adicCompletionIntegers k} :=
    RestrictedProduct.isOpen_forall_imp_mem
      (A := fun v : HeightOneSpectrum (𝓞 k) => (v.adicCompletionIntegers k : Set (v.adicCompletion k)))
      fun _ => Valued.isOpen_valuationSubring _
  convert (h.preimage (Units.continuous_val.comp continuous_snd)).inter
    (h.preimage (Units.continuous_coe_inv.comp continuous_snd)) using 1
  ext a
  simp only [SetLike.mem_coe, mem_unitIdelesOutside, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    ← forall_and, HeightOneSpectrum.mem_adicCompletionIntegers]
  refine forall₂_congr fun v _ => ?_
  change vl v a.2 = 1 ↔ vl v a.2 ≤ 1 ∧ vl v a.2⁻¹ ≤ 1
  rw [map_inv, inv_le_one₀ (zero_lt_iff.2 (vl_ne_zero v _)), le_antisymm_iff]

lemma near_one_pow (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (hr : r ≠ 0) :
    ∀ᶠ x : (v.adicCompletion k)ˣ in 𝓝 1, ∃ y, x = y ^ r := by
  let _ : NontriviallyNormedField (v.adicCompletion k) := Valued.toNontriviallyNormedField _ _
  have : CharZero (v.adicCompletion k) := algebraRat.charZero _
  have h := (hasStrictDerivAt_pow r (1 : v.adicCompletion k)).map_nhds_eq (by simpa using hr)
  have h1 : Set.range (fun x : v.adicCompletion k => x ^ r) ∈ 𝓝 1 := by
    rw [one_pow] at h; rw [← h]; exact range_mem_map
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds (x := 1) h1] with x ⟨y, hy⟩
  have : y ≠ 0 := by rintro rfl; exact x.ne_zero (by simpa [hr] using hy.symm)
  exact ⟨Units.mk0 y this, Units.ext (by simpa using hy.symm)⟩
end

lemma multiplicative_zmod_pow_self₄ {r : ℕ} (y : Multiplicative (ZMod r)) : y ^ r = 1 := by
  rw [← ofAdd_toAdd y, ← ofAdd_nsmul]; simp

lemma ext_sub {M K : Type} [CommGroup M] [CommGroup K] {r : ℕ} (hr : r.Prime) (U : Subgroup M)
    (f : K →* M) (l : M →* Multiplicative (ZMod r))
    (h : ∀ b ∈ U, ∀ u z, b * f u = z ^ r → l (f u) = 1) :
    ∃ μ : M →* Multiplicative (ZMod r), (∀ u, μ (f u) = 1) ∧ ∀ a ∈ U, μ a = l a := by
  obtain ⟨μ, hμ⟩ := CharactersWithLocalConditions.extend_mul hr (U.subtype.coprod f) ((l.comp U.subtype).comp (MonoidHom.fst _ K)) (by
    rintro ⟨b, u⟩ ⟨z, hz⟩
    have := congrArg l hz
    simp only [MonoidHom.coprod_apply, Subgroup.coe_subtype, map_mul, map_pow, multiplicative_zmod_pow_self₄] at this
    simp only [MonoidHom.comp_apply, MonoidHom.coe_fst, Subgroup.coe_subtype]
    rw [h b b.2 u z hz, mul_one] at this; exact this)
  refine ⟨μ, fun u => ?_, fun a ha => ?_⟩
  · simpa using hμ (1, u)
  · simpa using hμ (⟨a, ha⟩, 1)

section
variable {k : Fld} [NumberField k]

lemma exists_mu {r : ℕ} (hr : r.Prime) (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ →* Multiplicative (ZMod r))
    (hχ : ∀ u : kˣ, (∀ v ∉ S, (r : ℤ) ∣ ord v u) → ∏ v ∈ S, χ v (CharactersWithLocalConditions.loc v u) = 1) :
    ∃ μ : WeilDeligneTheory.IdeleGroup₄ k →* Multiplicative (ZMod r), IsOpen (μ.ker : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧
      (∀ u, μ (WeilDeligneTheory.principalIdele₄ k u) = 1) ∧ ∀ a ∈ UnitIdelesOutside₂ (S : Set _), μ a = ∏ v ∈ S, χ v (cmp v a) := by
  let l : WeilDeligneTheory.IdeleGroup₄ k →* Multiplicative (ZMod r) := ∏ v ∈ S, (χ v).comp (cmp v)
  have hl : ∀ a, l a = ∏ v ∈ S, χ v (cmp v a) := fun a => MonoidHom.finsetProd_apply _ _ _
  obtain ⟨μ, hμ, hU⟩ := ext_sub hr (UnitIdelesOutside₂ (S : Set _)) (WeilDeligneTheory.principalIdele₄ k) l fun b hb u z hz => by
    rw [hl]
    refine hχ u fun v hv => ?_
    have := congrArg (fun a => Valued.v (cmp v a : v.adicCompletion k)) hz
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mem_unitIdelesOutside.1 hb v hv,
      one_mul] at this
    have e : CharactersWithLocalConditions.loc v u = cmp v (WeilDeligneTheory.principalIdele₄ k u) := (cmp_prin_eq_units_map v u).symm
    rw [CharactersWithLocalConditions.ord_eq, dvd_neg, e, this, log_pow]
    exact Dvd.intro _ rfl
  refine ⟨μ, (Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    have : ∀ᶠ a : WeilDeligneTheory.IdeleGroup₄ k in 𝓝 1, ∀ v ∈ S, ∃ y, cmp v a = y ^ r := (eventually_all_finset S).2 fun v _ =>
      (cmp_cont v).continuousAt.eventually (by rw [map_one]; exact near_one_pow v hr.ne_zero)
    filter_upwards [this, (isOpen_unitIdelesOutside₂ (S : Set _)).mem_nhds (one_mem _)] with a h ha
    show μ a = 1
    rw [hU a ha, hl]
    exact Finset.prod_eq_one fun v hv => by
      obtain ⟨y, e⟩ := h v hv
      rw [e, map_pow, multiplicative_zmod_pow_self₄])), hμ, fun a ha => (hU a ha).trans (hl a)⟩

lemma mem_unitIdelesOutside_of_atF {S : Finset (HeightOneSpectrum (𝓞 k))} {v : HeightOneSpectrum (𝓞 k)} {b} {a : WeilDeligneTheory.IdeleGroup₄ k}
    (h : WeilDeligneTheory.IsLocalIdeleAtFinitePlace v b a) (hb : v ∈ S ∨ Valued.v (b : v.adicCompletion k) = 1) : a ∈ UnitIdelesOutside₂ (S : Set _) :=
  mem_unitIdelesOutside.2 fun w hw => by
    by_cases e : w = v
    · subst e; rw [at_self h]; exact hb.resolve_left (by simpa using hw)
    · rw [at_ne h e]; simp

theorem ptr {r : ℕ} (hr : r.Prime) (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ →* Multiplicative (ZMod r))
    (hχ : ∀ u : kˣ, (∀ v ∉ S, (r : ℤ) ∣ ord v u) → ∏ v ∈ S, χ v (CharactersWithLocalConditions.loc v u) = 1) :
    ∃ (ξ : Gal k →* Multiplicative (ZMod r)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal k, (g : G) ∈ Gal N → ξ g = 1) ∧
      (∀ v ∉ S, ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
        ∀ g : Gal k, (g : G) ∈ Ine P → ξ g = 1) ∧
      (∀ v ∈ S, ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
        ∀ g : Gal k, (g : G) ∈ Dec P → ∃ x, ξ g = (χ v x)⁻¹) ∧
      (∀ v ∈ S, ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal →
        ∀ x : (v.adicCompletion k)ˣ, Valued.v (x : v.adicCompletion k) = 1 →
          ∃ g : Gal k, (g : G) ∈ Ine P ∧ ξ g = (χ v x)⁻¹) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hW : WeilDeligneTheory.T.Weil := WeilDeligneTheory.weil
  have hR : WeilDeligneTheory.T.Rec := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity hW
  have hH : WeilDeligneTheory.T.Hecke := WeilDeligneTheory.hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity hW
  obtain ⟨μ, o1, o2, hU⟩ := exists_mu hr S χ hχ
  obtain ⟨ψ, N, hN, h1, he⟩ := hH.surj k (Multiplicative (ZMod r)) μ o1 inferInstance o2
  let _ : TopologicalSpace (Multiplicative (ZMod r)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod r)) := ⟨rfl⟩
  have h2 : IsOpen (ψ.ker : Set (Gal k)) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal k))
    h1 ((isOpen_Gal N).preimage continuous_subtype_val)
  have h3 : Continuous ψ := continuous_of_continuousAt_one ψ (by
    rw [ContinuousAt, map_one, nhds_discrete (Multiplicative (ZMod r)), tendsto_pure]
    exact h2.mem_nhds (one_mem _))
  obtain ⟨-, -, -, h5⟩ := hH.spec k (Multiplicative (ZMod r)) ψ h3
  rw [he] at h5
  have hS : ∀ v ∈ S, ∀ b a, WeilDeligneTheory.IsLocalIdeleAtFinitePlace v b a → μ a = χ v b := fun v hv b a h => by
    rw [hU a (mem_unitIdelesOutside_of_atF h (Or.inl hv)),
      Finset.prod_eq_single_of_mem v hv fun w _ hw => by rw [at_ne h hw, map_one], at_self h]
  refine ⟨ψ⁻¹, N, hN, fun g hg => by simp [h1 g hg], fun v hv P hP ho g hg => ?_,
    fun v hv P hP ho g hg => ?_, fun v hv P hP ho x hx => ?_⟩
  · let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
    have hgW : (g : G) ∈ x.W := (hW.le x).1 ⟨hg, g.2⟩
    have hd : WeilDeligneTheory.deg x.k x.P g = 0 := ((hW.ker x g hgW).1).2 ⟨hg, g.2⟩
    have hw : Valued.v (WeilDeligneTheory.weilReciprocityMap x ⟨g, hgW⟩ : x.K) = 1 := by rw [hR.val, hd]; rfl
    obtain ⟨a, ha⟩ := exists_at v (WeilDeligneTheory.weilReciprocityMap x ⟨g, hgW⟩)
    rw [MonoidHom.inv_apply, ← h5 v P hP ho ⟨g, hgW⟩ g a rfl ha, hU a (mem_unitIdelesOutside_of_atF ha (Or.inr hw)), inv_eq_one]
    exact Finset.prod_eq_one fun u hu => by rw [at_ne ha fun e => hv (e ▸ hu), map_one]
  · let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
    obtain ⟨w, hwW, hwN⟩ := hW.dense x N hN g ⟨hg, g.2⟩
    have hwk : w ∈ Gal k := ((hW.le x).2 hwW).2
    obtain ⟨a, ha⟩ := exists_at v (WeilDeligneTheory.weilReciprocityMap x ⟨w, hwW⟩)
    refine ⟨WeilDeligneTheory.weilReciprocityMap x ⟨w, hwW⟩, ?_⟩
    have e1 : g = ⟨w, hwk⟩ * ⟨w⁻¹ * g, mul_mem (inv_mem hwk) g.2⟩ := by ext1; simp
    rw [MonoidHom.inv_apply, e1, map_mul, h1 ⟨w⁻¹ * g, mul_mem (inv_mem hwk) g.2⟩ hwN, mul_one, ← h5 v P hP ho ⟨w, hwW⟩ ⟨w, hwk⟩ a rfl ha,
      hS v hv _ a ha]
  · let y : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
    obtain ⟨w, hw⟩ := hR.surj y x
    have hd : WeilDeligneTheory.deg y.k y.P w = 0 := by
      have := hR.val y w
      rw [hw, hx, ← WithZero.exp_zero] at this
      exact (WithZero.exp_injective this).symm
    have hwI : (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup y.k y.P := ((hW.ker y w w.2).1).1 hd
    obtain ⟨a, ha⟩ := exists_at v (WeilDeligneTheory.weilReciprocityMap y w)
    refine ⟨⟨w, hwI.2⟩, hwI.1, ?_⟩
    rw [MonoidHom.inv_apply, ← h5 v P hP ho w ⟨w, hwI.2⟩ a rfl ha, hS v hv _ a ha, hw]
end
end ArtinGaloisProofs.DihedralFieldConstruction
