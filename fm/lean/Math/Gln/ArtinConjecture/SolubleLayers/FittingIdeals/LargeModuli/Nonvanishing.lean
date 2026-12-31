import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.ResidualConstituents
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Nonvanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
noncomputable section
namespace ArtinSoluble.R.Moduli
open Setting Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {S T : Set (Place p)} {E : ImagQuad p}

theorem zpFinite_proPClassGroup₂ {K : LimitField p} (h : IsPrimeSet K S) : IsFiniteZpModule p (Cl K.toSubgroup S) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
    (Cl.fg h).imp fun _ e => dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩

abbrev ClassGroupIwasawaAlgebra (S : Set (Place p)) : Type := Iwasawa (ZMod p) (Cl D.K.toSubgroup S)

def tw (S : Set (Place p)) (k : ℕ) : D.GK →* (ClassGroupIwasawaAlgebra D S)ˣ :=
  (univChar (ZMod p) _).comp (toCl D.K.toSubgroup S).toMonoidHom * D.ωK _ ^ k

theorem coe_tw (k : ℕ) (g : D.GK) : (tw D S k g : ClassGroupIwasawaAlgebra D S) = of _ (toCl _ S g) * ((D.ω g : ℤ) : ClassGroupIwasawaAlgebra D S) ^ k := by
  simp [tw]

theorem tw_mod (k : ℕ) : tw D S k = tw D S (k % 2) := by
  ext g
  simp only [coe_tw, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, ← Int.units_pow_eq_pow_mod_two]

theorem isLocallyConstant_ω : IsLocallyConstant fun g : D.GK => D.ω g :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨{g | (x : 𝔾 p)⁻¹ * g ∈ D.Kω}, D.Kω.isOpen.preimage (by fun_prop),
    by simp, fun g hg => by
      have := (D.mem_Kω.1 hg).2
      rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this⟩

theorem ω_inertia {g : D.GK} (hg : g ∈ inertiaOff D.K.toSubgroup S) : D.ω g = 1 :=
  hg.elim fun w h => (D.mem_Kω.1 (D.K1_le_Kω (D.K1_unram w ⟨h.2, D.K_le_F g.2⟩))).2

theorem primitive_iff {k G : Type} [Field k] [CommGroup G] [TopologicalSpace G] {θ : Iwasawa k G} :
    IsPrimitive θ ↔ ¬ IsNilpotent θ := (IsNilpotent.map_iff (mapCoeff_injective (residue k).injective)).not

theorem primitive_prod {k G σ : Type} [Field k] [CharP k p] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Fintype σ]
    {θ : σ → Iwasawa k G} (h : ∀ i, IsPrimitive (θ i)) : IsPrimitive (∏ i, θ i) :=
  Finset.prod_induction _ _ (fun _ _ a b => isPrimitive_mul.2 ⟨a, b⟩) (.of_isUnit isUnit_one) fun i _ => h i

theorem primitive_of_dvd {A G : Type} [CommRing A] [IsLocalRing A] [CommGroup G] [TopologicalSpace G]
    {θ θ' : Iwasawa A G} (h : θ ∣ θ') (h' : IsPrimitive θ') : IsPrimitive θ := fun ⟨n, e⟩ =>
  h' ⟨n, zero_dvd_iff.1 (e ▸ pow_dvd_pow_of_dvd (map_dvd _ h) n)⟩

section
variable [IsFiniteZpModule p (Cl D.K.toSubgroup S)]

theorem isRep_twist {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep D.GK ι (ClassGroupIwasawaAlgebra D S)} (h : ρ.IsRep (ClassGroupIwasawaAlgebra D S) S) (k : ℕ) :
    (ρ.twist (tw D S k)).IsRep (ClassGroupIwasawaAlgebra D S) S := by
  refine h.twist ?_ fun g hg => Units.ext ?_
  · have : IsCont (ClassGroupIwasawaAlgebra D S) fun x => (univChar (ZMod p) (Cl D.K.toSubgroup S) x : ClassGroupIwasawaAlgebra D S) := isCont_char_iff.2 fun n => by
      obtain ⟨U, hU⟩ := adicCont_univChar (Cl D.K.toSubgroup S) _ (PComplete.mem_maximalIdeal p (ZMod p)) n
      rw [maximalIdeal_eq]
      exact Filter.mem_of_superset U.mem_nhds_one hU
    exact ((this.comp (toCl _ S).continuous).mul (.of_isLocallyConstant
      ((isLocallyConstant_ω D).comp fun u => ((u : ℤ) : ClassGroupIwasawaAlgebra D S) ^ k))).congr fun g => (coe_tw D k g).symm
  · rw [coe_tw, ω_inertia D hg, ← cl_coe, cl_eq_one_of_mem_I hg.choose_spec.1 hg.choose_spec.2]; simp

theorem isRep_tw (k : ℕ) : (MatRep.ofChar (tw D S k)).IsRep (ClassGroupIwasawaAlgebra D S) S :=
  isRep_twist D (.one (PComplete.mem_maximalIdeal p _)) k

theorem isRep_vbarUniversalTwist (hS : pPlaces p ⊆ S) (k : ℕ) : (D.VbarUniversalTwist (ZMod p) S k).IsRep (ClassGroupIwasawaAlgebra D S) S :=
  isRep_twist D (D.V_isRep 1 (PComplete.mem_maximalIdeal p _) (by simp) hS) k
end

def Nonzero (E : ImagQuad p) (k : ℕ) (S : Set (Place p)) : Prop :=
  IsPrimitive ((MatRep.ofChar (tw D S k)).SelmerDeterminant (ClassGroupIwasawaAlgebra D S) E S)

variable {D}

theorem Nonzero.mono {k : ℕ} (h : Nonzero D E k S) (hE : D.K ≤ E.E) (hS : IsLevel D.K S) (hT : D.IsGoodModulus T)
    (hST : S ⊆ T) : Nonzero D E k T := by
  have := zpFinite_proPClassGroup₂ hS.toIsPrimeSet
  have := zpFinite_proPClassGroup₂ hT.toIsPrimeSet
  have : CA.IsCNL (ClassGroupIwasawaAlgebra D S) := {}
  let π := Cl.map (le_refl D.K.toSubgroup) hST
  have h1 := (isRep_tw D (S := T) k).selmerDetGenerator_localHom (.xi hE hT.toIsLevel) (push (ZMod p) π : ClassGroupIwasawaAlgebra D T →+* ClassGroupIwasawaAlgebra D S)
  rw [show (MatRep.ofChar (tw D T k)).map (push (ZMod p) π : ClassGroupIwasawaAlgebra D T →+* ClassGroupIwasawaAlgebra D S) = .ofChar (tw D S k) by
    ext g i j
    have : π (toCl _ T g) = toCl _ S g := by simpa using Cl.map_cl le_rfl hST g.2
    simp [coe_tw, this]] at h1
  obtain ⟨n, v, hv⟩ := (hT.toIsPrimeSet.diff hS.stable).exists_reps
  choose φ hφ using fun i => Place.exists_isFrob D.K (v i)
  have h2 := Selmer.span_Xi_level D.p_ne_two hE hS hT.toIsLevel hST (isRep_tw D k) hv (φ := fun i => ⟨φ i, (hφ i).1⟩) hφ
  refine IsPrimitive.of_push π (primitive_of_dvd (h1.symm.dvd.trans (Ideal.span_singleton_le_span_singleton.1 h2.ge))
    (isPrimitive_mul.2 ⟨primitive_prod fun i => ?_, h⟩))
  have hp : v i ∉ pPlaces p := fun e => (hv.mem i).2 (hS.pPlaces_subset e)
  obtain ⟨_, hg⟩ := (D.good_iff hp (hφ i)).1 (hT.good _ (hv.mem i).1 hp)
  have := isPrimitive_aeval (A := ZMod p) (g := toCl D.K.toSubgroup S ⟨φ i, (hφ i).1⟩)
    (fun e => not_isOfFinOrder_of_isMulTorsionFree hg ((D.clToΓ hS.pPlaces_subset).toMonoidHom.isOfFinOrder e))
    (P := 1 - .X * .C (((D.ω (φ i) : ℤ) : ZMod p) ^ k))
    (Polynomial.map_ne_zero fun e => by simpa using congrArg (Polynomial.eval 0) e)
  simpa [coe_tw] using this

variable (D)

theorem exists_ker (a : D.Γ →ₜ* Multiplicative ℤ_[p]) : ∃ γ ≠ 1, a γ = 1 := by
  obtain ⟨g, b, -, hb⟩ := D.local_rank D.E.v_mem (n := 2) (by have := D.seven_le; omega)
  obtain ⟨i, j, hij, t, ht⟩ : ∃ i j, j ≠ i ∧ (a (D.toΓ (g i))).toAdd ∣ (a (D.toΓ (g j))).toAdd :=
    (ValuationRing.dvd_total _ _).elim (fun h => ⟨0, 1, by decide, h⟩) fun h => ⟨1, 0, by decide, h⟩
  have hC : IsClosed ((fun x => (a x).toAdd) '' {x | (b j x).toAdd = 0}) :=
    ((isClosed_eq (continuous_toAdd.comp (b j).continuous) continuous_const).isCompact.image
      (continuous_toAdd.comp a.continuous)).isClosed
  obtain ⟨x, hx, e⟩ : (a (D.toΓ (g i))).toAdd * t ∈ (fun x => (a x).toAdd) '' {x | (b j x).toAdd = 0} :=
    PadicInt.denseRange_natCast.induction_on t (hC.preimage (by fun_prop)) fun n =>
      ⟨D.toΓ (g i) ^ n, by simp [(hb _ _).2 hij], by simp [mul_comm]⟩
  exact ⟨x / D.toΓ (g j), fun h => (hb j j).1 (div_eq_one.1 h ▸ hx) rfl, by
    rw [map_div, div_eq_one]; exact e.trans ht.symm⟩

theorem ev_nonzero (hE : D.K ≤ E.E) (k : ℕ) : HoldsForLargeModuli D (Nonzero D E k) := by
  intro Z hZ
  obtain ⟨T, hT, -, h1, h2⟩ := MatRep.exists_not_isNilpotent_Xi (F := ZMod p) D.p_ne_two hE (isLevel_pPlaces _) hZ
    (D.ωK _ ^ k) ((isLocallyConstant_ω D).comp fun u => Units.map (Int.castRingHom (ZMod p)).toMonoidHom u ^ k)
    (fun g hg => by ext; simp [ω_inertia D hg]) (D.clToΓ le_rfl)
    (fun v hv => by
      obtain ⟨g, b, hg, hb⟩ := D.local_rank hv (n := 1) (by have := D.seven_le; omega)
      refine ⟨g 0, ⟨v.I_le_D (hg 0), (g 0).2⟩, fun e => (hb 0 0).1 ?_ rfl⟩
      rw [cl_coe, clToΓ_toCl] at e; rw [e, map_one])
    (fun γ => by
      obtain ⟨g, h1, h2, h3⟩ := D.exists_toΓ_eq γ
      exact ⟨g, h2, by ext; simp [(D.mem_Kω.1 (D.K1_le_Kω h1)).2], by simpa using h3⟩) (exists_ker D)
  have h3 : Nonzero D E k T := by
    rw [show (Units.map (algebraMap (ZMod p) (ClassGroupIwasawaAlgebra D T)).toMonoidHom).comp (D.ωK _ ^ k) = D.ωK _ ^ k by ext; simp] at h2
    exact primitive_iff.2 h2
  refine ⟨T \ pPlaces p, ⟨hT.toIsPrimeSet.diff (isLevel_pPlaces _).stable, fun w hw => ⟨?_, (h1 w hw).1, (h1 w hw).2.1⟩⟩,
    fun S hS e => h3.mono hE hT hS fun w hw => (em (w ∈ pPlaces p)).elim (hS.pPlaces_subset ·) fun hp => e ⟨hw, hp⟩⟩
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.K w
  exact ⟨hw.2, φ, hφ.mem_D, hφ.1, by simpa [cl_of_mem hφ.1] using (h1 w hw).2.2 φ hφ⟩

theorem ev_L2 (hE : D.K ≤ E.E) : HoldsForLargeModuli D fun S => ∀ k, ¬ IsNilpotent ((D.VbarUniversalTwist (ZMod p) S k).SelmerDeterminant (ClassGroupIwasawaAlgebra D S) E S) := by
  intro Z hZ
  obtain ⟨Q, hQ, h⟩ := (ev_nonzero D hE 0).and (ev_nonzero D hE 1) Z hZ
  refine ⟨Q, hQ, fun S hS e k => primitive_iff.1 ?_⟩
  have := zpFinite_proPClassGroup₂ hS.toIsPrimeSet
  have : CA.IsCNL (ClassGroupIwasawaAlgebra D S) := {}
  have hb := IsBalanced.xi hE hS.toIsLevel
  have hV := isRep_vbarUniversalTwist D hS.pPlaces_subset k
  have h1 := Selmer.selIdeal_prod D.p_ne_two hb hV (fun i : ZMod p => isRep_tw D (S := S) (k + i.val)) fun g =>
    (D.charpoly_smul_permutationModuleBar (tw D S k g : ClassGroupIwasawaAlgebra D S) g).trans (Finset.prod_congr rfl fun i _ => by
      rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, MatRep.ofChar_apply, coe_tw, coe_tw, coe_ωK,
        pow_add, mul_assoc])
  simp only [← hV.span_selDet hb, ← (isRep_tw D _).span_selDet hb, Ideal.prod_span_singleton] at h1
  refine primitive_of_dvd (Ideal.span_singleton_le_span_singleton.1 h1.ge) (primitive_prod fun i => ?_)
  rw [tw_mod]
  rcases Nat.mod_two_eq_zero_or_one (k + i.val) with e' | e' <;> rw [e']
  exacts [(h S hS e).1, (h S hS e).2]

theorem ev_large : HoldsForLargeModuli D D.IsLarge := fun Z hZ => by
  obtain ⟨Q, hQ, h⟩ := (ev_L1 D).and ((ev_L2 D (E := D.E) D.K_le_E).and (ev_L2 D (E := D.E.star) D.K_le_E)) Z hZ
  obtain ⟨Q', hQ', w, hw⟩ := exists_fresh_nonempty D hZ
  refine ⟨_, hQ.union hQ', fun S hS e => ?_⟩
  obtain ⟨e, e₁⟩ := Set.union_subset_iff.1 e
  refine ⟨hS, ⟨w, e₁ hw, (hQ'.2 w hw).1.1⟩, fun T hT e' => (h T hT (e.trans e')).1, ?_⟩
  rintro T hT e' _ (rfl | rfl)
  exacts [(h T hT (e.trans e')).2.1, (h T hT (e.trans e')).2.2]

end ArtinSoluble.R.Moduli
