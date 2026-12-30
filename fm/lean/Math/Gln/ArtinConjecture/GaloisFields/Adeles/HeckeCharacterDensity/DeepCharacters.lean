import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicHaarMeasure
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical NNReal
noncomputable section
namespace ArtinGaloisProofs.e_deep
open ArtinGaloisProofs.HeckeCharacterOfForm (uF R inR inR_cont one_at one_at_eq)

variable {F : Type} [Field F] [NumberField F]

theorem ad_t2 : T2Space (RamanujanSelberg.Ad F) :=
  haveI : T2Space (InfiniteAdeleRing F) := inferInstanceAs (T2Space (∀ w : InfinitePlace F, w.Completion))
  inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))

theorem small_unit (v : RamanujanSelberg.Pl F) {r : ℝ} (hr : 0 < r) :
    ∃ k : (v.adicCompletionIntegers F)ˣ, k ≠ 1 ∧ ‖(k : v.adicCompletion F) - 1‖ ≤ r := by
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  set a := FinitePlace.embedding v (algebraMap (𝓞 F) F p) with ha
  have ha1 : ‖a‖ < 1 := (FinitePlace.norm_lt_one_iff_mem F v p).2 hp
  have ha0 : a ≠ 0 := by simpa [ha] using hp0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hr one_pos) ha1
  rw [← norm_pow] at hn
  have hv : Valued.v (a ^ n) < 1 := by
    have h := hn.trans_le (min_le_right _ _)
    rw [FinitePlace.norm_def] at h
    norm_cast at h
    rw [← map_one (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v))] at h
    exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt.1 h
  have h1 : Valued.v (1 + a ^ n) = 1 := Valuation.map_one_add_of_lt _ hv
  have hne : (1 + a ^ n : v.adicCompletion F) ≠ 0 := fun e => by simp [e] at h1
  refine ⟨⟨⟨1 + a ^ n, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h1.le⟩,
    ⟨(1 + a ^ n)⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [map_inv₀, h1, inv_one])⟩,
    Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, fun e => ?_, ?_⟩
  · have h2 := congrArg (fun k : (v.adicCompletionIntegers F)ˣ => (k : v.adicCompletion F)) e
    simp [ha0] at h2
  · simpa using (hn.le.trans (min_le_left _ _))

theorem char_ne (v : RamanujanSelberg.Pl F) {u : (v.adicCompletionIntegers F)ˣ} (hu : u ≠ 1) :
    ∃ θ : (v.adicCompletionIntegers F)ˣ →* Circle, Continuous θ ∧ θ u ≠ 1 := by
  set γ := Valued.v ((u : v.adicCompletion F) - 1) with hγ
  have hγ0 : γ ≠ 0 := fun e => hu (Units.ext (Subtype.ext (sub_eq_zero.1 ((map_eq_zero _).1 e))))
  let I : Ideal (v.adicCompletionIntegers F) :=
    { carrier := {x | Valued.v (x : v.adicCompletion F) < γ}
      add_mem' := fun {x y} hx hy => by
        show Valued.v ((x : v.adicCompletion F) + (y : v.adicCompletion F)) < γ
        exact (Valuation.map_add _ _ _).trans_lt (max_lt (show Valued.v (x : v.adicCompletion F) < γ from hx) (show Valued.v (y : v.adicCompletion F) < γ from hy))
      zero_mem' := by simpa [zero_lt_iff] using hγ0
      smul_mem' := fun c x hx => by
        show Valued.v ((c : v.adicCompletion F) * x) < γ
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 c.2)).trans_lt hx }
  have hI : IsOpen (I : Set (v.adicCompletionIntegers F)) := by
    have e : (I : Set (v.adicCompletionIntegers F)) =
        {x : v.adicCompletionIntegers F | ‖(x : v.adicCompletion F)‖ < ‖(u : v.adicCompletion F) - 1‖} := by
      ext x
      show Valued.v _ < γ ↔ _
      rw [Set.mem_ofPred_eq, FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_lt_coe,
        (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt]
    rw [e]
    exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have : Finite (v.adicCompletionIntegers F ⧸ I) := AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup hI
  let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hfu : f u ≠ 1 := fun e => by
    have h : Valued.v (((u : v.adicCompletionIntegers F) - 1 : v.adicCompletionIntegers F) : v.adicCompletion F) < γ :=
      Ideal.Quotient.eq.1 (congrArg Units.val e : Ideal.Quotient.mk I u.val = Ideal.Quotient.mk I 1)
    exact lt_irrefl γ h
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((v.adicCompletionIntegers F ⧸ I)ˣ) ℂ hfu
  have hn : ∀ x, ‖(φ x : ℂ)‖ = 1 := fun x => Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one])
    (orderOf_pos x).ne'
  let θ : (v.adicCompletionIntegers F)ˣ →* Circle :=
    { toFun := fun x => ⟨φ (f x), mem_sphere_zero_iff_norm.2 (hn _)⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun x y => Circle.ext (show ((φ (f (x * y)) : ℂˣ) : ℂ) = (φ (f x) : ℂ) * (φ (f y) : ℂ) by simp) }
  refine ⟨θ, ?_, fun e => hφ (Units.ext (congrArg Subtype.val e))⟩
  refine continuous_of_continuousAt_one θ ?_
  have hN : {x : (v.adicCompletionIntegers F)ˣ | x.val - 1 ∈ I} ∈ 𝓝 1 :=
    (hI.preimage (Units.continuous_val.sub continuous_const)).mem_nhds (by simp)
  rw [ContinuousAt, map_one]
  refine tendsto_const_nhds.congr' (eventually_of_mem hN fun x hx => ?_)
  have : f x = 1 := Units.ext (Ideal.Quotient.eq.2 hx)
  exact Circle.ext (show (1 : ℂ) = (φ (f x) : ℂ) by rw [this]; simp)

def co (v : RamanujanSelberg.Pl F) : (R F)ˣ →* (v.adicCompletionIntegers F)ˣ :=
  Units.map (Pi.evalMonoidHom (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v)

theorem exists_deep (D : ArtinGalois.LocalGlobalCompatibilityInputs.Dens) (S : Finset (RamanujanSelberg.Pl F))
    (k : ∀ v : RamanujanSelberg.Pl F, (v.adicCompletionIntegers F)ˣ) (hk : ∀ v, k v ≠ 1) :
    ∃ χ, ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ ∧ ∀ v ∈ S, χ (Units.map inR (one_at v (k v))) ≠ 1 := by
  choose θ hc hθ using fun v => char_ne v (hk v)
  let T : Subgroup (R F)ˣ :=
    { carrier := {x | ∀ v, v ∉ S → co v x = 1}
      one_mem' := fun v _ => map_one _
      mul_mem' := fun hx hy v hv => by rw [map_mul, hx v hv, hy v hv, one_mul]
      inv_mem' := fun hx v hv => by rw [map_inv, hx v hv, inv_one] }
  have hco : ∀ v, Continuous (co (F := F) v) := fun v => Continuous.units_map _ (continuous_apply v)
  have hT : IsClosed (T : Set (R F)ˣ) := by
    show IsClosed {x : (R F)ˣ | ∀ v, v ∉ S → co v x = 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (hco v) continuous_const
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  let ι : T →* (RamanujanSelberg.Ad F)ˣ := (Units.map inR).comp T.subtype
  have ιc : Continuous ι := (Continuous.units_map _ inR_cont).comp continuous_subtype_val
  have hinj : Function.Injective ι := fun x y e => Subtype.ext (Units.ext (funext fun v =>
    Subtype.ext (congrArg (fun z : (RamanujanSelberg.Ad F)ˣ => z.val.2 v) e)))
  have := ad_t2 (F := F)
  let e := MonoidHom.ofInjective hinj
  let g : T →* Circle := ∏ v ∈ S, (θ v).comp ((co v).comp T.subtype)
  have gc : Continuous g := by
    have : (g : T → Circle) = fun x => ∏ v ∈ S, θ v (co v x.1) := funext fun x => by
      simp [g]
    rw [this]
    exact continuous_finsetProd _ fun v _ => (hc v).comp ((hco v).comp continuous_subtype_val)
  let ξ : ι.range →* Circle := g.comp e.symm.toMonoidHom
  have ec : Continuous e := ιc.subtype_mk _
  have sc := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) ec
  have ξc : Continuous ξ := by
    show Continuous (g ∘ ⇑e.toEquiv.symm)
    exact gc.comp sc
  have hB : (ι.range : Set (RamanujanSelberg.Ad F)ˣ) ⊆ ArtinGalois.LocalGlobalCompatibilityInputs.IdelesSupportedOn S := by
    rintro _ ⟨x, rfl⟩ v hv
    exact congrArg (fun z : (v.adicCompletionIntegers F)ˣ => (z : v.adicCompletion F)) (x.2 v hv)
  obtain ⟨χ, hχ, h⟩ := (D F S ι.range ξ hB ξc).2 (by rw [MonoidHom.coe_range]; exact isCompact_range ιc)
  refine ⟨χ, hχ, fun v hv => ?_⟩
  have hco' : ∀ w, co w (one_at v (k v)) = if h : w = v then h ▸ k v else 1 := fun w => by
    split_ifs with h
    · subst h; exact Units.ext (Pi.mulSingle_eq_same (M := fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) _ _)
    · exact Units.ext (Pi.mulSingle_eq_of_ne (M := fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) h _)
  let t : T := ⟨one_at v (k v), fun w hw => by rw [hco', dif_neg (by rintro rfl; exact hw hv)]⟩
  have ht : ξ (e t) = θ v (k v) := by
    simp only [ξ, g, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      MonoidHom.finsetProd_apply]
    rw [Finset.prod_eq_single v]
    · simp [t, hco']
    · intro w _ hw; simp [t, hco', hw]
    · exact fun h => absurd hv h
  have h' := (h (e t)).trans ht
  exact fun hh => hθ v (h'.symm.trans hh)

theorem heckeCharacter_local_ne_of_ne_one {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (v : RamanujanSelberg.Pl F) (u : (v.adicCompletion F)ˣ) (h : χ (uF v u) ≠ 1) :
    ArtinGaloisProofs.HeckeCharacterOfForm.toG χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 u)) ≠ ArtinGaloisProofs.HeckeCharacterOfForm.toG χ 1 := fun e => h (Circle.ext (by
  have h1 : ArtinGaloisProofs.HeckeCharacterOfForm.toG χ 1 = 1 := by simp [ArtinGaloisProofs.HeckeCharacterOfForm.toG]
  rw [h1] at e
  exact e.trans Circle.coe_one.symm))

end ArtinGaloisProofs.e_deep

set_option maxHeartbeats 800000 in
open ArtinGaloisProofs.e_deep ArtinGaloisProofs.HeckeCharacterOfForm in
theorem ArtinGalois.EN.nDeep_holds : ArtinGalois.EN.NDeep := by
  unfold ArtinGalois.EN.NDeep
  intro D H F _ _ S M
  have hq : ∀ v : RamanujanSelberg.Pl F, (0 : ℝ) < ((LocalCorrespondence.lf v).q : ℝ) ^ (-(M : ℤ)) := fun v =>
    zpow_pos (Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))) _
  choose k hk1 hk2 using fun v : RamanujanSelberg.Pl F => small_unit v (hq v)
  obtain ⟨χ, hχ, h⟩ := exists_deep D S k hk1
  let η : RamanujanSelberg.Form F := ⟨1, Nat.one_pos, toG χ, isCuspForm_formOfCharacter hχ⟩
  refine ⟨η, rfl, spherical_formOfCharacter hχ, fun v hv => ?_⟩
  refine ⟨Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) (k v), ?_, ?_⟩
  · exact hk2 v
  · show toG χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 _)) ≠ toG χ 1
    exact heckeCharacter_local_ne_of_ne_one v _ (by rw [← one_at_eq]; exact h v hv)
