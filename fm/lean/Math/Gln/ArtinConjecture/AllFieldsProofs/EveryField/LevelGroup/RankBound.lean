import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Coordinates
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LevelGroupCoordinates
open ArtinSoluble Module ArtinAllFields
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem two_le_finrank_cocycles (T : F.Lev) :
    2 ≤ finrank ℚ_[p] ((1 : MatRep F.G Unit ℚ_[p]).cocycles ℤ_[p] T.set) := by
  classical
  have : CA.IsCNL ℤ_[p] := {}
  have hρ : (1 : MatRep F.G Unit ℚ_[p]).IsRep ℤ_[p] T.set :=
    ⟨PadicInt.p_nonunit, fun i j => IsCont.const _, fun _ _ => rfl⟩
  have hK : TotallyComplex F.G := ArtinAllFields.BaseChange₃.UnitsAndCharacters.complex F
  have hS := T.isLevel
  obtain ⟨k, v, hv⟩ := hS.toIsPrimeSet.exists_reps
  have st : IsStable F.G (∅ : Set (Place p)) := fun _ _ _ h => h.elim
  have hv0 : IsReps F.G (∅ : Set (Place p)) (Empty.elim : Empty → Place p) :=
    ⟨fun i => i.elim, fun _ h => h.elim, fun i => i.elim⟩
  have hv' : IsReps F.G (T.set \ ∅) v := by rwa [Set.sdiff_empty]
  have H := Selmer.finrank_Sel F.odd hK hS st (Set.empty_subset _) hρ hv0 hv'
  have hinv : (1 : MatRep F.G Unit ℚ_[p]).lin.invariants = ⊤ :=
    eq_top_iff.2 fun x _ g => by simp [MatRep.lin]
  have hi : finrank ℚ_[p] ((1 : MatRep F.G Unit ℚ_[p]).tate ℤ_[p]).lin.invariants ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  have hfin := Selmer.finite_cocycles hK hS hρ
  have hle : finrank ℚ_[p] ((1 : MatRep F.G Unit ℚ_[p]).SelmerClasses ℤ_[p] T.set ∅) ≤
      finrank ℚ_[p] ((1 : MatRep F.G Unit ℚ_[p]).cocycles ℤ_[p] T.set) := by
    refine (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono ?_)
    exact inf_le_left
  have hd : 2 ≤ F.d := ArtinAllFields.BaseChange₃.UnitsAndCharacters.two_le_d F
  have hidx : F.G.index / 2 = F.d := by
    rw [← Subgroup.relIndex_mul_index (H := F.G) (K := E.E) F.le, E.index_eq, Fld.d]; omega
  rw [hinv, finrank_top] at H
  simp only [Fintype.sum_empty, Fintype.card_unit, finrank_fintype_fun_eq_card, mul_one, add_zero] at H
  refine hd.trans ?_
  refine le_trans ?_ hle
  refine Nat.le_of_add_le_add_right (le_of_le_of_eq ?_ H.symm)
  refine (Nat.add_le_add_left hi _).trans ?_
  rw [← hidx]
  change F.G.index / 2 + 1 ≤ _ + 1 + F.G.index / 2
  omega

theorem two_le_rk (T : F.Lev) : 2 ≤ ArtinAllFields.BaseChange₃.UnitsAndCharacters.rk T.LevelClassGroup ℤ_[p] := by
  rw [← ArtinAllFields.BaseChange₃.UnitsAndCharacters.finrank_eq_rk]
  set C := (1 : MatRep F.G Unit ℚ_[p]).cocycles ℤ_[p] T.set
  obtain ⟨e, he⟩ := exists_linearIndependent_of_le_finrank (R := ℚ_[p]) (M := C) (two_le_finrank_cocycles T)
  have key : ∀ h : C, ∃ c : ℚ_[p], c ≠ 0 ∧ ∃ η ∈ T.homs ℤ_[p], ∀ g, (η g : ℚ_[p]) = c * h.1 g () := by
    rintro ⟨h, hh⟩
    obtain ⟨hm, ⟨N, hN, hmem, hc⟩, hu⟩ := hh
    obtain ⟨s, hs⟩ := hN
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ N, ‖x ()‖ ≤ (p : ℝ) ^ M := by
      obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ s, ‖x ()‖ ≤ (p : ℝ) ^ M := by
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (∑ x ∈ s, ‖x ()‖) hp1
        exact ⟨M, fun x hx => (Finset.single_le_sum (f := fun x : Unit → ℚ_[p] => ‖x ()‖) (fun _ _ => norm_nonneg _) hx).trans hM.le⟩
      refine ⟨M, fun x hx => ?_⟩
      rw [← hs] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hM x hx
      | zero => simp
      | add a b _ _ ha hb => exact (Padic.nonarchimedean _ _).trans (max_le ha hb)
      | smul a x _ hx =>
        rw [show (a • x) () = (a : ℚ_[p]) * x () from rfl, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans hx
    have hc0 : ((p : ℚ_[p]) ^ M) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have hb : ∀ x ∈ N, ‖(p : ℚ_[p]) ^ M * x ()‖ ≤ 1 := fun x hx => by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      exact inv_mul_le_one_of_le₀ (hM x hx) (by positivity)
    obtain ⟨η, hη⟩ : ∃ η : F.G → ℤ_[p], ∀ g, (η g : ℚ_[p]) = (p : ℚ_[p]) ^ M * h g () :=
      ⟨fun g => ⟨_, hb _ (hmem g)⟩, fun g => rfl⟩
    refine ⟨_, hc0, η, ?_, hη⟩
    refine T.mem_homs_padic.2 ⟨fun a b => Subtype.ext ?_, ?_, fun w hw g hg => Subtype.ext ?_⟩
    · have := congrFun (hm a b) ()
      simp [MatRep.lin] at this
      simp [hη, this, mul_add]
    · refine continuous_iff_continuousAt.2 fun g => ?_
      refine Metric.tendsto_nhds.2 ?_
      intro ε hε
      obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
      filter_upwards [hc n g] with g' hg'
      refine lt_of_le_of_lt ?_ hn
      rw [dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub, hη, hη]
      rw [← mul_sub, ← Pi.sub_apply]
      refine Submodule.smul_induction_on (p := fun x => ‖(p : ℚ_[p]) ^ M * x ()‖ ≤ _) hg' (fun a ha x hx => ?_) fun x y hx hy => ?_
      · rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
          ← PadicInt.norm_le_pow_iff_mem_span_pow] at ha
        rw [show (a • x) () = (a : ℚ_[p]) * x () from rfl, mul_left_comm, norm_mul]
        exact (mul_le_mul ha (hb x hx) (norm_nonneg _) ((norm_nonneg _).trans ha)).trans (mul_one _).le
      · rw [Pi.add_apply, mul_add]
        exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
    · simp [hη, show h g = 0 from hu g ⟨w, hw, hg⟩]
  choose c hc η hη e' using key
  have : Module.Finite ℤ_[p] (T.homs ℤ_[p]) := T.finite_homs_of inferInstance
  refine (LinearIndependent.fintype_card_le_finrank (R := ℤ_[p]) (b := fun i : Fin 2 => (⟨η (e i), hη (e i)⟩ : T.homs ℤ_[p])) ?_).trans' (by simp)
  refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
  have z : ∑ i, ((a i : ℚ_[p]) * c (e i)) • e i = 0 := by
    refine Subtype.ext (funext fun g => funext fun u => ?_)
    have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (congrFun (congrArg Subtype.val ha) g)
    simpa [Finset.sum_apply, e', mul_assoc] using this
  have := Fintype.linearIndependent_iff.1 he _ z i
  simpa [hc] using this

theorem exists_free (T : F.Lev) : ∃ r ≥ 2, ∃ f : T.LevelClassGroup →ₜ* Multiplicative (Fin r → ℤ_[p]),
    Function.Surjective f ∧ ∀ g, f g = 1 ↔ IsOfFinOrder g := by
  obtain ⟨r, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) T.LevelClassGroup
  have ht : ArtinAllFields.BaseChange₃.UnitsAndCharacters.rk (CommGroup.torsion T.LevelClassGroup) ℤ_[p] = 0 :=
    ArtinAllFields.BaseChange₃.UnitsAndCharacters.rk_zero fun χ hχ x =>
      ((ArtinAllFields.BaseChange₃.UnitsAndCharacters.additiveCharacterHom hχ).isOfFinOrder (by have := IsFiniteZpModule.finite_torsion (p := p) (G := T.LevelClassGroup); exact isOfFinOrder_of_finite x)).eq_one'
  have h2 := two_le_rk T
  have : IsFiniteZpModule p (CommGroup.torsion T.LevelClassGroup) := .subgroup _ IsFiniteZpModule.isClosed_torsion
  rw [ArtinAllFields.BaseChange₃.UnitsAndCharacters.rk_congr e.toMulEquiv, ArtinAllFields.BaseChange₃.UnitsAndCharacters.rk_prod, ArtinAllFields.BaseChange₃.UnitsAndCharacters.rk_free (.id _), ht, zero_add] at h2
  refine ⟨r, h2, (ContinuousMonoidHom.snd _ _).comp (.toContinuousMonoidHom e),
    fun a => ⟨e.symm (1, a), congrArg Prod.snd (e.apply_symm_apply _)⟩, fun g => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have k := he (e g).1
    rw [← show (e g).2 = 1 from h, e.symm_apply_apply] at k
    exact k ▸ (e g).1.2
  · exact (((ContinuousMonoidHom.snd _ _).comp (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.isOfFinOrder h).eq_one'

end ArtinAllFieldsProofs.LevelGroupCoordinates
