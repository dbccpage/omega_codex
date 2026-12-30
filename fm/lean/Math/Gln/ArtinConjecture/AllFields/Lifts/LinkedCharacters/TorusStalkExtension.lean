import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.StalkRetractions
import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.IdealUnderRetraction
import Gln.ArtinConjecture.AllFields.Lifts.DirectSummands.SheetDefs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev CyclicPatchedModules MovedPoints
open DirectSummands (red)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O} {x : ArtinAllFields.Pt O Γ R} {I J : Ideal R}

theorem red_le : red p x I ≤ J ↔ I ≤ J ∧ (p : R) ∈ J ∧ ∀ g, IsOfFinOrder g → LocalRingTheory.ch x g - 1 ∈ J := by
  rw [red, sup_le_iff, sup_le_iff, and_assoc, Ideal.span_singleton_le_iff_mem, tors, ArtinAllFields.Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff]; rfl

variable (x I) in
theorem red_ge : I ≤ red p x I ∧ (p : R) ∈ red p x I ∧ ∀ g, IsOfFinOrder g → LocalRingTheory.ch x g - 1 ∈ red p x I := red_le.1 le_rfl

theorem red_map (f : R →+* R') : (red p x I).map f = red p (x.map f) (I.map f) := by
  simp only [red, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]; try rfl

theorem red_sup : red p x (I ⊔ J) = red p x I ⊔ J := by rw [red, sup_right_comm I, sup_right_comm _ J, red]

variable (x) in
theorem tors_le (hp : (p : R) ∈ I) : (tors O Γ).map x ≤ I.radical := le_sup_right.trans <| (red_le (I := ⊥)).2 ⟨bot_le, Ideal.le_radical hp, fun t f => by
  have : Finite (Subgroup.zpowers t) := f.finite_zpowers
  obtain ⟨k, e⟩ := LocalRingTheory.isPGroup (p := p) (Subgroup.zpowers t).subtype (fun _ k => Subtype.ext k) ⟨t, Subgroup.mem_zpowers t⟩
  exact ⟨_, LocalRingTheory.root_mem (k := k) Fact.out hp (by rw [← map_pow, show t ^ p ^ k = 1 from congrArg Subtype.val e, map_one])⟩⟩

variable [IsCNL R] [IsCNL R'] [PComplete p R] {y y' : (ℕ → Iwasawa O Γ) →+* R} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {δ : S.Tor (n + 1) →ₜ* Γ}

theorem ideal_eq (H : Pa.Imports) (hS : S.Ample) (par : IsPar δ) (hw : ∀ m, AllLetters (w m)) {e j v v'} (d : OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) j I v) (ne : I ≠ ⊤)
    (d' : OperatorCalculus.Defines y' (maximalIdeal R) (Pa.onSeq δ e w) j J v') (res : ∀ f, residue R (y f) = residue R (y' f))
    (tor : ∀ t, LocalRingTheory.ch (base y) (δ t) = LocalRingTheory.ch (base y') (δ t)) : I = J := by
  obtain ⟨ρ, hρ⟩ := par
  have := MovedPoints.charP (PComplete.mem_maximalIdeal p R)
  let μ : Γ × Γ →ₜ* Γ := .fst _ _ * .snd _ _
  obtain ⟨Y, ⟨a, b⟩, -⟩ := patch_lift residue_surjective ((patch O (Γ × Γ)).comp (.pi p _ ℕ)) ((LocalRingTheory.ch (base y)).coprod (LocalRingTheory.ch (base y'))) ((residue R).comp (movedPointPullback y μ))
    fun g => show residue R (base y (push O μ (of O g))) = residue R (base y (of O g.1) * base y' (of O g.2)) by
      rw [push_of, show μ g = g.1 * g.2 from rfl]; simp only [map_mul]; exact congrArg _ (res _)
  have rs {φ : Γ →ₜ* Γ × Γ} (h : μ.comp φ = .id _) (f) : residue R (movedPointPullback Y φ f) = residue R (y f) := (RingHom.congr_fun b _).trans
    (congrArg (residue R ∘ y) (funext fun m => show push O μ (push O φ _) = _ by rw [push_push', h, push_id]))
  have key {φ : Γ →ₜ* Γ × Γ} (h : μ.comp φ = .id _) (k : (ContinuousMonoidHom.inl Γ Γ).comp δ = φ.comp δ) {z I v} (d : OperatorCalculus.Defines z (maximalIdeal R) (Pa.onSeq δ e w) j I v)
      (res : ∀ f, residue R (y f) = residue R (z f)) (c : ∀ g, LocalRingTheory.ch (base y) (φ g).1 * LocalRingTheory.ch (base y') (φ g).2 = LocalRingTheory.ch (base z) g) :
      ∃ v, OperatorCalculus.Defines Y (maximalIdeal R) (Pa.onSeq ((ContinuousMonoidHom.inl Γ Γ).comp δ) e fun m => pz φ (w m)) j I v := by
    obtain rfl : movedPointPullback Y φ = z := patch_ext residue_surjective ((patch O Γ).comp (.pi p _ ℕ))
      (fun g => show base Y (push O φ (of O g)) = _ by rw [push_of]; exact (a _).trans (c g)) fun f => (rs h f).trans (res f)
    obtain ⟨L, hL⟩ : ∃ L : OperatorCalculus.Lift ((push O φ).toRingHom.compLeft ℕ) _ _, L.map (Pa.onSeq δ e w) = Pa.onSeq ((ContinuousMonoidHom.inl Γ Γ).comp δ) e fun m => pz φ (w m) := by
      obtain ⟨L, h, -⟩ := ((H.ample hS Γ).basic δ _ (isSupport_ends e)).ext φ _ k
      obtain ⟨M, hM⟩ := OperatorCalculus.Lift.exists_pi (Y := fun _ : ℕ => (Pa.ch δ).Y (S.ends e _)) id fun _ => L
      refine ⟨M, (hM _).trans (congrArg _ (funext fun m => ?_))⟩
      simp only [Patched.on, Chains.word, map_list_prod, List.map_map]
      exact congrArg _ (List.map_congr_left fun l hl => h S le_rfl l (hw m l hl))
    rw [← hL]; exact defines_lift L d
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ →ₜ* Γ × Γ, ∀ g, φ g = (δ (ρ g), g / δ (ρ g)) := ⟨(δ.comp ρ).prod (.id Γ / δ.comp ρ), fun _ => rfl⟩
  have h₁ : μ.comp (.inl _ _) = .id _ := DFunLike.ext _ _ mul_one
  have h₂ : μ.comp φ = .id _ := DFunLike.ext _ _ fun g => (congrArg μ (hφ g)).trans (mul_div_cancel _ _)
  obtain ⟨_, d⟩ := key h₁ rfl d (fun _ => rfl) (by simp)
  obtain ⟨_, d'⟩ := key h₂ (DFunLike.ext _ _ (by simp [hφ, hρ])) d' res fun g => by rw [hφ, tor, ← map_mul, mul_div_cancel]
  exact defines_unique (defines_congr (w := Pa.onSeq _ e fun m => pz φ (w m)) d ne (null_words le_rfl ((Pa.ch _).Z _ S) fun m =>
    List.forall₂_map_right_iff.2 <| List.forall₂_map_left_iff.2 <| List.forall₂_same.2 fun l k =>
      H.Z_sub_mem hS (isSupport_ends e) le_rfl (PolarWords.letter_push _ (hw m l k)) (PolarWords.letter_push φ (hw m l k)) fun g =>
        (RingHom.sub_mem_ker_iff _).2 ((rs h₁ fun _ => l g).trans (rs h₂ fun _ => l g).symm))).choose_spec d'

variable [FFinite p R]

theorem isCohenMacaulay_of_pEtale (et : PEtale p x) : IsCM R := et.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p R))

theorem isStalk (et : PEtale p x) : IsStalk p x (residue R) := ⟨‹_›, residue_surjective, et, et.flat (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p R))⟩

theorem red_ne (ne : I ≠ ⊤) : red p x I ≠ ⊤ := have hp := PComplete.mem_maximalIdeal p R
  ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (red_le.2 ⟨le_maximalIdeal ne, hp, fun _ => CyclicPatchedModules.Sd.tors_mem hp _⟩)

variable (O Γ) in
theorem regular_tors : IsRegularLocalRing (Iwasawa O Γ ⧸ tors O Γ) ∧ ringKrullDim (Iwasawa O Γ ⧸ tors O Γ) = ringKrullDim O + BaseChange₃.UnitsAndCharacters.rk Γ ℤ_[p] ∧
    (p : Iwasawa O Γ) ∉ tors O Γ ⊔ maximalIdeal _ ^ 2 := by
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O) _ (by simp) (maximalIdeal O).IsPrincipal (by simp)).2 ⟨_, IsCoef.maximalIdeal_eq⟩
  let T := Multiplicative (Fin 0 → ℤ_[p])
  obtain ⟨m, c, su, -, -, ct, k⟩ := CyclicPatchedModules.Sd.exists_free (p := p) (Γ := Γ) (G := T) (U := T) 1 1 1 1 (fun _ => Subsingleton.elim _ _) (fun _ => rfl) fun _ => Subsingleton.elim _ _
  obtain ⟨c, su, k⟩ : ∃ c : Γ →ₜ* Multiplicative (Fin m → ℤ_[p]), Function.Surjective c ∧ ∀ g, c g = 1 ↔ IsOfFinOrder g :=
    ⟨(ContinuousMonoidHom.snd _ _).comp c, Prod.snd_surjective.comp su, fun g => ⟨fun e => by simpa using k g (Prod.ext (Subsingleton.elim _ _) e),
      fun f => by simpa using congrArg Prod.snd (ct g f)⟩⟩
  have e := ((Ideal.quotientKerAlgEquivOfSurjective (push_surjective (A := O) su)).symm.toRingEquiv.trans
    (Ideal.quotEquivOfEq (J := tors O Γ) ((ker_push c).trans (congrArg _ (Set.ext k)))))
  have rk : BaseChange₃.UnitsAndCharacters.rk (Multiplicative (Fin m → ℤ_[p])) ℤ_[p] = BaseChange₃.UnitsAndCharacters.rk Γ ℤ_[p] := by
    refine LinearEquiv.finrank_eq (.ofBijective ((LinearMap.funLeft ℤ_[p] ℤ_[p] c).restrict (p := BaseChange₃.UnitsAndCharacters.Ch _ ℤ_[p]) (q := BaseChange₃.UnitsAndCharacters.Ch Γ ℤ_[p]) fun χ h a b => (congrArg χ (map_mul c a b)).trans (h _ _))
      ⟨fun a b e => Subtype.ext (su.injective_comp_right (congrArg Subtype.val e)), fun ⟨χ, h⟩ => ?_⟩)
    obtain ⟨ψ, rfl⟩ := (Function.factorsThrough_iff (f := c) χ).1 fun a b e => by
      obtain ⟨n, n0, z⟩ := ((k (a / b)).1 (by simp [e])).exists_pow_eq_one
      have := congrArg χ z
      rw [BaseChange₃.UnitsAndCharacters.additiveCharacter_pow h, BaseChange₃.UnitsAndCharacters.additiveCharacter_one h] at this
      simpa [show χ (a / b) = 0 by simpa [n0.ne'] using this] using h (a / b) b
    exact ⟨⟨ψ, su.forall₂.2 fun a b => by simpa using h a b⟩, rfl⟩
  refine ⟨.of_ringEquiv e, by rw [← e.ringKrullDim, BaseChange₃.ringKrullDim_iwasawa O (.refl _), ← rk, BaseChange₃.UnitsAndCharacters.rk_free (.id ℤ_[p]), Fintype.card_fin], fun h => ?_⟩
  have := IsLocalHom.of_surjective (aug O Γ).toRingHom fun a => ⟨_, (aug O Γ).commutes a⟩
  have := sup_le (c := (maximalIdeal O ^ 2).comap (aug O Γ).toRingHom) (Ideal.span_le.2 (by rintro _ ⟨g, -, rfl⟩; simp))
    (maximalIdeal_comap (aug O Γ).toRingHom ▸ Ideal.le_comap_pow _ 2) h
  rw [Ideal.mem_comap, map_natCast, IsCoef.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  exact absurd ((pow_dvd_pow_iff (n := 2) (m := 1) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (PComplete.mem_maximalIdeal p O)).1 (by rwa [pow_one])) (by decide)

theorem regular_bot (et : PEtale p x) : IsRegularLocalRing (R ⧸ red p x ⊥) := by
  have e : red p x ⊥ = (tors O Γ ⊔ Ideal.span {(p : Iwasawa O Γ)}).map x := by rw [red, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, bot_sup_eq, sup_comm]
  rw [e]
  exact regular_map et (Common.regular_cut (regular_tors O Γ).1 (PComplete.mem_maximalIdeal p _) (regular_tors O Γ).2.2) (e ▸ red_ne bot_ne_top)

theorem dim_cut {a : R} (ne : I ≠ ⊤) (h : Reg I a) (m : a ∈ maximalIdeal R) : ringKrullDim (R ⧸ I ⊔ Ideal.span {a}) + 1 = ringKrullDim (R ⧸ I) := by
  have := LocalRingTheory.loc_quot ne
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  rw [← (DoubleQuot.quotQuotEquivQuotSup I _).ringKrullDim, Ideal.map_span, Set.image_singleton]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_left.2 (Ideal.Quotient.mk_surjective.forall.2 fun z k =>
    Ideal.Quotient.eq_zero_iff_mem.2 (h z (Ideal.Quotient.eq_zero_iff_mem.1 k)))) (map_nonunit _ _ m)

theorem reg_coord {a : R} (h : IsRegularLocalRing (R ⧸ I)) (n : a ∉ I ⊔ J) : Reg I a :=
  fun _ k => ((Common.isPrime_of_regular h).mem_or_mem k).resolve_left (mt Ideal.mem_sup_left n)

variable (x) in
theorem dim_red (ne : I ≠ ⊤) (h : Reg I p) : ringKrullDim (R ⧸ red p x I) + 1 = ringKrullDim (R ⧸ I) := by
  rw [← dim_cut ne h (PComplete.mem_maximalIdeal p R), ringKrullDim_quotient, ringKrullDim_quotient, red, PrimeSpectrum.zeroLocus_sup (I ⊔ _),
    Set.inter_eq_left.2 ((PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).2 (tors_le x OneModule₂.self_mem))]

variable (O Γ) in
theorem dim_iwasawa : ringKrullDim (Iwasawa O Γ) = ringKrullDim O + BaseChange₃.UnitsAndCharacters.rk Γ ℤ_[p] := by
  obtain ⟨r, d, n⟩ := regular_tors O Γ
  rw [← d, ← dim_cut (Common.isPrime_of_regular r).ne_top (reg_coord r n) (PComplete.mem_maximalIdeal p _), ← (RingEquiv.quotientBot (Iwasawa O Γ)).ringKrullDim,
    ← dim_red (RingHom.id (Iwasawa O Γ)) bot_ne_top LocalRingTheory.reg_iwasawa, red, Ideal.map_id, bot_sup_eq, sup_comm]

theorem regular_global (hS : S.Ample) (par : IsPar δ) (et : PEtale p x) (le : LocalRingTheory.AugmentationIdeal₃ (LocalRingTheory.onU δ x) ≤ maximalIdeal R) (h : IsRegularLocalRing (R ⧸ red p x I))
    (inv : ∀ s : R →+* R, (∀ t, s (LocalRingTheory.ch x (δ (S.trunc n t))) = LocalRingTheory.ch x (δ (S.trunc n t))) → (∀ r, residue R (s r) = residue R r) → I ≤ I.comap s) :
    IsRegularLocalRing (R ⧸ red p x (I ⊔ LocalRingTheory.AugmentationIdeal₃ (LocalRingTheory.onU δ x))) := by
  obtain ⟨ρ, hρ⟩ := par
  obtain ⟨r, hr⟩ := LocalRingTheory.exists_retraction hS.hypU
  obtain ⟨a, b, c⟩ := red_ge x I
  have m := sup_le (le_maximalIdeal (Common.isPrime_of_regular h).ne_top) le
  have ne := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' m
  obtain ⟨s, e, k⟩ := exists_kill (χ := LocalRingTheory.ch x) (Common.isPatch et) (.mk' (fun g => δ (S.emb (Fin.last n) (r (ρ g (Fin.last n))))) (by simp)) (Ideal.mem_sup_left b) ne
    fun _ => Ideal.mem_sup_right (LocalRingTheory.sub_one_mem_augmentationIdeal (LocalRingTheory.onU δ x) _)
  rw [red_sup]
  refine regular_retract s (sup_le (red_le.2 ⟨(inv s (by simp [e, hρ]; simp [Sd.trunc_apply]) fun r => (Ideal.Quotient.eq.2 (m (k r))).symm).trans (Ideal.comap_mono a),
    by simpa, fun g f => ?_⟩) (LocalRingTheory.AI_le_iff_sub_one_mem.2 fun a => by simp [LocalRingTheory.onU, e, hρ, Sd.emb_apply, hr])) k ne le_sup_left h
  rw [Ideal.mem_comap, map_sub, map_one, e, div_eq_mul_inv]; exact c _ (f.mul (MonoidHom.isOfFinOrder _ f).inv)

theorem extended [PerfectField (ResidueField R)] [FFinite p R'] [PComplete p R'] (H : Pa.Imports) (hS : S.Ample) (par : IsPar δ) (et : PEtale p (base y))
    (hw : ∀ m, AllLetters (w m)) {e j v} (d : OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) j J v) (h : DirectSummands.Sheet δ (base y) J) {x₀ : ArtinAllFields.Pt O _ R'} (et₀ : PEtale p x₀)
    {ι : R' →+* R} (su : Function.Surjective ((residue R).comp ι)) (comm : x₀.map ι = (base y).pull δ) : ∃ I, DirectSummands.Sheet (.id _) x₀ I ∧ J = I.map ι := by
  have hp := PComplete.mem_maximalIdeal p R
  have := MovedPoints.charP hp
  have := IsLocalHom.of_surjective _ su
  have loc := isLocalHom_of_comp ι (residue R)
  have ⟨ρ, hρ⟩ := par
  have cm (t) : ι (LocalRingTheory.ch x₀ t) = LocalRingTheory.ch (base y) (δ t) := (RingHom.congr_fun comm (of O t)).trans (congrArg (base y) (push_of ..))
  have T : LocalRingTheory.Tower p (LocalRingTheory.ch (base y)) (LocalRingTheory.ch x₀) ι δ.toMonoidHom := ⟨Common.isPatch et, Common.isPatch et₀, cm, hp⟩
  obtain ⟨r, res, rχ⟩ := exists_twist su T.up ((LocalRingTheory.ch x₀).comp ρ.toMonoidHom) (residue R)
  have ri : ∀ a, r (ι a) = a := RingHom.congr_fun (patch_ext su T.down (x := r.comp ι) (y := .id _)
    (fun t => by simpa [cm, hρ] using rχ (δ t)) fun a => RingHom.congr_fun res (ι a))
  have eq := ideal_eq H hS par hw d h.cyc.ne (d.map (n := 1) (ι.comp r) ((pow_one _).trans_le (Ideal.map_le_of_le_comap fun a m =>
    (residue_eq_zero_iff _).1 ((RingHom.congr_fun res a).trans ((residue_eq_zero_iff _).2 m))))) (fun _ => (RingHom.congr_fun res _).symm)
    fun t => show _ = ι (r (LocalRingTheory.ch (base y) (δ t))) by rw [← cm, ri]
  rw [← Ideal.map_map] at eq
  generalize J.map r = I at eq; subst eq
  have dn : I.map ι ≤ I.comap r := Ideal.map_le_of_le_comap fun a m => by simpa [ri]
  have ne : I ≠ ⊤ := fun e => h.cyc.ne (by rw [e, Ideal.map_top])
  have fl := (T.flat_cm ρ.toMonoidHom hρ).1
  have := isCohenMacaulay_of_pEtale et₀
  have c : IsCM (R' ⧸ I) := by
    have := LocalRingTheory.loc_quot ne; have := LocalRingTheory.loc_quot h.cyc.ne
    have l := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I.map ι))
    refine ((LocalRingTheory.cm_iff (f := Ideal.quotientMap (I.map ι) ι Ideal.le_comap_map) ?_ ⟨Ideal.Quotient.mk_surjective.forall.2 fun a u => (loc.1 a (l.1 _ u)).map _⟩).1 h.cyc.cm).1
    algebraize [ι]
    exact RingHom.flat_algebraMap_iff.2 (.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).toLinearEquiv)
  obtain ⟨a₁, a₂, a₃⟩ := red_ge (base y) (I.map ι)
  obtain ⟨b₁, b₂, b₃⟩ := red_ge x₀ I
  refine ⟨I, ⟨⟨ne, c, fun a m => by simpa [ri] using dn (h.cyc.reg (ι a) (by simpa using Ideal.mem_map_of_mem ι m)), ?_, LocalRingTheory.height_map fl c h.cyc.ne ▸ h.cyc.height⟩,
    regular_down ri (red_le.2 ⟨Ideal.map_le_iff_le_comap.1 a₁, by simpa, fun t f => by simpa [cm] using a₃ _ (δ.toMonoidHom.isOfFinOrder f)⟩)
      (red_le.2 ⟨dn.trans (Ideal.comap_mono b₁), by simpa, fun g f => ?_⟩) h.smooth⟩, rfl⟩
  · obtain ⟨f, fl, hf⟩ := h.cyc.flat
    simp only [ArtinAllFields.Pt.chr_pull] at hf ⊢
    replace hf (t) := (hf t).trans (congrArg _ (cm t).symm)
    refine ⟨(Ideal.quotientMap I r dn).comp f, LocalRingTheory.flat_retract (Ideal.quotientMap _ ι Ideal.le_comap_map) (Ideal.quotientMap I r dn)
      (Ideal.Quotient.mk_surjective.forall.2 (by simp [ri])) ?_, fun t => by rw [RingHom.comp_apply, hf, Ideal.quotientMap_mk, ri]; rfl⟩
    convert fl
    exact MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext (QuotientGroup.mk_surjective.forall.2 fun t => by simp [hf, ri]))
  · rw [Ideal.mem_comap, map_sub, map_one, rχ g ((Ideal.Quotient.eq.2 (CyclicPatchedModules.Sd.tors_mem hp _ f)).trans
      (Ideal.Quotient.eq.2 (CyclicPatchedModules.Sd.tors_mem hp (ι.toMonoidHom.comp ((LocalRingTheory.ch x₀).comp ρ.toMonoidHom)) f)).symm)]
    exact b₃ _ (ρ.toMonoidHom.isOfFinOrder f)

end ArtinAllFields.GaloisLifts.LinkedCharacters
