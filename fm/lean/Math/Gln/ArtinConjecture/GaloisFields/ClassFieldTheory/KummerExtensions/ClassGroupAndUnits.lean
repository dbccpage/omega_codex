import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.FrobeniusInertiaGalois₂ IsDedekindDomain
open scoped NumberField Pointwise nonZeroDivisors
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SUnitsClassRepresentatives
variable {p : ℕ} [Fact p.Prime]

theorem field_of (F : LimitField p) (hF : IsFixedField F.toSubgroup) :
    ∃ (k : Fld) (_ : NumberField k), ∀ g : 𝔾 p, g ∈ F ↔ toAbsoluteGalois p g ∈ Gal k := by
  have e : ∀ g : 𝔾 p, g ∈ F ↔ toAbsoluteGalois p g ∈ F.toSubgroup.map (toAbsoluteGalois p).toMonoidHom := by
    refine fun g => ⟨fun h => ⟨g, h, rfl⟩, ?_⟩
    rintro ⟨x, hx, e⟩
    have h1 : toAbsoluteGalois p (x⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, ← show toAbsoluteGalois p x = toAbsoluteGalois p g from e, inv_mul_cancel]
    have := mul_mem hx (hF _ h1)
    rwa [mul_inv_cancel_left] at this
  have ho : IsOpen (F.toSubgroup.map (toAbsoluteGalois p).toMonoidHom : Set GQ) := by
    rw [← ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage]
    convert F.isOpen
    ext g
    exact (e g).symm
  obtain ⟨k, hk, ek⟩ := ArtinSoluble.GQ.exists_field ho
  exact ⟨k, { to_finiteDimensional := hk }, fun g => by rw [ek]; exact e g⟩

theorem fixed_decomp {w : Place p} (h : ArtinGalois.ReciprocityTheoremAssembly.SIn) (hw : w.IsFixed) :
    ∃ (v : QPlace) (g : 𝔾 p), toAbsoluteGalois p g = 1 ∧ w = g • Place.ofQ p v := by
  obtain ⟨v, -, ⟨g, hg, e⟩, -⟩ := h.Place_IsFixed_exists_qPlace hw
  exact ⟨v, g, hg, e⟩

theorem ofQ_smul (σ : GQ) (q : QPlace) : ofAbsGaloisRat p σ • Place.ofQ p q = Place.ofQ p (σ • q) :=
  Place.ofSeq_smul _ _

theorem char_ofQ (q : QPlace) : (Place.ofQ p q).char = Filter.Germ.const q.char := Place.char_ofSeq _

theorem smul_ofQ_eq {h : 𝔾 p} {q v : QPlace} (e : h • Place.ofQ p q = Place.ofQ p v) : toAbsoluteGalois p h • q = v := by
  have hc := congrArg Place.char e
  rw [Place.char_smul, char_ofQ, char_ofQ] at hc
  have hn : q.char = v.char := Filter.Germ.const_inj.1 hc
  obtain ⟨σ, hσ⟩ := QPlace.exists_smul_eq hn
  have hd : (ofAbsGaloisRat p σ)⁻¹ * h ∈ (Place.ofQ p q).D := by
    change _ • _ = _
    rw [mul_smul, e, inv_smul_eq_iff, ofQ_smul, hσ]
  rw [Place.ofQ, Place.D_ofSeq] at hd
  have := Cheb.toAbsoluteGalois_mem_of_isClosed q.isClosed_D (Filter.Eventually.of_forall fun _ => le_rfl) hd
  rw [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat] at this
  have := QPlace.mem_D.1 this
  rw [mul_smul, inv_smul_eq_iff, hσ] at this
  exact this

variable {k : Fld}

def pr (k : Fld) (v : QPlace) : Ideal (𝓞 k) := v.ideal.under (𝓞 k)

theorem mem_primeUnder_iff₂ {v : QPlace} {a : 𝓞 k} : a ∈ pr k v ↔ algebraMap (𝓞 k) AlgebraicIntegers₃ a ∈ v.ideal := Iff.rfl

theorem primeUnder_smul {σ : GQ} (hσ : σ ∈ Gal k) (q : QPlace) : pr k (σ • q) = pr k q := by
  ext a
  rw [mem_primeUnder_iff₂, mem_primeUnder_iff₂, QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    smul_alg (inv_mem hσ)]

theorem exists_smul_eq_of_primeBelow_eq {q v : QPlace} (h : pr k q = pr k v) : ∃ σ ∈ Gal k, σ • q = v := by
  obtain ⟨σ, hσ, e⟩ := trans_primes k q.ideal v.ideal h
  exact ⟨σ, hσ, QPlace.ext e.symm⟩

instance maximal_ideal_aux (v : QPlace) : (pr k v).IsMaximal := under_max k v.ideal

theorem ringOfIntegers_coe_mul₃ {K : Type*} [Field K] (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := map_mul _ a b

theorem coe_alg' (a : 𝓞 k) : ((algebraMap (𝓞 k) AlgebraicIntegers₃ a : AlgebraicIntegers₃) : Qb) = ((a : k) : Qb) := coe_alg k a

theorem intAt_int (v : QPlace) (a : 𝓞 k) : ArtinGalois.ReciprocityTheoremAssembly.IntAt v ((a : k) : Qb) :=
  ⟨algebraMap (𝓞 k) AlgebraicIntegers₃ a, 1, fun h => v.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by rw [coe_alg']; simp⟩

theorem intAt_div {v : QPlace} {a b : 𝓞 k} (hb : b ∉ pr k v) {y : Qb}
    (e : y * ((b : k) : Qb) = ((a : k) : Qb)) : ArtinGalois.ReciprocityTheoremAssembly.IntAt v y :=
  ⟨algebraMap (𝓞 k) AlgebraicIntegers₃ a, algebraMap (𝓞 k) AlgebraicIntegers₃ b, hb, by rw [coe_alg', coe_alg']; exact e⟩

theorem intAt_inv_not {v : QPlace} {a : 𝓞 k} (ha : a ∈ pr k v) (h0 : a ≠ 0) :
    ¬ ArtinGalois.ReciprocityTheoremAssembly.UnitAt v ((a : k) : Qb) := by
  rintro ⟨-, -, c, d, hd, e⟩
  refine hd ?_
  have h1 : ((a : k) : Qb) ≠ 0 := by simpa using h0
  have : d = algebraMap (𝓞 k) AlgebraicIntegers₃ a * c := by
    apply NumberField.RingOfIntegers.ext
    rw [ringOfIntegers_coe_mul₃, coe_alg', ← e]
    field_simp
  rw [this]
  exact v.ideal.mul_mem_right _ ha

theorem unitAt_int {v : QPlace} {a : 𝓞 k} (ha : a ∉ pr k v) : ArtinGalois.ReciprocityTheoremAssembly.UnitAt v ((a : k) : Qb) := by
  have h0 : a ≠ 0 := fun h => ha (h ▸ zero_mem _)
  have h1 : ((a : k) : Qb) ≠ 0 := by simpa using h0
  exact ⟨h1, intAt_int v a, intAt_div (a := 1) ha (by simpa using inv_mul_cancel₀ h1)⟩

variable [NumberField k]

theorem primeUnder_ne_bot₂ (v : QPlace) : pr k v ≠ ⊥ := under_ne_bot k v.ideal

theorem intAt_frac {v : QPlace} {y : k} (h : ArtinGalois.ReciprocityTheoremAssembly.IntAt v (y : Qb)) :
    ∃ a b : 𝓞 k, b ∉ pr k v ∧ y * (b : k) = (a : k) := by
  obtain ⟨a₀, b₀, hb₀, e₀⟩ := h
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 k) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2
    (Ideal.span_mono (Set.singleton_subset_iff.2 (show b ∈ ({a, b} : Set (𝓞 k)) by simp)))
  have hy : y * (b : k) = (a : k) := by
    rw [← e, div_mul_cancel₀ _ (by simpa using hb0)]
  have hm : ∀ c ∈ K, ∃ a', y * (c : k) = ((a' : 𝓞 k) : k) ∧ c * a = b * a' := by
    intro c hc
    have : a * c ∈ Ideal.span {b} := hK ▸ Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hc
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.1 this
    refine ⟨a', mul_right_cancel₀ (b := (b : k)) (by simpa using hb0) ?_, by rw [mul_comm c, ← ha', mul_comm]⟩
    rw [mul_right_comm, hy, ← map_mul, ← map_mul, ha']
  by_contra! hc
  have hP : ∀ c ∈ K, c ∈ pr k v ∧ ∀ a', c * a = b * a' → a' ∈ pr k v := by
    intro c hcK
    obtain ⟨a', h1, h2⟩ := hm c hcK
    have hcP : c ∈ pr k v := by
      by_contra hn
      exact hc a' c hn h1
    refine ⟨hcP, fun a'' h3 => ?_⟩
    have : a'' = a' := mul_left_cancel₀ hb0 (h3.symm.trans h2)
    subst this
    rw [mem_primeUnder_iff₂]
    refine (v.isMaximal.isPrime.mem_or_mem (x := algebraMap (𝓞 k) AlgebraicIntegers₃ a'') (y := b₀) ?_).resolve_right hb₀
    have e2 : algebraMap (𝓞 k) AlgebraicIntegers₃ a'' * b₀ = a₀ * algebraMap (𝓞 k) AlgebraicIntegers₃ c := by
      apply NumberField.RingOfIntegers.ext
      rw [ringOfIntegers_coe_mul₃, ringOfIntegers_coe_mul₃, coe_alg', coe_alg', ← e₀, ← h1, IntermediateField.coe_mul]
      ring
    rw [e2]
    exact v.ideal.mul_mem_left _ hcP
  have hle : Ideal.span {a, b} * K ≤ Ideal.span {b} * pr k v := by
    rw [Ideal.mul_le]
    intro z hz c hcK
    obtain ⟨r, t, rfl⟩ := Ideal.mem_span_pair.1 hz
    rw [Ideal.mem_span_singleton_mul]
    obtain ⟨a', -, h2⟩ := hm c hcK
    exact ⟨r * a' + t * c, add_mem (Ideal.mul_mem_left _ r ((hP c hcK).2 a' h2))
      (Ideal.mul_mem_left _ t (hP c hcK).1), by linear_combination -r * h2⟩
  rw [← hK] at hle
  obtain ⟨z, hz, e3⟩ := Ideal.mem_span_singleton_mul.1 (hle (Ideal.mem_span_singleton_self b))
  have : z = 1 := mul_left_cancel₀ hb0 (e3.trans (mul_one b).symm)
  exact (maximal_ideal_aux (k := k) v).ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ hz))

theorem class_rep (P : Ideal (𝓞 k)) [P.IsMaximal] (c : ClassGroup (𝓞 k)) :
    ∃ I : (Ideal (𝓞 k))⁰, ClassGroup.mk0 I = c ∧ ¬ (I : Ideal (𝓞 k)) ≤ P := by
  obtain ⟨⟨J, hJ⟩, hJc⟩ := ClassGroup.mk0_surjective c⁻¹
  have hJ0 : J ≠ ⊥ := nonZeroDivisors.ne_zero hJ
  have : ¬ J ≤ J * P := fun h => by
    have e : J * P = J * 1 := by rw [mul_one]; exact le_antisymm Ideal.mul_le_left h
    exact Ideal.IsMaximal.ne_top ‹_› (by rw [← Ideal.one_eq_top]; exact mul_left_cancel₀ hJ0 e)
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 this
  have ha0 : a ≠ 0 := fun h => ha' (h ▸ zero_mem _)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem J).2 ha)
  have hI0 : I ∈ (Ideal (𝓞 k))⁰ := mem_nonZeroDivisors_of_ne_zero fun h => by
    rw [h, mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  refine ⟨⟨I, hI0⟩, ?_, fun h => ha' (Ideal.mul_mono_right h (hI ▸ Ideal.mem_span_singleton_self a))⟩
  have h1 : ClassGroup.mk0 (⟨J, hJ⟩ * ⟨I, hI0⟩ : (Ideal (𝓞 k))⁰) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨a, hI.symm⟩
  rw [map_mul, hJc, inv_mul_eq_one] at h1
  exact h1.symm

theorem fg_units (T : Set (HeightOneSpectrum (𝓞 k))) (hT : T.Finite) :
    ∃ s : Set kˣ, s.Finite ∧ ∀ x : kˣ, (∀ P ∉ T, P.valuation k (x : k) = 1) → x ∈ Subgroup.closure s := by
  let G : Subgroup kˣ := ⨅ P : (Tᶜ : Set _), P.1.valuationOfNeZero.ker
  have hG : ∀ {x : kˣ}, x ∈ G ↔ ∀ P ∉ T, P.valuation k (x : k) = 1 := by
    intro x
    simp only [G, Subgroup.mem_iInf, MonoidHom.mem_ker, Subtype.forall, Set.mem_compl_iff]
    refine forall₂_congr fun P _ => ?_
    rw [← HeightOneSpectrum.valuationOfNeZero_eq P x, ← WithZero.coe_one, WithZero.coe_inj]
  have := hT.fintype
  let f : Additive G →+ (T → ℤ) :=
    { toFun := fun x P => Multiplicative.toAdd (P.1.valuationOfNeZero (x.toMul : kˣ))
      map_zero' := by ext P; simp
      map_add' := fun x y => by ext P; simp [map_mul] }
  obtain ⟨s₀, hs₀⟩ := (Submodule.fg_iff_addSubgroup_fg _).1
    (IsNoetherian.noetherian f.range.toIntSubmodule)
  have hmem : ∀ z ∈ s₀, ∃ x, f x = z := fun z hz => by
    have : z ∈ f.range.toIntSubmodule.toAddSubgroup := hs₀ ▸ AddSubgroup.subset_closure hz
    simpa using this
  choose l hl using hmem
  have : Group.FG (𝓞 k)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  obtain ⟨s₁, hs₁, hs₁f⟩ := Group.fg_iff.1 this
  let ι : (𝓞 k)ˣ →* kˣ := Units.map (algebraMap (𝓞 k) k).toMonoidHom
  refine ⟨Set.range (fun z : s₀ => ((l z.1 z.2).toMul : kˣ)) ∪ ι '' s₁,
    (Set.finite_range _).union (hs₁f.image _), fun x hx => ?_⟩
  set C := Subgroup.closure (Set.range (fun z : s₀ => ((l z.1 z.2).toMul : kˣ)) ∪ ι '' s₁)
  let C' : AddSubgroup (Additive G) := (C.comap G.subtype).toAddSubgroup
  have hf : f (Additive.ofMul ⟨x, hG.2 hx⟩) ∈ C'.map f := by
    have h1 : f (Additive.ofMul ⟨x, hG.2 hx⟩) ∈ AddSubgroup.closure (s₀ : Set (T → ℤ)) := by
      rw [hs₀]; exact ⟨_, rfl⟩
    refine (AddSubgroup.closure_le _).2 ?_ h1
    exact fun z hz => ⟨l z hz, Subgroup.subset_closure (Or.inl ⟨⟨z, hz⟩, rfl⟩), hl z hz⟩
  obtain ⟨y, hy, hxy⟩ := hf
  have hu : ∀ P : HeightOneSpectrum (𝓞 k), P.valuation k ((x / (y.toMul : kˣ) : kˣ) : k) = 1 := by
    intro P
    rw [Units.val_div_eq_div_val, map_div₀]
    by_cases hP : P ∈ T
    · have := congrFun hxy ⟨P, hP⟩
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul] at this
      rw [← HeightOneSpectrum.valuationOfNeZero_eq P, ← HeightOneSpectrum.valuationOfNeZero_eq P,
        Multiplicative.toAdd.injective this]
      exact div_self WithZero.coe_ne_zero
    · rw [hx P hP, hG.1 y.toMul.2 P hP, div_one]
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k _ fun P => (hu P).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k
    (((x / (y.toMul : kˣ))⁻¹ : kˣ) : k) fun P => by rw [Units.val_inv_eq_inv_val, map_inv₀, hu P, inv_one]
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 k) k
    rw [map_mul, map_one, ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : x / (y.toMul : kˣ) = ι ⟨a, b, hab, (mul_comm b a).trans hab⟩ := Units.ext ha.symm
  have h3 : x / (y.toMul : kˣ) ∈ C := by
    have : (⊤ : Subgroup (𝓞 k)ˣ) ≤ C.comap ι := by
      rw [← hs₁, Subgroup.closure_le]
      exact fun u hu' => Subgroup.subset_closure (Or.inr ⟨u, hu', rfl⟩)
    rw [h2]; exact this trivial
  simpa using mul_mem h3 (show (y.toMul : kˣ) ∈ C from hy)

end ArtinGaloisProofs.SUnitsClassRepresentatives
