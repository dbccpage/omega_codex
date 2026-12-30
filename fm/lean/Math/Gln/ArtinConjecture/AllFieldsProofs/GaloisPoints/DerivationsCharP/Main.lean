import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DerivationsCharP.PDegree
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharPDerivations
open ArtinAllFields.Gal ArtinSoluble.CA IsLocalRing
open scoped TrivSqZeroExt nonZeroDivisors

variable (p : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]

theorem finite_residueField [IsLocalRing R] [ResFin p R] : Finite (ResidueField R) := by
  have h := ResFin.finite p R
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at h
  exact h

theorem finite_residueField_of_surjective [IsLocalRing R] [ResFin p R] {B : Type} [CommRing B] [IsLocalRing B]
    (g : R →+* B) (hg : Function.Surjective g) : Finite (ResidueField B) := by
  have : Finite (R ⧸ maximalIdeal R) := finite_residueField p R
  let π := (residue B).comp g
  have hπ : Function.Surjective π := residue_surjective.comp hg
  have e : RingHom.ker π = maximalIdeal R := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π hπ)
  exact Finite.of_surjective (Ideal.Quotient.lift (maximalIdeal R) π fun a ha => e.ge ha : ResidueField R →+* ResidueField B)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ hπ)

theorem perfectField_of_finite (k : Type) [Field k] [Finite k] : PerfectField k := inferInstance

theorem finite_gens {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (h : f.Finite) :
    ∃ (n : ℕ) (v : Fin n → T), ∀ x, ∃ c : Fin n → S, ∑ i, f (c i) * v i = x := by
  let _ := f.toAlgebra
  have : Module.Finite S T := h
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 this.fg_top
  refine ⟨n, v, fun x => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hv.ge (Submodule.mem_top (x := x)))
  exact ⟨c, by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc⟩

theorem exists_gen [IsCNL R] [ResFin p R] : ∃ (n : ℕ) (g : Fin n → R), Gen p g := by
  let I : Ideal R := Ideal.span {(p : R)}
  have hI : I ≠ ⊤ := fun e => ResFin.p_mem p R (Ideal.span_singleton_eq_top.1 e)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsCNL (R ⧸ I) := isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  have : CharP (R ⧸ I) p := CharP.quotient R p (ResFin.p_mem p R)
  have := finite_residueField_of_surjective p R (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := perfectField_of_finite (ResidueField (R ⧸ I))
  have h := finite_iterateFrobenius p (R ⧸ I) 1
  obtain ⟨n, v, hv⟩ := finite_gens _ h
  choose g hg using fun i => Ideal.Quotient.mk_surjective (v i)
  refine ⟨n, g, fun r => ?_⟩
  obtain ⟨c, hc⟩ := hv (Ideal.Quotient.mk I r)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (c i)
  have hsub : r - ∑ i, a i ^ p * g i ∈ I := by
    rw [← Ideal.Quotient.eq, map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ha, hg]
    rw [iterateFrobenius_def, pow_one]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hsub
  exact ⟨a, b, by linear_combination -hb⟩

variable {p R}

theorem finite_der [IsCNL R] [ResFin p R] {z : Point R} (h : (p : R) ∈ z.ker) (s : Set R) :
    FiniteDimensional z.k (Der z.f s) :=
  let ⟨_, _, hg⟩ := exists_gen p R
  finite_der_of_gen hg h

theorem finrank_der_prime {k : Type} [Field k] {P : Ideal R} [P.IsPrime] (f : R →+* k)
    (g : FractionRing (R ⧸ P) →+* k) (hg : ∀ r, g (algebraMap (R ⧸ P) _ (Ideal.Quotient.mk P r)) = f r) :
    Module.finrank k (Der g ∅) = Module.finrank k (Der f P) := by
  let K := FractionRing (R ⧸ P)
  let ι : R →+* K := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hι : ∀ r, g (ι r) = f r := hg
  have hz : ∀ a ∈ P, ι a = 0 := fun a ha => by simp [ι, Ideal.Quotient.eq_zero_iff_mem.2 ha]
  let e : Der g ∅ →ₗ[k] Der f P :=
    { toFun := fun d => ⟨fun r => d.1 (ι r), fun a b => (congrArg d.1 (map_add ι a b)).trans (d.2.1 _ _),
        fun a b => ((congrArg d.1 (map_mul ι a b)).trans (d.2.2.1 _ _)).trans (by simp only [hι]),
        fun a ha => (congrArg d.1 (hz a ha)).trans (der_zero d)⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine (LinearEquiv.ofBijective e ⟨(injective_iff_map_eq_zero e).2 fun d hd => ?_, fun d => ?_⟩).finrank_eq
  · have h0 : ∀ r, d.1 (ι r) = 0 := congrFun (congrArg Subtype.val hd)
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (R ⧸ P) x
    have hb0 : algebraMap (R ⧸ P) K b ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors K le_rfl hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h := d.2.2.1 (ι a / ι b) (ι b)
    rw [div_mul_cancel₀ _ (show ι b ≠ 0 from hb0), h0, h0, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h.symm).resolve_left ((map_ne_zero g).2 hb0)
  · let φ : R ⧸ P →+* TrivSqZeroExt k k := Ideal.Quotient.lift P (dualHom d) fun a ha => by
      ext
      · rw [fst_dualHom, ← hι, hz a ha, map_zero]; rfl
      · rw [snd_dualHom, d.2.2.2 a ha]; rfl
    have hu : ∀ y : (R ⧸ P)⁰, IsUnit (φ y) := by
      rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      show IsUnit (dualHom d r).fst
      rw [fst_dualHom, ← hι]
      exact ((IsLocalization.map_units K ⟨_, hy⟩).map g)
    let ψ : K →+* TrivSqZeroExt k k := IsLocalization.lift hu
    have hψ : ∀ r, ψ (ι r) = dualHom d r := fun r => IsLocalization.lift_eq hu _
    have hfst : (TrivSqZeroExt.fstHom k k k).toRingHom.comp ψ = g :=
      IsLocalization.ringHom_ext (R ⧸ P)⁰ (Ideal.Quotient.ringHom_ext (RingHom.ext fun r => by
        show (ψ (ι r)).fst = g (ι r)
        rw [hψ, fst_dualHom, hι]))
    refine ⟨⟨_, snd_mem_der ψ (fun x => RingHom.congr_fun hfst x) (by simp)⟩, Subtype.ext (funext fun r => ?_)⟩
    show (ψ (ι r)).snd = d.1 r
    rw [hψ, snd_dualHom]

theorem deg_frobenius_domain (B : Type) [CommRing B] [IsDomain B] [IsCNL B] [Finite (ResidueField B)] [CharP B p]
    [CharP (FractionRing B) p] {d : ℕ} (hd : ringKrullDim B = d) : deg (frobenius (FractionRing B) p) = p ^ d := by
  have := perfectField_of_finite (ResidueField B)
  have : CharP (ResidueField B) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue B), CharP.cast_eq_zero, map_zero])
  obtain ⟨V, _, _, n, f, hfin, hinj, hV, -, -⟩ := cohen p B
  let i : V →+* B := f.comp MvPowerSeries.C
  have hC : Function.Injective (MvPowerSeries.C : V →+* MvPowerSeries (Fin n) V) := fun a b e => by
    simpa using congrArg MvPowerSeries.constantCoeff e
  have : CharP V p := (RingHom.charP_iff i (hinj.comp hC) p).2 ‹_›
  have hm : maximalIdeal V = ⊥ := by rw [hV, CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.2 rfl]
  have : Finite V := Finite.of_injective ((residue B).comp i) ((injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h0
    have hu : IsUnit v := by
      by_contra hu
      exact h0 (Ideal.mem_bot.1 (hm.le hu))
    exact not_isUnit_zero (hv ▸ hu.map ((residue B).comp i)))
  have : PerfectRing V p := ⟨Finite.injective_iff_bijective.1 (frobenius_inj V p)⟩
  let A := MvPowerSeries (Fin n) V
  have hn : ringKrullDim B = n := by
    rw [ringKrullDim_eq_of_isIntegral f hfin.to_isIntegral hinj, ringKrullDim_mvPowerSeries]
    have : ringKrullDim V = 0 := ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.2 hm)
    simp [this]
  obtain rfl : d = n := by
    rw [hd] at hn
    exact_mod_cast hn
  let _ : Algebra A B := f.toAlgebra
  have : Module.Finite A B := hfin
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hinj
  let _ := FractionRing.liftAlgebra A (FractionRing B)
  have : CharP (FractionRing A) p :=
    (RingHom.charP_iff (algebraMap (FractionRing A) (FractionRing B)) (RingHom.injective _) p).2 ‹_›
  refine (deg_frobenius_eq (algebraMap (FractionRing A) (FractionRing B)) ?_).trans deg_frobenius_series
  have : FiniteDimensional (FractionRing A) (FractionRing B) := inferInstance
  have e : (algebraMap (FractionRing A) (FractionRing B)).toAlgebra = FractionRing.liftAlgebra A (FractionRing B) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  unfold deg
  rw [e]
  exact Module.finrank_pos.ne'

theorem finrank_der_ker [IsCNL R] [ResFin p R] (z : Point R) (h : (p : R) ∈ z.ker) {d : ℕ}
    (hd : ringKrullDim (R ⧸ z.ker) = d) : Module.finrank z.k (Der z.f z.ker) = d := by
  let B := R ⧸ z.ker
  have : Nontrivial B := inferInstance
  have : IsCNL B := isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk z.ker)]; exact Ideal.Quotient.eq_zero_iff_mem.2 h)
  have := finite_residueField_of_surjective p R (Ideal.Quotient.mk z.ker) Ideal.Quotient.mk_surjective
  let K := FractionRing B
  have : CharP K p := (RingHom.charP_iff (algebraMap B K) (IsFractionRing.injective B K) p).1 ‹_›
  let j : B →+* z.k := Ideal.Quotient.lift z.ker z.f fun a ha => ha
  have hj : Function.Injective j := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  let g : K →+* z.k := IsFractionRing.lift hj
  rw [← finrank_der_prime z.f g fun r => IsFractionRing.lift_algebraMap hj _]
  exact finrank_der_field g (deg_frobenius_domain B hd)

section dim

theorem exists_dim [IsCNL R] (I : Ideal R) (h : I ≠ ⊤) : ∃ n : ℕ, ringKrullDim (R ⧸ I) = n :=
  let ⟨n, _, hn, _⟩ := exists_system_of_parameters (le_maximalIdeal h)
  ⟨n, hn⟩

theorem exists_prime_dim {I : Ideal R} {n : ℕ} (h : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I)) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Q) := by
  rw [ringKrullDim_quotient] at h
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.1 h
  refine ⟨l.head.1.asIdeal, l.head.1.isPrime, l.head.2, ?_⟩
  rw [ringKrullDim_quotient]
  exact Order.le_krullDim_iff.2 ⟨⟨l.length, fun i => ⟨(l i).1, (LTSeries.head_le l i : l.head ≤ l i)⟩, fun i => l.step i⟩, hl⟩

theorem dim_quot_le_add [IsCNL R] (P : Ideal R) (hP : P ≠ ⊤) (s : Finset R) (hs : ∀ a ∈ s, a ∈ maximalIdeal R) :
    ringKrullDim (R ⧸ P) ≤ ringKrullDim (R ⧸ P ⊔ Ideal.span (s : Set R)) + s.card := by
  classical
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hP
  have hsur := Ideal.Quotient.mk_surjective (I := P)
  have : IsCNL (R ⧸ P) := isCNL_of_surjective_of_nontrivial _ hsur
  refine (ringKrullDim_le_ringKrullDim_quotient_add_card (s.image (Ideal.Quotient.mk P)) ?_).trans
    (add_le_add (le_of_eq ?_) (by exact_mod_cast Finset.card_image_le))
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    have := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hsur (K := maximalIdeal (R ⧸ P)))
    exact this.ge (hs a ha)
  · have := dim_quot_of_surjective (Ideal.Quotient.mk P) hsur (fun i : s => (i : R))
    rw [Subtype.range_coe_subtype, Ideal.mk_ker] at this
    rw [show ((s.image (Ideal.Quotient.mk P) : Finset (R ⧸ P)) : Set (R ⧸ P)) =
      Set.range fun i : s => Ideal.Quotient.mk P i by ext; simp]
    exact this

end dim

end ArtinAllFieldsProofs.CharPDerivations
