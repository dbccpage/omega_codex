import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W U R R' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing U] [CommRing R]
  [CommRing R'] {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
variable {J J' : Ideal (𝕋 (OO W) F n)} {h : 𝕋 (OO W) F n →+* U} {I I' : Ideal U} {s : U →+* R}

theorem nonempty_frame : Nonempty (Frame W n S) := RankInduction₂.Fr.nonempty_frame

open scoped RankInduction₂.Fr
open LValueAlgebra (Tight ActsByScalar₂)
section
variable {K L : Type} [Field K] [Field L] {f : 𝕋 (OO W) F n →+* K} {val : 𝔣.Ops 𝔫 → K} {T : 𝔣.Ops 𝔫}

theorem LValueAlgebra.point (I : Ideal U) (_ : I.IsPrime) : ∃ (K : Type) (_ : Field K) (f : U →+* K), RingHom.ker f = I ∧ ∀ x, ∃ b c, f c ≠ 0 ∧ f c * x = f b :=
  ⟨I.ResidueField, _, _, I.ker_algebraMap_residueField, fun x => by
    obtain ⟨⟨b, c, m⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (U ⧸ I)) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨b, c, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := U ⧸ I) (K := I.ResidueField) m, (mul_comm _ _).trans e⟩⟩
theorem LValueAlgebra.factor (sur : Function.Surjective s) {g : U →+* R'} (le : RingHom.ker s ≤ RingHom.ker g) : ∃ φ : R →+* R', φ.comp s = g :=
  ⟨s.liftOfSurjective sur ⟨g, le⟩, RingHom.liftOfRightInverse_comp ..⟩
theorem LValueAlgebra.denom [Algebra R K] {f : U →+* K} (ι : R →+* U) (e : ∀ r, f (ι r) = algebraMap R K r) (h : ∀ x, ∃ b c, f c ≠ 0 ∧ f c * x = f b) {N : Submodule R K} (fg : N.FG) :
    ∃ c, f c ≠ 0 ∧ ∀ x ∈ N, ∃ b, f c * x = f b := by
  obtain ⟨t, rfl⟩ := fg
  induction t using Finset.induction with
  | empty => exact ⟨1, by simp, fun x m => ⟨0, by simpa using m⟩⟩
  | insert y t _ ih =>
    obtain ⟨d, d0, ih⟩ := ih
    obtain ⟨b, c, c0, k⟩ := h y
    refine ⟨c * d, by simp [c0, d0], fun x m => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at m
    obtain ⟨r, z, m, rfl⟩ := m
    obtain ⟨a, l⟩ := ih z m
    exact ⟨ι r * b * d + c * a, by simp [← k, ← l, e, Algebra.smul_def]; ring⟩

theorem LValueAlgebra.regular [IsDomain R] [IsIntegrallyClosed R] (pr : I.IsPrime) (reg : RegAt I (RingHom.ker s)) : I ≤ RingHom.ker s ∧
    ∃ (K : Type) (_ : Field K) (g : U →+* K), RingHom.ker g = I ∧ ∀ x, g.IsIntegralElem x → ∃ y, (x, y) ∈ GeneralisedEigenspace₂.graph g s := by
  obtain ⟨le, B, _, _, q, rfl, sur⟩ : I ≤ RingHom.ker s ∧ ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (q : U →+* B), RingHom.ker q = I ∧
      ∀ x, ∃ a c, s c ≠ 0 ∧ q c * x = q a := by
    obtain ⟨_, r⟩ := reg
    have dj := (IsLocalization.map_algebraMap_ne_top_iff_disjoint (RingHom.ker s).primeCompl _ I).1 (Ideal.Quotient.nontrivial_iff.1 r.toNontrivial)
    refine ⟨Set.disjoint_compl_left_iff_subset.1 dj, _, _, r, (Ideal.Quotient.mk _).comp (algebraMap _ _), ?_, Ideal.Quotient.mk_surjective.forall.2 fun x => ?_⟩
    · rw [← RingHom.comap_ker, Ideal.mk_ker]; exact IsLocalization.under_map_of_isPrime_disjoint _ _ pr dj
    obtain ⟨⟨a, c⟩, e⟩ := IsLocalization.surj (RingHom.ker s).primeCompl x
    exact ⟨a, c, c.2, congrArg (Ideal.Quotient.mk _) ((mul_comm _ _).trans e)⟩
  have := ArtinAllFields.RegularLocalRings.ufd (A := B)
  have : IsDomain B := {}
  let g := (algebraMap B (FractionRing B)).comp q
  let s' := (algebraMap R (FractionRing R)).comp s
  have kg : RingHom.ker g = _ := RingHom.ker_comp_of_injective q (IsFractionRing.injective ..)
  refine ⟨le, _, inferInstance, g, kg, fun x int => ?_⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (RingHom.IsIntegralElem.of_comp int)
  obtain ⟨a, c, ne, e⟩ := sur z
  have e : g c * x = g a := by simp [g, ← hz, ← e]
  have e' : s' c * (s' a / s' c) = s' a := mul_div_cancel₀ _ (by simpa [s'])
  have : s'.IsIntegralElem (s' a / s' c) := int.imp fun P h => ⟨h.1, (P.hom_eval₂ (g.prod s') (.snd _ _) (x, s' a / s' c)).symm.trans <|
    GeneralisedEigenspace₂.graph_eq (g := g) (s := s') (fun x m => by simpa [s'] using le (kg ▸ m)) (by
      rw [Polynomial.eval₂_eq_sum]; exact sum_mem fun _ _ => mul_mem (GeneralisedEigenspace₂.mem_graph ..) (Subring.pow_mem _ (by exact ⟨a, c, by simpa [s'], e, e'⟩) _))
      (zero_mem _) ((P.hom_eval₂ (g.prod s') (RingHom.fst (FractionRing B) (FractionRing R)) (x, s' a / s' c)).trans h.2)⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (RingHom.IsIntegralElem.of_comp this)
  exact ⟨y, a, c, ne, e, IsFractionRing.injective R (FractionRing R) (by rw [map_mul, hy]; exact e')⟩

theorem LValueAlgebra.generic [IsDomain R] {g : U →+* K} (le : RingHom.ker g ≤ RingHom.ker s) (f : R →+* L) : ∃ (C K' : Type) (_ : CommRing C) (_ : Field K') (i : GeneralisedEigenspace₂.graph g s →+* C)
    (j : K →+* K') (φ : C →+* K') (ψ : C →+* L), Function.Surjective ψ ∧ RingHom.ker φ ≤ RingHom.ker ψ ∧ ∀ x, φ (i x) = j x.1.1 ∧ ψ (i x) = f x.1.2 := by
  let u := algebraMap (MvPolynomial L K) (FractionRing (MvPolynomial L K))
  refine ⟨MvPolynomial L (GeneralisedEigenspace₂.graph g s), FractionRing (MvPolynomial L K), inferInstance, inferInstance, MvPolynomial.C, u.comp MvPolynomial.C,
    u.comp (MvPolynomial.map ((RingHom.fst K R).comp (Subring.subtype _))), MvPolynomial.eval₂Hom (f.comp ((RingHom.snd K R).comp (Subring.subtype _))) id,
    fun x => ⟨.X x, by simp⟩, ((RingHom.injective_iff_ker_eq_bot _).1 ?_).le.trans bot_le, by simp⟩
  exact (IsFractionRing.injective (MvPolynomial L K) _).comp (MvPolynomial.map_injective _ fun x y e => Subtype.ext (Prod.ext e (GeneralisedEigenspace₂.graph_eq le x.2 y.2 e)))

theorem LValueAlgebra.null_comm {N Q} {a b : Sh.Oper N R 𝔫.X Q} (h : Commute a b) : (a * b - b * a).Null := by
  obtain ⟨I, e⟩ := Sh.Oper.exists_null (N := N) (R := R) (X := 𝔫.X) (S := Q)
  rw [← e, h.eq, sub_self]; exact I.zero_mem
theorem LValueAlgebra.null_both {N Q} {a b c : Sh.Oper N R 𝔫.X Q} (h : (a * c - c * a).Null) (k : (b * c - c * b).Null) :
    ((a + b) * c - c * (a + b)).Null ∧ (a * b * c - c * (a * b)).Null := by
  obtain ⟨I, e⟩ := Sh.Oper.exists_null (N := N) (R := R) (X := 𝔫.X) (S := Q)
  simp only [← e] at h k ⊢
  exact ⟨by convert I.add_mem h k using 1; noncomm_ring, by convert I.add_mem (I.mul_mem_right _ b h) (I.mul_mem_left a _ k) using 1; noncomm_ring⟩

theorem Simple.exists_ring (a : Simple 𝔣 𝔫 J) : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : IsDomain Λ) (_ : Algebra ℤ_[p] Λ) (c : 𝕋 (OO W) F n →+* Λ),
    IsLocalHom c ∧ Function.Surjective c ∧ RingHom.ker c = J := by
  have := a.prime; have := a.noeth
  exact ⟨_ ⧸ J, _, Ser.isCompleteNoetherianLocal_series_quotient a.prime.ne_top, inferInstance, ((Ideal.Quotient.mk J).comp (𝔣.x.comp (algebraMap _ _))).toAlgebra, _,
    .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

theorem Simple.tight_open (a : Simple 𝔣 𝔫 J) : ∃ c ∉ J, ∀ (k : Type) [Field k] (g : 𝕋 (OO W) F n →+* k), J ≤ RingHom.ker g → g c ≠ 0 → Tight 𝔣 𝔫 g := by
  obtain ⟨Λ, _, _, _, _, c, l, sur, rfl⟩ := a.exists_ring
  obtain ⟨hp, sm⟩ := LValueAlgebra.small 𝔣 c
  obtain ⟨r, po⟩ := a.mult Λ c l rfl
  obtain ⟨x, ne, h⟩ := po.exists_open 𝔫 a.deep hp sm (.inl rfl) (by simpa using a.char) LValueAlgebra.ample
  obtain ⟨x, rfl⟩ := sur x
  refine ⟨x, ne, fun k _ g le ne => ?_⟩
  obtain ⟨φ, rfl⟩ := LValueAlgebra.factor sur le
  have := RingHom.ker_isPrime φ
  exact LValueAlgebra.tight_of a.deep c φ (r.mono 𝔫 a.deep hp sm bot_le) (h _ this ne)

theorem Simple.tight (a : Simple 𝔣 𝔫 J) (e : RingHom.ker f = J) : Tight 𝔣 𝔫 f := a.tight_open.elim fun _ h => h.2 K f e.ge fun z => h.1 (e.le z)
theorem Simple.exists_sc (a : Simple 𝔣 𝔫 J) (e : RingHom.ker f = J) (c : Central 𝔫 T) : ∃ θ, ActsByScalar₂ 𝔣 𝔫 f T θ :=
  (a.scalar K f e T c).imp fun _ h d v m => h d v ((LValueAlgebra.part_eq 𝔣 𝔫 f).ge m)
theorem Simple.sc (a : Simple 𝔣 𝔫 J) (e : RingHom.ker f = J) (h : 𝔣.Has (𝔣.ord 𝔫) f val) (c : Central 𝔫 T) : ActsByScalar₂ 𝔣 𝔫 f T (val T) :=
  (a.exists_sc e c).elim fun _ s => by rwa [(a.tight e).val_eq h s]

theorem Simple.carry {g : U →+* K} {g' : U →+* L} (a : Simple 𝔣 𝔫 ((RingHom.ker g).comap h)) (t : Tight 𝔣 𝔫 (g'.comp h)) (le : RingHom.ker g ≤ RingHom.ker g')
    (v : 𝔣.Has (𝔣.ord 𝔫) (g.comp h) val) {val'} (v' : 𝔣.Has (𝔣.ord 𝔫) (g'.comp h) val') (c : Central 𝔫 T) {x y} (e : g x * val T = g y) : g' x * val' T = g' y := by
  obtain ⟨z, ⟨b, d, ne, i, j⟩, s⟩ := (a.tight (f := g.comp h) rfl).rigid t (fun _ m => le m) c (a.sc rfl v c)
  simp only [RingHom.comp_apply] at ne i j
  have : g' (x * h b - y * h d) = 0 := le (by simp [← i, ← e]; ring)
  simp only [map_sub, map_mul, ← j] at this
  exact mul_left_cancel₀ ne (by rw [t.val_eq v' s]; linear_combination this)
end

theorem Simple.on (a : Simple 𝔣 𝔫 J) {k : Type} [Field k] {g : 𝕋 (OO W) F n →+* k} (ker : RingHom.ker g = J) : ∃ e val, 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) g e val ∧
    ∀ T ∈ e.support, T ∈ Submonoid.closure {T | ∃ v ∉ S.primes, v.place.IsFixed ∧ ∃ i, T = 𝔫.hecke _ S _ v i} := by
  obtain ⟨e, val, o, k⟩ := (a.tight ker).exists_on
  refine ⟨e, val, o, fun T m => Submonoid.closure_mono ?_ (k T m)⟩
  rintro _ ⟨x, rfl⟩; exact ⟨x.1, x.1.2.2, LValueAlgebra.fixed_le x.1.2.1, x.2, rfl⟩

theorem Simple.simple_of_poor_specialisation (a : Simple 𝔣 𝔫 J) [IsCNL R] [IsDomain R] [CharZero R] [Algebra ℤ_[p] R] (g : 𝕋 (OO W) F n →+* R) [IsLocalHom g]
    (poor : 𝔫.MultiplicitySumUpperBound ⊥ (eig 𝔣 g) ⊥) [J'.IsPrime] (l : J ≤ J') (l' : J' ≤ RingHom.ker g) : Simple 𝔣 𝔫 J' := by
  obtain ⟨Λ, _, _, _, _, c, lc, sur, e⟩ := a.exists_ring
  obtain ⟨hp, sm⟩ := LValueAlgebra.small 𝔣 c
  obtain ⟨ψ, rfl⟩ := LValueAlgebra.factor sur (e.le.trans (l.trans l'))
  have key {B : Type} [CommRing B] [IsDomain B] {g : _ →+* B} (k : RingHom.ker g = J') :
      ∃ φ : Λ →+* B, φ.comp c = g ∧ 𝔫.MultiplicityLowerBound (eig 𝔣 c) (RingHom.ker φ) ∧ 𝔫.MultiplicitySumUpperBound ⊥ (eig 𝔣 c) (RingHom.ker φ) := by
    obtain ⟨φ, rfl⟩ := LValueAlgebra.factor sur (e.le.trans (l.trans k.ge))
    have := RingHom.ker_isPrime φ; have := RingHom.ker_isPrime ψ
    refine ⟨φ, rfl, (a.mult Λ c lc e).1.mono 𝔫 a.deep hp sm bot_le, Sh.Num.MultiplicitySumUpperBound.anti (𝔮 := RingHom.ker ψ) 𝔫 a.deep hp sm (.inl rfl) ?_ (sur.forall.2 fun _ m => l' (k.le m))⟩
    simpa only [Sh.Num.MultiplicitySumUpperBound, LValueAlgebra.mult_map a.deep c sur ψ (.inl rfl)] using poor
  have := a.noeth
  refine ⟨a.deep, ‹_›, a.rel.trans l, isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l),
    fun m => NeZero.ne (p : R) ((map_natCast _ p).symm.trans (l' m)), fun B _ _ _ _ g _ k => ?_, fun L _ g k T cen => ?_⟩ <;> obtain ⟨φ, rfl, r, po⟩ := key k
  · exact ⟨fun 𝒜 h k => (r 𝒜 h k).trans (LValueAlgebra.mult_map a.deep c sur φ h).ge, by simpa only [Sh.Num.MultiplicitySumUpperBound, LValueAlgebra.mult_map a.deep c sur φ (.inl rfl)] using po⟩
  obtain ⟨K, _, f, kf, -⟩ := LValueAlgebra.point J a.prime
  obtain ⟨y, -, s⟩ := (a.tight kf).rigid (LValueAlgebra.tight_of a.deep c φ r (po _ LValueAlgebra.ample)) (kf.le.trans (l.trans k.ge)) cen (a.exists_sc kf cen).choose_spec
  exact ⟨y, fun d v m => s d v ((LValueAlgebra.part_eq 𝔣 𝔫 _).le m)⟩

theorem Simple.exists_open (a : Simple 𝔣 𝔫 J) : ∃ c ∉ J, ∀ T, Central 𝔫 T → ∃ b, ∀ (k : Type) [Field k] (g : 𝕋 (OO W) F n →+* k), J ≤ RingHom.ker g →
    g c ≠ 0 → ∀ d, Sh.ActsBy (𝔫.heckePart {v | v.place.IsFixed} (𝔣.op (𝔣.ord 𝔫) g) (eig 𝔣 g).hecke d) (𝔣.op (𝔣.ord 𝔫) g T) (g b / g c) := by
  obtain ⟨K, _, f, rfl, fr⟩ := LValueAlgebra.point J a.prime
  let _ := (f.comp 𝔣.ι).toAlgebra
  obtain ⟨N, fg, hN⟩ := (a.tight rfl).bounded
  obtain ⟨d, d0, hd⟩ := LValueAlgebra.denom 𝔣.ι (fun _ => rfl) fr fg
  obtain ⟨c, c0, t⟩ := a.tight_open
  refine ⟨c * d, a.prime.mul_notMem c0 d0, fun T cen => ?_⟩
  obtain ⟨θ, s⟩ := a.exists_sc rfl cen
  obtain ⟨b, e⟩ := hd θ (hN T θ s).1
  refine ⟨c * b, fun k _ g le ne i v m => ?_⟩
  have t := t k g le (left_ne_zero_of_mul (map_mul g c d ▸ ne))
  obtain ⟨y, gr, s⟩ := (a.tight rfl).rigid t le cen s
  obtain rfl : y = g (c * b) / g (c * d) := GeneralisedEigenspace₂.graph_eq le gr (y := (θ, _)) ⟨c * b, _, ne, by rw [map_mul, map_mul f, mul_assoc, e], mul_div_cancel₀ _ ne⟩ rfl
  exact s i v (((LValueAlgebra.part_eq 𝔣 𝔫 g).trans (t.eq LValueAlgebra.fixed_le i)).le m)

theorem IsOpChar.map [IsLocalRing R] [IsLocalRing R'] {g} (v : IsOpChar 𝔣 𝔫 g θ) (f : R →+* R') [IsLocalHom f] : IsOpChar 𝔣 𝔫 (f.comp g) (f ∘ θ) := 
  ⟨fun T T' a b => (congrArg f (v.add T T' a b)).trans (map_add ..), fun T T' a b => (congrArg f (v.mul T T' a b)).trans (map_mul ..), fun a => congrArg f (v.scalar a),
    fun w i m => congrArg f (v.hecke w i m), fun e => (v.cont e).imp fun _ h T c k => Ideal.le_comap_pow f e (Ideal.pow_right_mono (maximalIdeal_comap f).ge e (h T c k)),
    fun k _ φ => by rw [← RingHom.comp_assoc]; exact v.occurs k (φ.comp f)⟩

variable [IsDomain R] (a : Simple 𝔣 𝔫 (I.comap h))
include a

theorem Simple.exists_val [IsIntegrallyClosed R] (pr : I.IsPrime) (reg : RegAt I (RingHom.ker s)) : ∃ θ, IsVal 𝔣 𝔫 h I s θ := by
  obtain ⟨le, K, _, g, rfl, int⟩ := LValueAlgebra.regular pr reg
  obtain ⟨_, val, ⟨ei, c, -, e⟩, -⟩ := a.on (g := g.comp h) rfl
  let _ := ((g.comp h).comp 𝔣.ι).toAlgebra
  obtain ⟨N, fg, hN⟩ := (a.tight (f := g.comp h) rfl).bounded
  have (T) (cen : Central 𝔫 T) : IsIntegral (OO 𝔣.Λ) (val T) := .of_mem_of_fg (Algebra.adjoin _ {val T}) (fg.of_le (by
    rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
    rintro _ ⟨k, rfl⟩; exact (hN _ _ ((a.sc rfl ⟨ei, c, e⟩ cen).pow k)).1)) _ (Algebra.subset_adjoin rfl)
  choose! θ k using fun T cen => int _ (RingHom.IsIntegralElem.of_comp (f := h.comp 𝔣.ι) (this T cen))
  exact ⟨θ, le, K, _, g, val, rfl, ⟨ei, c, e⟩, k⟩
theorem IsVal.unique (v : IsVal 𝔣 𝔫 h I s θ) {θ'} (v' : IsVal 𝔣 𝔫 h I s θ') {T} (c : Central 𝔫 T) : θ T = θ' T := by
  obtain ⟨-, K, _, g, val, rfl, v, k⟩ := v
  obtain ⟨le, L, _, g', val', e, v', k'⟩ := v'
  obtain ⟨x, y, ne, i, j⟩ := k T c
  exact GeneralisedEigenspace₂.graph_eq (e.le.trans le) (x := (val' T, θ T)) (y := (val' T, θ' T))
    ⟨x, y, ne, a.carry (a.tight (congrArg (Ideal.comap h) e)) e.ge v v' c i, j⟩ (k' T c) rfl
theorem IsVal.bounded (v : IsVal 𝔣 𝔫 h I s θ) : letI := ((s.comp h).comp 𝔣.ι).toAlgebra
    ∃ (M : Submodule (OO 𝔣.Λ) R) (l : ℕ), M.FG ∧ ∀ T, Central 𝔫 T → θ T ∈ M ∧ ∀ e 𝔞, 𝔞 = maximalIdeal (OO 𝔣.Λ) ^ (e + l) →
      ArtinAllFields.OperatorCalculus.Htpy (𝔫.sop ⊥ ((Ideal.Quotient.mk 𝔞).comp (Sh.lim 𝔣.Λ)) 𝔣.y.st T) 0 → θ T ∈ maximalIdeal (OO 𝔣.Λ) ^ e • M := by
  obtain ⟨le, K, _, g, val, rfl, v, k⟩ := v
  let _ := ((s.comp h).comp 𝔣.ι).toAlgebra
  let _ := ((g.comp h).comp 𝔣.ι).toAlgebra
  obtain ⟨N, fg, hN⟩ := (a.tight (f := g.comp h) rfl).bounded
  obtain ⟨M, l, fg, hM⟩ := GeneralisedEigenspace₂.graph_fg le (fun x => GeneralisedEigenspace₂.mem_graph g s (h (𝔣.ι x))) fg (maximalIdeal _)
  exact ⟨M, l, fg, fun T c => have := hN _ _ (a.sc rfl v c); (hM (val T, θ T) (k T c) this.1).imp_right fun h e _ k t => h e (k ▸ this.2 _ t)⟩
theorem IsVal.finite (v : IsVal 𝔣 𝔫 h I s θ) : ∃ M : Submodule ((s.comp h).comp 𝔣.ι).range R, M.FG ∧ ∀ T, Central 𝔫 T → θ T ∈ M := by
  let _ := ((s.comp h).comp 𝔣.ι).toAlgebra
  obtain ⟨_, _, ⟨t, rfl⟩, k⟩ := v.bounded a
  refine ⟨_, ⟨t, rfl⟩, fun T c => ?_⟩
  exact Submodule.span_induction (fun _ m => Submodule.subset_span m) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun r _ _ m => Submodule.smul_mem _ (((s.comp h).comp 𝔣.ι).rangeRestrict r) m) (k T c).1
theorem IsVal.isOpChar [IsCNL R] (v : IsVal 𝔣 𝔫 h I s θ) (l : IsLocalHom (s.comp h)) : IsOpChar 𝔣 𝔫 (s.comp h) θ := by
  obtain ⟨le, K, _, g, val, rfl, has, k⟩ := id v
  have t := a.tight (f := g.comp h) rfl
  have k {T} (c : Central 𝔫 T) : (val T, θ T) ∈ GeneralisedEigenspace₂.graph g s := k T c
  have sc {T} := a.sc (T := T) rfl has
  have cen {T : 𝔣.Ops 𝔫} (h : ∀ i v k, Commute (T i) (Sh.Oper.hecke _ _ v k)) : Central 𝔫 T := fun v k => .of_forall fun i => LValueAlgebra.null_comm (h i v k)
  refine ⟨fun T T' c c' => GeneralisedEigenspace₂.graph_eq le (k fun v j => (c v j).mp ((c' v j).mono fun _ b a => (LValueAlgebra.null_both a b).1)) (add_mem (k c) (k c')) (t.val_eq has ((sc c).add (sc c'))),
    fun T T' c c' => GeneralisedEigenspace₂.graph_eq le (k fun v j => (c v j).mp ((c' v j).mono fun _ b a => (LValueAlgebra.null_both a b).2)) (mul_mem (k c) (k c')) (t.val_eq has ((sc c).mul (sc c'))),
    fun x => GeneralisedEigenspace₂.graph_eq le (k (cen fun _ _ _ => Algebra.commutes ..)) (GeneralisedEigenspace₂.mem_graph g s (h _)) (t.val_eq has (LValueAlgebra.sc_scalar x)),
    fun w i m => GeneralisedEigenspace₂.graph_eq le (k (cen fun _ _ _ => Sh.Oper.hecke_comm (lev := 𝔫.isLev S _) ..)) (GeneralisedEigenspace₂.mem_graph g s (h _)) ?_, fun e => ?_, fun L _ f e c => ?_⟩
  · have := (has.1 w m i 1).1
    rwa [one_mul, t.val_eq has LValueAlgebra.sc_one, mul_one] at this
  · let _ := ((s.comp h).comp 𝔣.ι).toAlgebra
    obtain ⟨M, j, -, b⟩ := v.bounded a
    exact ⟨e + j, fun T c t => Submodule.smul_induction_on ((b T c).2 e _ (by rw [Ideal.map_pow, RankInduction₂.Fr.max_eq]; rfl) t)
      (fun r m x _ => Ideal.mul_mem_right x _ (Ideal.le_comap_pow _ e (Ideal.pow_right_mono (maximalIdeal_comap ((s.comp h).comp 𝔣.ι)).ge e m))) fun _ _ => add_mem⟩
  obtain ⟨C, K', _, _, i, j, φ, ψ, sur, l, eq⟩ := LValueAlgebra.generic le f
  have kr : RingHom.ker (j.comp (g.comp h)) = (RingHom.ker g).comap h := RingHom.ker_comp_of_injective _ j.injective
  exact LValueAlgebra.occurs (g := f.comp (s.comp h)) (i.comp (((g.prod s).codRestrict _ (GeneralisedEigenspace₂.mem_graph g s)).comp h)) l (RingHom.ext fun _ => (eq _).1) (RingHom.ext fun _ => (eq _).2) (a.tight kr) e
    (fun T => f (θ T)) fun T m => (sur (e T)).imp fun _ h => ⟨i ⟨_, k (c T m)⟩, h, (eq _).2, by rw [(eq _).1]; exact a.sc kr (LValueAlgebra.has_map has j) (c T m)⟩
theorem IsVal.restrict (v : IsVal 𝔣 𝔫 h I s θ) [I'.IsPrime] (l : I ≤ I') (l' : I' ≤ RingHom.ker s) (a' : Simple 𝔣 𝔫 (I'.comap h)) : IsVal 𝔣 𝔫 h I' s θ := by
  obtain ⟨-, K, _, g, val, rfl, v, k⟩ := v
  obtain ⟨L, _, g', rfl, -⟩ := LValueAlgebra.point I' ‹_›
  obtain ⟨_, val', ⟨ei, c, -, e⟩, -⟩ := a'.on (g := g'.comp h) rfl
  exact ⟨l', L, _, g', val', rfl, ⟨ei, c, e⟩, fun T cen => (k T cen).imp fun _ => .imp fun _ z => ⟨z.1, a.carry (a'.tight rfl) l v ⟨ei, c, e⟩ cen z.2.1, z.2.2⟩⟩

end ArtinAllFields.EF.MC
