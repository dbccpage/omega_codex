import Gln.ArtinConjecture.AllFields.GaloisPoints.TurnDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.Monodromy.Conjugation
noncomputable section
namespace ArtinAllFields.Gal.TripleProducts
open ArtinSoluble BaseChange₃ BaseChange₃.UnitsAndCharacters Function Iwasawa Fld.Lev
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {k : Type} [Field k] [CharP k p]
  {h : F.G} {q q' : Marked p} {η : F.G → ℤ_[p]}

theorem ch_eq {v : F.Prime} {o : Ov v} {x : v.H} {ξ : F.G → ZMod p} (r : Rec o x ξ) (φ : F.G) (m : ℤ)
    (e : ∀ u ∈ DiscreteCohomology.Z1 (tr F p) o.w.D, UnitsAndCharacters.Unr u o.w → -pr o.w u ξ = m • u φ) {χ} (c : χ ∈ Ch v.H k) (u : UnitsAndCharacters.Unr (χ ∘ o.lc) o.w) :
    χ x = m • χ (o.lc φ) := by
  let _ := ZMod.algebra k p
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun f => ?_)
  have d : f ∘ χ ∈ Ch v.H (ZMod p) := fun a b => by simp [additiveCharacter_mul c]
  rw [map_sub, map_zsmul, sub_eq_zero]
  exact (r.2 _ d).trans (e _ (o.mem d) fun g hg => (congrArg f (u g hg)).trans f.map_zero)

theorem sum_pair (s : Surjective T.art) (P : IsPair S h q q' η) (m : q.w ∈ T) (m' : q'.w ∈ T) {a} (ha : a ∈ T.U) (e : T.kummerClass a = bar η)
    (χ : ∀ v : T.primes, v.1.H → k) (c : ∀ v, χ v ∈ Ch v.1.H k) (Θ : F.G → k)
    (new : ∀ (v : T.primes) (o : Ov v.1), o.w ∉ S → UnitsAndCharacters.Unr (χ v ∘ o.lc) o.w ∧ ∀ φ : F.G, o.w.IsFrob F.G φ → χ v (o.lc φ) = Θ φ) :
    ∑ v, χ v (T.proj v a) = Θ ⟨_, P.fst.deep.isFrob.mem⟩ - Θ ⟨_, P.snd.deep.isFrob.mem⟩ := by
  have r (v : T.primes) (o : Ov v.1) : Rec o (T.proj v a) (bar η) := by
    have x := (rel_kummer_of_mem_U (update chosenPlaceAbove₃ v.1 o) s ha).2 v
    rwa [update_self, e] at x
  have one {V : F.Lev} {q} (N : IsNew V q) (l : S ≤ V) (m : q.w ∈ T) (n : ℤ) (t : ∀ g : F.G, ↑g = q.τ → η g = n) :
      χ ⟨_, T.prime_mem_primes.2 m⟩ (T.proj _ a) = n • Θ ⟨_, N.deep.isFrob.mem⟩ := by
    have d := N.deep
    obtain ⟨u, f⟩ := new ⟨_, T.prime_mem_primes.2 m⟩ ⟨q.w, rfl⟩ fun x => N.notMem (l x)
    have r := r ⟨_, T.prime_mem_primes.2 m⟩ ⟨q.w, rfl⟩
    rw [← f _ d.isFrob]
    refine ch_eq r _ n (fun y hy u => ?_) (c ⟨_, T.prime_mem_primes.2 m⟩) u
    have := Dual.pair_deep isDual.1 d (q.w.I_le_D.trans N.one) hy r.1 (τ := ⟨_, d.isTau.1.2⟩) (φ := ⟨_, d.isFrob.mem⟩) rfl rfl
    simp only [N.tame, pmul_one (PP.tors p), mu_p, tr_apply] at this
    refine (congrArg _ this).trans ?_
    simp [u ⟨_, d.isTau.1.2⟩ d.isTau.1.1, bar, t ⟨_, d.isTau.1.2⟩ rfl, mul_comm]
  rw [Fintype.sum_eq_add (⟨_, T.prime_mem_primes.2 m⟩ : T.primes) ⟨_, T.prime_mem_primes.2 m'⟩,
    one P.fst le_rfl m 1 (by simpa using P.tau), one P.snd (S.le_add _) m' (-1) (by simpa using P.tau')]
  · simp [sub_eq_add_neg]
  · exact fun e => P.snd.notMem (.inr (F.prime_eq_iff.1 (congrArg Subtype.val e).symm))
  rintro v ⟨n, n'⟩
  by_cases old : v.1.place ∈ S
  · obtain ⟨x, hx⟩ := (UnitsAndCharacters.van_kummerClass_iff_exists_pow_eq s ha v).1 fun g hg => by rw [e, bar, P.van _ old g hg, map_zero]
    simp [← hx, additiveCharacter_pow (c v)]
  refine (ch_eq (r v (chosenPlaceAbove₃ _)) 1 0 (fun y hy u => ?_) (c v) (new v _ old).1).trans (zero_smul _ _)
  rw [zero_smul, neg_eq_zero]
  refine Dual.pair_eq_zero_of_unram isDual.1 (fun x => old (S.isLevel.pPlaces_subset x)) hy (r v _).1 u fun g hg => ?_
  rw [bar, ((mem_homs_padic _).1 P.hom).2.2 v.1.place ?_ g hg, map_zero]
  rintro ((x | x) | x)
  exacts [old x, n (Subtype.ext ((F.prime_place _).symm.trans (F.prime_eq_iff.2 x))),
    n' (Subtype.ext ((F.prime_place _).symm.trans (F.prime_eq_iff.2 x)))]

theorem add_le {w : Place p} (l : S ≤ T) (m : w ∈ T) : S.add w ≤ T := by
  rintro _ (x | ⟨g, hg, rfl⟩)
  exacts [l x, (T.smul_mem_iff hg).2 m]

open TrivSqZeroExt in
theorem exists_twist (x : S.Λ →+* k) : ∃ X : S.Λ →+* DualNumber k, ∀ μ, (X μ).fst = x μ ∧ (X μ).snd = x (LevelConjugation₄.D μ F.dε) := by
  have mul (μ ν) : x (LevelConjugation₄.D (μ * ν) F.dε) = x μ * x (LevelConjugation₄.D ν F.dε) + x (LevelConjugation₄.D μ F.dε) * x ν := by
    simpa [LevelConjugation₄.D_one] using LevelConjugation₄.D_mul μ ν isFn_dε ![1, F.dε] ![F.dε, 1] (by simp [Fin.forall_fin_two, isFn_one, isFn_dε])
      (fun a b => by simpa [Fld.σ, add_comm] using S.σ_mem.1 a b) x (CharP.cast_eq_zero k p)
  have one : x (LevelConjugation₄.D 1 F.dε) = 0 := by simpa using mul 1 1
  have add (μ ν : S.Λ) : LevelConjugation₄.D (μ + ν) F.dε = LevelConjugation₄.D μ F.dε + LevelConjugation₄.D ν F.dε := by
    rw [LevelConjugation₄.D, map_add]; exact moment_add_left _ _ isFn_dε.continuous
  exact ⟨.mk' ⟨⟨fun μ => inl (x μ) + inr (x (LevelConjugation₄.D μ F.dε)), by simp [one]⟩, fun μ ν => by ext <;> simp [mul]⟩
    fun μ ν => by ext <;> simp [add], fun μ => ⟨add_zero _, zero_add _⟩⟩

theorem D_of {f} (hf : S.IsFn f) (g : F.G) : LevelConjugation₄.D (of ℤ_[p] (S.toCl g)) f = algebraMap ℤ_[p] S.Λ (f g) * of ℤ_[p] (S.toCl g) := by
  obtain ⟨c, rfl⟩ := hf
  rw [LevelConjugation₄.D, int_comp]
  simpa [← padicIntHom_unique (RingHom.id ℤ_[p])] using moment_taylor_dirac c.continuous (1 : ℤ_[p]) (S.toCl g)

theorem D_down (l : S ≤ T) (m : η ∈ T.homs ℤ_[p]) : LevelConjugation₄.D (down l (T.zetaMul η)) F.dε = down l (T.zetaMul (F.dε * η)) := by
  refine (LevelConjugation₄.push_D (Fld.Lev.lower l) (r := id) (Sd.lower_toCl l) isFn_dε _).symm.trans (congrArg _ ?_)
  rw [mul_comm]
  exact moment_moment_taylor₂ T.zeta (isFn_of_mem m).continuous isFn_dε.continuous _

theorem exists_turn (𝔮 : Ideal S.Λ) [pr : 𝔮.IsPrime] {w} (ne : ¬ S.Collides 𝔮 w) :
    ∃ g, algebraMap ℤ_[p] S.Λ (F.dε g) * (of ℤ_[p] (S.toCl g) - of ℤ_[p] (S.toCl g⁻¹)) ∉ 𝔮 := by
  obtain ⟨g, a, b⟩ : ∃ g, F.σ g ≠ 0 ∧ Sd.ch 𝔮 (S.toCl g) ^ 2 ≠ 1 := by
    by_contra! H
    obtain ⟨γ, hγ : F.σ γ ≠ 0⟩ := ne_iff.1 F.σ_ne_zero
    refine ne fun g _ => Sd.character_eq_one_iff_sub_one_mem.1 ?_
    obtain ⟨x, e⟩ : ∃ x, S.toCl x ^ 2 = S.toCl g := (surjective_of_chars (powMonoidHom 2 : S.LevelClassGroup →* _) fun χ c z x =>
      (mul_eq_zero.1 ((additiveCharacter_pow c x 2).symm.trans (z x))).resolve_left fun e => F.odd
        ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 e))).comp (toCl_surjective _ _) (S.toCl g)
    rw [← e, map_pow]
    by_cases z : F.σ x = 0
    · have := H (γ * x) (by rwa [S.σ_mem.1, z, add_zero])
      rwa [map_mul, map_mul, mul_pow, H γ hγ, one_mul] at this
    · exact H x z
  have u : IsUnit (F.dε g) := by_contra fun n => a (PadicInt.ker_toZMod.ge n)
  refine ⟨g, pr.mul_notMem (Ideal.notMem_of_isUnit _ (u.map _)) fun m => b ?_⟩
  have : Sd.ch 𝔮 (S.toCl g) = Sd.ch 𝔮 (S.toCl g⁻¹) := Units.ext (Ideal.Quotient.eq.2 m)
  rwa [map_inv, map_inv, eq_inv_iff_mul_eq_one, ← sq] at this

theorem exists_wronskian (hU : S.HasSplitArtinAndInjectiveUnits) {𝔭 : Ideal S.Λ} (L : S.IsLink 𝔭) (𝔮 : Ideal S.Λ) [𝔮.IsPrime] {w} (ne : ¬ S.Collides 𝔮 w)
    (hh : h ∈ comm₂ S) : ∃ h' ∈ comm₂ S, ∀ (T : F.Lev) (l : S ≤ T), Spares S T 𝔭 → ∃ c, down l c ∉ 𝔮 ∧ ∀ {q q' r r' η η'},
      IsPair S h q q' η → IsPair S h' r r' η' → q.w ∈ T → q'.w ∈ T → r.w ∈ T → r'.w ∈ T →
        down l (wronskian T η η' - c * T.zetaDifferential (bar η) ^ 2) ∈ 𝔭 := by
  obtain ⟨k, _, x, ker⟩ : ∃ (k : Type) (_ : Field k) (x : S.Λ →+* k), ∀ μ, x μ = 0 ↔ μ ∈ 𝔭 :=
    have := L.prime
    ⟨𝔭.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  have p0 : (p : k) = 0 := by simpa using (ker _).2 L.p_mem
  have := (CharP.charP_iff_prime_eq_zero hp.out).2 p0
  have : CharP (DualNumber k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨X, hX⟩ := exists_twist x
  have cen : Pt.centre X = 𝔭 := by ext μ; simp [TrivSqZeroExt.isUnit_iff_isUnit_fst, hX, ker]
  obtain ⟨ω, -, -, sc, lev⟩ := BaseChange₃.exists_corner hU X
    (TrivSqZeroExt.ext ((hX _).1.trans ((ker _).2 L.zeta_mem)) ((hX _).2.trans ((ker _).2 L.zeta'_mem))) (cen ▸ isSimple_of_isLink L)
  obtain ⟨g, hg⟩ := exists_turn 𝔮 ne
  obtain ⟨h', m, e⟩ := sc (S.toCl g) h hh
  refine ⟨h', m, fun T l sp => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, down l c = algebraMap ℤ_[p] S.Λ (F.dε g) * (of ℤ_[p] (S.toCl g) - of ℤ_[p] (S.toCl g⁻¹)) :=
    ⟨algebraMap ℤ_[p] T.Λ (F.dε g) * (of ℤ_[p] (T.toCl g) - of ℤ_[p] (T.toCl g⁻¹)), by simp [down, Sd.lower_toCl]⟩
  refine ⟨c, hc ▸ hg, fun {q q' r r' η η'} P P' a a' b b' => (ker _).1 ?_⟩
  obtain ⟨u, -, -, H⟩ := lev T l (cen ▸ sp)
  have key := H _ _ _ _ P' b b'
  rw [e, mul_left_comm, ← H _ _ _ _ P a a', ← map_inv S.toCl, Pt.coe_chr, Pt.coe_chr, TrivSqZeroExt.ext_iff] at key
  simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, hX, D_of isFn_dε,
    D_down l (homs_mono _ (add_le (add_le l a) a') P.hom), D_down l (homs_mono _ (add_le (add_le l b) b') P'.hom), x.map_mul] at key
  have cong {R : Type} [CommRing R] (f : R →+* k) {s t} (d : (p : R) ∣ s - t) : f s = f t := by
    simpa [sub_eq_zero] using map_dvd f d
  have e1 : x (down l (T.zetaDifferential (bar η))) = x (down l (T.zetaMul η)) :=
    cong (x.comp (down l)) (der_toZMod _ (homs_mono _ (add_le (add_le l a) a') P.hom))
  have e2 : x (algebraMap ℤ_[p] _ (F.dε g⁻¹)) = x (algebraMap ℤ_[p] _ (-F.dε g)) :=
    cong (x.comp (algebraMap ℤ_[p] _)) (Sd.p_dvd (by rw [map_sub, map_neg, sub_eq_zero]; exact additiveCharacter_inv (χ := F.σ) S.σ_mem.1 g))
  simp only [wronskian, RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, RingHom.map_neg, hc, key.1, key.2, e1, e2]
  ring

end ArtinAllFields.Gal.TripleProducts
