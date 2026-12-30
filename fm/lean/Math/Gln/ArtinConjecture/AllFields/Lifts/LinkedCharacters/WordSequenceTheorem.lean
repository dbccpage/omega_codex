import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.Reflections
import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.DimensionBound
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev CyclicPatchedModules MovedPoints
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}

theorem Shape.comap {δ : S.Tor (n + 1) →* R} {I : Ideal R} {L' g : R} {f : R →+* R'} {M} (h : Shape (f ∘ δ) (I.map f) M (f g)) (su : Function.Surjective f)
    (ker : RingHom.ker f ≤ I ⊔ kill δ (· (Fin.last n) = 1) ⊔ kill δ (fun _ => True) ^ (n + 1)) (e : I.map f ⊔ Ideal.span {M} = I.map f ⊔ Ideal.span {f L'}) :
    Shape δ I L' g := by
  have kl (P) : (kill δ P).map f = kill (f ∘ δ) P := by simp [kill, Ideal.map_span, Set.image_image]
  have one (x) : (Ideal.span {x}).map f = Ideal.span {f x} := by simp [Ideal.map_span]
  have bk {K : Ideal R} (le : RingHom.ker f ≤ K) : (K.map f).comap f = K := (Ideal.comap_map_of_surjective' f su K).trans (sup_eq_left.2 le)
  have key {K : Ideal R} {x} (le : RingHom.ker f ≤ K) (i : I ≤ K) (k : K.map f ⊔ Ideal.span {M} = K.map f ⊔ Ideal.span {f x}) : K ⊔ Ideal.span {L'} = K ⊔ Ideal.span {x} := by
    rw [← bk (le_sup_of_le_left le), Ideal.map_sup, one, ← sup_eq_of_le e (Ideal.map_mono i), k, ← one, ← Ideal.map_sup, bk (le_sup_of_le_left le)]
  have le : RingHom.ker f ≤ locus δ I := ker.trans (sup_le (sup_le_sup_left (kill_mono fun _ _ => trivial) _) (le_sup_of_le_right (Ideal.pow_le_self (by omega))))
  have lo : (locus δ I).map f = locus (f ∘ δ) (I.map f) := by simp only [locus, Ideal.map_sup, kl]
  have lo' := lo ▸ bk le
  refine ⟨lo' ▸ h.prime.comap f, fun m => h.ne (lo'.ge m), fun k => h.mem (by rw [e, ← one, ← Ideal.map_sup, k, Ideal.map_top]),
    h.eq.imp (fun k => key le le_sup_left (lo ▸ k)) fun ⟨v, τ, c, k⟩ => ⟨v, τ, c, k.1, k.2, k.3, k.4, k.5, fun i m t => lo'.le (by simpa using k.coll i m t),
      key (ker.trans (sup_le (le_sup_of_le_left (sup_le_sup_left (kill_mono fun _ e => by rw [e]; rfl) _)) ?_)) (le_sup_of_le_left le_sup_left)
        (by simpa [thick, twistDiamond, Ideal.map_sup, kl, one] using k.eq)⟩⟩
  have fin := Collides.fin (χ := f.toMonoidHom.comp δ) k
  have le : kill δ (fun _ => True) ≤ Ideal.span {twistDiamond δ v τ} ⊔ kill δ (· (Fin.last n) v = 1) := kill_le fun t o _ => by
    obtain ⟨m, (e : τ ^ m = t (Fin.last n) v)⟩ := fin.mem_powers_iff_mem_zpowers.2 (k.gen _ ((S.proj v).toMonoidHom.isOfFinOrder (o.apply (Fin.last n))))
    have := mem_kill (χ := δ) (P := (· (Fin.last n) v = 1)) (o.mul (((S.emb (Fin.last n)).comp (S.incl v)).toMonoidHom.isOfFinOrder (fin.pow (n := m))).inv)
      (mul_inv_eq_one.2 (show _ = S.emb (Fin.last n) (S.incl v _) (Fin.last n) v by rw [Sd.emb_apply, if_pos rfl, incl_self, e]))
    refine OneModule₂.mem_eq (Submodule.add_mem_sup (Ideal.mem_span_singleton.2 (sub_one_dvd_pow_sub_one _ m)) (Ideal.mul_mem_right (δ (S.emb (Fin.last n) (S.incl v τ) ^ m)) _ this)) ?_
    rw [sub_mul, ← map_mul]; simp
  refine (Ideal.pow_right_mono le _).trans ?_
  rw [← Ideal.mk_ker (I := thick ..), ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, Ideal.map_sup, Ideal.map_mk_eq_bot_of_le (I := kill ..) (le_sup_of_le_left le_sup_right),
    sup_bot_eq, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le (le_sup_of_le_right ((Ideal.pow_le_pow_right (Nat.succ_le_succ (card_finset_fin_le c))).trans (Ideal.span_singleton_pow ..).le))

theorem kill_le_radical (χ : S.Tor (n + 1) →* R) {I : Ideal R} (hp : (p : R) ∈ I) : kill χ (fun _ => True) ≤ I.radical := kill_le fun t f _ => by
  have : Finite (Subgroup.zpowers t) := f.finite_zpowers
  obtain ⟨k, e⟩ := LocalRingTheory.isPGroup (p := p) (Subgroup.zpowers t).subtype (fun _ k => Subtype.ext k) ⟨t, Subgroup.mem_zpowers t⟩
  use p ^ k - 1 + 1
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hp ⊢
  rw [map_pow, map_sub, map_one, pow_succ, ← LocalRingTheory.geom_eq hp, geom_sum_mul, ← map_pow, ← map_pow, show t ^ p ^ k = 1 from congrArg Subtype.val e]; simp

theorem sheet [IsLocalRing R] [IsNoetherianRing R] {J Z P : Ideal R} [P.IsPrime] {t g' : R} {k : ℕ} (h : t ^ k * g' ∈ J)
    (e : J ⊔ Ideal.span {t} ⊔ Ideal.span {g'} = Z) (reg : IsRegularLocalRing (R ⧸ Z)) (le : J ≤ P) (ne : t ∉ P) (dim : ringKrullDim (R ⧸ Z) + 1 ≤ ringKrullDim (R ⧸ P)) :
    P = J ⊔ Ideal.span {g'} ∧ IsRegularLocalRing (R ⧸ P) := by
  replace le := sup_le le ((Ideal.span_singleton_le_iff_mem _).2 ((‹P.IsPrime›.mem_or_mem (le h)).resolve_left (mt (‹P.IsPrime›.mem_of_pow_mem k) ne)))
  rw [sup_right_comm] at e
  generalize J ⊔ Ideal.span {g'} = K at *
  have := LocalRingTheory.loc_quot (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' le)
  have kz := le_sup_left.trans e.le
  have su := Ideal.Quotient.factor_surjective kz
  have := IsLocalHom.of_surjective _ su
  obtain ⟨s, c, sp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal (R ⧸ Z)))
  have gen : maximalIdeal (R ⧸ K) = Ideal.span (insert (Ideal.Quotient.mk K t) (Function.surjInv su '' s)) := by
    have : RingHom.ker (Ideal.Quotient.factor kz) = Ideal.span {Ideal.Quotient.mk K t} := by rw [Ideal.Quotient.factor_ker, ← e]; simp [Ideal.map_sup, Ideal.map_span]
    rw [Ideal.span_insert, sup_comm, ← this, ← Ideal.comap_map_of_surjective' _ su, Ideal.map_span, (Function.rightInverse_surjInv su).image_image, Ideal.span, sp, maximalIdeal_comap]
  have rk : (maximalIdeal (R ⧸ K)).spanFinrank ≤ ringKrullDim (R ⧸ P) := by
    refine le_trans ?_ dim
    rw [← reg.spanFinrank_maximalIdeal, ← c, gen]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ((Set.ncard_insert_le ..).trans
      (Nat.succ_le_succ ((Set.ncard_image_le s.finite_toSet).trans (Set.ncard_coe_finset s).le)))
  have r := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (rk.trans (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective le)))
  have : IsDomain (R ⧸ K) := by apply ArtinAllFields.RegularLocalRings.isDomain
  obtain rfl : P = K := le.antisymm' fun x m => by_contra fun n => by
    have := (add_le_add_left rk 1).trans (ringKrullDim_succ_le_of_surjective _ (Ideal.Quotient.factor_surjective le)
      (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 n)) (Ideal.Quotient.eq_zero_iff_mem.2 m))
    rw [← r.spanFinrank_maximalIdeal] at this; norm_cast at this; omega
  exact ⟨rfl, r⟩

variable [IsCNL R] [IsCNL R'] [PComplete p R] [FFinite p R] [FFinite p R'] {e : ℕ → Bool} {y : (ℕ → Iwasawa O Γ) →+* R} {B : Ideal R}
  {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R}

set_option maxHeartbeats 600000 in
theorem step' (H : Pa.Imports) {δ : S.Tor (n + 2) →ₜ* Γ} (tame : TameAt Pa δ) {y₀ : Pt O _ R'} {ι 𝔞₀} (o : IsOverStalk δ (base y) y₀ ι) (cyc : IsCyc S y₀ 𝔞₀)
    (hw : ∀ m, AllLetters (w m)) (po : ∀ m, ∃ l ∈ w m, Kills (Ideal.span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last _))) l)
    (hp : (p : R) ∈ B) (hI : (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ) ≤ B)
    (res : Res Pa (δ.comp (S.trunc _)) (S.ends e _) y B (fun m => Pa.down δ (n + 1) (w m)) (𝔞₀.map ι) val) {ν}
    (hν : ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔞₀.map ι)
    (he : e (n + 1) = true) (sat : Sat (((base y).pull δ).map (residue R)).chr) {a} (ha : a ∈ S.U) (un : IsUnit (S.der ν (S.kummerClass a))) {𝔯 g t} {χ : _ → R}
    (h𝔯 : 𝔯 = 𝔞₀.map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ)) (hχ : χ = fun t => base y (of O (δ t))) (ht : t = χ (S.emb (Fin.last _) a) - 1)
    (reg : Reg (𝔯 ⊔ Ideal.span {(p : R)}) (S.int ν 1)) {P} (rad : (𝔯 ⊔ Ideal.span {(p : R), S.int ν 1}).radical = P) (pr : P.IsPrime) (ng : g ∉ P)
    (mem : S.int ν F.dε ∈ maximalIdeal R) (sh : letI I := 𝔯 ⊔ Ideal.span {(p : R), S.int ν 1}
      locus χ I ⊔ Ideal.span {S.int ν F.dε} = locus χ I ⊔ Ideal.span {g} ∨ ∃ v τ c, Collides χ I (S.int ν F.dε) g v τ c) :
    ∃ (𝔞 val' : _) (c : Oˣ), Res Pa δ (S.ends e _) y B w 𝔞 val' ∧ IsCyc S ((base y).pull δ) 𝔞 ∧
      𝔞 ⊔ Ideal.span {t} = 𝔯 ⊔ Ideal.span {S.int ν 1 + F.q * S.int ν F.dε} ∧
      (∀ f, (∀ m, AllLetters (f m)) → val' f - y (fun m => algebraMap O _ c ^ (f m).length) * val (fun m => Pa.down δ (n + 1) (f m)) ∈ 𝔞 ⊔ Ideal.span {t}) ∧
      let C := locus χ (𝔯 ⊔ Ideal.span {(p : R), S.int ν 1})
      let J := locus χ (𝔞 ⊔ Ideal.span {(p : R)})
      J ⊔ Ideal.span {t} = C ∧ ∃ (k : ℕ) (g' : R), t ^ k * g' ∈ J ∧ C ⊔ Ideal.span {g'} = C ⊔ Ideal.span {g} := by
  let ψ := (LocalRingTheory.ch (base y)).comp δ.toMonoidHom
  obtain rfl : χ = ψ := hχ
  rw [LocalRingTheory.map_IU_last_eq_AI] at h𝔯 hI
  have ov := o.stalkOverLowerTorus_of_isOverStalk
  have := FFinite.of_completeNoetherianLocal p O
  have CP : locus ψ _ ≤ P := (sup_le Ideal.le_radical (kill_le_radical ψ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))))).trans rad.le
  have Cm := CP.trans (le_maximalIdeal pr.ne_top)
  obtain ⟨L, eL⟩ : ∃ L, L = S.int ν 1 + F.q * S.int ν F.dε := ⟨_, rfl⟩
  have L1 : L - S.int ν 1 ∈ 𝔯 ⊔ Ideal.span {(p : R)} := eL ▸ q_mem _ _
  have eI := LocalRingTheory.sup_span_pair_eq_sup_sup.symm.trans (sup_congr₂ L1)
  have uK (a) (m : a ∈ S.U) : ψ (S.emb (Fin.last _) a) - 1 ∈ 𝔯 := h𝔯.ge (Ideal.mem_sup_right (LocalRingTheory.sub_one_mem_augmentationIdeal (LocalRingTheory.onU δ (base y)) ⟨a, m⟩))
  obtain ⟨G, _, _, k, fl, su⟩ := exists_flat o cyc h𝔯
  replace fl := fl L fun z h => reg z (OneModule₂.mem_eq (Ideal.sub_mem _ h (Ideal.mul_mem_right z _ L1)) (by ring))
  replace su (t f) := (su t f).imp fun _ => And.imp_right (Ideal.mem_sup_left (T := Ideal.span {L}))
  have d : RegularDerivativeZeroCondition 𝔯 ν := ⟨reg, ⟨a, ha, un⟩, fun m => ng <| CP (sh.elim (fun e => sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_sup_left m)) (e.ge OneModule₂.self_mem))
    fun ⟨v, τ, c, h⟩ => h.mem_locus eI fl su m), mem⟩
  obtain ⟨𝔞, v, c, σ, ord, df, -, ⟨b, γ, eK, rel, hγ⟩, bv, st⟩ := d.first o cyc h𝔯 H he hw po hp hI res hν eL
  have JC {t} (e : 𝔞 ⊔ Ideal.span {t} = 𝔯 ⊔ Ideal.span {L}) : locus ψ (𝔞 ⊔ Ideal.span {(p : R)}) ⊔ Ideal.span {t} = locus ψ (𝔯 ⊔ Ideal.span {(p : R), S.int ν 1}) := by
    rw [locus, sup_right_comm, sup_right_comm 𝔞, e, eI, locus]
  obtain ⟨A, eA⟩ : ∃ A, A = 𝔞 ⊔ Ideal.span {(p : R)} ⊔ kill ψ (· ^ F.q = 1) := ⟨_, rfl⟩
  have qA {t} (h : t ^ F.q = 1) : ψ t - 1 ∈ A := eA.ge (Ideal.mem_sup_right (mem_kill (isOfFinOrder_iff_pow_eq_one.2 ⟨_, (LocalRingTheory.q_ne F).pos, h⟩) h))
  obtain ⟨aA, pA⟩ := sup_le_iff.1 (le_sup_left.trans eA.ge)
  replace rel := (LocalRingTheory.mem_congr rel A aA).1 (qA (t := S.emb (Fin.last _) σ) (by rw [← map_pow, ← Subgroup.coe_pow, ← ord, pow_orderOf_eq_one]; exact map_one _))
  obtain ⟨m, g', z, eg⟩ : ∃ (m : ℕ) (g' : R), (LocalRingTheory.onU δ (base y) b - 1) ^ m * g' ∈ locus ψ A ∧
      locus ψ (𝔯 ⊔ Ideal.span {(p : R), S.int ν 1}) ⊔ Ideal.span {g'} = locus ψ (𝔯 ⊔ Ideal.span {(p : R), S.int ν 1}) ⊔ Ideal.span {g} := by
    obtain e | ⟨v, τ, c, h⟩ := sh
    · exact ⟨1, γ, Ideal.mem_sup_left (by rwa [pow_one]), (sup_eq_of_le hγ le_sup_left).trans e⟩
    refine ⟨_, h.exists_rel (a := b) rfl eK eI (fun a m => Ideal.mem_sup_left (uK a m)) fl su eA (fun i m => ?_) rel hγ⟩
    refine (exists_sym H o.1 o.par tame (.of_comp o.stalk.etale (.pi p _ ℕ)) he sat hw df (fun e => ne_top_of_le_ne_top pr.ne_top CP (by rw [← JC eK, e]; simp [locus]))
      h.fixed h.tame fun t => Cm (h.coroot_mem m t)).imp fun s k => ⟨k.1, k.2.1, k.2.2.trans (Ideal.comap_mono (sup_le aA ?_))⟩
    rw [sigmaIdeal, Ideal.map_sup, Pt.map_augIdeal, Ideal.map_span, Set.image_singleton, map_natCast]
    refine sup_le pA (Ideal.span_le.2 ?_)
    rintro _ ⟨_, ⟨i, t, e, rfl⟩, rfl⟩
    exact qA (by simp only [← map_pow, e, map_one])
  rw [eA, locus, sup_assoc, sup_eq_right.2 (kill_mono (χ := ψ) (P := (· ^ F.q = 1)) (Q := fun _ => True) fun _ _ => trivial)] at z
  obtain ⟨cut, cy, st⟩ := st fun Q k => by
    rw [← Ideal.radical_minimalPrimes, rad, Ideal.minimalPrimes_eq_subsingleton_self] at k
    rw [show Q = P from k]
    refine ⟨⟨pr, ((le_sup_of_le_left le_sup_left).trans (JC eK).le).trans CP⟩, fun Q ⟨q, i⟩ le => rad.ge.trans (q.radical_le_iff.2 ?_)⟩
    replace i := sup_le i ((kill_le_radical ψ (i OneModule₂.self_mem)).trans q.radical.le)
    exact (le_sup_left.trans (JC eK).ge).trans (sup_le i ((Ideal.span_singleton_le_iff_mem _).2 (q.mem_of_pow_mem m ((q.mem_or_mem (i z)).resolve_right fun k =>
      ng (sup_le CP ((Ideal.span_singleton_le_iff_mem _).2 (le k)) (eg.ge OneModule₂.self_mem))))))
  have q : 𝔞 ⊔ Ideal.span {t} = 𝔯 ⊔ Ideal.span {L} := by rw [ht]; exact st.quot ⟨a, ha⟩ un
  refine ⟨𝔞, _, c, ⟨v, cut, fun _ => rfl⟩, cy, eL ▸ q, fun f h => q.ge (bv f h), JC q, m, g', ?_, eg⟩
  have := mul_dvd_mul_right (pow_dvd_pow_of_dvd (mk_dvd.2 ((JC eK).ge ((JC q).le OneModule₂.self_mem))) m) (Ideal.Quotient.mk _ g')
  simp only [← map_pow, ← map_mul] at this
  rwa [(Ideal.Quotient.eq_zero_iff_mem (I := locus ψ _)).2 z, zero_dvd_iff, Ideal.Quotient.eq_zero_iff_mem] at this

theorem step (H : Pa.Imports) {δ : S.Tor (n + 2) →ₜ* Γ} (tame : TameAt Pa δ) {y₀ : Pt O _ R'} {ι 𝔞₀} (o : IsOverStalk δ (base y) y₀ ι) (cyc : IsCyc S y₀ 𝔞₀)
    (hw : ∀ m, AllLetters (w m)) (po : ∀ m, ∃ l ∈ w m, Kills (Ideal.span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last _))) l)
    (hp : (p : R) ∈ B) (hI : (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ) ≤ B)
    (res : Res Pa (δ.comp (S.trunc _)) (S.ends e _) y B (fun m => Pa.down δ (n + 1) (w m)) (𝔞₀.map ι) val) {ν}
    (hν : ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔞₀.map ι)
    (he : e (n + 1) = true) (sat : Sat (((base y).pull δ).map (residue R)).chr) {a} (ha : a ∈ S.U) (un : IsUnit (S.der ν (S.kummerClass a))) {𝔯 g t} {χ : _ → R}
    (h𝔯 : 𝔯 = 𝔞₀.map ι ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ)) (hχ : χ = fun t => base y (of O (δ t))) (ht : t = χ (S.emb (Fin.last _) a) - 1)
    (reg : Reg (locus χ (𝔯 ⊔ Ideal.span {(p : R)})) (S.int ν 1)) (sh : Shape χ (𝔯 ⊔ Ideal.span {(p : R), S.int ν 1}) (S.int ν F.dε) g) :
    ∃ (𝔞 val' : _) (c : Oˣ), Res Pa δ (S.ends e _) y B w 𝔞 val' ∧ IsCyc S ((base y).pull δ) 𝔞 ∧
      𝔞 ⊔ Ideal.span {t} = 𝔯 ⊔ Ideal.span {S.int ν 1 + F.q * S.int ν F.dε} ∧
      (∀ f, (∀ m, AllLetters (f m)) → val' f - y (fun m => algebraMap O _ c ^ (f m).length) * val (fun m => Pa.down δ (n + 1) (f m)) ∈ 𝔞 ⊔ Ideal.span {t}) ∧
      let C := locus χ (𝔯 ⊔ Ideal.span {(p : R), S.int ν 1})
      let J := locus χ (𝔞 ⊔ Ideal.span {(p : R)})
      J ⊔ Ideal.span {t} = C ∧ ∃ (k : ℕ) (g' : R), t ^ k * g' ∈ J ∧ C ⊔ Ideal.span {g'} = C ⊔ Ideal.span {g} := by
  have k {I : Ideal R} (h : (p : R) ∈ I) : kill χ (fun _ => True) ≤ I.radical := by rw [hχ]; exact kill_le_radical ((LocalRingTheory.ch (base y)).comp δ.toMonoidHom) h
  exact step' H tame o cyc hw po hp hI res hν he sat ha un h𝔯 hχ ht (LocalRingTheory.reg_of_radical (cm_mod o cyc (by rwa [← LocalRingTheory.map_IU_last_eq_AI])) (k OneModule₂.self_mem) reg)
    ((sh.prime.radical_le_iff.2 le_sup_left).antisymm (sup_le Ideal.le_radical (k (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))))))
    sh.prime sh.ne (fun u => sh.mem (Ideal.eq_top_of_isUnit_mem _ OneModule₂.self_mem u)) sh.eq

end ArtinAllFields.GaloisLifts.LinkedCharacters
