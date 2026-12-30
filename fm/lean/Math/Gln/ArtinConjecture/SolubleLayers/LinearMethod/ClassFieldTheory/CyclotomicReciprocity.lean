import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.CyclotomicCharacter
noncomputable section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain WithZero ClassFieldsTheory.LT Filter Topology NumberField ClassFieldsTheory.LA
variable {l : ℕ} [hl : Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}

theorem ArtinSoluble.L.ClassFieldTheory₃.base (h : ClassFieldsTheory.T.Emb x j e) (hk : x.k = ⊥) : x.q = l ∧
    ∀ γ (w : x.W), w.1 = PadicHodge.res j γ → ep γ = e (weilReciprocityMap x w) * l ^ deg x.k x.P w := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have rat : ∀ a : x.k, ∃ r : ℚ, (r : x.k) = a := fun ⟨a, ha⟩ => by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 (hk ▸ ha)
    exact ⟨r, Subtype.ext (by simp)⟩
  have rk : Module.finrank ℚ x.k = 1 := by rw [hk]; exact IntermediateField.finrank_bot
  let χ : Gal x.k →* (Ql l)ˣ := MonoidHom.toHomUnits ⟨⟨fun g => eps l g, GaloisComparison.eps_one l⟩, fun a b => R.eps_mul' _ _⟩
  have cχ : Continuous χ := R.cont_units (eps_cont.comp continuous_subtype_val)
  obtain ⟨c1, c2, -⟩ := (hecke' hc weil).spec x.k _ χ cχ
  have loc : ∀ v P hP ho (w : WW x.k P), (hecke x.k χ (R.atF v (weilReciprocityMap ⟨x.k, x.fd, v, P, hP, ho⟩ w)) : Ql l) = eps l w :=
    fun v P hP ho w => by
      have := hP
      rw [R.loc_rec hc cχ, R.ext1_mem _ (weilGroup_le_loc w.2).2]; rfl
  obtain ⟨μ, m1, -⟩ := ex_mu hc h Ch_holds_ep
  have l1 : ∀ b, (hecke x.k χ (R.atF x.v b) : Ql l) = μ b := fun b => by
    obtain ⟨w, rfl⟩ := rec_surj hc x b
    obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w.2).1
    rw [m1 γ w hγ.symm, loc x.v x.P x.max x.ov w, ← hγ, (PadicHodge.trans l).eps]
  let u : x.kˣ := .mk0 l (Nat.cast_ne_zero.2 hl.out.ne_zero)
  have l2 (v) (hv : v ∉ ({x.v} : Finset _)) : od (evI v (principalIdele₄ _ u)) = 0 ∧ hecke x.k χ (R.atF v (evI v (principalIdele₄ _ u))) = 1 := by
    obtain ⟨P, hP, ho⟩ := exists_over x.k v
    have nl : (l : Zb) ∉ P := by
      refine fun hl => hv (Finset.mem_singleton.2 (HeightOneSpectrum.ext (Ideal.ext fun a => ?_)))
      obtain ⟨j', hj⟩ := (PadicHodge.trans l).ex P hP hl
      obtain ⟨r, hr⟩ := rat a
      rw [← ho, ← x.ov]
      refine (hj _).trans (Iff.trans ?_ (h.1 _).symm)
      change ‖j' ((a : x.k) : Qb)‖ < 1 ↔ ‖j ((a : x.k) : Qb)‖ < 1
      simp [← hr]
    have o : od (evI v (principalIdele₄ _ u)) = 0 := by
      refine completion_ord_eq_iff.2 ((val_alg v (l : x.k)).trans ?_)
      rw [← map_natCast (algebraMap (𝓞 x.k) x.k), neg_zero, exp_zero, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff, ← ho, Ideal.mem_comap, map_natCast]
      exact nl
    refine ⟨o, Units.ext ?_⟩
    obtain ⟨w, hw⟩ := rec_surj hc ⟨x.k, x.fd, v, P, hP, ho⟩ (evI v (principalIdele₄ _ u))
    rw [← hw, ord_weilReciprocityMap hc ⟨x.k, x.fd, v, P, hP, ho⟩, neg_eq_zero] at o
    rw [← hw, loc, eps_W nl w.2, o]; simp
  have pf := prod_f u {x.v} fun v hv => (l2 v hv).1
  have n : Algebra.norm ℚ (u : x.k) = l := by
    rw [show (u : x.k) = algebraMap ℚ _ l from (map_natCast _ _).symm, Algebra.norm_algebraMap, rk, pow_one]
  rw [Finset.prod_singleton, n, Nat.abs_cast, zpow_neg, inv_inj, ← (weil.phi x).2.2.2] at pf
  obtain ⟨hq, o⟩ : x.q = l ∧ od (evI x.v (principalIdele₄ _ u)) = 1 := by
    generalize od (evI x.v (principalIdele₄ _ u)) = n at pf
    lift n to ℕ using (one_le_zpow_iff_right₀ (Nat.one_lt_cast.2 (weil.phi x).2.2.1)).1
      ((Nat.one_le_cast.2 hl.out.one_le).trans pf.ge)
    exact_mod_cast hl.out.pow_eq_iff.1 (by exact_mod_cast pf : x.q ^ n = l)
  have one := R.prod_formula (μ := hecke x.k χ) c1 {x.v} (a := principalIdele₄ _ u)
    (LocalGlobalTorsion.T.CyclotomicInertia.hecke_pos hc cχ _ fun v => show 0 < InfinitePlace.embedding_of_isReal v.2 (l : x.k) by
      rw [map_natCast]; exact_mod_cast hl.out.pos) fun v hv => (l2 v hv).2
  rw [c2, Finset.prod_singleton, Units.ext_iff, l1] at one
  refine ⟨hq, fun γ w hw => ?_⟩
  have o' := mem_completionUnits_iff_ord.1 (split o (weilReciprocityMap x w))
  obtain ⟨w', hw'⟩ := rec_surj hc x (weilReciprocityMap x w * evI x.v (principalIdele₄ _ u) ^ (-od (weilReciprocityMap x w)))
  obtain ⟨γ', hγ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w'.2).1
  rw [← hw', ord_weilReciprocityMap hc, neg_eq_zero, (weil.ker x _ w'.2).1] at o'
  obtain ⟨P, -, lP, hP⟩ := (PadicHodge.trans l).ind j
  have := LocalGlobalTorsion.T.CyclotomicInertia.cyclotomicChar_eq_localReciprocity_on_inertia hc h hk ((h.1 _).2 ((hP _).1 lP)) hγ.symm o'
  rwa [← m1 _ _ hγ.symm, hw', map_mul, map_zpow, ← one, Units.val_one, one_zpow, mul_one, m1 _ _ hw, ord_weilReciprocityMap hc, neg_neg,
    Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
    show e (evI x.v (principalIdele₄ _ u)) = l from map_natCast (e.comp (algebraMap x.k x.K)) l] at this

theorem ArtinSoluble.L.ClassFieldTheory₃.mem_bot (g : G) : g ∈ Gal ⊥ := by rintro ⟨_, r, rfl⟩; exact g.commutes r

theorem ArtinSoluble.L.ClassFieldTheory₃.deg_iff (h : PadicHodge.Ind j x.P) (hk : x.k = ⊥) (hq : x.q = l) (s : PadicHodge.Γ l) (n : ℕ) :
    (∀ z : PadicAlgCl l, ‖z‖ ≤ 1 → ‖s z ^ l ^ n - z‖ < 1) ↔ IsDeg x.k x.P (PadicHodge.res j s) (-n) := by
  have key (z : Zb) : (PadicHodge.res j s • z) ^ l ^ n - z ∈ x.P ↔ ‖s (j z) ^ l ^ n - j z‖ < 1 := by
    rw [h, ← PadicHodge.res_spec, ← map_pow, ← map_sub]; rfl
  rw [IsDeg, show GaloisComparison.qq x.k x.P = l from hq]
  constructor
  · exact fun H => ⟨hk ▸ ArtinSoluble.L.ClassFieldTheory₃.mem_bot _, 0, n, by simp, fun z => by simpa using (key z).2 (H _ (LarsenPink.norm_j j z))⟩
  rintro ⟨-, a, b, hab, H⟩ z hz
  obtain rfl : b = n + a := by omega
  obtain ⟨y, hy⟩ := ClassFieldsTheory.LocalFieldAnalysis.zb x.max h ((cC_norm z).trans_le hz)
  rw [← map_sub, cC_norm] at hy
  have iso (z : PadicAlgCl l) : ‖s z‖ = ‖z‖ := (spectralNorm_eq_of_equiv s z).symm
  refine ClassFieldsTheory.LocalFieldAnalysis.tri (s (j y) ^ l ^ n) ((ClassFieldsTheory.LocalFieldAnalysis.np ((iso _).trans_le hz) ((iso _).trans_le (LarsenPink.norm_j j y)) _).trans_lt
    (by rwa [← map_sub, iso])) (ClassFieldsTheory.LocalFieldAnalysis.tri (j y) ((key y).1 ?_) (by rwa [norm_sub_rev]))
  obtain ⟨P, -, lP, hP⟩ := (PadicHodge.trans l).ind j
  have : CharP (Zb ⧸ x.P) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk x.P), Ideal.Quotient.eq_zero_iff_mem]; exact (h _).2 ((hP _).1 lP))
  refine Ideal.Quotient.eq.1 (iterateFrobenius_inj _ l a ?_)
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← pow_mul, ← pow_add]
  exact Ideal.Quotient.eq.2 (H y)
