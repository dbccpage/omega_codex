import Gln.GaussianModel.Cohomology.Spreading.Family
import Gln.GaussianModel.Cohomology.Variety.SmoothDivisors

namespace GaussianCohomology.Weil

open RamanujanBound Variety Function Filter Spread

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X Y : Variety k} [X.Projective] {f : X.Form} {g : X.A} {F : (X.extend K).Form}

theorem exists_valuation {L : Type} [Field L] [Algebra k L] {t : L} (h : Transcendental k t) :
    ∃ V : ValuationSubring L, (∀ c, V.valuation (algebraMap k L c) ≤ 1) ∧ V.valuation t < 1 := by
  obtain ⟨V, a, b⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (Polynomial.aeval (R := k) t).range.toSubring) (.span {⟨t, .X, by simp⟩}) <| by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨⟨_, p, rfl⟩, e⟩
    exact Polynomial.not_isUnit_X (.of_mul_eq_one p (transcendental_iff_injective.1 h (by simpa using congr(($e).1))))
  exact ⟨V, fun c => (V.valuation_le_one_iff _).2 (a ⟨.C c, by simp⟩), b ⟨_, Ideal.mem_span_singleton_self _, rfl⟩⟩

theorem transversal_pencil {t : K} (ht : Transcendental k t) (tr : f.Transversal) (hg : g ∈ X.deg f.deg)
    (val : F.val = (X.extendMap K).ring f.val + t • (X.extendMap K).ring g) : F.Transversal := fun y m => by
  let θ := y.coords.eval
  obtain ⟨V, int, lt⟩ := exists_valuation ((transcendental_algebraMap_iff (algebraMap K y.ideal.ResidueField).injective).2 ht)
  let v := V.valuation.comap (θ.toRingHom.comp (X.extendMap K).ring)
  obtain ⟨x, c⟩ := exists_centre v (fun c => by
    simpa only [v, Valuation.comap_apply, RingHom.comp_apply, Map.Linear.commutes, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, θ.commutes,
      ← IsScalarTower.algebraMap_apply k K y.ideal.ResidueField] using int c)
    fun l => (X.extendMap K).irr_not_le y fun a h => (Ideal.algebraMap_residueField_eq_zero (I := y.ideal)).1 (V.valuation.zero_iff.1 (l h))
  have key {d a b} (ha : a ∈ X.deg d) (hb : b ∈ X.deg d) (m : (X.extendMap K).ring a + t • (X.extendMap K).ring b ∈ y.ideal) : a ∈ x.ideal := by
    by_contra n
    replace m : θ _ = 0 := Ideal.algebraMap_residueField_eq_zero.2 m
    rw [map_add, map_smul, add_eq_zero_iff_eq_neg, Algebra.smul_def] at m
    have e : v a = V.valuation (algebraMap K _ t) * v b := congr(V.valuation $m).trans ((V.valuation.map_neg _).trans (map_mul ..))
    have pos : 0 < v a := zero_le.trans_lt ((c (zero_mem _) ha n).2 (zero_mem _))
    exact (mul_lt_of_lt_one_left pos lt).not_ge (e.le.trans (by gcongr; exact (c hb ha n).1))
  obtain ⟨D, n⟩ := tr x (key f.mem hg (val ▸ m))
  refine ⟨D.extend K, fun m => n (key (D.mem f.mem) (D.mem hg) ?_)⟩
  rwa [val, map_add, Derivation.map_smul, D.extend_val K, D.extend_val K] at m

omit [X.Projective] in
theorem injOn_flat {p : Map Y X} (h : p.ring.Flat) (s : X.Form) (i : X.InjOn .univ (LinearMap.lsmul X.A X.A s.val)) :
    Y.InjOn .univ (LinearMap.lsmul Y.A Y.A (p.ring s.val)) :=
  regularSeq_singleton.1 ((Map.flatOn_of_ring h).regularSeq (s := [s]) (regularSeq_singleton.2 i))

local notation "𝔅" => Variety.prod X (space k (Option Unit))

theorem exists_pencil [X.IsSmooth] {t : Unit → K} (v : Variables k t) (tr : f.Transversal) (hg : g ∈ X.deg f.deg)
    (val : F.val = (X.extendMap K).ring f.val + t () • (X.extendMap K).ring g) :
    ∃ (P : Variety k) (_ : P.Projective) (j : Map ((X.extend K).cut (.span {F.val})) P) (π : Map P X) (s : Map (X.cut (.span {f.val})) P)
      (x : P.System (Option Unit)), j.Linear ∧ π.Linear ∧ s.Linear ∧ j.GenericFibre x t ∧ P.InjOn .univ (LinearMap.lsmul P.A P.A (x.val (some ()))) ∧
        π.comp j = (X.extendMap K).comp (cutMap _ _) ∧ π.comp s = X.cutMap _ ∧ x.val (some ()) ∣ x.val none * π.ring f.val ∧
          Presents s (.span {x.val (some ())}) (x.form none) := by
  obtain ⟨J, _, pJ, gen⟩ := exists_genericFibre v (ground_extend K X)
  obtain ⟨s, _, ps, sd, sx, key⟩ := exists_origin X
  let p := X.fst (space k (Option Unit))
  let x := coords X (Option Unit)
  let i := X.cutMap (.span {f.val})
  obtain ⟨C, eC⟩ : ∃ C : (𝔅).Form, C.val = x.val none * p.ring f.val + x.val (some ()) * p.ring g :=
    ⟨⟨_, _, add_mem ((𝔅).mul_mem (x.mem _) (p.map_mem f.mem) rfl) ((𝔅).mul_mem (x.mem _) (p.map_mem hg) rfl)⟩, rfl⟩
  let c := (𝔅).cutMap (.span {C.val})
  have sp : ∀ a, s.ring (p.ring a) = a := fun a => congr(($ps).ring a)
  have Jp : ∀ a, J.ring (p.ring a) = (X.extendMap K).ring a := fun a => congr(($pJ).ring a)
  have sC : s.ring C.val = f.val := by simp only [eC, map_add, map_mul, x, sx, sp]; simp
  have JC : J.ring C.val = F.val := by simp only [eC, x, map_add, map_mul, Jp, gen.ring_val, val, Algebra.smul_def, Option.elim, map_one, one_mul]
  have zero {k : Type} [Field k] {Y : Variety k} (C : Y.Form) (a) : (Y.cutMap (.span {C.val})).ring a = 0 ↔ C.val ∣ a := Ideal.Quotient.eq_zero_iff_dvd ..
  let j := (J.comp (cutMap _ (.span {F.val}))).toCut (.span {C.val}) ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 ((zero F _).2 JC.symm.dvd))
  let S := (s.comp i).toCut (.span {C.val}) ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 ((zero f _).2 sC.symm.dvd))
  have lj : j.Linear := ⟨Map.Linear.commutes (f := J.comp (cutMap _ (.span {F.val})))⟩
  have dvd : c.ring (x.val (some ())) ∣ c.ring (x.val none) * c.ring (p.ring f.val) :=
    ⟨-c.ring (p.ring g), by have := (congrArg c.ring eC).symm.trans ((zero C _).2 dvd_rfl); rw [map_add, map_mul, map_mul] at this; linear_combination this⟩
  refine ⟨_, inferInstance, j, p.comp c, S, pullSystem c x, lj, inferInstance, ⟨Map.Linear.commutes (f := s.comp i)⟩,
    gen.cut (f' := cutMap _ (.span {F.val})) (Map.cuts_cutMap _) (by rw [Ideal.map_span, Set.image_singleton, JC]; exact Map.cuts_cutMap _) rfl rfl fun _ => rfl,
    Mod.injOn_of_deg (Mod.mul (O _) (c.form (x.form (some ())))) ?_, congr(($pJ).comp (cutMap _ _)), congr(($ps).comp i), dvd, ?_⟩
  · have reg : IsSMulRegular (𝔅).A (x.val (some ())) := regular_snd (T := X) (X := space k (Option Unit)) (MvPolynomial.isRegular_X (n := some ())).1
    rintro y - d _ ⟨a, ha, rfl⟩ z
    obtain ⟨b, hb, e⟩ : ∃ b ∈ (𝔅).deg (x.deg + d - C.deg), C.val * b = x.val (some ()) * a := Mod.exists_preimage ((𝔅).O.mul C)
      ((𝔅).mul_mem (x.mem _) ha (sub_add_cancel ..).symm) (((zero C (x.val (some ()) * a)).1 z).imp fun _ => Eq.symm)
    obtain ⟨u, n, z⟩ := (Mod.injOn_iff (X.O.mul f)).1 tr.injOn ((p.comp c).pt y) trivial (s.ring b) <| by
      simpa only [map_mul, sC, x, sx, Option.elim, Pi.zero_apply, zero_mul] using! congr(s.ring $e)
    obtain ⟨q, hq⟩ := key _ b hb
    replace z : p.ring u.val * p.ring (s.ring b) = 0 := by rw [← map_mul, ← smul_eq_mul, z, map_zero]
    refine ⟨_, ((p.comp c).mem_pt u.mem).not.1 n, (zero C (p.ring u.val * a)).2 ⟨p.ring u.val * q, reg ?_⟩⟩
    generalize (coords X (Option Unit)).val none ^ _ = w at hq
    simp only [smul_eq_mul]
    linear_combination -p.ring u.val * e + C.val * p.ring u.val * hq + C.val * w * z
  have Sc : ∀ a, S.ring (c.ring a) = i.ring (s.ring a) := fun _ => rfl
  refine ⟨(Ideal.span_singleton_le_iff_mem _).2 ((Sc _).trans (by rw [sx]; rfl)), ?_, fun g => ⟨_, sd (g, 0)⟩, (Sc _).trans (by rw [sx]; rfl),
    fun z m n => z.relevant ?_, fun (d : X.G × ℤ) => ?_, fun (d : X.G × ℤ) => ?_⟩
  · exact Ideal.map_le_iff_le_comap.2 <| Ideal.map_le_iff_le_comap.2 <| (Ideal.mul_le_inf.trans inf_le_left).trans <| Ideal.map_le_iff_le_comap.2
      fun a h => Ideal.mem_map_of_mem i.ring (x := s.ring (p.ring a)) ((sp a).symm ▸ h)
  · exact (pullSystem c x).irr_le.trans (z.isPrime.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2
      (Option.forall.2 ⟨n, fun _ => m (Ideal.mem_span_singleton_self _)⟩))))
  · obtain ⟨r, hr⟩ := i.alg.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (Map.cuts_cutMap _).surj)
    refine ⟨LinearMap.mulLeft k (c.ring (x.val none) ^ (d.2.toNat + 1)) ∘ₗ (p.comp c).alg.toLinearMap ∘ₗ r, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨q, e⟩ := map_dvd c.ring (map_dvd p.ring ((zero f (s.ring a - r (i.ring (s.ring a)))).1
      ((map_sub ..).trans (sub_eq_zero.2 congr($hr (i.ring (s.ring a))).symm))))
    refine Ideal.mem_span_singleton.2 (show c.ring (x.val (some ())) ∣
      c.ring (x.val none) * c.ring a - c.ring (x.val none) ^ (d.2.toNat + 1) * c.ring (p.ring (r (i.ring (s.ring a)))) from ?_)
    convert ((map_dvd c.ring (key d a ha)).mul_left (c.ring (x.val none))).add (dvd.mul_left (c.ring (x.val none) ^ d.2.toNat * q)) using 1
    simp only [map_sub, map_mul, map_pow] at e ⊢
    linear_combination c.ring (x.val none) ^ (d.2.toNat + 1) * e
  · filter_upwards [eventually_ge_atTop (-d.2).toNat]
    rintro n l _ ⟨b, hb, rfl⟩
    refine ⟨c.ring (x.val none ^ (n + d.2).toNat * p.ring b),
      ⟨_, (𝔅).mul_mem ((𝔅).pow_mem (x.mem _) _) (p.map_mem (X.O.mem_of_eq hb (sd d))) (Prod.ext ?_ ?_), rfl⟩, (Sc _).trans (congrArg i.ring ?_)⟩
    · exact show (n + d.2).toNat • (0 : X.G) + d.1 = n • 0 + d.1 by simp
    · exact show (n + d.2).toNat • (1 : ℤ) + 0 = n • 1 + d.2 by simp only [nsmul_eq_mul]; omega
    · rw [map_mul, map_pow, sx, sp]; simp

end GaussianCohomology.Weil
