import Gln.GaussianModel.Cohomology.Spreading.LinearSystems
import Gln.GaussianModel.Cohomology.Spreading.Equations
import Gln.GaussianModel.Cohomology.Lifting.Family

noncomputable section

namespace GaussianCohomology.Spread

open Finset RamanujanBound Variety Function Filter

variable {k K σ : Type} [Field k] [Field K] {T X : Variety k} {T' Y : Variety K} {j : Map Y X} {h : X.G} {l : Y.G}

theorem Presents.toCut {Y : Variety k} {f : Map Y X} {I J : Ideal X.A} [X.Homog I] [X.Homog J] {u} (p : Presents f (I ⊔ J) u) :
    Presents (f.toCut I (le_sup_left.trans p.ker)) (J.map (X.cutMap I).ring) ((X.cutMap I).form u) where
  ker := Ideal.map_le_iff_le_comap.2 (le_sup_right.trans p.ker)
  irr := (Ideal.map_map (X.cutMap I).ring _).trans_le p.irr
  deg := p.deg
  one := p.one
  notMem x m := ((X.cutMap I).mem_pt u.mem).not.1 (p.notMem _ (sup_le ((X.range_pt_cut I).le ⟨x, rfl⟩) ((X.cutMap I).le_pt.2 m)))
  inj g := by
    obtain ⟨r, e⟩ := p.inj g
    refine ⟨(X.cutMap I).alg.toLinearMap ∘ₗ r, ?_⟩
    rintro _ ⟨a, m, rfl⟩
    exact Ideal.mem_quotient_iff_mem_sup.2 ((sup_comm I J).le (e a m))
  surj g := (p.surj g).mono fun n H b m => have ⟨a, m, e⟩ := H b m; ⟨_, (X.cutMap I).map_mem m, e⟩

section

variable (D : X.Double h) (E : Y.Double l) (e : j.deg h = l) (ef : j.ring D.f = E.f) (eQ : j.ring D.Q = E.Q)

theorem irr_cover (le : X.irr.map j.ring ≤ Y.irr.radical) : D.cover.irr.map (D.map j E e ef eQ).ring ≤ E.cover.irr.radical := by
  have : (D.map j E e ef eQ).ring.comp D.proj.ring = E.proj.ring.comp j.ring := RingHom.ext (by simp)
  change (X.irr.map D.proj.ring).map _ ≤ (Y.irr.map E.proj.ring).radical
  rw [Ideal.map_map, this, ← Ideal.map_map]
  exact (Ideal.map_mono le).trans (Ideal.map_radical_le _)

theorem ground_cover {τ : k →+* K} (g : j.Ground τ) : (D.map j E e ef eQ).Ground τ := by
  have val (z : D.cover.A) : (D.map j E e ef eQ).ring z = (⟨j.ring z.1, j.ring z.2⟩ : QuadraticAlgebra Y.A E.Q E.f) := E.add_mul_w ..
  refine ⟨.of_universal (map_add _) (fun c z => ?_) (fun M _ _ v => ?_) fun p q H => LinearMap.ext fun z => ?_, g.bijective, irr_cover D E e ef eQ g.irr_le⟩
  · rw [val, val]
    exact QuadraticAlgebra.ext (g.induces.smul ..) (g.induces.smul ..)
  · obtain ⟨a, ha⟩ := g.induces.exists_lift (v.comp D.proj.alg.toLinearMap) (map_add _) (map_smulₛₗ _)
    obtain ⟨b, hb⟩ := g.induces.exists_lift (v.comp (LinearMap.mulRight k D.w ∘ₗ D.proj.alg.toLinearMap)) (map_add _) (map_smulₛₗ _)
    exact ⟨a ∘ₗ ⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩ + b ∘ₗ ⟨⟨(·.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun z => by
      rw [val]; exact congr($(ha z.1) + $(hb z.2)).trans ((map_add v ..).symm.trans (congrArg v (D.add_mul_w z.1 z.2)))⟩
  · obtain ⟨a, b, rfl⟩ := E.exists_eq z
    have (a : Y.A) (z : D.cover.A) : p (E.proj.alg a * (D.map j E e ef eQ).ring z) = q (E.proj.alg a * (D.map j E e ef eQ).ring z) :=
      g.induces.induction (fun a => by simpa using H (D.proj.ring a * z)) (by simp +contextual [-Map.alg_apply]) (by simp +contextual [add_mul]) a
    simpa using congr($(this a 1) + $(this b D.w))

include e ef eQ in
theorem exists_ground_cover {τ : k →+* K} (g : j.Ground τ) :
    ∃ c : Map E.cover D.cover, c.Ground τ ∧ D.proj.comp c = j.comp E.proj ∧ D.inv.comp c = c.comp E.inv :=
  ⟨D.map j E e ef eQ, ground_cover D E e ef eQ g, by simp, D.map_ext (Map.ext (RingHom.ext (by simp)) rfl) (by simp [ef])⟩

variable [Algebra k K] {x : X.System (Option σ)} {t : σ → K}

@[simps] def pullSystem {Y : Variety k} (f : Map Y X) (x : X.System σ) : Y.System σ := ⟨f.deg x.deg, fun a => f.ring (x.val a), fun a => f.map_mem (x.mem a),
  f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono x.irr_le).trans <| (Ideal.map_radical_le _).trans <| by
    rw [Ideal.map_span, ← Set.range_comp]; rfl⟩

theorem generic_cover (g : j.GenericFibre x t) : (D.map j E e ef eQ).GenericFibre (pullSystem D.proj x) t := by
  refine ⟨g.vars, g.ne_zero, g.deg_surjective, g.deg_eq_zero, irr_cover D E e ef eQ g.irr_le,
    fun a => (D.lift_proj ..).trans (congrArg E.proj.ring (g.ring_val a)), eq_top_iff.2 fun z _ => ?_, fun B _ _ f c v => ?_⟩
  · have : ⊤ ≤ (Algebra.adjoin K (.range (D.map j E e ef eQ).ring)).comap E.proj.alg :=
      g.adjoin.ge.trans (Algebra.adjoin_le (Set.range_subset_iff.2 fun a => Algebra.subset_adjoin ⟨_, D.lift_proj _ _ _ _ a⟩))
    obtain ⟨a, b, rfl⟩ := E.exists_eq z
    exact add_mem (@this a trivial) (MulMemClass.mul_mem (@this b trivial) (Algebra.subset_adjoin ⟨_, D.lift_w ..⟩))
  obtain ⟨u, hu⟩ := g.lift B (f.comp D.proj.ring) c v
  let w : E.cover.A →+* B := E.liftRing u (f D.w) (by simpa [← ef, ← eQ, hu] using congr(f $(D.w_eq)))
  refine ⟨⟨w, fun c => show u (algebraMap K _ c) + u 0 * _ = _ by simp⟩, fun z => (congrArg w (E.add_mul_w (j.ring z.1) (j.ring z.2))).trans ?_⟩
  refine Eq.trans (show u (j.ring z.1) + u (j.ring z.2) * _ = _ by simp [hu]) (congrArg f (D.add_mul_w z.1 z.2))

theorem generic_prod [j.Linear] {e : Map T' T} (gT : e.Ground (algebraMap k K)) (g : j.GenericFibre x t) : ∃ (J : Map (T'.prod Y) (T.prod X)) (_ : J.Linear),
    (T.fst X).comp J = e.comp (T'.fst Y) ∧ (T.snd X).comp J = j.comp (T'.snd Y) ∧ J.GenericFibre (pullSystem (T.snd X) x) t := by
  have gX := ground_extend K X
  obtain ⟨J, _, a, b⟩ : ∃ (J : Map (T'.prod Y) (T.prod X)) (_ : J.Linear), (T.fst X).comp J = e.comp (T'.fst Y) ∧ (T.snd X).comp J = j.comp (T'.snd Y) := by
    have : (gT.prodMap gX).Linear := ⟨(gT.prod gX).commutes⟩
    let q := (Map.id T').prodMap j.toExtend
    exact ⟨(gT.prodMap gX).comp q, inferInstance, congr(($(gT.fst_prodMap gX)).comp q).trans (congrArg e.comp (Map.fst_pair ..)),
      congr(($(gT.snd_prodMap gX)).comp q).trans ((congrArg (X.extendMap K).comp (Map.snd_pair ..)).trans congr(($(j.extendMap_toExtend)).comp (T'.snd Y)))⟩
  have l : J.ring.comp (T.fst X).ring = (T'.fst Y).ring.comp e.ring := congr(($a).ring)
  have r : J.ring.comp (T.snd X).ring = (T'.snd Y).ring.comp j.ring := congr(($b).ring)
  have deg (d : T.G × X.G) : J.deg d = (e.deg d.1, j.deg d.2) := (congrArg J.deg d.fst_add_snd.symm).trans <|
    (J.deg.map_add ((T.fst X).deg d.1) ((T.snd X).deg d.2)).trans (congr(($a).deg d.1 + ($b).deg d.2).trans (Prod.ext (add_zero _) (zero_add _)))
  refine ⟨J, ‹_›, a, b, g.vars, fun z => g.ne_zero (congrArg Prod.snd z), fun d => (gT.bijective.2.prodMap g.deg_surjective d).imp fun d => (deg d).trans,
    fun {d} => ?_, ?_, fun c => congr($r (x.val c)).trans ((congrArg (T'.snd Y).ring (g.ring_val c)).trans ((T'.snd Y).alg.commutes _)),
    eq_top_iff.2 fun z _ => ?_, fun B _ _ f c v => ?_⟩
  · rw [deg d]
    change (e.deg d.1, j.deg d.2) = (0, 0) ↔ ∃ n : ℤ, (n • (0 : T.G), n • x.deg) = (d.1, d.2)
    simp only [Prod.mk.injEq, map_eq_zero_iff _ gT.bijective.1, g.deg_eq_zero, smul_zero, exists_and_left, eq_comm (b := d.1)]
  · refine (Ideal.map_mul J.ring (T.irr.map (T.fst X).ring) (X.irr.map (T.snd X).ring)).trans_le (le_trans ?_ (Ideal.radical_mul ..).ge)
    rw [Ideal.map_map, Ideal.map_map, l, r, ← Ideal.map_map, ← Ideal.map_map]
    exact Ideal.mul_le_inf.trans (inf_le_inf ((Ideal.map_mono gT.irr_le).trans (Ideal.map_radical_le _)) ((Ideal.map_mono g.irr_le).trans (Ideal.map_radical_le _)))
  · let A := Algebra.adjoin K (.range J.ring)
    have p (a : T'.A) : a ∈ A.comap (T'.fst Y).alg :=
      gT.induces.induction (fun a => Algebra.subset_adjoin ⟨_, congr($l a)⟩) (fun c _ m => Subalgebra.smul_mem _ m c) (fun _ _ => add_mem) a
    have q : ⊤ ≤ A.comap (T'.snd Y).alg := g.adjoin.ge.trans (Algebra.adjoin_le (Set.range_subset_iff.2 fun a => Algebra.subset_adjoin ⟨_, congr($r a)⟩))
    exact TensorProduct.inductionOn (motive := (· ∈ A)) z (fun a b => Set.mem_of_eq_of_mem
      ((Algebra.TensorProduct.tmul_mul_tmul (R := K) a 1 1 b).trans (by simp)).symm (A.mul_mem (p a) (@q b trivial))) fun _ _ => A.add_mem
  obtain ⟨u, hu⟩ := gT.induces.exists_algHom (f.comp (T.fst X).ring) c
  obtain ⟨w, hw⟩ := g.lift B (f.comp (T.snd X).ring) (fun a => (congrArg f ((T.snd X).alg.commutes a)).trans (c a)) v
  let F : (T'.prod Y).A →ₐ[K] B := Algebra.TensorProduct.productMap u w
  refine ⟨F, RingHom.congr_fun (Algebra.TensorProduct.ringHom_ext (f := F.toRingHom.comp J.ring) (g := f) (RingHom.ext fun a => ?_) (RingHom.ext fun a => ?_))⟩
  · exact congr(F ($l a)).trans ((Algebra.TensorProduct.productMap_left_apply u w _).trans (hu a))
  · exact congr(F ($r a)).trans ((Algebra.TensorProduct.productMap_right_apply u w _).trans (hw a))

end

variable [Algebra k K]

structure Degeneration (f : X.A) (p : Map Y X) (inv : Map Y Y) (t : Unit → K) where
  {P : Variety k}
  [projective : P.Projective]
  j : Map Y P
  π : Map P X
  ι : Map P P
  s : Map X P
  [lj : j.Linear]
  [lπ : π.Linear]
  [lι : ι.Linear]
  [ls : s.Linear]
  x : P.System (Option Unit)
  (w w' : P.Form)
  generic : j.GenericFibre x t
  flat : IsSMulRegular P.A (x.val (some ()))
  π_j : π.comp j = p
  ι_j : ι.comp j = j.comp inv
  π_s : π.comp s = .id X
  ι_x (a : Option Unit) : ι.ring (x.val a) = x.val a
  ι_w : ι.ring w'.val = w.val
  mul : x.val (some ()) ∣ w.val * w'.val
  add : w.val + w'.val = x.val none * π.ring f
  presents : Presents s (.span {x.val (some ())} ⊔ .span {w.val}) (x.form none)

attribute [instance] Degeneration.projective Degeneration.lj Degeneration.lπ Degeneration.lι Degeneration.ls

theorem regular_snd {a : X.A} (r : IsSMulRegular X.A a) : IsSMulRegular (T.prod X).A ((T.snd X).ring a) := by
  have : LinearMap.mulLeft k ((1 : T.A) ⊗ₜ[k] a) = (LinearMap.mulLeft k a).lTensor T.A := by ext; simp
  exact show Injective (LinearMap.mulLeft k ((1 : T.A) ⊗ₜ[k] a)) from this ▸ Module.Flat.lTensor_preserves_injective_linearMap _ r

variable (X) in
theorem exists_origin : ∃ (s : Map X (X.prod (space k (Option Unit)))) (_ : s.Linear), (X.fst _).comp s = .id X ∧ (∀ g : X.G × ℤ, s.deg g = g.1) ∧
    (∀ a, s.ring ((coords X _).val a) = a.elim 1 0) ∧ ∀ g : X.G × ℤ, ∀ a ∈ (X.prod (space k (Option Unit))).deg g,
      (coords X _).val (some ()) ∣ a - (coords X (Option Unit)).val none ^ g.2.toNat * (X.fst _).ring (s.ring a) := by
  let S : X.System (Option Unit) := ⟨0, (·.elim 1 0), Option.forall.2 ⟨X.one_mem, fun _ => zero_mem _⟩,
    le_top.trans (((Ideal.eq_top_iff_one (α := X.A) _).2 (Ideal.subset_span (Set.mem_range_self (f := fun a : Option Unit => a.elim (1 : X.A) 0) none))).ge.trans Ideal.le_radical)⟩
  let s := (Map.id X).pair S.map
  let x := coords X (Option Unit)
  have l (a) : s.ring ((X.fst _).ring a) = a := congr(($((Map.id X).fst_pair S.map)).ring a)
  have r (a) : s.ring (x.val a) = a.elim 1 0 := congr(($((Map.id X).snd_pair S.map)).ring (MvPolynomial.X a)).trans (MvPolynomial.aeval_X ..)
  refine ⟨s, inferInstance, Map.fst_pair .., fun g => show g.1 + g.2 • 0 = g.1 by simp, r, fun g a ha => ?_⟩
  let C (a) := x.val (some ()) ∣ a - x.val none ^ g.2.toNat * (X.fst _).ring (s.ring a)
  have add (a b) (p : C a) (q : C b) : C (a + b) := (dvd_add p q).trans (dvd_of_eq (by simp only [map_add]; ring))
  refine prod_induction (C := C) ha (fun a _ (p : MvPolynomial (Option Unit) k) hp => ?_) add
  refine MvPolynomial.IsWeightedHomogeneous.induction_on (motive := fun p _ => C (a ⊗ₜ p)) ((congrArg C (TensorProduct.tmul_zero ..)).mpr (show C 0 by simp [C]))
    (fun _ _ _ _ p q => (congrArg C (TensorProduct.tmul_add ..)).mpr (add _ _ p q)) (fun d c e => ?_) hp
  have : a ⊗ₜ[k] MvPolynomial.monomial d c = (c • a) ⊗ₜ 1 * ((1 ⊗ₜ .X none) ^ d none * (1 ⊗ₜ .X (some ())) ^ d (some ())) := by
    simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
    simp [MvPolynomial.monomial_eq, MvPolynomial.C_mul', TensorProduct.smul_tmul]
  refine (congrArg C (this.trans (show _ = (X.fst _).ring (c • a) * (x.val none ^ d none * x.val (some ()) ^ d (some ())) from rfl))).mpr ?_
  replace e : g.2.toNat = d none + d (some ()) := by
    rw [← e, ← Int.toNat_natCast (_ + _)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [C, map_mul, map_pow, l, r, e]
  generalize (X.fst (space k (Option Unit))).ring = u, x.val = y
  obtain _ | n := d (some ())
  · simp [mul_comm (u _)]
  · simpa using ((dvd_pow_self _ n.succ_ne_zero).mul_left _).mul_left _

theorem nonempty_degeneration [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] {t : Unit → K} (v : Variables k t) (g : j.Ground (algebraMap k K))
    (D : X.Double h) (E : Y.Double l) (e : j.deg h = l) (ef : j.ring D.f = E.f) (eQ : t () • j.ring D.Q = E.Q) :
    Nonempty (Degeneration D.f (j.comp E.proj) E.inv t) := by
  obtain ⟨J, _, rfl, gen⟩ := exists_genericFibre v g
  obtain ⟨s, _, ps, sd, sx, key⟩ := exists_origin X
  let B := X.prod (space k (Option Unit))
  let p : Map B X := X.fst _
  let x := coords X (Option Unit)
  let C : B.Double (x.deg + p.deg h) := ⟨x.val none * p.ring D.f, x.val (some ()) * (x.val none * p.ring D.Q), B.mul_mem (x.mem _) (p.map_mem D.f_mem) rfl,
    B.mul_mem (x.mem _) (B.mul_mem (x.mem _) (p.map_mem D.Q_mem) rfl) (by rw [map_add]; abel)⟩
  have a : J.deg (x.deg + p.deg h) = l := by rw [map_add, gen.deg_val, zero_add]; exact e
  have b : J.ring C.f = E.f := by rw [map_mul, gen.ring_none, one_mul]; exact ef
  have c : J.ring C.Q = E.Q := by rw [map_mul, map_mul, gen.ring_none, one_mul, gen.ring_val, ← Algebra.smul_def]; exact eQ
  let S := C.lift s 0 (zero_mem _) (by simp [C, x, sx])
  let y := pullSystem C.proj x
  let π := p.comp C.proj
  have sp (a) : s.ring (p.ring a) = a := congr(($ps).ring a)
  have πS : π.comp S = .id X := (congrArg p.comp (show C.proj.comp S = s from C.proj_comp_lift ..)).trans ps
  have : (C.map J E a b c).Linear := ⟨fun z => (C.lift_proj ..).trans (Map.Linear.commutes (f := J.comp E.proj) z)⟩
  refine ⟨⟨C.map J E a b c, π, C.inv, S, y, ⟨_, C.w, C.w_mem⟩, C.inv.form ⟨_, C.w, C.w_mem⟩, generic_cover C E a b c gen,
    fun u w z => QuadraticAlgebra.ext ?_ ?_, congrArg p.comp (show C.proj.comp (C.map J E a b c) = J.comp E.proj from C.proj_comp_lift ..),
    C.map_ext (Map.ext (RingHom.ext (by simp)) rfl) (by simp [b]), πS,
    fun _ => C.inv_proj _, by simp, ⟨-C.proj.ring (x.val none * p.ring D.Q), ?_⟩, by simp [y, π, C], ?_⟩⟩
  iterate 2
    apply regular_snd (T := X) (X := space k (Option Unit)) (MvPolynomial.isRegular_X (n := some ())).1
    have : x.val (some ()) • u = x.val (some ()) • w := (Algebra.smul_def ..).trans (z.trans (Algebra.smul_def ..).symm)
    first | exact congrArg QuadraticAlgebra.re this | exact congrArg QuadraticAlgebra.im this
  · have : _ = y.val (some ()) * _ := C.w_eq.trans (map_mul ..)
    simp only [Map.form_val, C.inv_w]
    linear_combination -this
  refine ⟨sup_le ?_ ?_, ?_, fun g => ⟨_, sd (g, 0)⟩, by simp [S, y, x, sx], fun z m (n : y.val none ∈ _) => z.relevant ?_, fun (g : X.G × ℤ) => ?_, fun (g : X.G × ℤ) => ?_⟩
  iterate 2 exact (Ideal.span_singleton_le_iff_mem _).2 (by simp [S, y, x, sx])
  · exact (Ideal.map_mono ((Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_left)).trans (Ideal.map_map p.ring C.proj.ring).le)).trans
      (((Ideal.map_map π.ring S.ring).trans congr(X.irr.map ($πS).ring)).trans (Ideal.map_id _)).le
  · exact y.irr_le.trans (z.isPrime.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2
      (Option.forall.2 ⟨n, fun _ => m (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))⟩))))
  · refine ⟨LinearMap.mulLeft k (y.val none ^ (g.2.toNat + 1)) ∘ₗ π.alg.toLinearMap, fun z hz => ?_⟩
    obtain ⟨q, e⟩ := map_dvd C.proj.ring (key g z.1 hz.1)
    rw [← Ideal.span_insert, ← show _ = z from C.add_mul_w z.1 z.2]
    refine Ideal.mem_span_pair.2 ⟨y.val none * q, y.val none * C.proj.ring z.2, ?_⟩
    simp [S, y, π, p] at e ⊢
    linear_combination -C.proj.ring (x.val none) * e
  · filter_upwards [eventually_ge_atTop (-g.2).toNat] with n l b hb
    refine ⟨y.val none ^ (n + g.2).toNat * π.ring b, Variety.mul_mem _ (Variety.pow_mem _ (y.mem _) _) (π.map_mem (X.O.mem_of_eq hb (sd g))) (Prod.ext ?_ ?_),
      by simp [S, y, x, sx, π, sp]⟩
    · exact show (n + g.2).toNat • (0 : X.G) + g.1 = n • 0 + g.1 by simp
    · exact show (n + g.2).toNat • (1 : ℤ) + 0 = n • 1 + g.2 by simp only [nsmul_eq_mul]; omega

end GaussianCohomology.Spread
