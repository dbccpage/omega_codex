import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.NewformCorrespondence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalNewforms (sys)
open GeneralLinearForms.Local (Has)

theorem discriminant [Footing] : Discriminant := by
  obtain ⟨-, fo, t, -⟩ := Examples₂.examples
  have arc {a : Pl ℚ → ℝ} {l c} (h : Link.ST.Arc (fun _ : Unit => a) l c) : Arc a l c := fun x y h1 h2 h3 => by
    have := h (fun _ => x) (fun _ => y) fun _ => ⟨h1, h2, h3⟩
    simp only [forall_const, Fintype.prod_unique] at this
    unfold ModelCorollaries.Statement.HasMean ModelCorollaries.Statement.primesNormLe at this
    unfold HasMean q
    convert this
  obtain ⟨s1, s2⟩ := t.satoTate
  refine ⟨t.value, t.deligne, t.riemann, ⟨(s2 trivial).1.mono fun v h => h (), arc (s2 trivial).2, arc s1⟩, ?_, fo.discriminant.imp fun _ => (isAdelisation₂_iff ..).2, ?_⟩
  · obtain ⟨σ, e, a, b⟩ := fo.generic
    have e : ∀ᶠ v in cofinite, ‖(σ.params v).sum‖ = ‖tau₀ (nm v)‖ := e.mono fun v e => by rw [e, Examples₂.delta, Examples₂.sum_two]; rfl
    refine ⟨ModelCorollaries.Statement.SatoTateLaw₂.mean_congr a (e.mono fun v e => by rw [e]), fun f => b ((f.union (Set.Finite.image (fun v => ‖(σ.params v).sum‖) e)).subset ?_)⟩
    rintro _ ⟨v, rfl⟩
    by_cases h : ‖(σ.params v).sum‖ = ‖tau₀ (nm v)‖
    exacts [.inl ⟨v, h.symm⟩, .inr ⟨v, h, rfl⟩]
  obtain ⟨⟨f, -, h⟩, -⟩ := Examples₂.s_tau
  have ei (x : ℂ) (p : ℕ) (hp : p.Prime) : hecke (.hol 11) (1 : DirichletCharacter ℂ 1) (x • ⇑f) p = Examples₂.normalisedTau p • x • ⇑f := funext fun z => by
    have := h.3 p hp (fun d => hp.ne_one (Nat.dvd_one.1 d)) z
    simp only [hecke, Kind.k, Pi.smul_apply, smul_eq_mul, Examples₂.normalisedTau, ← Finset.mul_sum]
    rw [show ((11 : ℕ) : ℤ) + 1 - 1 = 12 - 1 by norm_num, div_mul_eq_mul_div, mul_left_comm (Examples₂.tau p), ← this]
    congr 1; ring
  have nw : IsNew (.hol 11) (1 : DirichletCharacter ℂ 1) f Examples₂.normalisedTau :=
    ⟨⟨one_pos, ⟨⟨f, rfl⟩, fun γ hγ z => (h.1 γ hγ z).trans (by norm_cast)⟩, fun z => h.2 (DFunLike.coe_injective z), fun p hp _ => by simpa using ei 1 p hp⟩,
      by rintro g ⟨M, d, -, -, lt, dv, -⟩; obtain rfl : M = 0 := by omega
         simp at dv⟩
  obtain ⟨x, b, e, η, n⟩ := atkinLehner.normal nw
  have eb (p : ℕ) (hp : p.Prime) : b p = tau₀ p := smul_left_injective ℂ n.ne ((n.all p hp).symm.trans (ei x p hp))
  obtain ⟨σ, a⟩ := exists_attached n
  have cu := (MainStatements₂.goodOf.fields ℚ gq).functoriality.2 σ
  have sy (m) (hm : m ≥ 1) := (a.squarefree squarefree_one rfl m hm).1
  have sa (v) : Satake {σ} v (two (tau₀ (nm v)) 1) := ⟨by simp [Isobaric.conductor, (a.finite v).2], by
    rw [Sum.roots_single, (a.finite v).1, roots_eq, Examples₂.roots_one, eb _ (Examples₂.prime_placeNorm v)]; rfl⟩
  refine ⟨σ, sa, cu.adjoint.2 ⟨sy 2 one_le_two, ?_⟩, ⟨Rat.castHom ℂ, ?_⟩, fun m => (cu.down m (m + 1) m.le_succ).1 (sy _ m.succ_pos)⟩
  · have rk : (altPow 2 σ).rank = 1 := rank_eq (β := fun p => exterior 2 (two (tau₀ p) 1)) (.of_forall fun v => (dictionary_rat.lifts.of_powers σ 2 v _ (sa v)).2.2) (.of_forall fun v => by
      rw [sys, exterior, Multiset.card_map, Multiset.card_powersetCard]
      erw [Examples₂.card_two]; rfl)
    have le := Multiset.card_nsmul_le_sum (s := (altPow 2 σ).map CuspidalRep.n) (a := 1) fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      exact y.pos
    rw [Multiset.card_map, smul_eq_mul, mul_one] at le
    refine le_antisymm (le.trans_eq rk) (Multiset.card_pos.2 fun z => ?_)
    rw [z] at rk
    exact zero_ne_one rk
  · rw [a.exponents]
    exact ⟨_, Multiset.mem_cons_self .., _, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _), by norm_num [Kind.s]⟩

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := ⟨fun E _ => by
  obtain ⟨gl, mo⟩ := Footing.fields.1.2.2.2.2 K g
  have k := GoodField₂.formProperties_of_good g
  obtain ⟨W, d, c⟩ := Examples₂.EllipticCurveExamples.exists_model E
  obtain ⟨s, n⟩ := Examples₂.s_curves.places K W d
  have ct : ∀ᶠ v : Pl K in cofinite, Link.CountsAt K 1 (Examples₂.cubic W) v (Examples₂.weil (GaussianFoundations.EllipticCurves.trace E v) (nm v)) := by
    refine (Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.1 d)).compl_mem_cofinite |> (mem_of_superset · fun v hv => ?_)
    have hv : W.Δ ∉ v.asIdeal := mt Ideal.dvd_span_singleton.2 hv
    have := n v hv
    rw [Examples₂.weierstrassFrobeniusTrace, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at this
    rw [Set.mem_ofPred_eq, (GaussianFoundations.SlidingFunctions.Elliptic.of_model ⟨hv, c⟩).2]
    exact this
  have e : (fun v : Pl K => (Examples₂.weil (GaussianFoundations.EllipticCurves.trace E v) (nm v) 1).map (fun z : ℂ => z / (√(Ideal.absNorm v.asIdeal : ℝ) ^ 1 : ℝ))) = Examples₂.ofCurve E :=
    funext fun v => Examples₂.EllipticCurveExamples.normalise _ (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  have m := mo.automorphic.2 1 1 _ s _ ct 1 one_le_two
  rw [e] at m
  obtain ⟨Y, u, sa, I⟩ := m
  choose L I using I
  have x (τ) := Examples₂.s_exp K (Examples₂.s_const K (Examples₂.s_cos K)) gl.functoriality.2 Y _ τ _ ⟨u, sa⟩ (I τ).1 (I τ).2
  obtain ⟨S, z, cd, r, st, inf⟩ := k.shift.ex Y (sa.mono fun _ h => ⟨_, h⟩)
  obtain ⟨P, rfl⟩ : ∃ P : Isobaric K, S = P.map fun σ => (σ, (0 : ℝ)) :=
    ⟨S.map Prod.fst, by rw [Multiset.map_map]; exact ((Multiset.map_congr rfl fun y hy => show (y.1, (0 : ℝ)) = y from Prod.ext rfl (z u y hy).symm).trans (Multiset.map_id' S)).symm⟩
  refine ⟨P, sa.mono fun v h => ((k.sum.sat P v _).1 (st v _ h)).2, (Sum.size k.shift P).2.symm.trans (r.trans (x (Classical.arbitrary _)).1), fun τ => ?_, fun ⟨t⟩ => ?_⟩
  · rw [← (x τ).2.1, (k.shift.inf _ τ _).1 (inf τ _ (I τ).1)]
    simp [Isobaric.exponents, Multiset.bind_map]
  · rw [Multiset.card_map] at cd
    exact cd.trans ((x (Complex.ofRealHom.comp t)).2.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z => Complex.conj_ofReal _)))⟩

theorem modularity [Footing] : Examples₂.Modularity := fun W hW => by
  have : (W.map (Int.castRingHom ℚ)).IsElliptic := ⟨by simpa using hW⟩
  obtain ⟨P, s, rk, i, one⟩ := (onGood ℚ gq).elliptic (W.map (Int.castRingHom ℚ))
  obtain ⟨σ, rfl⟩ := Multiset.card_eq_one.1 (one ⟨Rat.castHom ℝ⟩)
  rw [Sum.roots_single] at s
  obtain ⟨N, χ, f, c, ξ, n, a⟩ := correspondence.evenWeight σ 1 (by simpa [Isobaric.rank] using rk) ⟨1, one_pos, s.mono fun v s => by rw [s, pow_one]; exact Examples₂.prod_two _ _⟩
    odd_one fun τ => by simpa [Isobaric.exponents] using i τ
  have n : ClassicalNewforms.Normal (.hol 1) χ f c 0 ξ := (normal_iff ..).1 n
  have ev : ∀ᶠ v : Pl ℚ in cofinite, ClassicalNewforms.roots χ c (nm v) = Examples₂.two (Examples₂.weierstrassFrobeniusTrace (W.map (Int.castRingHom (ZMod (nm v)))) / rt (nm v)) 1 := by
    filter_upwards [s, off (N := W.Δ.natAbs) (by simpa using hW)] with v s g
    rw [← Examples₂.trace_int W v g]
    exact (a.finite v).1.symm.trans s
  have b := (Examples₂.Back.atTop_of_cofinite (P := fun p => ClassicalNewforms.roots χ c p = Examples₂.two (Examples₂.weierstrassFrobeniusTrace (W.map (Int.castRingHom (ZMod p))) / rt p) 1)
    ((pl.injective.tendsto_cofinite.eventually ev).mono fun p h => by rwa [nm_pl_prime] at h)).mono fun p k pr => Examples₂.Back.of_roots (k pr)
  obtain rfl := Examples₂.Back.trivial_char n.pos (b.mono fun p k pr => (k pr).2)
  obtain ⟨f, rfl⟩ := Examples₂.Back.cusp n.pos n.form
  have e (m) : (qExpansion 1 f).coeff m = rt m ^ 1 * c m := (ModularFormClass.qExpansion_coeff_unique one_pos (by simp) (Examples₂.Back.series n) m).symm
  refine ⟨N, n.pos, f, (e 1).trans (by simp [n.coeff.1]), ?_⟩
  filter_upwards [b, eventually_gt_atTop N] with p b lt hp
  have z0 := Examples₂.natSqrt_ne_zero_of_ne_zero hp.ne_zero
  refine ⟨(e p).trans (by rw [(b hp).1, pow_one, mul_div_cancel₀ _ z0]), fun z => ?_⟩
  have := congrFun (n.all p hp) z
  simp only [ClassicalNewforms.hecke, ClassicalNewforms.ArchimedeanType.k, (b hp).2, Nat.cast_one, add_sub_cancel_right, zpow_one, one_mul, Pi.smul_apply, smul_eq_mul] at this
  refine ((div_eq_iff z0).1 this).trans ?_
  refine Eq.trans ?_ (congrArg (· * f z) (e p).symm)
  simp only [pow_one]; ring

theorem curves [Footing] : Curves := by
  refine ⟨fun K _ _ W d => ?_, fun W p d l hp => ?_, Examples₂.s_curves.first, modularity⟩
  swap
  · have n := (Examples₂.s_curves.primes W d).2 p l hp
    refine ⟨fun z hz => by simpa using n.1 1 z hz, fun F _ _ m c => ?_⟩
    have := n.2 F m c
    simp only [Examples₂.cubic, Set.mem_singleton_iff, forall_eq] at this
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Examples₂.weil, powerSum]
    simp
    change _ = _ - (Multiset.map _ (Examples₂.two (Examples₂.weierstrassFrobeniusTrace _) _)).sum
    ring
  obtain ⟨s, n⟩ := Examples₂.s_curves.places K W d
  refine ⟨fun f hf => ?_, s.2, fun v hv => ⟨fun z hz => by simpa using (n v hv).1 1 z hz, fun F _ _ φ m k c => ((n v hv).2 F φ m k c).trans ?_⟩⟩
  · exact (s.1 _ ⟨f, hf, rfl⟩).imp fun _ h => MvPolynomial.IsHomogeneous.of_map (FaithfulSMul.algebraMap_injective _ _) h
  · simp only [Finset.sum_range_succ, Examples₂.weil, powerSum]
    simp
    change _ = _ - (Multiset.map _ (Examples₂.two (Examples₂.weierstrassFrobeniusTrace _) _)).sum
    ring

theorem free [Footing] : Free := ⟨newforms, dictionary, correspondence, discriminant, examples, curves⟩

end GeneralLinearForms.MainStatements₂.Classical2
