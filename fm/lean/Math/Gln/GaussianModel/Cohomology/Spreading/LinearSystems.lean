import Gln.GaussianModel.Cohomology.Spreading.ResolutionByPullbacks
import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Cohomology.Complexes.Support.Main
import Gln.GaussianModel.Cohomology.GenericFibre.Main
import Gln.GaussianModel.Cohomology.GenericFibre.FibreRing

noncomputable section

namespace GaussianCohomology.Spread

open Finset RamanujanBound Variety Function CategoryTheory GaussianFoundations.Laurent

variable {k : Type} [Field k] {P W : Variety k} {σ κ : Type} [Fintype σ] [W.Projective]

namespace Fibred

variable [LinearOrder σ] {p : Map P W} {F : Fibred p σ} [p.Linear] [P.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {Z : P.Rep R}

theorem Resolved.exists_chain (h : F.Resolved Z) {U : Set P.Point} (hU : ∀ y ∈ U, ∃ m D, F.Chart m D ∧ p.ring m.val ∉ y.ideal) :
    ∃ (N : ℕ) (L : ℕ → P.Rep R) (d : ∀ i, L (i + 1) ⟶ L i) (ε : L 0 ⟶ Z), (∀ i, (L i).IsSheaf ∧ (L i).cl ∈ pulled p R) ∧ (∀ i ≥ N, P.Null (L i)) ∧
      d 0 ≫ ε = 0 ∧ (∀ i, d (i + 1) ≫ d i = 0) ∧ P.SurjOn U ε.hom ∧ P.ExactOn U (d 0).hom ε.hom ∧ ∀ i, P.ExactOn U (d (i + 1)).hom (d i).hom := by
  have onto {L Z : P.Rep R} (f : L ⟶ Z) (h : ∀ m D, F.Chart m D → ∀ z, z ∈ sat (p.ring m.val) f.hom.range) : P.SurjOn U f.hom :=
    Mod.surjOn_of_deg f.mod fun y hy _ z _ =>
      have ⟨m, D, c, n⟩ := hU y hy
      have ⟨r, e⟩ := h m D c z
      ⟨_, mt (y.isPrime.mem_of_pow_mem r) n, e⟩
  induction h with
  | @nil Z h =>
    let O := Rep.pi fun _ : Empty => Z
    have null : P.Null O := fun x => Subsingleton.elim 0 x ▸ zero_mem _
    have e (Z : P.Rep R) : P.ExactOn U (0 : O ⟶ O).hom (0 : O ⟶ Z).hom :=
      .of_exact fun x => iff_of_true rfl ⟨0, Subsingleton.elim ..⟩
    exact ⟨0, fun _ => O, fun _ => 0, 0, fun _ => ⟨Rep.isSheaf_of_null null, ClassSpace.cl_of_null null ▸ zero_mem _⟩, fun _ _ => null, rfl, fun _ => rfl,
      onto _ fun m D c z => sat_mono bot_le (h m D c z), e _, fun _ => e _⟩
  | @cons M Z f s mem o _ ih =>
    obtain ⟨N, L, d, ε, a, b, z, z', c, e, e'⟩ := ih
    refine ⟨N + 1, fun i => i.casesOn M L, fun i => i.casesOn (ε ≫ Rep.fromKer f) d, f, fun i => i.casesOn ⟨s, mem⟩ a, ?_, Variety.Rep.hom_ext fun x => (ε x).2,
      fun i => i.casesOn (show d 0 ≫ ε ≫ Rep.fromKer f = 0 by rw [← Category.assoc, z, Limits.zero_comp]) z', onto f o, fun y hy => ?_,
      fun i => i.casesOn (fun y hy => ?_) e'⟩
    · rintro (_ | i) l
      exacts [by omega, b i (by omega)]
    all_goals have comp : y.stalkMap (f.hom.ker.subtype ∘ₗ ε.hom) = y.stalkMap f.hom.ker.subtype ∘ₗ y.stalkMap ε.hom :=
      LinearMap.ext (LocalizedModule.induction_on (by simp))
    · change Exact (y.stalkMap (f.hom.ker.subtype ∘ₗ ε.hom)) (y.stalkMap f.hom)
      rw [comp]
      exact (c y hy).comp_exact_iff_exact.2 (ExactOn.of_exact f.hom.exact_subtype_ker_map y hy)
    · change Exact (y.stalkMap (d 0).hom) (y.stalkMap (f.hom.ker.subtype ∘ₗ ε.hom))
      rw [comp]
      exact (InjOn.of_injective f.hom.ker.injective_subtype y hy).comp_exact_iff_exact.2 (e y hy)

variable (F) in
theorem exists_sub_mem [W.IsSmooth] (I : Ideal P.A) [P.Homog I] (hI : ∀ y ∉ P.zeros I, ∃ m D, F.Chart m D ∧ p.ring m.val ∉ y.ideal) {E : P.Rep R}
    (s : E.IsSheaf) : ∃ y, E.cl - ClassSpace.push (P.cutMap I) y ∈ pulled p R := by
  obtain ⟨Z, like, h⟩ := F.exists_resolved s
  obtain ⟨N, L, d, ε, a, b, z, z', c, e, e'⟩ := h.exists_chain (U := (P.zeros I)ᶜ) hI
  let O := Rep.pi fun _ : Empty => Z
  let X : ℤ → P.Rep R := fun | .ofNat 0 => Z | .ofNat (_ + 1) => O | .negSucc i => L i
  let δ : ∀ j, X j ⟶ X (j + 1) := fun | .ofNat _ => 0 | .negSucc 0 => ε | .negSucc (i + 1) => d i
  let K := CochainComplex.of X δ fun | .ofNat _ => Limits.zero_comp | .negSucc 0 => Limits.comp_zero | .negSucc 1 => z | .negSucc (i + 2) => z' i
  have exact : ∀ j, P.ExactOn (P.zeros I)ᶜ (δ j).hom (δ (j + 1)).hom := fun
    | .ofNat _ => .of_exact fun x => iff_of_true rfl ⟨0, Subsingleton.elim (α := O) ..⟩
    | .negSucc 0 => fun y hy x => iff_of_true (Subsingleton.elim (α := y.Stalk O) ..) (c y hy x)
    | .negSucc 1 => e
    | .negSucc (i + 2) => e' i
  obtain ⟨y, hy⟩ := ClassSpace.exists_sum_push_complex (fun _ : Unit => P.cutMap I) K (insert 0 ((range N).image Int.negSucc))
    (by simpa using ⟨like.isSheaf s, fun i _ => (a i).1⟩)
    (fun | .ofNat 0, n => by simp at n | .ofNat (_ + 1), _ => fun x => Subsingleton.elim (α := O) 0 x ▸ zero_mem _ | .negSucc i, n => b i (by simpa using n))
    fun j => by
      obtain ⟨j, rfl⟩ := add_right_surjective 1 j
      rw [add_sub_cancel_right]
      simpa [K, Set.iUnion_const] using exact j
  rw [sum_insert (by simp), sum_image (by simp [Set.InjOn]), Fintype.sum_unique, zpow_zero, one_smul] at hy
  refine ⟨y (), ?_⟩
  rw [like.cl, ← hy]
  exact (sub_add_cancel_left Z.cl _).symm ▸ neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (a i).2)

end Fibred

section

variable (z : κ → σ → W.A) {h : κ → W.G} (hz : ∀ a i, z a i ∈ W.deg (h a))

variable (W σ) in
def coords : (W.prod (space k σ)).System σ :=
  ⟨(W.snd (space k σ)).deg (1 : ℤ), fun i => (W.snd (space k σ)).ring (MvPolynomial.X i), fun i => (W.snd _).map_mem ((ordinary_space k σ).mem i),
    (Ideal.mul_le_inf.trans inf_le_right).trans <| (Ideal.map_mono (Ideal.le_radical.trans (ordinary_space k σ).irr.le)).trans <|
      (Ideal.map_radical_le _).trans (by rw [Ideal.map_span, ← Set.range_comp]; rfl)⟩

def universal (a : κ) : (W.prod (space k σ)).Form :=
  ⟨(W.fst _).deg (h a) + (coords W σ).deg, ∑ i, (W.fst _).ring (z a i) * (coords W σ).val i,
    sum_mem fun i _ => Variety.mul_mem _ ((W.fst _).map_mem (hz a i)) ((coords W σ).mem i) rfl⟩

abbrev equations : Ideal (W.prod (space k σ)).A := .span (.range fun a => (universal z hz a).val)

open MvPolynomial in
theorem exists_fibred [Fintype κ] [DecidableEq κ] [LinearOrder σ] : ∃ F : Fibred ((W.fst _).comp (cutMap _ (equations z hz))) σ,
    F.τ = (coords W σ).deg ∧ ∀ (L : κ → σ) (m : W.Form), m.val ∈ W.irr → (Matrix.of fun a b => z a (L b)).det ∣ m.val → F.Chart m (univ.image L) := by
  let q := cutMap _ (equations z hz)
  let p := (W.fst _).comp q
  let t i := q.ring ((coords W σ).val i)
  let e : (W.prod (space k σ)).A ≃+* MvPolynomial σ W.A := (algebraTensorAlgEquiv k W.A).toRingEquiv
  have e₁ (a) : e ((W.fst _).ring a) = C a := (algebraTensorAlgEquiv k W.A).commutes a
  have e₂ (i) : e ((coords W σ).val i) = X i := (algebraTensorAlgEquiv_tmul k W.A 1 (X i)).trans (by simp)
  have e₃ (a) : e (universal z hz a).val = ∑ i, C (z a i) * X i := by simp only [universal, map_sum, map_mul, e₁, e₂]
  have ev : eval₂Hom p.ring t = q.ring.comp e.symm.toRingHom :=
    ringHom_ext (fun a => (eval₂Hom_C ..).trans (congrArg q.ring (e.eq_symm_apply.2 (e₁ a))))
      fun i => (eval₂Hom_X' ..).trans (congrArg q.ring (e.eq_symm_apply.2 (e₂ i)))
  have onto : Surjective (eval₂Hom p.ring t) := ev ▸ Ideal.Quotient.mk_surjective.comp e.symm.surjective
  have ker : RingHom.ker (eval₂Hom p.ring t) = Ideal.span (.range fun a => ∑ i, C (z a i) * X i) := by
    rw [ev, ← RingHom.comap_ker, (Map.cuts_cutMap _).ker]
    refine (Ideal.comap_symm e).trans ?_
    simp only [Ideal.map_span, ← Set.range_comp, comp_def, e₃]
  refine ⟨⟨AddMonoidHom.snd W.G ℤ, (coords W σ).deg, t, fun i => q.map_mem ((coords W σ).mem i), rfl, fun _ _ e => congrArg Prod.fst e,
    fun g => ⟨fun e => ⟨g.1, Prod.ext rfl e.symm⟩, fun ⟨_, e⟩ => e ▸ rfl⟩, onto, ?_, ?_⟩, rfl, fun L m irr dvd => ⟨irr, ?_, fun l => ?_⟩⟩
  · change Ideal.map q.ring (W.irr.map (W.fst _).ring * Ideal.map (W.snd (space k σ)).ring (∏ _ : Unit, Ideal.span (X '' .univ))) = _
    rw [Ideal.map_mul, Ideal.map_map, Ideal.map_map, Fintype.prod_unique, Set.image_univ, Ideal.map_span, ← Set.range_comp]
    rfl
  · exact ⟨Ideal.Quotient.lift _ (constantCoeff.comp e.toRingHom) (show equations z hz ≤ RingHom.ker _ from
      Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by simp [e₃])), fun a => (congrArg constantCoeff (e₁ a)).trans (by simp)⟩
  · simpa only [eval₂Hom_C, eval₂Hom_X'] using depth_of_solve _ onto (.of z) ker L (D := univ.image L) (by simp) dvd
  · refine Ideal.mem_of_dvd _ (mul_dvd_mul_right (map_dvd p.ring dvd) _) ?_
    rw [RingHom.map_det]
    exact det_mul_mem (t := t) (.of fun a i => p.ring (z a i)) (fun a => by simpa using ker.ge (Ideal.subset_span (Set.mem_range_self a))) L
      (I := .span (t '' ↑(univ.image L)ᶜ)) (fun i n => Ideal.subset_span ⟨i, by simpa using n, rfl⟩) l

end

variable [W.IsSmooth] [Fintype κ] [DecidableEq κ] {K R R' : Type} [Field K] [Algebra k K] [OpField R] [OpField R'] [Algebra k R] [Algebra k R'] [Algebra K R']
  [IsScalarTower k K R'] {i : R →ₒ[k] R'} {t : σ → K} {W' : Variety K} [W'.Projective] [W'.IsSmooth] {e : Map W' W}

theorem exists_genericFibre (v : Variables k t) (g : e.Ground (algebraMap k K)) :
    ∃ j : Map W' (W.prod (space k (Option σ))), j.Linear ∧ (W.fst _).comp j = e ∧ j.GenericFibre (coords W _) t := by
  let u := (algebraMap K W'.A).comp (MvPolynomial.aeval (R := k) fun a : Option σ => a.elim 1 t).toRingHom
  let pt : Map W' (space k (Option σ)) := ⟨u, 0, fun _ => SetLike.algebraMap_mem_graded _ _, le_top.trans <| Ideal.le_radical.trans' <| Eq.ge <|
    (Ideal.eq_top_iff_one _).2 <| Set.mem_of_eq_of_mem (show 1 = u (.X none) by simp [u]) <| Ideal.mem_map_of_mem u <|
      (Fintype.prod_unique fun _ : Unit => Ideal.span (MvPolynomial.X (R := k) '' .univ)).ge (Ideal.subset_span ⟨none, trivial, rfl⟩)⟩
  have : pt.Linear := ⟨fun c => congrArg (algebraMap K W'.A) (AlgHom.commutes _ c)⟩
  have g' := ground_extend K (space k (Option σ))
  let j := (g.prodMap g').comp ((Map.id W').pair pt.toExtend)
  have a : (W.fst _).comp j = e := congr(($(g.fst_prodMap g')).comp ((Map.id W').pair pt.toExtend)).trans congr(e.comp $((Map.id W').fst_pair pt.toExtend))
  have b : (W.snd _).comp j = pt :=
    congr(($(g.snd_prodMap g')).comp ((Map.id W').pair pt.toExtend)).trans (congr((extendMap _ K).comp $((Map.id W').snd_pair pt.toExtend)).trans pt.extendMap_toExtend)
  have : (g.prodMap g').Linear := ⟨(g.prod g').commutes⟩
  exact ⟨j, inferInstance, a, .of_prod v (a ▸ g) rfl (fun _ => rfl) congr(($b).deg (1 : ℤ))
    fun a => congr(($b).ring (MvPolynomial.X a)).trans (congrArg (algebraMap K W'.A) (MvPolynomial.aeval_X ..))⟩

theorem mem_of_linear (v : Variables k t) (r : IsRational K i) (g : e.Ground (algebraMap k K)) (z : κ → Option σ → W.A) {h : κ → W.G}
    (hz : ∀ a i, z a i ∈ W.deg (h a)) {I : Ideal W'.A} [W'.Homog I] (hI : I = .span (.range fun a => ∑ s : Option σ, s.elim 1 t • e.ring (z a s)))
    {A : Submodule ℝ (ClassSpace (W'.cut I) R')} (closed : IsClosed (A : Set (ClassSpace (W'.cut I) R')))
    (pull : ∀ a, ClassSpace.pull (W'.cutMap I) (ClassSpace.change e (i.alg : R →+* R') a) ∈ A)
    (dep : ∀ E : (W'.cut I).Rep R', E.IsSheaf →
      (∀ y ∈ supp _ E, ∀ L : κ → Option σ, (W'.cutMap I).ring (e.ring (Matrix.of fun a b => z a (L b)).det) ∈ y.ideal) → E.cl ∈ A) (x) : x ∈ A := by
  let _ : LinearOrder (Option σ) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨F, τ, chart⟩ := exists_fibred z hz
  obtain ⟨j₀, _, rfl, gen₀⟩ := exists_genericFibre v g
  let q := cutMap _ (equations z hz)
  let p := (W.fst _).comp q
  replace hI : I = (equations z hz).map j₀.ring := by
    simp only [hI, Ideal.map_span, ← Set.range_comp, comp_def, universal, map_sum, map_mul, gen₀.ring_val, Algebra.smul_def, mul_comm]
    rfl
  have sub {X : Variety k} {Y : Variety K} {j : Map Y X} [j.Linear] {x} (h : j.GenericFibre x t) (J : Ideal X.A) [X.Homog J] (I : Ideal Y.A) [Y.Homog I]
      (e : I = J.map j.ring) : ∃ (j' : Map (Y.cut I) (X.cut J)) (x' : _), j'.Linear ∧ (X.cutMap J).comp j' = j.comp (Y.cutMap I) ∧ j'.GenericFibre x' t ∧
        x'.deg = x.deg ∧ ∀ a, x'.val a = (X.cutMap J).ring (x.val a) :=
    let j' := (j.comp (Y.cutMap I)).toCut J fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (e.ge (Ideal.mem_map_of_mem _ m))
    have : j'.Linear := ⟨Map.Linear.commutes (f := j.comp (Y.cutMap I))⟩
    ⟨j', ⟨x.deg, fun a => (X.cutMap J).ring (x.val a), fun a => (X.cutMap J).map_mem (x.mem a),
        (Ideal.map_mono x.irr_le).trans ((Ideal.map_radical_le _).trans (by rw [Ideal.map_span, ← Set.range_comp]; rfl))⟩,
      this, Map.cutMap_toCut .., h.cut (Map.cuts_cutMap J) (by subst e; exact Map.cuts_cutMap _) (Map.cutMap_toCut ..) rfl fun _ => rfl, rfl, fun _ => rfl⟩
  obtain ⟨j, s, _, w, gen, sd, -⟩ := sub gen₀ _ I hI
  let minor (L : κ → Option σ) : W.Form := ⟨∑ a, h a, (Matrix.of fun a b => z a (L b)).det, by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    exact sum_mem fun π _ => zsmul_mem (SetLike.prod_mem_graded W.deg _ _ fun a _ => hz a _) _⟩
  let J := (Ideal.span (.range fun L => (minor L).val)).map p.ring
  obtain ⟨j', s', _, w', gen', sd', sv'⟩ := sub gen J _ rfl
  have pj : p.comp j = ((W.fst _).comp j₀).comp (W'.cutMap I) := congr((W.fst _).comp $w)
  have := gen.finiteTor
  have := Map.finiteTor_smooth (X := W.extend K) (p.baseChange K)
  refine (gen.denseRange r).induction_on x closed <| ClassSpace.mem_of_twist (A := A.comap (ClassSpace.generic j i.alg).toLinearMap) (closed.preimage (ClassSpace.generic j i.alg).continuous)
    (ample_pol _) 0 fun E sE => .of_forall fun n => ?_
  obtain ⟨y, hy⟩ := F.exists_sub_mem J (fun y n => by
    obtain ⟨L, n⟩ : ∃ L, p.ring (minor L).val ∉ y.ideal :=
      not_forall.1 fun h => n (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 h)))
    obtain ⟨a, m, n'⟩ := (p.pt y).exists_form
    exact ⟨minor L * a, _, chart L _ (Ideal.mul_mem_left _ _ m) (dvd_mul_right ..),
      (map_mul p.ring ..).symm ▸ y.isPrime.mul_notMem n ((p.mem_pt a.mem).not.1 n')⟩) (Rep.IsSheaf.twist sE (n • pol _))
  rw [← sub_add_cancel (Rep.cl _) (ClassSpace.push (cutMap _ J) y)]
  refine add_mem (Submodule.span_le.2 ?_ hy) ?_
  · rintro _ ⟨d, a, rfl⟩
    obtain ⟨c, hc⟩ := F.split d
    have : j.deg d = j.deg (p.deg c) := by rw [← hc, map_add, map_zsmul, τ, ← sd, gen.deg_val, smul_zero, add_zero]
    change ClassSpace.generic j i.alg (ClassSpace.twist d (ClassSpace.pull p a)) ∈ A
    rw [ClassSpace.generic_twist, this, ← ClassSpace.generic_twist, ← ClassSpace.pull_twist, ClassSpace.generic_pull, ClassSpace.generic_eq _ _ g (W'.cutMap I) pj.symm]
    exact pull _
  change ClassSpace.generic j i.alg _ ∈ A
  rw [gen.generic_push i.alg gen' w' sd' sv']
  let c := cutMap _ (J.map j.ring)
  refine ClassSpace.mem_of_twist (A := A.comap (ClassSpace.push c).toLinearMap) (closed.preimage (ClassSpace.push c).continuous) (ample_pol _) 0 (fun E sE => .of_forall fun n => ?_) _
  replace sE := Rep.IsSheaf.twist sE (n • pol _)
  generalize E.twist _ = E at sE ⊢
  change ClassSpace.push c E.cl ∈ A
  rw [ClassSpace.push_cl_of_le c Ideal.le_radical sE]
  refine dep _ (ClassSpace.isSheaf_push_of_le c Ideal.le_radical sE) fun y hy L => Module.annihilator_le_of_mem_support hy <| Module.mem_annihilator.2 fun m =>
    c.fromPush_injective _ injective_id ?_
  have : c.ring ((p.comp j).ring (minor L).val) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem j.ring (Ideal.mem_map_of_mem p.ring (Ideal.subset_span ⟨L, rfl⟩)))
  rw [pj] at this
  exact (map_smulₛₗ ..).trans (congr($this • _).trans (by simp))

end GaussianCohomology.Spread
