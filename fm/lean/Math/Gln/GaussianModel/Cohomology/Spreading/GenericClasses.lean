import Gln.GaussianModel.Cohomology.Spreading.LinearSystems
import Gln.GaussianModel.Cohomology.Spreading.ConjugatePoints
import Gln.GaussianModel.Cohomology.Motive.ScalarExtension
import Gln.GaussianModel.Cohomology.State.Duality
import Gln.GaussianModel.Cohomology.Variety.SmoothDivisors
import Gln.GaussianModel.Cohomology.Variety.Sections
import Gln.GaussianModel.Cohomology.Motive.PairingNondegeneracy

noncomputable section

namespace GaussianCohomology.Spread

open Finset RamanujanBound Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace

open CategoryTheory in
theorem flatOn_of_identifies {k : Type} [Field k] {X Y : Variety k} {f : Map Y X} (e : f.Identifies) : f.FlatOn .univ := by
  have iso (M : X.Mod) : X.IsoOn .univ (f.unit M).hom := by
    let w := Mod.tensorIsoOf (f.pull M) (f.pull X.O) (f.pull M) ((Mod.equiv f.pullStructureSheafIso).lTensor _ ≪≫ₗ TensorProduct.rid Y.A _)
      fun _ _ _ m _ a => (f.pull M).smul_mem' (f.pullStructureSheafIso.hom.map_mem a) m (add_comm ..)
    refine .of_comp_right (f := (TensorProduct.rid X.A M).1) ?_ (.of_surjective (LinearEquiv.surjective _))
    convert (IsoOn.of_bijective (f := (f.projection (f.pull X.O) M ≫ f.pushMap w.hom).hom)
      ((Mod.equiv (f.pushCongr w)).bijective.comp (f.projection_bijective _ M))).comp (e.iso.lTensor M) using 1
    let r := Mod.tensorIsoOf M X.O M (TensorProduct.rid X.A M) fun _ _ _ m _ a => M.smul_mem' a m (add_comm ..)
    refine congrArg Variety.Mod.Hom.hom (f.push_ext (u := r.hom ≫ f.unit M) (v := Mod.tensorMap (𝟙 M) (f.unit X.O) ≫ f.projection _ M ≫ f.pushMap w.hom)
      fun m => m.inductionOn (fun m a => ?_) fun _ _ p q => by simp only [map_add, p, q])
    refine (f.fromPush_pushLift ..).trans (.trans ?_ ((f.fromPush_pushMap ..).trans (congrArg w.hom.hom (f.fromPush_projection _ M m _))).symm)
    exact ((f.toPull M).map_smulₛₗ a m).trans (congrArg (· • f.toPull M m)
      ((congrArg f.pullStructureSheafIso.hom.hom (f.fromPush_pushLift (f.pull X.O) X.O (f.toPull X.O) (fun _ _ => f.toPull_mem) a)).trans (f.pullStructureSheafIso_toPull a)).symm)
  refine fun M N u i => injOn_iff.2 fun y _ => (f.pull M).le_of_homog (S := (f.pullMap u).hom.ker) (T := y.killed _) fun g m hm z => ?_
  have i : X.InjOn .univ (f.pushMap (f.pullMap u)).hom :=
    (injOn_congr (iso M) (iso N).inj (congrArg Variety.Mod.Hom.hom (f.adjunction.unit.naturality u)).symm).1 (.of_injective i)
  obtain ⟨h, a⟩ := e.ample
  obtain ⟨n, c, hc, nc⟩ := (a y (-g)).exists
  obtain ⟨x, hx, p⟩ := (f.bijOn_fromPush (f.pull M) (n • h)).surjOn ((f.pull M).smul_mem' hc hm (by simp))
  obtain ⟨b, nb, q⟩ := injOn_iff.1 i (f.pt y) trivial x <| f.push_eq ((f.pushMap _).map_mem hx) (zero_mem _) <| by
    rw [f.fromPush_pushMap, p, map_smul, z, smul_zero, map_zero]
  obtain ⟨l, nl⟩ := not_forall.1 (mt X.O.mem_of_proj_mem nb)
  refine ⟨_, y.isPrime.mul_notMem ((f.mem_pt (X.O.proj_mem l b)).not.1 nl) nc, ?_⟩
  have := (f.push (f.pull M)).proj_smul_right hx (l + n • h) b
  rw [add_sub_cancel_right, q, map_zero] at this
  rw [mul_smul, ← p, ← LinearMap.map_smulₛₗ, ← this, map_zero]

variable {k K R R' σ : Type} [Field k] [Field K] [Algebra k K] [OpField R] [OpField R'] [Algebra k R] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R']
  [Fintype σ] {i : R →ₒ[k] R'} {t : σ → K} {T X : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth]

omit [T.IsSmooth] [X.IsSmooth] in
theorem exists_push_graph (f : Map X T) [f.Linear] (y : ClassSpace (cut _ ((Map.id X).pair f).imageIdeal) R) :
    ∃ x, push ((Map.id X).pair f) x = push (cutMap _ _) y := by
  let γ := (Map.id X).pair f
  have l := (Map.id X).fst_pair f
  have e := identifies_toCut γ γ.imageIdeal (fun _ => γ.imageIdeal_eq_zero)
    ((Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_left)).trans <| ((Ideal.map_map (X.fst T).ring _).trans congr(X.irr.map ($l).ring)).trans_le <|
      (Ideal.map_id _).trans_le Ideal.le_radical)
    ⟨(X.fst T).deg X.pol, congr(X.Ample (($l).deg X.pol)).mpr X.ample_pol⟩
    (fun x _ _ a m e => ⟨1, x.ideal.one_notMem, by simpa using (γ.mem_imageIdeal m).2 e⟩) fun x _ g b hb =>
      have ⟨s, m, n⟩ := x.exists_form
      have ⟨r, e⟩ := γ.exists_pow_mul s m hb
      ⟨s ^ r, mt (x.isPrime.mem_of_pow_mem r) n, by simpa using e⟩
  exact ⟨_, (push_push (cutMap _ _) _ _).symm.trans (congrArg _ (e.push_pull y))⟩

variable (v : Variables k t) (r : IsRational K i)
include v r

theorem eq_zero_of_linear {κ : Type} [Fintype κ] [DecidableEq κ] {X' V : Variety K} [X'.Projective] [X'.IsSmooth] [V.Projective] {e : Map X' X}
    (g : e.Ground (algebraMap k K)) (z : κ → Option σ → X.A) {h : κ → X.G} (hz : ∀ a i, z a i ∈ X.deg (h a)) {I : Ideal X'.A} [X'.Homog I] {q : Map V X'}
    [q.Linear] {u} (p : Presents q I u) (hI : I = .span (.range fun a => ∑ s : Option σ, s.elim 1 t • e.ring (z a s))) (μ : ClassSpace V R' →L[ℝ] ℝ)
    (pulled : ∀ a, μ (pull q (change e i.toRingHom a)) = 0)
    (dep : ∀ E : V.Rep R', (∀ y ∈ V.supp E, ∀ L : κ → Option σ, q.ring (e.ring (Matrix.of fun a b => z a (L b)).det) ∈ y.ideal) → μ E.cl = 0) (x) :
    μ x = 0 := by
  let θ := q.toCut I p.ker
  have : θ.Linear := ⟨Map.Linear.commutes (f := q)⟩
  have id : θ.Identifies := p.identifies
  have := id.finiteTor
  rw [← id.pull_push x]
  refine mem_of_linear v r g z hz hI (A := (μ ∘L pull θ).ker) (μ ∘L pull θ).isClosed_ker (fun a => (congrArg μ (pull_pull ..)).trans (pulled a))
    (fun E s h => (congrArg μ (pull_cl θ s ((flatOn_of_identifies id).acyclic _))).trans (dep _ fun y m L => ?_)) _
  exact θ.le_pt.1 le_rfl (Ideal.mem_map_of_mem θ.ring (h _ (θ.supp_pull_subset E.toMod m) L))

theorem pull_section [Infinite K] [IsHard (lin R')] {h : X.G} {s : σ → X.A} (hh : X.Generated h) (hs : Submodule.span k (.range s) = X.deg h)
    {f : (X.extend K).Form} (tr : f.Transversal) (val : f.val = ∑ a, t a • (X.extendMap K).ring (s a)) {φ : CorrespondenceSpace (T.extend K) (X.extend K) R'}
    (z : mult (logLine f.deg) ⊚ φ = 0) : pull ((Map.id _).prodMap (cutMap _ (.span {f.val}))) φ = 0 := by
  have := tr.isSmooth
  have gT := ground_extend K T
  have gX := ground_extend K X
  let c := cutMap _ (.span {f.val})
  let q := (Map.id (T.extend K)).prodMap c
  have sq (a) : (gT.prodMap gX).ring ((T.snd X).ring a) = (snd ..).ring ((X.extendMap K).ring a) := congr(($(gT.snd_prodMap gX)).ring a)
  refine Motive.eq_zero_of_dot _ fun y => ?_
  refine eq_zero_of_linear v r (gT.prod gX) (fun (_ : Unit) a => (T.snd X).ring (a.elim 0 s)) (h := fun _ => (T.snd X).deg h)
    (fun _ a => (T.snd X).map_mem (a.casesOn (zero_mem _) fun a => hs.le (Submodule.subset_span ⟨a, rfl⟩)))
    ((presents_id _).prod (presents_cut (.span {f.val}))) ?_ (dot (pull q φ)) (fun a => ?_) (fun E n => ?_) y
  · simp only [Ideal.map_bot, bot_sup_eq, Ideal.map_span, Set.image_singleton, Set.range_const, Fintype.sum_option, Option.elim, map_zero, smul_zero, zero_add,
      val, sq, map_sum, ← Map.alg_apply (snd (T.extend K) (X.extend K)), map_smul]
  · rw [mult_logLine_comp, chern_eq_zero_iff] at z
    have one := pull_snd_push (X := T.extend K) c (pull c (1 : ClassSpace _ R'))
    rw [push_pull_divisor (Map.cuts_cutMap _) tr.regularSeq, map_sub, pull_twist, pull_one, pull_one, pull_one] at one
    rw [← push_dot, push_pull_eq_mul, ← one, mul_sub, mul_twist, mul_one, map_neg]
    exact congr((φ - $z) ⬝ _).trans (by simp)
  · rw [cl_of_null (E.null_iff.2 (Set.eq_empty_of_forall_notMem fun y m => ?_)), map_zero]
    let j := (T.snd X).comp ((gT.prodMap gX).comp q)
    obtain ⟨a, ha, no⟩ := hh (j.pt y)
    refine no ((j.mem_pt ha).2 ((Submodule.span_le (p := (y.ideal.comap j.ring).restrictScalars k)).2 (Set.range_subset_iff.2 fun a => ?_) (hs.ge ha)))
    have := n y m fun _ => some a
    rwa [Matrix.det_unique] at this

theorem eq_zero_of_odd {h : X.G} {s : σ → X.A} (hh : X.VeryAmple h) (hs : Submodule.span k (.range s) = X.deg (h + h)) {f : X.A} (hf : f ∈ X.deg h)
    (D : (X.extend K).Double h) [D.cover.IsSmooth] (ef : D.f = (X.extendMap K).ring f) (eQ : D.Q = ∑ a, t a • (X.extendMap K).ring (s a))
    (μ : CorrespondenceSpace D.cover D.cover R' →L[ℝ] ℝ) (odd : ∀ G, μ (pull ((Map.id _).prodMap D.inv) G) = -μ G) (diag : ∀ b, μ (mult b) = 0) (G) : μ G = 0 := by
  let Z := X.ruled h
  let p := Ruled.proj X h
  let u := Ruled.u X h
  let w := Ruled.v X h
  have g := ground_extend K Z
  let z (a : Option σ) : Z.A := a.elim (-(w.val * (w.val - p.ring f * u.val))) fun a => p.ring (s a) * (u.val * u.val)
  have hz : ∀ a, z a ∈ Z.deg (p.deg h + u.deg + (p.deg h + u.deg))
    | none => neg_mem (Z.mul_mem (Ruled.v_mem X h) (sub_mem (Ruled.v_mem X h) (Ruled.mul_u_mem hf)) rfl)
    | some a => Z.mul_mem (p.map_mem (hs.le (Submodule.subset_span ⟨a, rfl⟩))) (Z.mul_mem u.mem u.mem rfl) (by rw [map_add]; abel)
  have eq : eqn D = ∑ a : Option σ, a.elim 1 t • (Z.extendMap K).ring (z a) := by
    have (a : X.A) : (p.extend K).alg ((X.extendMap K).ring a) = (Z.extendMap K).ring (p.ring a) := rfl
    change (p.extend K).alg _ * ((Z.extendMap K).ring u.val * (Z.extendMap K).ring u.val) - (Z.extendMap K).ring w.val *
      ((Z.extendMap K).ring w.val - (p.extend K).alg _ * (Z.extendMap K).ring u.val) = _
    simp only [ef, eQ, map_sum, map_smul, this, Fintype.sum_option, z, Option.elim, map_mul, map_neg, map_sub, one_smul, sum_mul, smul_mul_assoc, neg_add_eq_sub]
  have : (Z.extend K).Homog (.span {eqn D}) :=
    homog_span _ fun _ e => ⟨_, (e.trans eq) ▸ sum_mem fun a _ => Submodule.smul_mem _ _ ((Z.extendMap K).map_mem (hz a))⟩
  obtain ⟨m, _, mp, P⟩ := exists_presents D
  let q := m.comp D.toRuled
  have l (a) : (g.prodMap g).ring ((Z.fst Z).ring a) = (fst ..).alg ((Z.extendMap K).ring a) := congr(($(g.fst_prodMap g)).ring a)
  have l' (a) : (g.prodMap g).ring ((Z.snd Z).ring a) = (snd ..).alg ((Z.extendMap K).ring a) := congr(($(g.snd_prodMap g)).ring a)
  refine eq_zero_of_linear v r (g.prod g) (fun j a => (![Z.fst Z, Z.snd Z] j).ring (z a)) (fun j a => Map.map_mem _ (hz a)) (P.prod P) ?_ μ
    (fun a => ?_) (fun E n => ?_) G
  · rw [Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
    refine congrArg _ (Set.ext fun x => ?_)
    simp only [Set.image_singleton, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, l, l',
      ← map_smul, ← map_sum, ← eq, eq_comm (a := x)]
    rfl
  · generalize change (g.prodMap g) i.toRingHom a = a
    have := odd (pull ((Map.id _).prodMap D.toRuled) (pull (q.prodMap m) a))
    rw [D.pull_inv_toRuled, self_eq_neg] at this
    simpa [Map.prodMap, q] using this
  obtain ⟨y, e⟩ := exists_sum_push (fun j : Fin 2 => cutMap _ (![(Map.id _).pair (.id _), (Map.id _).pair D.inv] j).imageIdeal) E fun y hy => by
    simp only [Set.mem_iUnion, Cut.idealOf_cutMap, Fin.exists_fin_two]
    refine le_or_le D (hh.extend K) y (s := fun a => (X.extendMap K).ring (s a)) (le_of_eq ?_) fun a b => ?_
    · exact (congrArg (Submodule.baseChange K) hs.symm).trans ((Submodule.baseChange_span ..).trans (congrArg _ (Set.range_comp ..).symm))
    have qz (a) : q.ring ((Z.extendMap K).ring (z (some a))) = D.proj.ring ((X.extendMap K).ring (s a)) := by
      simp only [z, Option.elim, map_mul, show q.ring ((Z.extendMap K).ring u.val) = 1 from P.one, mul_one]
      exact congr(($mp).ring ((X.extendMap K).ring (s a)))
    have q₁ (a) : (q.prodMap q).ring ((fst (Z.extend K) (Z.extend K)).alg a) = (fst ..).ring (q.ring a) := congr(($(Map.fst_pair (q.comp (fst ..)) (q.comp (snd ..)))).ring a)
    have q₂ (a) : (q.prodMap q).ring ((snd (Z.extend K) (Z.extend K)).alg a) = (snd ..).ring (q.ring a) := congr(($(Map.snd_pair (q.comp (fst ..)) (q.comp (snd ..)))).ring a)
    have : (q.prodMap q).ring _ ∈ _ := n y hy ![some a, some b]
    simpa only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul, l, l', q₁, q₂, qz, Map.comp_ring,
      RingHom.comp_apply] using this
  obtain ⟨a, ha⟩ := exists_push_graph (.id _) (y 0)
  obtain ⟨b, hb⟩ := exists_push_graph D.inv (y 1)
  have : push ((Map.id _).pair D.inv) b = pull ((Map.id _).prodMap D.inv) (mult b) := by
    rw [← push_eq_pull (f := (Map.id _).prodMap D.inv)] <;> simp [mult_def, Map.prodMap, ← Maps.comp_assoc D.inv D.inv]
  replace e : E.cl = push ((Map.id _).pair (.id _)) a + push ((Map.id _).pair D.inv) b := e.trans ((Fin.sum_univ_two _).trans (congrArg₂ _ ha hb).symm)
  rw [e, ← mult_def, this, map_add, odd, diag, diag, add_neg_cancel]

end GaussianCohomology.Spread
