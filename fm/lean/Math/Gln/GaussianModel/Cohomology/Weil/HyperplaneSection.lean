import Gln.GaussianModel.Cohomology.Spreading.GenericClasses
import Gln.GaussianModel.Cohomology.Spreading.LiftingCorrespondences
import Gln.GaussianModel.Cohomology.Variety.Bertini
import Gln.GaussianModel.Cohomology.Weil.Pencil

namespace GaussianCohomology.Weil

open RamanujanBound Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Spread Lift

variable {k R : Type} [Field k] [OpField R] [Algebra k R] {T X : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth] {f : X.Form}
  {φ : CorrespondenceSpace T X R}

section

variable {K R' : Type} [Field K] [Algebra k K] [OpField R'] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R'] {i : R →ₒ[k] R'} {t : Unit → K}
  (v : Variables k t) (r : IsRational K i) {g : X.A} (hg : g ∈ X.deg f.deg) {F : (X.extend K).Form} (trF : F.Transversal)
  (val : F.val = (X.extendMap K).ring f.val + t () • (X.extendMap K).ring g)
include v r hg trF val

theorem pull_generic_member [Infinite K] [IsHard (lin R')] (deg : F.deg = f.deg) {G : (X.cut (.span {f.val})).Form} (eG : (X.cutMap _).ring g = G.val)
    [(cut _ (.span {G.val})).IsSmooth] (z : mult (logLine f.deg) ⊚ φ = 0)
    (axis : pull ((Map.id T).prodMap ((X.cutMap _).comp (cutMap _ (.span {G.val})))) φ = 0) :
    pull ((Map.id _).prodMap (cutMap _ (.span {F.val}))) (change ((ground_extend K T).prodMap (ground_extend K X)) i.toRingHom φ) = 0 := by
  have := trF.isSmooth
  have gT := ground_extend K T
  have gX := ground_extend K X
  have gZ := ground_extend K (cut _ (.span {G.val}))
  have s (c : k) : i.toOpHom (algebraMap k R c) = algebraMap K R' (algebraMap k K c) := (i.commutes' c).trans (IsScalarTower.algebraMap_apply ..)
  let m := (X.cutMap _).comp (cutMap _ (.span {G.val}))
  replace z := congrArg (change (gT.prodMap gX) i.toRingHom) z
  rw [change_comp gT gX gX s, change_mult gX s, change_logLine gX s, map_zero] at z
  replace axis := (change_pull ((gT.prod gX).changes _ s) ((gT.prod gZ).changes _ s) ((Map.id T).prodMap m) ((Map.id _).prodMap (m.baseChange K))
    (Motive.square_pair gT gX (gT.fst_prodMap gZ) (Motive.square_comp (Map.extendMap_toExtend _).symm (gT.snd_prodMap gZ))) φ).symm.trans
    ((congrArg _ axis).trans (map_zero _))
  generalize change (gT.prodMap gX) i.toRingHom φ = φ at z axis ⊢
  let c := cutMap _ (.span {F.val})
  let q := (Map.id (T.extend K)).prodMap c
  have sq : ∀ a, (gT.prodMap gX).ring ((T.snd X).ring a) = (snd ..).ring ((X.extendMap K).ring a) := fun a => congr(($(gT.snd_prodMap gX)).ring a)
  refine Motive.eq_zero_of_dot _ fun y => ?_
  refine eq_zero_of_linear v r (gT.prod gX) (fun (_ : Unit) a => (T.snd X).ring (a.elim f.val fun _ => g)) (h := fun _ => (T.snd X).deg f.deg)
    (fun _ a => (T.snd X).map_mem (a.casesOn f.mem fun _ => hg)) ((presents_id _).prod (presents_cut (.span {F.val}))) ?_ (dot (pull q φ))
    (fun a => ?_) (fun E n => ?_) y
  · simp only [Ideal.map_bot, bot_sup_eq, Ideal.map_span, Set.image_singleton, Set.range_const, Fintype.sum_option, Option.elim, one_smul,
      Fintype.sum_unique, val, sq, map_add, ← Map.alg_apply (snd (T.extend K) (X.extend K)), map_smul]
  · rw [mult_logLine_comp, chern_eq_zero_iff] at z
    have one := pull_snd_push (X := T.extend K) c (pull c (1 : ClassSpace _ R'))
    rw [push_pull_divisor (Map.cuts_cutMap _) trF.regularSeq, map_sub, pull_twist, pull_one, pull_one, pull_one, deg] at one
    rw [← push_dot, push_pull_eq_mul, ← one, mul_sub, mul_twist, mul_one, map_neg]
    exact congr((φ - $z) ⬝ _).trans (by simp)
  let u := cutMap _ (.span {(((X.extendMap K).comp ((snd ..).comp q)).form ⟨_, g, hg⟩).val})
  obtain ⟨y, e⟩ := exists_sum_push (fun _ : Unit => u) E fun y h => Set.mem_iUnion.2 ⟨(), by
    rw [Cut.idealOf_cutMap, mem_zeros, Ideal.span_singleton_le_iff_mem]
    simpa only [Matrix.det_unique, Matrix.of_apply, Option.elim, sq] using! n y h some⟩
  let ρ := (snd ..).comp (q.comp u)
  obtain ⟨b, _, w⟩ : ∃ b, Map.Linear b ∧ (m.baseChange K).comp b = ρ := by
    have g0 : ρ.alg ((X.extendMap K).ring g) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    have f0 : ρ.alg F.val = 0 := congr((($(Map.snd_pair ((Map.id _).comp (fst ..)) (c.comp (snd (T.extend K) _)))).comp u).ring F.val).trans <|
      (congrArg ((snd ..).comp u).ring (show c.ring F.val = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl))).trans (map_zero _)
    replace f0 := (congrArg ρ.alg val).symm.trans f0
    rw [map_add, map_smul, g0, smul_zero, add_zero] at f0
    let b := (((X.extendMap K).comp ρ).toCut (.span {f.val}) ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 f0)).toCut (.span {G.val})
      ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 (eG ▸ g0))
    have : b.Linear := ⟨Map.Linear.commutes (f := (X.extendMap K).comp ρ)⟩
    exact ⟨b.toExtend, inferInstance, gX.ext (congr(($(Map.extendMap_toExtend (m.comp (extendMap _ K)))).comp b.toExtend).trans
      (congrArg m.comp b.extendMap_toExtend)) fun _ => by simp only [Map.Linear.commutes]⟩
  have : q.comp u = ((Map.id _).prodMap (m.baseChange K)).comp (((fst ..).comp u).pair b) := by
    have {A B C D W : Variety K} (c : Map B D) (m : Map C D) (u : Map W (A.prod B)) (b : Map W C) [c.Linear] [m.Linear] [u.Linear] [b.Linear]
        (w : m.comp b = (snd ..).comp (((Map.id A).prodMap c).comp u)) :
        ((Map.id A).prodMap c).comp u = ((Map.id A).prodMap m).comp (((fst ..).comp u).pair b) := by simp [Map.prodMap, w]
    exact this _ _ _ _ w
  rw [e, Fintype.sum_unique, dot_def, ← push_act, act, cap_pull]
  simp only [this]
  rw [← cap_pull, axis]; simp

theorem dot_special_member (tr : f.Transversal) [(X.cut (.span {f.val})).IsSmooth]
    (z : pull ((Map.id _).prodMap (cutMap _ (.span {F.val}))) (change ((ground_extend K T).prodMap (ground_extend K X)) i.toRingHom φ) = 0) (q) :
    q ⬝ pull ((Map.id T).prodMap (X.cutMap (.span {f.val}))) φ = 0 := by
  have := trF.isSmooth
  have gT := ground_extend K T
  have gX := ground_extend K X
  obtain ⟨P, _, j, π, s, x, _, _, _, gen, flat, πj, πs, dvd, pres⟩ := exists_pencil v tr hg val
  obtain ⟨J, _, J₁, J₂, gen⟩ := generic_prod gT gen
  let 𝒳 : Lift.Family k t := ⟨gen, injOn_flat (flat_snd T P) (x.form (some ())) flat⟩
  let ρ : Map 𝒳.P P := (T.snd _).comp 𝒳.fromSpecial
  have x₁ : ρ.ring (x.val (some ())) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  let I := Ideal.span {((π.comp ρ).form f).val}
  obtain ⟨b, _, w⟩ := exists_between (π.comp ρ) (.span {f.val}) I (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  let Z : Lift.Component 𝒳.P := ⟨I, .span {(ρ.form (x.form none)).val}, by
    rw [mul_comm, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact Set.mem_of_eq_of_mem ((map_mul ρ.ring ..).symm.trans (zero_dvd_iff.1 (x₁ ▸ map_dvd ρ.ring dvd))) (zero_mem _),
    (((T.fst P).comp 𝒳.fromSpecial).comp (cutMap _ I)).pair b⟩
  have vanishes : Z.Vanishes q := fun W _ c _ ker Λ y => by
    have empty (y : W.Point) : False := y.relevant <| (pullSystem (ρ.comp ((cutMap _ I).comp c)) x).irr_le.trans <| y.isPrime.radical_le_iff.2 <|
      Ideal.span_le.2 <| Set.range_subset_iff.2 fun a => Set.mem_of_eq_of_mem
        (a.casesOn (ker (Ideal.subset_span rfl)) fun _ => (congrArg ((cutMap _ I).comp c).ring x₁).trans (map_zero _)) y.ideal.zero_mem
    exact congr($(ext_sheaf (S := chi ∘L cap Λ.pair (Z.g.comp c) q) (T := 0) fun E _ => by
      rw [cl_of_null (E.null_iff.2 (Set.eq_empty_of_forall_notMem fun y _ => empty y)), map_zero, map_zero]) y)
  have : 𝒳.Y.IsSmooth := inferInstanceAs ((T.extend K).prod ((X.extend K).cut (.span {F.val}))).IsSmooth
  have : 𝒳.fromSpecial.FiniteTor := (Map.cuts_cutMap _).finiteTor_divisor (s := 𝒳.x.line.form 1) (regularSeq_singleton.2 𝒳.flat)
  obtain ⟨E, ψ, L⟩ := Lift.exists_lift 𝒳 Z vanishes r
  let one : 𝒳.Hom 𝒳 := ⟨.id _, .id _, rfl, fun _ => rfl⟩
  obtain ⟨μ, prod, H⟩ := L.one one
  let a : Map 𝒳.X _ := (Map.id T).prodMap π
  have generic : ClassSpace.generic 𝒳.j i.alg (pull a φ) = 0 := by
    have := 𝒳.generic.finiteTor
    have := Map.finiteTor_smooth (X := (T.prod X).extend K) (a.baseChange K)
    rwa [generic_pull, generic_eq (a.comp 𝒳.j) _ (gT.prod gX) ((Map.id _).prodMap (cutMap _ (.span {F.val})))
      (Motive.square_pair gT gX (w := J) (q := π.comp (snd ..)) (q' := (cutMap _ (.span {F.val})).comp (snd ..)) J₁
        ((congrArg π.comp J₂).trans congr(($πj).comp (snd (T.extend K) _)))).symm]
  let σ := (Map.id T).prodMap s
  obtain ⟨θ₀, _, id, e⟩ : ∃ (θ : Map _ 𝒳.P) (_ : θ.Linear), θ.Identifies ∧ 𝒳.fromSpecial.comp θ = σ := by
    have P := (presents_id T).prod (I' := .span {(x.form (some ())).val}) pres
    simp only [Ideal.map_bot, bot_sup_eq, Ideal.map_span, Set.image_singleton] at P
    exact ⟨_, ⟨Map.Linear.commutes (f := σ)⟩, Presents.identifies (f := σ) (I := .span {𝒳.x.line.val 1}) P, rfl⟩
  have back : (π.comp ρ).comp θ₀ = (X.cutMap _).comp (snd ..) := (congrArg (π.comp (T.snd P)).comp e).trans (by simp [σ, Map.prodMap, ← πs])
  obtain ⟨θ, _, rfl⟩ := exists_toCut θ₀ I ((Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 <| congr(($back).ring f.val).trans <|
    (congrArg (snd T _).ring (show (X.cutMap (.span {f.val})).ring f.val = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl))).trans (map_zero _))
  have mono {V W : Variety k} (I : Ideal V.A) [V.Homog I] {a b : Map W (V.cut I)} (e : (V.cutMap I).comp a = (V.cutMap I).comp b) : a = b :=
    Map.ext (Ideal.Quotient.ringHom_ext congr(($e).ring)) congr(($e).deg)
  have := id.finiteTor
  have gθ : Z.g.comp θ = .id _ := by
    refine Map.prod_ext ?_ (mono _ ?_) <;> rw [← Maps.comp_assoc _ Z.g]
    · rw [Map.fst_pair]; exact (congrArg (T.fst P).comp e).trans (Map.fst_pair ..)
    · rw [Map.snd_pair]; exact congr(($w).comp θ).trans back
  have aθ : (a.comp 𝒳.fromSpecial).comp ((cutMap _ I).comp θ) = (Map.id T).prodMap (X.cutMap (.span {f.val})) :=
    (congrArg a.comp e).trans (by simp [a, σ, Map.prodMap, ← πs])
  replace H := H (pull a φ)
  rw [generic, show one.special = .id _ from mono _ rfl, push_id, pull_pull a, ← id.push_pull (pull _ φ), pull_pull,
    aθ,
    ← push_push, prod.inside, ← push_cap, chi_push] at H
  rw [← pull_id q]
  simpa [gθ, act_eq_mul, dot_def, -pull_id] using H.symm

end

variable [Infinite k] [IsHard (lin R)]

theorem pull_of_axis (tr : f.Transversal) {G : (X.cut (.span {f.val})).Form} (deg : G.deg = f.deg) (trG : G.Transversal) (z : mult (logLine f.deg) ⊚ φ = 0)
    (axis : pull ((Map.id T).prodMap ((X.cutMap _).comp (cutMap _ (.span {G.val})))) φ = 0) : pull ((Map.id T).prodMap (X.cutMap (.span {f.val}))) φ = 0 := by
  have := tr.isSmooth
  have := trG.isSmooth
  obtain ⟨g, hg, eG⟩ : ∃ g ∈ X.deg f.deg, (X.cutMap _).ring g = G.val := deg ▸ G.mem
  obtain ⟨K, _, _, t, v, ⟨E⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t : Unit → K), Variables k t ∧ Nonempty (RatExt k K R) :=
    ⟨FractionRing (MvPolynomial Unit k), _, _, _, .of_isFractionRing k _ Unit, nonempty_ratExt (σ := Unit) ..⟩
  have : Infinite K := .of_injective _ (algebraMap k K).injective
  have := E.emb.isHard
  let F : (X.extend K).Form := ⟨f.deg, _, add_mem ((X.extendMap K).map_mem f.mem) (Submodule.smul_mem _ (t ()) ((X.extendMap K).map_mem hg))⟩
  have trF : F.Transversal := transversal_pencil (v.indep.transcendental ()) tr hg rfl
  exact Motive.eq_zero_of_dot _ fun q => (dot_comm ..).trans <|
    dot_special_member v E.rational hg trF rfl tr (pull_generic_member v E.rational hg trF rfl rfl eG z axis) q

end GaussianCohomology.Weil
