import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField WithZero
namespace ArtinAllFields.Cx.HeckeOperators
open Ch Lc Dvr
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {v : Pl K} {b : Bool} {tr : List (GeneralLinearOver K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R}

variable (R v) in
def hp₂ (i j : ℕ) : Module.End R (GA K n × GA K 1 → W) :=
  (((-1) ^ j * Ideal.absNorm v.asIdeal ^ j.choose 2) * ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2) : R) •
    ∑ Z ∈ gr (completionValuationRing v).k n i, ∑ Y ∈ gr (completionValuationRing v).k 1 j, LinearMap.funLeft R W (· * (put v (rep Z), put v (rep Y)))
theorem hp₂_apply (i j) (h : GA K n × GA K 1 → W) (m) : hp₂ R v i j h m =
    (((-1) ^ j * Ideal.absNorm v.asIdeal ^ j.choose 2) * ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2) : R) •
      ∑ Z ∈ gr (completionValuationRing v).k n i, ∑ Y ∈ gr (completionValuationRing v).k 1 j, h (m * (put v (rep Z), put v (rep Y))) := by simp [hp₂]

theorem cell_levi (w) (m : GA K n × GA K 1) (g t) : X.cell b w (m * (put v g, put v t)) = X.cell b w m * put v (levi (g, t)) := by
  rw [Side.cell, Side.cell, map_mul, mul_assoc]
  refine congrArg _ (congrArg _ ?_)
  apply ext_at v <;> simp +contextual [Prod.mk_one_one]

variable (lev : IsLev p S) (hv : v ∉ S)
include lev hv

theorem cell_rad (m : GA K n × GA K 1) (x) : ∃ y : supportedOnPlaces (Fin n) (X.cellPlaces S b), idem (wild p K) • y = 0 ∧
    ∀ w, X.cell b w m * put v (rad b x) = X.cell b (y.1 + w) m := by
  choose y y1 y0 using fun i => exists_update v 0 ((radAct b (evG v m.1, evG v m.2) *ᵥ x) i)
  have nP := notMem_P X lev hv
  have e (T) : idem T • y = if v ∈ T then y else 0 := funext fun i => ev_ext fun w => by
    rcases eq_or_ne w v with rfl | n <;> split_ifs with h
    iterate 2 simp [ev_idem, h]
    iterate 2 simp [y0 i w n]
  refine ⟨⟨y, y, (e _).trans (if_pos (by cases b <;> simp [Side.cellPlaces, hv, nP]))⟩, Subtype.ext ((e _).trans (if_neg fun h => hv (lev.wild h))), fun w => ?_⟩
  rw [Side.cell, Side.cell, add_comm _ w, rad_add, map_mul, mul_assoc, mul_assoc]
  refine congrArg _ (ext_at v ?_ fun w n => ?_)
  · simp [nP, levi_mul_rad, Function.comp_def, y1]
  · simp [n, show ev w ∘ y = 0 from funext fun i => (y0 i w n).trans (map_zero _)]

theorem cellWeight_mul_singleAt (m : GA K n × GA K 1) {i j Z Y} (hZ : Z ∈ gr (completionValuationRing v).k n i) (hY : Y ∈ gr (completionValuationRing v).k 1 j) :
    (Ideal.absNorm v.asIdeal : R) ^ i * X.cellWt R S b (m * (put v (rep Z), put v (rep Y))) =
      (Ideal.absNorm v.asIdeal : R) ^ (if b then j * n else i) * X.cellWt R S b m := by
  have e {N i Z} (h : Z ∈ gr (completionValuationRing v).k N i) :
      (eps p (if b then X.P ∪ Sᶜ else X.P) R (X.cls (put v (rep Z))) : R) = if b then (Ideal.absNorm v.asIdeal : R) ^ i else 1 := by
    cases b
    · simp [eps, ← cls_part, part_singleAt₂, notMem_P X lev hv]
    refine left_inv_eq_right_inv (char_cls_put_mul_unif_pow_eq_one X lev hv (fun u => eps_unit _ _ lev.wild) (v_rep h)) ?_
    simp only [if_true]
    rw [← mul_pow, eps_unif (X.P ∪ Sᶜ) (fun h => hv (lev.wild h)) (.inr hv), one_pow]
  have a := e hZ
  have c := e hY
  simp only [Side.cellWt, Prod.fst_mul, Prod.snd_mul, map_mul, map_div, map_pow]
  generalize eps p (if b then X.P ∪ Sᶜ else X.P) R = ε at a c
  have d := (ε (X.cls (put v (rep Z)))).mul_inv
  simp only [div_eq_mul_inv, mul_inv, Units.val_mul, Units.val_pow_eq_pow_val, c]
  refine .trans ?_ ((congrArg (· * _) d).trans (one_mul _))
  rw [a]; cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> ring

theorem endCap_hecke (T : X.IsCellTrace S b tr) {f : GA K (n + 1) → W} (hf : Sph v f) (s) (m : GA K n × GA K 1)
    (sch : ∀ g t, IsSch .univ fun w : supportedOnPlaces (Fin n) (X.cellPlaces S b) => f (X.cell b w.1 (m * (put v g, put v t)))) (i) :
    X.endCap S b tr s (heckeP v i f) m = ∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ j • hp₂ R v j (i - j) (X.endCap S b tr s f) m := by
  have d : Kron.IsDist .univ (tr (s.map Vx.g)) := T.cocycle.dist _ trivial
  obtain ⟨F, hF⟩ : ∃ F : GL (Fin (n + 1)) (v.adicCompletion K) → supportedOnPlaces (Fin n) (X.cellPlaces S b) → W, ∀ g w, f (X.cell b w.1 m * put v g) = F g w :=
    ⟨_, fun _ _ => rfl⟩
  replace sch (g t) : IsSch .univ (F (levi (g, t))) := by simpa only [cell_levi, hF] using sch g t
  have FK : ∀ u ∈ (completionValuationRing v).K _, ∀ g, F (g * u) = F g := fun u k g => funext fun w => by rw [← hF, ← hF, map_mul, ← mul_assoc, hf u k]
  have FU (x g) (h : IsSch .univ (F g)) : IsSch .univ (F (rad b x * g)) ∧ integ (tr (s.map Vx.g)) (F (rad b x * g)) = integ (tr (s.map Vx.g)) (F g) := by
    obtain ⟨y, z, e⟩ := cell_rad (X := X) (b := b) lev hv m x
    rw [show F (rad b x * g) = fun w => F g (y + w) from funext fun w => by rw [← hF, ← hF, map_mul, ← mul_assoc, e]; rfl]
    have k : IsSch .univ fun w => F g (y + w) := h.precomp (Homeomorph.addLeft y).isClosedEmbedding
    exact ⟨k, (integ_congr k fun U t _ => (T.tame _ U y t z).symm).trans (integ_image (add_left_surjective y) _ _)⟩
  have FS (x g) : IsSch .univ (F (rad b x * g)) ↔ IsSch .univ (F g) := ⟨fun h => by simpa [rad_neg] using (FU (-x) _ h).1, fun h => (FU x g h).1⟩
  obtain ⟨Φ, hΦ, ΦK, ΦU⟩ : ∃ Φ : _ → W, (∀ {g}, IsSch .univ (F g) → integ (tr (s.map Vx.g)) (F g) = Φ g) ∧
      (∀ u ∈ (completionValuationRing v).K _, ∀ g, Φ (g * u) = Φ g) ∧ ∀ x g, Φ (rad b x * g) = Φ g :=
    ⟨fun g => if IsSch .univ (F g) then integ (tr (s.map Vx.g)) (F g) else 0, fun h => (if_pos h).symm, fun u k g => by simp only [FK u k],
      fun x g => if_ctx_congr (FS x g) (fun h => (FU x g h).2) fun _ => rfl⟩
  have ΦL {u u'} (k : u ∈ (completionValuationRing v).K n) (k' : u' ∈ (completionValuationRing v).K 1) (g t) : Φ (levi (g * u, t * u')) = Φ (levi (g, t)) := by
    obtain ⟨u, rfl⟩ := k
    obtain ⟨u', rfl⟩ := k'
    rw [← Prod.mk_mul_mk, map_mul]; exact ΦK _ ⟨_, map_levi (u, u') _⟩ _
  have bot {N} : rep (⊥ : CoordinateSubspace₂ (completionValuationRing v).k N) ∈ (completionValuationRing v).K N := by
    obtain ⟨u, k, e⟩ := rep_eq (D := completionValuationRing v) (N := N) (i := 0) (W := ⊥) (by simp)
    rwa [e, uniformiserDiagonal_zero₃, mul_one]
  have rhs (i j : ℕ) : (Ideal.absNorm v.asIdeal : R) ^ i • hp₂ R v i j (X.endCap S b tr s f) m =
      (((-1) ^ j * Ideal.absNorm v.asIdeal ^ j.choose 2) * ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2) : R) •
        ((Ideal.absNorm v.asIdeal : R) ^ (if b then j * n else i) * X.cellWt R S b m) •
          ∑ Z ∈ gr (completionValuationRing v).k n i, ∑ Y ∈ gr (completionValuationRing v).k 1 j, Φ (levi (rep Z, rep Y)) := by
    rw [hp₂_apply, smul_comm]
    refine congrArg _ ?_
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun Z hZ => Finset.sum_congr rfl fun Y hY => ?_
    rw [Side.endCap, smul_smul, cellWeight_mul_singleAt lev hv m hZ hY, ← hΦ (sch _ _)]; simp only [cell_levi, hF]
  simp only [rhs]
  rw [hf.heckeP R, Side.endCap]
  obtain _ | i := i
  · have := (ΦL bot bot 1 1).trans (hΦ (sch 1 1)).symm
    rw [one_mul, one_mul, ← funext (hF _)] at this
    simp [hf.zero, this, Prod.mk_one_one]
  have all : ∀ Z ∈ gr (completionValuationRing v).k (n + 1) (i + 1), IsSch .univ (F (rep Z)) := by
    have := satake (D := completionValuationRing v) b (Φ := fun g => if ¬ IsSch .univ (F g) then (1 : ℤ) else 0) (fun u k g => by simp only [FK u k])
      (fun x g => by simp only [FS]) i
    rw [Finset.sum_boole] at this
    simpa [sch] using this
  simp only [hp_apply, hF]
  have e1 (g) := sum_one (D := completionValuationRing v) (Φ := fun t => Φ (levi (g, t))) fun u k t => by simpa using ΦL (one_mem _) k g t
  have e0 (g) : Φ (levi (g, rep (⊥ : CoordinateSubspace₂ (completionValuationRing v).k 1))) = Φ (levi (g, 1)) := by simpa using ΦL (one_mem _) bot g 1
  rw [integ_smul d (.sum all), integ_sum d all, Finset.sum_congr rfl fun Z k => hΦ (all Z k), satake b ΦK ΦU, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero (s := .range i) fun j k => by simp [gr_big (show 1 < i + 1 - j by have := Finset.mem_range.1 k; omega)]]
  simp only [Nat.add_sub_cancel_left, Nat.sub_self, gr_zero, Finset.sum_singleton, e1, e0, card_residueField_completionValuationRing, Nat.choose_succ_succ' i 1, Nat.choose_one_right,
    show Nat.choose 1 2 = 0 from rfl, show Nat.choose 0 2 = 0 from rfl]
  by_cases hb : b
  swap; · simp only [if_neg hb]; module
  obtain l | le := lt_or_ge n i
  · simp [gr_big l, gr_big (Nat.lt_succ_of_lt l)]
  simp only [if_pos hb, one_mul, ← pow_sub_mul_pow (Ideal.absNorm v.asIdeal : R) le]
  module

variable {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types}

theorem mul_put_mem_alive {a : GA K n} {r} (h : a ∈ X.alive (X.allow S 𝓘) r) (g) : a * put v g ∈ X.alive (X.allow S 𝓘) r :=
  fun F c => allows_mul_put X hv (X.isSupp_allow lev) (h F c) g

theorem alexanderWhitney_hecke₂ {A} (hA : X.IsAlexanderWhitney₂ S π χ 𝓘 A) {r h} (m : h ∈ (X.leviSys S π χ 𝓘).sub r) (i j) :
    hp₂ R v i j h ∈ (X.leviSys S π χ 𝓘).sub r ∧ A (Sys.of _ r (hp₂ R v i j h)) = TensorProduct.map (hecke v i _) (hecke v j _) (A (Sys.of _ r h)) := by
  have L := (X.leviSys S π χ 𝓘).isCo_of.lin r
  generalize eT : TensorProduct.map (hecke v i (X.low S π 𝓘)) (hecke v j (X.one S χ)) = T
  let M : Submodule R (GA K n × GA K 1 → W) :=
    { carrier := {h | h ∈ (X.leviSys S π χ 𝓘).sub r ∧ hp₂ R v i j h ∈ (X.leviSys S π χ 𝓘).sub r ∧ A (Sys.of _ r (hp₂ R v i j h)) = T (A (Sys.of _ r h))}
      zero_mem' := by simp
      add_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨add_mem a a', by simp only [map_add, add_mem b b', L.add _ a _ a', L.add _ b _ b', c, c', and_self]⟩
      smul_mem' := fun x _ ⟨a, b, c⟩ => ⟨Submodule.smul_mem _ x a, by simp only [map_smul, Submodule.smul_mem _ x b, L.smul x _ a, L.smul x _ b, c, and_self]⟩ }
  refine (sup_le (c := M) (Submodule.span_le.2 ?_) (fun h k => ?_) m).2
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    refine ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨f, hf, g, hg, rfl⟩), ?_⟩
    have hf' := heckeP_mem (i := i) lev hv hf
    have hg' := heckeP_mem (i := j) lev hv hg
    rw [show hp₂ R v i j (fun a => g a.2 • f a.1) = fun a => heckeP v j g a.2 • heckeP v i f a.1 by
      ext a
      rw [(sph_of lev hv hf.2.1).heckeP R, (sph_of lev hv hg.2.1).heckeP R, hp₂_apply, hp_apply, hp_apply, smul_smul_smul_comm,
        Finset.sum_smul_sum, Finset.sum_comm]; rfl]
    refine ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨_, hf', _, hg', rfl⟩), ?_⟩
    rw [hA r f hf g hg, hA r _ hf' _ hg', map_sum, ← eT]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.map_tmul, hecke, hecke, (isMap_sys X lev hv (X.isSupp_allow lev) i).map_of hf,
      (isMap_sys X lev hv (A := .univ) (fun _ _ _ _ => trivial) j).map_of hg, List.map_id, List.map_id]
  have k' : hp₂ R v i j h ∈ (X.leviSys S π χ 𝓘).null r := mem_vanish.2 fun a m => by
    rw [hp₂_apply, Finset.sum_eq_zero fun Z _ => Finset.sum_eq_zero fun Y _ => mem_vanish.1 k _ (by exact mul_put_mem_alive lev hv m _), smul_zero]
  exact ⟨Submodule.mem_sup_right k, Submodule.mem_sup_right k', by rw [Sys.of_null k', Sys.of_null (by exact k), map_zero, map_zero]⟩

theorem alexanderWhitney_endCap₂ (T : X.IsCellTrace S b tr) {A} (hA : X.IsAlexanderWhitney₂ S π χ 𝓘 A) {f : GA K (n + 1) → W} (hf : Sph v f) {r s i}
    (sch : ∀ m : GA K n × GA K 1, m.1 ∈ X.alive (X.allow S 𝓘) (List.map Prod.fst r) → IsSch .univ fun w : supportedOnPlaces (Fin n) (X.cellPlaces S b) => f (X.cell b w.1 m))
    (m : X.endCap S b tr s f ∈ (X.leviSys S π χ 𝓘).sub r) : A (Sys.of _ r (X.endCap S b tr s (heckeP v i f))) =
      (∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ j • TensorProduct.map (hecke v j _) (hecke v (i - j) _))
        (A (Sys.of _ r (X.endCap S b tr s f))) := by
  have L := (X.leviSys S π χ 𝓘).isCo_of.lin r
  obtain ⟨x, hx⟩ : ∃ x : (X.leviSys S π χ 𝓘).sub r,
    x = ∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ j • ⟨_, (alexanderWhitney_hecke₂ lev hv hA m j (i - j)).1⟩ := ⟨_, rfl⟩
  have k : X.endCap S b tr s (heckeP v i f) - x.1 ∈ (X.leviSys S π χ 𝓘).null r := mem_vanish.2 fun a m => by
    simp [hx, endCap_hecke lev hv T hf s a fun g t => sch _ (mul_put_mem_alive lev hv m g)]
  have := L.add _ (Submodule.mem_sup_right k) _ x.2
  rw [sub_add_cancel, Sys.of_null k, zero_add] at this
  rw [this, show Sys.of _ r x.1 = L.lm x from rfl, hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← (alexanderWhitney_hecke₂ lev hv hA m _ _).2]
  rfl

end ArtinAllFields.Cx.HeckeOperators
