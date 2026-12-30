import Gln.GaussianModel.Cohomology.Lifting.SpecialFibre
import Gln.GaussianModel.Cohomology.Lifting.Family
import Gln.GaussianModel.Cohomology.Complexes.Support.Main
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety Function ClassSpace GaussianFoundations.Laurent
open Cut (idealOf idealOf_cutMap)
variable {k : Type} [Field k] {P V W : Variety k} [P.Projective] [V.Projective] [W.Projective] {R R' Λ : Type} [OpField R] [Algebra k R] [OpField R'] [Algebra k R']
  [Ring Λ] [Algebra k Λ] [Norm Λ] [Neumann Λ]

theorem pt_mem_zeros (f : Map V P) (I : Ideal P.A) [P.Homog I] (y) : f.pt y ∈ P.zeros I ↔ y ∈ V.zeros (I.map f.ring) := f.le_pt

theorem cut_pt_mem (I : Ideal P.A) [P.Homog I] (y) : (P.cutMap I).pt y ∈ P.zeros I := (pt_mem_zeros ..).2 ((Ideal.map_quotient_self I).trans_le bot_le)

theorem exists_one_eq (I J : Ideal V.A) [V.Homog I] [V.Homog J] (h : V.supp I ⊆ V.zeros J) : ∃ z, (1 : ClassSpace V R) = push (V.cutMap I) 1 + push (V.cutMap J) z := by
  rw [← I.mul_top] at h
  obtain ⟨z, e⟩ := exists_sum_push (fun _ : Unit => V.cutMap J) ((V.O.sub (I • ⊤)).times R R) fun y m => Set.mem_iUnion.2 ⟨(), (idealOf_cutMap J).trans_le <| h <|
    by_contra fun n => Module.notMem_support_iff'.2 (fun (x : TensorProduct k (I • ⊤ : Ideal V.A) R) => x.inductionOn
      (fun a _ => (Module.notMem_support_iff'.1 n a).imp fun _ h => ⟨h.1, by rw [TensorProduct.smul_tmul', h.2, TensorProduct.zero_tmul]⟩)
      fun _ _ ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨a * b, y.isPrime.mul_notMem p r, by rw [smul_add, mul_smul, mul_smul, s, smul_comm, q]; simp⟩) m⟩
  refine ⟨z (), ((isAdditive_ord (R := R)).exact (V.O.incl (I • ⊤)) (V.O.toQuot (I • ⊤)) ⟨.of_finite, Set.subset_univ _⟩ Subtype.val_injective
    (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)).trans ((add_comm ..).trans (congrArg₂ _ ?_ (e.trans (Fintype.sum_unique _))))⟩
  rw [ord_congr (V.O.pushPullCut I), ← push_ord_of_le _ Ideal.le_radical .of_finite, ord_congr (V.cutMap I).pullStructureSheafIso, ord_O]

theorem ext_two (I J : Ideal P.A) [P.Homog I] [P.Homog J] (cover : ∀ y, y ∈ P.zeros I ∨ y ∈ P.zeros J) (μ ν : ClassSpace P Λ →L[ℝ] ℝ)
    (i : ∀ z, μ (push (P.cutMap I) z) = ν (push (P.cutMap I) z)) (j : ∀ z, μ (push (P.cutMap J) z) = ν (push (P.cutMap J) z)) (x) : μ x = ν x := by
  have (b : Bool) : P.Homog (cond b I J) := by cases b <;> assumption
  refine congr($(ext_cover (fun b : Bool => P.cutMap (cond b I J)) (S := μ) (T := ν) (fun y => ?_) (Bool.forall_bool.2 ⟨j, i⟩)) x)
  exact (cover y).elim (fun h => ⟨true, (idealOf_cutMap _).trans_le h⟩) fun h => ⟨false, (idealOf_cutMap _).trans_le h⟩

theorem exists_toCut (f : Map V P) [h : f.Linear] (I : Ideal P.A) [P.Homog I] (l : I ≤ RingHom.ker f.ring) : ∃ (b : Map V (P.cut I)) (_ : b.Linear), (P.cutMap I).comp b = f :=
  ⟨f.toCut I l, ⟨h.commutes⟩, rfl⟩

theorem exists_between (f : Map V P) [f.Linear] (I : Ideal P.A) [P.Homog I] (J : Ideal V.A) [V.Homog J] (l : I.map f.ring ≤ J) :
    ∃ (b : Map (V.cut J) (P.cut I)) (_ : b.Linear), (P.cutMap I).comp b = f.comp (V.cutMap J) :=
  exists_toCut _ I fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (l (Ideal.mem_map_of_mem _ m))

theorem exists_through (f : Map V P) (a : Map W V) {I : Ideal P.A} [P.Homog I] {b : Map W (P.cut I)} [f.Linear] [a.Linear] (e : (P.cutMap I).comp b = f.comp a) :
    ∃ (a' : Map W (V.cut (I.map f.ring))) (b' : Map (V.cut (I.map f.ring)) (P.cut I)) (_ : a'.Linear) (_ : b'.Linear),
      (V.cutMap _).comp a' = a ∧ b'.comp a' = b ∧ f.comp (V.cutMap _) = (P.cutMap I).comp b' := by
  obtain ⟨b', l, w⟩ := exists_between f I _ le_rfl
  obtain ⟨a', l', rfl⟩ := exists_toCut a (I.map f.ring) (Ideal.map_le_iff_le_comap.2 fun x m =>
    congr(($e).ring x).symm.trans ((congrArg b.ring (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (map_zero _)))
  replace e := congr(($w).comp a').trans e.symm
  exact ⟨a', b', l', l, rfl, Map.ext (Ideal.Quotient.ringHom_ext congr(($e).ring)) congr(($e).deg), w.symm⟩

theorem act_comm {B B' : Variety k} [B.Projective] [B'.Projective] [B.IsSmooth] [B'.IsSmooth] (f : Map V B) (g : Map V B') [f.Linear] [g.Linear] (x y) (z : ClassSpace V R) :
    act f x (act g y z) = act g y (act f x z) := by
  have := mul_act (f.pair g) (pull (B.fst B') x) (pull (B.snd B') y) z
  rw [mul_comm, mul_act] at this
  simpa only [cap_pull, Map.fst_pair, Map.snd_pair] using this.symm

namespace Component
variable (Z : Component P) {q : ClassSpace Z.B R} {μ μ' : ClassSpace P R →L[ℝ] ℝ} {ν ν' : ClassSpace V R →L[ℝ] ℝ} {p₁ p₂ : Map V P}

theorem cover (y) : y ∈ P.zeros Z.I ∨ y ∈ P.zeros Z.J := y.isPrime.mul_le.1 fun _ m =>
  let ⟨a, irr, n⟩ := SetLike.not_le_iff_exists.1 y.relevant; let ⟨_, e⟩ := Z.null m a irr
  (y.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left (mt (y.isPrime.mem_of_pow_mem _) n)

theorem supp_le : P.supp (idealOf (P.cutMap Z.I)) ⊆ P.zeros Z.J := fun y m b j => by
  rw [idealOf_cutMap] at m
  obtain ⟨c, n⟩ := Module.mem_support_iff'.1 m
  obtain ⟨a, irr, out⟩ := SetLike.not_le_iff_exists.1 y.relevant
  obtain ⟨l, e⟩ := Z.null (Ideal.mul_mem_mul_rev c.2 j) a irr
  exact by_contra fun h => n (a ^ l * b) (y.isPrime.mul_notMem (mt (y.isPrime.mem_of_pow_mem _) out) h) (Subtype.ext ((mul_assoc ..).trans e))

theorem vanishes_of_pull {q : ClassSpace Z.B R} (J : Ideal (P.cut Z.I).A) [(P.cut Z.I).Homog J]
    (l : ∀ y, (P.cutMap Z.I).pt y ∈ P.zeros Z.J → y ∈ (P.cut Z.I).zeros J) {B : Variety k} [B.Projective] [B.IsSmooth] (u : Map B Z.B)
    (v : Map ((P.cut Z.I).cut J) B) [u.Linear] [v.Linear] (w : Z.g.comp ((P.cut Z.I).cutMap J) = u.comp v) (z : pull u q = 0) : Z.Vanishes q := fun W _ c _ ker Λ => by
  obtain ⟨b, _, e⟩ := exists_between c J _ le_rfl
  have zero y : chi (cap Λ.pair (Z.g.comp c) q (push (W.cutMap (J.map c.ring)) y)) = 0 := by
    have : (Z.g.comp c).comp (W.cutMap (J.map c.ring)) = u.comp (v.comp b) := congr(Z.g.comp $e).symm.trans congr(($w).comp b)
    simp only [← push_cap, this]
    rw [← cap_pull, z]; simp
  refine ext_two _ _ (fun y => .inl ((pt_mem_zeros c ..).1 (l _ ?_))) (chi ∘L cap Λ.pair (Z.g.comp c) q) 0 zero zero
  rw [← Map.pt_comp, pt_mem_zeros]
  exact Ideal.map_le_iff_le_comap.2 (ker.trans (Ideal.ker_le_comap _))

variable {Z} (φ : R →ₒ[k] R')

theorem Vanishes.map (v : Z.Vanishes q) (φ : R →ₒ[k] R') : Z.Vanishes (ClassSpace.map φ.alg q) := fun W _ c _ l Λ y => by
  have := cap_map Λ.pair (Z.g.comp c) φ.alg (.id k _) q y
  rw [ClassSpace.map_id] at this
  exact this ▸ v W c l (Λ.pair.comap φ.alg (.id k _)).wild y

theorem IsProduct.unique (h : Z.IsProduct q μ) (h' : Z.IsProduct q μ') : μ = μ' :=
  ContinuousLinearMap.ext (ext_two _ _ Z.cover _ _ (by simp [h.inside, h'.inside]) (by simp [h.outside, h'.outside]))

theorem IsProduct.comap {φ : R →ₒ[k] R'} {μ} (h : Z.IsProduct (ClassSpace.map φ.alg q) μ) : Z.IsProduct q (μ ∘L ClassSpace.map φ.alg) :=
  ⟨fun _ => by rw [ContinuousLinearMap.comp_apply, map_push, h.inside, ← map_act, chi_map], by simp [h.outside]⟩

variable (Z) in
theorem exists_test : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [OpField R] [Algebra k R] {q : ClassSpace Z.B R}, Z.Vanishes q → ∃ μ, Z.IsProduct q μ ∧ IsTest μ (C * ‖q‖) := by
  obtain ⟨C, _, ex⟩ := exists_excision_cut (P.cutMap Z.I) Z.J Z.supp_le
  obtain ⟨D, _, le⟩ := exists_norm_cap_le Z.g
  refine ⟨C * D, by positivity, @fun R _ _ q v => ?_⟩
  choose μ norm ins out using fun Λ : Wild k R => ex Λ (chi ∘L cap Λ.pair Z.g q) fun w => by
    simpa [← push_cap] using v _ (cutMap _ _) (fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ m)) Λ w
  have base : Z.IsProduct q (μ (Pairing.sites k R).wild) := ⟨ins (Pairing.sites k R).wild, out (Pairing.sites k R).wild⟩
  refine ⟨_, base, fun Λ j σ e x => ?_⟩
  rw [base.unique (μ' := μ Λ ∘L ClassSpace.map j) ⟨fun z => by simpa [ins, e, ← map_cap] using congrArg chi (cap_map Λ.pair Z.g (.id k R) j q z), by simp [out]⟩]
  refine (μ Λ).le_of_opNorm_le ((norm Λ).trans ?_) _
  rw [mul_assoc]; gcongr
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ => (abs_chi_le _).trans (le ..)

namespace IsSquare

theorem symm (s : Z.IsSquare q p₁ p₂ ν) : Z.IsSquare q p₂ p₁ ν :=
  ⟨fun a b c _ _ _ e f z => by rw [s.inside a c b f e, act_comm], fun a _ h => s.outside a fun y => (h y).symm⟩

theorem comap {φ : R →ₒ[k] R'} {ν} (s : Z.IsSquare (ClassSpace.map φ.alg q) p₁ p₂ ν) : Z.IsSquare q p₁ p₂ (ν ∘L ClassSpace.map φ.alg) :=
  ⟨fun a b c _ _ _ e f z => by rw [ContinuousLinearMap.comp_apply, map_push, s.inside a b c e f, ← map_act, ← map_act, chi_map], fun a _ h => by simp [s.outside a h]⟩

theorem unique [p₁.Linear] [p₂.Linear] (s : Z.IsSquare q p₁ p₂ ν) (s' : Z.IsSquare q p₁ p₂ ν') : ν = ν' := by
  obtain ⟨b, _, e⟩ := exists_between p₁ Z.I (Z.I.map p₁.ring ⊔ Z.I.map p₂.ring) le_sup_left
  obtain ⟨c, _, f⟩ := exists_between p₂ Z.I (Z.I.map p₁.ring ⊔ Z.I.map p₂.ring) le_sup_right
  have out (y) : (p₁.comp (V.cutMap (Z.J.map p₁.ring * Z.J.map p₂.ring))).pt y ∈ P.zeros Z.J ∨ (p₂.comp (V.cutMap _)).pt y ∈ P.zeros Z.J := by
    rw [Map.pt_comp, Map.pt_comp, pt_mem_zeros p₁, pt_mem_zeros p₂]; exact (Point.isPrime _).mul_le.1 (cut_pt_mem _ y)
  refine ContinuousLinearMap.ext (ext_two _ _ (fun y => ?_) _ _ (fun z => (s.inside _ b c e f z).trans (s'.inside _ b c e f z).symm) fun z => (s.outside _ out z).trans (s'.outside _ out z).symm)
  have a := Z.cover (p₁.pt y); have b := Z.cover (p₂.pt y)
  simp only [pt_mem_zeros] at a b
  simp only [mem_zeros, sup_le_iff, y.isPrime.mul_le] at a b ⊢; tauto

theorem pull (s : Z.IsSquare q p₁ p₂ ν)
    (I : Ideal V.A) [V.Homog I] (b₁ b₂ : Map (V.cut I) (P.cut Z.I)) [b₁.Linear] [b₂.Linear] (w₁ : (P.cutMap Z.I).comp b₁ = p₁.comp (V.cutMap I))
    (w₂ : (P.cutMap Z.I).comp b₂ = p₂.comp (V.cutMap I)) (out : ∀ y ∈ V.supp I, p₁.pt y ∈ P.zeros Z.J ∨ p₂.pt y ∈ P.zeros Z.J)
    {W : Variety k} [W.Projective] [W.IsSmooth] (h : Map V W) [h.Linear] (G : ClassSpace W R) :
    ν (pull h G) = chi (act (Z.g.comp b₁) q (act (Z.g.comp b₂) q (pull (h.comp (V.cutMap I)) G))) := by
  obtain ⟨z, e⟩ := exists_one_eq (R := R) I (Z.J.map p₁.ring * Z.J.map p₂.ring) fun y m => y.isPrime.mul_le.2 ((out y m).imp (pt_mem_zeros ..).1 (pt_mem_zeros ..).1)
  rw [← act_one, e, map_add, map_add, ← push_cap, ← push_cap, s.inside _ b₁ b₂ w₁ w₂, act_one, s.outside, add_zero]
  intro y
  rw [Map.pt_comp, Map.pt_comp, pt_mem_zeros p₁, pt_mem_zeros p₂]; exact (Point.isPrime _).mul_le.1 (cut_pt_mem _ y)

end IsSquare

theorem IsProduct.square (h : Z.IsProduct q μ) {φ : R →ₒ[k] R'} {μ'} (h' : Z.IsProduct (ClassSpace.map φ.alg q) μ') {D : Operator P R R'} (d : D.Acts φ μ)
    (p₁ p₂ : Map V P) [p₁.Linear] [p₂.Linear] : Z.IsSquare q p₁ p₂ (μ' ∘L push p₁ ∘L D p₂) := by
  have ins {W : Variety k} [W.Projective] (a : Map W V) (b : Map W _) [a.Linear] [b.Linear] (e : (P.cutMap Z.I).comp b = p₁.comp a) (z) :
      μ' (push p₁ (D p₂ (push a z))) = μ (push (p₂.comp a) (act (Z.g.comp b) q z)) := by
    obtain ⟨a, b, _, _, rfl, rfl, w⟩ := exists_through p₁ a e
    rw [← push_push, d.cut, push_push]; simp only [w]
    rw [← push_push, h'.inside, ← push_cap, chi_push, ← d.act, d.chi, ← push_cap, push_push]; rfl
  refine ⟨fun a b c _ _ _ e f z => (ins a b e z).trans ?_, @fun W _ a _ out => ext_two (Z.J.map (p₁.comp a).ring) (Z.I.map (p₁.comp a).ring ⊔ Z.J.map (p₂.comp a).ring)
    (fun y => ?_) ((μ' ∘L push p₁ ∘L D p₂) ∘L push a) 0 (fun z => ?_) fun z => ?_⟩
  · simp only [← f]
    rw [← push_push, h.inside, ← push_cap, chi_push, act_comm]
  · have p := Z.cover ((p₁.comp a).pt y); have q := out y
    simp only [pt_mem_zeros] at p q
    simp only [mem_zeros, sup_le_iff] at p q ⊢; tauto
  · obtain ⟨b, _, e⟩ := exists_between (p₁.comp a) Z.J _ le_rfl
    obtain ⟨a', b, _, _, f, -, e⟩ := exists_through p₁ (a.comp (W.cutMap _)) e
    simp only [ContinuousLinearMap.comp_apply, push_push, ← f]
    rw [← push_push, d.cut, push_push]; simp only [e]
    rw [← push_push, h'.outside]; rfl
  · obtain ⟨b, _, e⟩ := exists_between (p₁.comp a) Z.I (Z.I.map (p₁.comp a).ring ⊔ Z.J.map (p₂.comp a).ring) le_sup_left
    obtain ⟨c, _, f⟩ := exists_between (p₂.comp a) Z.J (Z.I.map (p₁.comp a).ring ⊔ Z.J.map (p₂.comp a).ring) le_sup_right
    have := ins (a.comp (W.cutMap _)) b e
    simp only [ContinuousLinearMap.comp_apply, push_push, this, show p₂.comp (a.comp (W.cutMap _)) = _ from f.symm]
    rw [← push_push, h.outside]; rfl

end Component
end GaussianCohomology.Lift
