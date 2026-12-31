import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Isotropy.GaussPointCharts
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.Iso
open Matrix Function Lines ArtinSoluble.R.Setting ArtinSoluble.R.Setting.PointWeights
open Rep (Chain Indep GModel)
open ArtinSoluble.R.Red (marksK baseFieldRows IsTw SimpleFor)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} [X.Principal] {B : D.Layer} {Q Q' : Finset D.Probe} {S T : Set (Place p)}
  {A : Type} [CommRing A] [IsLocalRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] {η : B.Gal →* A}
set_option quotPrecheck false
local notation "Ω" => Iwasawa (R.SliceRing.Λbar X) (R.Setting.Γ D)
local notation "𝕜" => IsLocalRing.ResidueField A

variable (X η S Q) in
def C := (rep X η).selmerCocyclesTrivialOn Ω (S ∪ primes D.K (marksK Q)) (S \ pPlaces p)

variable (Q) in
def bf : (D.GK → ZMod p → A) →ₗ[A] (D.GK → ZMod p → A) →ₗ[A] A :=
  let e (g : D.GK) : (D.GK → ZMod p → A) →ₗ[A] A := ⟨⟨fun h => h g 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ∑ q ∈ Q, ((e q.τK).smulRight (e q.φK) + (e q.φK).smulRight (e q.τK))

variable {h k : D.GK → ZMod p → A}

theorem bilinearForm_apply : bf Q h k = ∑ q ∈ Q, (h q.τK 0 * k q.φK 0 + h q.φK 0 * k q.τK 0) := by simp [bf]
theorem bilinearForm_comm (h k : D.GK → ZMod p → A) : bf Q h k = bf Q k h := by simp only [bilinearForm_apply, mul_comm, add_comm]

theorem form_sf_eq_bf : Charts.form id (sf D.K.toSubgroup (marksK Q) (baseFieldRows A Q) h) (sf D.K.toSubgroup (marksK Q) (baseFieldRows A Q) k) = bf Q h k := by
  rw [bilinearForm_apply, ← Finset.sum_coe_sort]; simp [Charts.form, R.Red.inK_frobenius, R.Red.inK_tau]

theorem level_mono (le : Q ⊆ Q') : S ∪ primes D.K (marksK Q) ⊆ S ∪ primes D.K (marksK Q') :=
  Set.union_subset_union_right _ (Set.iUnion_mono' fun q => ⟨⟨q, le q.2⟩, subset_rfl⟩)

theorem C_mono (le : Q ⊆ Q') : C X Q S η ≤ C X Q' S η := fun _ m => ⟨MatRep.cocycles_mono (level_mono le) m.1, m.2⟩

variable (a : Adm B S)
include a

theorem τ_zero (s : B.Splits Q') (le : Q ⊆ Q') (hh : h ∈ (rep X η).cocycles Ω (S ∪ primes D.K (marksK Q))) {q} (m : q ∈ Q') (n : q ∉ Q) : h q.τK = 0 :=
  hh.unr _ ⟨q.w, fun k => k.elim ((isTw X η a).notMem q) fun k => (Set.mem_iUnion.1 k).elim fun r e => n (s.1 r (le r.2) q m e ▸ r.2), q.isDeep.isTau.1.1⟩

theorem bf_eq_of_subset (s : B.Splits Q') (le : Q ⊆ Q') (hh : h ∈ (rep X η).cocycles Ω (S ∪ primes D.K (marksK Q)))
    (hk : k ∈ (rep X η).cocycles Ω (S ∪ primes D.K (marksK Q))) : bf Q h k = bf Q' h k := by
  rw [bilinearForm_apply, bilinearForm_apply]; exact Finset.sum_subset le fun q m n => by simp [τ_zero a s le hh m n, τ_zero a s le hk m n]

theorem adm_conj : Adm B (S ∪ {w | D.c • w ∈ S}) :=
  ⟨a.anti, ⟨⟨fun g m w => Or.imp (a.level.stable g m w) fun h => by simpa [mul_smul] using a.level.stable _ (D.conj_mem_K D.c_mem_F m) _ h,
    a.level.finite.subset (Set.image_subset_iff.2 fun w m => m.elim (⟨w, ·, rfl⟩) fun h => ⟨_, h, Place.char_smul ..⟩)⟩, fun _ m => .inl (a.level.pPlaces_subset m)⟩,
    fun _ m => .inl (a.R m), a.tame.mono fun _ m => ⟨.inl m.1, m.2⟩,
    fun w m => m.1.elim (a.good w ⟨·, m.2⟩) fun h => (D.good_smul D.c_mem_F).1 (a.good _ ⟨h, by simpa using m.2⟩), fun w n => a.unram w (n ∘ .inl)⟩

variable (G : Gauss X A) {c : Bool × Fin (rK D) → Chain D.K A (ZMod p)} (hc : Indep (Iwasawa X.Λbar D.Γ) (rep X η) c)
include G hc

theorem recip (s : B.Splits Q) (hh : h ∈ C X Q S η) (z : ∀ i, Rep.Point.ev (c i) h = 0) (hk : k ∈ C X Q S η) : bf Q h k = 0 := by
  have tw := isTw X η a
  have e : Fin (2 * rK D) ≃ Bool × Fin (rK D) := Fintype.equivOfCardEq (by simp)
  have triv := (indep_comp e.injective hc).trivialOn (tame a) tw.rep (fun w m => (G.reg η a).inv w (a.level.pPlaces_subset m)) (E := A) (h := h) hh.1
    fun i => (Rep.Point.ev_apply _ _).symm.trans (z _)
  have L := G.lined η (adm_conj a) s
  have du : (rep X η).IsDualLines Ω (marksK Q) (baseFieldRows A Q) (baseFieldRows A Q) := ⟨fun q g hg => D.K_fixed g (q.1.isDeep.moving.toAbsoluteGalois_eq_one_of_mem_inertia hg),
    fun q => by rw [R.Red.inK_frobenius, tw.map_φ, diagonal_mulVec_single]; simp, fun q ψ => by simp [q.1.tame_τ]⟩
  have pol : (rep X η).IsPolar Ω (S ∪ {w | D.c • w ∈ S}) (marksK Q) (baseFieldRows A Q) (baseFieldRows A Q) D.c (.of fun i j => if -i = j then 1 else 0) id := by
    refine ⟨fun x => D.conj_mem_K D.c_mem_F, fun w m => m.symm.imp_left fun h => ?_, fun x y e => ?_, fun _ => rfl, fun q => ?_⟩
    · simpa [mul_smul] using a.level.stable _ (inv_mem (D.N_le_K D.c_sq)) _ h
    · rw [MatRep.tate_eq_dual G.char fun g hg => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.eps_K g hg]]
      obtain rfl : D.cK x = y := Subtype.ext e
      ext i j
      rw [mul_apply, mul_apply, Finset.sum_eq_single (-i) (by simp +contextual [eq_comm]) (by simp),
        Finset.sum_eq_single (-j) (by simp +contextual [neg_eq_iff_eq_neg]) (by simp)]
      simp [tw.polar]
    · obtain ⟨n, hn, e⟩ := R.Red.exists_c_smul q.1
      refine ⟨⟨n, D.N_le_K hn⟩, e, ?_⟩
      rw [tw.map_N _ hn, vecMul_one, single_one_vecMul]; ext j; simp [Pi.single_apply, eq_comm]
  have := L.reciprocity du (Z₁ := S) (Z₂ := {w | D.c • w ∈ S \ pPlaces p})
    (fun w m => or_iff_not_imp_left.2 fun n => ⟨m.resolve_left n, fun k => n (a.level.pPlaces_subset (by simpa using k))⟩)
    ⟨h, ⟨MatRep.cocycles_mono (Set.union_subset_union_left _ Set.subset_union_left) hh.1, fun w m => (em _).elim (triv w) (hh.2 w ⟨m, ·⟩)⟩, rfl⟩
    (L.transport_mem pol (fun _ m => m) ⟨k, ⟨MatRep.cocycles_mono (Set.union_subset_union_left _ Set.subset_union_left) hk.1, hk.2⟩, rfl⟩)
  simpa only [← form_sf_eq_bf, Charts.form, Sum.elim_inl, Sum.elim_inr, mul_neg, sub_neg_eq_add, id] using this

def lc {ι : Type} (c : ι → Chain D.K A (ZMod p)) : (D.GK → ZMod p → A) →ₗ[A] ι → A := .pi fun i => Rep.Point.ev (c i)

theorem bilinearForm_eq_zero_on_ker (t : Bool) (par : ∀ Q, B.Splits Q → ∃ Q' ⊇ Q, B.Splits Q' ∧ ∃ N : Mod X Q' S η, ∀ J J' : Finset Q', Odd (J.card + J'.card) →
      N.num (marksK Q') (baseFieldRows A Q') (fun i => c (t, i)) J * N.num (marksK Q') (baseFieldRows A Q') (fun i => c (t, i)) J' = 0)
    (s : B.Splits Q) (max : ∀ Q' ⊇ Q, B.Splits Q' → (C X Q' S η).map (lc c) ≤ (C X Q S η).map (lc c)) (N : Mod X Q S η) {J}
    (unit : IsUnit (N.num (marksK Q) (baseFieldRows A Q) (fun i => c (t, i)) J)) (x y : ↥(C X Q S η ⊓ (lc fun i => c (t, i)).ker)) : bf Q x.1 y.1 = 0 := by
  choose h mem du _ using fun i => solve (Rep.PluckerModels.stable_tame a.level) N unit (.inl i)
  obtain ⟨Z, sp, aff, hZ⟩ := G.values a (indep_comp (Prod.mk_right_injective t) hc) (balanced_relaxed (G.lined η a s).bal (marksK Q)).level.toIsPrimeSet
    (fun i => (mem i).1) fun j i => by simpa using du j (.inl i)
  have two : IsUnit (2 : A) := D.p_odd.elim fun n e => .of_mul_eq_one (-n) <| by
    have := congrArg (Nat.cast (R := A)) e
    push_cast [G.char] at this; linear_combination this
  refine form_zero two ((bf Q).compl₁₂ (Submodule.subtype _) (Submodule.subtype _)) (fun _ _ => bilinearForm_comm _ _) ((lc fun i => c (!t, i)) ∘ₗ Submodule.subtype _)
    (.pi fun i => (bf Q).flip (h i) ∘ₗ Submodule.subtype _) (fun x z => ?_) sp aff (fun z m => ?_) x y
  · have : ∀ i, Rep.Point.ev (c i) x.1 = 0 := fun (b, i) => by
      obtain rfl | rfl := Bool.eq_or_eq_not b t
      exacts [congrFun x.2.2 i, congrFun z i]
    exact ⟨funext fun i => recip a G hc s x.2.1 this (mem i), LinearMap.ext fun y => recip a G hc s x.2.1 this y.2.1⟩
  obtain ⟨q, new, u, hu⟩ := hZ z m
  obtain ⟨Q', le, s', N', par⟩ := par _ (splits_union (Q' := {q}) s ⟨by simp, fun q _ => q.split_of_isAnticyclotomic a.anti⟩ fun _ m k => new (.inr (Finset.mem_singleton.1 m ▸ k)))
  lift q to Q' using le (by simp)
  replace le : Q ⊆ Q' := Finset.subset_union_left.trans le
  let e : Q ↪ Q' := Subtype.impEmbedding _ _ le
  have L := G.lined η a s'
  obtain ⟨w, hw⟩ := GModel.num_comp (hS := tame a) (hQ := L.new) (hW := L.rep) (hℓ := L.line) e N' N
  have unit : IsUnit (N'.num (marksK Q') (baseFieldRows A Q') (fun i => c (t, i)) (J.map e)) := by
    rw [hw _ fun _ => Rep.Point.mem_cycles_of_indep hc _]; exact w.isUnit.mul unit
  have out {r : Q'} (n : r.1 ∉ Q) : r ∉ J.map e := fun m => by obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 m; exact n r.2
  have nq : q ∉ J.map e := out fun m => new (.inr (Set.mem_iUnion.2 ⟨⟨_, m⟩, 1, one_mem _, one_smul _ _⟩))
  have ch (i) (r : Q') : h i (if r ∈ J.map e then r.1.φK else r.1.τK) 0 = 0 := by
    by_cases m : r.1 ∈ Q
    · have : r ∈ J.map e ↔ ⟨_, m⟩ ∈ J := Finset.mem_map' e (a := ⟨_, m⟩)
      simp only [this]; simpa [apply_ite (inK _), R.Red.inK_frobenius, R.Red.inK_tau] using du i (.inr ⟨_, m⟩)
    · rw [if_neg (out m), τ_zero a s' le (mem i).1 r.2 m]; rfl
  generalize J.map e = I at unit nq ch
  obtain ⟨v, hv, dv, cof⟩ := solve (Rep.PluckerModels.stable_tame a.level) N' unit (.inr q)
  have cv (r : Q') : v (if r ∈ I then r.1.φK else r.1.τK) 0 = if r = q then 1 else 0 := by
    simpa [apply_ite (inK _), R.Red.inK_frobenius, R.Red.inK_tau] using dv (.inr r)
  have fv : v q.1.φK 0 = 0 := by
    have := cof (.single q.1.φK (Pi.single 0 1))
    rw [Rep.Point.ev_single, single_one_dotProduct] at this
    refine unit.mul_left_eq_zero.1 (this.symm.trans ((congrArg N'.det (funext ?_)).trans
      (unit.mul_right_eq_zero.1 (par I (insert q I) ⟨I.card, by rw [Finset.card_insert_of_notMem nq]; ring⟩))))
    rintro (r | r); · simp
    by_cases e : r = q <;> simp [e, R.Red.inK_frobenius]
  have val (k : D.GK → ZMod p → A) (ck : ∀ r ≠ q, k (if r ∈ I then r.1.φK else r.1.τK) 0 = 0) : bf Q' v k = k q.1.φK 0 := by
    rw [bilinearForm_apply, ← Finset.sum_coe_sort, Fintype.sum_eq_single q fun r n => ?_]
    · simp [fv, show v q.1.τK 0 = 1 by simpa [nq] using cv q]
    have := And.intro ((cv r).trans (if_neg n)) (ck r n)
    split_ifs at this <;> simp [this]
  obtain ⟨y, hy, eq⟩ := max Q' le s' ⟨v, hv, rfl⟩
  have same {k} (m : k ∈ C X Q' S η) : bf Q' y k = bf Q' v k := sub_eq_zero.1 <| (LinearMap.map_sub₂ ..).symm.trans <|
    recip a G hc s' (sub_mem (C_mono le hy) hv) (fun i => (LinearMap.map_sub ..).trans (sub_eq_zero.2 (congrFun eq i))) m
  refine ⟨u • ⟨y, hy, funext fun i => (congrFun eq (t, i)).trans ((dv (.inl i)).trans (by simp))⟩, funext fun i => ?_, ?_⟩
  · change bf Q (u • y) (h i) = _
    rw [LinearMap.map_smul₂, bf_eq_of_subset a s' le hy.1 (mem i).1, same (C_mono le (mem i)), val _ fun r _ => ch i r]; exact hu i
  · change bf Q (u • y) (u • y) = _
    rw [LinearMap.map_smul₂, LinearMap.map_smul, bf_eq_of_subset a s' le hy.1 hy.1, same (C_mono le hy), bilinearForm_comm, same hv, val _ fun r n => (cv r).trans (if_neg n), fv]; simp

end ArtinSoluble.L.LagrangianBundles.Tr.Iso
