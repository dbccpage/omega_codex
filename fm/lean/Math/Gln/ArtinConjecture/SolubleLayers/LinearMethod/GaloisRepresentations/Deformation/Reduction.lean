import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.TranscendentalTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.CharacterDeformation
noncomputable section
namespace ArtinSoluble.L.Rep.CharacterDeformation
open Lines IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ A k ι κ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [IsDomain Λ]
  {S : Lev D.K} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k] {w : Place p} {γ : D.GK} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (θ : Sys D Λ) (x : 𝔸 D.B Λ S →+* k) (r : MatRep D.GK (ZMod p) k) (Q : ι → Marked p) (ℓ : ι → ZMod p → k)

structure Lined : Prop extends θ.Through x Q where
  line : ∀ i, IsLineMat 1 (r (inK D.K (Q i).φ)) (ℓ i) 0 0

variable (A)
def Done : Prop := ∀ d, θ.IsKurihara₂ x Q d →
  d ∈ forms (K := D.K) A (tw x θ.b r) S.S Q ℓ ∧ (Separates (K := D.K) A (tw x θ.b r) S.S Q ℓ → d ≠ 0)

def Leads : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : ι → Marked p) ℓ Z (T : Lev D.K) (h : S.S ⊆ T.S),
  T.S = Z ∪ primes D.K Q → IsNew D.K Z Q → Lined θ x r Q ℓ → D.IsLarge T.S → D.CStable T.S →
  AreTame T (Sum.elim (fun i => (Q i).τ) fun i => (Q i).φ) → Regular (K := D.K) A (tw x θ.b r) Z →
  Separates (K := D.K) A (tw x θ.b r) Z Q ℓ → ∀ d,
  Expansion.HasExpansion (x.comp (lower D.B h)) (θ.Θ T) (fun i => univ D.B Λ T (inK D.K (Q i).τ) - 1)
    (fun i => 1 - univ D.B Λ T (inK D.K (Q i).φ)) d → d ≠ 0 ∧ d ∈ forms (K := D.K) A (tw x θ.b r) Z Q ℓ

variable (γ) in
structure Hyp : Prop extends Gen A γ x r θ.b where
  inj : Function.Injective (x.comp (algebraMap Λ _))
  frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ = 0 →
    (r φ).charpolyRev = (θ.H w).map (x.comp (algebraMap Λ _))
  flip : ∀ w ∉ D.pR, Simple (θ.H w) → Simple (θ.H (D.c • w))
  large : ∃ G, D.IsLarge G ∧ D.CStable G ∧ ∀ v ∈ G \ pPlaces p, ∀ φ, v.IsFrob D.K φ → D.B.ell φ ≠ 0
  leads : Leads A θ x r

variable {A θ x r Q ℓ}

theorem isFrob_subgroupRetraction {φ} (h : w.IsFrob D.K φ) : w.IsFrob D.K (inK D.K.toSubgroup φ) := by rwa [inK_of_mem h.1]

theorem exists_list {Z} (h : IsPrimeSet D.K.toSubgroup Z) (d : ∀ w ∈ Z, w ∉ pPlaces p ∧ w.IsDeep D.K) :
    ∃ (n : ℕ) (P : Fin n → Marked p), primes D.K P = Z ∧ IsNew D.K Zᶜ P := by
  obtain ⟨n, v, hv⟩ := h.exists_reps
  choose φ hφ using fun i => Place.exists_isFrob D.K (v i)
  choose τ hτ using fun i => Place.exists_isTau D.K (d _ (hv.mem i)).1
  refine ⟨n, fun i => ⟨v i, τ i, φ i⟩, Set.ext fun w => Set.mem_iUnion.trans ⟨?_, hv.surj w⟩,
    fun i => ⟨⟨(d _ (hv.mem i)).2.1, hτ i, hφ i⟩, (d _ (hv.mem i)).2⟩, fun i => not_not.2 (hv.mem i), hv.inj⟩
  rintro ⟨i, g, m, rfl⟩; exact h.stable g m _ (hv.mem i)

theorem self_mem (Q : ι → Marked p) (i) : (Q i).w ∈ primes D.K Q := Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩

theorem Lined.branch' (L : Lined θ x r Q ℓ) {R : Type} [CommRing R] (f : Λ →+* R) (i) : D.branch R θ.b (inK D.K (Q i).φ) = 1 :=
  Units.ext (by rw [← D.map_branch f, L.branch]; simp)

theorem Lined.tw (L : Lined θ x r Q ℓ) (i) : IsLineMat 1 (tw x θ.b r (inK D.K (Q i).φ)) (ℓ i) 0 0 := by
  simpa [Rep.tw, L.branch' (x.comp (algebraMap Λ _)) i, L.through i] using L.line i

theorem Lined.sum (L : Lined θ x r Q ℓ) {P : κ → Marked p} {m} (M : Lined θ x r P m) (n : ∀ i, (P i).w ∉ primes D.K Q) :
    Lined θ x r (Sum.elim Q P) (Sum.elim ℓ m) where
  deep := Sum.rec L.deep M.deep
  not_mem := Sum.rec L.not_mem M.not_mem
  inj := by
    rintro (i | i) (j | j) g a e
    exacts [congrArg _ (L.inj i j g a e), (n j (Set.mem_iUnion.2 ⟨i, g, a, e⟩)).elim,
      (n i (Set.mem_iUnion.2 ⟨j, g⁻¹, inv_mem a, inv_smul_eq_iff.2 e.symm⟩)).elim, congrArg _ (M.inj i j g a e)]
  level := L.level
  good := Sum.rec L.good M.good
  root := Sum.rec L.root M.root
  branch := Sum.rec L.branch M.branch
  through := Sum.rec L.through M.through
  line := Sum.rec L.line M.line

namespace Hyp
variable (h : Hyp A γ θ x r)
include h

theorem simple_iff {q : Marked p} (d : q.IsDeep D.K) (n : q.w ∉ S.S) (g : D.Good q.w) (t : chi x (inK D.K q.φ) = 1) :
    (∃ ℓ, IsLineMat 1 (r (inK D.K q.φ)) ℓ 0 0) ↔ Simple (θ.H q.w) := by
  rw [line_iff, h.frob _ (n <| h.good.R_subset ·) g d.deep _ (isFrob_subgroupRetraction d.isFrob) (h.ell _ t), simple_map h.inj]

theorem simple (L : Lined θ x r Q ℓ) (i) : Simple (θ.H (Q i).w) :=
  (h.simple_iff (L.deep i) (L.not_mem i) (L.good i) (L.through i)).1 ⟨_, L.line i⟩

theorem smul_mem (N : IsNew D.K S.S Q) (l : ∀ i, IsLineMat 1 (tw x θ.b r (inK D.K (Q i).φ)) (ℓ i) 0 0) {d d'} {a c : k}
    (m : d ∈ forms (K := D.K) A (tw x θ.b r) S.S Q ℓ) (n : a ≠ 0) (e : a • d' = c • d) :
    d' ∈ forms (K := D.K) A (tw x θ.b r) S.S Q ℓ := by
  obtain ⟨b, hb⟩ := exists_indep h.reg.toTame h.reg.rep h.reg.hasNoResidualInvariants_of_regular
  obtain ⟨M, -⟩ := id m
  rw [(hb.forms_eq h.reg.toTame h.reg.rep h.reg.hasNoResidualInvariants_of_regular N l M).1] at m ⊢
  obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := m
  have : 0 < half D.K (ZMod p) := Nat.mul_pos Fintype.card_pos (Nat.div_pos
    (Subgroup.one_lt_index_of_ne_top fun e => D.c_notMem_K (e.ge trivial)) two_pos)
  refine ⟨(a⁻¹ * c) • plucker₂ u, ⟨.of fun i j => (if i = ⟨0, this⟩ then a⁻¹ * c else 1) * u i j, funext fun I => ?_⟩, ?_⟩
  · exact (Matrix.det_mul_column _ (u.submatrix id I)).trans (by simp [plucker₂])
  · rw [map_smul, mul_smul, ← e, inv_smul_smul₀ n]

theorem shrink (L : Lined θ x r Q ℓ) (s : Separates (K := D.K) A (tw x θ.b r) S.S Q ℓ) (o : Done A θ x r Q ℓ) (e : κ ↪ ι) :
    Done A θ x r (Q ∘ e) (ℓ ∘ e) := by
  intro d' hd'
  have R := h.reg
  obtain ⟨d, hd⟩ := L.exists_isKur
  obtain ⟨m, n⟩ := o d hd
  obtain ⟨M, c, hc, E⟩ := id m
  have l (i) : IsLineMat 1 (tw x θ.b r (inK D.K ((Q ∘ e) i).φ)) ((ℓ ∘ e) i) 0 0 := L.tw (e i)
  obtain ⟨M'⟩ := nonempty_lModel R.toTame (L.toIsNew.comp e) R.rep l
  obtain ⟨v, hv⟩ := GModel.num_comp R.toTame L.toIsNew R.rep L.tw e M M'
  have sh := L.shrink e hd hd'
  refine ⟨h.smul_mem (L.toIsNew.comp e) l (c := v) ⟨M', c, hc, rfl⟩ ?_ (funext fun J => (sh J).symm.trans (E ▸ hv c hc J)), fun s' z => n s ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ h.inj).2 (neg_ne_zero.2 (h.simple L i).2)
  obtain ⟨b, hb⟩ := exists_indep R.toTame R.rep R.hasNoResidualInvariants_of_regular
  obtain ⟨u, -, eu⟩ := (hb.forms_eq R.toTame R.rep R.hasNoResidualInvariants_of_regular L.toIsNew L.tw M).1.le m
  have cy (i) : b i ∈ cycles (K := D.K) (tw x θ.b r) := let ⟨_, a, _⟩ := hb; Submodule.subset_span ⟨_, a i⟩
  have : M'.delta (ℓ ∘ e) b u = 0 := funext fun J => by
    have : d (J.map e) = v * M'.delta (ℓ ∘ e) b u J := by
      simp only [← eu, GModel.delta, Fintype.linearCombination_apply, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply]
      exact Finset.sum_congr rfl fun I _ => by rw [hv (b ∘ I) fun _ => cy _, mul_smul_comm]
    simpa [sh, z] using this
  rw [← eu, (map_eq_zero_iff _ ((R.separates_iff (L.toIsNew.comp e) l M' hb).1 s')).1 this, map_zero]

theorem of_large (L : Lined θ x r Q ℓ) (s : Separates (K := D.K) A (tw x θ.b r) S.S Q ℓ) {U} (hU : D.IsLarge U) (cU : D.CStable U)
    (le : S.S ⊆ U) (m : ∀ i, (Q i).w ∈ U) (tr : ∀ w ∈ U, Triv x w → w ∈ S.S ∪ primes D.K Q) : Done A θ x r Q ℓ := by
  intro d hd
  have R := h.reg
  obtain ⟨T, lT, gT, cT, tame, new⟩ := exists_tame x (T := ⟨U, hU.toIsLevel⟩) hU.toIsGoodModulus le
    (L.toIsNew.anti S.level.2) m (isPrimeSet_empty _)
  have nt (w) (a : w ∈ T.S \ (S.S ∪ primes D.K Q)) : ¬ Triv x w := fun t => by
    obtain ⟨φ, f⟩ := Place.exists_isFrob D.K w
    exact ((new w ⟨a.1, fun u => a.2 (tr w u t)⟩).2 ⟨φ, f.1⟩ f).1 (h.ell _ (t _ f.mem_D))
  have nf (w) (a : w ∈ T.S \ (S.S ∪ primes D.K Q)) {φ} (f : w.IsFrob D.K φ) : chi x (inK D.K.toSubgroup φ) ≠ 1 :=
    fun e => nt w a (h.base.triv (a.2 <| .inl ·) (isFrob_subgroupRetraction f) e)
  have np {w} (a : w ∈ T.S \ (S.S ∪ primes D.K Q)) : w ∉ pPlaces p := fun e => a.2 (.inl (S.level.2 e))
  obtain ⟨n, P, eP, hP⟩ := exists_list (T.level.1.diff (S.level.union (isPrimeSet_primes D.K.toSubgroup Q)).stable)
    fun w a => ⟨np a, gT.deep w a.1 (np a)⟩
  obtain ⟨M⟩ := nonempty_lModel R.toTame L.toIsNew R.rep L.tw
  have lev (M' : LModel (K := D.K) A (tw x θ.b r) (S.S ∪ primes D.K P) Q) :
      ∃ v : kˣ, ∀ c, (∀ k, c k ∈ cycles (K := D.K) (tw x θ.b r)) → M'.num Q ℓ c = v.1 • M.num Q ℓ c := by
    obtain ⟨v, hv⟩ := GModel.num_level R.toTame L.toIsNew R.rep L.tw (hP.anti fun _ a b => b.2 a) M M'
    exact ⟨.mk0 _ (mul_ne_zero v.ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      (h.det _ (nf _ (eP.le (self_mem P i)) (hP.deep i).isFrob)).1)), hv⟩
  have eul : x (θ.eul S (T.S \ (S.S ∪ primes D.K Q))) ≠ 0 := by
    refine finprod_mem_induction (x · ≠ 0) (by simp) (fun _ _ a b => by simp [a, b]) fun v a => ?_
    refine h.at_ne_zero (nf _ a (Classical.epsilon_spec (Place.exists_isFrob D.K _))) fun e => ?_
    simpa [← Polynomial.coeff_zero_eq_eval_zero (θ.H _), θ.normRel.coeff_zero _ (fun e => a.2 (.inl (h.good.R_subset e)))
      (gT.good _ a.1 (np a)) (gT.deep _ a.1 (np a))] using congrArg (Polynomial.eval 0) e
  obtain ⟨ne, M', c, hc, e⟩ := h.leads ι Q ℓ (S.S ∪ primes D.K P) T (le.trans lT)
    (by
      rw [Set.union_right_comm, eP, Set.union_diff_cancel]
      exact Set.union_subset (le.trans lT) (Set.iUnion_subset fun i _ ⟨g, a, e⟩ => e ▸ T.level.stable g a _ (lT (m i))))
    ⟨L.deep, fun i a => a.elim (L.not_mem i) fun a => (eP.le a).2 (.inr (self_mem Q i)), L.inj⟩ L (hU.mono gT lT)
    (fun w a => (em (w ∈ U)).elim (fun u => lT (cU w u)) fun u => (cT w ⟨a, u⟩).1) tame
    (h.regular (S.level.union (isPrimeSet_primes _ P)) Set.subset_union_left fun w a n => nt w (eP.le (a.resolve_left n)))
    (fun M' b hb => by
      obtain ⟨v, hv⟩ := lev M'
      have cy (i) : b i ∈ cycles (K := D.K) (tw x θ.b r) := let ⟨_, a, _⟩ := hb; Submodule.subset_span ⟨_, a i⟩
      convert (s M b hb).units_smul fun _ => v using 1
      exact funext fun I => hv _ fun _ => cy _) _ (hd T _ gT fun i => lT (m i))
  obtain ⟨v, hv⟩ := lev M'
  exact ⟨h.smul_mem L.toIsNew L.tw ⟨M, c, hc, rfl⟩ eul (e.trans (hv c hc)), fun _ z => ne (by ext; simp [z])⟩

theorem of_separates (L : Lined θ x r Q ℓ) (s : Separates (K := D.K) A (tw x θ.b r) S.S Q ℓ)
    (clear : ∀ w, D.c • w ∈ S.S → Triv x w → w ∈ S.S ∪ primes D.K Q) : Done A θ x r Q ℓ := by
  obtain ⟨G, hG, cG, gen⟩ := h.large
  have gV := ArtinSoluble.R.Nine.goodModulus_union h.good (isPrimeSet_primes D.K.toSubgroup Q) fun w a =>
    let ⟨i, a⟩ := Set.mem_iUnion.1 a; ArtinSoluble.R.Nine.good_prime (L.good i) (L.deep i).deep w a
  set V := S.S ∪ primes D.K Q
  have hP := isPrimeSet_primesOf D.Kc.toSubgroup gV.finite
  have hP' : IsPrimeSet D.K.toSubgroup _ := hP.mono D.setting_le_conjugationFixedField
  set U := primesOf D.Kc.toSubgroup V
  have le : V ⊆ U := fun w a => ⟨w, a, 1, one_mem _, one_smul _ _⟩
  have gd : ∀ w ∈ U, w ∉ pPlaces p → D.Good w ∧ w.IsDeep D.K := by
    rintro _ ⟨w, a, g, m, rfl⟩ n
    have n : w ∉ pPlaces p := by simpa using n
    exact ArtinSoluble.R.Nine.good_deep_smul ⟨gV.good w a n, gV.deep w a n⟩ (D.basicData_Kc_le_F m)
  have np {w} (a : w ∉ V) : w ∉ pPlaces p := fun e => a (gV.pPlaces_subset e)
  have key : ∀ w ∈ U \ V, Triv x w → Simple (θ.H w) ∧ ∀ φ : D.GK, w.IsFrob D.K φ → D.branch Λ θ.b φ = 1 := by
    rintro _ ⟨⟨v, a, g, m, rfl⟩, n⟩ t
    have nK : g ∉ D.K := fun e => n (gV.stable g e v a)
    have mK := (D.mem_Kc.1 m).resolve_left nK
    obtain a | a := a
    · exact (n (clear _ (mul_smul D.c g v ▸ S.level.stable _
        ((D.mem_Kc.1 (mul_mem D.conjugation_mem_conjugationFixedField m)).resolve_right (by simpa using nK)) v a) t)).elim
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.1 a
    have nR : (Q i).w ∉ D.pR := fun e => L.not_mem i (ArtinSoluble.R.Nine.pR_subset_of_isGoodModulus h.good e)
    have mK := mul_mem mK (show y ∈ D.K from hy)
    refine ⟨?_, fun φ f => ?_⟩
    · have := h.flip _ (mt (D.isGoodModulus_basePlaces.stable.smul_mem_iff mK).1 nR) ((θ.H_smul _ nR _ mK).symm ▸ h.simple L i)
      simpa [mul_smul] using this
    have F : g * y ∈ D.F := mul_mem (D.basicData_Kc_le_F m) (D.K_le_F hy)
    have f' := (isFrob_subgroupRetraction (L.deep i).isFrob).conj (L := D.K) (g := g * y) fun z =>
      ⟨fun e => by simpa [mul_assoc] using D.conj_mem_K (inv_mem F) e, D.conj_mem_K F⟩
    rw [mul_smul] at f'
    have := branch_inertia (R := Λ) (g := (D.conjGaloisGroupK _ F (inK D.K (Q i).φ))⁻¹ * φ) θ.b (f'.isFrob_iff.1 f).1
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [← this, ← L.branch i]
    cases θ.b
    · rfl
    · refine congrArg (Units.map (Int.castRingHom Λ).toMonoidHom) (?_ : D.ω (g * y * _ * (g * y)⁻¹) = _)
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; rfl
  obtain ⟨n, P, eP, N⟩ := exists_list (D := D) (Z := {w ∈ U \ V | Triv x w})
    ⟨fun g m w a => ⟨(hP'.diff gV.stable).stable g m w a.1, a.2.smul ⟨g, m⟩⟩, hP.finite.subset (Set.image_mono fun _ a => a.1.1)⟩
    fun w a => ⟨np a.1.2, (gd w a.1.1 (np a.1.2)).2⟩
  have m (i) : (P i).w ∈ U \ V ∧ Triv x (P i).w := eP.le (self_mem P i)
  have N : IsNew D.K S.S P := N.anti fun _ a b => b.1.2 (.inl a)
  have g (i) := (gd _ (m i).1.1 (np (m i).1.2)).1
  have t (i) := (m i).2 _ (isFrob_subgroupRetraction (N.deep i).isFrob).mem_D
  have K (i) := key _ (m i).1 (m i).2
  choose l hl using fun i => (h.simple_iff (N.deep i) (N.not_mem i) (g i) (t i)).2 (K i).1
  have L' := L.sum (P := P) (m := l) ⟨⟨N, h.good, g, fun i => (K i).1.1, fun i => (K i).2 _ (isFrob_subgroupRetraction (N.deep i).isFrob), t⟩, hl⟩
    fun i a => (m i).1.2 (.inr a)
  have s' := h.reg.separates_of_comp L'.toIsNew L'.tw .inl s
  refine h.shrink L' s' (h.of_large L' s' (U := G ∪ U) (hG.mono ⟨⟨hG.toIsLevel.union hP', fun _ a => .inl (hG.R_subset a)⟩,
    fun w a n => a.elim (hG.good w · n) fun a => (gd w a n).1, fun w a n => a.elim (hG.deep w · n) fun a => (gd w a n).2⟩
    Set.subset_union_left) (fun w a => a.imp (cG w) (hP.stable _ D.conjugation_mem_conjugationFixedField w)) (fun _ a => .inr (le (.inl a)))
    (Sum.rec (fun i => .inr (le (.inr (self_mem Q i)))) fun i => .inr (m i).1.1) fun w a t => ?_) .inl
  rw [primes, Set.iUnion_sum, ← Set.union_assoc]
  refine or_iff_not_imp_left.2 fun n => eP.ge ⟨⟨a.resolve_left fun a => ?_, n⟩, t⟩
  obtain ⟨φ, f⟩ := Place.exists_isFrob D.K w
  exact gen w ⟨a, np n⟩ φ f (h.ell ⟨φ, f.1⟩ (t _ f.mem_D))

theorem solves : θ.Solves x A r := fun _ _ _ _ _ L clear d hd s =>
  (h.of_separates ⟨L.toThrough h.good, L.line⟩ s
    (fun w a t => by_contra fun n => let ⟨g, m, e⟩ := clear w n (.inl a); e (t g m)) d hd).imp_right (· s)

end Hyp
end ArtinSoluble.L.Rep.CharacterDeformation
