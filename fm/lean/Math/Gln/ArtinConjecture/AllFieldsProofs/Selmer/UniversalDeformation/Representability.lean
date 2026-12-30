import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.ClosedConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedConditionRepresentability
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function ArtinAllFields.EF
open ArtinAllFields.EF.RankInduction₂.Rep (Pt ideal Sep nil_quot krull smooth)
open scoped ArtinAllFields.EF.RankInduction₂.Rep
open Ideal.Quotient (mkₐ mk_surjective eq_zero_iff_mem liftₐ)
variable {p : ℕ} {O σ B : Type} [CommRing O] [IsCNL O] [CommRing B] [Algebra O B]
variable (Φ : ∀ (B : Type) [CommRing B] [Algebra O B], (Ser O σ →ₐ[O] B) → Prop)

variable (p) in
structure Prob : Prop where
  p_mem : (p : O) ∈ maximalIdeal O
  map : ∀ {B C : Type} [CommRing B] [CommRing C] [Algebra O B] [Algebra O C] [IsLocalRing B] [IsLocalRing C] {f} (g : B →ₐ[O] C),
    IsLocalHom g.toRingHom → Φ B f → Φ C (g.comp f)
  sep : ∀ {B : Type} [CommRing B] [Algebra O B] {ι : Type 1} {C : ι → Type} [∀ i, CommRing (C i)] [∀ i, Algebra O (C i)] {f} (g : ∀ i, B →ₐ[O] C i),
    Nonempty ι → Sep (fun i => (g i).toRingHom) → (∀ i, Φ _ ((g i).comp f)) → Φ B f
  rigid : ∃ s : Finset σ, ∀ (B : Type) [CommRing B] [Algebra O B] [IsLocalRing B] (f : Ser O σ →ₐ[O] B), (p : B) = 0 → maximalIdeal B ^ 2 = ⊥ →
    (∀ i, f (Ser.X O i) ∈ maximalIdeal B) → Φ B f → (∀ i ∈ s, f (Ser.X O i) = 0) → ∀ i, f (Ser.X O i) = 0

variable {Φ}

theorem X_mem [IsLocalRing B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (i) : f (Ser.X O i) ∈ maximalIdeal B := fun u => Ser.X_mem i (u.of_map f _)

theorem pow_le (P : Pt Φ) : maximalIdeal (Ser O σ) ^ P.m ≤ RingHom.ker P.f := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, ← le_bot_iff, ← P.nil]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 ?_) _
  exact fun x m u => m (u.of_map P.f x)

theorem isCNL_ser_of_finite [Finite σ] : IsCNL (Ser O σ) := by
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := σ)
  exact isCNL_of_surjective_of_nontrivial e.symm.toRingHom e.symm.surjective

namespace Prob
variable (h : Prob p Φ)
include h

theorem quot (t : Set (Pt Φ)) (ne : t.Nonempty) {K : Ideal (Ser O σ)} [Fact (K ≠ ⊤)] (e : ∀ x, x ∈ K ↔ ∀ P ∈ t, P.f x = 0)
    (c : ∀ m : ℕ, ∃ u ⊆ t, u.Finite ∧ ∀ x, (∀ P ∈ u, P.f x = 0) → Ideal.Quotient.mk K x ∈ maximalIdeal _ ^ m) : Φ _ (mkₐ O K) := by
  refine h.sep (fun P : t => liftₐ K P.1.f fun x m => (e x).1 m _ P.2) ne.to_subtype ⟨?_, fun {T} _ u k => isCont_self_iff.2 fun m g => ?_⟩ fun P => P.1.holds
  · rintro ⟨x⟩ ⟨y⟩ k
    exact Ideal.Quotient.eq.2 ((e _).2 fun P m => by rw [map_sub]; exact sub_eq_zero.2 (k ⟨P, m⟩))
  obtain ⟨u, rfl⟩ := mk_surjective.comp_left u
  obtain ⟨v, le, fin, c⟩ := c m
  filter_upwards [fin.eventually_all.2 fun P m => (smooth (u := fun t => P.f (u t)) P.nil (k ⟨P, le m⟩)).eventually_eq g] with t e
  exact c (u t - u g) fun P m => by rw [map_sub, e P m, sub_self]

theorem inf (P Q : Pt Φ) : ∃ T : Pt Φ, Surjective T.f ∧ ∀ x, T.f x = 0 → P.f x = 0 ∧ Q.f x = 0 := by
  let K := RingHom.ker P.f ⊓ RingHom.ker Q.f
  have : Fact (K ≠ ⊤) := ⟨ne_top_of_le_ne_top (RingHom.ker_ne_top _) inf_le_left⟩
  have e x : x ∈ K ↔ ∀ T ∈ ({P, Q} : Set (Pt Φ)), T.f x = 0 := by simp [K]
  exact ⟨⟨mkₐ O K, nil_quot (m := P.m + Q.m) ((pow_add ..).trans_le (Ideal.mul_le_inf.trans (inf_le_inf (pow_le P) (pow_le Q)))),
    h.quot _ ⟨P, by simp⟩ e fun m => ⟨_, subset_rfl, by simp, fun x k => eq_zero_iff_mem.2 ((e x).2 k) ▸ zero_mem _⟩⟩, mk_surjective, fun x => (eq_zero_iff_mem (I := K)).1⟩

theorem gens : ∃ (s : Finset σ) (ι : Ser O s →ₐ[O] Ser O σ), ∀ x (P : Pt Φ), ∃ r, P.f (ι r) = P.f x := by
  obtain ⟨s, rig⟩ := h.rigid
  have := isCNL_ser_of_finite (O := O) (σ := s)
  obtain ⟨ι, hι⟩ := AnalyticLocalRing.ex (O := O) (fun i : s => Ser.X O i.1) fun _ => Ser.X_mem _
  refine ⟨s, ι, fun x Q => ?_⟩
  obtain ⟨P, su, k⟩ := h.inf Q Q
  suffices Surjective (P.f.comp ι).toRingHom from (this (P.f x)).imp fun r e => (RingHom.sub_mem_ker_iff Q.f).1 (k _ ((RingHom.sub_mem_ker_iff P.f).2 e)).1
  let J := (maximalIdeal _).map (P.f.comp ι).toRingHom
  have le : J ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.2 fun x m u => m ((u.of_map P.f (ι x)).of_map ι x)
  have co c (m : c ∈ maximalIdeal O) : algebraMap O P.B c ∈ J := by
    rw [← (P.f.comp ι).commutes]; exact Ideal.mem_map_of_mem (P.f.comp ι).toRingHom fun u => m (AnalyticLocalRing.loc.1 c u)
  let K := J ⊔ maximalIdeal _ ^ 2
  have le' : K ≤ maximalIdeal _ := sup_le le (Ideal.pow_le_self two_ne_zero)
  have : Fact (K ≠ ⊤) := ⟨ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top le'⟩
  have z := rig _ ((mkₐ O K).comp P.f) (eq_zero_iff_mem.2 (Ideal.mem_sup_left (by simpa using co p h.p_mem)))
    (nil_quot le_sup_right) (fun i => map_nonunit (Ideal.Quotient.mk K) _ (X_mem P.f i)) (h.map _ RankInduction₂.Rep.localMk P.holds) fun i m =>
      eq_zero_iff_mem.2 (Ideal.mem_sup_left (hι ⟨i, m⟩ ▸ Ideal.mem_map_of_mem (P.f.comp ι).toRingHom (Ser.X_mem _)))
  have res : ∀ y, ∃ c, y - algebraMap O P.B c ∈ K := su.forall.2 fun y => ⟨Ser.const O y, by
    simpa using (Ideal.span_le (I := K.comap P.f)).2 (Set.range_subset_iff.2 fun i => (eq_zero_iff_mem (I := K)).1 (z i)) (Ser.sub_const_mem y)⟩
  have ge : maximalIdeal _ ≤ K := fun y m => (res y).elim fun c a => (K.sub_mem_iff_left
    (Ideal.mem_sup_left (co c fun u => (Submodule.sub_mem_iff_right _ m).1 (le' a) (u.map _)))).1 a
  have ge (m : ℕ) : maximalIdeal _ ≤ J ⊔ maximalIdeal _ ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ge.trans (sup_le le_sup_left ((sq _).trans_le ((Ideal.mul_mono_left ih).trans ?_)))
      rw [Ideal.sup_mul, pow_succ]; exact sup_le_sup_right (Ideal.mul_le_inf.trans inf_le_left) _
  have e : J = maximalIdeal _ := le.antisymm (by simpa only [P.nil, sup_bot_eq] using ge P.m)
  have : IsHausdorff J P.B := ⟨fun x k => by simpa [e, P.nil] using k P.m⟩
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _ (mk_surjective.forall.2 fun y => ?_)
  obtain ⟨c, a⟩ := res y
  exact ⟨algebraMap O _ c, (Ideal.Quotient.eq.2 (e.ge (le' (by simpa using a)))).symm⟩

theorem universal (o : Pt Φ) : IsCNL (_ ⧸ ideal Φ) ∧ Φ _ (mkₐ O (ideal Φ)) := by
  obtain ⟨I, e⟩ : ∃ I : Ideal (Ser O σ), ∀ x, x ∈ I ↔ ∀ P : Pt Φ, P.f x = 0 := ⟨⨅ P : Pt Φ, RingHom.ker P.f, by simp⟩
  have : Nonempty (Pt Φ) := ⟨o⟩
  have : Fact (I ≠ ⊤) := ⟨I.ne_top_iff_one.2 fun m => by simpa using (e 1).1 m o⟩
  have dir : Directed (· ≥ ·) fun P : Pt Φ => RingHom.ker P.f := fun P Q => (h.inf P Q).imp fun _ k => ⟨fun x m => (k.2 x m).1, fun x m => (k.2 x m).2⟩
  obtain ⟨s, ι, g⟩ := h.gens
  have := isCNL_ser_of_finite (O := O) (σ := s)
  have cnl : IsCNL (_ ⧸ I) := isCNL_of_surjective_of_nontrivial ((mkₐ O I).comp ι).toRingHom <| mk_surjective.forall.2 fun x => by
    choose r hr using g x
    have m (P : Pt Φ) := (RingHom.sub_mem_ker_iff P.f).2 (hr P)
    obtain ⟨y, -, k⟩ := exists_mem_cosets (fun P : Pt Φ => (RingHom.ker P.f).comap ι) (fun P Q => (dir P Q).imp fun _ k => ⟨Ideal.comap_mono k.1, Ideal.comap_mono k.2⟩) r
      (fun P Q => (dir P Q).elim fun T k => Submodule.mem_sup.2 ⟨-(r T - r P), neg_mem (by simpa [hr] using k.1 (m T)), r T - r Q,
        by simpa [hr] using k.2 (m T), by ring⟩) 0 0 (by simp)
    exact ⟨y, Ideal.Quotient.eq.2 ((e _).2 fun P => by simpa [hr] using k P)⟩
  have u : Φ _ (mkₐ O I) := h.quot .univ ⟨o, trivial⟩ (by simpa using e) fun m => by
    obtain ⟨P, l⟩ := chevalley (fun P : Pt Φ => (RingHom.ker P.f).map (Ideal.Quotient.mk I))
      (fun P Q => (dir P Q).imp fun _ k => ⟨Ideal.map_mono k.1, Ideal.map_mono k.2⟩)
      (eq_bot_iff.2 (mk_surjective.forall.2 fun x k => eq_zero_iff_mem.2 ((e x).2 fun P =>
        (Ideal.mem_quotient_iff_mem (J := RingHom.ker P.f) fun y a => (e y).1 a P).1 (Ideal.mem_iInf.1 k P)))) m
    exact ⟨{P}, by simp, by simp, fun x k => l (Ideal.mem_map_of_mem _ (k P rfl))⟩
  obtain rfl : ideal Φ = I := ((RankInduction₂.Rep.ideal_le _ u).trans Ideal.mk_ker.le).antisymm <| RankInduction₂.Rep.le_ideal fun B _ _ _ f _ k x a => krull fun m =>
    have : IsLocalHom ((mkₐ O (maximalIdeal B ^ (m + 1))).comp f) := ⟨fun x u => (RankInduction₂.Rep.localMk.1 (f x) u).of_map f x⟩
    (e x).1 a ⟨(mkₐ O (maximalIdeal B ^ (m + 1))).comp f, nil_quot le_rfl, h.map _ RankInduction₂.Rep.localMk k⟩
  exact ⟨cnl, u⟩

end Prob
end ArtinAllFieldsProofs.ClosedConditionRepresentability
