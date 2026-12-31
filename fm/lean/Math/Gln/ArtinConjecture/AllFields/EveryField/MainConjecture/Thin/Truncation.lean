import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Points
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
noncomputable section
namespace ArtinAllFields.EF.MC.ThinLocus.Cut
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open Ideal.Quotient (mkₐ mk_surjective eq_zero_iff_mem liftₐ)
open RankInduction₂.Rep (localMk nil_quot krull smooth)
open scoped ArtinAllFields.EF.RankInduction₂.Rep
variable {p : ℕ} {O σ B R : Type} [CommRing O] [CommRing B] [Algebra O B] [CommRing R]
variable [IsCNL O] [PComplete p O] (Φ : ∀ (B : Type) [CommRing B] [Algebra O B], (Ser O σ →ₐ[O] B) → Prop)

variable (p) in
structure IsProblem : Prop where
  map : ∀ {B C : Type} [CommRing B] [CommRing C] [Algebra O B] [Algebra O C] [IsLocalRing B] [IsLocalRing C] {f} (g : B →ₐ[O] C),
    IsLocalHom g.toRingHom → Φ B f → Φ C (g.comp f)
  sep : ∀ {B : Type} [CommRing B] [Algebra O B] {ι : Type 1} {C : ι → Type} [∀ i, CommRing (C i)] [∀ i, Algebra O (C i)] {f} (g : ∀ i, B →ₐ[O] C i),
    RankInduction₂.Rep.Sep (fun i => (g i).toRingHom) → (∀ i, Φ _ ((g i).comp f)) → Φ B f
  triv : ∀ {B : Type} [CommRing B] [Algebra O B] (f : Ser O σ →ₐ[O] B), (p : B) = 0 → (∀ i, f (Ser.X O i) = 0) → Φ B f
  rigid : ∃ s : Finset σ, ∀ (B : Type) [CommRing B] [Algebra O B] [IsLocalRing B] (f : Ser O σ →ₐ[O] B), (p : B) = 0 → maximalIdeal B ^ 2 = ⊥ →
    (∀ i, f (Ser.X O i) ∈ maximalIdeal B) → Φ B f → (∀ i ∈ s, f (Ser.X O i) = 0) → ∀ i, f (Ser.X O i) = 0

structure Pt where
  {B : Type}
  [ring : CommRing B]
  [alg : Algebra O B]
  [loc : IsLocalRing B]
  f : Ser O σ →ₐ[O] B
  [hom : IsLocalHom f]
  {m : ℕ}
  nil : maximalIdeal B ^ m = ⊥
  holds : Φ B f
attribute [instance] Pt.ring Pt.alg Pt.loc Pt.hom

abbrev ideal : Ideal (Ser O σ) :=
  ⨅ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : Ser O σ →ₐ[O] B) (_ : IsLocalHom f) (_ : Φ B f), RingHom.ker f

variable {Φ}

theorem ideal_le [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (h : Φ B f) : ideal Φ ≤ RingHom.ker f := fun x m => by
  simp only [Ideal.mem_iInf] at m; exact m B _ _ ‹_› f ‹_› h

theorem le_ideal {I} (h : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f], Φ B f → I ≤ RingHom.ker f) : I ≤ ideal Φ := by
  simp only [le_iInf_iff]; exact h

theorem X_mem [IsLocalRing B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (i) : f (Ser.X O i) ∈ maximalIdeal B := fun u => Ser.X_mem i (u.of_map f _)

theorem Pt.pow_le (P : Pt Φ) : maximalIdeal (Ser O σ) ^ P.m ≤ RingHom.ker P.f := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, ← le_bot_iff, ← P.nil]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 ?_) _
  exact fun x m u => m (u.of_map P.f x)

theorem isCompleteNoetherianLocal_series_of_finite₂ [Finite σ] : IsCNL (Ser O σ) := by
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := σ)
  exact isCNL_of_surjective_of_nontrivial e.symm.toRingHom e.symm.surjective

namespace IsProblem
variable (h : IsProblem p Φ)
include h

theorem quot (t : Set (Pt Φ)) {K : Ideal (Ser O σ)} [Fact (K ≠ ⊤)] (e : ∀ x, x ∈ K ↔ ∀ P ∈ t, P.f x = 0)
    (c : ∀ m : ℕ, ∃ u ⊆ t, u.Finite ∧ ∀ x, (∀ P ∈ u, P.f x = 0) → Ideal.Quotient.mk K x ∈ maximalIdeal _ ^ m) : Φ _ (mkₐ O K) := by
  refine h.sep (fun P : t => liftₐ K P.1.f fun x m => (e x).1 m _ P.2) ⟨?_, fun {T} _ u k => isCont_self_iff.2 fun m g => ?_⟩ fun P => P.1.holds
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
  exact ⟨⟨mkₐ O K, nil_quot (m := P.m + Q.m) ((pow_add ..).trans_le (Ideal.mul_le_inf.trans (inf_le_inf P.pow_le Q.pow_le))),
    h.quot _ e fun m => ⟨_, subset_rfl, by simp, fun x k => eq_zero_iff_mem.2 ((e x).2 k) ▸ zero_mem _⟩⟩, mk_surjective, fun x => (eq_zero_iff_mem (I := K)).1⟩

theorem gens : ∃ (s : Finset σ) (ι : Ser O s →ₐ[O] Ser O σ), ∀ x (P : Pt Φ), ∃ r, P.f (ι r) = P.f x := by
  obtain ⟨s, rig⟩ := h.rigid
  have := isCompleteNoetherianLocal_series_of_finite₂ (O := O) (σ := s)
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
  have z := rig _ ((mkₐ O K).comp P.f) (eq_zero_iff_mem.2 (Ideal.mem_sup_left (by simpa using co p (PComplete.mem_maximalIdeal p O))))
    (nil_quot le_sup_right) (fun i => map_nonunit (Ideal.Quotient.mk K) _ (X_mem P.f i)) (h.map _ localMk P.holds) fun i m =>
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

theorem nonempty : Nonempty (Pt Φ) := by
  obtain ⟨K, e⟩ : ∃ K, maximalIdeal (Ser O σ) = K := ⟨_, rfl⟩
  have : Fact (K ≠ ⊤) := ⟨e ▸ (maximalIdeal.isMaximal _).ne_top⟩
  have m : (p : Ser O σ) ∈ maximalIdeal _ := by
    intro u; exact PComplete.mem_maximalIdeal p O ((AnalyticLocalRing.loc (B := Ser O σ)).1 _ (by rwa [map_natCast]))
  have k := h.triv (mkₐ O K) (by rw [← map_natCast (Ideal.Quotient.mk K)]; exact eq_zero_iff_mem.2 (e.le m)) fun i => eq_zero_iff_mem.2 (e.le (Ser.X_mem i))
  exact ⟨⟨mkₐ O K, nil_quot ((pow_one _).trans e).le, k⟩⟩

theorem universal : IsCNL (_ ⧸ ideal Φ) ∧ Φ _ (mkₐ O (ideal Φ)) := by
  obtain ⟨I, e⟩ : ∃ I : Ideal (Ser O σ), ∀ x, x ∈ I ↔ ∀ P : Pt Φ, P.f x = 0 := ⟨⨅ P : Pt Φ, RingHom.ker P.f, by simp⟩
  obtain ⟨o⟩ := h.nonempty
  have : Nonempty (Pt Φ) := ⟨o⟩
  have : Fact (I ≠ ⊤) := ⟨I.ne_top_iff_one.2 fun m => by simpa using (e 1).1 m o⟩
  have dir : Directed (· ≥ ·) fun P : Pt Φ => RingHom.ker P.f := fun P Q => (h.inf P Q).imp fun _ k => ⟨fun x m => (k.2 x m).1, fun x m => (k.2 x m).2⟩
  obtain ⟨s, ι, g⟩ := h.gens
  have := isCompleteNoetherianLocal_series_of_finite₂ (O := O) (σ := s)
  have cnl : IsCNL (_ ⧸ I) := isCNL_of_surjective_of_nontrivial ((mkₐ O I).comp ι).toRingHom <| mk_surjective.forall.2 fun x => by
    choose r hr using g x
    have m (P : Pt Φ) := (RingHom.sub_mem_ker_iff P.f).2 (hr P)
    obtain ⟨y, -, k⟩ := exists_mem_cosets (fun P : Pt Φ => (RingHom.ker P.f).comap ι) (fun P Q => (dir P Q).imp fun _ k => ⟨Ideal.comap_mono k.1, Ideal.comap_mono k.2⟩) r
      (fun P Q => (dir P Q).elim fun T k => Submodule.mem_sup.2 ⟨-(r T - r P), neg_mem (by simpa [hr] using k.1 (m T)), r T - r Q,
        by simpa [hr] using k.2 (m T), by ring⟩) 0 0 (by simp)
    exact ⟨y, Ideal.Quotient.eq.2 ((e _).2 fun P => by simpa [hr] using k P)⟩
  have u : Φ _ (mkₐ O I) := h.quot .univ (by simpa using e) fun m => by
    obtain ⟨P, l⟩ := chevalley (fun P : Pt Φ => (RingHom.ker P.f).map (Ideal.Quotient.mk I))
      (fun P Q => (dir P Q).imp fun _ k => ⟨Ideal.map_mono k.1, Ideal.map_mono k.2⟩)
      (eq_bot_iff.2 (mk_surjective.forall.2 fun x k => eq_zero_iff_mem.2 ((e x).2 fun P =>
        (Ideal.mem_quotient_iff_mem (J := RingHom.ker P.f) fun y a => (e y).1 a P).1 (Ideal.mem_iInf.1 k P)))) m
    exact ⟨{P}, by simp, by simp, fun x k => l (Ideal.mem_map_of_mem _ (k P rfl))⟩
  obtain rfl : ideal Φ = I := ((ideal_le _ u).trans Ideal.mk_ker.le).antisymm <| le_ideal fun B _ _ _ f _ k x a => krull fun m =>
    have : IsLocalHom ((mkₐ O (maximalIdeal B ^ (m + 1))).comp f) := ⟨fun x u => (localMk.1 (f x) u).of_map f x⟩
    (e x).1 a ⟨(mkₐ O (maximalIdeal B ^ (m + 1))).comp f, nil_quot le_rfl, h.map _ localMk k⟩
  exact ⟨cnl, u⟩

theorem of_le [IsLocalRing B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (l : ideal Φ ≤ RingHom.ker f) : Φ B f := by
  obtain ⟨c, u⟩ := h.universal
  generalize ideal Φ = I at *
  exact h.map (liftₐ I f l) ⟨mk_surjective.forall.2 fun x u => (u.of_map f x).map _⟩ u

theorem le_ker [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] : ideal Φ ≤ RingHom.ker f ↔ Φ B f := ⟨h.of_le f, ideal_le f⟩

end IsProblem

open LocalAtP
variable [Fact p.Prime] {D : Setting p} {n : ℕ} {J : Type} {d : Exp J n} {H : Subgroup (𝔾 p)} {S : D.K.Lev}

theorem uP_mem [IsLocalRing B] (f : PlainUniversalRing O D J n →ₐ[O] B) [IsLocalHom f] (a) : ((uP O D J n).map f).co a ∈ maximalIdeal B := by
  rw [Pl.co_map, uP, Pl.co_of]; exact X_mem f a

variable [Fintype J] (ok : d.Ok)
include ok

variable (O S) in
theorem problem (le : D.K.G ≤ H) : IsProblem p fun B _ _ (f : PlainUniversalRing O D J n →ₐ[O] B) => ((uP O D J n).map f).Units d → IsPlainSolution d H B S ((uP O D J n).map f) where
  map {_ _} _ _ _ _ _ _ f g _ h u :=
    have u : ((uP O D J n).map f).Units d :=
      ⟨fun v a => ok.unit_of_map g.toRingHom (u.c v a), fun a => ok.unit_of_map g.toRingHom (u.r a), fun v => ok.unit_of_map g.toRingHom (u.j v)⟩
    ((h u).map ok g.toRingHom (·.localHom _) u.j :)
  sep g s h u := .of_maps ok (fun i => (g i).toRingHom) s.eq s.cont u fun i => h i (u.map (g i).toRingHom :)
  triv f _ z _ := by simpa only [uP, Pl.map_of, z] using IsPlainSolution.zero ok
  rigid := (Tr.rigid_isPlainSolution S ok le).imp fun s r B _ _ _ f ch nil m h => by
    have m (a) : ((uP O D J n).map f).co a ∈ maximalIdeal B := by rw [Pl.co_map, uP, Pl.co_of]; exact m a
    simpa only [uP, Pl.co_map, Pl.co_of] using r B _ ch nil m (h (ok.units m))

theorem plainSolutionIdeal_def : plainSolutionIdeal O d H S = ideal fun B _ _ f => ((uP O D J n).map f).Units d → IsPlainSolution d H B S ((uP O D J n).map f) := by
  unfold plainSolutionIdeal Ser.cut ideal
  refine iInf_congr fun B => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun f => iInf_congr fun _ => iInf_congr_Prop ?_ fun _ => rfl
  exact ((imp_iff_right (ok.units (uP_mem f))).trans (by rw [uP, Pl.map_of])).symm

end ArtinAllFields.EF.MC.ThinLocus.Cut
