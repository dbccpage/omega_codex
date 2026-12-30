import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.BoundaryRing.BanachLimit
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open IsLocalRing Filter
variable {O V Λ ι : Type} [CommRing O] [AddCommGroup V] [Module O V] [CommRing Λ] [Algebra O Λ] {M M' : Submodule O V} {J J' : Ideal Λ} {f : V → Λ}

variable (M J f) in
def Lin : Prop := ∀ r : O, ∀ x ∈ M, ∀ y ∈ M, f (r • x + y) - (r • f x + f y) ∈ J

theorem exists_map {W : Type} [AddCommGroup W] [Module O W] {f : V → W} (h : ∀ (r : O) x y, f (r • x + y) = r • f x + f y) : ∃ g : V →ₗ[O] W, ⇑g = f :=
  let g := AddMonoidHom.mk' f (by simpa using h 1)
  ⟨⟨g.toAddHom, fun r x => by simpa [g, show f 0 = 0 from g.map_zero] using h r x 0⟩, rfl⟩

theorem Lin.exists_map (h : Lin (⊤ : Submodule O V) ⊥ f) : ∃ g : V →ₗ[O] Λ, ⇑g = f := Diag.exists_map fun r x y => sub_eq_zero.1 (h r x trivial y trivial)

theorem Lin.lift (h : Lin M J f) {W : Type} [AddCommGroup W] [Module O W] [Module.Projective O W] (φ : W →ₗ[O] V) (m : ∀ x, φ x ∈ M) :
    ∃ g : W →ₗ[O] Λ, ∀ x, g x - f (φ x) ∈ J := by
  obtain ⟨k, e⟩ := Diag.exists_map (O := O) (f := fun x => Ideal.Quotient.mk J (f (φ x))) fun r x y => by
    rw [φ.map_add, φ.map_smul]; exact Ideal.Quotient.eq.2 (h r _ (m x) _ (m y))
  exact (Module.projective_lifting_property (Ideal.Quotient.mkₐ O J).toLinearMap k Ideal.Quotient.mk_surjective).imp fun g k x =>
    Ideal.Quotient.eq.1 ((LinearMap.congr_fun k x).trans (congrFun e x))

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

variable (Λ) in
theorem exists_limit (l : Filter ι) [l.NeBot] : ∃ L : (ι → Λ) →ₗ[Λ] Λ, (∀ a c, (∀ k, ∀ᶠ i in l, a i - c ∈ maximalIdeal Λ ^ k) → L a = c) ∧
    ∀ (J : Ideal Λ) a c, (∀ᶠ i in l, a i - c ∈ J) → L a - c ∈ J := by
  have art (k : ℕ) : IsArtinian Λ (Λ ⧸ maximalIdeal Λ ^ k) :=
    have : IsArtinianRing (Λ ⧸ maximalIdeal Λ ^ k) := isArtinianRing_iff_krullDimLE_zero.2 (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2
      fun J ⟨⟨pr, le⟩, _⟩ => (maximalIdeal.isMaximal Λ).eq_of_le pr.ne_top (pr.le_of_pow_le le) ▸ inferInstance)
    isArtinian_of_surjective_algebraMap (R := Λ ⧸ maximalIdeal Λ ^ k) Ideal.Quotient.mk_surjective
  obtain ⟨L, h⟩ := ArtinSoluble.L.Rep.Lim.compact (V := ι → Λ) (maximalIdeal Λ) art {x | ∀ᶠ i in l, x.1 i - x.2.1 ∈ maximalIdeal Λ ^ x.2.2} fun s le fin =>
    let ⟨i, h⟩ := (fin.eventually_all.2 fun _ m => le m).exists
    ⟨.proj i, fun x m => SModEq.sub_mem.2 (h x m)⟩
  refine ⟨L, h, fun J a c k => ?_⟩
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  obtain ⟨b, e⟩ := (k.mono fun _ => (Submodule.mem_span_range_iff_exists_fun Λ).1).choice
  rw [← h (a - ∑ j, g j • (b · j)) c fun _ => e.mono fun i e => by simp only [smul_eq_mul, mul_comm] at e; simp [e], map_sub, sub_sub_cancel, map_sum]
  exact sum_mem fun j _ => by rw [map_smul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

variable [IsDomain O] [IsPrincipalIdealRing O] [Module.IsTorsionFree O V]

variable (M) in
def Sat : Prop := ∀ r : O, r ≠ 0 → ∀ v, r • v ∈ M → v ∈ M

theorem Sat.retract [Module.Finite O V] (sat : Sat M) : ∃ r : V →ₗ[O] V, (∀ v, r v ∈ M) ∧ ∀ v ∈ M, r v = v := by
  have : Module.IsTorsionFree O (V ⧸ M) := .of_smul_eq_zero fun r => M.mkQ_surjective.forall.2 fun v e =>
    or_iff_not_imp_left.2 fun n => (Submodule.Quotient.mk_eq_zero M).2 (sat r n v ((Submodule.Quotient.mk_eq_zero M).1 e))
  obtain ⟨s, e⟩ := Module.projective_lifting_property M.mkQ .id M.mkQ_surjective
  exact ⟨.id - s ∘ₗ M.mkQ, fun v => (Submodule.Quotient.eq M).1 (LinearMap.congr_fun e _).symm, fun v m => by simp [(Submodule.Quotient.mk_eq_zero M).2 m]⟩

theorem Lin.extend (h : Lin M J f) (h' : Lin M' J' f) (sat : Sat M) (le : J ≤ J') : ∃ g, Lin M' ⊥ g ∧ ∀ v ∈ M', g v - f v ∈ J' ∧ (v ∈ M → g v - f v ∈ J) := by
  have (W : Submodule O V) (fg : W.FG) (l : W ≤ M') : ∃ g, Lin W ⊥ g ∧ ∀ v ∈ W, g v - f v ∈ J' ∧ (v ∈ M → g v - f v ∈ J) := by
    have := Module.Finite.iff_fg.2 fg
    obtain ⟨r, m, e⟩ := Sat.retract (M := M.comap W.subtype) fun r n v => sat r n v
    obtain ⟨a, ha⟩ := h.lift (W.subtype ∘ₗ r) m
    obtain ⟨b, hb⟩ := h'.lift W.subtype fun x => l x.2
    obtain ⟨g, k⟩ : ∃ g : V → Λ, ∀ v : W, g v = (a + b - b ∘ₗ r) v := ⟨_, Subtype.val_injective.extend_apply _ (0 : V → Λ)⟩
    refine ⟨g, fun c x i y j => sub_eq_zero.2 ?_, fun v i => ?_⟩
    · rw [k ⟨x, i⟩, k ⟨y, j⟩, ← map_smul, ← map_add, ← k]; rfl
    rw [k ⟨v, i⟩]
    refine ⟨?_, fun j => by simpa [e ⟨v, i⟩ j] using ha ⟨v, i⟩⟩
    convert sub_mem (add_mem (le (ha ⟨v, i⟩)) (hb ⟨v, i⟩)) (hb (r ⟨v, i⟩)) using 1
    dsimp; ring
  choose g lin k using fun s : Finset V => this (.span O (s ∩ M')) (Submodule.fg_span (s.finite_toSet.inter_of_left _)) (Submodule.span_le.2 Set.inter_subset_right)
  have ev {v} (m : v ∈ M') : ∀ᶠ s : Finset V in atTop, v ∈ Submodule.span O (s ∩ M' : Set V) :=
    (eventually_ge_atTop {v}).mono fun s l => Submodule.subset_span ⟨l (Finset.mem_singleton_self v), m⟩
  obtain ⟨L, -, H⟩ := exists_limit Λ (atTop : Filter (Finset V))
  refine ⟨fun v => L (g · v), fun r x i y j => ?_, fun v i => ⟨H _ _ _ ((ev i).mono fun s m => (k s v m).1), fun j => H _ _ _ ((ev i).mono fun s m => (k s v m).2 j)⟩⟩
  simpa using H ⊥ ((g · (r • x + y)) - (r • (g · x) + (g · y))) 0 (((ev i).and (ev j)).mono fun s m => by simpa using lin s r x m.1 y m.2)

theorem Lin.exists_linear (h : Lin M J f) (sat : Sat M) : ∃ g : V →ₗ[O] Λ, ∀ v ∈ M, g v - f v ∈ J := by
  obtain ⟨_, l, k⟩ := h.extend (M' := ⊤) (J' := ⊤) (fun _ _ _ _ _ => trivial) sat le_top
  obtain ⟨g, rfl⟩ := l.exists_map
  exact ⟨g, fun v => (k v trivial).2⟩

theorem Lin.extend_end {X : Module.End O V} {w a : Λ} {m : ℕ} (nil : X ^ (m + 1) = 0) (flat : ∀ b, w ^ m * b = 0 → w ∣ a * b) (n : ℕ) (h : Lin M ⊥ f) (sat : Sat M)
    (st : ∀ v ∈ M, X v ∈ M ∧ f (X v) = w * f v) (big : ∀ v, (X ^ n) v ∈ M) : ∃ g : V →ₗ[O] Λ, (∀ v, g (X v) = w * g v) ∧ ∀ v ∈ M, g v = a ^ n * f v := by
  induction n generalizing M f with
  | zero =>
    obtain rfl : M = ⊤ := top_unique fun v _ => big v
    obtain ⟨g, rfl⟩ := h.exists_map
    exact ⟨g, fun v => (st v trivial).2, by simp⟩
  | succ n ih =>
    have pw (k : ℕ) : ∀ v ∈ M, w ^ k * f v = f ((X ^ k) v) := by
      induction k with
      | zero => simp
      | succ k ih => intro v i; rw [pow_succ, mul_assoc, ← (st v i).2, ih _ (st v i).1]; rfl
    have (v) (i : X v ∈ M) : ∃ c, a * f (X v) = w * c ∧ (v ∈ M → c = a * f v) := by
      by_cases j : v ∈ M
      · exact ⟨_, by rw [(st v j).2, mul_left_comm], fun _ => rfl⟩
      refine (flat (f (X v)) ?_).imp fun c e => ⟨e, j.elim⟩
      rw [pw _ _ i, ← Module.End.mul_apply, ← pow_succ, nil]; simpa using h 1 0 M.zero_mem 0 M.zero_mem
    choose! c e k using this
    replace k (v i) := k v (st v i).1 i
    obtain ⟨g, l, H⟩ := Lin.extend (M := M) (M' := M.comap X) (J := ⊥) (J' := LinearMap.ker (LinearMap.mulLeft Λ w)) (f := c)
      (fun r x i y j => by rw [k _ i, k _ j, k _ (add_mem (M.smul_mem r i) j), sub_eq_zero.1 (h r x i y j)]; simp [mul_add]) (fun r x i y j => by
        change w * _ = 0
        rw [mul_sub, mul_add, mul_smul_comm, ← e _ i, ← e _ j, ← e _ ((M.comap X).add_mem ((M.comap X).smul_mem r i) j), map_add, map_smul, sub_eq_zero.1 (h r _ i _ j)]
        simp [mul_add]) sat bot_le
    have on (v) (i : v ∈ M) : g v = a * f v := (sub_eq_zero.1 ((H v (st v i).1).2 i)).trans (k v i)
    refine (ih l (fun r n v i => sat r n (X v) (by simpa using i)) (fun v i => ⟨(st _ i).1, ?_⟩) fun v => by simpa [pow_succ'] using big v).imp
      fun g' q => ⟨q.1, fun v i => by rw [q.2 v (st v i).1, on v i]; ring⟩
    rw [on _ i, e v i]; exact (sub_eq_zero.1 ((mul_sub ..).symm.trans (H v i).1)).symm

theorem Lin.extend_poly [Module O[X] V] [IsScalarTower O O[X] V] [Algebra O[X] Λ] [IsScalarTower O O[X] Λ] {M : Submodule O[X] V} (h : Lin M ⊥ f)
    (sat : Sat (M.restrictScalars O)) {a : Λ} {m : ℕ} (nil : ∀ v : V, (.X ^ (m + 1) : O[X]) • v = 0)
    (flat : ∀ b, algebraMap O[X] Λ .X ^ m * b = 0 → algebraMap O[X] Λ .X ∣ a * b) : ∃ g : V →ₗ[O[X]] Λ, ∀ v ∈ M, g v = a ^ (m + 1) * f v := by
  have z : Algebra.lsmul O O V (.X : O[X]) ^ (m + 1) = 0 := by rw [← map_pow]; exact LinearMap.ext nil
  have f0 : f 0 = 0 := by simpa using h 1 0 M.zero_mem 0 M.zero_mem
  obtain ⟨g, e, k⟩ := Lin.extend_end (f := f) z flat (m + 1) (fun r x i y j => by simpa only [algebraMap_smul] using h (algebraMap O _ r) x i y j) sat
    (fun v i => ⟨M.smul_mem _ i, by simpa [f0, sub_eq_zero, Algebra.smul_def] using h .X v i 0 M.zero_mem⟩) (by simp [z])
  refine ⟨⟨g.toAddHom, fun Q v => show g (Q • v) = Q • g v from ?_⟩, k⟩
  induction Q using Polynomial.induction_on generalizing v with
  | C r => simp only [Polynomial.C_eq_algebraMap, algebraMap_smul, map_smul]
  | add _ _ a b => simp only [add_smul, map_add, a, b]
  | monomial n r ih => rw [pow_succ, ← mul_assoc, mul_smul, ih, mul_smul _ Polynomial.X, Algebra.smul_def Polynomial.X, ← e]; rfl

end ArtinAllFields.EF.An.Diag
