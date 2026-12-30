import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.FlagVectorLemmas
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} {α : Root F (n + 1)} (𝒱 : View (Th := Th) T α.j 𝒜 z.ker)

structure IsVec {A : Type} [CommRing A] (Ω : 𝒱.W →+* DualNumber A) : Prop where
  coord : IsCoord (Matrix.vecCons (p : A) fun i : Fin n => (Ω (𝒱.f (𝒜.P.t i.castSucc))).fst)
  root : ∀ x ∈ 𝒜.root α, (Ω (𝒱.f x)).fst = 0
  inv : ∀ g : 𝒱.σ.B →+* 𝒱.W, IsLocalHom g → 𝒜.Sends 𝒱.f (𝒱.σ.δ.map g) → ∀ s, 𝒱.σ.IsReflectionTransition ⟨α.v, α.wild.mem T⟩ α.j.castSucc s →
    ∀ x, s x = x → (Ω (g x)).snd = 0
  flat : ∀ (Γ : GenericLocalData Th 𝒜) (g : Γ.C →+* 𝒱.C), IsLocalHom g → g.comp Γ.c = 𝒱.c.comp 𝒱.f → ∀ r w, g r = 𝒱.c w → (Ω w).snd = 0 → Γ.Flat α r

namespace FlagVector
theorem memAt {I : Ideal 𝒜.A} (l : 𝒜.root α ≤ I) {x} (h : 𝒱.f x ∈ I.map 𝒱.f) : ∃ s ∉ z.ker, s * x ∈ I := by
  obtain ⟨g, e, st⟩ := 𝒱.stalk
  rw [← e, ← Ideal.map_map] at h
  obtain ⟨s, hs, m⟩ := CollisionDescent.memAt_of_flat st.flat h
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨s, fun a => hs (by have := 𝒱.centre.ge a; rwa [← e] at this), (Ideal.mem_quotient_iff_mem (le_sup_right.trans l)).1 m⟩

theorem down {R W : Type} [CommRing R] [CommRing W] {g : R →+* W} (fl : g.Flat) (P : Ideal W) [P.IsPrime] (q : Ideal R) [q.IsPrime] (l : q ≤ P.comap g) :
    ∃ Q ≤ P, Q.IsPrime ∧ q = Q.comap g := by
  algebraize [g]
  obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q) (q := P.under R) P l
  exact ⟨Q, a, b, c.1⟩

theorem down' {R W : Type} [CommRing R] [CommRing W] {g : R →+* W} (su : Function.Surjective g) (P : Ideal W) (q : Ideal R) [q.IsPrime] (l : q ≤ P.comap g)
    (k : RingHom.ker g ≤ q) : ∃ Q ≤ P, Q.IsPrime ∧ q = Q.comap g :=
  ⟨_, Ideal.map_le_iff_le_comap.2 l, Ideal.map_isPrime_of_surjective su k, ((Ideal.comap_map_of_surjective _ su _).trans (sup_eq_left.2 k)).symm⟩

theorem root_eq : 𝒜.P.rootIdeal α = ((upt _ b S).rootIdeal α).map 𝒜.ι := by
  simp only [Base.P, GPt.rootIdeal, Ideal.map_span, Set.image_union, Set.image_image, map_sub, GPt.δ_map, GPt.loc_map]; rfl

variable {A : Type} [CommRing A] [IsCNL A] {φ : 𝒱.W →+* A} (su : Function.Surjective φ) (ker : RingHom.ker φ = (𝒜.root α).map 𝒱.f)
  (hz : z.ker = 𝒜.root α ⊔ 𝒜.AugmentationIdealModP)
include su ker hz

theorem coord : IsCoord (Matrix.vecCons (p : A) fun i : Fin n => φ (𝒱.f (𝒜.P.t i.castSucc))) := by
  obtain ⟨g, e, st⟩ := 𝒱.stalk
  have := IsLocalHom.of_surjective φ su
  have mem {x} (h : x ∈ 𝒜.AugmentationIdealModP) : 𝒱.f x ∈ maximalIdeal _ := 𝒱.centre.ge (hz.ge (Ideal.mem_sup_right h))
  have : FFinite p 𝒜.A := FFinite.of_completeNoetherianLocal ..
  have := fibre_regular st.etale (map_natCast 𝒱.f p ▸ mem (InitialPoints₂.p_mem 𝒜))
  have r : IsRegularLocalRing (A ⧸ ((𝒜.root α ⊔ 𝒜.AugmentationIdealModP).map 𝒱.f).map φ) := .of_ringEquiv (R := _ ⧸ ((maximalIdeal _).comap g).map g) <|
    .trans (Ideal.quotEquivOfEq (by
      rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective' _ su, ker, sup_eq_left.2 (Ideal.map_mono le_sup_left), ← 𝒱.centre.trans hz, ← e,
        ← Ideal.map_map, ← Ideal.comap_comap, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]))
      (RingHom.quotientKerEquivOfSurjective (f := (Ideal.Quotient.mk _).comp φ) (Ideal.Quotient.mk_surjective.comp su))
  have t0 : 𝒱.f (𝒜.P.t (.last n)) = 0 := by simp [← e]
  refine coord_of_regular ?_ r fun P pr le => ?_
  · rw [Ideal.map_sup, ← ker, InitialPoints₂.I0_eq]
    refine eq_of_forall_ge_iff fun I => ?_
    simp only [Ideal.map_le_iff_le_comap, sup_le_iff, Ideal.ker_le_comap, ideal, Ideal.span_le, Matrix.range_cons, Set.union_subset_iff,
      Set.range_subset_iff, Fin.forall_fin_succ']
    simp [t0]
  have N := 𝒱.ready.toClean.nice_root α
  have K (s : Finset (Option (Fin (n + 1)))) (hs : some (.last n) ∉ s) (P : Ideal A) (_ : P.IsPrime)
      (l : (upt _ b S).rootIdeal α ⊔ face p (upt _ b S).t (insert (some (.last n)) s) ≤ ((P.comap φ).comap 𝒱.f).comap 𝒜.ι) : s.card ≤ P.height := by
    induction s using Finset.induction generalizing P with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.mem_insert, not_or] at hs
      have := N.isPrime (insert (some (.last n)) s)
      obtain ⟨Q, l₁, _, e₁⟩ := down 𝒜.flat _ (_ ⊔ face p _ (insert (some (.last n)) s))
        ((sup_le_sup_left (Ideal.span_mono (Set.image_mono (Finset.insert_subset_insert _ (s.subset_insert a)))) _).trans l)
      have r : 𝒜.root α ≤ Q := sup_le (root_eq.trans_le (Ideal.map_le_iff_le_comap.2 (le_sup_left.trans e₁.le)))
        ((Ideal.span_singleton_le_iff_mem _).2 (e₁.le (Ideal.mem_sup_right (Ideal.subset_span ⟨some (.last n), by simp, rfl⟩))))
      rw [← e] at l₁
      obtain ⟨Q, l₂, _, rfl⟩ := down' Ideal.Quotient.mk_surjective ((P.comap φ).comap g) Q l₁ (Ideal.mk_ker.trans_le (le_sup_right.trans r))
      obtain ⟨Q, l₃, _, rfl⟩ := down st.flat _ Q l₂
      rw [Ideal.comap_comap _ g, e] at e₁ r
      obtain ⟨Q, l₄, pr, rfl⟩ := down' su P Q l₃ (ker.trans_le (Ideal.map_le_iff_le_comap.2 r))
      rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
      refine (add_le_add (ih hs.2 Q pr e₁.le) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime (l₄.lt_of_ne ?_))
      rintro rfl
      exact N.notMem _ (a := a) (by simp [ha, Ne.symm hs.1]) (e₁.ge (l (Ideal.mem_sup_right (Ideal.subset_span ⟨a, by simp, rfl⟩))))
  refine le_trans (by simp) (K (.erase .univ (some (.last n))) (by simp) _ inferInstance ?_)
  rw [Finset.insert_erase (Finset.mem_univ _), face_univ, ← Ideal.map_le_iff_le_comap, Ideal.map_sup, ← root_eq]
  exact (sup_le_sup_right le_sup_left _).trans (Ideal.map_le_iff_le_comap.1 (Ideal.map_le_iff_le_comap.1 le))

theorem flat (H : Imports F Th n) {D} (h : D ∈ Der φ ∅) (hp : PComplete p A) (m : 𝒜.P.map (D ∘ 𝒱.f) = (𝒜.P.map (φ.comp 𝒱.f)).flagVec α)
    (Γ : GenericLocalData Th 𝒜) (g : Γ.C →+* 𝒱.C) [IsLocalHom g] (hg : g.comp Γ.c = 𝒱.c.comp 𝒱.f) {r w} (e : g r = 𝒱.c w) (hw : D w = 0) : Γ.Flat α r := fun k => by
  obtain ⟨s, hs, r₀, ap⟩ := 𝒱.descend H Γ hg e (k + 1)
  obtain ⟨d, hd, un⟩ := InitialPoints₂.existsUnique_flagDer 𝒜 α
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝒜.A ⧸ 𝒜.root α →+* A, ∀ x, ψ (Ideal.Quotient.mk _ x) = φ (𝒱.f x) :=
    ⟨Ideal.Quotient.lift _ (φ.comp 𝒱.f) fun x a => ker.ge (Ideal.mem_map_of_mem _ a), fun _ => rfl⟩
  have dd : ∀ x, ψ (d x) = D (𝒱.f x) := congrFun <| by
    refine InitialPoints₂.der_ext 𝒜 (hR := hp.out) (f := φ.comp 𝒱.f) ⟨by simp [hd.1.1], by simp [hd.1.2.1, hψ], by simp⟩ ⟨by simp [h.1], by simp [h.2.1], by simp⟩
      ((congrArg (fun P => GPt.map P ψ) hd.2).trans (.trans ?_ m.symm))
    rw [← show ψ.comp (Ideal.Quotient.mk _) = φ.comp 𝒱.f from RingHom.ext hψ, Univ.map_comp]
    generalize 𝒜.P.map (Ideal.Quotient.mk (𝒜.root α)) = P
    simp only [GPt.flagVec, GPt.map, ← map_orderMul, GPt.mk.injEq]
    refine ⟨by simp, by ext <;> simp, funext fun v => ?_, by ext; simp⟩
    by_cases a : v = α.v <;> simp [a, map_orderMul]
  have x : 𝒱.f s * w - 𝒱.f r₀ ∈ 𝒜.AugmentationIdealModP.map 𝒱.f ^ (k + 1) := (𝒱.comap_pow _).le (by
    have c y : g (Γ.c y) = 𝒱.c (𝒱.f y) := congr($hg y)
    simpa [c, e] using Ideal.pow_right_mono (map_maximalIdeal_le g) _ ((Ideal.map_pow _ _ _).le (Ideal.mem_map_of_mem g ap)))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (s • d r₀ - r₀ • d s)
  obtain ⟨u, hu, mu⟩ := memAt 𝒱 (I := 𝒜.AugmentationIdealModP ^ k ⊔ 𝒜.root α) (x := y) le_sup_right (by
    rw [Ideal.map_sup, ← ker, ← Ideal.comap_map_of_surjective' _ su, Ideal.mem_comap, Ideal.map_pow]
    convert sub_mem (Ideal.mul_mem_left _ (D (𝒱.f s)) (Ideal.mem_map_of_mem φ (Ideal.pow_le_pow_right k.le_succ x)))
      (Ideal.mul_mem_left _ (φ (𝒱.f s)) ((Ideal.map_pow _ _ _).ge (der_pow h _ k _ x))) using 1
    have ds a b : D (a - b) = D a - D b := (AddMonoidHom.mk' D h.1).map_sub a b
    rw [← hψ, hy]; simp [Algebra.smul_def, hψ, dd, ds, h.2.1, hw]; ring)
  refine ⟨u * s, fun a => ((RingHom.ker_isPrime z.f).2 (hz.ge a)).elim hu hs, u * r₀, ?_, fun d' h' => ?_⟩
  · simpa only [map_mul, mul_sub, mul_assoc] using Ideal.mul_mem_left _ (Γ.c u) (Ideal.pow_le_pow_right k.le_succ ap)
  rw [un d' h', ← Ideal.map_pow]
  convert Ideal.mem_quotient_iff_mem_sup.2 (Ideal.mul_mem_left _ u mu) using 1
  simp [hy, hd.1.2.1, Algebra.smul_def]; ring
end FlagVector

theorem exists_vec (H : Imports F Th n) (hz : z.ker = 𝒜.root α ⊔ 𝒜.AugmentationIdealModP) (sep : ∀ w ∈ T.primes, Deep w → (𝒜.P.map 𝒱.f).Sep w) :
    ∃ (A : Type) (_ : CommRing A) (Ω : 𝒱.W →+* DualNumber A), IsVec 𝒱 Ω := by
  obtain ⟨A, _, _, φ, su, ker⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (φ : 𝒱.W →+* A), Function.Surjective φ ∧ RingHom.ker φ = (𝒜.root α).map 𝒱.f :=
    ⟨_, _, Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (Ideal.map_le_iff_le_comap.2 (le_sup_left.trans (𝒱.centre.trans hz).ge))), _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have := isCNL_of_surjective_of_nontrivial φ su
  have := IsLocalHom.of_surjective φ su
  have hp : (p : A) ∈ maximalIdeal A := by
    simpa only [map_natCast] using (CollisionDescent.mem_max φ).2 (Ideal.mem_comap.1 ((𝒱.centre.trans hz).ge (Ideal.mem_sup_right (InitialPoints₂.p_mem 𝒜))))
  have pc : PComplete p A := .of_mem _ hp
  have root : 𝒜.root α ≤ RingHom.ker (φ.comp 𝒱.f) := fun x a => ker.ge (Ideal.mem_map_of_mem _ a)
  obtain ⟨d, hd₀, m, dδ⟩ := exists_flagVec b S α ((φ.comp 𝒱.f).comp 𝒜.ι) fun x a => root (Ideal.mem_sup_left (FlagVector.root_eq.ge (Ideal.mem_map_of_mem _ a)))
  obtain ⟨d, hd, rfl⟩ := FlagVector.der_etale (InitialPoints₂.etale 𝒜) hd₀
  obtain ⟨D, h, rfl⟩ : ∃ D ∈ Der φ ∅, D ∘ 𝒱.f = d := by
    obtain ⟨g, e, st⟩ := 𝒱.stalk
    rw [← e] at hd ⊢
    obtain ⟨d, hd₁, rfl⟩ := FlagVector.der_quot (f := φ.comp g) hd congr(($m).t (.last n))
    obtain ⟨D, h, rfl⟩ := FlagVector.der_etale st.etale hd₁
    exact ⟨D, h, rfl⟩
  refine ⟨A, _, FlagVector.vec h, by simpa using FlagVector.coord 𝒱 su ker hz, fun x a => (FlagVector.fst_vec _ _).trans (root a), fun g _ se s sp x e => ?_,
    fun Γ g _ hg r w e hw => FlagVector.flat 𝒱 su ker hz H h pc m Γ g hg e (by simpa using hw)⟩
  have P := InitialPoints₂.isLocPt 𝒜
  have := FlagVector.reflect ⟨P.1.mono 𝒱.le, P.2, P.3⟩ 𝒱.σ.deep h hp (le_sup_left.trans root) m
    (fun g a => ⟨_, fun i => (congrArg (D ∘ 𝒱.f) (GPt.δ_map ..)).trans (dδ g a i)⟩) sep 𝒱.σ.stalk.etale se.torus se.order sp.map fun y => (CollisionDescent.mem_max g).2 (sp.res y)
  have : D (g x) = -D (g x) := by simpa [e] using congr(($this x).snd)
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two F.odd
  have hk : (p : A) = 2 * k + 1 := by simp [hk]
  rw [FlagVector.snd_vec]
  exact (isUnit_one_sub_self_of_mem_nonunits _ hp).mul_right_eq_zero.1 (by rw [hk]; linear_combination (-k : A) * this)

end ArtinAllFields.EisensteinContinuation₃.WildCollision
