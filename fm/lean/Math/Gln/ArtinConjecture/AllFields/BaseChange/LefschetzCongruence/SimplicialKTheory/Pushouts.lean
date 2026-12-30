import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.SimplicialKTheory.FinitaryExtension
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Simp
open CategoryTheory Limits Filter Simplicial

variable {A B C D : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D}

theorem inj (f : A ⟶ B) [Mono f] (n) : Function.Injective (f.app n) := (mono_iff_injective _).1 inferInstance

theorem isPushout_of [Mono f] [Mono v] (w : f ≫ u = g ≫ v) (h₁ : ∀ n b c, u.app n b = v.app n c → ∃ a, f.app n a = b ∧ g.app n a = c)
    (h₂ : ∀ n d, d ∈ Set.range (v.app n) ∨ d ∈ Set.range (u.app n))
    (h₃ : ∀ n b b', b ∉ Set.range (f.app n) → u.app n b = u.app n b' → b = b') : IsPushout f g u v := by
  refine IsPushout.of_forall_isPushout_app fun n => (Types.isPushout_of_isPullback_of_mono' ?_ (Set.eq_univ_of_forall (h₂ n))
    fun b b' h _ => h₃ n b b' h).flip
  exact ((Types.isPullback_iff _ _ _ _).2 ⟨congr_app w n, fun _ _ h => inj f n h.1, h₁ n⟩).flip

structure SubSq (s : IsPushout f g u v) where
  a : FinSub A
  b : FinSub B
  c : FinSub C
  d : FinSub D
  f' : a.1.toSSet ⟶ b.1
  g' : a.1.toSSet ⟶ c.1
  u' : b.1.toSSet ⟶ d.1
  v' : c.1.toSSet ⟶ d.1
  hf : f' ≫ b.1.ι = a.1.ι ≫ f
  hg : g' ≫ c.1.ι = a.1.ι ≫ g
  hu : u' ≫ d.1.ι = b.1.ι ≫ u
  hv : v' ≫ d.1.ι = c.1.ι ≫ v
  po : IsPushout f' g' u' v'

attribute [reassoc (attr := simp)] SubSq.hf SubSq.hg SubSq.hu SubSq.hv

variable (s : IsPushout f g u v)

instance [Mono f] (t : SubSq s) : Mono t.f' := mono_of_mono_fac t.hf

theorem exists_subSq [Mono f] (a₀ b₀ c₀ d₀) : ∃ t : SubSq s, a₀ ≤ t.a ∧ b₀ ≤ t.b ∧ c₀ ≤ t.c ∧ d₀ ≤ t.d := by
  have sn (n) : IsPushout (f.app n) (g.app n) (u.app n) (v.app n) := s.map ((evaluation _ _).obj n)
  have : Mono v := (NatTrans.mono_iff_mono_app _).2 fun n => Types.pushoutCocone_inr_mono_of_isColimit (sn n).isColimit
  have mem {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) : ∀ᶠ S : FinSub X in atTop, x ∈ S.1.obj _ := by
    filter_upwards [eventually_ge_atTop (ran (SSet.yonedaEquiv.symm x))] with S (h : SSet.Subcomplex.range _ ≤ S.1)
    simpa [SSet.Subcomplex.range_eq_ofSimplex] using h
  have H (x : d₀.1.toSSet.N) : ∀ᶠ y : FinSub B × FinSub C in atTop ×ˢ atTop,
      x.simplex.1 ∈ (y.1.1.image u ⊔ y.2.1.image v).obj _ := by
    obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Types.eq_or_eq_of_isPushout (sn _) x.simplex.1
    · exact ((mem y).prod_inl _).mono fun _ h => .inl ⟨y, h, hy⟩
    · exact ((mem y).prod_inr _).mono fun _ h => .inr ⟨y, h, hy⟩
  obtain ⟨⟨b, c₁⟩, H, hb, ha⟩ := ((eventually_all.2 H).and
    (((eventually_ge_atTop b₀).and (eventually_ge_atTop (ran (a₀.1.ι ≫ f)))).prod_inl _)).exists
  have : Mono (b.1.fromPreimage f) := mono_of_mono_fac (b.1.fromPreimage_ι f)
  let a : FinSub A := ⟨b.1.preimage f, SSet.finite_of_mono (b.1.fromPreimage f)⟩
  have := a.2
  obtain ⟨c, hc, hc₁, g', hg⟩ := ((eventually_ge_atTop c₀).and ((eventually_ge_atTop c₁).and (ev_factor (a.1.ι ≫ g)))).exists
  let d := union (ran (b.1.ι ≫ u)) (ran (c.1.ι ≫ v))
  let v' : c.1.toSSet ⟶ d.1 := SSet.Subcomplex.lift (c.1.ι ≫ v) le_sup_right
  have : Mono v' := mono_of_mono_fac (show v' ≫ d.1.ι = c.1.ι ≫ v from rfl)
  refine ⟨⟨a, b, c, d, b.1.fromPreimage f, g', SSet.Subcomplex.lift (b.1.ι ≫ u) le_sup_left, v', rfl, hg, rfl, rfl,
    isPushout_of ?_ ?_ ?_ ?_⟩, fun n x hx => ha n ⟨⟨x, hx⟩, rfl⟩, hb, hc, ?_⟩
  · rw [← cancel_mono d.1.ι]
    change a.1.ι ≫ f ≫ u = (g' ≫ c.1.ι) ≫ v
    rw [hg, s.w]; rfl
  · rintro n ⟨y, hy⟩ ⟨z, hz⟩ h
    obtain ⟨x, rfl, rfl⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (sn n).isColimit (inj f n) y z).1 (congrArg Subtype.val h)
    exact ⟨⟨x, hy⟩, rfl, Subtype.ext (ConcreteCategory.congr_hom (congr_app hg n) (show a.1.toSSet.obj n from ⟨x, hy⟩) :)⟩
  · rintro n ⟨_, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩
    exacts [.inr ⟨y, rfl⟩, .inl ⟨y, rfl⟩]
  · rintro n ⟨y, hy⟩ ⟨z, hz⟩ hn h
    obtain ⟨k, hk, -⟩ := (sn n).exists_desc (W := Prop) (↾fun z => y = z) (↾fun _ => False) (by
      ext x; exact ⟨by rintro (rfl : y = f.app n x); exact hn ⟨⟨x, hy⟩, rfl⟩, False.elim⟩)
    have hk (z) : k (u.app n z) = (y = z) := ConcreteCategory.congr_hom hk z
    have h : u.app n y = u.app n z := congrArg Subtype.val h
    exact Subtype.ext (show y = z by rw [← hk, ← h, hk])
  · refine (SSet.Subcomplex.le_iff_contains_nonDegenerate d₀.1 d.1).2 fun n x hx => ?_
    obtain ⟨y, hy, e⟩ | ⟨y, hy, e⟩ := H (SSet.N.mk (X := d₀.1.toSSet) ⟨x.1, hx⟩ ((d₀.1.mem_nonDegenerate_iff ⟨x.1, hx⟩).2 x.2))
    exacts [.inl ⟨⟨y, hy⟩, e⟩, .inr ⟨⟨y, hc₁ _ hy⟩, e⟩]

def big : Filter (SubSq s) := comap (fun t => (t.a, t.b, t.c, t.d)) (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop)

instance [Mono f] : (big s).NeBot := by
  exact ((atTop_basis.prod (atTop_basis.prod (atTop_basis.prod atTop_basis))).comap _).neBot_iff.2 fun {x} _ => exists_subSq s x.1 x.2.1 x.2.2.1 x.2.2.2

theorem big_all : Tendsto (fun t => (t.a, t.b, t.c, t.d)) (big s) (atTop ×ˢ atTop ×ˢ atTop ×ˢ atTop) := tendsto_comap
theorem big_a : Tendsto SubSq.a (big s) atTop := (big_all s).fst
theorem big_b : Tendsto SubSq.b (big s) atTop := (big_all s).snd.fst
theorem big_c : Tendsto SubSq.c (big s) atTop := (big_all s).snd.snd.fst
theorem big_d : Tendsto SubSq.d (big s) atTop := (big_all s).snd.snd.snd

theorem cell_induction (P : ∀ (X : SSet.{0}) [X.Finite], Prop) (h₀ : ∀ (X : SSet.{0}) [X.Finite], IsInitial X → P X) (h₁ : ∀ n, P Δ[n])
    (h₂ : ∀ {A B C D : SSet.{0}} [A.Finite] [B.Finite] [C.Finite] [D.Finite] {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f],
      IsPushout f g u v → P A → P B → P C → P D) (X : SSet.{0}) [X.Finite] : P X := by
  classical
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  induction d generalizing X with
  | zero => exact h₀ X (SSet.isInitialOfNotNonempty (by rwa [SSet.notNonempty_iff_hasDimensionLT_zero]))
  | succ d ih =>
  have key (s : Finset (X _⦋d⦌)) : ∃ S : X.Subcomplex, X.skeleton d ≤ S ∧ (∀ x ∈ s, x ∈ S.obj _) ∧ P S := by
    induction s using Finset.induction with
    | empty =>
      refine ⟨_, le_rfl, by simp, ih _ ⟨fun n hn => Set.eq_univ_of_forall fun x => ((X.skeleton d).mem_degenerate_iff x).2 (by_contra fun h => ?_)⟩⟩
      exact absurd ((X.mem_skeleton_obj_iff_of_nonDegenerate ⟨x.1, h⟩ d).1 x.2) (by omega)
    | insert x s _ H =>
      obtain ⟨S, hS, hs, hP⟩ := H
      by_cases hx : x ∈ S.obj _
      · exact ⟨S, hS, by simpa [hx] using hs, hP⟩
      let u := SSet.yonedaEquiv.symm x
      have hu : x ∈ (SSet.Subcomplex.range u).obj _ := by
        rw [SSet.Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]; exact SSet.Subcomplex.mem_ofSimplex_obj x
      refine ⟨S ⊔ .range u, hS.trans le_sup_left, (Finset.forall_mem_insert _ _ _).2 ⟨.inr hu, fun y hy => .inl (hs y hy)⟩, ?_⟩
      refine h₂ (f := (S.preimage u).ι) (g := S.fromPreimage u) (u := SSet.Subcomplex.lift u le_sup_right)
        (v := SSet.Subcomplex.homOfLE le_sup_left) (isPushout_of rfl ?_ ?_ ?_) (ih _ ?_) (h₁ d) hP
      · rintro n y ⟨z, hz⟩ h
        obtain rfl : u.app n y = z := congrArg Subtype.val h
        exact ⟨⟨y, hz⟩, rfl, rfl⟩
      · rintro n ⟨y, h | ⟨y, rfl⟩⟩
        exacts [.inl ⟨⟨y, h⟩, rfl⟩, .inr ⟨y, rfl⟩]
      · rintro ⟨⟨n⟩⟩ y z hn h
        obtain ⟨y : ⦋n⦌ ⟶ ⦋d⦌, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
        obtain ⟨z : ⦋n⦌ ⟶ ⦋d⦌, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
        have hb : ∂Δ[d] ≤ S.preimage u := (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).2 fun m w hw =>
          hS _ (X.mem_skeleton _ (SSet.dim_lt_of_nonDegenerate (∂Δ[d] : SSet.{0}) ⟨⟨w.1, hw⟩, (∂Δ[d].mem_nonDegenerate_iff ⟨w.1, hw⟩).2 w.2⟩ d))
        have : Epi y := SimplexCategory.epi_iff_surjective.2 (by_contra fun hy => hn ⟨⟨SSet.stdSimplex.objEquiv.symm y, hb _ hy⟩, rfl⟩)
        have nd : x ∈ X.nonDegenerate d := fun ⟨m, hm, k, w, e⟩ => hx (e ▸ S.map _ (hS _ (X.mem_skeleton w hm)))
        rw [X.unique_nonDegenerate_map _ y ⟨x, nd⟩ rfl z ⟨x, nd⟩ (congrArg Subtype.val h)]
      · exact SSet.stdSimplex.subcomplex_hasDimensionLT_of_neq_top _ fun h => hx ((S.preimage_eq_top_iff u).1 h _ hu)
  have := Fintype.ofFinite (X _⦋d⦌)
  obtain ⟨S, hS, hs, hP⟩ := key .univ
  obtain rfl : S = ⊤ := (S.eq_top_iff_of_hasDimensionLT (d + 1)).2 fun i hi x _ => by
    obtain h | rfl := (Nat.le_of_lt_succ hi).lt_or_eq
    exacts [hS _ (X.mem_skeleton x h), hs x (by simp)]
  exact h₂ (IsPushout.of_horiz_isIso (f := 𝟙 _) (g := 𝟙 _) (inl := (SSet.Subcomplex.topIso X).hom)
    (inr := (SSet.Subcomplex.topIso X).hom) ⟨rfl⟩) hP hP hP

end ArtinAllFields.ComplexKTheory.Simp
