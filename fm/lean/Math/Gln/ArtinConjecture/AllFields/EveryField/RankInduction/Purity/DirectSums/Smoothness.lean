import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.RankOne
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Summands₂
open Ideal.Quotient (mkₐ eq_zero_iff_mem)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b c k : ℕ} {S : D.K.Lev} {C : Cut n}
  {R B U : Type} [CommRing R] [CommRing B] [Algebra O B] [CommRing U] [Algebra O U] {W : WildPrime D.K → ℕ → Option ℤ}

theorem co_mem {T : Subalgebra O B} {P : Dat D.K n B} {A A'} (h : ∀ r, C.Eqn P A A' r → r ∈ T) (m : ∀ a, A.co a ∈ T) (m' : ∀ a, A'.co a ∈ T) (η : ∀ v i, P.η v i ∈ T) :
    ∀ a, P.co a ∈ T := by
  have c {k} (A : Dat D.K k B) (v) (i : Fin (k + 1)) : (A.Q v).coeff i = A.co (.a v i) := by simp [Dat.Q, Dat.co, coeff_poly, i.2.ne]
  have q {k} {A : Dat D.K k B} (m : ∀ a, A.co a ∈ T) (v i) : (A.Q v).coeff i ∈ T := by
    by_cases l : k < i
    · rw [(mon_Q A v).coeff l]; split_ifs <;> simp
    · rw [c A v ⟨i, by omega⟩]; exact m _
  rintro ((_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · simpa [Dat.co, Par.co] using add_mem (h _ .w) (m (.par .w))
  · obtain ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, i, rfl⟩ := cov₁ C i
    · simpa [Dat.co, Par.co] using add_mem (h _ (.δ v g i)) (m (.par (.δ v g i)))
    · simpa [Dat.co, Par.co] using add_mem (h _ (.δ' v g i)) (m' (.par (.δ v g i)))
  · exact η v i
  · have : (A.Q v * A'.Q v).coeff i ∈ T := by rw [Polynomial.coeff_mul]; exact sum_mem fun _ _ => mul_mem (q m _ _) (q m' _ _)
    simpa [c] using add_mem (h _ (.Q v i)) this

theorem eqn_prod {r} (e : C.Eqn ((uT O D.K n).map (C.in₀ O D.K)) ((uT O D.K _).map (C.in₁ O D.K)) ((uT O D.K _).map (C.in₂ O D.K)) r) :
    r ∈ C.prod (O := O) (F := D.K) ⊥ ⊥ := Ideal.mem_sup_right (Ideal.subset_span e)
theorem prod_mono {I : Ideal (𝕋 O D.K C.k)} {J J'} (l : J ≤ J') : C.prod ⊥ J ≤ C.prod I J' :=
  sup_le_sup_right (sup_le_sup (Ideal.map_mono bot_le) (Ideal.map_mono l)) _

theorem vars_mem (T : Subalgebra O (C.𝕋₃ O D.K)) (h : ∀ r ∈ C.prod (O := O) (F := D.K) ⊥ ⊥, r ∈ T) (m : ∀ r, C.in₁ O D.K r ∈ T) (m' : ∀ r, C.in₂ O D.K r ∈ T)
    (η : ∀ v i, C.in₀ O D.K (Ser.X O (.η v i)) ∈ T) : ∀ a, Ser.X O a ∈ T := by
  have c {k} (f : 𝕋 O D.K k →ₐ[O] C.𝕋₃ O D.K) (a) : ((uT O D.K k).map f).co a = f (Ser.X O a) :=
    (Rep.dat_co_map f.toRingHom _ a).trans (congrArg _ (Rep.dat_co_of _ a))
  rintro (a | a | a)
  · have := co_mem (fun r e => h r (eqn_prod e)) (fun a => by rw [c]; exact m _) (fun a => by rw [c]; exact m' _) η a
    rwa [c, Cut.in₀, Ser.ev_X fun _ => Ser.X_mem _] at this
  · have := m (Ser.X O a); rwa [Cut.in₁, Ser.ev_X fun _ => Ser.X_mem _] at this
  · have := m' (Ser.X O a); rwa [Cut.in₂, Ser.ev_X fun _ => Ser.X_mem _] at this

theorem data₃_sub [IsLocalRing B] [AnalyticLocalRing O B] (I : Ideal B) (f : 𝒰 O D.K n →ₐ[O] B) (g : C.𝕋₃ O D.K →ₐ[O] B) [IsLocalHom g] (t : BlockDiagonalParameter C (pt f).t)
    (h : C.prod ⊥ ⊥ ≤ I.comap g) (e₁ : g.comp (C.in₁ O D.K) = (f.comp (subMap O D.K n C.c C.k)).comp (data O D.K _))
    (e₂ : g.comp (C.in₂ O D.K) = (f.comp (C.other O D.K)).comp (data O D.K _)) (η : ∀ v i, g (C.in₀ O D.K (Ser.X O (.η v i))) = (pt f).η v i) (r) :
    f (C.data₃ O D.K r) - g r ∈ I := by
  obtain ⟨d₀, d₁, d₂⟩ := C.data₃_comp (O := O) (D := D)
  simp only [AlgHom.ext_iff, AlgHom.comp_apply] at d₀ d₁ d₂ e₁ e₂
  have k := (prod_mono bot_le).trans (C.prod_le (I := RingHom.ker f) (Ideal.span_le.2 (Set.image_subset_iff.2 t)))
  refine sub_mem_comm_iff.1 (Ser.sub_mem g (f.comp (C.data₃ O D.K)) (fun a => Ideal.Quotient.eq.1 ?_) r)
  refine vars_mem (AlgHom.equalizer ((mkₐ O I).comp g) ((mkₐ O I).comp (f.comp (C.data₃ O D.K)))) (fun r m => ?_) (fun r => ?_) (fun r => ?_) (fun v i => ?_) a <;>
    simp only [AlgHom.mem_equalizer, AlgHom.comp_apply]
  · rw [show f (C.data₃ O D.K r) = 0 from k m, map_zero]; exact eq_zero_iff_mem.2 (Ideal.mem_comap.1 (h m))
  · rw [e₁, d₁]
  · rw [e₂, d₂]
  · rw [η, d₀, ← dat_co]; rfl

theorem η_rel {v : TamePrime D.K} (h : v.1 ∉ S.primes) (i) : Ser.X O (.η v i) ∈ rel₀ O n S := by
  simp only [rel₀, Ser.cut, Ideal.mem_iInf]; exact fun _ _ _ _ _ _ a => congrFun (a.2 v h) i

variable (b S) in
structure Base (J : Ideal (𝕋 O D.K C.k)) (𝔯 : Ideal (C.𝕋₃ O D.K)) : Prop where
  prod : C.prod ⊥ ⊥ ≤ 𝔯
  zero : fixed O n b S ≤ 𝔯.comap (C.in₀ O D.K)
  one : J ≤ 𝔯.comap (C.in₁ O D.K)
  two : hecke (Cond.all O C.k' {} S) ≤ 𝔯.comap (C.in₂ O D.K)

variable {J : Ideal (𝕋 O D.K C.k)} {𝔯 : Ideal (C.𝕋₃ O D.K)}

theorem base (l : ends₃ O C S ⊔ J.map (C.in₁ O _) ⊔ (fixed O n b S).map (C.in₀ O _) ≤ 𝔯) : Base b S J 𝔯 := by
  simp only [ends₃, sup_le_iff, Ideal.map_le_iff_le_comap] at l
  exact ⟨(prod_mono bot_le).trans l.1.1.1, l.2, l.1.2, Ideal.map_le_iff_le_comap.1 (le_sup_right.trans (le_sup_left.trans l.1.1.1))⟩

variable (h : Base b S J 𝔯) (e : C.k' = 0)
include h
theorem Base.η {v : TamePrime D.K} (m : v.1 ∉ S.primes) (i) : C.in₀ O D.K (Ser.X O (.η v i)) ∈ 𝔯 := h.zero (Ideal.mem_sup_left (Ideal.mem_sup_left (η_rel m i)))
include e

theorem Base.noeth (ne : 𝔯 ≠ ⊤) (N : IsNoetherianRing (𝕋 O D.K C.k ⧸ J)) : IsNoetherianRing (C.𝕋₃ O D.K ⧸ 𝔯) := by
  have o {k} (e : k = 0) (ne : hecke (Cond.all O k {} S) ≠ ⊤) : IsNoetherianRing (𝕋 O D.K k ⧸ hecke (Cond.all O k {} S)) := by
    subst e; exact noeth_one fun t => ne (by rw [t]; exact Ideal.comap_top)
  obtain ⟨s, a, a', m⟩ := ((eventually_forall_map_mem_few ne h.one N).and ((eventually_forall_map_mem_few ne h.two (o e (ne_top_of_le_ne_top (Ideal.comap_ne_top _ ne) h.two))).and
    ((S.primes.subtype (¬ Wild ·)).eventually_all.2 fun v _ => Filter.eventually_all.2 fun i => eventually_mem_few (I := 𝔯) (C.in₀ O D.K (Ser.X O (.η v i)))))).exists
  have z {r} (m : r ∈ 𝔯) : r ∈ subvariableSeries 𝔯 s := mem_rng.2 ⟨0, by rw [map_zero]; exact 𝔯.sub_mem 𝔯.zero_mem m⟩
  refine isNoetherianRing_quotient_of_mem_few ne (vars_mem (subvariableSeries 𝔯 s) (fun r m => z (h.prod m)) a a' fun v i => ?_)
  by_cases w : v.1 ∈ S.primes
  exacts [m v (Finset.mem_subtype.2 w) i, z (h.η w i)]

theorem Base.lift [IsCNL B] [Res O B] [IsCNL U] [Res O U] {ε : B →ₐ[O] U} (s : Function.Surjective ε) {x : 𝒰 O D.K n →ₐ[O] U} (kx : sums O C b S ≤ RingHom.ker x)
    {g : C.𝕋₃ O D.K →ₐ[O] B} (kg : 𝔯 ≤ RingHom.ker g) (c : ε.comp g = x.comp (C.data₃ O D.K)) {y₁ : 𝒰 O D.K C.k →ₐ[O] B}
    (k₁ : (part D b C.c).all O _ S ≤ RingHom.ker y₁) (e₁ : ε.comp y₁ = x.comp (subMap O D.K n C.c C.k)) (c₁ : y₁.comp (data O D.K _) = g.comp (C.in₁ O D.K)) :
    ∃ y : 𝒰 O D.K n →ₐ[O] B, sums O C b S ≤ RingHom.ker y ∧ ε.comp y = x ∧ y.comp (subMap O D.K n C.c C.k) = y₁ ∧ y.comp (C.data₃ O D.K) = g := by
  obtain ⟨d₀, -, d₂⟩ := C.data₃_comp (O := O) (D := D)
  obtain ⟨y₂, k₂, e₂, c₂⟩ := lift_one e s (good (sums_part kx (half₂ C))).sheet (g.comp (C.in₂ O D.K)) (fun _ m => kg (h.two m))
    (by rw [← AlgHom.comp_assoc, c, AlgHom.comp_assoc, d₂, ← AlgHom.comp_assoc, other_eq (sums_good kx).w])
  have Z {r} (q : C.Eqn ((uT O D.K n).map (g.comp (C.in₀ O D.K))) (pt y₁).dat (pt y₂).dat r) : r = 0 := by
    have mp {k} (f : 𝕋 O D.K k →ₐ[O] C.𝕋₃ O D.K) : (uT O D.K k).map (g.comp f) = ((uT O D.K k).map f).map g.toRingHom := rfl
    rw [pt_dat, pt_dat, c₁, c₂, mp, mp, mp] at q
    obtain ⟨r, q', rfl⟩ := eqn_lift C _ q
    exact kg (h.prod (eqn_prod q'))
  have G : Good O S (part D b C.c').wt (pt y₂) := { good k₂ with
    wt := fun v a i w W I => by
      have := kg (h.zero (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨v, a, sh C.c' i, w, by rwa [sh_val (cut_le' C)], I, rfl⟩))))
      rw [RingHom.mem_ker, map_sub, map_sub, FlaggedLoci.map_epow, FlaggedLoci.map_epow] at this
      exact sub_eq_zero.2 ((sub_eq_zero.1 (Z (.δ' v a i))).symm.trans (sub_eq_zero.1 this)) }
  obtain ⟨y, k, o, s₁, s₂, η⟩ := lift_sum ε kx k₁ G.ker e₁ e₂ (fun v i => g (C.in₀ O D.K (Ser.X O (.η v i))))
    (fun v i => (AlgHom.congr_fun c _).trans ((congrArg x (AlgHom.congr_fun d₀ _)).trans (dat_co x (.η v i)).symm))
    (fun v m => funext fun i => kg (h.η m i)) (fun v i => (Z (.η v i) :)) fun v i => (Z (.η' v i) :)
  exact ⟨y, k, o, s₁, AlgHom.ext fun r => sub_eq_zero.1 (data₃_sub ⊥ y g (sums_isSum k).t (h.prod.trans kg) (by rw [s₁, c₁])
    (by rw [other_eq (sums_good k).w, s₂, c₂]) (fun _ _ => by rw [η]) r)⟩

theorem Base.smooth {𝔮 : Ideal (𝒰 O D.K n)} (q : 𝔮.IsPrime) (l : sums O C b S ≤ 𝔮) (l' : 𝔯 ≤ 𝔮.comap (C.data₃ O D.K)) {Y} (hY : (part D b C.c).all O _ S ≤ Y)
    (H : SmoothAt (data O D.K C.k) J Y (summand 𝔮 C.c C.k)) :
    SmoothAt (C.data₃ O D.K) 𝔯 (sums O C b S ⊔ (Y.map (subMap O D.K n C.c C.k) ⊔ 𝔯.map (C.data₃ O D.K))) 𝔮 := by
  have ne := ne_top_of_le_ne_top (Ideal.comap_ne_top _ q.ne_top) l'
  have := H.cnl
  have := h.noeth e ne inferInstance
  have m := sup_le l (sup_le (Ideal.map_le_iff_le_comap.2 H.mem) (Ideal.map_le_iff_le_comap.2 l'))
  refine smooth_of_lift (Ser.isCompleteNoetherianLocal_series_quotient ne) (isCNL_quotient_of_all_le (𝔠 := RankInduction₂.blk D b) (S := S) (le_sup_of_le_left le_sup_left) (ne_top_of_le_ne_top q.ne_top m)) q m
    (Ideal.map_le_iff_le_comap.1 (le_sup_of_le_right le_sup_right)) ?_
  intro U V _ _ _ _ _ _ φ E x g ne kx kg c
  simp only [sup_le_iff, Ideal.map_le_iff_le_comap] at kx ⊢
  obtain ⟨u, nu, E', θ, t, y₁, k₁, e₁, c₁⟩ := E.lift H (x.comp (subMap O D.K n C.c C.k)) kx.2.1 (g.comp (C.in₁ O D.K)) (fun _ m => kg (h.one m))
    (by rw [← AlgHom.comp_assoc, c, AlgHom.comp_assoc, C.data₃_comp.2.1, ← AlgHom.comp_assoc])
  obtain ⟨y, k, o, rfl, d⟩ := h.lift e E'.sur kx.1 (ker_comp kg θ) (t.over c) (hY.trans k₁) e₁ c₁
  exact ⟨_, ne _ nu, E', θ, t, y, ⟨k, k₁, fun r m => (AlgHom.congr_fun d r).trans (ker_comp kg θ m)⟩, o, d⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
