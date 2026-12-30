import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.C
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

section General
variable {p : ℕ} {O : Type} [CommRing O] [IsScal p O]
include p

theorem closed_of_noetherian {σ : Type} {I : Ideal (Ser O σ)} [IsNoetherianRing (Ser O σ ⧸ I)] : Closed I := by
  intro f hf
  by_cases hI : I = ⊤
  · rw [hI]; exact Submodule.mem_top
  have : IsCNL (Ser O σ ⧸ I) := Ser.isCompleteNoetherianLocal_series_quotient hI
  have l : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mkₐ O I) := ⟨fun x u => l.1 x u⟩
  have := hf (Ser O σ ⧸ I) (Ideal.Quotient.mkₐ O I) (fun x hx => RingHom.mem_ker.2 (by rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 hx))
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

theorem noeth_of_gens {τ s : Type} [Finite s] (J : Ideal (Ser O τ)) (ι : Ser O s →ₐ[O] Ser O τ)
    (h : ∀ a : τ, ∃ r, Ser.X O a - ι r ∈ J) : IsNoetherianRing (Ser O τ ⧸ J) := by
  have : IsCNL (Ser O s) := Rep.isCompleteNoetherianLocal_series_of_finite (p := p)
  refine isNoetherianRing_of_surjective (Ser O s) _ ((Ideal.Quotient.mkₐ O J).comp ι).toRingHom ?_
  by_cases hJ : J = ⊤
  · intro y
    refine ⟨0, ?_⟩
    have : Subsingleton (Ser O τ ⧸ J) := Ideal.Quotient.subsingleton_iff.2 hJ
    exact Subsingleton.elim _ _
  choose r hr using h
  have mem : ∀ a, r a ∈ maximalIdeal (Ser O s) := fun a u => by
    have m := (maximalIdeal (Ser O τ)).sub_mem (Ser.X_mem (O := O) a) (le_maximalIdeal hJ (hr a))
    rw [sub_sub_cancel] at m
    exact m (u.map ι)
  obtain ⟨ρ, hρ⟩ := AnalyticLocalRing.ex (O := O) (B := Ser O s) r mem
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨ρ x, ?_⟩
  have key := Ser.sub_mem (O := O) (ι.comp ρ) (AlgHom.id O (Ser O τ)) (I := J) (fun a => by
    rw [AlgHom.comp_apply, hρ, AlgHom.id_apply, ← neg_sub]; exact J.neg_mem (hr a)) x
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq.2 (by simpa using key)

theorem exists_gens {σ : Type} (I : Ideal (Ser O σ)) [IsCNL (Ser O σ ⧸ I)] :
    ∃ (s : Finset σ) (ι : Ser O s →ₐ[O] Ser O σ), (∀ i, ι (Ser.X O i) = Ser.X O i.1) ∧ ∀ x, ∃ r, x - ι r ∈ I := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (maximalIdeal (Ser O σ ⧸ I)) : (maximalIdeal (Ser O σ ⧸ I)).FG)
  choose l hl using (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk I))
  obtain ⟨s, e⟩ := (T.eventually_all.2 fun y _ => SerAux.inc_res (l y)).exists
  have : IsCNL (Ser O s) := Rep.isCompleteNoetherianLocal_series_of_finite (p := p)
  obtain ⟨ι, hι⟩ := AnalyticLocalRing.ex (O := O) (B := Ser O σ) (fun i : s => Ser.X O i.1) fun _ => Ser.X_mem _
  obtain ⟨eq, heq⟩ := Ser.exists_equiv (O := O) (σ := s)
  have hinc : ι = (SerAux.inc O s).comp eq.toAlgHom := Ser.hom_ext _ _ fun i => by
    rw [hι]; simp [heq, SerAux.inc_X]
  have img : ∀ y ∈ T, ∃ r, ι r = l y := fun y hy => ⟨eq.symm (SerAux.res O s (l y)), by rw [hinc]; simp [e y hy]⟩
  have lq : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mkₐ O I) := ⟨fun x u => lq.1 x u⟩
  set φ := (Ideal.Quotient.mkₐ O I).comp ι with hφ
  have lφ : IsLocalHom φ := Rep.local_comp _ _
  have lφ' : IsLocalHom φ.toRingHom := ⟨lφ.1⟩
  have hJ : (maximalIdeal (Ser O s)).map φ.toRingHom = maximalIdeal (Ser O σ ⧸ I) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit φ.toRingHom x hx) ?_
    rw [← hT]
    refine Submodule.span_le.2 fun y hy => ?_
    obtain ⟨r, hr⟩ := img y hy
    have hy' : y ∈ maximalIdeal (Ser O σ ⧸ I) := hT ▸ Submodule.subset_span hy
    have φr : φ.toRingHom r = y := by
      show Ideal.Quotient.mk I (ι r) = y
      rw [hr, hl]
    rw [← φr]
    exact Ideal.mem_map_of_mem _ fun u => hy' (φr ▸ u.map φ.toRingHom)
  have : IsHausdorff ((maximalIdeal (Ser O s)).map φ.toRingHom) (Ser O σ ⧸ I) := hJ ▸ inferInstance
  have su : Function.Surjective φ.toRingHom := by
    refine surjective_of_mk_map_comp_surjective (I := maximalIdeal (Ser O s)) φ.toRingHom (fun y => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨algebraMap O _ (Ser.const O x), ?_⟩
    rw [RingHom.comp_apply]
    refine Ideal.Quotient.eq.2 ?_
    rw [hJ]
    have m : Ideal.Quotient.mk I (x - algebraMap O _ (Ser.const O x)) ∈ maximalIdeal (Ser O σ ⧸ I) :=
      map_nonunit _ _ (Ser.sub_const_mem_max x)
    have c : φ.toRingHom (algebraMap O _ (Ser.const O x)) = Ideal.Quotient.mk I (algebraMap O _ (Ser.const O x)) := by
      show Ideal.Quotient.mk I (ι _) = _
      rw [ι.commutes]
    rw [c, ← map_sub, ← neg_sub, map_neg]
    exact neg_mem m
  refine ⟨s, ι, fun i => hι i, fun x => ?_⟩
  obtain ⟨r, hr⟩ := su (Ideal.Quotient.mk I x)
  exact ⟨r, Ideal.Quotient.eq.1 (hr.symm.trans rfl)⟩

omit p
end General

section Blocks
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (k : ℕ) {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R')

theorem sh_val (c : ℕ) (i : Fin (k + 1)) (h : c + i < k + k + 1 + 1) : (sh (n := k + k + 1) c i).val = c + i := by
  simp [sh, Nat.mod_eq_of_lt h]

theorem sh_ne (i l : Fin (k + 1)) : sh (n := k + k + 1) 0 i ≠ sh (k + 1) l := fun h => by
  have := congrArg Fin.val h
  rw [sh_val k 0 i (by omega), sh_val k (k + 1) l (by omega)] at this
  omega

theorem sh_inj (c : ℕ) (hc : c + k < k + k + 1 + 1) (i l : Fin (k + 1)) : sh (n := k + k + 1) c i = sh c l ↔ i = l := by
  refine ⟨fun h => Fin.ext ?_, fun h => h ▸ rfl⟩
  have := congrArg Fin.val h
  rw [sh_val k c i (by omega), sh_val k c l (by omega)] at this
  omega

theorem hat_map (v : WildPrime D.K) (y : Mat (k + k + 1) R) : hat k v (y.map g) = (hat k v y).map g := by
  unfold hat; split_ifs <;> simp [Matrix.transpose_map]

theorem hat_one (v : WildPrime D.K) : hat k v (1 : Mat (k + k + 1) R) = 1 := by
  unfold hat; split_ifs <;> simp

theorem upperLeftBlock_map_eq (v : WildPrime D.K) (y : Mat (k + k + 1) R) : upperLeftBlock₃ k v (y.map g) = (upperLeftBlock₃ k v y).map g := by
  ext; simp [upperLeftBlock₃, hat_map]
theorem upperRightBlock_map_eq (v : WildPrime D.K) (y : Mat (k + k + 1) R) : upperRightBlock₆ k v (y.map g) = (upperRightBlock₆ k v y).map g := by
  ext; simp [upperRightBlock₆, hat_map]
theorem blkV'_map (v : WildPrime D.K) (y : Mat (k + k + 1) R) : lowerRightBlock₃ k v (y.map g) = (lowerRightBlock₃ k v y).map g := by
  ext; simp [lowerRightBlock₃, hat_map]

theorem upperLeftBlock_one₅ (v : WildPrime D.K) : upperLeftBlock₃ k v (1 : Mat (k + k + 1) R) = 1 := by
  ext i l; simp [upperLeftBlock₃, hat_one, Matrix.one_apply, sh_inj k 0 (by omega)]
theorem blkV'_one (v : WildPrime D.K) : lowerRightBlock₃ k v (1 : Mat (k + k + 1) R) = 1 := by
  ext i l; simp [lowerRightBlock₃, hat_one, Matrix.one_apply, sh_inj k (k + 1) (by omega)]
theorem upperRightBlock_one₃ (v : WildPrime D.K) : upperRightBlock₆ k v (1 : Mat (k + k + 1) R) = 0 := by
  ext i l; simp [upperRightBlock₆, hat_one, sh_ne]

theorem sgn_map (v : WildPrime D.K) : g (sgn v) = sgn (R := R') v := by
  unfold sgn; split_ifs <;> simp

theorem tilde_map (V b : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (s : R) :
    (tilde k V b s).map g = tilde k (V.map g) (b.map g) (g s) := by
  ext (i | i) (l | l) <;> simp [tilde]

theorem c_y_map (P : Sol D.K (k + k + 1) R) (v : WildPrime D.K) (x : Dec v.1) : ((P.map g).c v x).y = (P.c v x).y.map g := rfl

theorem c_y_zero (v : WildPrime D.K) (x : Dec v.1) : ((Sol.of fun _ : SCo D.K (k + k + 1) => (0 : R)).c v x).y = 1 := by
  simp [Sol.of, Loc.of, Rep.of_zero]

end Blocks

section Points
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (k : ℕ) {R R' : Type} [CommRing R] [CommRing R']

theorem WPt.map' (g : R →+* R') [IsLocalRing R] [IsLocalRing R'] [IsLocalHom g] {S : D.K.Lev}
    {P : Sol D.K (k + k + 1) R} {β τ : R} {bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (h : WPt k S P β τ bb) : WPt k S (P.map g) (g β) (g τ) fun v x => (bb v x).map g where
  sol := Rep.sol_map g h.sol
  X v x := by
    rw [c_y_map, upperRightBlock_map_eq, h.X]; ext; simp
  V v x := by
    rw [c_y_map, blkV'_map, upperLeftBlock_map_eq, h.V]; ext; simp [sgn_map]
  tri v x i l hil := by simp [h.tri v x i l hil]
  mul v x y := by
    have e : (sgn v.1 : R') * g τ = g (sgn v.1 * τ) := by rw [map_mul, sgn_map]
    rw [c_y_map, c_y_map, c_y_map, upperLeftBlock_map_eq, upperLeftBlock_map_eq, upperLeftBlock_map_eq, e, ← tilde_map, ← tilde_map, ← tilde_map, h.mul]
    split_ifs <;> simp [Matrix.map_mul]
  cont v i l := (h.cont v i l).localHom g

theorem WPt.sep {ι : Type 1} {C : ι → Type} [∀ i, CommRing (C i)] {f : ∀ i, R →+* C i} (s : Rep.Sep f) {S : D.K.Lev}
    {P : Sol D.K (k + k + 1) R} {β τ : R} {bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (h : ∀ i, WPt k S (P.map (f i)) (f i β) (f i τ) fun v x => (bb v x).map (f i)) : WPt k S P β τ bb where
  sol := s.sol fun i => (h i).sol
  X v x := Matrix.ext fun a b => s.eq fun i => by
    have := congrFun₂ ((h i).X v x) a b
    rw [c_y_map, upperRightBlock_map_eq] at this
    simpa using this
  V v x := Matrix.ext fun a b => s.eq fun i => by
    have := congrFun₂ ((h i).V v x) a b
    rw [c_y_map, blkV'_map, upperLeftBlock_map_eq] at this
    simpa [sgn_map] using this
  tri v x a b hab := s.eq fun i => by simpa using (h i).tri v x a b hab
  mul v x y := Matrix.ext fun a b => s.eq fun i => by
    have := congrFun₂ ((h i).mul v x y) a b
    have e : (sgn v.1 : C i) * f i τ = f i (sgn v.1 * τ) := by rw [map_mul, sgn_map]
    rw [c_y_map, c_y_map, c_y_map, upperLeftBlock_map_eq, upperLeftBlock_map_eq, upperLeftBlock_map_eq, e, ← tilde_map, ← tilde_map, ← tilde_map] at this
    split_ifs at this ⊢ <;> (rw [← Matrix.map_mul] at this; exact this)
  cont v a b := s.cont fun i => (h i).cont v a b

def wpt (S : D.K.Lev) {B : Type} [CommRing B] (a : WCo D k → B) : Prop :=
  WPt k S (Sol.of fun s => a (.inl s)) (a (.inr .beta)) (a (.inr .tau)) fun v x => .of fun i l => a (.inr (.b v x i l))

theorem locusPoint_comp (S : D.K.Lev) (a : WCo D k → R) (g : R →+* R') :
    wpt k S (g ∘ a) ↔ WPt k S ((Sol.of fun s => a (.inl s)).map g) (g (a (.inr .beta))) (g (a (.inr .tau)))
      fun v x => (Matrix.of fun i l => a (.inr (.b v x i l))).map g := by
  unfold wpt; rw [Rep.sol_map_of]; rfl

theorem locusPoint_zero (S : D.K.Lev) : wpt k S fun _ : WCo D k => (0 : R) := by
  refine ⟨Rep.sol_zero, fun v x => ?_, fun v x => ?_, fun _ _ _ _ _ => rfl, fun v x y => ?_, fun v i l => IsCont.const _⟩
  · rw [c_y_zero, upperRightBlock_one₃]; ext; simp
  · rw [c_y_zero, upperLeftBlock_one₅, blkV'_one]; ext; simp
  · simp only [c_y_zero, upperLeftBlock_one₅]
    have e : (Matrix.of fun _ _ => (0 : R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R) = 0 := rfl
    simp [e, tilde]

end Points

section Problem
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} (k : ℕ)

def wPhi (S : D.K.Lev) : ∀ (B : Type) [CommRing B] [Algebra O B], (Ser O (WCo D k) →ₐ[O] B) → Prop :=
  fun _ _ _ f => wpt k S fun i => f (Ser.X O i)

omit [IsScal p O] in
theorem wCore_eq (S : D.K.Lev) : wCore O k S = Rep.ideal (wPhi (O := O) k S) := rfl

omit [IsScal p O] in
theorem wProblem (S : D.K.Lev) : Rep.IsProblem p (wPhi (O := O) k S) where
  map {B C} _ _ _ _ _ _ f g l h := by
    have := l
    exact (locusPoint_comp k S (fun i => f (Ser.X O i)) g.toRingHom).2 (WPt.map' k g.toRingHom h)
  sep {B} _ _ ι C _ _ f g s h := WPt.sep k s fun i => (locusPoint_comp k S (fun j => f (Ser.X O j)) (g i).toRingHom).1 (h i)
  triv {B} _ _ f _ z := by
    show wpt k S fun i => f (Ser.X O i)
    simp only [z]
    exact locusPoint_zero k S
  rigid := by
    obtain ⟨A, r⟩ := Rep.rigid_sol (k + k + 1) D.K S
    choose gs _ hgs using fun v : DistinguishedWildPrimes D => Rep.gens_dec (p := p) v.1.1
    have ev : ∀ c : WCo D k, ∀ᶠ s : Finset (WCo D k) in Filter.atTop, c ∈ s := fun c =>
      (Filter.eventually_ge_atTop {c}).mono fun _ h => Finset.singleton_subset_iff.1 h
    obtain ⟨C, hA, hβ, hτ, hb⟩ : ∃ C : Finset (WCo D k), (∀ a : A, (.inl a.1 : WCo D k) ∈ C) ∧ (.inr .beta : WCo D k) ∈ C ∧
        (.inr .tau : WCo D k) ∈ C ∧ ∀ (v : DistinguishedWildPrimes D) (x : gs v) (i l : Fin (k + 1)), (.inr (.b v x i l) : WCo D k) ∈ C :=
      Filter.Eventually.exists (f := Filter.atTop)
        (by simp only [Filter.eventually_and, Filter.eventually_all, ev, implies_true, and_self])
    refine ⟨C, fun B _ _ _ f ch nil m hf z => ?_⟩
    have hsol : ∀ c, f (Ser.X O (.inl c)) = 0 := fun c => by
      have := r B (Sol.of fun s => f (Ser.X O (.inl s))) ch nil (fun c => by simp only [Rep.sol_co_of]; exact m _) hf.sol
        (fun c hc => by simp only [Rep.sol_co_of]; exact z _ (hA ⟨c, hc⟩)) c
      simpa only [Rep.sol_co_of] using this
    have hs0 : (fun s => f (Ser.X O (.inl s))) = fun _ : SCo D.K (k + k + 1) => (0 : B) := funext hsol
    have hτ0 : f (Ser.X O (.inr .tau)) = 0 := z _ hτ
    have hone : ∀ (v : DistinguishedWildPrimes D) (x : Dec v.1.1),
        upperLeftBlock₃ k v.1 ((Sol.of fun s => f (Ser.X O (.inl s))).c v.1 x).y = 1 := fun v x => by
      rw [hs0, c_y_zero, upperLeftBlock_one₅]
    rintro (c | (_ | _ | ⟨v, x, i, l⟩))
    · exact hsol c
    · exact z _ hβ
    · exact hτ0
    · refine Rep.Gens.add ch nil (hgs v) (u := fun x => f (Ser.X O (.inr (.b v x i l)))) (hf.cont v i l)
        (fun x hx => z _ (hb v ⟨x, hx⟩ i l)) (fun x y => ?_) x
      have := congrFun₂ (hf.mul v x y) (.inl i) (.inr l)
      simp only [hone, hτ0, mul_zero, zero_smul, add_zero, tilde] at this
      split_ifs at this <;> simp [Matrix.fromBlocks_multiply] at this <;> linear_combination this

theorem isCNL_quotient_locusIdeal (S : D.K.Lev) : IsCNL (Ser O (WCo D k) ⧸ wCore O k S) := by
  rw [wCore_eq]; exact (wProblem k S).universal.1

theorem incl_X' {σ : Type} (i : σ) : incl O σ (Ser.X O i) = Ser.X O (some i) :=
  val_injective O (Option σ) (by rw [val_incl, val_X, val_X]; exact MvPowerSeries.rename_X _ _)

theorem closed_of_le (S : D.K.Lev) {J : Ideal (Ser O (Option (WCo D k)))}
    (hJ : (wCore O k S).map (incl O (WCo D k)) ≤ J) : Closed J := by
  have := isCNL_quotient_locusIdeal (O := O) k S
  obtain ⟨s, ι, hιX, hι⟩ := exists_gens (p := p) (wCore O k S)
  have hX : ∀ o : Option s, (Option.elim o (Ser.X O none) fun i => Ser.X O (some i.1) : Ser O (Option (WCo D k))) ∈
      maximalIdeal _ := by
    rintro (_ | i) <;> exact Ser.X_mem _
  let ι' : Ser O (Option s) →ₐ[O] Ser O (Option (WCo D k)) := Ser.ev O fun o => Option.elim o (Ser.X O none) fun i => Ser.X O (some i.1)
  have e : ι'.comp (incl O s) = (incl O (WCo D k)).comp ι := Ser.hom_ext _ _ fun i => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_X', Ser.ev_X hX, hιX, incl_X']; rfl
  have : IsNoetherianRing (Ser O (Option (WCo D k)) ⧸ J) := noeth_of_gens (p := p) J ι' fun
    | none => ⟨Ser.X O none, by rw [Ser.ev_X hX]; simp⟩
    | some c => by
        obtain ⟨r, hr⟩ := hι (Ser.X O c)
        refine ⟨incl O s r, ?_⟩
        have : ι' (incl O s r) = incl O (WCo D k) (ι r) := AlgHom.congr_fun e r
        rw [this, ← incl_X', ← map_sub]
        exact hJ (Ideal.mem_map_of_mem _ hr)
  exact closed_of_noetherian

end Problem

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

theorem wClosed_holds : WClosedHead O D k := by
  intro S b _
  have h₂ (b₀ : ℕ) : (wCore O k S).map (incl O (WCo D k)) ≤ J₂ O k S b₀ :=
    (Ideal.map_mono (le_sup_left : wCore O k S ≤ wAll O k S b₀)).trans le_sup_left
  have h₃ (b₀ : ℕ) (σ : ℤ) (e : ℕ) : (wCore O k S).map (incl O (WCo D k)) ≤ J₃ O k S b₀ σ e :=
    (Ideal.map_mono (le_sup_left : wCore O k S ≤ wAll O k S b₀)).trans le_sup_left
  exact ⟨closed_of_le k S (h₂ _), closed_of_le k S (h₂ _),
    fun e => ⟨closed_of_le k S (h₃ _ _ _), closed_of_le k S (h₃ _ _ _)⟩⟩

end ArtinAllFieldsProofs.TwoFlagLocus.C
