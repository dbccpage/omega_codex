import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.StrictConditions

open Matrix

namespace ArtinSoluble.Selmer

variable {p : ℕ} {A R ι σ m n M : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype n] [AddCommGroup M] [Module R M]

theorem det_mul_fitt_le (B : Matrix σ σ R) (c : σ → M) (h : mvec B c = 0) :
    Ideal.span {B.det} * fitt R (M ⧸ Submodule.span R (Set.range c)) ≤ fitt R M := by
  rw [fitt, Ideal.span_mul_span, Ideal.span_le, Set.singleton_mul]
  rintro _ ⟨_, ⟨k, x, D, hx, hD, rfl⟩, rfl⟩
  obtain ⟨x, rfl⟩ := (Submodule.mkQ_surjective _).comp_left x
  choose N hN using fun i => (Submodule.mem_span_range_iff_exists_fun R).1
    ((Submodule.Quotient.mk_eq_zero _).1 ((map_matVec (Submodule.mkQ _) D x i).trans (hD i)))
  have := det_mem_fitt (R := R) (x := Sum.elim x c) (by
    rwa [Set.Sum.elim_range, Submodule.span_union, sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span,
      ← Set.range_comp]) (fromBlocks D (-of N) 0 B) (by
    rintro (i | i)
    · simp [hN, mvec]
    · simpa [mvec] using congrFun h i)
  rwa [det_fromBlocks_zero₂₁, mul_comm] at this

abbrev extMat (D : Matrix m n R) (f : σ → Matrix ι n R) (F : σ → Matrix ι ι R) : Matrix (m ⊕ ι × σ) (n ⊕ ι × σ) R :=
  fromBlocks D 0 (of fun i => f i.2 i.1) (blockDiagonal fun i => 1 - F i)

theorem euler_mvec_blockDiagonal_one_sub (F : σ → Matrix ι ι R) (x : ι × σ → M) (a : ι) (i : σ) :
    mvec (blockDiagonal fun i => 1 - F i) x (a, i) = x (a, i) - mvec (F i) (fun a => x (a, i)) a := by
  simp [mvec, Fintype.sum_prod_type, blockDiagonal_apply, sub_smul, Matrix.one_apply]

theorem mvec_extMat_eq_zero_iff (D : Matrix m n R) (f : σ → Matrix ι n R) (F : σ → Matrix ι ι R) (x : n ⊕ ι × σ → M) :
    mvec (extMat D f F) x = 0 ↔ mvec D (x ∘ .inl) = 0 ∧
      ∀ i, mvec (f i) (x ∘ .inl) = mvec (F i) (fun a => x (.inr (a, i))) - fun a => x (.inr (a, i)) := by
  simp only [funext_iff, Sum.forall, Prod.forall]
  refine and_congr (by simp [mvec]) (forall_comm.trans (forall₂_congr fun i a => ?_))
  rw [show mvec (extMat D f F) x (.inr (a, i)) = mvec (f i) (x ∘ .inl) a +
    mvec (blockDiagonal fun i => 1 - F i) (x ∘ .inr) (a, i) from Fintype.sum_sum_type _, euler_mvec_blockDiagonal_one_sub, Pi.zero_apply,
    add_eq_zero_iff_eq_neg, neg_sub]
  rfl

variable {K : LimitField p} {S T Z Z' : Set (Place p)} {ρ : MatRep K.toSubgroup ι R} {v : σ → Place p}
  {φ : σ → K.toSubgroup}

omit [Fintype σ] [DecidableEq σ] in
theorem mem_iff_of_reps (hv : IsReps K Z v) (hZ : IsStable K Z) (w : Place p) :
    w ∈ Z ↔ ∃ i, ∃ g : K.toSubgroup, g • v i = w :=
  ⟨fun h => (hv.surj w h).imp fun _ ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩, fun ⟨i, g, e⟩ => e ▸ hZ g g.2 _ (hv.mem i)⟩

theorem stable_diff {K : Subgroup (𝔾 p)} (hT : IsStable K T) (hS : IsStable K S) : IsStable K (T \ S) :=
  fun g hg w hw => ⟨hT g hg w hw.1, mt (hS.smul_mem_iff hg).1 hw.2⟩

variable [IsNoetherianRing A]

theorem presents_level (hS : IsStable K S) (hT : IsStable K T) (hZ : IsStable K Z) (hZS : Z ⊆ S) (hST : S ⊆ T)
    (hne : Z.Nonempty) (hρ : ρ.IsRep A S) (hv : IsReps K (T \ S) v) (hφ : ∀ i, (v i).IsFrob K (φ i))
    {D : Matrix m n R} {u} (P : Presents (ρ.H1 A S Z) D u) :
    ∃ N u', Presents (ρ.H1 A T (Z ∪ T \ S)) (fromBlocks D 0 N (blockDiagonal fun i => 1 - ρ (φ i))) u' ∧
      ∀ t ∈ Z ×ˢ Z, u' t = fromCols (u t) 0 := by
  classical
  obtain ⟨z, hz⟩ := hne
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ g g.2
  let D' := extMat D (fun i => u (z, φ i • z)) fun i => ρ (φ i)
  have key : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M], ∃ X,
      Set.BijOn (fun b : _ → ι → M => ((Z ×ˢ Z).indicator b, fun i => b (v i, z))) (ρ.H1 A T (Z ∪ T \ S) M) X ∧
      Set.BijOn (fun x : n ⊕ ι × σ → M => (fun t => mvec (u t) (x ∘ .inl), fun i a => x (.inr (a, i))))
        {x | mvec D' x = 0} X := by
    intro M _ _ _ _
    refine ⟨_, SymbolUnion.bijOn (hρ.mono hST).cobd sZ hz
      (fun w => or_congr_right (mem_iff_of_reps hv (stable_diff hT hS) w)) (fun i h => (hv.mem i).2 (hZS h))
      fun i j g => hv.inj i j g g.2, fun x hx => ?_, fun x hx y hy e => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := (mvec_extMat_eq_zero_iff _ _ _ _).1 hx
      have hb : IsSymbol _ _ _ _ _ := (P M).mapsTo h1
      refine ⟨hb.anti (inertiaOff_anti hST), fun i g hg => sub_eq_zero.1 ?_⟩
      have k : IsContCocycle _ _ _ _ := (ρ.Z1 A S M).sub_mem (hb.cocycle sZ hz) (hρ.cobd fun a => x (.inr (a, i)))
      exact (Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective (x := g)).1 <|
        (hφ i).D_le (isClosed_map_subtype (H := k.zeros) k.cont.isClosed_zero)
        (fun y hy => ⟨⟨y, hy.2⟩, k.unr _ ⟨v i, (hv.mem i).2, hy.1⟩, rfl⟩) ⟨φ i, sub_eq_zero.2 (h2 i), rfl⟩ ⟨hg, g.2⟩
    · ext (j | j)
      · exact congrFun ((P M).injOn ((mvec_extMat_eq_zero_iff _ _ _ _).1 hx).1 ((mvec_extMat_eq_zero_iff _ _ _ _).1 hy).1 (congrArg Prod.fst e)) j
      · exact congrArg (fun y => y.2 j.2 j.1) e
    · rintro ⟨b, a⟩ ⟨hb, ha⟩
      dsimp only at hb ha
      have : b ∈ ρ.H1 A S Z M := by
        refine ⟨hb.zero, hb.add, hb.equiv, fun z' hz' g hg => ?_, hb.cont⟩
        have h1 := hρ.unr g hg
        obtain ⟨w, hw, hg⟩ := hg
        by_cases hwT : w ∈ T
        swap; exact hb.unr z' hz' g ⟨w, hwT, hg⟩
        obtain ⟨i, k, hk, rfl⟩ := hv.surj w ⟨hwT, hw⟩
        have := (hb.cocycle sZ hz).trivial_smul (ha i) ⟨k, hk⟩ g (Place.I_le_D _ hg)
        rw [hb.cocycle_eq sZ hz hz' g] at this
        rw [hb.eq_sub hz hz' (sZ g _ hz')]
        simpa [h1] using this
      obtain ⟨x, hx, rfl⟩ := (P M).surjOn this
      exact ⟨Sum.elim x fun j => a j.2 j.1, (mvec_extMat_eq_zero_iff _ _ _ _).2 ⟨hx, fun i => ha i _ (hφ i).mem_D⟩, rfl⟩
  obtain ⟨X, h1, h2⟩ := key (RowCoker D')
  obtain ⟨b, hb, e⟩ := h1.surjOn (h2.mapsTo (RowCoker.rel D'))
  have : ∀ t, ∃ U, mvec U (RowCoker.gen D') = b t ∧ (t ∈ Z ×ˢ Z → U = fromCols (u t) 0) := fun t => by
    by_cases ht : t ∈ Z ×ˢ Z
    · refine ⟨_, Eq.trans ?_ ((congrArg (·.1 t) e).symm.trans (Set.indicator_of_mem ht b)), fun _ => rfl⟩
      ext; simp [mvec]
    · choose U hU using fun i => Submodule.mkQ_surjective _ (b t i)
      exact ⟨of U, funext fun i => (RowCoker.matVec_gen _ _ _).trans (hU i), fun h => (ht h).elim⟩
  choose u' hu' hu'Z using this
  refine ⟨of fun i => u (z, φ i.2 • z) i.1, u', fun M _ _ _ _ => ?_, hu'Z⟩
  obtain ⟨X, h1, h2⟩ := key M
  have : ∀ x : _ → M, mvec D' x = 0 → (fun t => mvec (u' t) x) ∈ ρ.H1 A T (Z ∪ T \ S) M ∧
      ((Z ×ˢ Z).indicator fun t => mvec (u' t) x, fun i => mvec (u' (v i, z)) x) =
        (fun t => mvec (u t) (x ∘ .inl), fun i a => x (.inr (a, i))) := fun x hx => by
    obtain ⟨f, -, rfl⟩ := (RowCoker.bijOn M D').surjOn hx
    have hf : ∀ t, mvec (u' t) (fun j => f (RowCoker.gen D' j)) = f.compLeft ι (b t) := fun t => by
      ext; rw [← map_matVec, hu']; rfl
    simp only [hf]
    refine ⟨IsSymbol.map hb ((f.compLeft ι).restrictScalars A) fun g x => funext (map_matVec f _ x),
      Prod.ext (funext fun t => ?_) (funext fun i => congrArg (fun y => f.compLeft ι (y.2 i)) e)⟩
    exact (map_indicator (f.compLeft ι) _ b t).symm.trans
      ((congrArg (fun y => f.compLeft ι (y.1 t)) e).trans (funext (map_matVec f _ _)))
  refine ⟨fun x hx => (this x hx).1, fun x hx y hy e => h2.injOn hx hy ?_, fun b hb => ?_⟩
  · exact (this x hx).2.symm.trans ((congrArg (fun b => ((Z ×ˢ Z).indicator b, fun i => b (v i, z))) e).trans (this y hy).2)
  · obtain ⟨x, hx, e⟩ := h2.surjOn (h1.mapsTo hb)
    exact ⟨x, hx, h1.injOn (this x hx).1 hb ((this x hx).2.trans e)⟩

theorem euler_mul_strict_le [Fact p.Prime] [DecidableEq n] (hZ : IsStable K Z) (hZ' : IsStable K Z') (hle : Z ⊆ Z')
    (hne : Z.Nonempty) (hρ : ρ.IsRep A S) (hv : IsReps K (Z' \ Z) v) (hφ : ∀ i, (v i).IsFrob K (φ i))
    (hd : ∀ i, (v i).IsDeep K) {D : Matrix n n R} {u} (P : Presents (ρ.H1 A S Z) D u) :
    Ideal.span {∏ i, (1 - ρ (φ i)).det} * ρ.selmerDetIdeal A S Z' ≤ Ideal.span {∏ i, (1 - ρ (φ i)).det} * ρ.selmerDetIdeal A S Z := by
  obtain ⟨z, hz⟩ := hne
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ g g.2
  let D' := extMat D (fun i => u (z, φ i • z)) fun i => ρ (φ i)
  have hf : Ideal.span {∏ i, (1 - ρ (φ i)).det} * ρ.selmerDetIdeal A S Z = fitt R (RowCoker D') := by
    rw [MatRep.selmerDetIdeal, P.symbolIdeal_eq, RowCoker.fitt_eq, det_fromBlocks_zero₁₂, det_blockDiagonal, mul_comm,
      Ideal.span_singleton_mul_span_singleton]
  choose τ₀ hτ using fun i => Place.exists_isTau K (hd i).1.not_mem_pPlaces
  let τ : σ → K.toSubgroup := fun i => ⟨τ₀ i, (hτ i).1.2⟩
  let x := RowCoker.gen D'
  let k : σ → K.toSubgroup → ι → RowCoker D' := fun i =>
    (fun g => mvec (u (z, g • z)) (x ∘ .inl)) - cobd (ρ.tensor _) fun a => x (.inr (a, i))
  let c : ι × σ → RowCoker D' := fun j => k j.2 (τ j.2) j.1
  have hc : mvec (blockDiagonal fun i => 1 - ρ (φ i)) c = 0 := by
    ext ⟨a, i⟩
    obtain ⟨h1, h2⟩ := (mvec_extMat_eq_zero_iff _ _ _ _).1 (RowCoker.rel D')
    have hk : IsContCocycle A (ρ.tensor (RowCoker D')) (inertiaOff K S) (k i) :=
      (ρ.Z1 A S (RowCoker D')).sub_mem (IsSymbol.cocycle ((P (RowCoker D')).mapsTo h1) sZ hz)
        (hρ.cobd fun a => x (.inr (a, i)))
    have h0 : k i (φ i) = 0 := sub_eq_zero.2 (h2 i)
    have := congrArg (k i) (show τ i * φ i = φ i * τ i from
      Subtype.ext ((hd i).commute ⟨Place.I_le_D _ (hτ i).1.1, (τ i).2⟩ ⟨(hφ i).mem_D, (φ i).2⟩).eq)
    rw [hk.mul, hk.mul, h0, map_zero, add_zero, zero_add] at this
    rw [euler_mvec_blockDiagonal_one_sub]
    exact sub_eq_zero.2 (congrFun this a)
  rw [hf, ← det_blockDiagonal]
  refine le_trans (Ideal.mul_mono_right ?_) (det_mul_fitt_le _ c hc)
  suffices ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] (f : RowCoker D' →ₗ[R] M),
      Function.Surjective f → (∀ j, f (c j) = 0) → ρ.selmerDetIdeal A S Z' ≤ fitt R M from
    this _ _ (Submodule.mkQ_surjective _) fun j => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j, rfl⟩)
  intro M _ _ _ _ f hs hf
  obtain ⟨h1, h2⟩ := (mvec_extMat_eq_zero_iff _ _ _ _).1 ((RowCoker.bijOn M D').mapsTo (Set.mem_univ f))
  have hb : IsSymbol _ _ _ _ _ := (P M).mapsTo h1
  obtain ⟨b, hb, e⟩ := (SymbolUnion.bijOn (Z' := Z') (v := v) (hρ.cobd (M := M)) sZ hz
      (fun w => by rw [← mem_iff_of_reps hv (stable_diff hZ' hZ) w, ← Set.mem_union, Set.union_diff_cancel hle])
      (fun i => (hv.mem i).2) fun i j g => hv.inj i j g g.2).surjOn (a := (_, fun i a => f (x (.inr (a, i)))))
    ⟨hb, fun i g hg => (hb.cocycle sZ hz).eq_on_D (hρ.cobd fun a => f (x (.inr (a, i)))) (q := ⟨v i, τ i, φ i⟩)
      ⟨(hd i).1, hτ i, hφ i⟩ (funext fun a => by
        have := hf (a, i)
        simp only [c, k, Pi.sub_apply, cobd_apply, MatRep.tensor_apply, map_sub, map_matVec] at this
        exact sub_eq_zero.1 this) (h2 i) hg⟩
  refine MatRep.symbolIdeal_le hb ?_
  set N := Submodule.span R {m | ∃ t i, b t i = m}
  have hN : ∀ t i, N.mkQ (b t i) = 0 := fun t i => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨t, i, rfl⟩)
  have B := RowCoker.bijOn (M ⧸ N) D'
  rw [← N.ker_mkQ, LinearMap.ker_eq_top, ← LinearMap.cancel_right hs]
  refine B.injOn trivial trivial (funext ?_)
  rintro (j | j)
  · refine congrFun ((P (M ⧸ N)).injOn (x₂ := 0) ((mvec_extMat_eq_zero_iff _ _ _ _).1 (B.mapsTo (Set.mem_univ (N.mkQ ∘ₗ f)))).1
      (matVecLin _ D).map_zero (funext₂ fun t i => ?_)) j
    refine ((congrArg (fun y => N.mkQ (y.1 t i)) e).trans (map_matVec _ _ _ _)).symm.trans ?_
    by_cases ht : t ∈ Z ×ˢ Z
    · simp only [Set.indicator_of_mem ht, hN]; simp [mvec]
    · simp only [Set.indicator_of_notMem ht]; simp [mvec]
  · exact (congrArg (fun y => N.mkQ (y.2 j.2 j.1)) e).symm.trans (hN _ _)

end ArtinSoluble.Selmer
