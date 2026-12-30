import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LayerCorrections.FiniteSolutions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteLayerSolutions
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

section Gen
variable {R : Type} [CommRing R] (I : Ideal R)

abbrev red {N M : ℕ} (h : N ≤ M) : R ⧸ I ^ M →+* R ⧸ I ^ N := Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

variable {I}

theorem red_mk {N M : ℕ} (h : N ≤ M) (x : R) : red I h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

theorem red_refl {N : ℕ} (x : R ⧸ I ^ N) : red I le_rfl x = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

theorem red_trans {N M K : ℕ} (h₁ : N ≤ M) (h₂ : M ≤ K) (x : R ⧸ I ^ K) :
    red I h₁ (red I h₂ x) = red I (h₁.trans h₂) x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

theorem mem_smul_top' {x : R} {J : Ideal R} : x ∈ (J • ⊤ : Submodule R R) ↔ x ∈ J := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem lim_of_layers [IsAdicComplete I R] {X : Type} (T : ∀ N, Set (X → R ⧸ I ^ N)) (hfin : ∀ N, (T N).Finite)
    (hne : ∀ N, (T N).Nonempty)
    (hred : ∀ N M (h : N ≤ M), ∀ t ∈ T M, (fun x => red I h (t x)) ∈ T N) :
    ∃ L : X → R, ∀ N, (fun x => Ideal.Quotient.mk (I ^ N) (L x)) ∈ T N := by
  classical
  have : ∀ N, Finite (T N) := fun N => (hfin N).to_subtype
  have : ∀ N, Nonempty (T N) := fun N => (hne N).to_subtype
  obtain ⟨c, hc⟩ := exists_seq_forall_proj_of_forall_finite (α := fun N => T N)
    (fun {i j} h t => ⟨fun x => red I h (t.1 x), hred i j h t.1 t.2⟩)
    (fun i a => by ext x; exact red_refl _)
    (fun i j k hij hjk a => by ext x; exact red_trans _ _ _)
    (fun i a => Set.toFinite _)
  have hc' : ∀ {N M : ℕ} (h : N ≤ M) (x : X), red I h ((c M).1 x) = (c N).1 x := by
    intro N M h x
    have := congrArg (fun t : T N => t.1 x) (hc h)
    simpa using this
  choose s hs using fun N x => Ideal.Quotient.mk_surjective ((c N).1 x)
  have hlim : ∀ x, ∃ L : R, ∀ N, Ideal.Quotient.mk (I ^ N) L = (c N).1 x := by
    intro x
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (M := R) (f := fun N => s N x) (by
      intro m k hmk
      rw [SModEq.sub_mem, mem_smul_top', ← Ideal.Quotient.eq]
      rw [hs, ← red_mk hmk, hs, hc'])
    refine ⟨L, fun N => ?_⟩
    have := (hL N)
    rw [SModEq.sub_mem, mem_smul_top', ← Ideal.Quotient.eq, hs] at this
    exact this.symm
  choose L hL using hlim
  refine ⟨L, fun N => ?_⟩
  have : (fun x => Ideal.Quotient.mk (I ^ N) (L x)) = (c N).1 := funext fun x => hL x N
  rw [this]; exact (c N).2

theorem sep [IsHausdorff I R] {x y : R} (h : ∀ N, Ideal.Quotient.mk (I ^ N) x = Ideal.Quotient.mk (I ^ N) y) : x = y := by
  have := IsHausdorff.haus (inferInstance : IsHausdorff I R) (x - y) (fun N => by
    rw [SModEq.sub_mem, sub_zero, mem_smul_top', ← Ideal.Quotient.eq]; exact h N)
  exact sub_eq_zero.mp this

end Gen

section Ring
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem jac_pow_zero (N : ℕ) : ∀ r ∈ Ring.jacobson (R ⧸ maximalIdeal R ^ N) ^ N, r = 0 := by
  intro r hr
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (R ⧸ maximalIdeal R ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; infer_instance
    exact Subsingleton.elim _ _
  have hne : maximalIdeal R ^ N ≠ ⊤ := fun h => by
    have : maximalIdeal R ^ N ≤ maximalIdeal R := Ideal.pow_le_self hN.ne'
    rw [h, top_le_iff] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top this
  have hj : Ring.jacobson (R ⧸ maximalIdeal R ^ N) = Ideal.map (Ideal.Quotient.mk _) (maximalIdeal R) := by
    rw [← Ideal.jacobson_bot, ← Ideal.map_quotient_self (maximalIdeal R ^ N),
      ← Ideal.map_jacobson_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]),
      IsLocalRing.jacobson_eq_maximalIdeal _ hne]
  rw [hj, ← Ideal.map_pow, Ideal.map_quotient_self] at hr
  exact (Submodule.mem_bot _).mp hr

theorem lc_of_isCont {N : ℕ} {T X : Type} [TopologicalSpace T] [AddCommGroup X] [Module (R ⧸ maximalIdeal R ^ N) X]
    {k : T → X} (hk : IsCont (R ⧸ maximalIdeal R ^ N) k) : ∀ t, ∀ᶠ t' in nhds t, k t' = k t := by
  have hl := hk.isLocallyConstant (n := N) (fun r hr x => by rw [jac_pow_zero N r hr, zero_smul])
  intro t
  exact hl.eventually_eq t

theorem ev_layer {n : ℕ} {T : Type} [TopologicalSpace T] {h : T → Mat n R} (hc : IsCont R h) (N : ℕ) (t : T) :
    ∀ᶠ t' in nhds t, (h t').map (Ideal.Quotient.mk (maximalIdeal R ^ N)) = (h t).map (Ideal.Quotient.mk _) := by
  have : ∀ i j, ∀ᶠ t' in nhds t, h t' i j - h t i j ∈ maximalIdeal R ^ N := fun i j =>
    isCont_self_iff.mp ((IsCont.apply (X := Fin (n + 1) → R) hc i).apply j) N t
  have h2 : ∀ᶠ t' in nhds t, ∀ i j, h t' i j - h t i j ∈ maximalIdeal R ^ N := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact this i
  filter_upwards [h2] with t' ht'
  ext i j
  exact Ideal.Quotient.eq.mpr (ht' i j)

theorem lift_one {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {x : G → Mat n R} (hx : IsLift x) : x 1 = 1 := by
  have hmul : x 1 * x 1 = x 1 := by rw [← hx.mul, mul_one]
  have hres : (x 1).map (IsLocalRing.residue R) = 1 := by
    ext i j
    have h1 : IsLocalRing.residue R ((x 1 - 1) i j) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (hx.res 1 i j))
    rw [Matrix.map_apply]
    have : x 1 i j = (x 1 - 1) i j + (1 : Mat n R) i j := by simp
    rw [this, map_add, h1, zero_add]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Matrix.one_apply_ne hij]
  have hdet : IsUnit (x 1).det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, Matrix.det_one]
    exact one_ne_zero
  have hu : IsUnit (x 1) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  exact hu.mul_left_cancel (by rw [hmul, mul_one])

end Ring

section Main
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ}

theorem map_smul' {R' R'' : Type} [CommRing R'] [CommRing R''] (φ : R' →+* R'') (a : R') (M : Mat n R') :
    (a • M).map φ = φ a • M.map φ := by
  ext i j; simp

theorem chartLin_map {R' R'' : Type} [CommRing R'] [CommRing R''] (φ : R' →+* R'') (A : Mat n R')
    (η δη : Fin (n + 1) → R') (δA : Mat n R') :
    (chartLin A η δη δA).map φ = chartLin (A.map φ) (fun i => φ (η i)) (fun i => φ (δη i)) (δA.map φ) := by
  have hs : ∀ (c : R') (M : Mat n R'), φ.mapMatrix (c • M) = φ c • φ.mapMatrix M := fun c M => map_smul' φ c M
  show φ.mapMatrix _ = chartLin (φ.mapMatrix A) _ _ (φ.mapMatrix δA)
  simp only [chartLin, map_add, map_sum, hs, map_mul, map_pow, map_sub, map_one]

def WildAnnihilationCondition {R' : Type} [CommRing R'] (b : Base F n R') (a : R') (w : WildPrime F → F.G → Mat n R') (k : F.G → Mat n R')
    (v : WildPrime F) (m : Mat n R') : Prop :=
  ∀ g : Dec v.1, a • w v ↑g = -(k ↑g * b.jb v + b.ρ ↑g * m - m * b.cb v g)

def TameAnnihilationCondition {R' : Type} [CommRing R'] (b : Base F n R') (a : R') (e : TamePrime F → Mat n R') (k : F.G → Mat n R')
    (v : TamePrime F) (δη : Fin (n + 1) → R') : Prop :=
  a • e v + k (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη (k (frob v.1)) = 0

def IsKilledOnFiniteLayer {R' : Type} [CommRing R'] (S : F.Lev) (b : Base F n R') (a : R') (f : F.G → F.G → Mat n R')
    (w : WildPrime F → F.G → Mat n R') (e : TamePrime F → Mat n R') (k : F.G → Mat n R') : Prop :=
  (∀ t, ∀ᶠ t' in nhds t, k t' = k t) ∧ UnrOff S k ∧
    (∀ g h, a • f g h = k (g * h) - b.ρ g * k h - k g * b.ρ h) ∧
    (∀ v : WildPrime F, ∃ m, WildAnnihilationCondition b a w k v m) ∧ ∀ v : TamePrime F, v.1 ∈ S.primes → ∃ δη, TameAnnihilationCondition b a e k v δη

section Maps
variable {R' R'' : Type} [CommRing R'] [CommRing R''] (φ : R' →+* R'') {b : Base F n R'} {a : R'}

theorem mapMatrix_smul_ringHom₂ (c : R') (M : Mat n R') : φ.mapMatrix (c • M) = φ c • φ.mapMatrix M := map_smul' φ c M

theorem WildAnnihilationCondition.map {w : WildPrime F → F.G → Mat n R'} {k : F.G → Mat n R'} {v : WildPrime F} {m : Mat n R'}
    (h : WildAnnihilationCondition b a w k v m) :
    WildAnnihilationCondition (b.map φ) (φ a) (fun v g => (w v g).map φ) (fun g => (k g).map φ) v (m.map φ) := by
  intro g
  have := congrArg φ.mapMatrix (h g)
  simp only [mapMatrix_smul_ringHom₂, map_neg, map_sub, map_add, map_mul] at this
  exact this

theorem TameAnnihilationCondition.map {e : TamePrime F → Mat n R'} {k : F.G → Mat n R'} {v : TamePrime F} {δη : Fin (n + 1) → R'}
    (h : TameAnnihilationCondition b a e k v δη) :
    TameAnnihilationCondition (b.map φ) (φ a) (fun v => (e v).map φ) (fun g => (k g).map φ) v (fun i => φ (δη i)) := by
  have := congrArg φ.mapMatrix h
  simp only [map_sub, map_add, map_zero, RingHom.mapMatrix_apply, chartLin_map, map_smul'] at this
  exact this

theorem IsKilledOnFiniteLayer.map {S : F.Lev} {f : F.G → F.G → Mat n R'} {w : WildPrime F → F.G → Mat n R'} {e : TamePrime F → Mat n R'}
    {k : F.G → Mat n R'} (h : IsKilledOnFiniteLayer S b a f w e k) :
    IsKilledOnFiniteLayer S (b.map φ) (φ a) (fun g h => (f g h).map φ) (fun v g => (w v g).map φ) (fun v => (e v).map φ)
      (fun g => (k g).map φ) := by
  obtain ⟨hc, hu, hf, hw, he⟩ := h
  refine ⟨fun t => (hc t).mono fun t' ht' => by simp only [ht'], fun a' u hu' => by simp only [hu a' u hu'],
    fun g h => ?_, fun v => ?_, fun v hv => ?_⟩
  · have := congrArg φ.mapMatrix (hf g h)
    simp only [mapMatrix_smul_ringHom₂, map_sub, map_mul] at this
    exact this
  · obtain ⟨m, hm⟩ := hw v
    exact ⟨_, hm.map φ⟩
  · obtain ⟨δη, hd⟩ := he v hv
    exact ⟨_, hd.map φ⟩

end Maps

theorem base_red {R : Type} [CommRing R] (I : Ideal R) {N M : ℕ} (hNM : N ≤ M) (b : Base F n R) :
    (b.map (Ideal.Quotient.mk (I ^ M))).map (red I hNM) = b.map (Ideal.Quotient.mk (I ^ N)) := rfl

theorem mat_red {R : Type} [CommRing R] (I : Ideal R) {N M : ℕ} (hNM : N ≤ M) (A : Mat n R) :
    (A.map (Ideal.Quotient.mk (I ^ M))).map (red I hNM) = A.map (Ideal.Quotient.mk (I ^ N)) := rfl

theorem tameAnnihilationCondition_map_eq {R' R'' : Type} [CommRing R'] [CommRing R''] (φ : R' →+* R'') (b : Base F n R') (a : R')
    (e : TamePrime F → Mat n R') (k : F.G → Mat n R') (v : TamePrime F) (δη : Fin (n + 1) → R') :
    (a • e v + k (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη (k (frob v.1))).map φ =
      φ a • (e v).map φ + (k (tau v.1)).map φ -
        chartLin ((b.map φ).ρ (frob v.1)) ((b.map φ).ηb v) (fun i => φ (δη i)) ((k (frob v.1)).map φ) := by
  show φ.mapMatrix _ = _
  simp only [map_sub, map_add, RingHom.mapMatrix_apply, chartLin_map, map_smul']
  rfl

theorem matrix_eq_of_forall_map_quotient_pow_eq {R : Type} [CommRing R] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R] {A B : Mat n R}
    (h : ∀ N : ℕ, A.map (Ideal.Quotient.mk (maximalIdeal R ^ N)) = B.map (Ideal.Quotient.mk _)) : A = B := by
  ext i j
  exact sep fun N => congrArg (fun M : Mat n _ => M i j) (h N)

theorem layer_main {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] [Finite (ResidueField R)]
    (hp : (p : R) ∈ maximalIdeal R) (S : F.Lev)
    (P : Sol F n R) (hP : IsSol S P)
    (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) (u : R)
    (h : ∀ N : ℕ, Killed S ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) (Ideal.Quotient.mk _ u)
      (fun g h => (f g h).map (Ideal.Quotient.mk _)) (fun v g => (w v g).map (Ideal.Quotient.mk _))
      (fun v => (e v).map (Ideal.Quotient.mk _))) :
    Killed S (Base.of P) u f w e := by
  classical
  have : IsLocalRing R := ArtinSoluble.CA.IsCNL.isLocalRing
  have : IsNoetherianRing R := ArtinSoluble.CA.IsCNL.isNoetherianRing
  have : IsAdicComplete (maximalIdeal R) R := ArtinSoluble.CA.IsCNL.isAdicComplete
  have : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  have hfinR : ∀ N : ℕ, Finite (R ⧸ maximalIdeal R ^ N) := fun N =>
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) N
  let LK : ∀ N : ℕ, (F.G → Mat n (R ⧸ maximalIdeal R ^ N)) → Prop := fun N k =>
    IsKilledOnFiniteLayer S ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) (Ideal.Quotient.mk _ u)
      (fun g h => (f g h).map (Ideal.Quotient.mk _)) (fun v g => (w v g).map (Ideal.Quotient.mk _))
      (fun v => (e v).map (Ideal.Quotient.mk _)) k
  have hex : ∀ N, ∃ k, LK N k := fun N => by
    obtain ⟨k, hc, hu, hf, hw, he⟩ := h N
    exact ⟨k, lc_of_isCont hc, hu, hf, hw, he⟩
  let Φ : ∀ N : ℕ, (F.G × Fin (n + 1) × Fin (n + 1) → R ⧸ maximalIdeal R ^ N) → F.G → Mat n (R ⧸ maximalIdeal R ^ N) :=
    fun N t g => Matrix.of fun i j => t (g, i, j)
  have hΦ : ∀ N, Function.Injective (Φ N) := fun N t t' htt => by
    funext x
    obtain ⟨g, i, j⟩ := x
    exact congrArg (fun M : Mat n _ => M i j) (congrFun htt g)
  let T : ∀ N : ℕ, Set (F.G × Fin (n + 1) × Fin (n + 1) → R ⧸ maximalIdeal R ^ N) := fun N => {t | LK N (Φ N t)}
  have hne : ∀ N, (T N).Nonempty := fun N => by
    obtain ⟨k, hk⟩ := hex N
    exact ⟨fun x => k x.1 x.2.1 x.2.2, hk⟩
  have hρ1 : P.x 1 = 1 := lift_one hP.rep
  have hfin : ∀ N, (T N).Finite := fun N => by
    have hpN : ∃ K : ℕ, ((p : ℕ) : R ⧸ maximalIdeal R ^ N) ^ K = 0 := ⟨N, by
      rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal R ^ N)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hp N⟩
    have hs := finite_sols hpN S ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N))).ρ
      (fun g h => by
        show (P.x (g * h)).map _ = (P.x g).map _ * (P.x h).map _
        rw [hP.rep.mul, Matrix.map_mul])
      (by show (P.x 1).map _ = 1; rw [hρ1]; simp)
      ((ev_layer hP.rep.cont N 1).mono fun g hg => by
        show (P.x g).map _ = 1
        rw [hg, hρ1]; simp)
      (fun g h => Ideal.Quotient.mk (maximalIdeal R ^ N) u • (f g h).map (Ideal.Quotient.mk _))
    refine (hs.preimage (hΦ N).injOn).subset ?_
    intro t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have hred : ∀ N M (hNM : N ≤ M), ∀ t ∈ T M, (fun x => red (maximalIdeal R) hNM (t x)) ∈ T N :=
    fun N M hNM t ht => IsKilledOnFiniteLayer.map (red (maximalIdeal R) hNM) ht
  obtain ⟨L, hL⟩ := lim_of_layers T hfin hne hred
  let k : F.G → Mat n R := fun g => Matrix.of fun i j => L (g, i, j)
  have hk : ∀ N, LK N (fun g => (k g).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) := hL
  refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine IsCont.pi (X := Fin (n + 1) → R) (fun i => IsCont.pi (fun j => isCont_self_iff.mpr fun N t => ?_))
    filter_upwards [(hk N).1 t] with t' ht'
    exact Ideal.Quotient.eq.mp (congrArg (fun M : Mat n _ => M i j) ht')
  · intro a' v hv
    exact matrix_eq_of_forall_map_quotient_pow_eq fun N => (hk N).2.1 a' v hv
  · intro g h'
    apply matrix_eq_of_forall_map_quotient_pow_eq; intro N
    have := (hk N).2.2.1 g h'
    simp only [← RingHom.mapMatrix_apply, map_sub, map_mul, mapMatrix_smul_ringHom₂] at this ⊢
    exact this
  · intro v
    have hW : ∀ N, ∃ m, WildAnnihilationCondition ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) (Ideal.Quotient.mk _ u)
        (fun v g => (w v g).map (Ideal.Quotient.mk _)) (fun g => (k g).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) v m :=
      fun N => (hk N).2.2.2.1 v
    let TW : ∀ N : ℕ, Set (Fin (n + 1) × Fin (n + 1) → R ⧸ maximalIdeal R ^ N) := fun N =>
      {t | WildAnnihilationCondition ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) (Ideal.Quotient.mk _ u)
        (fun v g => (w v g).map (Ideal.Quotient.mk _)) (fun g => (k g).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) v
        (Matrix.of fun i j => t (i, j))}
    obtain ⟨Lm, hLm⟩ := lim_of_layers TW (fun N => Set.toFinite _)
      (fun N => by obtain ⟨m, hm⟩ := hW N; exact ⟨fun x => m x.1 x.2, hm⟩)
      (fun N M hNM t ht => by
        simp only [TW, Set.mem_ofPred_eq] at ht ⊢
        have h2 := WildAnnihilationCondition.map (red (maximalIdeal R) hNM) ht
        rw [base_red] at h2
        simp only [mat_red, red_mk] at h2
        exact h2)
    refine ⟨Matrix.of fun i j => Lm (i, j), fun g => ?_⟩
    apply matrix_eq_of_forall_map_quotient_pow_eq; intro N
    have := hLm N g
    simp only [← RingHom.mapMatrix_apply, map_sub, map_mul, map_add, map_neg, mapMatrix_smul_ringHom₂] at this ⊢
    exact this
  · intro v hv
    have hT : ∀ N, ∃ δη, TameAnnihilationCondition ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) (Ideal.Quotient.mk _ u)
        (fun v => (e v).map (Ideal.Quotient.mk _)) (fun g => (k g).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) v δη :=
      fun N => (hk N).2.2.2.2 v hv
    obtain ⟨Ld, hLd⟩ := lim_of_layers (fun N => {t | TameAnnihilationCondition ((Base.of P).map (Ideal.Quotient.mk (maximalIdeal R ^ N)))
        (Ideal.Quotient.mk _ u) (fun v => (e v).map (Ideal.Quotient.mk _))
        (fun g => (k g).map (Ideal.Quotient.mk (maximalIdeal R ^ N))) v t})
      (fun N => Set.toFinite _) (fun N => hT N)
      (fun N M hNM t ht => by
        simp only [Set.mem_ofPred_eq] at ht ⊢
        have h2 := TameAnnihilationCondition.map (red (maximalIdeal R) hNM) ht
        rw [base_red] at h2
        simp only [mat_red, red_mk] at h2
        exact h2)
    refine ⟨Ld, ?_⟩
    apply matrix_eq_of_forall_map_quotient_pow_eq; intro N
    rw [tameAnnihilationCondition_map_eq, Matrix.map_zero _ (map_zero _)]
    exact hLd N

end Main
end ArtinAllFieldsProofs.FiniteLayerSolutions
