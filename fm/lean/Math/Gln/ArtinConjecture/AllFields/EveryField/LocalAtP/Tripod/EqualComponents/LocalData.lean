import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.MonomialDivision
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Jet
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open Lo (TriangularComponentFamily ys flag par)
open scoped Classical Matrix ArtinAllFields.EF.LocalAtP.Lo nonZeroDivisors
variable {p n : ℕ} [Fact p.Prime] {O R B J σ : Type} [CommRing O] [IsScal p O] [CommRing R] [CommRing B] {D : Setting p}

theorem tripodIndex_inj {a b i k} : vx D a i = vx D b k ↔ a = b ∧ i = k := by fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] <;> omega
variable (D) in
def legs : Fin 3 × Fin (2 * D.b + 1) ≃ Fin (n₃ D + 1) := .ofBijective (fun a => vx D a.1 a.2)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => Prod.ext_iff.2 (tripodIndex_inj.1 e), by simp [n₃]; omega⟩)
theorem forall_of_forall_vx {Φ : Fin (n₃ D + 1) → Prop} (h : ∀ a i, Φ (vx D a i)) : ∀ i, Φ i := (legs D).surjective.forall.2 fun _ => h _ _
theorem all_vx₂ {Φ : Fin (n₃ D + 1) → Fin (n₃ D + 1) → Prop} (h : ∀ a i b k, Φ (vx D a i) (vx D b k)) : ∀ i k, Φ i k := forall_of_forall_vx fun a i => forall_of_forall_vx (h a i)

def bd3 (y : Mat (2 * D.b) R) : Mat (n₃ D) R := .of fun i k => if ((legs D).symm i).1 = ((legs D).symm k).1 then y ((legs D).symm i).2 ((legs D).symm k).2 else 0
@[simp] theorem blockDiagThree_tripodIndex {y : Mat _ R} {a i b k} : bd3 y (vx D a i) (vx D b k) = if a = b then y i k else 0 := by
  have e (a i) : (legs D).symm (vx D a i) = (a, i) := (legs D).symm_apply_apply (a, i)
  simp [bd3, e]
theorem bd3_one : bd3 (D := D) (R := R) 1 = 1 := Matrix.ext (all_vx₂ (by simp [Matrix.one_apply, tripodIndex_inj, ite_and]))

variable (τ : Fin (n₃ D) ⊕ Fin 3 → R) (y : TriangularComponentFamily D (2 * D.b) R)
def mu (i k : Fin (2 * D.b + 1)) : R := τ (.inr 0) ^ (if i = k then 0 else 1) * τ (.inr 2) ^ Nat.dist (swapFirstTwoBlocks D (vx D 0 i)) (swapFirstTwoBlocks D (vx D 0 k))
def sc : TriangularComponentFamily D (2 * D.b) R := fun v g => .of fun i k => mu τ i k * y v g i k
def tripleLocalData : Loc D.K (n₃ D) R := flag (τ ∘ .inl) fun v g => bd3 (y v g)
def mapY (f : R → B) (y : TriangularComponentFamily D n R) : TriangularComponentFamily D n B := fun v g => (y v g).map f
variable (D) in
abbrev c₁ : Cond D.K := { RankInduction₂.blk D 0 with zero := .univ }
variable {τ y}

theorem par₁ : IsPar (c₁ D) n := have h := Lo.par_blk (D := D) (b := 0) (n := n); ⟨⟨h.1.1, h.1.2⟩, h.2, h.3, h.4⟩
theorem mon_eq (a i k) : mon (d₃ D) (Q₂ D)ᶜ τ (vx D a i) (vx D a k) = mu τ i k := by rw [mon_vx_eq_mon_vx_zero, mon₂, mu]; simp only [tripodIndex_inj, true_and]
@[simp] theorem mu_self (i) : mu τ i i = 1 := by simp [mu]
theorem mu_symm (i k) : mu τ i k = mu τ k i := by simp only [mu, eq_comm, Nat.dist_comm]
theorem mu_mem (M : Submonoid R) (h : ∀ q ∉ Q₂ D, τ q ∈ M) (i k) : mu τ i k ∈ M := mul_mem (pow_mem (h _ (·.1 rfl)) _) (pow_mem (h _ (·.2 rfl)) _)
theorem s_sub : .range (sIx D) ⊆ Q₂ D := Set.range_subset_iff.2 fun a => by fin_cases a <;> simp [sIx, Q₂]
theorem sc_sub (v g i k) : (sc τ y v g - 1) i k = mu τ i k * (y v g - 1) i k := by by_cases e : i = k <;> simp [sc, e]
theorem bd3_sc_apply (v g) : ∀ i k, bd3 (sc τ y v g) i k = mon (d₃ D) (Q₂ D)ᶜ τ i k * bd3 (y v g) i k :=
  all_vx₂ fun a i b k => by by_cases e : a = b <;> simp [e, sc, mon_eq]

theorem map_mu {F : Type} [FunLike F R B] [RingHomClass F R B] (f : F) (i k) : f (mu τ i k) = mu (f ∘ τ) i k := by simp only [mu, map_mul, map_pow, comp]
theorem trip_map_eq_trip_comp (f : R → B) (z : f 0 = 0) : (tripleLocalData τ y).map f = tripleLocalData (f ∘ τ) (mapY f y) := (Lo.flag_map f z _ _).trans
  (congrArg (flag _) (funext₂ fun v g => Matrix.ext (all_vx₂ (by simp [mapY, apply_ite f, z]))))

theorem flag_mem {K : Ideal R} {t} {y : TriangularComponentFamily D n R} (ht : ∀ j, t j ∈ K) (h : ∀ v g i k, (y v g - 1) i k ∈ K) : ∀ a, (flag t y).co a ∈ K
  | .par .w | .c _ _ (.e _) => K.zero_mem
  | .par (.δ v g i) => show y v g i i - 1 ∈ K by simpa using h v g i i
  | .t j => ht j
  | .c v g (.y i k) => h v g i k
theorem trip_co_mem_ideal {K : Ideal R} (ht : ∀ q, τ q ∈ K) (h : ∀ v g i k, (y v g - 1) i k ∈ K) : ∀ a, (tripleLocalData τ y).co a ∈ K :=
  flag_mem (fun _ => ht _) fun v g => all_vx₂ fun a i b k => by
    rw [← bd3_one, Matrix.sub_apply, blockDiagThree_tripodIndex, blockDiagThree_tripodIndex]; split; exacts [h v g i k, by simp]

theorem isPlainLocalData_trip [Algebra O R] [IsCNL B] [Algebra B R] {𝔠 t} (F : Lo.Flag 𝔠 O B t (sc τ y)) (pa : par (sc τ y) = sc τ y) (s : ∀ a, τ (sIx D a) = 0)
    (reg : ∀ i k, mu τ i k ∈ R⁰) : IsPlainLocalData (d₃ D) D.F B (tripleLocalData τ y) (τ ∘ .inr) := by
  have L := F.isPlLoc (l := Empty.elim) pa
  have can (i k) {a b : R} : mu τ i k * a = mu τ i k * b → a = b := (mul_cancel_left_mem_nonZeroDivisors (reg i k)).1
  have δ (v g a i) : (tripleLocalData τ y).δ v g (vx D a i) = (flag t (sc τ y)).δ v g i := by simp [tripleLocalData, flag, sc]
  have one (v : WildPrime D.K) : bd3 (y v 1) = 1 := (congrArg bd3 (sub_eq_zero.1 (Matrix.ext fun i k => can i k (by rw [← sc_sub, (F.loc v).one]; simp)))).trans bd3_one
  have mul (v g h) : bd3 (y v (g * h)) = scaledMul (d₃ D) (τ ∘ .inl) (τ ∘ .inr) (bd3 (y v g)) (bd3 (y v h)) := Matrix.ext <| all_vx₂ fun a i b k => by
    obtain rfl | ne := eq_or_ne a b
    · have e (g : Dec v.1) : figureMatrix (d₃ D) (Q₂ D) (vx D a) τ (bd3 (y v g)) = sc τ y v g := by ext; simp [figureMatrix, mon_eq, sc]
      have := (isFigure_vx (Set.mem_range_self a) s_sub).mul (t := τ ∘ .inl) (l := τ ∘ .inr)
        (by rw [Sum.elim_comp_inl_inr]; exact Set.forall_mem_range.2 s) (bd3 (y v g)) (bd3 (y v h))
      rw [Sum.elim_comp_inl_inr, e, e, ← (F.loc v).map_mul_eq_omul] at this
      exact can i k (by simpa [figureMatrix, mon_eq, sc] using congrFun₂ this.symm i k)
    · rw [blockDiagThree_tripodIndex, if_neg ne, dmul_apply_eq_sum, Fintype.sum_eq_zero]
      exact forall_of_forall_vx fun c m => by by_cases e : c = b <;> simp [e, ne]
  refine ⟨fun v g h => forall_of_forall_vx fun a i => by simp only [δ, L.δ_mul], fun v => forall_of_forall_vx fun a i => by simp only [δ, L.δ_cont],
    fun v g => forall_of_forall_vx fun a i m => (δ ..).trans (L.δ_tors v g i m), fun _ _ => rfl, one, mul, fun v => all_vx₂ fun a i b k => ?_,
    fun v m g h e => ⟨?_, funext (forall_of_forall_vx fun a i => by rw [δ, δ, (L.link v m g h e).2])⟩⟩
  · by_cases e : a = b <;> simp only [tripleLocalData, flag, blockDiagThree_tripodIndex, e, if_true, if_false]
    exacts [.of_injective (LinearMap.mulLeft B (mu τ i k)) (fun _ _ => can i k) ((F.loc v).cont i k), .const _]
  obtain rfl := Lo.pull_iff.2 e
  by_cases u : up v.1
  · rw [star_of_mem ((Lo.carry_E v).2 u)]
    exact congrArg bd3 (Matrix.ext fun i k => can i k (by simpa [par, u, sc] using congrFun₂ (congrFun₂ pa.symm v g) i k))
  have e (i k) : y _ (Lo.pull v g) k i = y v g⁻¹ i k := can i k (by simpa [par, u, sc, mu_symm k i] using congrFun₂ (congrFun₂ pa v g⁻¹) i k)
  replace e : (bd3 (y _ (Lo.pull v g)))ᵀ = bd3 (y v g⁻¹) := Matrix.ext (all_vx₂ fun a i b k => by simp [e, eq_comm])
  exact (ok₃.star_eq (mt (Lo.carry_E v).1 u) (by simp only [tripleLocalData, flag, e, ← mul, inv_mul_cancel, one])).symm

section
variable (O D)
abbrev L₁ : Type := PlainLocalUniversalRing O D Empty (2 * D.b)
abbrev L₃ : Type := PlainLocalUniversalRing O D (Fin 3) (n₃ D)
def pr (q : Fin (n₃ D) ⊕ Fin 3) : L₃ O D := Ser.X O (q.map .t id)
def uy : TriangularComponentFamily D (2 * D.b) (L₃ O D) := fun v g => ((uQ O D (Fin 3) (n₃ D)).c v g).y.submatrix (vx D 0) (vx D 0)
@[irreducible] def kap : L₁ O D →ₐ[O] L₃ O D := Ser.ev O (Sum.elim (flag 0 (sc (pr O D) (uy O D))).co Empty.elim)
@[irreducible] def I₃ : Ideal (L₃ O D) := plainLocalIdeal O D (d₃ D) D.F ⊔ (conditionLocalIdeal₂ O _ (c₁ D)).map (kap O D) ⊔ .span (.range fun a => pr O D (sIx D a)) ⊔
  .span (.range fun a => (uQ O D (Fin 3) (n₃ D)).co a - (tripleLocalData (pr O D) (uy O D)).co a)
end

variable [Algebra O R] [Algebra O B] {f : L₃ O D →ₐ[O] R}

theorem X_inl (f : PlainLocalUniversalRing O D J n →ₐ[O] R) (a) : f (Ser.X O (.inl a)) = ((uQ O D J n).map f).co a := by rw [RankInduction₂.Rep.loc_co_map, uQ, Lo.co_of]
theorem loc_of_X {f : PlainLocalUniversalRing O D J n →ₐ[O] R} {P : Loc D.K n R} (h : ∀ a, f (Ser.X O (.inl a)) = P.co a) : (uQ O D J n).map f = P := by
  simp only [uQ, Lo.map_of, h, Lo.of_co]
theorem plainLocal_algHom_ext [IsLocalRing R] [AnalyticLocalRing O R] {f g : PlainLocalUniversalRing O D J n →ₐ[O] R} [IsLocalHom f] (h : (uQ O D J n).map f = (uQ O D J n).map g)
    (l : ∀ a, f (Ser.X O (.inr a)) = g (Ser.X O (.inr a))) : f = g := Ser.hom_ext _ _ (Sum.forall.2 ⟨fun a => by rw [X_inl, X_inl, h], l⟩)

include p in
theorem max_le {K : Ideal (Ser O σ)} (o : ∀ a ∈ maximalIdeal O, algebraMap O _ a ∈ K) (x : ∀ i, Ser.X O i ∈ K) : maximalIdeal _ ≤ K := fun r m =>
  (K.sub_mem_iff_left (o _ (Ser.mem_max_iff.1 m))).1 (Ideal.span_le.2 (Set.range_subset_iff.2 x) (Ser.sub_const_mem r))

include p in
theorem exists_point {𝔭 : Ideal (Ser O σ)} (q : 𝔭.IsPrime) (_ : IsNoetherianRing (_ ⧸ 𝔭)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsCNL B) (_ : Algebra O B) (g : Ser O σ →ₐ[O] B), IsLocalHom g ∧ RingHom.ker g = 𝔭 ∧ Surjective g :=
  ⟨_ ⧸ 𝔭, inferInstance, inferInstance, Ser.isCompleteNoetherianLocal_series_quotient q.ne_top, inferInstance, Ideal.Quotient.mkₐ O 𝔭, FlaggedLoci.local_mk _, Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩

theorem proj_mem₂ (q) : pr O D q ∈ maximalIdeal _ := RankInduction₂.Rep.X_mem (AlgHom.id O (L₃ O D)) _
theorem uy_sub_one_mem_maximalIdeal (v g i k) : (uy O D v g - 1) i k ∈ maximalIdeal _ := by
  convert RankInduction₂.Rep.X_mem (AlgHom.id O (L₃ O D)) (.inl (.c v g (.y (vx D 0 i) (vx D 0 k)))) using 1
  simp [uy, uQ, Loc.of, ElementCoordinate.of, Matrix.one_apply, tripodIndex_inj]
theorem map_kap : (uQ O D Empty _).map (kap O D) = flag 0 (sc (pr O D) (uy O D)) := by
  rw [kap]; exact Lo.map_ev (flag_mem (fun _ => zero_mem _) fun v g i k => by rw [sc_sub]; exact Ideal.mul_mem_left _ _ (uy_sub_one_mem_maximalIdeal v g i k)) _
theorem std₃ : Std D (d₃ D) D.F := ⟨ok₃, .inr rfl⟩

variable (f τ y) in
structure IsTripleLocalPoint : Prop where
  loc : (uQ O D (Fin 3) (n₃ D)).map f = tripleLocalData τ y
  l : ∀ a, f (Ser.X O (.inr a)) = τ (.inr a)
  s : ∀ a, τ (sIx D a) = 0

theorem IsTripleLocalPoint.comp_parameters_eq (h : IsTripleLocalPoint τ y f) : f ∘ pr O D = τ := funext (Sum.forall.2 ⟨fun j => (X_inl f _).trans (by rw [h.loc]; rfl), h.l⟩)
theorem IsTripleLocalPoint.map_universalComponent_eq (h : IsTripleLocalPoint τ y f) : mapY f (uy O D) = y := funext₂ fun v g => Matrix.ext fun i k => by
  change (((uQ O D (Fin 3) (n₃ D)).map f).c v g).y (vx D 0 i) (vx D 0 k) = _
  rw [h.loc]; simp [tripleLocalData, flag]
theorem IsTripleLocalPoint.map (h : IsTripleLocalPoint τ y f) (g : R →ₐ[O] B) : IsTripleLocalPoint (g ∘ τ) (mapY g y) (g.comp f) :=
  ⟨by rw [Lo.map_comp, h.loc, trip_map_eq_trip_comp _ (map_zero g)], fun a => congrArg g (h.l a), by simp [h.s]⟩
theorem IsTripleLocalPoint.kap_eq (h : IsTripleLocalPoint τ y f) : (uQ O D Empty _).map (f.comp (kap O D)) = flag 0 (sc τ y) := by
  rw [Lo.map_comp, map_kap, Lo.flag_map _ (map_zero f), ← h.comp_parameters_eq, ← h.map_universalComponent_eq]
  exact congrArg₂ flag (funext fun _ => map_zero f) (funext₂ fun v g => Matrix.ext fun i k => by simp [sc, map_mu, mapY])

theorem I₃_le : I₃ O D ≤ RingHom.ker f ↔ plainLocalIdeal O D (d₃ D) D.F ≤ RingHom.ker f ∧ conditionLocalIdeal₂ O _ (c₁ D) ≤ RingHom.ker (f.comp (kap O D)) ∧ ∃ τ y, IsTripleLocalPoint τ y f := by
  simp only [I₃, sup_le_iff, and_assoc, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe, RingHom.sub_mem_ker_iff, Ideal.map_le_iff_le_comap,
    ← RankInduction₂.Rep.loc_co_map, trip_map_eq_trip_comp _ (map_zero f)]
  refine and_congr_right' (and_congr_right' ⟨fun ⟨s, e⟩ => ⟨_, _, loc_of_X fun a => (X_inl f a).trans (e a), fun _ => rfl, s⟩, fun ⟨τ, y, h⟩ => ?_⟩)
  exact ⟨fun a => (congrFun h.comp_parameters_eq _).trans (h.s a), fun a => by rw [h.comp_parameters_eq, h.map_universalComponent_eq, h.loc]⟩

theorem exists_hom [IsCNL R] (ψ : L₁ O D →ₐ[O] R) [IsLocalHom ψ] (l : conditionLocalIdeal₂ O _ (c₁ D) ≤ RingHom.ker ψ) (s : ∀ a, τ (sIx D a) = 0) (mτ : ∀ q, τ q ∈ maximalIdeal R)
    (my : ∀ v g i k, (y v g - 1) i k ∈ maximalIdeal R) (reg : ∀ i k, mu τ i k ∈ R⁰)
    (e : ∀ v g i k, mu τ i k * (y v g - 1) i k = ψ (Ser.X O (.inl (.c v g (.y i k))))) : ∃ f, I₃ O D ≤ RingHom.ker f ∧ AlgHom.comp f (kap O D) = ψ ∧ IsTripleLocalPoint τ y f := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom ψ
  obtain ⟨t, Y, F, pa, eq⟩ := Lo.exists_par_flag_of_ploc_le_ker ψ l
  obtain rfl : t = 0 := funext fun j => F.zero j trivial
  obtain rfl : sc τ y = Y := funext₂ fun v g => sub_left_injective (b := 1) (Matrix.ext fun i k => by dsimp only; rw [sc_sub, e, X_inl, ← eq]; rfl)
  have m : ∀ c, Sum.elim (tripleLocalData τ y).co (τ ∘ .inr) c ∈ maximalIdeal R := Sum.forall.2 ⟨trip_co_mem_ideal mτ my, fun _ => mτ _⟩
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := O) _ m
  have := (Ser.isLocalHom_iff f).2 fun c => hf c ▸ m c
  have h : IsTripleLocalPoint τ y f := ⟨loc_of_X fun _ => hf _, fun _ => hf _, s⟩
  have k : ψ = f.comp (kap O D) := plainLocal_algHom_ext (eq.symm.trans h.kap_eq.symm) nofun
  exact ⟨f, I₃_le.2 ⟨by rw [std₃.plainLocalIdeal_le, h.loc, funext h.l]; exact isPlainLocalData_trip F pa s reg, k ▸ l, _, _, h⟩, k.symm, h⟩

theorem smooth_kap {𝔭 : Ideal (L₃ O D)} (q : 𝔭.IsPrime) (l : I₃ O D ≤ 𝔭) (ne : ∀ q ∉ Q₂ D, pr O D q ∉ 𝔭) : SmoothAt (kap O D) (conditionLocalIdeal₂ O _ (c₁ D)) (I₃ O D) 𝔭 := by
  obtain ⟨M, hM⟩ : ∃ M : _ × _ → Multiset {q // q ∉ Set.range (sIx D)}, ∀ {R : Type} [CommRing R] (τ : _ → R) e, ((M e).map fun q => τ q.1).prod = mu τ e.1 e.2 :=
    ⟨fun e => .replicate (if e.1 = e.2 then 0 else 1) ⟨.inr 0, fun m => (s_sub m).1 rfl⟩ +
      .replicate (Nat.dist (swapFirstTwoBlocks D (vx D 0 e.1)) (swapFirstTwoBlocks D (vx D 0 e.2))) ⟨.inr 2, fun m => (s_sub m).2 rfl⟩,
      fun τ e => by simp only [mu, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]⟩
  have I := le_refl (I₃ O D)
  conv_lhs at I => rw [I₃]
  simp only [sup_le_iff, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe, Ideal.map_le_iff_le_comap] at I
  have := (std₃ (D := D)).isCNL_quotient_plainLocalIdeal (O := O)
  refine blow (G := Σ v : WildPrime D.K, Dec v.1) M _ Lo.isNoetherianRing_quotient_ploc (FlaggedLoci.noeth I.1.1.1 inferInstance) q l I.1.1.2 (fun q => pr O D q.1) (fun e g => (uy O D g.1 g.2 - 1) e.1 e.2)
    (fun e g => Ser.X O (.inl (.c g.1 g.2 (.y e.1 e.2)))) (fun _ => proj_mem₂ _) (fun _ _ => uy_sub_one_mem_maximalIdeal _ _ _ _) (fun e g => ?_) (fun e => ?_) (fun K l x y => ?_)
    fun T _ _ _ ψ x y _ l mx my reg rel => ?_
  · rw [hM, X_inl, map_kap, ← sc_sub]; rfl
  · rw [hM]; exact mu_mem 𝔭.primeCompl ne _ _
  · have m (q : Fin (n₃ D) ⊕ Fin 3) : pr O D q ∈ K := by
      obtain ⟨a, rfl⟩ | h := em (q ∈ Set.range (sIx D))
      exacts [l (I.1.2 a), x ⟨q, h⟩]
    refine Sum.forall.2 ⟨fun a => ?_, fun a => m (.inr a)⟩
    have := (K.sub_mem_iff_left (trip_co_mem_ideal m (fun v g i k => y (i, k) ⟨v, g⟩) a)).1 (l (I.2 a))
    rwa [uQ, Lo.co_of] at this
  obtain ⟨τ, s, m, rfl⟩ : ∃ τ : _ → T, (∀ a, τ (sIx D a) = 0) ∧ (∀ q, τ q ∈ maximalIdeal T) ∧ (fun q => τ q.1) = x :=
    ⟨fun q => if h : q ∈ Set.range (sIx D) then 0 else x ⟨q, h⟩, by simp, fun q => by dsimp only; split; exacts [zero_mem _, mx _], funext fun q => dif_neg q.2⟩
  simp only [hM] at reg rel
  obtain ⟨f, a, b, h⟩ := exists_hom (y := fun v g => .of (fun i k => y (i, k) ⟨v, g⟩) + 1) ψ l s m (fun v g i k => by rw [add_sub_cancel_right]; exact my _ _)
    (fun i k => reg (i, k)) fun v g i k => by rw [add_sub_cancel_right]; exact rel (i, k) ⟨v, g⟩
  exact ⟨f, a, b, fun q => congrFun h.comp_parameters_eq q⟩

theorem diag_char {a : O} (h : algebraMap O _ a ∈ conditionLocalIdeal₂ O n (c₁ D).diag) : a = 0 := by
  have q := Lo.prime_diag (O := O) (par₁ (D := D) (n := n))
  have := (Lo.smooth_diag par₁ q le_rfl).comap_sat.le (le_sat q h)
  rwa [FlaggedLoci.coef_neg id, Lo.sat_self Ideal.isPrime_bot (q.comap _) bot_le] at this

theorem exists_eps (v : WildPrime D.K) : ∃ g : Dec v.1, 1 - padicIntHom p O ↑(D.K.ε g) ≠ 0 := by
  obtain ⟨L⟩ := nonempty_locBasis D.f1 v.2
  obtain ⟨c, -, -, σ, k, -⟩ := D.K.exists_cyc
  have ne : (1 - D.K.ε (L.g 0) : ℤ_[p]) ≠ 0 := fun e => L.witness (by rw [← σ, (k _).2 (Units.ext (sub_eq_zero.1 e).symm), map_zero])
  refine ⟨L.g 0, ?_⟩
  rw [← map_one (padicIntHom p O), ← map_sub, PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast]
  exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ (NeZero.ne (p : O)))

theorem IsTripleLocalPoint.avoids (h : IsTripleLocalPoint τ y f) (e : RingHom.ker (f.comp (kap O D)) = conditionLocalIdeal₂ O _ (c₁ D).diag) : (uQ O D (Fin 3) (n₃ D)).Avoids O 1 (RingHom.ker f) := fun v => by
  have δ (g a i) : ((uQ O D (Fin 3) (n₃ D)).map f).δ v g (vx D a i) = ((uQ O D Empty _).map (f.comp (kap O D))).δ v g i := by rw [h.loc, h.kap_eq]; simp [tripleLocalData, flag, sc]
  simp only [Loc.map_toPar, Par.map_δ] at δ
  refine all_vx₂ fun a i b k _ => ?_
  suffices ∃ g, (uQ O D Empty _).δ v g i - epow O g.1 1 * (uQ O D Empty _).δ v g k ∉ conditionLocalIdeal₂ O _ (c₁ D).diag by
    simpa only [← e, RingHom.mem_ker, map_sub, map_mul, FlaggedLoci.map_epow, δ] using this
  obtain rfl | ne := eq_or_ne i k
  swap; · exact Lo.avoids_diag par₁ v ne
  refine (exists_eps (O := O) v).imp fun g => mt fun m => diag_char (D := D) (n := 2 * D.b) ?_
  have u : IsUnit ((uQ O D Empty _).δ v g i) := SerAux.isUnit_iff.2 (by simp [uQ, Loc.of, Par.of, SerAux.const_X])
  rw [← one_sub_mul, Ideal.mul_unit_mem_iff_mem _ u, epow, zpow_one] at m
  rwa [map_sub, map_one]

def Low (𝔭 : Ideal (PlainLocalUniversalRing O D J n)) : Prop := (∀ a ∈ maximalIdeal O, algebraMap O _ a ∈ 𝔭) ∧ ∀ a, Ser.X O (.inl a) ∈ 𝔭

theorem Low.is (h : Low (RingHom.ker f)) (s : ∀ a, f (pr O D (sIx D a)) = 0) : IsTripleLocalPoint (f ∘ pr O D) 1 f ∧ maximalIdeal _ ≤ RingHom.ker (f.comp (kap O D)) := by
  have I : IsTripleLocalPoint (f ∘ pr O D) 1 f := ⟨loc_of_X fun a => Eq.trans (h.2 a) (Ideal.mem_bot.1 (flag_mem (fun j => Ideal.mem_bot.2 (h.2 _)) (by simp [bd3_one]) a)).symm, fun _ => rfl, s⟩
  refine ⟨I, max_le (fun a m => by simpa using h.1 a m) (Sum.forall.2 ⟨fun a => ?_, nofun⟩)⟩
  rw [RingHom.mem_ker, X_inl, I.kap_eq]
  exact flag_mem (K := ⊥) (fun _ => rfl) (fun v g i k => by rw [sc_sub]; simp) a

structure Diag (Δ ω : Ideal (L₃ O D)) : Prop where
  prime : Δ.IsPrime
  prime' : ω.IsPrime
  mem : I₃ O D ≤ Δ
  le : Δ ≤ ω
  free : ∀ q, pr O D q ∈ Δ → q ∈ Set.range (sIx D)
  zero : ∀ q, pr O D q ∈ ω
  comap : Δ.comap (kap O D) = conditionLocalIdeal₂ O _ (c₁ D).diag
  char : (p : L₃ O D) ∉ ω
  diag : (Cond.diag { zero := .univ }).ideal O (uQ O D (Fin 3) (n₃ D)) ≤ ω
  avoids : (uQ O D (Fin 3) (n₃ D)).Avoids O 1 ω
  low : ∀ (B : Type) [CommRing B] [IsCNL B] [Algebra O B] (g : L₃ O D →ₐ[O] B) [IsLocalHom g], Low (RingHom.ker g) → (∀ a, g (pr O D (sIx D a)) = 0) → Δ ≤ RingHom.ker g

variable (O D) in
theorem exists_diag : ∃ Δ ω : Ideal (L₃ O D), Diag Δ ω := by
  obtain ⟨A, _, _, _, _, π, _, k, su⟩ := exists_point (Lo.prime_diag (O := O) (par₁ (D := D) (n := 2 * D.b))) Lo.isNoetherianRing_quotient_ploc
  obtain ⟨T, _, _, _, _, C, X, mX, U⟩ : ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsCNL T) (_ : Algebra O T) (C : A →ₐ[O] T) (X : Fin (n₃ D) ⊕ Fin 3 → T),
      (∀ q, X q ∈ maximalIdeal T ∧ X q ≠ 0) ∧ ∀ (B : Type) [CommRing B] [IsCNL B] [Algebra O B] (g : A →ₐ[O] B) (x : _ → B), (∀ q, x q ∈ maximalIdeal B) →
        ∃ G : T →ₐ[O] B, (∀ a, G (C a) = g a) ∧ ∀ q, G (X q) = x q := by
    obtain ⟨N, X, m, d, U⟩ := exists_disc A (Fin (n₃ D) ⊕ Fin 3)
    refine ⟨MvPowerSeries (Fin N) A, inferInstance, NoZeroDivisors.to_isDomain _, {}, inferInstance, ⟨MvPowerSeries.C, fun _ => MvPowerSeries.algebraMap_apply.symm⟩, X,
      fun q => ⟨m q, fun e => by simpa [e] using (d q).choose_spec q⟩, fun B _ _ _ g x m => ?_⟩
    obtain ⟨G, h, -⟩ := U B g.toRingHom x m
    exact ⟨⟨G, fun a => by simp [MvPowerSeries.algebraMap_apply, h.1]⟩, h⟩
  obtain ⟨ρ, (ρC : ∀ a, _ = a), ρX⟩ := U A (.id O A) 0 fun _ => zero_mem _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : L₁ O D →ₐ[O] T, ∀ r, ψ r = C (π r) := ⟨C.comp π, fun _ => rfl⟩
  have : IsLocalHom ψ := ⟨fun r u => .of_map π r (by rw [← ρC (π r), ← hψ]; exact u.map ρ)⟩
  have kψ : RingHom.ker ψ = conditionLocalIdeal₂ O _ (c₁ D).diag := by rw [← k]; ext; simp [hψ, map_eq_zero_iff C (LeftInverse.injective ρC)]
  obtain ⟨y, hy, off⟩ : ∃ y : TriangularComponentFamily D (2 * D.b) T, (∀ v g i k, (y v g - 1) i k = ψ (Ser.X O (.inl (.c v g (.y i k))))) ∧ ∀ v g i k, i ≠ k → y v g i k = 0 :=
    ⟨ys ((uQ O D Empty _).map ψ), fun v g i k => by rw [X_inl]; rfl,
      fun v g i k ne => kψ.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne)))))⟩
  obtain ⟨f, l, e, h⟩ := exists_hom (τ := fun q => if q ∈ Set.range (sIx D) then 0 else X q) (y := y) ψ
    (by rw [kψ, conditionLocalIdeal₂, conditionLocalIdeal₂, FlaggedLoci.diag_ideal]; exact sup_le_sup_left le_sup_left _) (by simp) (fun q => by split; exacts [zero_mem _, (mX q).1])
    (fun v g i k => by rw [hy]; exact RankInduction₂.Rep.X_mem ψ _) (mu_mem _ fun q n => by rw [if_neg (mt (s_sub ·) n)]; exact mem_nonZeroDivisors_of_ne_zero (mX q).2)
    fun v g i k => by rw [← hy]; by_cases e : i = k <;> simp [e, off]
  have P (q : Fin (n₃ D) ⊕ Fin 3) : f (pr O D q) = if q ∈ Set.range (sIx D) then 0 else X q := congrFun h.comp_parameters_eq q
  have Z (q : Fin (n₃ D) ⊕ Fin 3) : ρ (f (pr O D q)) = 0 := by simp [P, apply_ite ρ, ρX]
  have kρ : RingHom.ker ((ρ.comp f).comp (kap O D)) = conditionLocalIdeal₂ O _ (c₁ D).diag := by rw [AlgHom.comp_assoc, e, ← k]; ext; simp [hψ, ρC]
  refine ⟨_, _, RingHom.ker_isPrime f, RingHom.ker_isPrime (ρ.comp f), l, fun r m => (congrArg ρ m).trans (map_zero ρ),
    fun q m => by_contra fun n => (mX q).2 (by rwa [RingHom.mem_ker, P, if_neg n] at m), Z, by rw [← kψ, ← e]; rfl,
    fun m => NeZero.ne (p : O) (diag_char (kρ.le (by simpa using m))), ?_, (h.map ρ).avoids kρ, fun B _ _ _ g _ lo s => ?_⟩
  · have o (v g) : ∀ i k, i ≠ k → bd3 (mapY ρ y v g) i k = 0 := all_vx₂ (by simp +contextual [tripodIndex_inj, mapY, off])
    rw [Lo.ideal_le_ker, (h.map ρ).loc, Cond.ideal, Ideal.span_eq_bot]
    intro r e
    cases e with
    | w | tors => rfl
    | tri v g i k a => exact o v g i k (by rintro rfl; simp [Out] at a)
    | chr => exact sub_self _
    | zero j => exact (congrArg ρ (P (.inl j))).symm.trans (Z _)
    | cut v g i k a => exact o v g i k (Fin.ne_of_val_ne (FlaggedLoci.across_ne a))
    | _ => contradiction
  obtain ⟨I, mx⟩ := lo.is s
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[O] B, ∀ r, φ (π r) = g.comp (kap O D) r := ⟨_, AlgHom.liftOfSurjective_apply π su _ ((le_maximalIdeal (RingHom.ker_ne_top _)).trans mx)⟩
  obtain ⟨G, GC, GX⟩ := U B φ _ fun q => RankInduction₂.Rep.X_mem g (q.map .t id)
  have H : IsTripleLocalPoint (g ∘ pr O D) 1 (G.comp f) := by
    convert h.map G using 1
    · funext q
      obtain ⟨a, rfl⟩ | n := em (q ∈ Set.range (sIx D))
      · simp [s]
      · simp only [comp, if_neg n, GX, pr]
    · refine funext₂ fun v x => Matrix.ext fun i k => .symm ?_
      have : G ((y v x - 1) i k) = 0 := by rw [hy, hψ, GC, hφ]; exact mx (RankInduction₂.Rep.X_mem (AlgHom.id O (L₁ O D)) _)
      simpa [mapY, sub_eq_zero, Matrix.one_apply] using this
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom g
  rw [plainLocal_algHom_ext (I.loc.trans H.loc.symm) fun a => (H.l a).symm]
  exact fun r m => (congrArg G m).trans (map_zero G)

end ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
