import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.KatzMeasure.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.KatzMeasure.RankOneRing
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndProducts
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.KatzRankOne
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.KatzMeasure
open IsLocalRing Gal Filter Function ArtinSoluble.CA
open ArtinSoluble (Iwasawa MatRep PComplete)
open ArtinSoluble.Iwasawa (integral mapCoeff)
open Pat (OO)
open TowerConstituents (Fine)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔵 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {R Λ Λ' B K K' : Type} [CommRing R] [CommRing Λ] [CommRing Λ'] [CommRing B]
  [Field K] [Field K'] {s : Bool}
  {u : 𝔷.Units n S} {d : (𝔷.zetaAlphabet true S).L → (𝔷.zetaAlphabet true S).L →₀ C.𝕋₃ (OO W) D.K}

section
open MC (𝕆 𝔸 co)
open ArtinSoluble.Iwasawa (proj)
variable [IsCNL B] {G : Type} [CommGroup G] [TopologicalSpace G] {m : ℕ}

theorem coeff_one (k) : (1 : 𝕆 B).coeff k = if k = 0 then 1 else 0 := by
  rw [← (MC.𝕆.of B).map_one, MC.𝕆.coeff_of, PowerSeries.coeff_one, ← ite_and]; exact if_congr (by omega) rfl rfl

theorem unit_of_const {c : B} (h : IsUnit (algebraMap B (𝔸 B G) c)) : IsUnit c := by
  obtain ⟨z, e⟩ := h.exists_right_inv
  exact .of_mul_eq_one (co z ⊤ 1 0) (by rw [← CancellationLemmas₂.co_smul, e]; simp [co, MonoidAlgebra.one_def, coeff_one])

theorem glob_const [IsCNL R] (f : R →+* B) [IsLocalHom f] (a : R) : MC.glob S T (MC.measureRingMap f (algebraMap R _ a)) = algebraMap B _ (f a) := by
  rw [IsScalarTower.algebraMap_apply R (𝕆 R), IsScalarTower.algebraMap_apply B (𝕆 B), MC.measureRingMap, ArtinSoluble.Iwasawa.mapCoeff_algebraMap, ← MC.𝕆.of_C, MC.𝕆.map_of,
    PowerSeries.map_C, MC.𝕆.of_C]
  exact AlgHom.commutes _ _

theorem coeff_zero_mul (φ : B →+* K) {x : Fin m → K} {y : Fin m → 𝕆 B} (h : ∀ k ≠ 0, ∑ i, x i * φ ((y i).coeff k) = 0) (z : 𝕆 B) :
    ∑ i, x i * φ ((z * y i).coeff 0) = φ (z.coeff 0) * ∑ i, x i * φ ((y i).coeff 0) := by
  let _ := φ.toAlgebra
  have sm (a : B) (x : K) : a • x = x * φ a := mul_comm _ _
  have := CancellationLemmas₂.rel_mul (y := Option.elim' 1 y) (x := Option.elim' (-∑ i, x i * φ ((y i).coeff 0)) x)
    (fun k => by by_cases e : k = 0 <;> simp [Fintype.sum_option, sm, coeff_one, e, h]) z 0
  simp only [Fintype.sum_option, Option.elim', sm, mul_one] at this
  linear_combination this

theorem co_zero_mul (φ : B →+* K) {x x' : Fin m → K} {μ μ' : Fin m → 𝔸 B G} {U : OpenSubgroup G} [Fintype (G ⧸ U.toSubgroup)] (a b : G ⧸ U.toSubgroup → K)
    (ha : ∀ g, ∑ i, x i * φ (co (μ i) U g 0) = a g) (hb : ∀ g, ∑ i, x' i * φ (co (μ' i) U g 0) = b g) (z : ∀ g, ∀ k ≠ 0, ∑ i, x' i * φ (co (μ' i) U g k) = 0) (c g) :
    ∑ i : Fin m × Fin m, x i.1 * x' i.2 * φ (co (algebraMap B _ c * μ i.1 * μ' i.2) U g 0) = φ c * ∑ q, a q * b (q⁻¹ * g) := by
  simp only [mul_assoc, CancellationLemmas₂.co_smul, φ.map_mul, mul_left_comm (x' _) (φ c), mul_left_comm (x _) (φ c), ← Finset.mul_sum]
  congr 1
  have s (y : G ⧸ U.toSubgroup → 𝕆 B) : (∑ a, y a).coeff 0 = ∑ a, (y a).coeff 0 := map_sum ((MC.𝕆.isLinear_coeff 0).mk' _) _ _
  simp only [co, map_mul, CancellationLemmas₂.coeff_mul, s, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ (QuotientGroup.mk_surjective.forall.2 fun h => ?_)
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← ha, ← hb, Fintype.sum_prod_type, Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun i => ?_
  dsimp only
  rw [← Finset.mul_sum, coeff_zero_mul φ (z _), mul_assoc]; rfl
end

theorem val_zero (e : n = 0) (r : Ready 𝔱 A 𝔶 S) {g : _ →+* K} (F : Fine S 𝔶 g) (l : S ≤ T) (U a k h) (ne : k ≠ 0) :
    (𝔷.zetaAlphabet true S).val 𝔶 g ⟨((none, s), ⟨T, U, a, k⟩), h⟩ = 0 := by
  obtain ⟨val, has, ev⟩ := TowerConstituents.val_one e r (𝔷.zetaAlphabet true S) F
  subst e
  obtain ⟨ρ⟩ := RankOneLetters.nonempty_root (𝔱.fr 0 S) (TowerConstituents.deep r)
  rw [← ev]; exact ρ.val_zero 𝔷 (TowerConstituents.deep r) r.large.toFull l has s U a ne

open Rat.LinkedModules.RigidFaces (pre preEq ind_coset coset_eq tors_iff) in
theorem conv (dp : S.IsDeep) (kc : ZetaOperatorFamily.KatzConst u) {g : C.𝕋₃ (OO W) D.K →+* K} {a b v : (𝔷.zetaAlphabet true S).L → K} (t : ZetaOperatorFamily.Times u g a b v)
    {μ ν : Iwasawa K (BlockStep₂.ClassGroupModTorsion T)} (ha : Mass s a μ) (hb : Mass s b ν) (z : ∀ U a k h, k ≠ 0 → b ⟨((none, s), ⟨T, U, a, k⟩), h⟩ = 0) :
    ∃ c, IsUnit c ∧ Mass s v (algebraMap K _ (g c) * (μ * ν)) := by
  obtain ⟨c, ec⟩ : ∃ c, (u (none, s)).1 = algebraMap (OO (𝔱.fr n S).Λ) _ c := ⟨_, (kc s).choose_spec⟩
  have un := (u (none, s)).isUnit
  obtain ⟨B, _, _, g, φ, f, _, -, -, rfl, ef, t⟩ := t
  obtain ⟨m, x, x', y, y', ma, mb, mv⟩ := t (none, s) T
  rw [ec] at un mv
  rw [glob_const] at mv
  refine ⟨_, ((unit_of_const un).map (𝔱.fr n S).ι).map (C.in₀ (OO W) D.K), fun U g l h => (ha U g l h).imp fun o _ => ?_⟩
  obtain ⟨V, rfl⟩ := (tors_iff (U := U)).1 fun t f => by
    have e : BlockStep₂.ClassGroupModTorsion.mk T t = 1 := (QuotientGroup.eq_one_iff (N := BlockStep₂.tor T) t).2 (Subgroup.le_topologicalClosure _ f)
    have := h (t * g)
    rw [map_mul, e, one_mul, h g] at this
    simpa using this
  obtain ⟨N, -, -, ok⟩ := CancellationLemmas₂.exists_sub dp o
  have ok (g : T.LevelClassGroup) (k : ℤ) := (ok _ g k).2 ((ok _ _ _).1 o)
  have := Fintype.ofFinite (BlockStep₂.ClassGroupModTorsion T ⧸ V.toSubgroup)
  have := Fintype.ofFinite (T.LevelClassGroup ⧸ (pre V).toSubgroup)
  rw [mv, co_zero_mul φ (U := pre V) (fun q => (ArtinSoluble.Iwasawa.proj V μ).coeff (preEq V q)) (fun q => (ArtinSoluble.Iwasawa.proj V ν).coeff (preEq V q))
    (fun g => (ma _ g 0 (ok _ _)).symm.trans ((ha _ g _ (ind_coset V g)).2.trans (ArtinSoluble.Iwasawa.integral_ind ..)))
    (fun g => (mb _ g 0 (ok _ _)).symm.trans ((hb _ g _ (ind_coset V g)).2.trans (ArtinSoluble.Iwasawa.integral_ind ..)))
    (fun g k ne => (mb _ g k (ok _ _)).symm.trans (z _ _ _ _ ne)), int_mul, φ.comp_apply, ← ef, ← coset_eq h, coset_eq (ind_coset V g), ArtinSoluble.Iwasawa.integral_ind,
    map_mul, CancellationLemmas₂.coeff_mul]
  exact congrArg _ (Fintype.sum_equiv (preEq V).toEquiv _ _ fun q => by rw [map_mul, map_inv]; rfl)

theorem nice_one (e : n = 0) (r : Ready 𝔱 A 𝔶 S) (w : Btw (Cond.all (OO W) n {} S) 𝔵 𝔶) : Nice (Cond.locus {} 𝔶 S) 𝔵 𝔶 := by
  obtain ⟨s, i⟩ := sup_le_iff.1 w.2
  have d : (Cond.diag {}).all (OO W) n S ≤ 𝔵 := sup_le s (FlaggedLoci.diag_ideal.trans_le (sup_le i (Ideal.span_le.2 (by rintro _ ⟨v, g, i, k, ne, -⟩; omega))))
  exact ⟨w.1, (r.unob.locus_le_diag (r.unob.at_of_std TowerConstituents.std)).trans (sat_le w.1 d w.3), w.3, fun _ i k ne => (ne (by omega)).elim⟩

variable (S 𝔶) in
def NiceAt (c k : ℕ) (𝔵 : Ideal (𝒰 (OO W) D.K n)) : Prop := Nice (Cond.locus {} (summand 𝔶 c k) S) (𝔵.comap (subMap (OO W) D.K n c k).toRingHom) (summand 𝔶 c k)

theorem fine_comp {i : 𝒰 (OO W) D.K n →+* R} {g : R →+* K} (h : Nice (Cond.locus {} 𝔶 S) ((RingHom.ker g).comap i) 𝔶) : Fine S 𝔶 (g.comp i) := TowerConstituents.fine h h.ge le_rfl

theorem Mass.sp {f : R →+* K} {f' : R →+* K'} (le : RingHom.ker f ≤ RingHom.ker f') {a b v : (𝔷.zetaAlphabet true S).L → K} {a' b' v'} {μ ν : Iwasawa K (BlockStep₂.ClassGroupModTorsion T)}
    {μ' ν' : Iwasawa K' (BlockStep₂.ClassGroupModTorsion T)} {c} (ha : Mass s a μ) (hb : Mass s b ν) (ha' : Mass s a' μ') (hb' : Mass s b' ν') (h : Mass s v (algebraMap K _ (f c) * (μ * ν)))
    (sa : ∀ l, TowerConstituents.IsFractionSpecialization f f' (a l) (a' l)) (sb : ∀ l, TowerConstituents.IsFractionSpecialization f f' (b l) (b' l)) (sv : ∀ l, TowerConstituents.IsFractionSpecialization f f' (v l) (v' l)) : Mass s v' (algebraMap K' _ (f' c) * (μ' * ν')) := by
  let 𝔊 : Subring (K × K') := ⟨⟨⟨⟨{x | TowerConstituents.IsFractionSpecialization f f' x.1 x.2}, TowerConstituents.IsFractionSpecialization.mul⟩, by simpa using TowerConstituents.IsFractionSpecialization.of (f := f) (f' := f') 1⟩, TowerConstituents.IsFractionSpecialization.add, by simpa using TowerConstituents.IsFractionSpecialization.of (f := f) (f' := f') 0⟩,
    fun h => by simpa using (TowerConstituents.IsFractionSpecialization.of (-1)).mul h⟩
  refine fun U g l co => (h U g l co).imp fun o e => (sv _).unique le ?_
  rw [e, int_mul, int_mul]
  exact (TowerConstituents.IsFractionSpecialization.of c).mul (mul_mem_of 𝔊 (μ := μ) (ν := ν) (μ' := μ') (ν' := ν') (fun U g l co => by rw [← (ha U g l co).2, ← (ha' U g l co).2]; exact sa _)
    (fun U g l co => by rw [← (hb U g l co).2, ← (hb' U g l co).2]; exact sb _) co)

variable (𝔶 d) in
abbrev prodAt (g : 𝒰 (OO W) D.K n →+* K) : (𝔷.zetaAlphabet true S).L → K :=
  subst d (g.comp (C.data₃ (OO W) D.K).toRingHom) ((𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) (g.comp (subMap (OO W) D.K n C.c C.k).toRingHom))

variable (e : C.k' = 0) (r₁ : Ready 𝔱 A (summand 𝔶 C.c C.k) S) (r₂ : Ready 𝔱 A (summand 𝔶 C.c' C.k') S) (cl : Clear (C.c + b) 𝔶 S 𝔰)
include e r₁ r₂ cl

theorem niceAt (w : Btw (sums (OO W) C (C.c + b) S) 𝔵 (sum C 𝔰)) : NiceAt S 𝔶 C.c C.k 𝔵 ∧ NiceAt S 𝔶 C.c' C.k' 𝔵 :=
  ⟨nice_half (DirectSums.half₁ C) r₁ (cl.summand (DirectSums.Half.le (DirectSums.half₁ C))) w, nice_one (𝔵 := summand 𝔵 C.c' C.k') e r₂ ⟨w.1.comap _,
    (sheet_le_all _).trans ((DirectSums.part_le (DirectSums.half₂ C)).trans (Ideal.comap_mono (zero_condition_all_le_sums.trans w.2))),
    (Ideal.comap_mono w.3).trans ((DirectSums.summand_sum (DirectSums.half₂ C)).trans_le (Ideal.comap_mono cl.le))⟩⟩

set_option maxHeartbeats 400000

theorem exists_times (bd : ZetaOperatorFamily.IsBd u C b d) (w : Btw (sums (OO W) C (C.c + b) S) 𝔮 (sum C 𝔰)) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔮) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (g : 𝒰 (OO W) D.K n →+* K), RingHom.ker g = 𝔮 ∧ ZetaOperatorFamily.Times u (g.comp (C.data₃ (OO W) D.K).toRingHom)
      ((𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) (g.comp (subMap (OO W) D.K n C.c C.k).toRingHom))
      ((𝔷.zetaAlphabet true S).val (summand 𝔶 C.c' C.k') (g.comp (subMap (OO W) D.K n C.c' C.k').toRingHom)) (prodAt 𝔶 d g) := by
  have := w.1
  obtain ⟨N₁, N₂⟩ := niceAt e r₁ r₂ cl w
  obtain ⟨M, φ, eg, eρ, en, oc⟩ := TowerConstituents.exists_low (𝔮 := 𝔮) (𝔷.zetaAlphabet true S) r₁ N₁ (zero_condition_all_le_sums.trans w.ge) ch
  have k : RingHom.ker (φ.comp (gen 𝔮)) = 𝔮 := (RingHom.ker_comp_of_injective _ φ.injective).trans (TowerConstituents.ker_gen _)
  rw [← TowerConstituents.ker_gen 𝔮] at N₁
  replace eρ := eρ.trans (congrArg (fun v l => algebraMap M.k (Module.End M.k M.V) (v l)) ((fine_comp (g := gen 𝔮) N₁).map (𝔞 := 𝔷.zetaAlphabet true S) r₁ φ).symm)
  rw [← RingHom.comp_assoc] at eg eρ
  generalize φ.comp (gen 𝔮) = g at k eg eρ
  rw [← k] at N₂
  obtain ⟨val, has, ev⟩ := TowerConstituents.val_one e r₂ (𝔷.zetaAlphabet true S) (fine_comp N₂)
  rw [← other_eq (w.2.trans k.ge), ← (TowerConstituents.comp_in C _).2.2, ← eg] at has
  obtain ⟨f, hf⟩ := (Algebra.linearMap M.k (Module.End M.k M.V)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap M.k _).injective)
  replace hf (z : M.k) : f (algebraMap _ _ z) = z := LinearMap.congr_fun hf z
  have t := bd true _ M _ (.inl rfl) en oc has f
  rw [eg, eρ, ev] at t
  simp only [comp_def, TowerConstituents.map_subst f, hf, RingHom.id_comp] at t
  exact ⟨M.k, M.field, M.closed, g, k, t⟩

theorem prod_mass (kc : ZetaOperatorFamily.KatzConst u) (bd : ZetaOperatorFamily.IsBd u C b d) (sm : SmoothAt (Algebra.ofId (OO W) _) ⊥ (sums (OO W) C (C.c + b) S) (sum C 𝔰))
    {g : 𝒰 (OO W) D.K n →+* K} (w : Btw (sums (OO W) C (C.c + b) S) (RingHom.ker g) (sum C 𝔰)) {f₁ f₂ μ₁ μ₂} {e₁ : Λ →+* K} {e₂ : Λ' →+* K}
    (s₁ : Sheet S (summand 𝔶 C.c C.k) 𝔷 f₁ s μ₁) (s₂ : Sheet S (summand 𝔶 C.c' C.k') 𝔷 f₂ s μ₂) (h₁ : e₁.comp f₁ = g.comp (subMap (OO W) D.K n C.c C.k).toRingHom)
    (h₂ : e₂.comp f₂ = g.comp (subMap (OO W) D.K n C.c' C.k').toRingHom) (T) (m : BlockStep₂.IsDeepModulus S T) :
    ∃ c, IsUnit c ∧ Mass s (prodAt 𝔶 d g) (algebraMap K _ (g c) * (mapCoeff _ e₁ (μ₁ T) * mapCoeff _ e₂ (μ₂ T))) := by
  obtain ⟨𝔮, q, ge, le, z⟩ := (sm.mono w.1 w.2 w.3).goingDown Ideal.isPrime_bot le_rfl bot_le
  have w' : Btw _ 𝔮 _ := ⟨q, ge, le.trans w.3⟩
  obtain ⟨L, _, _, x, rfl, t⟩ := exists_times e r₁ r₂ cl bd w' fun h => NeZero.ne (p : OO W) (Ideal.mem_bot.1 (z.le (by rwa [Ideal.mem_comap, map_natCast])))
  obtain ⟨N₁, N₂⟩ := niceAt e r₁ r₂ cl w
  obtain ⟨M₁, M₂⟩ := niceAt e r₁ r₂ cl w'
  obtain ⟨x₁, k₁⟩ := KatzMeasure.extend s₁.fin (s₁.ker.trans_le (fine_comp M₁).1)
  obtain ⟨x₂, k₂⟩ := KatzMeasure.extend s₂.fin (s₂.ker.trans_le (fine_comp M₂).1)
  have a := s₁.mass m k₁ (fine_comp M₁)
  have b := s₂.mass m k₂ (fine_comp M₂)
  obtain ⟨c, un, h⟩ := conv (TowerConstituents.deep r₁) kc t a b (val_zero e r₂ (fine_comp M₂) m.le)
  rw [RingHom.comp_apply] at h
  exact ⟨_, un.map (C.data₃ (OO W) D.K).toRingHom, Mass.sp le a b (s₁.mass m h₁ (fine_comp N₁)) (s₂.mass m h₂ (fine_comp N₂)) h
    (TowerConstituents.val_specialization_of_ker_le r₁ N₁ _ M₁.ge le le_rfl) (TowerConstituents.val_specialization_of_ker_le r₂ N₂ _ M₂.ge le le_rfl) (TowerConstituents.product_specialization (𝔮 := RingHom.ker g) r₁ N₁ rfl rfl M₁.ge le)⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.KatzMeasure
