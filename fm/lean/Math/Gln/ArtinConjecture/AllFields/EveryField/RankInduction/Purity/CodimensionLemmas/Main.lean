import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CodimensionLemmas.NormalSpaceCount
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CodimensionLemmas.ConePointExtension
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
open ArtinSoluble ArtinSoluble.CA Gal Matrix TrivSqZeroExt
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A B Λ R K κ m : Type} [CommRing A] [CommRing B] [CommRing Λ] [CommRing R] [Field K] [Algebra B K]
  [Fintype κ] [DecidableEq κ] [Fintype m]
local notation "ι" => algebraMap B K

def fs : DualNumber B →+* B := (fstHom B B B).toRingHom
@[simp] theorem fs_apply (x : DualNumber B) : fs x = x.fst := rfl
def du (c : K) : DualNumber B →+* DualNumber K where
  toFun x := inl (ι x.fst) + inr (c * ι x.snd)
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp [mul_add]
  map_mul' _ _ := by ext <;> simp; ring
@[simp] theorem dualNumberScale_fst_snd (c : K) (x : DualNumber B) : (du c x).fst = ι x.fst ∧ (du c x).snd = c * ι x.snd := by simp [du]

theorem isLocalHom_dualNumber_of_fst_eq {g : A →+* B} [IsLocalHom g] {G : A →+* DualNumber B} (e : ∀ r, (G r).fst = g r) : IsLocalHom G := ⟨fun r u => isUnit_of_map_unit g r (e r ▸ u.map fs)⟩

theorem isCont_dualNumber_iff [Algebra B R] {T : Type} [TopologicalSpace T] {h : T → DualNumber R} : IsCont B h ↔ (IsCont B fun t => (h t).fst) ∧ IsCont B fun t => (h t).snd :=
  ⟨fun c => ⟨c.map (LinearMap.fst B R R), c.map (LinearMap.snd B R R)⟩,
    fun c => ((c.1.map (LinearMap.inl B R R)).add (c.2.map (LinearMap.inr B R R))).congr fun t => inl_fst_add_inr_snd_eq (h t)⟩

variable [IsCNL A] [IsCNL B]
attribute [local instance] FlaggedLoci.isCNL_dualNumber

theorem cont_self {T : Type} [TopologicalSpace T] {h : T → DualNumber B} : IsCont (DualNumber B) h ↔ IsCont B h := by
  have := isLocalHom_dualNumber_of_fst_eq (g := .id B) (G := inlHom B B) fun _ => rfl
  rw [isCont_dualNumber_iff (B := B)]
  refine ⟨fun c => ?_, fun c => ((c.1.localHom (inlHom B B)).add ((c.2.localHom (inlHom B B)).mul (.const (inr 1)))).congr fun _ => by ext <;> simp⟩
  have pw (k) : ∀ x ∈ IsLocalRing.maximalIdeal (DualNumber B) ^ k, x.fst ∈ IsLocalRing.maximalIdeal B ^ k ∧ x.snd ∈ IsLocalRing.maximalIdeal B ^ (k - 1) := by
    induction k with | zero => simp | succ k ih => ?_
    intro x m; rw [pow_succ] at m
    refine Submodule.mul_induction_on m (fun a ma b mb => ?_) fun _ _ a b => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
    have s {y k} (m : y ∈ IsLocalRing.maximalIdeal B ^ k) : y * b.fst ∈ IsLocalRing.maximalIdeal B ^ (k + 1) :=
      (pow_succ (IsLocalRing.maximalIdeal B) k).ge (Ideal.mul_mem_mul m (mt isUnit_iff_isUnit_fst.2 mb))
    exact ⟨s (ih a ma).1, add_mem (Ideal.mul_mem_right b.snd _ (ih a ma).1) (Ideal.pow_le_pow_right (by omega) (s (ih a ma).2))⟩
  simp only [isCont_iff_of_finite, IsLocalRing.ringJacobson_eq_maximalIdeal, smul_eq_mul, Ideal.mul_top] at c ⊢
  exact ⟨fun k t => (c k t).mono fun _ m => (pw _ _ m).1, fun k t => (c (k + 1) t).mono fun _ m => (pw _ _ m).2⟩

section
variable {ρ : MatRep F.G κ A} (hρ : ρ.IsRep A S.set) {N : Matrix m m A} {side : Bool} {u : F.G → Matrix κ m A} {s : F.Prime → Matrix κ m A} (ab : ArrowsBy S ρ side N u s)
include hρ ab

theorem arrow_iff [IsCNL Λ] [Algebra B R] (G : A →+* Λ) (i : B →+* Λ) [lG : IsLocalHom G] [li : IsLocalHom i] (ψ : Λ →+* R) (e : algebraMap B R = ψ.comp i)
    (hB : (ρ.map (ψ.comp G)).IsRep B S.set) {b σ} :
    IsArrow B S (ρ.map (ψ.comp G)) b σ side ↔ ∃ x y, N.map (ψ.comp G) *ᵥ x = 0 ∧ (∀ g, b g = (u g).map (ψ.comp G) *ᵥ x + (ρ.map (ψ.comp G) g *ᵥ y - y)) ∧
      ∀ v ∈ S.primes, up v = side → σ v = (s v).map (ψ.comp G) *ᵥ x + y := by
  let := G.toAlgebra; let := i.toAlgebra; let := ψ.toAlgebra; let := (ψ.comp G).toAlgebra
  have : IsLocalHom (algebraMap A Λ) := lG
  have : IsLocalHom (algebraMap B Λ) := li
  have : IsScalarTower A Λ R := .of_algebraMap_eq' rfl
  have : IsScalarTower B Λ R := .of_algebraMap_eq' e
  have z := (hB.cocycles_extend Λ S.isLevel.1).symm.trans ((hρ.base R).cocycles_extend Λ S.isLevel.1)
  refine ⟨fun a => let ⟨x, h, _⟩ := (ab R).2 b σ ⟨z.le a.mem, a.split⟩; ⟨x.1, x.2, h⟩, fun ⟨x, y, o, hb, hs⟩ => ?_⟩
  have a : IsArrow A S (ρ.map (ψ.comp G)) (fun g => (u g).map (ψ.comp G) *ᵥ x) (fun v => (s v).map (ψ.comp G) *ᵥ x) side := (ab R).1 x o
  refine ⟨z.ge ?_, fun v m w g mg => by rw [hb, hs v m w, a.split v m w g mg, mulVec_add]; abel⟩
  rw [funext hb]; exact add_mem a.mem ((hρ.base R).range_cobd_le ∅ ⟨y, rfl⟩).1

omit hρ ab in
theorem IsEntrywiseContinuous.du {T : Type} [TopologicalSpace T] {h : T → A} (c : IsCont A h) (G : A →+* DualNumber B) [IsLocalHom G] : IsCont B fun t => du (1 : K) (G (h t)) :=
  have k := isCont_dualNumber_iff.1 (cont_self.1 (c.localHom G))
  isCont_dualNumber_iff.2 (by simpa using And.intro (k.1.algebraMap K) (k.2.algebraMap K))

theorem arrow_lift {g : A →+* B} [IsLocalHom g] {b σ} (a : IsArrow B S (ρ.map ((ι).comp g)) b σ side) (nc : ∀ y, ¬ ∀ h, b h = ρ.map ((ι).comp g) h *ᵥ y - y) :
    ∃ x, (x ≠ 0 ∧ N.map ((ι).comp g) *ᵥ x = 0) ∧ ∀ G : A →+* DualNumber B, (∀ r, (G r).fst = g r) → (∃ x', N.map ((ι).comp g) *ᵥ x' = N.map (fun r => ι (G r).snd) *ᵥ x) →
      ∃ b' σ', IsArrow B S (ρ.map ((du (1 : K)).comp G)) b' σ' side ∧ (∀ h i, (b' h i).fst = b h i) ∧ ∀ v i, (σ' v i).fst = σ v i := by
  obtain ⟨x, y, o, hb, hs⟩ := (arrow_iff hρ ab g (.id B) ι rfl ((hρ.localHom g).base K)).1 a
  refine ⟨x, ⟨fun e => nc y (by simpa [e] using hb), o⟩, fun G e ⟨x', k⟩ => ?_⟩
  have := isLocalHom_dualNumber_of_fst_eq e; have := isLocalHom_dualNumber_of_fst_eq (g := .id B) (G := inlHom B B) fun _ => rfl
  let X (i) : DualNumber K := inl (x i) - inr (x' i)
  refine ⟨_, fun v => if v ∈ S.primes ∧ up v = side then (s v).map ((du 1).comp G) *ᵥ X + inl ∘ y else inl ∘ σ v,
    (arrow_iff hρ ab G (inlHom B B) (du (1 : K)) (by ext <;> simp [algebraMap_eq_inl'])
      ⟨(hρ.localHom g).p_mem, fun i k => IsEntrywiseContinuous.du (hρ.cont i k) G, fun g m => by simp [hρ.unr g m]⟩).2 ⟨X, inl ∘ y, ?_, fun _ => rfl, fun v a b => if_pos ⟨a, b⟩⟩,
    fun h i => by simp [hb, mulVec, dotProduct, fst_sum, X, e], fun v i => ?_⟩
  · ext i
    · simpa [mulVec, dotProduct, fst_sum, X, e] using congrFun o i
    · simpa [mulVec, dotProduct, snd_sum, X, e, Finset.sum_add_distrib, add_neg_eq_zero, mul_comm] using congrFun k.symm i
  dsimp only; split_ifs with h
  exacts [by simp [hs v h.1 h.2, mulVec, dotProduct, fst_sum, X, e], rfl]
end

variable [IsDomain B] [IsFractionRing B K]

theorem exists_denom {I T : Type} [Finite I] [TopologicalSpace T] (h : I → T → K) (c : ∀ i, IsCont B (h i)) : ∃ u ≠ 0, ∀ i, ∃ k, IsCont B k ∧ ∀ t, ι (k t) = ι u * h i t := by
  obtain ⟨u, m, e⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) (Submodule.fg_iSup _ fun i => (c i).fg_span)
  refine ⟨u, nonZeroDivisors.ne_zero m, fun i => ?_⟩
  choose k e using fun t => e _ (Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨t, rfl⟩))
  exact ⟨k, .of_injective (Algebra.linearMap B K) (IsFractionRing.injective B K) (((c i).const_smul u).congr fun t => (e t).symm), fun t => (e t).trans (Algebra.smul_def ..)⟩

theorem descend {t j η} {W : Data n F B} {V : Data n F (DualNumber K)} (H : IsExt S t j η V) (h : IsExt S (fs ∘ t) j (fs ∘ η ·) (W.map ι)) (c : IsEntrywiseContinuous B W.y ∧ IsCont B W.e)
    (cy : IsEntrywiseContinuous B V.y) (ce : IsCont B V.e) (ey : ∀ g, (V.y g).map fs = (W.y g).map ι) (ek : ∀ v, (V.k v).map fs = (W.k v).map ι) :
    ∃ u ≠ 0, ∃ U : Data n F (DualNumber B), IsExt S t j η (U.map (du (ι u)⁻¹)) ∧ (∀ g, (U.y g).map (du (ι u)⁻¹) = V.y g) ∧
      U.map fs = W ∧ IsEntrywiseContinuous (DualNumber B) U.y ∧ IsCont (DualNumber B) U.e := by
  obtain ⟨u, ne, ex⟩ := exists_denom (B := B) (I := (Fin (n + 1) × Fin (n + 1)) ⊕ (WildPrime F × Fin (n + 1) × Fin (n + 1)) ⊕ Unit)
    (Sum.elim (fun i g => (V.y g i.1 i.2).snd) (Sum.elim (fun i _ => (V.k i.1 i.2.1 i.2.2).snd) fun _ g => (V.e g).snd))
    (Sum.forall.2 ⟨fun i => (isCont_dualNumber_iff.1 (cy i.1 i.2)).2, Sum.forall.2 ⟨fun _ => .const _, fun _ => (isCont_dualNumber_iff.1 ce).2⟩⟩)
  choose a ca e using ex
  let U : Data n F (DualNumber B) := ⟨fun g => .of fun i k => inl (W.y g i k) + inr (a (.inl (i, k)) g), fun v => .of fun i k => inl (W.k v i k) + inr (a (.inr (.inl (v, i, k))) 1),
    fun g => inl (W.e g) + inr (a (.inr (.inr ())) g)⟩
  have eq : U.map (du (ι u)⁻¹) = { V with e g := inl (ι (W.e g)) + inr (V.e g).snd } := by
    simp only [← Matrix.ext_iff, map_apply, fs_apply] at ey ek
    ext <;> simp [U, e, ne, ey, ek]
  refine ⟨u, ne, U, ?_, fun g => congrArg (·.y g) eq, by ext <;> simp [U], fun i k => cont_self.2 (isCont_dualNumber_iff.2 (by simp [U, c.1 i k, ca])), cont_self.2 (isCont_dualNumber_iff.2 (by simp [U, c.2, ca]))⟩
  rw [eq]
  refine ⟨H.1, H.uni, H.para, fun g k => ?_, fun g m => by simp [H.e_unr g m, show ι (W.e g) = 0 from h.e_unr g m]⟩
  have : ι (W.e (g * k)) = ι (W.e g) + ι (W.e k) + fs (defectMinorCocycle t j V.y g k) := by simp only [defectMinorCocycle, map_mul, map_defect, map_minor, ey]; exact h.e_mul g k
  ext <;> simp [this, H.e_mul]

theorem exists_lift (f1 : F.F1) (l1 : S.L1) {f} {t : Fin (n + 1) → A} {η z} (Y : IsTameMultiplicative S t η z) (cz : IsEntrywiseContinuous A z) (t0 : t (edge n f) = 0) (levi : ∀ g, lev (edge n f) (z g) = z g)
    (η0 : ∀ v : TamePrime F, v.1 ∉ S.primes → η v = 0)
    {M : Bool → MatRep F.G (Fin (n + 1)) A} (rep : ∀ s, (M s).IsRep A S.set) (hM : ∀ s g, M s g = act f t (z g) (z g⁻¹) s) {m : Bool → ℕ} {N : ∀ s, Matrix (Fin (m s)) (Fin (m s)) A}
    (ab : ∀ s, ∃ u σ, ArrowsBy S (M s) s (N s) u σ) (g : A →+* B) [IsLocalHom g] (inn : ∀ i ≠ edge n f, g (t i) ≠ 0) [IsDomain R] (θ : B →+* R) (θt : ∀ i, θ (g (t i)) = 0)
    (sep : ∀ v ∈ S.primes, ¬ Wild v → Deep v ∧ Function.Injective fun i => θ (g (z (frob v) i i))) {W} (H : IsExt S (g ∘ t) (edge n f) (g ∘ η ·) W)
    (c : IsEntrywiseContinuous B W.y ∧ IsCont B W.e) (l : ∀ h, lev (edge n f) (W.y h) = (z h).map g) (sp : Submodule.span K (.range (W.map ι).y) = ⊤) :
    ∃ x : ∀ s, Fin (m s) → K, (∀ s, x s ≠ 0 ∧ (N s).map ((ι).comp g) *ᵥ x s = 0) ∧ ∀ G : A →+* DualNumber B, (∀ r, (G r).fst = g r) →
      (∀ s, ∃ x', (N s).map ((ι).comp g) *ᵥ x' = (N s).map (fun r => ι (G r).snd) *ᵥ x s) → ∃ u ≠ 0, ∀ G' : A →+* DualNumber B, (∀ r, (G' r).fst = g r) →
      (∀ r, (G' r).snd = u * (G r).snd) → ∃ U, IsExt S (G' ∘ t) (edge n f) (G' ∘ η ·) U ∧ (∀ h, lev (edge n f) (U.y h) = (z h).map G') ∧
        U.map fs = W ∧ IsEntrywiseContinuous (DualNumber B) U.y ∧ IsCont (DualNumber B) U.e := by
  have En {T : Type} [CommRing T] (φ : A →+* T) (u : ∀ r, g r ≠ 0 → IsUnit (φ r)) : IsEnd S f (φ ∘ t) (φ ∘ η ·) (fun h => (z h).map φ) fun s => (M s).map φ := by
    refine ⟨Y.map φ, ⟨by simp [t0], fun i n => u _ (inn i n)⟩, fun _ => by rw [← map_lev, levi], fun _ _ => by rw [← map_act, ← hM]; rfl,
      fun v m w => (sep v m w).imp_right fun inj => ?_⟩
    suffices IsUnit (φ (M (!f) (frob v) - 1).det) by rwa [φ.map_det, map_sub, _root_.map_one] at this
    refine u _ (ne_zero_of_map (f := θ) ?_)
    rw [g.map_det, θ.map_det, det_of_upperTriangular fun i k (lt : k < i) => by
      simp [hM, act, body, toMat_apply, lt.ne', θt, wt_update t (i := rest f i) (m := rest f k)
        (j := ⟨rest f k, by have := vals f k; grind⟩) ⟨le_rfl, (tip n f).strictMono_succAbove lt⟩], Finset.prod_ne_zero_iff]
    refine fun i _ e => (tip n f).succAbove_ne i (@inj (rest f i) _ ?_)
    have o := congrArg (fun r => θ (g r)) (body_mul t0 (z (frob v)⁻¹) (z (frob v))).2
    simp [← Y.mul, Y.one, hM, act, body, toMat_apply, sub_eq_zero] at o e
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e) (e.trans o)
  have EK := En ((ι).comp g) (by simp)
  obtain ⟨b, σ, a, ey, ek⟩ := EK.to_arrows (A := B) (H.map ι) (fun i k => (c.1 i k).algebraMap K) (fun i k => ((cz i k).localHom g).algebraMap K)
    fun h => by simp [← map_lev, l]
  choose _ _ ab using ab
  choose x hx lift using fun s => arrow_lift (rep s) (ab s) (a s) (EK.not_cob (b := fun g s => b s g) (by rwa [funext ey] at sp) s)
  refine ⟨x, hx, fun G e ob => ?_⟩
  choose b' σ' a' eb eσ using fun s => lift s G e (ob s)
  have ER := En ((du (1 : K)).comp G) (by simp [isUnit_iff_isUnit_fst, e])
  have := isLocalHom_dualNumber_of_fst_eq e
  obtain ⟨cy, _, ce, X⟩ := ER.of_arrows f1 l1 ((rep f).localHom g).p_mem (fun i k => IsEntrywiseContinuous.du (cz i k) G) (fun v m => funext fun i => by simp [η0 v m]) a'
  obtain ⟨u, ne, U, X, y, rest⟩ := descend X (by simpa [Function.comp_def, e] using H.map ι) c cy ce
    (fun h => .trans (by dsimp only [ovr]; rw [map_orderMul, ER.inn.map_uni]; simp [Function.comp_def, e, eb]) (ey h).symm)
    fun v => .trans (by rw [ER.inn.map_uni]; simp [Function.comp_def, e, eσ, Pi.neg_def]) (ek v).symm
  have inj : Function.Injective (du (B := B) (ι u)⁻¹) := fun a b => by simp [TrivSqZeroExt.ext_iff, ne]
  refine ⟨u, ne, fun G' e₁ e₂ => ?_⟩
  have eq (r) : du (ι u)⁻¹ (G' r) = du 1 (G r) := by ext <;> simp [e, e₁, e₂, ne]
  refine ⟨U, .of_map _ inj (by simp only [Function.comp_def, eq]; exact X), fun h => Matrix.map_injective inj ?_, rest⟩
  simp only [map_lev, y, ovr, lev_mul ER.inn.zero, ER.inn.uni_spec, one_orderMul, ER.levi]
  exact Matrix.ext fun _ _ => (eq _).symm

end ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas

noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
open ArtinSoluble ArtinSoluble.CA Gal Matrix Module IsLocalRing
variable {p n m : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {O A B R K : Type} [CommRing O] [IsScal p O] [CommRing A] [CommRing B] [CommRing R] [Field K]

def matrixCorank (N : Matrix (Fin m) (Fin m) K) : ℕ := finrank K (_ ⧸ LinearMap.range N.mulVecLin)

theorem matrixCorank_add_rank_and_eq_finrank_ker (N : Matrix (Fin m) (Fin m) K) : matrixCorank N + N.rank = m ∧ matrixCorank N = finrank K (LinearMap.ker N.mulVecLin) := by
  have a := N.mulVecLin.finrank_range_add_finrank_ker; have b := (LinearMap.range N.mulVecLin).finrank_quotient_add_finrank
  rw [finrank_fin_fun] at a b; unfold matrixCorank Matrix.rank; omega

theorem matrixCorank_transpose_map (φ : A →+* K) (N : Matrix (Fin m) (Fin m) A) : matrixCorank (Nᵀ.map φ) = matrixCorank (N.map φ) := by
  have := matrixCorank_add_rank_and_eq_finrank_ker (N.map φ); have := matrixCorank_add_rank_and_eq_finrank_ker (N.map φ)ᵀ; have := (N.map φ).rank_transpose; rw [transpose_map]; omega

theorem matrixCorank_map_le {k : Type} [Field k] (χ : k →+* K) (N : Matrix (Fin m) (Fin m) k) : matrixCorank (N.map χ) ≤ matrixCorank N := by
  suffices N.rank ≤ (N.map χ).rank by have := matrixCorank_add_rank_and_eq_finrank_ker N; have := matrixCorank_add_rank_and_eq_finrank_ker (N.map χ); omega
  let := χ.toAlgebra; let b := finBasis k (LinearMap.range N.mulVecLin)
  have l := b.linearIndependent.map' _ (LinearMap.range N.mulVecLin).ker_subtype
  rw [← linearIndependent_algebraMap_comp_iff (S := K)] at l
  refine ((finrank_span_eq_card l).trans (Fintype.card_fin _)).ge.trans (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)))
  obtain ⟨x, e⟩ := (b i).2
  exact ⟨χ ∘ x, funext fun a => (χ.map_mulVec N x a).symm.trans (congrArg χ (congrFun e a))⟩

theorem map_sumSol {Φ : Type} [FunLike Φ A B] [RingHomClass Φ A B] (φ : Φ) (j) (P : Sol D.K n A) : (sumSol j P).map φ = sumSol j (P.map φ) := by
  ext <;> simp [sumSol, sumElement, Sol.map, Loc.map, apply_ite φ]

theorem uS_map_sumMap (C : Cut n) : (uS O D.K n).map (sumMap O D C) = sumSol C.edge (uS O D.K n) := Sol.map_hom fun a => by
  have el {g : El n (𝒰 O D.K n)} {a : ElementCoordinate n} (m : a.val g ∈ maximalIdeal _) : a.val (sumElement C.edge g) ∈ maximalIdeal _ := by
    cases a <;> simp only [ElementCoordinate.val, sumElement, Matrix.sub_apply, of_apply] <;> split_ifs with h
    exacts [by rw [one_apply_ne (by obtain ⟨_, -, h⟩ := h; omega)]; simp, m, zero_mem _, m]
  have m := Rep.universalSolution_coord_mem_maximalIdeal (O := O) a
  rcases a with (_ | _ | _) | _ | _ | _
  exacts [m, ite_mem.2 ⟨fun _ => zero_mem _, fun _ => m⟩, el m, el m, m, el m]

theorem frame_unit (φ : 𝒰 O D.K n →+* B) (v) : IsUnit (TriangularMonoid.of (φ ∘ (uS O D.K n).t) (((uS O D.K n).j v).map φ)) := by
  have : IsUnit (TriangularMonoid.of (uS O D.K n).t ((uS O D.K n).j v)) := (TriangularMonoid.isUnit_iff _).2 ⟨(isUnit_iff_isUnit_det _).1 (InnerPoints.frame_unit v), fun j => by
    rw [← residue_ne_zero_iff_isUnit, El.a, map_sub, map_mul, (residue_eq_zero_iff ((uS O D.K n).t j)).2 (Rep.universalSolution_coord_mem_maximalIdeal (.loc (.t j))), zero_mul, sub_zero, residue_ne_zero_iff_isUnit]
    exact Summands₂.isUnit_mn fun a => Rep.universalSolution_coord_mem_maximalIdeal (.j v a)⟩
  obtain ⟨i, a, b⟩ : ∃ i, groupLaw₂ _ ((uS O D.K n).j v) i = 1 ∧ groupLaw₂ _ i ((uS O D.K n).j v) = 1 := isUnit_iff_exists.1 this
  exact isUnit_iff_exists.2 ⟨TriangularMonoid.of _ (i.map φ), by simp only [← TriangularMonoid.of_groupMul, ← map_groupMul, a, b]; simp⟩

theorem span_eq_top {G : Type} (φ : A →+* K) {x : G → Mat n A} {u} (ne : φ u ≠ 0) (h : ∀ m : Mat n A, u • m ∈ Submodule.span A (.range x)) {T : Submodule K (Mat n K)}
    (mem : ∀ g, (x g).map φ ∈ T) : T = ⊤ := by
  let L : Mat n A →ₛₗ[φ] Mat n K := ⟨⟨(·.map φ), Matrix.map_add _ φ.map_add⟩, fun _ _ => by ext; simp⟩
  refine Submodule.eq_top_iff'.2 fun y => y.induction_on (fun _ _ => add_mem) fun i k r => ?_
  convert T.smul_mem (r / φ u) ((Submodule.span_le (p := T.comap L)).2 (Set.range_subset_iff.2 mem) (h (single i k 1)))
  simp [L, ne]

variable [IsCNL A] [IsCNL B] [Algebra B K]

theorem selmerCorank_eq {ρ : MatRep D.K.G (Fin n) A} (h : ρ.IsRep A S.set) {N : Matrix (Fin m) (Fin m) A} {u} (P : Presents (ρ.H1 A S.set (S.set \ D.E.P)) N u) (φ : A →+* B) [IsLocalHom φ] :
    selmerCorank B S (ρ.map ((algebraMap B K).comp φ)) = matrixCorank (N.map ((algebraMap B K).comp φ)) := by
  let := φ.toAlgebra; let := ((algebraMap B K).comp φ).toAlgebra
  have : IsLocalHom (algebraMap A B) := ‹_›
  have : IsScalarTower A B K := .of_algebraMap_eq' rfl
  rw [(matrixCorank_add_rank_and_eq_finrank_ker _).2]
  exact (((h.base K).presents_H1_extend B S.isLevel.1 (IsBalanced.xi D.K.le S.isLevel).stable (P.base_symbol K)).equiv K).finrank_eq.symm

variable [Algebra O A] [Algebra O B]

theorem all_le_ker {𝔠 : Cond D.K} (φ : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom φ] :
    𝔠.all O n S ≤ RingHom.ker φ ↔ IsSol S ((uS O D.K n).map φ) ∧ ∀ r, 𝔠.Eqn O ((uS O D.K n).map φ).toLoc r → r = 0 := by
  rw [Cond.all, sup_le_iff, sols_le_ker, ← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, Cond.ideal, Ideal.span_eq_bot]; rfl

variable [IsDomain B] [CharZero B]
attribute [local instance] FlaggedLoci.isCNL_dualNumber

theorem tan_of_data {C : Cut n} {j : Fin n} (ej : C.edge = j) {b Z} (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (G : 𝒰 O D.K n →ₐ[O] DualNumber B)
    (s : IsSol S ((uS O D.K n).map f)) (z : f ((uS O D.K n).t j) = 0) (le : (zer D b Z).all O n S ≤ RingHom.ker G) (sum : ∀ r, G (sumMap O D C r) = G r) (e : ∀ r, (G r).fst = f (sumMap O D C r)) {U}
    (H : IsExt S ((uS O D.K n).map G).t j ((uS O D.K n).map G).η U) (l : ∀ g, lev j (U.y g) = ((uS O D.K n).x g).y.map G) (o : IsConeDataOf j ((uS O D.K n).map f) (U.map fs))
    (cy : IsEntrywiseContinuous (DualNumber B) U.y) (ce : IsCont (DualNumber B) U.e) : ∃ d ∈ Tan f ((zer D b Z).all O n S), ∀ r, d (sumMap O D C r) = (G r).snd := by
  have : IsLocalHom G := ⟨fun r u => isUnit_of_map_unit (sumMap O D C) r (isUnit_of_map_unit f _ (e r ▸ u.map fs))⟩
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f; have an := FlaggedLoci.analyticLocalRing_of_isLocalHom G; have := an.loc
  have : IsAddTorsionFree (DualNumber B) := inferInstanceAs (IsAddTorsionFree (B × B))
  have sm {T : Type} [CommRing T] [Algebra O T] (φ : 𝒰 O D.K n →ₐ[O] T) : sumSol j ((uS O D.K n).map φ) = (uS O D.K n).map fun r => φ (sumMap O D C r) := by
    rw [← map_sumSol, ← ej, ← uS_map_sumMap]; rfl
  rw [all_le_ker] at le
  obtain ⟨P, sP, t, su, oP, je, eq⟩ := H.glue (by simpa using map_nonunit (algebraMap O (DualNumber B)) p IsScal.p_mem) cy ce le.1 (by simp only [sm, sum]) (frame_unit G.toRingHom) l
    (fun v => .inl (f (((uS O D.K n).j v).e j))) le.2
  have red : ((uS O D.K n).map G).map fs = sumSol j ((uS O D.K n).map f) := by simp only [sm, ← e]; rfl
  have : IsLocalHom (fs (B := B)) := ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.2⟩
  have Pf : P.map fs = (uS O D.K n).map f := (oP.map (fs (B := B))).unique o (sP.map (fs (B := B))) s (frame_unit f.toRingHom)
    ((congrArg (fs ∘ ·) t).trans ((congrArg (·.t) red).trans (funext fun i => ite_eq_right_iff.2 fun h => Fin.ext h ▸ z.symm))) (by rw [← map_sumSol, su, red]) fun v => congrArg fs (je v)
  have mem (a) : P.co a ∈ maximalIdeal _ := fun u => Rep.universalSolution_coord_mem_maximalIdeal (O := O) a (isUnit_of_map_unit f _ (by rw [← Summands₂.co_map, ← Pf, Summands₂.co_map]; exact u.map fs))
  have : IsLocalHom (P.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [Sol.hom, Ser.ev_X mem]; exact mem a
  have hP := Sol.map_hom (O := O) mem
  generalize P.hom O = Φ at this hP
  subst hP
  have ext {T : Type} [CommRing T] [IsLocalRing T] [Algebra O T] [AnalyticLocalRing O T] (φ ψ : 𝒰 O D.K n →ₐ[O] T) [IsLocalHom φ] (h : (uS O D.K n).map ψ = (uS O D.K n).map φ) (r) : ψ r = φ r := by
    rw [Ser.hom_ext φ ψ fun a => by simpa only [Summands₂.co_map, uS, Summands₂.co_of] using congrArg (·.co a) h.symm]
  have fst : ∀ r, (Φ r).fst = f r := ext f ((TrivSqZeroExt.fstHom O B B).comp Φ) Pf
  exact ⟨(TrivSqZeroExt.sndHom B B).restrictScalars O ∘ₗ Φ.toLinearMap, ⟨fun _ _ => by simp [fst, mul_comm], fun r m => congrArg TrivSqZeroExt.snd ((all_le_ker Φ).2 ⟨sP, eq⟩ m)⟩,
    fun r => congrArg TrivSqZeroExt.snd (ext G (Φ.comp (sumMap O D C)) ((sm Φ).symm.trans su) r)⟩

theorem exists_dualNumber_lift_of_mem_tangent {U : Type} [CommRing U] [Algebra O U] {π : U →ₐ[O] A} (su : Function.Surjective π) {f : U →ₐ[O] B} [IsLocalHom f] {g : A →+* B} (e : ∀ r, g (π r) = f r)
    {d} (t : d ∈ Tan f (RingHom.ker π)) : ∃ G : A →ₐ[O] DualNumber B, (∀ r, (G r).fst = g r) ∧ ∀ r, (G (π r)).snd = d r := by
  obtain ⟨G, -, a, b⟩ := FlaggedLoci.exists_dual t
  have l : RingHom.ker π.toRingHom ≤ RingHom.ker G.toRingHom := fun r (m : π r = 0) => show G r = 0 by ext <;> simp [a, b, ← e, m, t.2 r m]
  refine ⟨π.liftOfSurjective su G l, su.forall.2 fun r => ?_, fun r => ?_⟩ <;>
    simp only [AlgHom.liftOfSurjective_apply, a, b, e]

theorem count [IsFractionRing B K] [IsDomain R] (l1 : S.L1) {C : Cut (n + 1)} {e b} (ej : C.edge = edge n e) {π : 𝒰 O D.K (n + 1) →ₐ[O] A} [IsLocalHom π] (su : Function.Surjective π)
    (lπ : (zer D b {C.edge}).all O _ S ≤ RingHom.ker π) (sum : ∀ r, π (sumMap O D C r) = π r) {M : Bool → MatRep D.K.G (Fin (n + 1)) A} (rep : ∀ s, (M s).IsRep A S.set)
    (hM : ∀ s g, M s g = act e (π ∘ (uS O D.K _).t) (((uS O D.K _).x g).y.map π) (((uS O D.K _).x g⁻¹).y.map π) s) {m : Bool → ℕ} {N : ∀ s, Matrix (Fin (m s)) (Fin (m s)) A}
    (ab : ∀ s, ∃ u σ, ArrowsBy S (M s) s (N s) u σ) {f : 𝒰 O D.K (n + 1) →ₐ[O] B} [IsLocalHom f] (lf : (zer D b {C.edge}).all O _ S ≤ RingHom.ker f)
    (reg : RegAt ((zer D b {C.edge}).all O _ S) (RingHom.ker f)) {g : A →+* B} (hg : ∀ r, g (π r) = f (sumMap O D C r)) (inn : ∀ i : Fin (n + 1), i.1 ≠ C.edge → f ((uS O D.K _).t i) ≠ 0)
    (θ : B →+* R) (θt : ∀ i, θ (f ((uS O D.K _).t i)) = 0) (sep : ∀ v ∈ S.primes, ¬ Wild v → Deep v ∧ Function.Injective fun i => θ (f (((uS O D.K _).x (frob v)).y i i)))
    (sp : Submodule.span K (.range fun g => (((uS O D.K _).x g).y.map f).map (algebraMap B K)) = ⊤) : (∀ s, 0 < matrixCorank ((N s).map ((algebraMap B K).comp g))) ∧
      codim (RingHom.ker π) (Purity₃.sum C (RingHom.ker f)) ≤ codim ((zer D b {C.edge}).all O _ S) (RingHom.ker f) + (∑ s, matrixCorank ((N s).map ((algebraMap B K).comp g)) : ℕ) := by
  have := Rep.local_comp f (sumMap O D C)
  have : IsLocalHom g := ⟨su.forall.2 fun r u => (isUnit_of_map_unit (f.comp (sumMap O D C)) r (by rwa [hg] at u)).map π⟩
  obtain ⟨sA, eA⟩ := (all_le_ker π).1 lπ; obtain ⟨sB, eB⟩ := (all_le_ker f).1 lf
  have z : f ((uS O D.K _).t (edge n e)) = 0 := eB _ (.zero _ ej.symm)
  have ht (i) : g (π ((uS O D.K _).t i)) = f ((uS O D.K _).t i) := (hg _).trans <| (congrArg (fun P => f (P.t i)) (uS_map_sumMap C)).trans <|
    (apply_ite f (i.1 = C.edge) _ _).trans (ite_eq_right_iff.2 fun h => (map_zero f).trans (eB _ (.zero i h)).symm)
  have hη (v i) : g (π ((uS O D.K _).η v i)) = f ((uS O D.K _).η v i) := (hg _).trans (congrArg (fun P => f (P.η v i)) (uS_map_sumMap C))
  have hy (h) : lev (edge n e) ((uS O D.K _).x h).y = ((uS O D.K _).x h).y.map (sumMap O D C) := by rw [← sumElement_y, ← ej]; exact congrArg (fun P => (P.x h).y) (uS_map_sumMap (O := O) (D := D) C).symm
  have hd (h i) : g (π (((uS O D.K _).x h).y i i)) = f (((uS O D.K _).x h).y i i) := (hg _).trans (congrArg f ((congrFun₂ (hy h) i i).symm.trans (if_pos .rfl)))
  obtain ⟨W, o, H, c⟩ := exists_data sB z (frame_unit f.toRingHom) fun v g i k o => eB _ (.tri v g i k o)
  obtain ⟨x, hx, lift⟩ := exists_lift (K := K) (W := W) (t := π ∘ (uS O D.K _).t) (η := (π ∘ (uS O D.K _).η ·)) (z := fun h => ((uS O D.K _).x h).y.map π) D.f1 l1 (isTameMultiplicative_of_isSolution sA)
    (isCont_element_iff.1 sA.rep.cont).1 (eA _ (.zero _ ej.symm)) (fun h => (map_lev π.toRingHom).symm.trans (by rw [hy]; exact Matrix.ext fun _ _ => sum _)) sA.η_zero rep hM ab g
    (fun i n => (ht i).trans_ne (inn i (ej ▸ Fin.val_ne_of_ne n))) θ (fun i => (congrArg θ (ht i)).trans (θt i)) (by simpa only [map_apply, hd] using sep)
    (by simp only [Function.comp_def, ht, hη]; exact H) c (fun h => by rw [← o.y]; exact (map_lev f.toRingHom).symm.trans (by rw [hy]; exact Matrix.ext fun _ _ => (hg _).symm))
    (by simp only [Data.map_y, ← o.y]; exact sp)
  refine ⟨fun s => by rw [(matrixCorank_add_rank_and_eq_finrank_ker _).2]; exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, (hx s).2⟩, Subtype.coe_ne_coe.1 (hx s).1⟩, ?_⟩
  obtain ⟨σ, hσ⟩ := su.hasRightInverse
  have L (s) : ∃ L : (𝒰 O D.K (n + 1) → B) →ₗ[B] Fin (m s) → K, ∀ d, L d = (N s).map (fun r => algebraMap B K (d (σ r))) *ᵥ x s :=
    ⟨.pi fun i => ∑ k, (LinearMap.proj (σ (N s i k)) : _ →ₗ[B] B).smulRight (x s k), fun d => by ext; simp [mulVec, dotProduct, Algebra.smul_def]⟩
  choose L hL using L
  have : IsNoetherianRing (_ ⧸ (zer D b {C.edge}).all O (n + 1) S) := isNoetherianRing_of_surjective (_ ⧸ sols O (n + 1) S) _ _ (Ideal.Quotient.factor_surjective le_sup_left)
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective lπ)
  unfold matrixCorank; rw [← finrank_pi_fintype]
  refine codim_le (p := p) f (sumMap O D C) lf (fun r (m : π r = 0) => (hg r).symm.trans (by rw [m, map_zero])) reg
    (.pi fun s => (Submodule.mkQ _).restrictScalars B ∘ₗ L s) fun d t ob => ?_
  obtain ⟨G, a, k⟩ := exists_dualNumber_lift_of_mem_tangent su (f := f.comp (sumMap O D C)) hg t
  obtain ⟨u, ne, ex⟩ := lift G a fun s => ((Submodule.Quotient.mk_eq_zero _).1 (congrFun ob s)).imp fun _ e => e.trans (by simp only [hL, ← k, hσ _]; rfl)
  obtain ⟨G', a', k'⟩ := exists_dualNumber_lift_of_mem_tangent su (f := f.comp (sumMap O D C)) hg (Submodule.smul_mem _ u t)
  obtain ⟨U, H', l, rfl, cy, ce⟩ := ex G' a' (su.forall.2 fun r => by simp [k, k'])
  obtain ⟨d', t', h⟩ := tan_of_data ej f (G'.comp π) sB z (lπ.trans fun r (m : π r = 0) => by simp [m]) (by simp [sum]) (fun r => (a' _).trans (hg r)) H' l o cy ce
  exact ⟨d', t', u, ne, fun r => (h r).trans (k' r)⟩

theorem quot_eq (e g) : quot O (⟨n, 0, e, rfl⟩ : Cut (n + 1)) g = act e (uS O D.K (n + 1)).t ((uS O D.K _).x g).y ((uS O D.K _).x g⁻¹).y false := by
  have a (P : Sol D.K (n + 1) (𝒰 O D.K (n + 1))) (g) : (P.sub (Cut.c ⟨n, 0, e, rfl⟩) n).mat g = body e P.t (P.x g).y := by
    have l : Cut.c ⟨n, 0, e, rfl⟩ + n ≤ n + 1 := Summands₂.cut_le _
    have : sh (Cut.c ⟨n, 0, e, rfl⟩) = rest (n := n) e := funext fun i => Fin.ext ((Summands₂.sh_val l i).trans (by cases e <;> simp [rest, tip, Cut.c, add_comm]))
    rw [body, ← this]; exact Summands₂.toMat_sub l _
  have b (P : Sol D.K (n + 1) (𝒰 O D.K (n + 1))) (g) : (P.sub (Cut.c' ⟨n, 0, e, rfl⟩) 0).mat g 0 0 = (P.x g).y (tip n e) (tip n e) := by
    rw [Sol.mat, toMat_apply, wt_self, one_mul, show tip n e = sh (k := 0) (Cut.c' ⟨n, 0, e, rfl⟩) 0 by cases e <;> simp [tip, sh, Cut.c']]; rfl
  cases e
  exacts [congrArg₂ (· • ·ᵀ) (b _ _) (a _ _), congrArg₂ (· • ·) (b _ _) (a _ _)]

theorem exists_fac {U : Type} [CommRing U] {π : U →+* A} (su : Function.Surjective π) (q : Ideal U) (l : RingHom.ker π ≤ q) : ∃ g : A →+* U ⧸ q, ∀ r, g (π r) = Ideal.Quotient.mk q r :=
  ⟨π.liftOfSurjective su ⟨_, l.trans q.mk_ker.ge⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩

theorem le_corank (C : Cut n) {π : 𝒰 O D.K n →ₐ[O] A} (su : Function.Surjective π) {ρ : MatRep D.K.G (Fin (C.k + 1)) A} (rep : ρ.IsRep A S.set) {h}
    (e : ∀ g, ρ g = (epow O g h : A) • (quot O C g).map π) {N : Matrix (Fin m) (Fin m) A} {u} (P : Presents (ρ.H1 A S.set (S.set \ D.E.P)) N u) (g : A →+* K)
    {q : Ideal (𝒰 O D.K n)} [pr : q.IsPrime] (ker : ∀ r, g (π r) = 0 ↔ r ∈ q) : matrixCorank (N.map g) ≤ corank C S q h := by
  obtain ⟨φ, (k : ∀ r, φ (π r) = _)⟩ := exists_fac (π := π.toRingHom) su q fun r (m : π r = 0) => by simp [← ker, m]
  have s : Function.Surjective φ := Ideal.Quotient.mk_surjective.forall.2 fun r => ⟨_, k r⟩
  have := isNoetherianRing_of_surjective _ _ _ s; have := Ser.isCompleteNoetherianLocal_series_quotient pr.ne_top; have := s.isLocalHom
  have r := selmerCorank_eq (K := q.ResidueField) rep P φ
  replace k (r) : (algebraMap _ q.ResidueField).comp φ (π r) = algebraMap _ _ r := by rw [RingHom.comp_apply, k]; rfl
  generalize (algebraMap _ q.ResidueField).comp φ = ψ at r k
  have sp (g) : ρ.map ψ g = (epow O g h : q.ResidueField) • (quot O C g).map (algebraMap _ q.ResidueField) := Matrix.ext fun i l => by
    change ψ (ρ g i l) = _
    simp only [e, Matrix.smul_apply, smul_eq_mul, map_apply, epow, ← π.commutes, map_mul, k, ← IsScalarTower.algebraMap_apply]
  have eq {T : Type} [CommRing T] {f : 𝒰 O D.K n →+* T} {χ : D.K.G → T} {ρ : MatRep D.K.G _ T} (sp : ∀ g, ρ g = χ g • (quot O C g).map f) : quotRep C f χ = ρ :=
    MonoidHom.ext fun g => (Classical.epsilon_spec (p := fun ρ : MatRep D.K.G _ T => ∀ g, ρ g = χ g • (quot O C g).map f) ⟨_, sp⟩ g).trans (sp g).symm
  obtain ⟨χ, rfl⟩ : ∃ χ : q.ResidueField →+* K, χ.comp ψ = g := ⟨Ideal.ResidueField.lift q (g.comp π.toRingHom) (fun r => (ker r).2) fun r n => IsUnit.mk0 _ ((ker r).not.2 n),
    RingHom.ext (su.forall.2 fun r => by rw [RingHom.comp_apply, k]; exact Ideal.ResidueField.lift_algebraMap ..)⟩
  rw [corank, eq sp, r]; exact matrixCorank_map_le χ (N.map ψ)

theorem exists_ring {I : Ideal (𝒰 O D.K n)} (l : sols O n S ≤ I) (ne : I ≠ ⊤) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra O A) (π : 𝒰 O D.K n →ₐ[O] A),
    IsCNL A ∧ IsLocalHom π ∧ Function.Surjective π ∧ RingHom.ker π = I ∧ (I.IsPrime → IsDomain A) :=
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)
  have := Ser.isCompleteNoetherianLocal_series_quotient ne
  ⟨_, _, _, Ideal.Quotient.mkₐ O I, this, FlaggedLoci.local_mk I, Ideal.Quotient.mk_surjective, I.mk_ker, fun _ => inferInstance⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
